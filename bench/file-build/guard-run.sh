#!/usr/bin/env bash
# Run the guard builds with one VM, one CPU model and isolated checkout and output directories.
set -euo pipefail
shopt -s inherit_errexit
out=$1 base=$2
shift 2
# The Lean-test sample (guards.sh chooses it): test files under lean4-src/tests, run on both sides.
tests=("$@")
tree=$PWD
here=$tree/bench/file-build
scratch=$HOME/code/leap-scratch
work=$(mktemp -d /tmp/leap-guards.XXXXXXXX)
cleanup() {
  if [ -e "$work/base/.git" ]; then git worktree remove --force "$work/base"; fi
  rm -r "$work"
}
trap cleanup EXIT

# The production runtime and compiler target apply to both sides.
while IFS='=' read -r name _; do
  case $name in LEAP_*|KERNEL_*|LEAN_*|RUSTFLAGS|CARGO_ENCODED_RUSTFLAGS|SCRATCH) unset "$name" ;; esac
done < <(env)
export RUSTFLAGS=-Ctarget-cpu=x86-64-v3
# Guards build in one lane: one module order gives every module the same work and the closure the same peak memory on
# every run, while lanes vary them with what runs together. The span is still the build's in lanes, simulated from that
# trace (performance.build_span).
export LEAP_BUILD_LANES=1
mkdir -p "$out"
cpu=$(awk -F ': ' '/^model name/ {print $2; exit}' /proc/cpuinfo)
[ -n "$cpu" ]
printf '%s\n' "$cpu" > "$out/cpu.txt"

# An export-format landing reads each revision's stock export of the same pinned objects.
# Reuse the published files whose format matches, and stage the others in the job's scratch view.
guard_inputs() {
  local checkout=$1 side=$2 want have project envdir
  want=$(python3 "$checkout/bench/remote/export-format.py" rev HEAD)
  have=$(python3 "$checkout/bench/remote/export-format.py" published "$scratch")
  if [ "$want" = "$have" ]; then
    printf '%s\n' "$scratch"
    return
  fi
  local view=$work/$side-inputs exporter=$checkout/bench/term-elab/export paths
  local -a roots
  mkdir -p "$view/verif-elab"
  for paths in projects aeneas-lib parse heavy-run deps; do ln -s "$scratch/$paths" "$view/"; done
  if [ "${want%/*}" != "${have%/*}" ]; then (cd "$exporter" && lake build -q leapexport) >&2; fi
  for project in comppoly compstark aeneas; do
    envdir=$view/verif-elab/$project-env
    mkdir "$envdir"
    ln -s "$scratch/verif-elab/$project-env/lean-path.txt" "$envdir/"
    mapfile -t roots < "$scratch/verif-elab/$project/imports.txt"
    paths=$(cat "$envdir/lean-path.txt")
    if [ "${want%/*}" = "${have%/*}" ]; then
      ln -s "$scratch/verif-elab/$project-env/modules" "$envdir/modules"
    else
      LEAN_PATH=$paths LEAN_NUM_THREADS=2 "$exporter/.lake/build/bin/leapexport" "--modules=$envdir/modules" "${roots[@]}" >&2
    fi
    if [ "${want#*/}" = "${have#*/}" ]; then
      ln -s "$scratch/verif-elab/$project-env/meta" "$envdir/meta"
    else
      LEAN_PATH=$paths LEAN_NUM_THREADS=2 lean --run "$exporter/../TermElab.lean" meta "$envdir/meta" "${roots[@]}" >&2
      printf '%s\n' "${want#*/}" > "$envdir/meta/export-format"
    fi
    cmp "$envdir/modules/modules.txt" "$envdir/meta/modules.txt" >&2
  done
  printf '%s\n' "$view"
}

# The two sides' closures of each project are measured one after the other (reference, then candidate), so that drift
# over the job (the VM's caches, its neighbours) does not separate them. Each side builds with its own validate-part.sh,
# which knows its elaborator's command line.
measure() {
  local side=$1 checkout=$2 dest=$3 inputs=$4 project=$5
  local -a targets
  mapfile -t targets < <(awk -v p="$project" '$1 == p {print $2}' "$here/guards.txt")
  [ "${#targets[@]}" -gt 0 ] || { echo "no guards specified for $project" >&2; exit 1; }
  echo "guards: $side $project (warm-up and measurement)"
  SCRATCH=$inputs "$checkout/bench/validate-part.sh" "$checkout" "$dest" "perf-$project" "${targets[@]}"
}

# DEST/files keeps the measurements: each project's statuses, memory and trace.
finish() {
  local dest=$1
  mv "$dest/performance/files" "$dest/"
  rmdir "$dest/performance"
  find "$dest/files" -mindepth 2 -type f ! -name status.jsonl ! -name memory.json ! -name memory-samples.jsonl ! -name trace.jsonl -delete
  find "$dest/files" -mindepth 2 -type l -delete
}

if ! git cat-file -e "$base^{commit}" 2>/dev/null; then git fetch -q origin "$base"; fi
git worktree add -q --detach "$work/base" "$base"
mkdir -p "$HOME/.cache/leap/guard-target"
ln -s "$HOME/.cache/leap/guard-target" "$work/base/elab/target"
echo "guards: building reference ${base:0:12} on $cpu"
(cd "$work/base/elab" && cargo build --release -q && (cd lean-meta && lake build -q) && { [ ! -e native.sh ] || ./native.sh; }) > "$out/reference-build.log" 2>&1
reference_inputs=$(guard_inputs "$work/base" reference)
candidate_inputs=$(guard_inputs "$tree" candidate)
for project in comppoly compstark aeneas; do
  measure reference "$work/base" "$out/reference" "$reference_inputs" "$project"
  measure candidate "$tree" "$out" "$candidate_inputs" "$project"
done
finish "$out/reference"
finish "$out"
# Each side's dependencies.py builds Lean core's guard modules (core-guards.txt) and their import closure from source
# on own imports; DEST/dependencies keeps the statuses.
mapfile -t core < <(grep -v '^#' "$here/core-guards.txt")
echo "guards: ${#core[@]} Lean core modules on own imports, reference and candidate"
for side in reference candidate; do
  if [ $side = reference ]; then checkout=$work/base dest=$out/reference; else checkout=$tree dest=$out; fi
  python3 -B "$checkout/bench/file-build/dependencies.py" "$work/$side-dependencies" core "${core[@]}" > "$dest/dependencies.log" 2>&1 || true
  mkdir -p "$dest/dependencies"
  for f in summary.json build/status.jsonl; do [ ! -e "$work/$side-dependencies/$f" ] || cp "$work/$side-dependencies/$f" "$dest/dependencies/"; done
done
# Each side's run.py builds the sample with its leap-elab; guard-results.py fails on a test that passes on the
# reference and not on the candidate.
if [ "${#tests[@]}" -gt 0 ]; then
  echo "guards: ${#tests[@]} Lean tests, reference and candidate"
  python3 -B "$work/base/bench/lean-tests/run.py" build "$out/reference/lean-tests" 0/1 "${tests[@]}" > "$out/reference/lean-tests.log" 2>&1 || true
  python3 -B "$tree/bench/lean-tests/run.py" build "$out/lean-tests" 0/1 "${tests[@]}" > "$out/lean-tests.log" 2>&1 || true
fi
