#!/usr/bin/env bash
# guard-run.sh OUT BASE KEY DEPS [TEST...]: the landing guard's builds of this checkout on one VM, over the dependency sets
# in DEPS (guards.sh's): each project's guard modules with their import closures, Lean core's guard modules with theirs,
# and the Lean-test sample (guards.sh chooses it: test files under lean4-src/tests). The sample's results on BASE, the main the checkout merged, depend only on KEY
# (guards.sh's: BASE, the shared data's generation, the test runner and the sample), so they are kept in
# ~/code/leap-scratch/guard-reference/KEY (remote-run's REMOTE_INPUT brings them to the VM), and BASE is built here only
# when they are not.
set -euo pipefail
shopt -s inherit_errexit
out=$1 base=$2 refkey=$3 deps=$4
shift 4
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

# The production runtime.
while IFS='=' read -r name _; do
  case $name in LEAP_*|KERNEL_*|LEAN_*|RUSTFLAGS|CARGO_ENCODED_RUSTFLAGS|SCRATCH) unset "$name" ;; esac
done < <(env)
mkdir -p "$out"

# The shared data this checkout's builds read: the published files, but for the dependency sets, DEPS, and for an
# export-format landing the stock export of the same pinned objects in its own format; a scratch view of the job's
# when either differs.
guard_inputs() {
  local checkout=$1 side=$2 want have project envdir
  want=$(python3 "$checkout/bench/remote/export-format.py" rev HEAD)
  have=$(python3 "$checkout/bench/remote/export-format.py" published "$scratch")
  if [ "$want" = "$have" ] && [ "$deps" = "$scratch/deps" ]; then
    printf '%s\n' "$scratch"
    return
  fi
  local view=$work/$side-inputs exporter=$checkout/bench/term-elab/export paths
  local -a roots
  mkdir -p "$view"
  for paths in "$scratch"/*; do
    case ${paths##*/} in deps | verif-elab) ;; *) ln -s "$paths" "$view/" ;; esac
  done
  ln -s "$deps" "$view/deps"
  if [ "$want" = "$have" ]; then
    ln -s "$scratch/verif-elab" "$view/"
    printf '%s\n' "$view"
    return
  fi
  mkdir -p "$view/verif-elab"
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

inputs=$(guard_inputs "$tree" candidate)
for project in comppoly compstark aeneas; do
  mapfile -t targets < <(awk -v p="$project" '$1 == p {print $2}' "$here/guards.txt")
  [ "${#targets[@]}" -gt 0 ] || { echo "no guards specified for $project" >&2; exit 1; }
  echo "guards: $project's guard modules and their import closures"
  SCRATCH=$inputs "$tree/bench/validate-part.sh" "$tree" "$out" "files-$project" "${targets[@]}"
done
# OUT/files keeps each project's statuses.
find "$out/files" -mindepth 2 -type f ! -name status.jsonl -delete
find "$out/files" -mindepth 2 -type l -delete
# dependencies.py builds Lean core's guard modules (core-guards.txt) and their import closures from source on own
# imports: the Init and Std ones with theirs, and the Lean and Lake ones with theirs in Lean and Lake, over the core set
# of DEPS. OUT/dependencies and OUT/dependencies-lean keep the statuses.
mapfile -t core < <(grep -v '^#' "$here/core-guards.txt" | grep -E '^(Init|Std)(\.|$)')
mapfile -t lean < <(grep -v '^#' "$here/core-guards.txt" | grep -E '^(Lean|Lake)(\.|$)')
mapfile -t mathlib < <(grep -v '^#' "$here/core-guards.txt" | grep -E '^Mathlib(\.|$)')
echo "guards: ${#core[@]} Init and Std modules, ${#lean[@]} Lean modules and ${#mathlib[@]} Mathlib modules on own imports"
python3 -B "$here/dependencies.py" "$work/dependencies" core "${core[@]}" > "$out/dependencies.log" 2>&1 || true
python3 -B "$here/dependencies.py" --deps "$deps/core" "$work/dependencies-lean" lean "${lean[@]}" > "$out/dependencies-lean.log" 2>&1 || true
# The Mathlib ones with their closures in Mathlib and its packages, over DEPS's toolchain set (as the dependency lane's
# mathlib part builds them); OUT/dependencies-mathlib/modules.txt lists them.
if [ "${#mathlib[@]}" -gt 0 ]; then
  mkdir -p "$out/dependencies-mathlib"
  printf '%s\n' "${mathlib[@]}" > "$out/dependencies-mathlib/modules.txt"
  python3 -B "$here/dependencies.py" --deps "$deps/lean" "$work/dependencies-mathlib" mathlib "${mathlib[@]}" > "$out/dependencies-mathlib.log" 2>&1 || true
fi
for d in dependencies dependencies-lean dependencies-mathlib; do
  [ "$d" != dependencies-mathlib ] || [ "${#mathlib[@]}" -gt 0 ] || continue
  mkdir -p "$out/$d"
  for f in summary.json build/status.jsonl; do [ ! -e "$work/$d/$f" ] || cp "$work/$d/$f" "$out/$d/"; done
done
# The sample on this checkout, and on BASE once per KEY; guard-results.py fails on a test that passes on BASE and not
# here.
if [ "${#tests[@]}" -gt 0 ]; then
  echo "guards: ${#tests[@]} Lean tests"
  SCRATCH=$inputs python3 -B "$tree/bench/lean-tests/run.py" build "$out/lean-tests" 0/1 "${tests[@]}" > "$out/lean-tests.log" 2>&1 || true
  reference=$scratch/guard-reference/$refkey
  sample=$reference/lean-tests
  if [ ! -e "$reference/complete" ]; then
    if ! git cat-file -e "$base^{commit}" 2>/dev/null; then git fetch -q origin "$base"; fi
    git worktree add -q --detach "$work/base" "$base"
    mkdir -p "$HOME/.cache/leap/guard-target"
    ln -s "$HOME/.cache/leap/guard-target" "$work/base/elab/target"
    echo "guards: the sample on main ${base:0:12}, once for its later guards"
    (cd "$work/base/elab" && cargo build --release -q && (cd lean-meta && lake build -q) && { [ ! -e native.sh ] || ./native.sh; }) > "$out/reference-build.log" 2>&1
    python3 -B "$work/base/bench/lean-tests/run.py" build "$work/reference-tests" 0/1 "${tests[@]}" > "$out/reference-tests.log" 2>&1 || true
    sample=$work/reference-tests
    # A sample that built no test (inputs missing on the VM, a failed build) is this guard's reference but no later
    # one's. A kept one is written whole, then marked; remote-run copies it back to the host.
    if grep -qs '"status": "built"' "$sample/ours-0.jsonl"; then
      rm -rf "$reference"
      mkdir -p "$reference"
      cp -r "$sample" "$reference/lean-tests"
      touch "$reference/complete"
    fi
  fi
  mkdir -p "$out/reference"
  cp -r "$sample" "$out/reference/lean-tests"
fi
