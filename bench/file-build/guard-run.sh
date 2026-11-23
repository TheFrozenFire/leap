#!/usr/bin/env bash
# Run the guard builds with one VM, one CPU model and isolated checkout and output directories.
set -euo pipefail
shopt -s inherit_errexit
out=$1 base=$2 clean=$3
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
  for paths in projects aeneas-lib parse kernel-deps heavy-run; do ln -s "$scratch/$paths" "$view/"; done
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

measure() {
  local checkout=$1 dest=$2 side=$3 inputs project
  local -a targets
  inputs=$(guard_inputs "$checkout" "$side")
  for project in comppoly compstark aeneas; do
    mapfile -t targets < <(awk -v p="$project" '$1 == p {print $2}' "$here/guards.txt")
    [ "${#targets[@]}" -gt 0 ] || { echo "no guards specified for $project" >&2; exit 1; }
    echo "guards: $side $project (warm-up and measurement)"
    SCRATCH=$inputs "$tree/bench/validate-part.sh" "$checkout" "$dest" "perf-$project" "${targets[@]}"
  done
  mv "$dest/performance/files" "$dest/"
  rmdir "$dest/performance"
  find "$dest/files" -mindepth 2 -type f ! -name status.jsonl ! -name memory.json ! -name memory-samples.jsonl ! -name trace.jsonl -delete
  find "$dest/files" -mindepth 2 -type l -delete
}

cache=$HOME/.cache/leap/guard-results
mkdir -p "$cache"
suite=$(
  sha256sum < "$here/guards.txt"
  sha256sum < "$here/guard-run.sh"
  sha256sum < "$tree/bench/validate-part.sh"
  sha256sum < "$tree/bench/cgroup-anon-peak.py"
)
cache_key() {
  printf '%s\n' "$1" "$REMOTE_SHARED_GENERATION" "$cpu" "$suite" "$(rustc --version)" "$(nproc)" | sha256sum | cut -d' ' -f1
}
has_reference() {
  local key=$1 project artifact
  for project in comppoly compstark aeneas; do
    for artifact in status.jsonl memory.json memory-samples.jsonl trace.jsonl; do
      [ -s "$cache/$key/files/$project/$artifact" ] || return 1
    done
  done
}
keep_reference() {
  local key=$1 files=$2 stage project
  if has_reference "$key"; then return 0; fi
  rm -rf "$cache/$key"
  stage=$(mktemp -d "$cache/.incoming.XXXXXXXX")
  for project in comppoly compstark aeneas; do
    mkdir -p "$stage/files/$project"
    cp "$files/$project/"{status.jsonl,memory.json,memory-samples.jsonl,trace.jsonl} "$stage/files/$project/"
  done
  mv "$stage" "$cache/$key"
}
key=$(cache_key "$base")
if has_reference "$key"; then
  echo "guards: using the warm reference for ${base:0:12} on $cpu"
  cp -r "$cache/$key" "$out/reference"
else
  if ! git cat-file -e "$base^{commit}" 2>/dev/null; then git fetch -q origin "$base"; fi
  git worktree add -q --detach "$work/base" "$base"
  mkdir -p "$HOME/.cache/leap/guard-target"
  ln -s "$HOME/.cache/leap/guard-target" "$work/base/elab/target"
  echo "guards: building reference ${base:0:12} on $cpu"
  (cd "$work/base/elab" && cargo build --release -q && (cd lean-meta && lake build -q) && { [ ! -e native.sh ] || ./native.sh; }) > "$out/reference-build.log" 2>&1
  measure "$work/base" "$out/reference" reference
  keep_reference "$key" "$out/reference/files"
fi
measure "$tree" "$out" candidate
if [ "$clean" = true ]; then
  keep_reference "$(cache_key "$(git rev-parse HEAD)")" "$out/files"
fi
