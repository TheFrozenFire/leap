#!/usr/bin/env bash
# probe.sh SHA OUT PART[:MODULE,...]...: a focused run of commit SHA on a validation VM,
# for bisect.py: SHA's elaborator (a plain release build for the one target, -Ctarget-cpu=x86-64-v3 as elab/build.sh,
# without its profile-guided passes, which change instruction counts but not results) and meta-layer image, then each
# validate-part.sh PART (a file build restricted to the MODULEs given). OUT gets the parts' results in validate.sh's
# layout (passes.py reads them) and build.log; exits 3 when SHA does not build, 4 when the pinned generation of the
# shared data has another export format than SHA's exporter writes (lib.sh's shared_format_check; nothing runs). The term part runs on a snapshot built
# by SHA's elaborator (build-meta) when the shared one has other data types.
set -euo pipefail
source "$(dirname "$(readlink -f "$0")")/lib.sh"
repo=$(cd "$REMOTE_DIR/../.." && pwd)
sha=$(git -C "$repo" rev-parse --verify "$1^{commit}")
mkdir -p "$2"
out=$(cd "$2" && pwd)
shift 2
performance_base=
projects=
if [ "${1:-}" = --performance-base ]; then
  performance_base=$(git -C "$repo" rev-parse --verify "$2^{commit}")
  projects=$3
  for project in ${projects//,/ }; do
    case $project in comppoly|compstark|aeneas) ;; *) exit 2 ;; esac
    rm -rf "$out/performance/files/$project" "$out/reference/files/$project"
  done
  shift 3
fi
shared_pin
trap shared_unpin EXIT
shared_format_check "$sha" 2> "$out/vm.log" || exit 4
if [ -n "$performance_base" ] && ! shared_format_check "$performance_base" 2>> "$out/vm.log"; then
  performance_base=
fi
lease_up validate probe >> "$out/vm.log" 2>&1
id=$LEASED
trap 'vm_release "$id"; shared_unpin' EXIT
tree=/home/agent/validate/probe vout=/home/agent/validate/probe-out snaps=/home/agent/validate/probe-snap
partsh=/home/agent/validate/validate-part.sh
vm_tree "$id" "$repo" "$sha" "$tree" /home/agent/code/leap-scratch/probe-target
sync_shared "$id" "$SHARED_PINNED" >> "$out/vm.log" 2>&1
native_objects_get "$id" >> "$out/vm.log" 2>&1
vm_ssh "$id" "touch /home/agent/validate/.native-marker-probe"
echo "shared data generation $SHARED_PINNED" >> "$out/vm.log"
vm_rsync "$id" "$repo/bench/validate-part.sh" "$id:/home/agent/validate/"
vm_ssh "$id" "rm -rf $vout && mkdir -p $vout"
# run_on SECONDS ARG...: the script on stdin with ARGs on the VM, given at most SECONDS.
run_on() {
  local t=$1
  shift
  vm_ssh_for "$t" "$id" bash -s -- "$@"
}
build() {
  run_on 2400 "$1" <<'EOF'
[ ! -e /home/agent/.remote-env ] || . /home/agent/.remote-env
export RUSTFLAGS=-Ctarget-cpu=x86-64-v3
cd "$1/elab" && cargo build --release -q && cd lean-meta && lake build -q
EOF
}
build "$tree" > "$out/build.log" 2>&1 || exit 3

# Match validation's warm guard closure on both revisions on this VM.
reference=/home/agent/validate/probe-reference
base_tree=/home/agent/validate/probe-base
if [ -n "$performance_base" ] && [ "$performance_base" != "$sha" ]; then
  key=$(cat "$repo/bench/file-build/guards.txt" "$repo/bench/validate-part.sh" "$REMOTE_DIR/probe.sh" | sha256sum | cut -d' ' -f1)
  cpu=$(vm_ssh "$id" "grep -m1 '^model name' /proc/cpuinfo" | sha256sum | cut -d' ' -f1)
  cache=$reference/$performance_base-$SHARED_PINNED-$cpu-$key
  need=false
  for project in ${projects//,/ }; do
    if ! vm_ssh "$id" "test -s $cache/files/$project/status.jsonl"; then need=true; fi
  done
  ready=true
  if "$need"; then
    if ! vm_tree "$id" "$repo" "$performance_base" "$base_tree" /home/agent/code/leap-scratch/probe-base-target ||
       ! build "$base_tree" > "$out/reference-build.log" 2>&1; then
      ready=false
    fi
  fi
  for project in ${projects//,/ }; do
    if ! "$ready" && ! vm_ssh "$id" "test -s $cache/files/$project/status.jsonl"; then continue; fi
    targets=$(awk -v p="$project" '$1 == p {print $2}' "$repo/bench/file-build/guards.txt" | paste -sd , -)
    run_on 2700 "$base_tree" "$cache" "$vout" "$partsh" "$project" "$targets" <<'EOF' > "$out/reference-$project.log" 2>&1 || true
set -euo pipefail
[ ! -e /home/agent/.remote-env ] || . /home/agent/.remote-env
tree=$1 cache=$2 out=$3 partsh=$4 project=$5 targets=$6
if [ ! -s "$cache/files/$project/status.jsonl" ]; then
  tmp=$(mktemp -d /tmp/probe-reference.XXXXXXXX)
  trap 'rm -r "$tmp"' EXIT
  "$partsh" "$tree" "$tmp" "perf-$project" ${targets//,/ }
  mkdir -p "$cache/files/$project"
  cp "$tmp/performance/files/$project/"{memory.json,memory-samples.jsonl} "$cache/files/$project/"
  cp "$tmp/performance/files/$project/status.jsonl" "$cache/files/$project/status.tmp"
  mv "$cache/files/$project/status.tmp" "$cache/files/$project/status.jsonl"
fi
mkdir -p "$out/reference/files/$project"
cp "$cache/files/$project/"{status.jsonl,memory.json,memory-samples.jsonl} "$out/reference/files/$project/"
EOF
  done
fi
for spec in "$@"; do
  part=${spec%%:*}
  modules=
  [ "$part" = "$spec" ] || modules=${spec#*:}
  if [[ $part = perf-* ]]; then
    modules=$(awk -v p="${part#perf-}" '$1 == p {print $2}' "$repo/bench/file-build/guards.txt" | paste -sd , -)
  fi
  # ssh joins the remote command's words with spaces, so the modules travel comma-separated.
  run_on 2700 "$tree" "$vout" "$part" "${modules:-,}" "$partsh" "$snaps" <<'EOF' > "$out/part-$part.log" 2>&1 || true
set -uo pipefail
[ ! -e /home/agent/.remote-env ] || . /home/agent/.remote-env
tree=$1 out=$2 part=$3 modules=$4 partsh=$5 snaps=$6
if ! "$partsh" "$tree" "$out" "$part" ${modules//,/ }; then
  if [[ $part = perf-* ]]; then rm -rf "$out/performance/files/${part#perf-}"; fi
fi
if [ "$part" = term ] && grep -q 'rebuild it with build-meta' "$out/term.log"; then
  snap=$snaps/$(md5sum < "$tree/elab/target/release/leap-elab" | cut -c1-16)
  if [ ! -d "$snap" ]; then
    rm -rf "$snaps"; mkdir -p "$snaps"
    cp -a /home/agent/code/leap-scratch/snap/mathlib "$snap.tmp"
    "$tree/elab/target/release/leap-elab" build-meta /home/agent/code/leap-scratch/term-elab/meta "$snap.tmp"
    mv "$snap.tmp" "$snap"
  fi
  rm -rf "$out/term"
  ENV=$snap "$partsh" "$tree" "$out" term
fi
EOF
done
if [ -n "$performance_base" ] && [ "$performance_base" = "$sha" ]; then
  for project in ${projects//,/ }; do
    vm_ssh "$id" "mkdir -p $vout/reference/files/$project; cp $vout/performance/files/$project/{status.jsonl,memory.json,memory-samples.jsonl} $vout/reference/files/$project/" || true
  done
fi
native_objects_put "$id" /home/agent/validate/.native-marker-probe
vm_rsync "$id" -am --include='*/' --include='*.log' --include='gate.jsonl' --include='elab.jsonl' --include='corpus.jsonl' \
  --include='/performance/files/*/status.jsonl' --include='/performance/files/*/memory*.json*' \
  --include='/reference/files/*/status.jsonl' --include='/reference/files/*/memory*.json*' --include='/files/*/status.jsonl' --include='/files/*/memory.json' --include='/files/*/memory-samples.jsonl' --include='/rc-check/*/status.jsonl' --include='/rc-check/*/memory*.json*' --include='/rc-check/*.report' --include='/rc-check-interp/*/status.jsonl' --include='/rc-check-interp/*/memory*.json*' --include='/rc-check-interp/*.report' --include='/interp/*.report' --exclude='*' "$id:$vout/" "$out/"
