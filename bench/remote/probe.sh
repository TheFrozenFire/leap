#!/usr/bin/env bash
# probe.sh SHA OUT PART[:MODULE,...]...: a focused run of commit SHA on a validation slot (a VM, or one of the host's),
# for bisect.py: SHA's elaborator (a plain release build for the one target, -Ctarget-cpu=x86-64-v3 as elab/build.sh,
# without its profile-guided passes, which change instruction counts but not results) and meta-layer image, then each
# validate-part.sh PART (a file build restricted to the MODULEs given). OUT gets the parts' results in validate.sh's
# layout (passes.py reads them) and build.log; exits 3 when SHA does not build. The term part runs on a snapshot built
# by SHA's elaborator (build-meta) when the shared one has other data types.
set -euo pipefail
source "$(dirname "$(readlink -f "$0")")/lib.sh"
repo=$(cd "$REMOTE_DIR/../.." && pwd)
sha=$(git -C "$repo" rev-parse --verify "$1^{commit}")
mkdir -p "$2"
out=$(cd "$2" && pwd)
shift 2
lease_up validate probe > "$out/vm.log" 2>&1
id=$LEASED
trap 'vm_release "$id"' EXIT
if is_host "$id"; then
  # A host slot works in a worktree of its own and on the host's shared data, which it holds (shared) until it ends;
  # the parts write into OUT.
  base=$HOME/code/leap-scratch/validate-host
  tree=$base/probe-$id vout=$out snaps=$base/probe-snap partsh=$repo/bench/validate-part.sh
  mkdir -p "$base/target-probe-$id"
  [ -e "$tree/.git" ] || git -C "$repo" worktree add -q --detach "$tree" "$sha"
  git -C "$tree" checkout -q --detach -f "$sha"
  git -C "$tree" clean -fdq
  ln -sfn "$base/target-probe-$id" "$tree/elab/target"
  shared_read_lock
  echo "shared data generation $(shared_generation)" >> "$out/vm.log"
else
  tree=/home/agent/validate/probe vout=/home/agent/validate/probe-out snaps=/home/agent/validate/probe-snap
  partsh=/home/agent/validate/validate-part.sh
  vm_tree "$id" "$repo" "$sha" "$tree" /home/agent/code/leap-scratch/probe-target
  shared_read_lock
  sync_shared "$id" >> "$out/vm.log" 2>&1
  native_objects_get "$id" >> "$out/vm.log" 2>&1
  vm_ssh "$id" "touch /home/agent/validate/.native-marker-probe"
  echo "shared data generation $(shared_generation)" >> "$out/vm.log"
  shared_read_unlock
  vm_rsync "$id" "$repo/bench/validate-part.sh" "$id:/home/agent/validate/"
  vm_ssh "$id" "rm -rf $vout && mkdir -p $vout"
fi
# run_on SECONDS ARG...: the script on stdin with ARGs on the slot, given at most SECONDS.
run_on() {
  local t=$1
  shift
  if is_host "$id"; then
    timeout "$t" bash -c "source '$REMOTE_DIR/lib.sh'; host_run $id bash -s -- \"\$@\"" _ "$@"
  else
    vm_ssh_for "$t" "$id" bash -s -- "$@"
  fi
}
run_on 2400 "$tree" <<'EOF' > "$out/build.log" 2>&1 || exit 3
[ ! -e /home/agent/.remote-env ] || . /home/agent/.remote-env
cd "$1/elab" && cargo build --release -q && cd lean-meta && lake build -q
EOF
for spec in "$@"; do
  part=${spec%%:*}
  modules=
  [ "$part" = "$spec" ] || modules=${spec#*:}
  # ssh joins the remote command's words with spaces, so the modules travel comma-separated.
  run_on 2700 "$tree" "$vout" "$part" "${modules:-,}" "$partsh" "$snaps" <<'EOF' > "$out/part-$part.log" 2>&1 || true
set -uo pipefail
[ ! -e /home/agent/.remote-env ] || . /home/agent/.remote-env
tree=$1 out=$2 part=$3 modules=$4 partsh=$5 snaps=$6
"$partsh" "$tree" "$out" "$part" ${modules//,/ }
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
native_objects_put "$id" /home/agent/validate/.native-marker-probe
is_host "$id" || vm_rsync "$id" -am --include='*/' --include='*.log' --include='gate.jsonl' --include='elab.jsonl' --include='corpus.jsonl' \
  --include='/files/*/status.jsonl' --include='/files/*/memory.json' --include='/files/*/memory-samples.jsonl' --include='/rc-check/*/status.jsonl' --include='/rc-check/*/memory*.json*' --include='/rc-check/*.report' --include='/rc-check-interp/*/status.jsonl' --include='/rc-check-interp/*/memory*.json*' --include='/rc-check-interp/*.report' --include='/interp/*.report' --exclude='*' "$id:$vout/" "$out/"
