#!/usr/bin/env bash
# probe.sh SHA OUT PART[:MODULE,...]...: a focused run of commit SHA on a validation VM, for bisect.py: SHA's elaborator
# (a plain release build for the one target, -Ctarget-cpu=x86-64-v3 as elab/build.sh, without its profile-guided passes,
# which change instruction counts but not results) and meta-layer image, then each validate-part.sh PART (a file build
# restricted to the MODULEs given). OUT gets the parts' results in validate.sh's layout (passes.py reads them) and
# build.log; exits 3 when SHA does not build. The term part runs on a snapshot built by SHA's elaborator (build-meta)
# when the shared one has other data types.
set -euo pipefail
source "$(dirname "$(readlink -f "$0")")/lib.sh"
repo=$(cd "$REMOTE_DIR/../.." && pwd)
sha=$(git -C "$repo" rev-parse --verify "$1^{commit}")
mkdir -p "$2"
out=$(cd "$2" && pwd)
shift 2
tree=/home/agent/validate/probe
vout=/home/agent/validate/probe-out
REMOTE_PRIORITY=1 lease_up validate probe > "$out/vm.log" 2>&1
id=$LEASED
trap 'vm_release "$id"' EXIT
vm_tree "$id" "$repo" "$sha" "$tree" /home/agent/code/leap-scratch/probe-target
shared_read_lock
sync_shared "$id" >> "$out/vm.log" 2>&1
echo "shared data generation $(shared_generation)" >> "$out/vm.log"
shared_read_unlock
vm_rsync "$id" "$repo/bench/validate-part.sh" "$id:/home/agent/validate/"
vm_ssh_for 2400 "$id" ". /home/agent/.remote-env && cd $tree/elab && cargo build --release -q && cd lean-meta && lake build -q" > "$out/build.log" 2>&1 || exit 3
vm_ssh "$id" "rm -rf $vout && mkdir -p $vout"
for spec in "$@"; do
  part=${spec%%:*}
  modules=
  [ "$part" = "$spec" ] || modules=${spec#*:}
  # ssh joins the remote command's words with spaces, so the modules travel comma-separated.
  vm_ssh_for 2700 "$id" bash -s -- "$tree" "$vout" "$part" "${modules:-,}" <<'EOF' > "$out/part-$part.log" 2>&1 || true
set -uo pipefail
. /home/agent/.remote-env
tree=$1 out=$2 part=$3 modules=$4
/home/agent/validate/validate-part.sh "$tree" "$out" "$part" ${modules//,/ }
if [ "$part" = term ] && grep -q 'rebuild it with build-meta' "$out/term.log"; then
  snap=/home/agent/validate/probe-snap/$(md5sum < "$tree/elab/target/release/leap-elab" | cut -c1-16)
  if [ ! -d "$snap" ]; then
    rm -rf /home/agent/validate/probe-snap; mkdir -p /home/agent/validate/probe-snap
    cp -a /home/agent/code/leap-scratch/snap/mathlib "$snap.tmp"
    "$tree/elab/target/release/leap-elab" build-meta /home/agent/code/leap-scratch/term-elab/meta "$snap.tmp"
    mv "$snap.tmp" "$snap"
  fi
  rm -rf "$out/term"
  ENV=$snap /home/agent/validate/validate-part.sh "$tree" "$out" term
fi
EOF
done
vm_rsync "$id" -am --include='*/' --include='*.log' --include='gate.jsonl' --include='elab.jsonl' --include='corpus.jsonl' \
  --include='/files/*/status.jsonl' --include='/rc-check/*/status.jsonl' --include='/rc-check/*.report' --exclude='*' "$id:$vout/" "$out/"
