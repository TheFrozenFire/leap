#!/usr/bin/env bash
# remote/validate.sh SHA OUT: bench/validate.sh's suites on commit SHA, with the parts spread over the pool's
# validation VMs (role `validate` in pool.tsv, one lane of parts per VM, in pool order). All VMs start at once; the
# first builds SHA (elab/build.sh and the meta layer's image) and hands the binary and the image to the others; each
# runs its lane's parts with this checkout's validate-part.sh; OUT here gets the parts' results and logs, and validate-board.sh's
# boards and passes.txt, as bench/validate.sh writes them. Run it as a systemd user unit.
set -euo pipefail
source "$(dirname "$(readlink -f "$0")")/lib.sh"
repo=$(cd "$REMOTE_DIR/../.." && pwd)
sha=$(git -C "$repo" rev-parse --verify "$1^{commit}")
[ ! -e "$2" ] || { echo "validate.sh: $2 exists" >&2; exit 1; }
mkdir -p "$2"
out=$(cd "$2" && pwd)
echo "$sha" > "$out/revision"
# The parts by lane; the first lane's VM builds first. The file builds take longest.
lanes=(
  "term verification-comppoly verification-compstark verification-aeneas"
  "files-aeneas"
  "files-compstark"
  "files-comppoly"
)
mapfile -t vms < <(pool validate)
[ ${#vms[@]} -ge ${#lanes[@]} ] || { say "need ${#lanes[@]} validate VMs, pool.tsv has ${#vms[@]}"; exit 1; }
tree=/home/agent/validate/tree
start=$(date +%s)
products=$(mktemp -d)
# However the run ends, no validation VM is left running.
trap 'rm -rf "$products"; for id in "${vms[@]}"; do bo stop "$id" > /dev/null; done' EXIT
elapsed() { echo "$(( $(date +%s) - $1 )) s"; }

# up ID: lease, resume and prepare one VM: SHA checked out at $tree, the shared data synced, OUT cleared.
up() {
  local id=$1
  exec {fd}>> "$R/lock/$id"
  flock "$fd"
  vm_up "$id" > "$out/vm-$id.log" 2>&1
  GIT_SSH_COMMAND="ssh -F $R/ssh/$id" git -C "$repo" push -q -f "$id:/home/agent/code/leap" "$sha:refs/remote-run/validate"
  vm_ssh "$id" bash -s -- "$tree" "$out" <<'EOF'
set -euo pipefail
tree=$1 out=$2
[ -e "$tree/.git" ] || git -C /home/agent/code/leap worktree add -q --detach "$tree" refs/remote-run/validate
git -C "$tree" checkout -q --detach -f refs/remote-run/validate
git -C "$tree" clean -fdq
# The release builds' artifacts persist across runs, as on the host.
mkdir -p /home/agent/code/leap-scratch/validate-target
ln -sfn /home/agent/code/leap-scratch/validate-target "$tree/elab/target"
rm -rf "$out"; mkdir -p "$out"
EOF
  sync_shared "$id" >> "$out/vm-$id.log" 2>&1
  # The parts script is the lane's, so any commit can be validated.
  vm_rsync "$id" "$repo/bench/validate-part.sh" "$id:/home/agent/validate/"
}

builder=${vms[0]}
lane() {
  local i=$1 id=${vms[$1]} part t
  up "$id"
  echo "$id up: $(elapsed $start)" >> "$out/timing.txt"
  if [ "$id" = "$builder" ]; then
    if vm_ssh "$id" ". /home/agent/.remote-env && cd $tree/elab && ./build.sh && cd lean-meta && lake build -q" > "$out/build.log" 2>&1; then
      vm_rsync "$id" -a "$id:$tree/elab/target/release/leap-elab" "$products/"
      vm_rsync "$id" -a "$id:$tree/elab/lean-meta/.lake" "$products/"
      touch "$products/built"
    else
      touch "$products/failed"
    fi
    echo "build: $(elapsed $start)" >> "$out/timing.txt"
  else
    until [ -e "$products/built" ] || [ -e "$products/failed" ]; do sleep 5; done
    [ -e "$products/built" ] || return 0
    vm_ssh "$id" "mkdir -p $tree/elab/target/release"
    vm_rsync "$id" -a "$products/leap-elab" "$id:$tree/elab/target/release/"
    vm_rsync "$id" -a --delete "$products/.lake" "$id:$tree/elab/lean-meta/"
  fi
  [ -e "$products/built" ] || return 0
  for part in ${lanes[$i]}; do
    t=$(date +%s)
    vm_ssh "$id" ". /home/agent/.remote-env && grep -m1 'model name' /proc/cpuinfo && /usr/bin/time -f 'peak %M KB, %e s' /home/agent/validate/validate-part.sh $tree $out $part" > "$out/part-$part.log" 2>&1 || true
    echo "$part on $id: $(elapsed $t)" >> "$out/timing.txt"
  done
  # The parts' results that validate-board.sh reads and keeps, and their logs.
  vm_rsync "$id" -am --include='*/' --include='*.log' --include='gate.jsonl' --include='elab.jsonl' --include='corpus.jsonl' \
    --include='/files/*/status.jsonl' --include='/files/*/memory.json' --exclude='*' "$id:$out/" "$out/"
  vm_ssh "$id" "rm -rf $out"
  bo stop "$id" > /dev/null
}

pids=()
for i in "${!lanes[@]}"; do
  lane "$i" & pids+=($!)
done
# A builder lane that dies before handing over the build lets the others go.
wait "${pids[0]}" || true
[ -e "$products/built" ] || touch "$products/failed"
for p in "${pids[@]:1}"; do wait "$p" || true; done
echo "total: $(elapsed $start)" >> "$out/timing.txt"
[ -e "$products/built" ] || { say "the build failed; see $out/build.log"; exit 1; }
"$repo/bench/validate-board.sh" "$out"
