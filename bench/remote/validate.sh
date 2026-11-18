#!/usr/bin/env bash
# remote/validate.sh SHA OUT: bench/validate.sh's suites on commit SHA, with the parts spread over the pool's
# validation VMs (role `validate` in pool.tsv, one lane of parts per VM, each lane leasing its own). Lane 0 builds SHA
# (elab/build.sh and the meta layer's image) and hands the binary and the image to the others, which lease their VMs
# five minutes into the build; each runs its lane's parts with this checkout's validate-part.sh; OUT here gets the
# parts' results and logs, and validate-board.sh's boards and passes.txt, as bench/validate.sh writes them. Run it as
# a systemd user unit.
set -euo pipefail
source "$(dirname "$(readlink -f "$0")")/lib.sh"
repo=$(cd "$REMOTE_DIR/../.." && pwd)
sha=$(git -C "$repo" rev-parse --verify "$1^{commit}")
[ ! -e "$2" ] || { echo "validate.sh: $2 exists" >&2; exit 1; }
mkdir -p "$2"
out=$(cd "$2" && pwd)
echo "$sha" > "$out/revision"
# The parts by lane, run in order; parts joined by + run at once. Lane 0 builds first. The term and verification
# parts take minutes, the file builds 7 to 19 minutes, one at a time on a 16 GB VM; the build gives up after 40
# minutes, a part after 45, and say so. A part that runs out of memory runs again on a VM of its own.
lanes=(
  "term verification-comppoly verification-compstark verification-aeneas files-comppoly"
  "files-aeneas files-compstark"
)
tree=/home/agent/validate/tree
start=$(date +%s)
# One validation reads one generation of the shared data: the lock is held (shared) until every lane has synced it.
shared_read_lock
echo "shared data generation $(shared_generation)" >> "$out/timing.txt"
products=$(mktemp -d)
trap 'rm -rf "$products"' EXIT
elapsed() { echo "$(( $(date +%s) - $1 )) s"; }

# up ID: prepare the leased VM: SHA checked out at $tree, the shared data synced, OUT cleared.
up() {
  local id=$1
  vm_tree "$id" "$repo" "$sha" "$tree" /home/agent/code/leap-scratch/validate-target
  vm_ssh "$id" "rm -rf $out && mkdir -p $out"
  sync_shared "$id" >> "$out/vm-$id.log" 2>&1
  # The parts script is the lane's, so any commit can be validated.
  vm_rsync "$id" "$repo/bench/validate-part.sh" "$id:/home/agent/validate/"
}

# lane I: lease a VM (each lane has its home VM, which keeps its caches warm) and run lane I's parts there; lane 0
# builds first. The VM is released when the lane ends, however it ends.
# lane I [PARTS]: lane I's parts (or PARTS) on a VM it leases for key validate-lane-I.
lane() {
  local i=$1 parts id group part t vtype rerun
  if [ $# -gt 1 ]; then parts=$2; else parts=${lanes[$1]}; fi
  # The other lanes start five minutes into the build, so that a VM's resume overlaps the rest of the build.
  if [ "$i" != 0 ]; then
    until [ -e "$products/built" ] || [ -e "$products/failed" ] ||
      { [ -e "$products/building" ] && [ $(( $(date +%s) - $(stat -c %Y "$products/building") )) -ge 300 ]; }; do sleep 5; done
    [ ! -e "$products/failed" ] || return 0
  fi
  # The shared data's lock is the main process's to release.
  shared_read_unlock
  lease_up validate "validate-lane-$i" >> "$out/vm-lane-$i.log" 2>&1
  id=$LEASED
  # The trap runs after lane returns, when its locals are gone: it gets the id now.
  trap "vm_release $id" EXIT
  up "$id"
  touch "$products/synced-$i"
  vtype=$(bo info "$id" | jq -r .sandbox.type)
  echo "$id ($vtype) up: $(elapsed $start)" >> "$out/timing.txt"
  if [ "$i" = 0 ]; then
    touch "$products/building"
    # The build's target shapes the binary's instructions; its processor does not.
    echo "target $(grep -o 'target-cpu=[a-z0-9]*' "$repo/elab/build.sh" | head -1)" >> "$out/cpus.txt"
    if vm_ssh_for 2400 "$id" ". /home/agent/.remote-env && cd $tree/elab && ./build.sh && cd lean-meta && lake build -q" > "$out/build.log" 2>&1; then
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
  for group in $parts; do
    for part in ${group//+/ }; do
      (
        t=$(date +%s)
        status=0
        oom=$(vm_ssh "$id" "awk '\$1 == \"oom_kill\" {print \$2}' /proc/vmstat")
        vm_ssh_for 2700 "$id" ". /home/agent/.remote-env && grep -m1 'model name' /proc/cpuinfo && /usr/bin/time -f 'peak %M KB, %e s' /home/agent/validate/validate-part.sh $tree $out $part" > "$out/part-$part.log" 2>&1 || status=$?
        cpu=$(sed -n 's/^model name[[:space:]]*: //p' "$out/part-$part.log" | head -1)
        echo "$part on $id ($cpu, $vtype): $(elapsed $t)$([ "$status" != 124 ] || echo ', timed out')" >> "$out/timing.txt"
        echo "$part $cpu, $vtype" >> "$out/cpus.txt"
        [ "$status" != 124 ] || say "validation part $part timed out on $id"
        if [ "$(vm_ssh "$id" "awk '\$1 == \"oom_kill\" {print \$2}' /proc/vmstat")" != "$oom" ]; then
          echo "$part on $id ran out of memory ($vtype); it runs again on a VM of its own" >> "$out/timing.txt"
          say "validation part $part ran out of memory on $id ($vtype); it runs again on a VM of its own"
          echo "$part" >> "$products/oom-$i"
        fi
      ) &
    done
    wait
  done
  # The parts' results that validate-board.sh reads and keeps, and their logs.
  vm_rsync "$id" -am --include='*/' --include='*.log' --include='gate.jsonl' --include='elab.jsonl' --include='corpus.jsonl' \
    --include='/files/*/status.jsonl' --include='/files/*/memory.json' --exclude='*' "$id:$out/" "$out/"
  vm_ssh "$id" "rm -rf $out"
  # Parts that ran out of memory, each again on a VM of its own; its results replace the ones just copied.
  for rerun in $(cat "$products/oom-$i" 2>/dev/null); do
    (lane "oom-$rerun" "$rerun") &
  done
  wait
}

pids=()
for i in "${!lanes[@]}"; do
  (lane "$i") & pids+=($!)
done
# The shared data may change once every lane has synced it, or ended.
for i in "${!lanes[@]}"; do
  until [ -e "$products/synced-$i" ] || ! kill -0 "${pids[$i]}" 2>/dev/null; do sleep 5; done
done
shared_read_unlock
# A builder lane that dies before handing over the build lets the others go.
wait "${pids[0]}" || true
[ -e "$products/built" ] || touch "$products/failed"
for p in "${pids[@]:1}"; do wait "$p" || true; done
echo "total: $(elapsed $start)" >> "$out/timing.txt"
[ -e "$products/built" ] || { say "the build failed; see $out/build.log"; exit 1; }
"$repo/bench/validate-board.sh" "$out"
