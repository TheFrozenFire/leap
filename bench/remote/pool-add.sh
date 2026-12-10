#!/usr/bin/env bash
# pool-add.sh ROLE [ID|new]...: add VMs to ROLE: each ID (a stopped VM, resumed) or a new VM forked from the saved
# snapshot leap-vm-large at ROLE's size. A VM joins pool.tsv only once it is seeded and ready: its disk is local, the
# current generation of the shared data is synced to it (sync_shared, whose setup fetches Mathlib's builds) and a lease's
# checks pass (vm_up). A kernel VM gets its seed from kernel-vm.sh first.
set -uo pipefail
source "$HOME/code/leap/bench/remote/lib.sh"
role=$1
shift
type=large
case $role in worker-xl | validate | deps | daily-xl | closure) type=xlarge ;; esac
add() {
  local id=$1 r
  if [ "$id" = new ]; then
    r=$(boat new --from leap-vm-large --type "$type" --ttl 2592000 --name "leap-$role-$(date +%m%d%H%M%S)-$RANDOM" --json 2>&1 | grep -E '"event":"(created|error)"' | head -1)
    id=$(jq -r '.id // empty' <<< "$r" 2>/dev/null)
    [ -n "$id" ] || { echo "creating a $role VM failed: $r"; return 1; }
    echo "created $id"
  else
    boat resume "$id" --ttl 2592000 --json > /dev/null 2>&1
  fi
  local up=
  for _ in $(seq 180); do
    if vm_ssh_config "$id" > /dev/null 2>&1 && [ "$(vm_ssh_for 30 "$id" 'stat -f -c %T /home/agent' 2>/dev/null)" = ext2/ext3 ]; then
      up=1
      break
    fi
    sleep 20
  done
  [ -n "$up" ] || { echo "$id did not come up within an hour"; return 1; }
  bo extend "$id" --hours 720 > /dev/null
  # Held like a lease while it is set up: a job of the role reading pool.tsv meanwhile does not take it.
  local fd
  exec {fd}>> "$R/lock/$id"
  flock "$fd"
  if [ -n "$(ready_paths "$role")" ]; then
    shared_pin && sync_shared "$id" "$SHARED_PINNED"
    local status=$?
    rm -f "$SR/pins/$$"
    [ "$status" = 0 ] || { echo "$id: syncing the shared data failed; not added"; return 1; }
  fi
  vm_up "$id" "$role" || { echo "$id is not ready for a $role lease; not added"; return 1; }
  (flock 9 && echo "$id $role" >> "$R/pool.tsv") 9>> "$R/pool.lock"
  echo "$id joins as $role"
}
for id in "$@"; do add "$id" & done
wait
