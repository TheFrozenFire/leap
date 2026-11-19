#!/usr/bin/env bash
# refill.sh ROLE: one new VM for ROLE: forked from the saved snapshot leap-vm-large (a large VM with the shared data)
# at ROLE's size, seeded for the kernel role, checked as a lease checks it, then added to pool.tsv;
# deleted when it does not come up. The lane (watch-main.sh, lib.sh's refill_pool) runs it while ROLE has fewer Boat
# VMs than targets.tsv asks for.
set -uo pipefail
source "$(dirname "$(readlink -f "$0")")/lib.sh"
role=$1
log=$R/refill.log
r=$(boat new --from leap-vm-large --type "$(role_type "$role")" --name "leap-$role-$(date +%m%d%H%M%S)" --json 2>&1 | grep -E '"event":"(created|error)"' | head -1)
id=$(jq -r '.id // empty' <<< "$r" 2>/dev/null)
[ -n "$id" ] || { echo "$(date -u +%FT%TZ) $role: creating a VM failed: $(jq -r '.error // empty' <<< "$r" 2>/dev/null | cut -c1-120)" >> "$log"; exit 1; }
echo "$(date -u +%FT%TZ) $role: created $id" >> "$log"
if (
  export REMOTE_STATE=$R/refill-state
  mkdir -p "$REMOTE_STATE"
  source "$REMOTE_DIR/lib.sh"
  if [ "$role" = kernel ]; then
    "$REMOTE_DIR/kernel-vm.sh" "$id" || exit 1
  fi
  vm_up "$id" "$role"
) >> "$log" 2>&1; then
  cp "$R/refill-state/ssh/$id" "$R/ssh/$id"
  ( flock 9; echo "$id $role" >> "$R/pool.tsv" ) 9>> "$R/pool.lock"
  vm_release "$id"
  echo "$(date -u +%FT%TZ) $role: $id is in the pool" >> "$log"
else
  boat delete "$id" --yes --json > /dev/null 2>&1
  echo "$(date -u +%FT%TZ) $role: $id did not come up; deleted" >> "$log"
  exit 1
fi
