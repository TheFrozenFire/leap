#!/usr/bin/env bash
# disk-watch.sh: the free disk of every running Boat VM (the pool's, the workers' own from WORKER-RULES.md's VMs line,
# the kernel team's), run every 10 minutes by disk-watch.timer. A full disk fails every job on the VM and stops Boat's
# snapshots of it, so a VM below LOW GB free is reported: a POST of its owner (the worker, or pool, or kernel), free GB
# and biggest directories to the infra agent's webhook (~/.config/leap-disk-watch/webhook), which messages the owner.
# Before that, the watch clears leap-elab's rebuildable caches there itself (CACHES: whole directories, made again on
# use; its native objects stay, whose compilation takes minutes), between jobs: while it holds every slot's lease lock
# of the VM (a pool VM's slots, a worker's own VM's) and no leap or leap-elab runs there. A VM it cleared is reported
# too, so that its owner hears what went. A VM is reported at most once every REPEAT seconds ($R/disk-watch/ID).
set -uo pipefail
source "$(dirname "$(readlink -f "$0")")/lib.sh"
LOW=25 REPEAT=7200
CACHES="/home/agent/.cache/leap/startup /home/agent/.cache/leap/term-elab /home/agent/.cache/leap/resolver
  /home/agent/.cache/leap/sets /home/agent/.cache/leap/term-index /home/agent/.cache/leap/snapshots
  /home/agent/.cache/leap/projects /home/agent/.cache/leap/prepared /home/agent/.cache/leap/artifacts
  /home/agent/code/leap-scratch/build-cache /home/agent/leap-cache"
hook=$(cat "$HOME/.config/leap-disk-watch/webhook")
mkdir -p "$R/disk-watch"
vms_line=$(grep -m1 '^VMs:' "$HOME/code/leap/agents/WORKER-RULES.md")
owner() {
  if awk -v id="$1" '$1 == id {f = 1} END {exit !f}' "$R/pool.tsv"; then echo pool
  elif grep -qx "$1" "$IDLE_STOP" && ! grep -q "$1" <<< "$vms_line"; then echo kernel
  else sed -n "s/.*[:,;] *\([^,;:]*\) $1.*/\1/p" <<< "$vms_line" | sed 's/^ *//'
  fi
}
# between_jobs ID CMD...: CMD while this holds every slot's lease lock of VM ID; status 1 without running it when a lease
# holds one.
between_jobs() {
  local id=$1 s lock fd fds=() status
  shift
  for s in $(if awk -v id="$id" '$1 == id {f = 1} END {exit !f}' "$R/pool.tsv"; then vm_slots "$id"; else echo $OWN_SLOTS; fi); do
    lock=$R/lock/$id
    [ "$s" = 0 ] || lock+=.$s
    exec {fd}>> "$lock"
    if ! flock -n "$fd"; then
      exec {fd}>&-
      for fd in "${fds[@]}"; do exec {fd}>&-; done
      return 1
    fi
    fds+=("$fd")
  done
  "$@"
  status=$?
  for fd in "${fds[@]}"; do exec {fd}>&-; done
  return $status
}
clear_caches() {
  vm_ssh_for 600 "$1" "pgrep -x leap-elab > /dev/null || pgrep -x leap > /dev/null && exit 1
    du -csh $(echo $CACHES) 2> /dev/null | tail -1 | cut -f1; rm -rf $(echo $CACHES)"
}
alerts=()
for id in $( { awk '$1 ~ /^bx_/ {print $1}' "$R/pool.tsv"; worker_vms; cat "$IDLE_STOP"; } | sort -u); do
  [ ! -e "$R/stopped/$id" ] || continue
  case $(vm_state "$id" 2>/dev/null) in running|ready|idle) ;; *) continue ;; esac
  vm_ssh_config "$id" > /dev/null 2>&1 || continue
  free=$(vm_ssh_for 30 "$id" 'df -BG --output=avail /home/agent | tail -1 | tr -dc 0-9' 2>/dev/null) || continue
  [[ $free =~ ^[0-9]+$ ]] && [ "$free" -lt "$LOW" ] || continue
  cleared=
  if cleared=$(between_jobs "$id" clear_caches "$id" 2> /dev/null); then
    free=$(vm_ssh_for 30 "$id" 'df -BG --output=avail /home/agent | tail -1 | tr -dc 0-9' 2>/dev/null || echo "$free")
  fi
  [ -z "$(find "$R/disk-watch/$id" -newermt "-$REPEAT seconds" 2>/dev/null)" ] || continue
  top=$(vm_ssh_for 180 "$id" 'du -xh --max-depth=3 /home/agent /tmp 2> /dev/null | sort -h | tail -12' 2>/dev/null)
  touch "$R/disk-watch/$id"
  alerts+=("$(jq -nc --arg vm "$id" --arg owner "$(owner "$id")" --argjson free "$free" --arg cleared "$cleared" --arg top "$top" \
    '{vm: $vm, owner: $owner, freeGB: $free, clearedCaches: $cleared, biggest: $top}')")
done
[ ${#alerts[@]} = 0 ] || printf '%s\n' "${alerts[@]}" | jq -sc '{lowDisk: .}' |
  curl -sS -o /dev/null -X POST -H 'content-type: application/json' --data-binary @- "$hook"
