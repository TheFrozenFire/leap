#!/usr/bin/env bash
# disk-watch.sh: the free disk of every running Boat VM (the pool's, the workers' own from WORKER-RULES.md's VMs line,
# the kernel team's), run every 10 minutes by disk-watch.timer. A full disk fails every job on the VM and stops Boat's
# snapshots of it, so a VM below LOW GB free is reported: a POST of its owner (the worker, or pool, or kernel), free GB
# and biggest directories to the infra agent's webhook (~/.config/leap-disk-watch/webhook), which messages the owner;
# below CLEAR GB the watch first clears leap-elab's rebuildable caches itself (whole directories, made again on use),
# while no leap-elab runs there. A VM is reported at most once every REPEAT seconds ($R/disk-watch/ID).
set -uo pipefail
source "$(dirname "$(readlink -f "$0")")/lib.sh"
LOW=25 CLEAR=10 REPEAT=7200
hook=$(cat "$HOME/.config/leap-disk-watch/webhook")
mkdir -p "$R/disk-watch"
vms_line=$(grep -m1 '^VMs:' "$HOME/code/leap-scratch/handoff/WORKER-RULES.md")
owner() {
  if awk -v id="$1" '$1 == id {f = 1} END {exit !f}' "$R/pool.tsv"; then echo pool
  elif grep -qx "$1" "$IDLE_STOP" && ! grep -q "$1" <<< "$vms_line"; then echo kernel
  else sed -n "s/.*[:,;] *\([^,;:]*\) $1.*/\1/p" <<< "$vms_line" | sed 's/^ *//'
  fi
}
alerts=()
for id in $( { awk '$1 ~ /^bx_/ {print $1}' "$R/pool.tsv"; worker_vms; cat "$IDLE_STOP"; } | sort -u); do
  [ ! -e "$R/stopped/$id" ] || continue
  case $(vm_state "$id" 2>/dev/null) in running|ready|idle) ;; *) continue ;; esac
  vm_ssh_config "$id" > /dev/null 2>&1 || continue
  free=$(vm_ssh_for 30 "$id" 'df -BG --output=avail /home/agent | tail -1 | tr -dc 0-9' 2>/dev/null) || continue
  [[ $free =~ ^[0-9]+$ ]] && [ "$free" -lt "$LOW" ] || continue
  cleared=false
  if [ "$free" -lt "$CLEAR" ]; then
    vm_ssh_for 600 "$id" 'pgrep -x leap-elab > /dev/null && exit 1
      rm -rf /home/agent/.cache/leap/startup /home/agent/.cache/leap/term-elab /home/agent/.cache/leap/resolver \
        /home/agent/.cache/leap/sets /home/agent/.cache/leap/term-index /home/agent/code/leap-scratch/build-cache /home/agent/leap-cache' \
      2>/dev/null && cleared=true
    free=$(vm_ssh_for 30 "$id" 'df -BG --output=avail /home/agent | tail -1 | tr -dc 0-9' 2>/dev/null || echo "$free")
  fi
  [ -z "$(find "$R/disk-watch/$id" -newermt "-$REPEAT seconds" 2>/dev/null)" ] || continue
  top=$(vm_ssh_for 180 "$id" 'du -xh --max-depth=3 /home/agent /tmp 2> /dev/null | sort -h | tail -12' 2>/dev/null)
  touch "$R/disk-watch/$id"
  alerts+=("$(jq -nc --arg vm "$id" --arg owner "$(owner "$id")" --argjson free "$free" --argjson cleared "$cleared" --arg top "$top" \
    '{vm: $vm, owner: $owner, freeGB: $free, clearedCaches: $cleared, biggest: $top}')")
done
[ ${#alerts[@]} = 0 ] || printf '%s\n' "${alerts[@]}" | jq -sc '{lowDisk: .}' |
  curl -sS -o /dev/null -X POST -H 'content-type: application/json' --data-binary @- "$hook"
