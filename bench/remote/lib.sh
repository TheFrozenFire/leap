# Host-side functions of the Boat VM pool, sourced by remote-run and the remote validation. State lives in
# $R = ~/code/leap-scratch/remote: pool.tsv (one line per VM: id, role), lock/ID (held for the length of a lease),
# ssh/ID (the ssh_config of the VM's current machine), shared/ID (the generation of the shared data last synced to it)
# and affinity/ (the VM a checkout last ran on).
R=${REMOTE_STATE:-$HOME/code/leap-scratch/remote}
REMOTE_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
mkdir -p "$R/lock" "$R/ssh" "$R/shared" "$R/affinity"

# A lease ends with the VM due to stop after this many seconds without the next lease.
IDLE_TTL=600
# A validation lane's home VM stays up this long after its lease, so that the next validation (one per head of main) finds it warm.
WARM_TTL=5400
# The longest a leased VM runs before Boat stops it, should its lease never end.
LEASE_HOURS=12

# Leases are refused once the compute credit left (the plan's included compute plus purchased credit packs) falls
# below this many dollars, so that no running job loses its VM for want of compute; below BUDGET_WARN, budget_warn
# says so once, in time to add credits.
BUDGET_FLOOR=15
BUDGET_WARN=30

say() { echo "remote: $*" >&2; }

# bo ARGS...: `boat ARGS... --json`, retried while the API fails (it has bursts of errors and timeouts).
bo() {
  local i r
  for i in $(seq 20); do
    if r=$(boat "$@" --json 2>&1) && ! jq -e 'select(type == "object" and .event == "error")' <<< "$r" > /dev/null 2>&1; then
      printf '%s\n' "$r"
      return 0
    fi
    sleep $((i * 3))
  done
  say "boat $* failed: $r"
  return 1
}

# boat_answers: whether Boat's API answers now (one try): a VM that failed while it does not was not at fault.
boat_answers() {
  local r
  r=$(timeout 60 boat limits --json 2>&1) && ! jq -e 'select(type == "object" and .event == "error")' <<< "$r" > /dev/null 2>&1
}

# budget_left: dollars of compute credit left: the plan's included compute this billing period plus credit packs.
budget_left() { bo limits | jq '.creditBalanceSeconds / .creditSecondsPerDollar | floor'; }

budget_check() {
  local left
  left=$(budget_left)
  [ "$left" -ge "$BUDGET_FLOOR" ] || { say "only \$$left of compute credit is left; no VM starts"; return 1; }
}

vm_state() { bo info "$1" | jq -r .sandbox.state; }

# role_type ROLE: the VM size ROLE runs on: `large` (16 GB), which workers' focused jobs, the validation's parts and the
# kernel session's builds fit; `worker-xl` (REMOTE_TYPE=xlarge) is for workers' jobs that do not.
role_type() { case $1 in worker-xl) echo xlarge ;; *) echo large ;; esac; }

# The host's slots in the pool (ids host-*): each runs one job in place on the host, in a slice with a memory cap, so
# that the host's own sessions keep room: host-1 and host-2 for compile checks (role `check`, remote-run's
# REMOTE_BUILD=check) in leap.slice, host-k1 and host-k2 for the kernel session's in kp.slice. A lease takes a free host
# slot before any VM. Jobs that read the shared data run on VMs: a job in place reads the host's working copy of it,
# which a regeneration changes under it, not a published generation (shared_pin).
is_host() { [[ $1 == host-* ]]; }
host_slice() { case $1 in host-k*) echo kp.slice ;; *) echo leap.slice ;; esac; }
host_memory() { case $1 in host-k*) echo 10G ;; *) echo 14G ;; esac; }
# host_jobs SLOT: parallel Lean and cargo jobs, matching kp.slice's 6-CPU quota so throttled jobs don't pile onto the load.
host_jobs() { case $1 in host-k*) echo 6 ;; *) nproc ;; esac; }

# host_run SLOT CMD...: CMD in the slot's slice and memory cap, at the slices' normal CPU weight; inside, heavy-run and
# systemd-run run their command directly (the slot is the job's budget), and builds are for the one target.
host_run() {
  local slot=$1
  shift
  # The scope is named after the slot and the calling process (remote-$slot-$$-…), so that the caller can stop it: a
  # scope outlives the process that started it.
  REMOTE_HOST_SLOT=$slot PATH="$REMOTE_DIR/host-bin:$PATH" RUSTFLAGS=${RUSTFLAGS:--Ctarget-cpu=x86-64-v3} \
    LEAN_NUM_THREADS="$(host_jobs "$slot")" CARGO_BUILD_JOBS="$(host_jobs "$slot")" \
    /usr/bin/systemd-run --user --scope -q --collect --unit="remote-$slot-$$-$(date +%s%N)" --slice="$(host_slice "$slot")" -p MemoryMax="$(host_memory "$slot")" \
    -p MemorySwapMax=0 "$@"
}

# seed_paths ROLE: what a VM of ROLE must have on its disk: the leap clone and the toolchains, and the shared data
# (with Mathlib's build) or, for the kernel role, kernel-vm.sh's seed (kernel-vm.sh itself brings a VM up as
# `kernel-seed`). The regress suite's data (KERNEL_DATA) is not part of it: every kernel job syncs it first.
seed_paths() {
  echo /home/agent/code/leap/.git /home/agent/.elan/toolchains/leanprover--lean4---v4.35.0 /home/agent/.cargo/bin/cargo
  case $1 in
    kernel-seed) ;;
    kernel) echo /home/agent/rk-lake/artifacts /home/agent/code/aeneas-pp/bin/aeneas /home/agent/code/aeneas-pp/charon/bin/charon \
      /home/agent/code/con-leche \
      /home/agent/bench/arena/_build/tests/mathlib.ndjson ;;
    *) echo /home/agent/code/leap-scratch/term-elab/run2/corpus.jsonl /home/agent/code/leap-scratch/verif-elab/corpus.jsonl \
      /home/agent/code/leap-scratch/snap/mathlib /home/agent/code/leap-scratch/ml-check/.lake/build/lib/lean/Mathlib.olean ;;
  esac
}

# ready_paths ROLE: what vm-setup.sh repairs and a job of ROLE needs: for the roles with the shared data, Mathlib's
# build in the term-elab checkout and in each of the three projects.
ready_paths() {
  case $1 in
    kernel|kernel-seed) ;;
    *) local s=/home/agent/code/leap-scratch
      echo $s/ml-check/.lake/build/lib/lean/Mathlib.olean $s/projects/CompPoly/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean \
        $s/projects/CompStark/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean \
        $s/aeneas-lib/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ;;
  esac
}

# vm_up ID ROLE: resume VM ID if it is not running (as ROLE's size), push its auto-stop out for the lease, wait for its disk, write its
# ssh_config, check its seed, and run vm-setup.sh on it (perf counters, job environment). Fails, saying why, for a VM
# Boat reports broken (state `error`), one that does not come up within the bounds below, and one whose disk is not
# seeded; returns 2 while Boat has no machine to resume it on. Health `degraded` is not broken: Boat's tunnel to the VM
# is down, and the ssh below, which goes to the VM's direct address, decides.
vm_up() {
  local id=$1 role=$2 type info state health cur r resized=
  type=$(role_type "$role")
  for _ in $(seq 100); do
    info=$(bo info "$id") || return 1
    state=$(jq -r .sandbox.state <<< "$info")
    health=$(jq -r .sandbox.health <<< "$info")
    case $state/$health in
      error/*) say "$id is broken: state $state, health $health: $(jq -r '.sandbox.error // .sandbox.healthReason // ""' <<< "$info")"; return 1 ;;
      ready/*|idle/*|running/*)
        # A VM changes size only on resume: one leased while it runs at another size than its role's (kept busy, it
        # never stops) is stopped, and resumed below at the role's size.
        cur=$(jq -r .sandbox.type <<< "$info")
        # (Once: a resume that could not change its size, its data too big for the role's disk, leaves it as it is.)
        [ "$cur" = "$type" ] || [ -n "$resized" ] && break
        say "$id runs as $cur, its role $role as $type: stopping it to resume it at that size"
        bo stop "$id" > /dev/null || return 1
        sleep 10
        continue ;;
      stopped/*|archived/*)
        budget_check || return 1
        cur=$(jq -r .sandbox.type <<< "$info")
        r=
        if [ "$cur" != "$type" ]; then
          resized=1
          # A VM changes size on resume, when its data fits the new size's disk.
          if ! r=$(boat resume "$id" --type "$type" --ttl "$((LEASE_HOURS * 3600))" --json 2>&1); then
            # A VM whose data does not fit its role's disk can never take that size: it leaves the pool (refill_pool
            # forks a VM of the role's size in its place) instead of being stopped and resumed at its size each lease.
            if grep -q 'does not fit' <<< "$r"; then
              quarantine "$id" "runs as $cur, and its data does not fit a $type disk: $(jq -r '.error // empty' <<< "$r" 2>/dev/null | cut -c1-120)"
              return 1
            fi
            say "$id stays $cur: resuming it as $type failed: $(jq -r '.error // empty' <<< "$r" 2>/dev/null | cut -c1-160)"
            r=$(boat resume "$id" --ttl "$((LEASE_HOURS * 3600))" --json 2>&1) || true
          fi
        else
          r=$(boat resume "$id" --ttl "$((LEASE_HOURS * 3600))" --json 2>&1) || true
        fi
        # Boat out of machines is no fault of the VM: the caller waits and tries again.
        if grep -qi 'capacity' <<< "$r"; then say "Boat has no machine to resume $id on: $(jq -r '.error // empty' <<< "$r" 2>/dev/null | cut -c1-120)"; return 2; fi ;;
      *) sleep 3 ;;
    esac
  done
  case $state in ready|idle|running) ;; *) say "$id did not start: state $state"; return 1 ;; esac
  bo extend "$id" --hours "$LEASE_HOURS" > /dev/null || return 1
  vm_ssh_config "$id" || return 1
  # A resumed machine downloads the disk in the background and swaps directories in place when done, under any
  # process working in them, so jobs start once it is hydrated (a resume within 10 minutes of the stop keeps the
  # machine and is hydrated at once).
  # Boat's downloads of a disk take 5 minutes on a good day and over half an hour on a bad one; say so while waiting.
  local m
  for m in $(seq 0 5 40); do
    vm_ssh "$id" 'for _ in $(seq 60); do [ "$(stat -f -c %T /home/agent)" = ext2/ext3 ] && exit 0; sleep 5; done; exit 1' && break
    [ "$m" != 40 ] || { say "$id: no ssh, or its disk did not come up in 45 minutes"; return 1; }
    say "$id: its disk is still downloading ($((m + 5)) minutes)"
  done
  # A VM whose disk lost its seed (the leap clone, the toolchains, the shared data with Mathlib's build) is no use to a
  # job; the shared data's sync record on the host would not notice.
  local missing
  missing=$(vm_ssh "$id" "for f in $(seed_paths "$role" | tr '\n' ' '); do [ -e \$f ] || echo \$f; done") ||
    { say "$id: no ssh for the seed check"; return 1; }
  [ -z "$missing" ] || { say "$id is not seeded: missing $(echo $missing)"; return 1; }
  vm_prepare_disk "$id" "$role" || return 1
  # What a job runs must run: the toolchains' commands, and for the roles with the shared data Mathlib's builds.
  missing=$(vm_ssh "$id" ". /home/agent/.remote-env && cd /home/agent/code/leap/elab/lean-meta && for c in lake lean cargo rustc; do \$c --version > /dev/null 2>&1 || echo \$c; done
    for f in $(ready_paths "$role" | tr '\n' ' '); do [ -e \$f ] || echo \$f; done") || { say "$id: no ssh for the check after setup"; return 1; }
  [ -z "$missing" ] || { say "$id is not ready after setup: $(echo $missing)"; return 1; }
}

# vm_prune_worktrees ID: remove VM ID's checkouts whose path no longer exists on the host (nothing runs in them again,
# and their builds take most of a disk): the worktrees of its clone, which remote-run makes at the callers' paths, and
# the directories under ~/kp-wt.
vm_prune_worktrees() {
  local id=$1 checkouts p gone=()
  checkouts=$(vm_ssh "$id" 'git -C /home/agent/code/leap worktree list --porcelain | sed -n "s/^worktree //p"
      ls -d /home/agent/kp-wt/*/ 2> /dev/null | sed "s|/\$||"') || { say "$id: could not list its checkouts"; return 1; }
  for p in $checkouts; do
    case $p in /home/agent/code/leap) ;; /home/agent/?*) [ -e "$p" ] || gone+=("$p") ;; esac
  done
  [ "${#gone[@]}" = 0 ] || vm_ssh "$id" "rm -rf -- $(printf '%q ' "${gone[@]}") && git -C /home/agent/code/leap worktree prune" ||
    { say "$id: could not remove its checkouts of deleted worktrees"; return 1; }
}

# Remove the VM's checkouts of deleted worktrees, and on a kernel VM supply the host's current kernel cache working set,
# before setup trims the disk.
vm_prepare_disk() {
  local id=$1 role=$2
  vm_prune_worktrees "$id" || return 1
  if [ "$role" = kernel ]; then
    [ -n "$(find "$R/rk-keep.txt" -mmin -60 2>/dev/null)" ] || python3 "$REMOTE_DIR/rk-keep.py" "$R/rk-keep.txt" || return 1
    # A disk too full for the list first loses its least recently used kernel build.
    vm_rsync "$id" -a "$R/rk-keep.txt" "$id:/home/agent/rk-lake/.keep" 2> /dev/null ||
      { vm_ssh "$id" 'rm -rf "$(ls -td /home/agent/kp-wt/*/kernel/verification/aeneas/lean/.lake/build | tail -1)"' &&
        vm_rsync "$id" -a "$R/rk-keep.txt" "$id:/home/agent/rk-lake/.keep"; } || { say "$id: could not hand over the cache's keep list"; return 1; }
  fi
  vm_setup "$id"
}

# vm_setup ID: run vm-setup.sh on VM ID (which also frees disk space by removing what can be made again), and fail,
# saying so, when it has less than FREE_MIN_GB free after that.
FREE_MIN_GB=35
vm_setup() {
  local id=$1
  vm_ssh "$id" "SHARED_ROOTS='$(sed -n 's|^+ /\([^/]*\)/.*|\1|p' "$REMOTE_DIR/shared.filter" | sort -u | tr '\n' ' ')' CACHED_PACKAGES='$(sed -n 's|^- .lake/packages/\([^/]*\)/.lake/build$|\1|p' "$REMOTE_DIR/shared.filter" | tr '\n' ' ')' bash -s" < "$REMOTE_DIR/vm-setup.sh" >&2 ||
    { say "$id: vm-setup.sh failed"; return 1; }
  vm_disk_has_room "$id"
}

vm_disk_has_room() {
  local id=$1 free
  free=$(vm_ssh "$id" "df -BG --output=avail /home/agent | tail -1 | tr -dc 0-9") || { say "$id: no ssh for the disk check"; return 1; }
  [[ $free =~ ^[0-9]+$ ]] || { say "$id: could not read its free disk space"; return 1; }
  [ "$free" -ge "$FREE_MIN_GB" ] || { say "$id has $free GB of disk free, below the $FREE_MIN_GB GB lease minimum"; return 1; }
}

# The native code objects leap-elab compiles (~/.cache/leap/native/objects) are content-addressed and each written once
# by rename, so a copy from any machine is valid: the pool shares them through the host's store. A VM gets the host's
# objects used in the last three days before it works (native_objects_get, skipped while the store is as at its last
# copy there) and gives back those it made (native_objects_put).
NATIVE_OBJECTS=$HOME/.cache/leap/native/objects
native_objects_get() {
  local id=$1 sig list
  ! is_host "$id" || return 0
  mkdir -p "$NATIVE_OBJECTS"
  sig="$(ls "$NATIVE_OBJECTS" | wc -l) $(find "$NATIVE_OBJECTS" -maxdepth 1 -name '*.o' -printf '%T@\n' | sort -n | tail -1)"
  [ "$(cat "$R/shared/$id-native" 2>/dev/null)" != "$sig" ] || return 0
  list=$(mktemp)
  (cd "$NATIVE_OBJECTS" && find . -maxdepth 1 -name '*.o' \( -atime -3 -o -mtime -3 \) -printf '%f\n') > "$list"
  vm_ssh "$id" "mkdir -p /home/agent/leap-cache/native/objects" &&
    vm_rsync "$id" -a --ignore-existing --files-from="$list" "$NATIVE_OBJECTS/" "$id:/home/agent/leap-cache/native/objects/" &&
    echo "$sig" > "$R/shared/$id-native"
  rm -f "$list"
}
# native_objects_put ID MARKER: the objects VM ID made since its file MARKER (a path there), into the host's store.
native_objects_put() {
  local id=$1 marker=$2 list
  ! is_host "$id" || return 0
  list=$(mktemp)
  vm_ssh "$id" "cd /home/agent/leap-cache/native/objects 2> /dev/null && find . -maxdepth 1 -name '*.o' -newer $marker -printf '%f\n' || true" > "$list" &&
    { [ ! -s "$list" ] || vm_rsync "$id" -a --ignore-existing --files-from="$list" "$id:/home/agent/leap-cache/native/objects/" "$NATIVE_OBJECTS/"; } ||
    say "could not copy $id's new native objects to the host"
  rm -f "$list"
}

# vm_failed ID REASON: record that VM ID failed a job through no fault of the job (a dropped connection, a failed
# preparation, a crash); a second failure within a day moves it to quarantine.
vm_failed() {
  ! is_host "$1" || return 0
  mkdir -p "$R/failures"
  echo "$(date +%s) $2" >> "$R/failures/$1"
  [ "$(awk -v t=$(( $(date +%s) - 86400 )) '$1 >= t' "$R/failures/$1" | wc -l)" -lt 2 ] || quarantine "$1" "failed twice within a day: $2"
}

# quarantine ID REASON: take VM ID out of the pool (pool.tsv) into quarantine.tsv, with REASON, so that no lease
# picks it until someone repairs it and moves its line back.
quarantine() {
  (
    flock 9
    awk -v id="$1" '$1 == id' "$R/pool.tsv" | sed "s|\$| $(date -u +%FT%TZ) $2|" >> "$R/quarantine.tsv"
    awk -v id="$1" '$1 != id' "$R/pool.tsv" > "$R/pool.tsv.tmp" && mv "$R/pool.tsv.tmp" "$R/pool.tsv"
  ) 9>> "$R/pool.lock"
  say "quarantined $1 ($2); see $R/quarantine.tsv"
}

# lease_up ROLE KEY: lease (below) a VM of ROLE for KEY and bring it up (vm_up). A VM that does not come up counts as
# failed (vm_failed: its second failure within a day quarantines it), and the next lease follows a minute later; while
# Boat's API does not answer, or Boat has no machine to resume one on, the failure is not the VM's, and lease_up waits
# two minutes and tries again. Trouble on Boat's side fails every VM alike, and must not work through the pool. Sets LEASED and LEASE_FD as lease does.
lease_up() {
  # A leased VM's setup runs these here: one missing from PATH (a detached unit started without the caller's PATH)
  # would fail vm_up through no fault of the VM, and quarantine it.
  local tool
  for tool in boat jq ssh rsync flock timeout python3 git; do
    command -v "$tool" > /dev/null || { say "$tool is not on PATH ($PATH): run remote-run with the usual PATH (systemd-run -E PATH=\"\$PATH\" -E HOME=\"\$HOME\" ...)"; return 1; }
  done
  while :; do
    lease "$1" "$2" || return 1
    ! is_host "$LEASED" || return 0
    local status=0
    vm_up "$LEASED" "$1" || status=$?
    if [ "$status" = 0 ]; then
      lease_heartbeat "$LEASED"
      return 0
    fi
    exec {LEASE_FD}>&-
    if [ "$status" = 2 ]; then
      say "waiting two minutes for Boat capacity"
      sleep 120
    elif ! boat_answers; then
      say "the Boat API does not answer; waiting two minutes"
      sleep 120
    else
      vm_failed "$LEASED" "did not come up for a lease"
      sleep 60
    fi
  done
}

# vm_ssh_config ID: an ssh_config for the VM's current machine. `boat ssh` authorizes ~/.ssh/ascii_box_ed25519 and
# pins the machine's host key under ~/.ssh/ascii_sandbox_known_hosts; the config uses the file holding the key the
# machine presents.
vm_ssh_config() {
  local id=$1 info endpoint host port key file
  local ok=
  for _ in $(seq 5); do timeout 60 boat ssh "$id" true && { ok=1; break; }; sleep 5; done
  [ -n "$ok" ] || { say "$id: boat ssh failed 5 times"; return 1; }
  info=$(bo info "$id") || return 1
  endpoint=$(jq -r '.sandbox.sshEndpoint // empty' <<< "$info")
  if [ -n "$endpoint" ]; then host=${endpoint%:*}; port=${endpoint##*:}; else host=$(jq -r .sandbox.ip <<< "$info"); port=22; fi
  key=$(ssh-keyscan -T 10 -t ed25519 -p "$port" "$host" 2>/dev/null | awk '{print $2, $3}' | head -1)
  file=$(grep -lF "$key" "$HOME"/.ssh/ascii_sandbox_known_hosts/* | head -1)
  [ -n "$key" ] && [ -n "$file" ] || { say "no pinned host key for $id"; return 1; }
  cat > "$R/ssh/$id.tmp" <<EOF
Host $id
  HostName $host
  Port $port
  User user
  IdentityFile $HOME/.ssh/ascii_box_ed25519
  IdentitiesOnly yes
  UserKnownHostsFile $file
  HostKeyAlias $(awk '{print $1}' "$file")
  BatchMode yes
  ConnectTimeout 30
  ServerAliveInterval 30
  ServerAliveCountMax 6
  ControlMaster auto
  ControlPath $R/ssh/%n.ctl
  ControlPersist 300
EOF
  mv "$R/ssh/$id.tmp" "$R/ssh/$id"
}

# lease_heartbeat ID: while the calling process lives, push VM ID's auto-stop out to the lease's length every five
# minutes, so that no stray lifetime (a 10-minute idle stop, a lifetime Boat resets) stops a leased VM. vm_release ends
# it first. The loop is not the caller's child, so that the caller's `wait` does not wait for it.
lease_heartbeat() {
  local id=$1 owner=$BASHPID
  LEASE_HEARTBEAT=$(
    (
      exec {LEASE_FD}>&-
      [ -z "${SHARED_FD:-}" ] || exec {SHARED_FD}>&-
      while sleep 300 && kill -0 "$owner" 2>/dev/null; do bo extend "$id" --hours "$LEASE_HOURS" > /dev/null || true; done
    ) > /dev/null 2>&1 < /dev/null &
    echo $!
  )
}

# host_key_changed STDERR_FILE: whether ssh failed because the VM's machine changed (a resume onto another machine).
host_key_changed() { grep -qE 'REMOTE HOST IDENTIFICATION HAS CHANGED|Host key verification failed' "$1"; }

# vm_ssh ID ARGS...: ssh to VM ID; when its host key changed (a resume onto another machine), the ssh_config is derived
# again and the command retried once.
vm_ssh() {
  local id=$1 err status=0
  shift
  err=$(mktemp)
  ssh -F "$R/ssh/$id" "$id" "$@" 2> >(tee "$err" >&2) || status=$?
  if [ "$status" = 255 ] && host_key_changed "$err"; then
    say "$id is on another machine now; deriving its ssh_config again"
    rm -f "$err"
    vm_ssh_config "$id" || return 255
    ssh -F "$R/ssh/$id" "$id" "$@"
    return
  fi
  rm -f "$err"
  return "$status"
}

# vm_ssh_for SECONDS ID ARGS...: vm_ssh that gives up after SECONDS, saying so (exit 124): a step that hangs fails
# loudly instead of holding its lane.
vm_ssh_for() {
  local t=$1 id=$2 status=0
  shift 2
  timeout "$t" ssh -F "$R/ssh/$id" "$id" "$@" || status=$?
  [ "$status" != 124 ] || say "$id: step timed out after $t s: ${1:0:80}"
  return "$status"
}
# vm_rsync ID ARGS...: rsync over the VM's ssh connection; owners and groups are the VM user's.
vm_rsync() {
  local err status=0
  err=$(mktemp)
  rsync -e "ssh -F $R/ssh/$1" "${@:2:$#-3}" --no-owner --no-group "${@: -2}" 2> >(tee "$err" >&2) || status=$?
  if [ "$status" != 0 ] && host_key_changed "$err"; then
    say "$1 is on another machine now; deriving its ssh_config again"
    rm -f "$err"
    vm_ssh_config "$1" || return 255
    rsync -e "ssh -F $R/ssh/$1" "${@:2:$#-3}" --no-owner --no-group "${@: -2}"
    return
  fi
  rm -f "$err"
  return "$status"
}

# vm_release ID: the VM stops IDLE_TTL seconds from now (a validation lane's home VM WARM_TTL) unless another lease takes it first.
vm_release() {
  ! is_host "$1" || return 0
  local ttl=$IDLE_TTL
  # The validation lanes' home VMs (their lease keys validate-lane-I) stay warm for the next validation; another VM a
  # rerun or a probe used is not reused warm.
  if grep -qlx "$1" "$R"/affinity/validate-lane-[0-9] 2>/dev/null; then
    ttl=$WARM_TTL
  fi
  [ -z "${LEASE_HEARTBEAT:-}" ] || { kill "$LEASE_HEARTBEAT" 2>/dev/null || true; LEASE_HEARTBEAT=; }
  # A job that left the disk below the lease minimum leaves it trimmed (vm-setup.sh removes what can be made again):
  # no VM waits for its idle stop, or stays stopped, with its disk nearly full.
  vm_disk_has_room "$1" 2> /dev/null || vm_setup "$1" || say "could not trim the disk of $1"
  bo extend "$1" --ttl "$ttl" > /dev/null || say "could not set the idle stop of $1"
}

# pool ROLE: the VMs of ROLE, one per line.
pool() { awk -v r="$1" '$2 == r {print $1}' "$R/pool.tsv"; }

# homes ROLE: the VMs of ROLE, each after the number of keys that have it as their home, fewest first.
homes() {
  local id
  for id in $(pool "$1"); do echo "$(grep -lx "$id" "$R"/affinity/* 2>/dev/null | wc -l) $id"; done | sort -n -s -k1,1 | cut -d' ' -f2
}

# priority_waiting ROLE: whether a live priority lease waits for a VM of ROLE (markers of exited ones are removed).
priority_waiting() {
  local f pid found=1
  for f in "$R/priority/$1".*; do
    [ -e "$f" ] || continue
    pid=${f##*.}
    if kill -0 "$pid" 2>/dev/null; then found=0; else rm -f "$f"; fi
  done
  return $found
}

# A priority lease may reserve a host slot shared with its role.
priority_waiting_for_slot() {
  local role
  for role in $(awk -v id="$1" '$1 == id {print $2}' "$R/pool.tsv"); do
    priority_waiting "$role" && return 0
  done
  return 1
}

# lease ROLE KEY: take a VM of ROLE for KEY (a checkout, a validation lane), waiting while all are leased. KEY's home
# VM comes first, so its builds and caches stay warm on one VM; a new KEY gets the VM that is home to the fewest keys.
# While the home is leased, the free VM that is home to the fewest keys stands in. Sets LEASED (the VM's id) and keeps
# its lock on descriptor LEASE_FD until the process exits.
lease() {
  local role=$1 key=$2 home id ids waited= mark=
  # A priority lease (REMOTE_PRIORITY=1, for jobs others wait on, such as shared-data regeneration) marks itself as
  # waiting; ordinary leases of the role hold back while a live one waits.
  if [ -n "${REMOTE_PRIORITY:-}" ]; then
    mkdir -p "$R/priority"
    mark=$R/priority/$role.$$
    touch "$mark"
  fi
  while :; do
    if [ -z "$mark" ] && priority_waiting "$role"; then
      [ -n "$waited" ] || { say "a priority job waits for a $role VM; waiting"; waited=1; }
      sleep 10
      continue
    fi
    # The pool is read again every round: VMs come (refills) and go (quarantine) while a lease waits.
    home=$(cat "$R/affinity/$key" 2>/dev/null || true)
    if [ -z "$home" ] || ! pool "$role" | grep -qx "$home"; then
      home=$(homes "$role" | grep -v '^host-' | head -1 || true)
      [ -n "$home" ] || home=$(pool "$role" | head -1)
      [ -n "$home" ] || { say "no VM of role $role in $R/pool.tsv"; return 1; }
      echo "$home" > "$R/affinity/$key"
    fi
    # The host's slots first (no VM to pay for or wait on), then the key's home VM, then the others.
    local hosts
    hosts=$(pool "$role" | grep '^host-' || true)
    ids="$hosts $home $(homes "$role" | grep -vx "$home" | grep -v '^host-' || true)"
    # A job run again after its VM lost it (remote-run's REMOTE_LOST) avoids that VM while the role has others.
    [ -z "${REMOTE_LOST:-}" ] || [ "$(pool "$role" | grep -vxc "$REMOTE_LOST")" = 0 ] || ids=$(tr ' ' '\n' <<< "$ids" | grep -vx "$REMOTE_LOST" | tr '\n' ' ')
    for id in $ids; do
      if [[ $id == host-* ]] && [ -z "$mark" ] && priority_waiting_for_slot "$id"; then
        continue
      fi
      exec {LEASE_FD}>> "$R/lock/$id"
      if flock -n "$LEASE_FD"; then
        # A VM quarantined between reading the pool and taking its lock is not leased.
        if pool "$role" | grep -qx "$id"; then
          LEASED=$id
          [ -z "$mark" ] || rm -f "$mark"
          return 0
        fi
      fi
      exec {LEASE_FD}>&-
    done
    [ -n "$waited" ] || { say "all $role VMs are leased; waiting"; waited=1; }
    sleep 10
  done
}

# sync_shared ID GENERATION: the VM's copy of the shared data made generation GENERATION's (a no-op when it is already),
# or with GENERATION `live` the host's working copy's (a regeneration's own jobs read what it has written so far).
sync_shared() {
  local id=$1 gen=$2 src
  if [ "$gen" = live ]; then src=$HOME/code/leap-scratch; else
    [ "$(cat "$R/shared/$id" 2>/dev/null)" != "$gen" ] || return 0
    src=$GENERATIONS/$gen
  fi
  say "syncing shared data (generation $gen) to $id"
  # One rsync per top-level directory, each on a connection of its own (one ssh connection carries ~40 MB/s), six at a
  # time: sshd drops new connections at random beyond ten being set up at once.
  rm -f "$R/shared/$id"
  sed -n 's|^+ /\([^/]*\)/.*|\1|p' "$REMOTE_DIR/shared.filter" | sort -u |
    (cd "$src" && xargs -P 6 -I{} rsync -e "ssh -F $R/ssh/$id -o ControlPath=none" -aHR --chmod=u+w --delete --no-owner \
      --no-group --filter="merge $REMOTE_DIR/shared.filter" "./{}" "$id:/home/agent/code/leap-scratch/") || return 1
  echo "$gen" > "$R/shared/$id"
}

# sync_packages ID PROJECT: the Lake project PROJECT's dependencies (.lake/packages, builds included) on the VM as on
# the host, when their manifest or top-level entries changed since the last sync; nothing for a checkout without them. Files equal to another checkout's
# copy on the VM are hard-linked from it instead of sent.
sync_packages() {
  local id=$1 project=$2 sig key other
  [ -d "$project/.lake/packages" ] || return 0
  sig=$( { cat "$project/lake-manifest.json"; find "$project/.lake/packages" -maxdepth 3 -printf '%p %T@\n' | sort; } | sha256sum | cut -c1-16)
  key=$(echo "$project" | sha256sum | cut -c1-16)
  [ "$(cat "$R/shared/$id-$key" 2>/dev/null)" = "$sig" ] && return 0
  say "syncing $project/.lake/packages to $id"
  other=$(vm_ssh "$id" "ls -d /home/agent/kp-wt/*/kernel/verification/aeneas/lean/.lake/packages 2>/dev/null | grep -vx '$project/.lake/packages' | head -1" || true)
  vm_ssh "$id" "mkdir -p '$project/.lake'"
  vm_rsync "$id" -aH --delete ${other:+--link-dest="$other/"} "$project/.lake/packages/" "$id:$project/.lake/packages/"
  echo "$sig" > "$R/shared/$id-$key"
}

# vm_tree ID REPO SHA TREE TARGET: commit SHA of REPO checked out at TREE on the VM (a worktree of its clone, cleaned),
# with elab/target a link to TARGET, where the builds' artifacts persist across checkouts.
vm_tree() {
  local id=$1 repo=$2 sha=$3 tree=$4 target=$5 ref
  ref=refs/remote-run/$(basename "$tree")
  GIT_SSH_COMMAND="ssh -F $R/ssh/$id" git -C "$repo" push -q -f "$id:/home/agent/code/leap" "$sha:$ref"
  vm_ssh "$id" bash -s -- "$tree" "$ref" "$target" <<'SH'
set -euo pipefail
tree=$1 ref=$2 target=$3
[ -e "$tree/.git" ] || git -C /home/agent/code/leap worktree add -q --detach "$tree" "$ref"
git -C "$tree" checkout -q --detach -f "$ref"
git -C "$tree" clean -fdq
mkdir -p "$target"
ln -sfn "$target" "$tree/elab/target"
SH
}

# reap: every running VM of the pool, or of the quarantine for over an hour, that no lease holds gets the idle stop,
# whatever ended its last lease without releasing it, unless it is still downloading its disk.
reap() {
  local id role
  # A VM quarantined within the hour may still be downloading its disk for requalify to find.
  for id in $(awk '$1 !~ /^host-/ {print $1}' "$R/pool.tsv"; awk -v old="$(date -u -d '-60 min' +%FT%TZ)" '$3 < old {print $1}' "$R/quarantine.tsv" 2>/dev/null); do
    (
      exec 9>> "$R/lock/$id"
      flock -n 9 || exit 0
      info=$(bo info "$id") || exit 0
      case $(jq -r .sandbox.state <<< "$info") in ready|idle|running) ;; *) exit 0 ;; esac
      # A VM of the pool that runs at another size than its role's (it only changes size on resume) is stopped
      # while no lease holds it, so that it does not wait at that size's rate and its next lease resumes it at the
      # role's size.
      role=$(awk -v id="$id" '$1 == id {print $2; exit}' "$R/pool.tsv")
      if [ -n "$role" ] && [ "$(jq -r .sandbox.type <<< "$info")" != "$(role_type "$role")" ]; then
        say "stopping $id: it runs as $(jq -r .sandbox.type <<< "$info"), its role $role as $(role_type "$role")"
        bo stop "$id" > /dev/null
        exit 0
      fi
      # Only a lifetime longer than a release gives (a lease's that no release ended) is cut back, so that an idle
      # VM's stop is never pushed out again.
      left=$(( $(date -d "$(jq -r .sandbox.archiveAfter <<< "$info")" +%s) - $(date +%s) ))
      [ "$left" -gt $((WARM_TTL + 300)) ] || exit 0
      # A stop throws away a disk download in progress, which the next resume starts again.
      [ "$(vm_ssh_for 30 "$id" 'stat -f -c %T /home/agent' 2>/dev/null)" != fuseblk ] || exit 0
      vm_release "$id"
    )
  done
}

# The host directories the kernel session's jobs read outside its worktrees and kernel-vm.sh's setup: the regress
# suite's catalog witnesses (CATALOG_WITNESSES), official findings (OFFICIAL_FINDINGS), and the Arena's small tests
# with their outcome files (ARENA).
KERNEL_DATA=(/home/agent/code/langbench-eval/soundness-bugs/witnesses /home/agent/bench/official-kernel-findings
  /home/agent/bench/arena/_build/tests/{tutorial,bugs,other,corner-cases,perf} /home/agent/bench/arena/tests)

# sync_kernel_data ID: KERNEL_DATA on the VM at the same paths, when any of it changed since the last sync or is
# missing on the VM.
sync_kernel_data() {
  local id=$1 sig d
  sig=$(find "${KERNEL_DATA[@]}" -printf '%p %s %T@\n' | sort | sha256sum | cut -c1-16)
  [ "$(cat "$R/shared/$id-kernel-data" 2>/dev/null)" = "$sig" ] &&
    vm_ssh "$id" "for d in ${KERNEL_DATA[*]}; do [ -d \$d ] || exit 1; done" && return 0
  say "syncing the kernel data to $id"
  for d in "${KERNEL_DATA[@]}"; do
    vm_ssh "$id" "mkdir -p '$d'"
    vm_rsync "$id" -aH --delete "$d/" "$id:$d/"
  done
  echo "$sig" > "$R/shared/$id-kernel-data"
}

# Requalify a running VM once its disk is hydrated, seeded and has room for a lease.
requalify() {
  local id role ts reason
  while read -r id role ts reason; do
    [ "$reason" = "failed twice within a day: did not come up for a lease" ] && ! is_host "$id" || continue
    case $(vm_state "$id") in ready|idle|running) ;; *) continue ;; esac
    (
      exec 9>> "$R/lock/$id"
      flock -n 9 || exit 0
      # Its disk up, and its role's seed there (lib.sh's seed_paths).
      vm_ssh_for 60 "$id" "[ \"\$(stat -f -c %T /home/agent)\" = ext2/ext3 ] && for f in $(seed_paths "$role" | tr '\n' ' '); do [ -e \$f ] || exit 1; done" \
        > /dev/null 2>&1 || exit 0
      vm_disk_has_room "$id" 2>/dev/null || vm_prepare_disk "$id" "$role" || exit 0
      (
        flock 8
        awk -v id="$id" '$1 != id' "$R/quarantine.tsv" > "$R/quarantine.tsv.tmp" && mv "$R/quarantine.tsv.tmp" "$R/quarantine.tsv"
        echo "$id $role" >> "$R/pool.tsv"
      ) 8>> "$R/pool.lock"
      say "requalified $id ($role): its disk is ready for a lease"
    )
  done < <(cat "$R/quarantine.tsv" 2>/dev/null)
}

# The shared data comes in generations. Regenerations (shared-write, one at a time) work on the host's working copy,
# ~/code/leap-scratch; each one that succeeds publishes it as the next generation: its shared part (the files
# shared.filter selects) hard-linked into GENERATIONS/N and made read-only (shared_publish), and then points
# $R/shared-generation at N. A reader (a job, a validation, a bisection) pins the current generation when it
# starts and syncs that one to its VMs however long it runs, so that it reads one generation and no regeneration waits
# for it, nor it for a regeneration. A generation goes once it is older than the current one and not pinned by a live process.
GENERATIONS=$HOME/code/leap-scratch/generations
shared_generation() { cat "$R/shared-generation" 2>/dev/null || echo 0; }

# shared_pin: pin a generation of the shared data for this process (SHARED_PINNED): the one a reader that started this
# process pinned (REMOTE_SHARED_GENERATION, which it hands on), or the current one. Fails when it is not published.
shared_pin() {
  local fd gen
  mkdir -p "$R/pins" "$GENERATIONS"
  exec {fd}>> "$R/generations.lock"
  flock "$fd"
  gen=${REMOTE_SHARED_GENERATION:-}
  [[ $gen =~ ^[0-9]+$ ]] || gen=$(shared_generation)
  if [ -d "$GENERATIONS/$gen" ]; then echo "$gen" > "$R/pins/$$"; fi
  exec {fd}>&-
  [ -d "$GENERATIONS/$gen" ] || { say "generation $gen of the shared data is not published (in $GENERATIONS)"; return 1; }
  SHARED_PINNED=$gen
}

# shared_format_check SHA: whether the pinned generation's module exports and snapshots have the format SHA's exporter
# writes (export-format.py); says why not. A revision run on another format reads data its exporter did not write.
shared_format_check() {
  local want have
  want=$(python3 "$REMOTE_DIR/export-format.py" rev "$1") || return 1
  have=$(python3 "$REMOTE_DIR/export-format.py" published "$GENERATIONS/$SHARED_PINNED") ||
    { say "generation $SHARED_PINNED of the shared data has no export format"; return 1; }
  [ "$want" = "$have" ] || { say "${1:0:12}'s exporter writes $want; generation $SHARED_PINNED of the shared data has $have"; return 1; }
}

# shared_validation_check SHA: the full validation trains on the pinned snapshots as well as reading the exports.
shared_validation_check() {
  shared_format_check "$1" || return 1
  local want have
  want=$(python3 -B "$REMOTE_DIR/snap-schema.py" rev "$1") || return 1
  have=$(python3 -B "$REMOTE_DIR/snap-schema.py" published "$GENERATIONS/$SHARED_PINNED") || return 1
  [ "$want" = "$have" ] ||
    { say "${1:0:12} expects snapshot schema $want; generation $SHARED_PINNED has $have"; return 1; }
}

# shared_regenerating: whether a regeneration of the shared data runs (shared-write holds its lock).
shared_regenerating() { ! flock -n "$R/shared-write.lock" true; }

# shared_unpin: let go of this process's pin, and remove the generations no one needs any longer.
shared_unpin() { rm -f "$R/pins/$$"; shared_gc; }

# shared_gc: remove the generations older than the current one that no live process pins (and dead processes' pins).
shared_gc() {
  local fd f pid cur keep d n pending
  mkdir -p "$R/pins" "$GENERATIONS"
  exec {fd}>> "$R/generations.lock"
  flock "$fd"
  # Only generations older than the current one go: a newer one is being published.
  cur=$(shared_generation)
  keep=" "
  pending=$(cat "$R/deps-pending" 2>/dev/null || true)
  if [ -n "$pending" ] && [ -f "$pending/generation" ]; then keep+="$(cat "$pending/generation") "; fi
  for f in "$R"/pins/*; do
    [ -e "$f" ] || continue
    pid=${f##*/}
    if kill -0 "$pid" 2> /dev/null; then keep+="$(cat "$f") "; else rm -f "$f"; fi
  done
  for d in "$GENERATIONS"/*; do
    n=${d##*/}
    [ -d "$d" ] && [[ $n =~ ^[0-9]+$ ]] && [ "$n" -lt "$cur" ] && [[ $keep != *" $n "* ]] || continue
    mv "$d" "$(mktemp -d "$GENERATIONS/.trash.XXXXXX")/"
  done
  exec {fd}>&-
  # Removed outside the lock: trash of this collection and of any earlier one that did not finish. Copies of read-only
  # sources (a Lean toolchain's) are removed too.
  for d in "$GENERATIONS"/.trash.*; do
    [ -d "$d" ] || continue
    # Writable directories suffice to remove the files, whose read-only inodes the working copy may share.
    find "$d" -type d -exec chmod u+w {} + && rm -rf "$d" || say "removing $d failed; the next collection tries again"
  done
}

# shared_publish CMD: publish the working copy's shared part as the next generation (see above), made by CMD.
shared_publish() {
  local cur new fd copied
  mkdir -p "$GENERATIONS"
  cur=$(shared_generation)
  new=$(( cur + 1 ))
  rm -rf "$GENERATIONS/$new.tmp"
  copied=$(mktemp)
  # The files that differ from the previous generation's (for the log below).
  [ ! -d "$GENERATIONS/$cur" ] || (cd "$HOME/code/leap-scratch" && rsync -anH --out-format='%n' \
    --filter="merge $REMOTE_DIR/shared.filter" ./ "$GENERATIONS/$cur/") > "$copied"
  # The generation's files are the working copy's, hard-linked: one copy on disk. They are made read-only (on the
  # shared inode, so in the working copy too): a regeneration replaces a file (a new file renamed into place, as rsync,
  # mv and remote-run's copy-back do), which leaves the published one as it is; writing one in place, which would
  # change every generation holding it, fails instead.
  (cd "$HOME/code/leap-scratch" && rsync -aH --filter="merge $REMOTE_DIR/shared.filter" \
    --link-dest="$HOME/code/leap-scratch/" ./ "$GENERATIONS/$new.tmp/")
  find "$GENERATIONS/$new.tmp" -type f -perm /222 -exec chmod a-w {} +
  # $R/generations.log: per generation, when, the regeneration that made it, and its files that differ from the
  # previous generation's, counted per directory two levels down.
  printf '%s\t%s\t%s\t%s\n' "$new" "$(date -Is)" "$1" \
    "$(grep -v '/$' "$copied" | awk -F/ '{print $1 "/" $2}' | sort | uniq -c | awk '{printf "%s%s %s", sep, $2, $1; sep=", "}')" >> "$R/generations.log"
  rm -f "$copied"
  # Under the lock, with the pointer: a collection reads both under it.
  exec {fd}>> "$R/generations.lock"
  flock "$fd"
  mv "$GENERATIONS/$new.tmp" "$GENERATIONS/$new"
  echo "$new" > "$R/shared-generation.tmp" && mv "$R/shared-generation.tmp" "$R/shared-generation"
  exec {fd}>&-
  shared_gc
}

# budget_warn: when the compute credit left is below BUDGET_WARN, one line to stderr and to $R/budget-warning (written
# once; removed when the compute left is above BUDGET_WARN again).
budget_warn() {
  local left
  left=$(budget_left) || return 0
  if [ "$left" -lt "$BUDGET_WARN" ]; then
    [ -e "$R/budget-warning" ] && return 0
    echo "$(date -u +%FT%TZ) Boat compute credit left: \$$left, below \$$BUDGET_WARN; leases stop at \$$BUDGET_FLOOR: add credits" | tee "$R/budget-warning" >&2
  else
    rm -f "$R/budget-warning"
  fi
}

# refill_pool: for each role in $R/targets.tsv (ROLE COUNT), start refill.sh units until the role's Boat VMs in the pool
# and the ones being made reach COUNT (at most two new ones a round; none below the budget floor).
refill_pool() {
  local role n have making k
  [ -e "$R/targets.tsv" ] || return 0
  budget_check || return 0
  while read -r role n; do
    have=$(pool "$role" | grep -vc '^host-' || true)
    making=$(systemctl --user list-units --state=active --plain --no-legend "remote-refill-$role-*" | wc -l)
    for k in $(seq $(( n - have - making > 2 ? 2 : n - have - making ))); do
      systemd-run --user --unit="remote-refill-$role-$(date +%s%N)" --collect -E PATH="$PATH" -E HOME="$HOME" \
        "$REMOTE_DIR/refill.sh" "$role" > /dev/null 2>&1 && say "refilling $role: a new VM is on its way"
    done
  done < "$R/targets.tsv"
}

# kernel_verify_build ID PROJECT: on kernel VM ID, Lake's artifact cache and the Lake project PROJECT's build outputs
# checked once after each boot or disk restore of the VM (Boat restores bring back memory, so the boot id stays; the
# lazy disk's boot-epoch marks each restore). Lake hard-links artifacts into the builds, and a restore does not keep
# hard links: it left cache files with the content of another version of the build file they had been linked to,
# under the old name, which Lake then served. So every artifact whose content does not hash to its name is removed
# (Lake builds what it was for again), and every build output whose content does not hash to its .hash is removed with
# its module's other outputs and trace (lake-hashes.lean checks both, with Lake's hash).
kernel_verify_build() {
  local id=$1 project=$2 r
  vm_rsync "$id" "$REMOTE_DIR/lake-hashes.lean" "$id:/home/agent/.local/lake-hashes.lean" || return 1
  r=$(vm_ssh "$id" bash -s -- "$project" <<'SH'
p=$1 A=/home/agent/rk-lake/artifacts
check() { /home/agent/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --run /home/agent/.local/lake-hashes.lean "$@"; }
restore="$(cat /proc/sys/kernel/random/boot_id) $(stat -c %Y /var/lib/ascii-lazy/boot-epoch 2>/dev/null)"
bad=0 outs=0
if [ -d $A ] && [ "$(cat $A/../.remote-verified 2>/dev/null)" != "$restore" ]; then
  while IFS= read -r a; do rm -f "$a"; bad=$((bad + 1)); done < <(check artifacts $A)
  echo "$restore" > $A/../.remote-verified
fi
m=$p/.lake/.remote-verified
if [ -d $p/.lake/build ] && [ "$(cat $m 2>/dev/null)" != "$restore" ]; then
  while IFS= read -r o; do
    rel=${o#$p/.lake/build/}
    case $rel in ir/*) stem=$p/.lake/build/lib/lean/${rel#ir/} ;; *) stem=$p/.lake/build/$rel ;; esac
    stem=${stem%.*}
    rm -f "$o" "$o.hash" "$stem".{olean,olean.hash,ilean,ilean.hash,trace} "${stem/\/lib\/lean\//\/ir\/}".{c,c.hash}
    outs=$((outs + 1))
  done < <(check outputs $p/.lake/build)
fi
[ ! -d $p/.lake ] || echo "$restore" > $m
echo "$bad $outs"
SH
) || return 1
  read -r bad outs <<< "$r"
  [ "$bad" = 0 ] || say "$id: removed $bad cache artifacts whose content does not match their names"
  [ "$outs" = 0 ] || say "$id: removed $outs build outputs of $project that differ from their .hash; Lake builds them again"
}
