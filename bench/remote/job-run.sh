#!/usr/bin/env bash
# job-run.sh JOB: a submitted job (remote-job submit or submit-land), as the systemd user unit leap-job-ID runs it: the
# caller's environment and directory, then remote-run CMD over the job's snapshot (REMOTE_JOB: its commit and files, its
# state kept in JOB) or land in the caller's checkout, its stdout and stderr in JOB/out and JOB/err, its exit status in
# JOB/exit; then the end's event (for a landing, the commit it put on main), to the submitting thread's inbox and webhook.
set -uo pipefail
J=$1
id=${J##*/}
# The caller's environment, as it was at submit.
while IFS= read -r -d '' kv; do
  case ${kv%%=*} in PWD|OLDPWD|SHLVL|_|INVOCATION_ID|JOURNAL_STREAM|SYSTEMD_EXEC_PID) continue ;; esac
  export "$kv" 2> /dev/null || true
done < "$J/env"
# A caller's temporary directory may not outlive it (an agent harness's, removed on its restart).
[ -d "${TMPDIR:-/tmp}" ] || export TMPDIR=/tmp
mapfile -d '' argv < "$J/argv"
cwd=$(cat "$J/cwd")
kind=$(cat "$J/kind")
source "$J/remote/lib.sh"
status=0
if [ "$kind" = land ]; then
  # A landing runs in the caller's checkout as it is (it merges and pushes there), with main's land (the host's main
  # checkout, which is origin/main's, as land requires), whose scripts beside bench/remote it reads; its own remote-run
  # calls are not this job's.
  echo running > "$J/state"
  (cd "$cwd" && exec "$HOME/code/leap/bench/remote/land") > "$J/out" 2> "$J/err" || status=$?
else
  export REMOTE_JOB=$J
  # The checkout, made again from the job's commit and snapshot when the caller removed it.
  job_tree "$J"
  (cd "$cwd" && exec "$J/remote/remote-run" "${argv[@]}") > "$J/out" 2> "$J/err" || status=$?
fi
date +%s > "$J/ended"
if [ -e "$J/cancelled" ]; then
  state=cancelled
else
  echo "$status" > "$J/exit.tmp" && mv "$J/exit.tmp" "$J/exit"
  if [ "$status" = 0 ]; then state=done; else state=failed; fi
fi
before=$(cat "$J/state")
echo "$state" > "$J/state"
# The event: to the submitting thread's inbox (one file per event), and a wake-up through its webhook.
thread=$(cat "$J/thread")
inbox=$R/jobs/inbox/$thread
mkdir -p "$inbox"
jq -n --arg job "$id" --arg state "$state" --arg before "$before" --arg exit "$status" \
  --arg command "$(tr '\0' ' ' < "$J/argv")" --arg cwd "$cwd" --arg dir "$J" \
  --arg tail "$(tail -n 15 "$J/err")" --arg kind "$kind" \
  --arg landed "$(sed -n 's/^land: \([0-9a-f]*\) is on main$/\1/p' "$J/err" | tail -1)" \
  '{job: $job, kind: $kind, state: $state, exit: ($exit | tonumber), reachedState: $before, command: $command,
    directory: $cwd, jobDirectory: $dir, landed: $landed, stderrTail: $tail}' > "$inbox/.$id.json" && mv "$inbox/.$id.json" "$inbox/$id.json"
hook=$HOME/.config/leap-jobs/hooks/$thread
[ ! -s "$hook" ] || curl -sS -m 30 -o /dev/null -X POST "$(cat "$hook")" || true
