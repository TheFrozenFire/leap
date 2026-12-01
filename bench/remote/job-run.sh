#!/usr/bin/env bash
# job-run.sh JOB: a submitted remote-run job (remote-job submit), as the systemd user unit leap-job-ID runs it: the
# caller's environment and directory, remote-run CMD over the job's snapshot (REMOTE_JOB: its commit and files, its state
# kept in JOB), its stdout and stderr in JOB/out and JOB/err, its exit status in JOB/exit; then the end's event, to the
# submitting thread's inbox and webhook.
set -uo pipefail
J=$1
id=${J##*/}
# The caller's environment, as it was at submit.
while IFS= read -r -d '' kv; do
  case ${kv%%=*} in PWD|OLDPWD|SHLVL|_|INVOCATION_ID|JOURNAL_STREAM|SYSTEMD_EXEC_PID) continue ;; esac
  export "$kv" 2> /dev/null || true
done < "$J/env"
export REMOTE_JOB=$J
mapfile -d '' argv < "$J/argv"
cwd=$(cat "$J/cwd")
source "$J/remote/lib.sh"
# The checkout, made again from the job's commit and snapshot when the caller removed it.
job_tree "$J"
status=0
(cd "$cwd" && exec "$J/remote/remote-run" "${argv[@]}") > "$J/out" 2> "$J/err" || status=$?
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
thread=${REMOTE_THREAD:-}
[ -n "$thread" ] || exit 0
inbox=$R/jobs/inbox/$thread
mkdir -p "$inbox"
jq -n --arg job "$id" --arg state "$state" --arg before "$before" --arg exit "$status" \
  --arg command "$(tr '\0' ' ' < "$J/argv")" --arg cwd "$cwd" --arg dir "$J" \
  --arg tail "$(tail -n 15 "$J/err")" \
  '{job: $job, state: $state, exit: ($exit | tonumber), reachedState: $before, command: $command, directory: $cwd,
    jobDirectory: $dir, stderrTail: $tail}' > "$inbox/.$id.json" && mv "$inbox/.$id.json" "$inbox/$id.json"
hook=$HOME/.config/leap-jobs/hooks/$thread
[ ! -s "$hook" ] || curl -sS -m 30 -o /dev/null -X POST "$(cat "$hook")" || true
