#!/usr/bin/env bash
# Compare one declaration's tactic states on stock imports, inside the shared probe budget.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# == 0 || " $* " == *" --help "* || " $* " == *" -h "* ]]; then
  exec python3 "$here/diverge.py" "$@"
fi
exec "$HOME/code/leap-scratch/heavy-run" bash -c '
  budget=/sys/fs/cgroup/user.slice/user-1000.slice/user@1000.service/leap.slice/memory.current
  while (( $(cat "$budget") + 12*1024**3 > 27*1024**3 )); do sleep 5; done
  exec systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=16G python3 "$@"
' diverge "$here/diverge.py" "$@"
