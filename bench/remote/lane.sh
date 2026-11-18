#!/usr/bin/env bash
# lane.sh SHA OUT: the validation lane's run of commit SHA: validate.sh into OUT, then, when it lost items against the
# previous run, bisect.py into OUT/culprits.txt. watch-main.sh runs it from a worktree at SHA.
set -euo pipefail
here=$(dirname "$(readlink -f "$0")")
source "$here/lib.sh"
"$here/validate.sh" "$1" "$2"
if [ -s "$2/newly-failing.txt" ]; then
  # The bisection's probes read one generation of the shared data (bisect.py notes one that differs from the
  # validation's).
  shared_read_lock
  REMOTE_SHARED_HELD=1 REMOTE_SHARED_GENERATION=$(shared_generation) python3 "$here/bisect.py" "$2"
fi
