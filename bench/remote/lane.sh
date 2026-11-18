#!/usr/bin/env bash
# lane.sh SHA OUT: the validation lane's run of commit SHA: validate.sh into OUT, then, when it lost items against the
# previous run, bisect.py into OUT/culprits.txt. watch-main.sh runs it from a worktree at SHA.
set -euo pipefail
here=$(dirname "$(readlink -f "$0")")
"$here/validate.sh" "$1" "$2"
if [ -s "$2/newly-failing.txt" ]; then
  python3 "$here/bisect.py" "$2"
fi
