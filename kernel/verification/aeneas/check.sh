#!/usr/bin/env bash
# Check that the committed translation (lean/Kernel/Types.lean, Funs.lean) was generated from the current sources:
# their digest must be the one translate.sh recorded in lean/Kernel/Generated.stamp. Regenerating with translate.sh
# and finding no difference (`git diff --exit-code lean/Kernel`) checks the translation itself.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
recorded=$(sed -n 's/^sources //p' "$here/lean/Kernel/Generated.stamp")
current=$("$here/sources-digest.sh")
if [ "$recorded" != "$current" ]; then
  echo "check.sh: the kernel sources changed since the translation; run translate.sh" >&2
  exit 1
fi
