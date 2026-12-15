#!/usr/bin/env bash
# bench/gate/shard-milestone.sh SHAPE OUT REFERENCE: the memory milestone's matched pair on one VM, in the measured checkout
# (stateless-run's, profile milestone:REFERENCE): this checkout's leap build of SHAPE (bench/memory-milestone/run.sh)
# into OUT, then REFERENCE's into OUT/reference: an earlier revision checked out beside this one, its measured build
# (bench/measure-build.sh, its own build log OUT.reference-build.log), measured by this checkout's run.sh, so that the
# two wall times compare on the same machine (verdict.py, nightly-bisect.py). Each measurement has a home and caches of
# its own (run.sh's). REFERENCE `none`: no reference to measure. The exit status is this checkout's measurement's.
set -uo pipefail
shape=$1 out=$2 reference=$3
here=$(pwd)
status=0
bash bench/memory-milestone/run.sh leap "$shape" "$out" || status=$?
if [ "$reference" != none ]; then
  log=$out.reference-build.log
  ref=$(mktemp -d "$HOME/scratch/milestone-reference.XXXXXX")
  rmdir "$ref"
  # The reference builds in this checkout's target directory (its dependencies compiled already; this checkout's binary
  # was copied for its measurement), from this checkout's LeapMeta build, which lake brings up to the reference's.
  if git -C "$here" worktree add -q --detach "$ref" "$reference" > "$log" 2>&1 &&
     [ "$(git -C "$ref" rev-parse HEAD)" = "$(git -C "$here" rev-parse "$reference^{commit}")" ] &&
     cp -a "$here/elab/lean-meta/.lake" "$ref/elab/lean-meta/" &&
     bash bench/measure-build.sh "$ref" "$here/elab/target" >> "$log" 2>&1 &&
     mkdir -p "$ref/elab/target/measure" &&
     cp -a "$here/elab/target/measure/leap-elab" "$here/elab/target/measure/leap-launch" "$ref/elab/target/measure/"; then
    (cd "$ref" && bash "$here/bench/memory-milestone/run.sh" leap "$shape" "$out/reference") >> "$log" 2>&1 ||
      echo "shard-milestone.sh: the reference's measurement exited $?" >> "$log"
  else
    echo "shard-milestone.sh: no measured build of the reference $reference" >> "$log"
  fi
  git -C "$here" worktree remove --force "$ref" 2>> "$log" || true
fi
exit "$status"
