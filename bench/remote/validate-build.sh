#!/usr/bin/env bash
# ssh VM bash -s -- TREE < validate-build.sh: validation's one build on its building lane's VM (validate.sh), in TREE's
# elab: the measure profile's leap-elab and leap-launch, LeapMeta's lake build and leap-elab's native library. Each step
# says what it runs and how it ended (build step NAME: exit N after S s), so that a step that fails without a message of
# its own (a process killed, out of memory) still names itself and its status in the build's log, and a slow build its
# slow step.
set -u
. /home/agent/.remote-env
cd "$1/elab"
step() {
  local name=$1 status=0 start=$SECONDS
  shift
  echo "build step $name: $*"
  "$@" || status=$?
  echo "build step $name: exit $status after $((SECONDS - start)) s"
  return "$status"
}
step cargo env RUSTFLAGS=-Ctarget-cpu=x86-64-v3 cargo build --profile measure -q --target-dir target/performance &&
  step lean-meta bash -c 'cd lean-meta && lake build -q' &&
  step native ./native.sh target/performance/measure/leap-elab
