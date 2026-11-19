#!/usr/bin/env bash
# vm-setup.sh: make a Boat VM run the host's scripts unchanged. Runs on the VM as its user `user` (with sudo), and
# again on every resume (idempotent): /home/agent owned by `user`, Lean's toolchains through elan in
# /home/agent/.elan, Rust 1.99.1 with llvm-tools in /home/agent/.cargo and .rustup, perf counters readable
# (perf_event_paranoid 1), and the job environment /home/agent/.remote-env, which puts no-op stand-ins for
# systemd-run and heavy-run first on PATH: a job has the whole VM, so leap.slice and the heavy slot do not apply.
set -euo pipefail
H=/home/agent
sudo sysctl -q kernel.perf_event_paranoid=1
echo kernel.perf_event_paranoid=1 | sudo tee /etc/sysctl.d/90-perf.conf > /dev/null
[ -d $H ] || sudo mkdir $H
[ "$(stat -c %U $H)" = user ] || sudo chown user:user $H
export HOME=$H ELAN_HOME=$H/.elan CARGO_HOME=$H/.cargo RUSTUP_HOME=$H/.rustup
if [ ! -x $H/.elan/bin/elan ]; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none --no-modify-path
fi
[ -d $H/.elan/toolchains/leanprover--lean4---v4.35.0 ] || $H/.elan/bin/elan toolchain install leanprover/lean4:v4.35.0
if [ ! -x $H/.cargo/bin/rustup ]; then
  curl -sSf https://sh.rustup.rs | sh -s -- -y -q --default-toolchain 1.99.1 --component llvm-tools --no-modify-path
fi
mkdir -p $H/.local/remote-bin $H/code/leap-scratch
# Lake's artifact cache of the kernel's proof builds (LAKE_CACHE_DIR=$H/.cache/rk-lake on the host): a snapshot drops
# ~/.cache, so it lives in $H/rk-lake.
mkdir -p $H/.cache $H/rk-lake
ln -sfn $H/rk-lake $H/.cache/rk-lake
cat > $H/.local/remote-bin/systemd-run <<'SH'
#!/usr/bin/env bash
# The host's leap.slice wrapper (systemd-run [OPTIONS] CMD...): on a VM, run CMD directly.
while [ $# -gt 0 ]; do
  case $1 in
    -p|-E|--setenv|--property|--slice|--unit|--working-directory) shift 2 ;;
    --working-directory=*) cd "${1#*=}"; shift ;;
    -*) shift ;;
    *) break ;;
  esac
done
exec "$@"
SH
cat > $H/code/leap-scratch/heavy-run <<'SH'
#!/usr/bin/env bash
# The host's heavy slot: on a VM a job has the whole machine.
exec "$@"
SH
chmod +x $H/.local/remote-bin/systemd-run $H/code/leap-scratch/heavy-run
cat > $H/.remote-env <<SH
export HOME=$H ELAN_HOME=$H/.elan CARGO_HOME=$H/.cargo RUSTUP_HOME=$H/.rustup
export PATH=$H/.local/remote-bin:$H/.elan/bin:$H/.cargo/bin:/usr/local/bin:/usr/bin:/bin
# Every build on a VM is for one target, whichever processor the VM runs on (elab/build.sh sets the same).
export RUSTFLAGS=-Ctarget-cpu=x86-64-v3
SH
# Disk, so that the shared data fits a `large` VM's 111 GB: the kernel's base files of older kernel ABIs untouched for
# a day (the gate rebuilds a missing one), file-build cache entries untouched for two days, and, once per VM, one copy of the
# byte-identical Mathlib builds that `lake exe cache get` put into the term-elab checkout and the three projects.
(
  set +e
  s=$H/code/leap-scratch
  find $s -name '*.kernelbase' -type f -delete 2>/dev/null || true
  find $s -name '*.kernelbase-*' -type f -printf '%T@ %p\n' 2>/dev/null | sort -rn |
    awk -v old=$(( $(date +%s) - 86400 )) '{p = $2; sub(/\.kernelbase-[^\/]*$/, "", p); if (seen[p]++ && $1 < old) print $2}' | xargs -r rm -f
  find $s/build-cache -mindepth 2 -maxdepth 2 -type d -mtime +2 -exec rm -rf {} + 2>/dev/null || true
  if [ ! -e $H/.remote-mathlib-dedup ]; then
    for pkg in .lake/build .lake/packages/{batteries,aesop,Qq,proofwidgets,importGraph,LeanSearchClient,plausible}/.lake/build; do
      src=$s/ml-check/$pkg
      [ -d "$src" ] || continue
      for proj in projects/CompPoly projects/CompStark aeneas-lib/backends/lean; do
        case $pkg in .lake/build) dst=$s/$proj/.lake/packages/mathlib/.lake/build ;; *) dst=$s/$proj/$pkg ;; esac
        [ -d "$dst" ] || continue
        (cd "$src" && find . -type f -print0) | while IFS= read -r -d '' f; do
          [ -f "$dst/$f" ] && [ ! "$src/$f" -ef "$dst/$f" ] && cmp -s "$src/$f" "$dst/$f" && ln -f "$src/$f" "$dst/$f"
        done
      done
    done
    touch $H/.remote-mathlib-dedup
  fi
) || true
