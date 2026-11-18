# Remote runs on Boat VMs

Large jobs run on a pool of Boat VMs (16 vCPU, 32 GB, `xlarge`) instead of the host's leap.slice. A VM keeps its disk while stopped, so it is reused across jobs and keeps its cargo target directories, Lake builds and caches warm. Every VM has the host's paths: `/home/agent/code/leap` (a clone; other checkouts are its worktrees at the host's paths), Lean's toolchains in `/home/agent/.elan`, Rust 1.99.1 with llvm-tools in `/home/agent/.cargo`, and a copy of the shared data under `/home/agent/code/leap-scratch` (`shared.filter` lists it), so scripts run there unchanged. On a VM a job has the whole machine: `systemd-run` and `heavy-run` run their command directly.

A VM resumed within 10 minutes of its stop gets its machine back at once. Later, Boat starts a new machine that downloads the disk in the background (5 to 10 minutes for a VM with the shared data) and swaps it into place under running processes; jobs start once it is done.

## remote-run

`bench/remote/remote-run CMD...` runs CMD on a VM as `heavy-run CMD...` runs it on the host: same arguments, same working directory, stdout, stderr and exit status. It

1. leases a VM (role `worker` for checkouts of leap, role `kernel` for checkouts under `~/kp-wt/`), the one the calling checkout used last if it is free, waiting while all of the role's VMs are leased, and resumes it if it is stopped;
2. checks out the caller's `HEAD` at the caller's path on the VM (pushed over ssh, so unpushed commits work) and copies the caller's uncommitted changes and untracked files over it;
3. for role `worker`, syncs the shared data if it changed on the host and builds `elab` (`cargo build --release`) and the meta layer's image (`lake build` in `elab/lean-meta`) incrementally; for role `kernel`, syncs the Lean project's dependencies (`kernel/verification/aeneas/lean/.lake/packages`) if they changed on the host;
4. runs CMD with the host's `LEAP_*`, `LEAN_*`, `LAKE_*`, `KERNEL_*`, `RUST*`, `SCRATCH`, `ENV`, `CORPUS`, `EXPORT`, `ONLY`, `CONLECHE`, `CHARON` and `AENEAS` variables and those CMD passes to `systemd-run -E`;
5. copies the files CMD wrote under `/home/agent` back to the same paths on the host, except build directories (`target`, `.lake`, `.git`), toolchains, caches (`~/.cache`, `~/rk-lake`, `env-cache`, `build-cache`, `validate-target`, the validation VMs' `/home/agent/validate`) and the kernel's base files (`*.kernelbase*`);
6. releases the VM, which stops after 10 minutes unless another lease takes it.

Outputs CMD writes outside `/home/agent` (`/tmp`) stay on the VM. A shell redirection on the host (`remote-run CMD > LOG`) writes LOG on the host as it streams. A warm VM adds a few seconds to a job.

Instruction counts on the VMs' processors (Zen 5) are not comparable with the host's (Zen 2): compare a run on a VM with a run or a stock baseline measured on a VM. The shared stock baselines (`term-elab/run2/baseline.jsonl`, `verif-elab/baseline.jsonl`, `baseline-run/out`) are measured on a VM with `bench/stock-baselines.sh`.

## Validation

`bench/remote/validate.sh SHA OUT` runs `bench/validate.sh`'s suites on the pool's validation VMs (role `validate`): all start at once, one builds SHA, the others take its binary and meta-layer image, each runs a lane of `bench/validate-part.sh` parts, and OUT on the host gets the results and `bench/validate-board.sh`'s boards as `bench/validate.sh` writes them, plus `timing.txt`. The validation VMs stop as soon as their lane is done.

## Pool

Host-side state is in `~/code/leap-scratch/remote/`: `pool.tsv` (each VM's id and role), `lock/` (one lock per VM, held for a lease), `ssh/` (each VM's current ssh_config), `shared/` (the data signatures last synced to each VM) and `affinity/`. `boat list --all` shows the VMs' states; `boat usage ID` a VM's machine time. A lease is refused when less than $5 of the plan's included compute is left (`lib.sh`'s `BUDGET_FLOOR`).

A new VM starts from the saved snapshot `leap-vm` (`boat new --from leap-vm --type xlarge`), which has the toolchains, the shared data and Mathlib's builds; add it to `pool.tsv`. To set a VM up from an empty one, sync the shared data (`lib.sh`'s `vm_up` and `sync_shared`) and run `vm-data.sh` on it, which fetches the builds of Mathlib and its dependencies with `lake exe cache get`. A kernel VM also needs `kernel-vm.sh`: Lake's artifact cache, Charon's Rust toolchain, the Charon and Aeneas binaries and the kernel gate's inputs.
