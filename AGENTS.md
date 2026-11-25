# Agents

Leap main's workers work under `~/code/leap-scratch/handoff/WORKER-RULES.md`: read it at the start of every task and again after every context compaction.

Every compile and every run of `cargo build`, `leap-elab`, `lean` or `lake` goes through `bench/remote/remote-run CMD...` (see `bench/remote/README.md`). To check that the tree compiles: `REMOTE_BUILD=check bench/remote/remote-run true`.

## Pitfalls

Never `git checkout`/`git apply` or otherwise rewrite sources inside a remote-run job: what the job writes under `/home/agent` is copied back over the local tree. For a same-CPU A/B, build the base in its own `git worktree` inside the job.
