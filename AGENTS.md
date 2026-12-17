# Agents

Leap main's workers work under `agents/WORKER-RULES.md` (in the tooling's checkout `~/code/leap-internal`, zksecurity/leap-internal, kept at origin/main): read it at the start of every task and again after every context compaction. The code is zksecurity/leap, checked out at `~/code/leap`.

Never compile or run `cargo build`, `leap-elab`, `lean` or `lake` on the host: workers build on their own Boat VM, and the automated lanes (validation, the dependency run) use `~/code/leap-internal/bench-internal/remote/remote-run` (see `bench-internal/remote/README.md`). Tooling changes (this repository) land with `~/code/leap-internal/bench-internal/remote/land-internal BRANCH`; a code branch's change to these paths carries over with `bench-internal/remote/carry-internal.sh`.

## Pull requests

Every push to an open pull request runs the PR checks on our VMs, which costs money. Push to a PR branch only work you believe is complete and have tested on the modules it touches; keep intermediate commits local until then.

## Pitfalls

Never `git checkout`/`git apply` or otherwise rewrite sources inside a remote-run job: what the job writes under `/home/agent` is copied back over the local tree.
