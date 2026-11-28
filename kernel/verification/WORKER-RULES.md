# Rules for kernel-proof workers

The goal and the layers are in [README.md](README.md).

- The metalean copy here is the development: change it in place. Its `README.md` and licence stay.
- All builds run on the worker's Boat VM, never on the host.
- `main` always builds the whole library with no `sorry` and no axioms beyond metalean's own (Lean's three, the inaccessible-cardinal axiom for consistency, and the two `bv_decide` axioms of its checker). Where a later layer does not yet cover a new feature, restrict it with an explicit hypothesis, not a hole.
- Push to `main` when the build is green: merge `origin/main`, never rebase. The landing script `bench/remote/land` is for the Rust and elaborator code and is not used for changes confined to this directory. Unfinished work is pushed to the branch `kernel-metatheory`.
- Progress is a headline theorem that holds for more of Lean, proved from fewer hypotheses. Lines of proof, lemma counts and intermediate interfaces are not progress. Do not introduce structures of proposition-valued hypotheses to hand obligations between parts of the proof.
- When a statement turns out false or a paper proof is wrong, fix the mathematics first and update the idea page; do not work around it case by case.
- Prefer short proofs with high automation. Delete what the headline theorems cannot reach.
- No status reports, certificates or progress logs in the repository. Docs describe what is, not how it got there.
