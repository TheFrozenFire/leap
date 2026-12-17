# lab-internal

Development history of leap's exploratory work, and design notes about zkSecurity's private projects (dean, vlean). Internal: this folder stays out of the public repository.

- [dean](refs/dean.md): content-addressed caching and citation for Lean kernel checking
- [Look up checked work in dean before compiling locally](ideas/dean-lookup.md) ([discussion](discussion/dean-lookup.md))
- [Weaving `vlean` into `leap`](ideas/vlean.md)
- [ideas/](ideas): idea docs and plans that are superseded, dated or in progress, among them the kernel proof's design (`kernel-soundness/`), the memory architecture, `leap build` and the language server
- [discussion/](discussion/README.md): discussion threads on the proposals
- [bench/](bench): one-off measurement write-ups and their harnesses (`kernel-share`, `certificate-size`, `edit-loop`, `elaboration-profile`, `elaborator-sensitivity`)
- [protos/](protos/README.md): prototypes, each ending in a measured result or a recorded dead end
- [typescript/](typescript/README.md): TypeScript in Lean: a reference semantics for JavaScript, models for proofs, and a frontend that imports `.ts` modules
