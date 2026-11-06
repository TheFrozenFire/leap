# TypeScript in Lean

Lean files that import TypeScript modules and prove theorems about them, with the TypeScript left as it is. The design is [TypeScript as a Lean frontend](../ideas/typescript-frontend.md); the [prototype](../protos/typescript-frontend/README.md) showed the workflow on two sorts.

| directory | what |
| --- | --- |
| `semantics/` | Lean: the reference semantics, a deep embedding of the supported JavaScript subset; the shallow models proofs work with; the proofs linking the two; the typing layer for TypeScript's annotations |
| `frontend/` | Rust, part of leap's stack: parses `.ts` files into the AST that `semantics/` defines, and generates the shallow models and link proofs |
| `examples/` | TypeScript modules with Lean files proving theorems about them |
| `parse/` | Node: TypeScript compiler API stand-in frontend, JSON AST encoding and differential test harness |
