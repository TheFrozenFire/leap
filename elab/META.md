# The meta layer

The slow path of [the Rust stack](../ideas/rust-stack.md#metaprogramming-slow-path-lean): tactics, macros and elaborators written in Lean run from the IR stock Lean 4.35 compiles them to, interpreted inside leap-elab, with `MetaM`'s core operations dispatched to the engine. No stock Lean process and no Lean C++ runtime is involved.

## Targets

Tactic-part declarations of the [verification benchmark](../bench/verif-elab.md) that fail only because they use one tactic written in Lean:

| family | tactics | declarations |
| --- | --- | ---: |
| Aeneas | `scalar_tac` 6, `bv_tac` 5, `step*` 4, `dcases` 4, `simp_scalar` 3, `simp_lists` 3, `async_solve` 2, `split_conjs` 1 | 28 |
| Lean | `grind` | 18 |
| Mathlib | `ring` 9, `norm_num` 6, `linarith` 1 | 16 |

Another 21 declarations combine several of these tactics, among them `natify` with `simp_scalar` (3) and `simp_scalar` with `grind` (2).

## Where the IR is

Lean core, Batteries, Mathlib and Aeneas are all built with the module system, so every module has a `.ir` file next to its `.olean` (Mathlib: 8,643 modules, 0.24 GB of `.ir`). A `.ir` file has the [`.olean` format](../refs/olean.md): the 88-byte header, then one compacted `ModuleData` whose `entries` hold the entries of `Lean.IR.declMapExt`, the module's IR declarations (`Lean.IR.Decl`) sorted by name, after all compiler passes, including boxing and explicit reference counting (`inc`/`dec`, `reset`/`reuse`). The entries of every other environment extension (tactic and macro tables, simp sets, attributes, the `export` and `init` attributes, Aeneas's lemma databases) are in the `.olean`, `.olean.server` and `.olean.private` parts. Modules without the module system keep their IR among the `.olean`'s entries instead.

Both are images of Lean runtime objects at a base address the header names, so a reader that maps them and keeps Lean's object layout uses IR declarations and extension entries in place, without conversion.

## What the targets reach

The static IR call graph from each tactic's registered elaborators and macros (`fap` and `pap` callees, closed over), on the Aeneas environment. It over-approximates what runs, since error reporting and pretty-printing are reachable from nearly everything:

| tactic | IR declarations | IR instructions | externs |
| --- | ---: | ---: | ---: |
| `dcases` (a macro) | 81 | 690 | 16 |
| `split_conjs` | 9,354 | 209 K | 216 |
| `async_solve` | 11,162 | 254 K | 220 |
| `split_ifs` | 11,598 | 267 K | 217 |
| `norm_num` | 12,945 | 291 K | 234 |
| `ring` | 13,400 | 302 K | 232 |
| `simp_scalar`, `simp_lists` | 14,654 | 358 K | 232 |
| `scalar_tac` | 14,959 | 364 K | 232 |
| `linarith` | 15,218 | 350 K | 236 |
| `grind` | 19,499 | 468 K | 262 |
| `step*` | 23,868 | 640 K | 250 |
| `bv_tac` | 23,932 | 622 K | 405 |

Every target but the macro reaches thousands of `Lean.Meta`, `Lean.Elab` and `Lean.Core` functions, persistent hash maps and arrays, and message formatting. The meta layer is therefore a general interpreter of 4.35's IR that runs Lean's own meta library above the boundary, not a reimplementation of a list of meta functions.

The union of externs reached is 424. About 330 are runtime primitives: fixed-width integers, `Nat` and `Int` (with big numbers), `String`, `Substring` and `String.Pos`, `Array` and `ByteArray`, `Float`, `ST.Ref`, `Thunk` and `Task`, a few `IO` operations (heartbeats, monotonic time, stdio redirection, temporary files), `ptrAddrUnsafe`, `ShareCommon` and `panic`. About 25 are the C++ term primitives: `Expr.instantiate*`, `abstract*`, `liftLooseBVars`, `lowerLooseBVars`, `hasLooseBVar`, `replaceImpl`, `findImpl?`, `Expr.equal`, `eqv`, `lt`, `quickLt`, `mkData`, `mkAppData`, `Level.mkData`, `Name.beq`, `instantiateExprMVars`, `instantiateLevelMVars` and the kernel's `addDecl`. The rest are forward declarations that Lean implements in Lean under `@[export]`: `Meta.whnf`, `inferType`, `isExprDefEqAux`, `isLevelDefEqAux`, `synthPending`, `Simp.simp`, `Simp.dsimp`, `Match.getEquationsFor`, `getStructuralRecArgPos?`, six `Grind` entry points, the formatter and parenthesizer interpreters, `evalConst` and `evalCheckMeta`. `@[implemented_by]` needs nothing: the compiler already redirected those calls in the IR.

Outside Lean core, meta code reaches the metavariable context and the local context only through their API: direct uses of the fields of `MetavarContext` and `LocalContext` are confined to `MetavarContext.lean`, `LocalContext.lean`, a dozen core files (`ExprDefEq`, `Meta/Basic`, `SynthInstance`, `Sym`, two `grind` searches, `BVDecide.External`), linters, and five Mathlib tactic files (`Tactic/Core`, `GRewrite`, `SwapVar`, `FailIfNoProgress`, `Util/Tactic`); Aeneas has none.

## The boundary

Calls dispatch to the engine at three kinds of functions; everything else is interpreted from IR:

- The engine's queries: the forward declarations `whnf`, `inferType`, `isExprDefEqAux`, `isLevelDefEqAux` and `synthPending`, the term primitives above (`instantiateMVars` included), and `synthInstance?`, which is Lean code but which the engine runs natively and caches across declarations.
- The state the engine owns, reached through the API that meta code already uses: the `MetavarContext` operations (declaring, looking up, assigning and instantiating metavariables, depths, delayed assignments, `mkBinding`), the `LocalContext` operations (`mkLocalDecl`, `find?`, `findFromUserName?`, folds), fresh `FVarId`s and `MVarId`s, `saveState` and `restore` of `Meta`, `Term` and `Tactic` state, the `Environment` lookups (`find?`, `contains`, module indices) and the environment extension accessors.
- The native elaborator: `evalTactic` and `elabTerm` (with `synthesizeSyntheticMVars`) re-enter leap-elab, which runs supported tactics natively and others from IR, so interpreted tactics that run nested tactics or elaborate terms get the native ones. Native `omega` answers `omega` calls. Lean's `simp` (`Simp.simp`, `Simp.main`) runs from IR at first, so that simp sets, simprocs and dischargers written in Lean behave as in stock; the native simp takes it over where the simp context it is handed (theorem origins, erased lemmas, simprocs) maps onto the native index.

Every other forward declaration runs its `@[export]` implementation from IR. `evalConst` evaluates a declaration's IR, which serves the extensions that store code (`norm_num` extensions, simprocs, `grind` and Aeneas's attribute handlers). Tasks run to completion when created.

The tactic entry is the elaborator's fallback for a syntax kind it does not support: it runs the kind's macros from IR and elaborates the expansion, or calls the kind's `@[tactic]` elaborators from IR with `Core`, `Meta`, `Term` and `Tactic` contexts and states built from the native elaborator's.

## Representation

The interpreter keeps Lean's runtime object layout (headers, constructor objects with object fields before scalar fields, boxed scalars, strings, arrays, big numbers) and honors the IR's reference counting, so destructive updates and `reset`/`reuse` behave as in stock and `.ir` and `.olean` images are used in place as persistent objects. IR declarations are decoded from their objects into a compact form on first call; nullary declarations (closed terms, `initialize` values) are evaluated once, on first use.

`Expr` and `Level` values made at runtime are handles into the engine's store: an object kind of its own holding the store id. The interpreter dispatches `case`, `proj` and `sproj` on a handle to the store, so that to Lean code it is the inductive type with `.app f a` and its cached `data` field, and constructs handles directly for constructor applications of `Expr` and `Level`. The handle's `data` is Lean's (hash, flags, loose bound variable range, approximate depth), so hash maps keyed by expressions behave as in stock. `Expr`s inside imported extension entries keep Lean's layout and become handles when they first reach a boundary call or a constructor, memoized by address. `Name`s stay Lean objects, since they fill syntax, IR and extension entries, and map to the store's interned names through a table. `MVarId` and `FVarId` names map to the engine's metavariables and free variables both ways.

`MetavarContext`, `LocalContext` and `Environment` values are handles too: the engine's metavariable state, a local context of its persistent chain, the environment. Their API calls dispatch as above; a field projection on such a handle materializes a Lean object from the engine, and `setMCtx` of a context that Lean code rebuilt from one (as `SwapVar` does) writes its differences back. Saved metavariable states are positions in the engine's undo trail with the changes since, so restoring them out of order, as `observing?` and Aesop do, works as instance search's delta snapshots do.

An environment extension's state is built on first access by running the extension's registration (its `initialize` declaration) and its own `addImportedFn` from IR over the entries of every imported module, so extensions defined in Mathlib or Aeneas need nothing special.

## What the engine needs

- An `mdata` node in the store, which meta code creates and matches on (annotations, `noImplicitLambda`, inaccessible names); `whnf` and `isDefEq` look through it as Lean does.
- Lean's `Expr.data` per node, computed on demand.
- Metavariables and free variables named by Lean `Name`s created in interpreted code, and states restorable out of order.
