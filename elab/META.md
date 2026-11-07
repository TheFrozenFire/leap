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

Calls dispatch to the engine at these functions; everything else is interpreted from IR:

- The engine's queries: the forward declarations `whnf`, `inferType`, `isExprDefEqAux`, `isLevelDefEqAux` and `synthPending`, `instantiateExprMVars` and `instantiateLevelMVars`, and `synthInstance?`, which is Lean code but which the engine runs natively and caches across declarations.
- The C++ term primitives (`Expr.instantiate*`, `abstract*`, `liftLooseBVars`, `lowerLooseBVars`, `hasLooseBVar`, `eqv`, `equal`, `replaceImpl`, `findImpl?`, `mkData`, `mkAppData`, `Level.mkData`): on store terms when the engine knows all the term's variables, otherwise on Lean objects as the C++ runtime does, rebuilding nodes with Lean's constructors.
- The environment's lookups (`find?`, `findConstVal?`, `findAsync?`, `contains`, `containsOnBranch`, module indices) and the extension state accessors (`getStateUnsafe`, `getStateImpl`, `modifyStateImpl`, `setStateImpl`), so that meta code sees the constants the elaborator sees, the hidden target excluded, on every access. Realizations are off (`areRealizationsEnabledForConst` is false), so `realizeValue` computes directly.
- The engine's binding: `mkLambdaFVars` and `mkForallFVars` with Lean's default flags over free variables the engine knows; Lean's `MkBinding` code otherwise.
- The native elaborator: `evalTactic` re-enters leap-elab, which runs supported tactics natively and others from IR, so interpreted tactics that run nested tactics get the native ones, and `elabTerm` and `synthesizeSyntheticMVars` are the native term elaborator's. `Simp.mainCore` runs on the native simp when the simp context and methods Lean code hands it map onto a native simp context (`lean_meta/simp.rs`). Each simp set is the state of a simp extension, found by comparing persistent maps with the built extension states, shared subtrees skipped by pointer; theorems added to it (with their origin, direction and priority), erased theorems and declarations to unfold become the native context's, as do the configuration, the `zetaDelta` variables and the discharge depth. The methods must be `Simp.mkMethods`'s over one simprocs array: its default set turns the native simprocs on, and the Lean simprocs and `dsimproc`s the native simp does not run, and a discharger other than the default, are called back from IR with the call's `SimpM` context, the engine's local context and the current discharge depth. A simproc that matches a prefix of the term runs on the prefix and its result takes the remaining arguments again. Contexts that do not map (other methods, a configuration field the native simp lacks, a simp set with theorems but no native index, a theorem term with universe parameters) run from IR, and the run log counts each reason with its instructions.
- `mkAuxTheorem` returns the proof instead of adding an auxiliary lemma: the term is the lemma's value applied to what it closes over, so a theorem's type, which the gate compares, is the same. `addDecl` from Lean code is not supported. `replayConsts` returns its destination, since Lean code adds no constants.

Every other forward declaration runs its `@[export]` implementation from IR, and a `_redArg` variant of a replaced function calls the replacement. `evalConst` evaluates a declaration's IR, which serves the extensions that store code (`norm_num` extensions, simprocs, `grind` and Aeneas's attribute handlers). Tasks run to completion when created, and a promise is the task of its `Option` result, so a promise still unresolved when its result is read reads as dropped (`none`). When the layer loads it runs the `IO Unit` initializers, `[builtin_init]` then `[init]` in import order, as stock Lean does at startup and import (they register builtin simprocs, attributes, tactics and trace classes); a declaration with an initializer function gets its value from it on first use, with `IO.initializing` true while it runs.

The tactic entry is the elaborator's fallback for a syntax kind it does not support: it runs the kind's macros (the `macroAttribute` entries of the `.olean`s, scoped ones when their namespace is active) from IR and elaborates the expansion, or calls the kind's `@[tactic]` elaborators through `LeapMeta.runTactic` ([lean-meta](lean-meta)), a Lean function compiled by stock Lean to IR that sets up Lean's monad stack with Lean's own defaults around the elaborator. Messages print terms raw (`pp.raw`): their text is only reported, and the delaborator would need the unexpanders of the whole import closure.

## Representation

The interpreter keeps Lean's runtime object layout (headers, constructor objects with object fields before scalar fields, boxed scalars, strings, arrays, big numbers) and honors the IR's reference counting, so destructive updates and `reset`/`reuse` behave as in stock and `.ir` and `.olean` images are used in place as persistent objects. IR declarations are decoded from their objects into a compact form on first call; nullary declarations (closed terms, `initialize` values) are evaluated once, on first use.

`Expr` and `Level` values the engine returns are handles into its store: an external object holding the store id. The interpreter dispatches `case`, `proj` and `sproj` on a handle to the store, so that to Lean code it is the inductive type with `.app f a` and its cached `data`. The handle's `data` is the one Lean computes, from running Lean's constructor (`Lean.Expr.app._override`, ...) on the handle's fields, so hash maps keyed by expressions behave as in stock. Terms Lean code builds are Lean's own objects, made by its constructors from IR, and become store terms when they reach the engine; `mdata` is dropped there, as the engine's `whnf`, `isDefEq` and `inferType` look through it. `Name`s stay Lean objects, mapped to the store's interned names through a table. Handles of terms that outlive the declaration are kept for the process; the others become dead when their declaration ends, so that a stale use traps.

`MetavarContext` and `LocalContext` stay Lean's objects, because the IR reads their fields inline, in code the compiler specialized for each monad. The engine is brought in line with them at each engine call: the persistent hash maps of the context Lean holds are compared with those of the last context synchronized, skipping shared subtrees by pointer, and the metavariables, assignments and depth Lean added are added to the engine. Synchronized contexts are versions with an engine save point, so that a context Lean restores (`saveState` and `restore`, `observing?`) restores the engine. What the engine adds during a call is written into a new Lean context with Lean's own functions (`addExprMVarDecl`, `assignExp`): the metavariables Lean code can reach from the call's results and from the new assignments of metavariables it has, through occurrences, assignments, types, local contexts and delayed assignments, so that metavariables left by failed attempts (the engine's `restore` keeps declarations) stay out of Lean's context. A version records which engine metavariables Lean's context declares and which of those it has unassigned, so writing back costs what changed. A local context Lean extends with new variables extends the engine's. At the tactic entry the engine's state becomes the first version; fresh names are distinct per run.

The `Environment` is a Lean object whose header, diagnostics and flags are Lean values, built per module; its constant map and extension states are external objects only the overridden lookups and accessors read. Extension states are versioned, so an environment that Lean code modifies keeps its own states while the environment's are shared across declarations. A persistent extension's state is built on first access by running the extension's registration (its `initialize` declaration) and its own `addImportedFn` from IR over the entries every imported module has in its `.olean`, as stock Lean's import does; the instructions this takes are excluded from the declaration's count and reported in the run log. A non-persistent extension's state, often a cache updated in place, is its initial state again in each declaration, as in each environment stock Lean elaborates in.

`bv_decide` runs the toolchain's `cadical` as a separate process with stock's options, as stock does; its instructions are counted apart from the declaration's and reported in the run log.

## Running it

`LEAP_LEAN_PATH` lists the directories of the project's `.ir` and `.olean` files in Lean's `LEAN_PATH` layout, followed by `lean-meta/.lake/build/lib/lean`; `LEAP_LEAN_IMPORTS` names the file of the project's modules (`imports.txt` of a verification corpus). `verif.sh` sets both from the corpus (`P-env/lean-path.txt`, written by `env.sh`); without them the layer is off. The layer loads with the environment, before any declaration is measured. `LEAP_TRACE_META=1` prints the goals around each Lean tactic and the synchronizations, `LEAP_TRACE_META_CLASSES=Meta.Tactic.simp.rewrite,...` enables Lean trace classes and prints their messages, `LEAP_TRACE_META_IR=1` prints every IR function and primitive called, `LEAP_META_SEGV=1` prints the running IR functions on a segmentation fault, `LEAP_PROFILE_META=1` prints a sampled profile of the IR functions per declaration (each function on the stack charged with the instructions between samples), and a trap reports the innermost IR functions running (all of them with `LEAP_TRACE_META`). The run log reports per declaration how many `Simp.mainCore` calls ran native, their instructions and those of their callbacks, and the calls run from IR by reason.
