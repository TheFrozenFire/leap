# End statement for the verified Rust kernel (`leap-kernel`)

## Goals

For every finite returned execution of leap-kernel’s incremental Rust API, derive each **settled fresh safe** submission’s type and supplied body at its declaring predecessor. Identify the public rows and computations the caller acquired, conditional on the external bytes supporting that observation. The consistency corollary concerns that same environment. `kernel/verification/README.md:3-16`

## Sketch

Fold actual calls, results, post-states and public I/O effects into an ordered history, provisional suffix and saved frames. At every return, including errors, require the compulsory observations for that boundary. For any finite selection and compatible evidence for its external roots, one diagram must realize all selected observations. A fresh safe inductive contributes both submitted-source and generated-operation correspondence. Queries use their return world. Four milestones restrict this same proposition to growing call alphabets. A separate result threads a set model along an actual realized prefix.

## Builds on

Rust paths below are relative to `kernel/src/` at `leap` `main` commit `76c531f89adf653247f07108abf6d02053e186c7`. `M/` abbreviates `kernel/verification/metalean/Metalean/` (Lean `v4.36.0-rc2`), and `X/` abbreviates `kernel/verification/aeneas/` (main stamp `85a382548d`, Charon `0.1.308`, Aeneas `6ada8662`, Lean `v4.35.0`). At that Rust pin the main rule `X/sources-digest.sh:2-7` yields `ce6b5464`; the proof-branch rule and scripts yield `e42c99a5` before the slice rewrites. The three-root image imports with metalean on `v4.36.0-rc2`. Its recipe is `a29036789b:kernel/verification/aeneas/REPRODUCE.md`; the artifact index is `kernel-refinement/aeneas-extraction-probe.md` §§2–4, 7–9 (notes repository, `docs/lean-kernel/`). Architecture and specifications live in `kernel/verification/README.md`, `kernel/verification/PROOF-STATUS.md`, `ideas/kernel-entry-points.md`, `ideas/calculus-boundary.md`, `ideas/kernel-contract.md`, `ideas/inductive-admission.md`, `ideas/nested-inductive-metatheory.md`, and `ideas/nested-inductive-consistency.md`.

## Open questions

1. Establish the two inductive correspondences of §3.2 for the typed Rust installer, including inverse field exchanges, public specialization and oriented rules. Proving the positional judgment alone settles only the named weaker result. **Project lead:** whether to release the named weaker positional result before full source correspondence. `inductive.rs:507-590`, `ideas/inductive-admission.md:19,145-175,242-254`
2. Prove total reading of settled safe source syntax, selector coherence under local definitions and safe predecessor validity for workers, cached results and inline package stages. The projection clause fixes `GenericProjOK`; if a valid Rust instance lacks that generic certificate, exhibit it and revise the selector specification or admission. `M/Checker/Value/Projection.lean:1733-1769`, `ideas/kernel-entry-points.md:137-151`
3. Complete the deployed-root extraction and primitive models on the shared Lean toolchain, establish operational coverage and both M1 witnesses, and discharge the in-house scheduler and transaction contracts. **Project lead:** which extraction and foreign-service premises a release accepts, whether to ship the explicitly conditional interim result, and which call alphabet qualifies a release. The all-call statement remains fixed across release choices. `X/translate.sh:13-50,61-73`, `elab/src/kernel.rs:252-275,949-987`
4. Prove exact writer/reader reconstruction, dependency restriction at a section writer and injective receiver relocation. `ideas/kernel-entry-points.md:155-165`
5. **Open — instantiate §7 at real Rust cuts.** Obtain positive nested support for each installed positional block and its source correspondence. Zero-valuation nested blocks need a separate model. For a library containing the stock recovery axiom, realise the dependency-closed fragment specified in §7, identify its modelled seed and construct predecessor-relative witnesses for its retained axioms. The release decision concerns the model-backed fragment and authorized external bases. `ideas/nested-inductive-consistency.md`, “Soundness and consistency”; `M/SetSemantics/Consistency/Main.lean:23–50` and `M/Checker/Value/CheckSound.lean:4383–4423` at `baa0ff249e`.

## 1. Which execution and which acceptance

The theorem quantifies over finite normally returning executions of the specified fixed Aeneas extraction of the pinned Rust entry points (deployed-root regeneration and coverage are **Open**), covering all supported incremental calls on owned `parse::Input` values and immutable cross-process products (`snapshot::Image`, artifact byte sections). In Aeneas's monad (`Aeneas.Std.Result`), every call yields `ok v` (normal return, carrying either Rust `.Ok x` or `.Err e` for fallible entry points), `fail err` (panic), or `div` (divergence). Only `ok` returns extend a finite execution prefix; panics and divergence halt the prefix and never certify a declaration.

### 1.1 Concrete call alphabet and `ExecPinned`

Each call constructor carries the corresponding Rust arguments and its dependent return type.

- **M1.** `Input::new`, `Input::{str_name,num_name,level,node}`, typed `declare` and `flush`. `Input.t` and `.env` are crate-private. Convenient applications, constants and successor levels at this interface are `node` or `level` calls. `parse.rs:223-231,318-352,388-409,1965-1969`, `declaration.rs:99-133,223-291`
- **Transaction calls (`M2`):** `parse::transaction::Input::{checkpoint, commit_checkpoint, rollback}` (`parse/transaction.rs:460-557`). At the pin, `commit_checkpoint(&mut self, checkpoint: &Checkpoint)` (`498`) borrows its token (retaining caller possession so a later reuse returns `Err`), whereas `rollback(&mut self, checkpoint: Checkpoint)` (`527`) consumes its token by value even on a wrong-owner refusal.
- **Query calls (`M3`):** `parse::query::Input::{whnf_under, infer_under, is_def_eq_under}` (`parse/query.rs:14-50`).
- **M4.** The module registration, ownership, entry, name routing and inspection calls of `parse/views.rs:483-677`; the four module artifact calls of `artifact/mod.rs:163-215`, `artifact/io.rs:17-40`; `snapshot::{path,create,write,load,load_mapped,write_bootstrap,load_bootstrap_mapped}`; the public row/syntax/count inspections, checking-memory notification and release. In every tier represent `with_limits` by projecting its enclosed calls with their actual per-thread declaring limits and cancellation observations; its generic callback is caller code. `snapshot.rs:34-41,75-103,139-191`, `parse.rs:355-387,1944-1960`, `limits.rs:23-45`

```lean
namespace Leap.EndStatement
open Aeneas Aeneas.Std Metalean Metalean.Checker.Value CategoryTheory

/-- Input creation/acquisition event index; fresh even after rollback. -/
abbrev InputId := Nat

/-- Token return event and slot (two ordered checkpoint slots for a module token). -/
abbrev TokenId := Nat × Nat

/-- Concrete call alphabet; milestones `M1 ⊆ M2 ⊆ M3 ⊆ M4` are predicates `Allowed m`. -/
inductive Call where
  -- M1: core incremental declaration checking
  | newInput   (threads : NonZeroUsize)
  | strName (iid : InputId) (prefix : U32) (s : String)
  | numName (iid : InputId) (prefix : U32) (k : BigUint)
  | level (iid : InputId) (u : Kernel.level_ast.Univ)
  | node (iid : InputId) (e : Kernel.expr_ast.Node)
  | declare    (iid : InputId) (d : Kernel.declaration.Declaration)
  | flush      (iid : InputId)
  -- M2: transactions
  | checkpoint (iid : InputId)
  | commitCp   (iid : InputId) (tid : TokenId)
  | rollbackCp (iid : InputId) (tid : TokenId)
  -- M3: queries
  | whnfUnder  (iid : InputId) (params : List U32) (e : U32) (n : Usize)
  | inferUnder (iid : InputId) (params : List U32) (e : U32) (n : Usize)
  | defEqUnder (iid : InputId) (params : List U32) (a b : U32) (n : Usize)
  -- M4: module views, artifacts, snapshots, resource controls
  | viewOp     (iid : InputId) (op : ViewCallOp)
  | artifactOp (iid : InputId) (op : ArtifactCallOp)
  | snapshotOp (op : SnapshotCallOp)
  | inspect (iid : InputId) (op : InspectOp)
  | releaseMem (iid : InputId)
  | takeRelease (iid : InputId)

/-- Call-boundary record of one normally returning extracted call: pre-state, return value
(distinguishing `.Ok` from `.Err` for fallible entry points), post-state, and physical host
observations (emitted/acquired immutable byte buffers, file renames, nondeterministic host
choices resolving opaque library calls). No inner-bind instrumentation appears here. -/
structure CallEvent where
  call    : Call
  pre     : HostState
  ret     : CallReturn call
  post    : HostState
  hostObs : HostObs call

/-- A concrete finite prefix of normally returning calls. -/
abbrev RustPrefix := List CallEvent

/-- `ExecPinned p` holds iff `p` is generated inductively from the empty host state by
applying the fixed Aeneas-extracted Rust function for each `ev.call` to `ev.pre`, obtaining
`Aeneas.Std.Result.ok (ev.ret, ev.post)` at the recorded host choices (§5). -/
inductive ExecPinned : RustPrefix → Prop where
  | nil  : ExecPinned []
  | snoc {p ev} : ExecPinned p → StepPinned (endState p) ev → ExecPinned (p ++ [ev])
```

`HostState` comprises live input/owned-token stores, active owner identities, thread limits, and immutable products and their public I/O state. `endState []` is the empty host; `endState (p ++ [ev]) = ev.post`. `ViewCallOp`, `ArtifactCallOp`, `SnapshotCallOp` and `InspectOp` are finite sums of the listed signatures, including the receiver ID wherever required. `CallReturn` uses each actual ABI return, including an owned handle for successful creation and an `io::Result` for files. Between boundaries allow caller-owned token/input drops, changes to external files and thread limits, and host scheduling; frame surviving kernel inputs and immutable mappings. Record those physical choices. `StepPinned st ev` requires `ev.pre` equal to the resulting host state and the graph equation for that constructor’s **fixed** generated function at the recorded physical host choices, returning exactly the recorded value, mutated arguments and host effects. Frame the other inputs; apply by-value moves and record fresh identities. `hostObs` includes actual file bytes read, successful destination renames and their bytes, not inferred private control flow. Unsupported/missing generated bodies are extraction obligations (§5). The graph is independent of typing and of the proof of its adequacy. `Live p` holds exactly when, at each call, there are own-arena live argument slots, recursively valid handle references, actual caller possession of tokens, Rust borrows and immutable mapped backing. It does not require closed terms, matching top tokens or successful checks. `kernel/README.md:44-56`, `X/lean/Kernel/Funs.lean:41187-41199,43773-43787`

### 1.2 Call-boundary observations and embedded settlements

Let `drained(r) := ¬r.transaction_failed ∧ r.jobs.isEmpty ∧ r.pending.isEmpty`. For a returned query or `checkpoint`, `Ok` or (`Err` and `drained(post)`) identifies a successful opening flush: failure either propagates prior poison or sets it, and after success the remaining code neither queues checks nor sets poison. This equivalence is specific to those calls. `declare` also calls `transaction_result`. `commit_checkpoint` checks ownership first, and a wrong-token error can leave a drained input unchanged. `rollback` deliberately ignores the join’s verdict. `parse.rs:1857-1899,1961-1969`, `declaration.rs:223-242`, `parse/transaction.rs:143-168,444-463,483-556`, `parse/query.rs:14-49`

For artifact **begin/import** let `opens(ev)` be the conjunction on pre-state and arguments: direct imports are installed, non-self, and match hash/toolchain; input is ready, outside a module, registered module name matches, and declaration/owner counts agree. Import additionally requires matching section digest and a bounded, valid manifest prefix (magic/version, toolchain, provenance tag, module name and ordered direct names/hashes). These are the pinned pre-checkpoint tests. After they pass, an error with `drained(post)` retains the first successful opening settlement, even if temporary frames were subsequently rolled back. A failed preflight, including a hash mismatch on an already drained input, gives no such barrier. Artifact **commit/rollback** uses the supplied owner pair and surviving stack, as in the table. No semantic claim requires deciding whether discarded inner jobs passed. `artifact/mod.rs:39-42,105-125,149-201,203-262,278-316`, `artifact/manifest.rs:58-89`, `parse/views.rs:730-732`

An automatic submission inside `declare` is provisional even when workers have completed. A snapshot destination rename is a host publication even if pruning subsequently fails. Bare `(ret, Input)` cannot distinguish every such publication; the boundary graph includes the host file effect. A theorem about private worker successes or other inner settlements with identical observable effects would need a different observation surface. `parse.rs:1244-1256,1980-2018,2084-2107`, `snapshot.rs:75-103,118-132`

### 1.3 History fold (`Journal`) and compulsory observations (`observations`)

Use `scan [] = (empty, [])` and `scan (p ++ [e]) = (s′, os ++ [boundary(e)] ++ extra ++ current(s′))`, where `(s,os) = scan p` and `(s′,extra) = advance(s,e)` by the following cases. `journal` and `observations` are its projections. Erase dropped caller handles before advancing the next input operation; preserve prior observations and immutable products. `current(s′)` contains one state per live input and one observation per saved frame, with their own captured physical cuts. IDs are `(creation event, introduction event, row ordinal)`; import additionally records writer origin/address. Each fresh submission records its caller-supplied fields, the pre-call arenas, submission view and the ordered `H ++ Q` predecessor. Its row payload records the actual post-call delta including missing/extra rows; a missing match is a failed conclusion, never grounds for deleting the submission. Flags used to classify fresh declarations come from the argument. A boundary record exists even when no input survives. The journal reads physical status, registry and masks; a frame saves only journalled view data. A view generation or name reservation is distinct from an installed row. `parse/views.rs:87-152,195-249`, `declaration.rs:136-163,223-242`

| Call-boundary event | Effect on `journal` and compulsory `Obs` entries emitted |
| --- | --- |
| `newInput` (normal return) | Creates fresh `iid` with settled history `H = seed` and empty `Q`. The current-state observation records the seed. |
| `declare` | On fresh `Ok` (none of the submitted former/constructor or ordinary member keys present at entry) append the original block and delta to `Q` and emit a fresh receipt; record inline/flagged completions provisionally. Otherwise `Ok` emits a duplicate receipt for the pre-existing occurrences; require full membership and zero installation delta. An `Err` retains `H` and the saved frames, leaves any working debris uncertified and reflects post-state poison. `declaration.rs:223-291`, `declaration/identical.rs:353-440,445-469` |
| `flush` (`Ok`) | Moves the entire ordered suffix `Q` into `H`, clearing `Q`; emits a settled-state observation for `H` (every fresh safe member now owes its judgment at its own predecessor). On `Err`: sets `failed`, leaves `H` unchanged, emits retained-prefix observation for `H`. |
| `checkpoint` / `commitCp` / `rollbackCp` | Promote `Q` in order on an opening settlement (§1.2); push a mark only on successful open. Successful commit promotes and pops the top mark, restoring a closing module’s partial definitions. Successful rollback restores that mark, discards `Q`, clears failure and drops scratch copy reservations; earlier raw syntax handles survive even if their reservation does not. A refused plain commit/rollback leaves the active frame, but rollback moves the supplied token even on refusal. `parse/transaction.rs:483-556`, `parse/views.rs:121-152` |
| `whnfUnder` / `inferUnder` / `defEqUnder` | On `Ok` (or `Err` with `!post.transaction_failed ∧ post.jobs.isEmpty ∧ post.pending.isEmpty`): settles `Q` into `H` and emits a settled-state observation; on `Ok`, also emits a query observation anchored at that post-flush `H`, captured operands, and post-call arena. On flush `Err`: leaves `H` intact, emits no query observation. |
| Artifacts | Begin/import promote the prior suffix on the first retained opening settlement (§1.2). Successful begin saves publication then module marks. Successful commit promotes the module suffix, records its byte delta/registry, pops both marks and emits the returned section. Successful import appends its replay occurrence and installation delta with exact bytes, module/dependency plan and addresses. Explicit rollback restores the outer mark. Commit error before owner match leaves the stack intact; after match the error cleanup restores the publication mark. Read actual surviving owners on return, including by-value loss of the token. A failed import contributes no replay. `artifact/mod.rs:163-215,217-262,278-316` |
| Snapshots | A successful ordinary or bootstrap load starts a new epoch with the exact acquired image. On an actual destination rename, emit the ordinary/bootstrap writer’s serialized projection of `H ++ Q` at quiescence, including inline-only or already internally joined suffixes without an explicit flush; that image owes their ordered judgments. `write` borrows its input; keep its caller journal unchanged. `create` publishes from the actual trusted export bytes it read. `path` alone computes a path. `parse.rs:307-317`, `snapshot.rs:34-41,75-103,118-132,139-191` |
| Builders, views, inspection, limits, memory | Preserve `H,Q` and marks. A builder returns the live slot containing precisely the supplied constructor; a row/syntax inspection returns the captured cell, a count its actual size, a view result its selected structural key/identity or current generation. Registration, mask, routing and memory operations obey their own field updates. In particular direct module entry has no flush; a minted copy may still have no row. A physical row inspection never certifies a pending job. `parse/views.rs:483-516,522-606,609-677`, `parse.rs:355-409,1944-1960` |

The fold is total on boundary data. Use an explicit discrepancy value with a compulsory failing structural obligation for missing IDs, incompatible frame effects or a missing mandatory delta. A prefix with no live inputs still records actual file products. On poisoned inputs preserve the last settled cut; the extra working suffix need not form complete blocks.

## 2. Reading Rust syntax into `Metalean`

The least finite-derivation relation reads the actual name, universe and expression cells at the call, including the `Const` level vector. `expr_ast.rs:10-23`, `level_ast.rs:7-13`, `term.rs:174-183,213-217,383-405` Its output is the core syntax of `M/Syntax/Expr.lean:57-113`, including saturated inductive/quotient heads. `keys`, `levels` and `nodes` below are exactly the captured physical arena cells at the supplied index, or `none` outside its extent; mapped cells use the fixed byte-format equations. For declarations use the pre-call arenas for submitted syntax and the post-call delta/arenas for installed syntax. Named applications, literals and selectors use the derived terms of `ideas/calculus-boundary.md:25-65`; no evaluator or unverified name table supplies a logical meaning.

### 2.1 Names, occurrences, and role-coordinate bindings

```lean
/-- Cell values use the represented UTF-8 string and exact nonnegative BigUint value. -/
inductive NameKeyDenotes (keys : Nat → Option Kernel.env.NameKey) : U32 → Lean.Name → Prop where
  | root {n}     : keys n.val = some .Root → NameKeyDenotes keys n .anonymous
  | str  {n p s m} : keys n.val = some (.Str p s) → NameKeyDenotes keys p m →
                     NameKeyDenotes keys n (.str m (stringContents s))
  | num  {n p k m} : keys n.val = some (.Num p k) → NameKeyDenotes keys p m →
                     NameKeyDenotes keys n (.num m k.toNat)

/-- Unique identity of a live installed row occurrence across epochs, rollbacks, and copies. -/
structure Occurrence where
  epoch      : InputId
  eventIdx   : Nat
  rowInBlock : Nat
  deriving DecidableEq

/-- Undecorated public logical coordinate in `E : Env ζ`: identifies the exact entry head and
component ordinal, without decorations (`onlyProp`, `Perm`) that could bypass injectivity. -/
inductive RoleCoord {ζ : Sigs} : Type where
  | const    (kind : ConstKind) (nlevels : Nat) (η : Head ζ (.const kind nlevels))
  | ind      {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
  | ctor     {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
  | recr     {ι : IndSig} (η : Head ζ (.inductive ι)) (s : ι.SortIdx)
  | quotTy   (η : Head ζ .quot)
  | quotMk   (η : Head ζ .quot)
  | quotLift (η : Head ζ .quot)
  | quotInd  (η : Head ζ .quot)

/-- Per-inductive-block public decoration data (one fixed set per `η : Head ζ (.inductive ι)`,
shared coherently across all constructors and recursors of that block). -/
structure IndBlockDecor {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι)) where
  ctorPerm  : (s : ι.SortIdx) → (c : Fin (ι.allNctors s)) → Perm (ι.allCtorArity s c)
  srcFields : (s : ι.SortIdx) → (c : Fin (ι.allNctors s)) →
              Ctx ζ ι.nlevels ι.nparams (ι.nparams + ι.allCtorArity s c)
  onlyProp : Bool       -- elimination convention of the mutual package
  -- §3.2 requires the typed exchanges and true public field/IH orders for these data.

/-- `pre` includes the known private seed, including through a loaded base. -/
structure BindingTable {ζ : Sigs} (E : Env ζ) (pre : punitEnv.as ⟶ E.as) where
  resolve   : U32 → Option Occurrence                       -- structural placements in the captured read scope
  coord     : Occurrence → Option (RoleCoord (ζ := ζ))      -- public logical coordinate of each safe occurrence
  indDecor : ∀ {ι} (η : Head ζ (.inductive ι)), Option (IndBlockDecor E η)
  -- Role-coordinate injectivity: distinct live safe occurrences never share a public coordinate,
  -- and no public occurrence ever binds to the private `PUnit` seed head `ηU := Head.here.map pre.sigs`.
  coordInj  : ∀ o₁ o₂ rc, coord o₁ = some rc → coord o₂ = some rc → o₁ = o₂
  seedPriv : ∀ o rc, coord o = some rc → rc.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre.sigs).position
  support  : Lean.Name → Option Occurrence   -- designated structural binding at this cut

structure World where
  ζseed ζ : Sigs
  seedEnv : Env ζseed
  E : Env ζ
  seedFromPUnit : Env.Prefix punitEnv seedEnv
  aboveSeed : Env.Prefix seedEnv E
  atScope : ReadScope → BindingTable E (seedFromPUnit ≫ aboveSeed)
```

`entryIndex` is the position of the underlying head for every role constructor; seed privacy covers constructor and recursor roles too. `ReadScope` is the captured epoch/event, arena, routing, visibility mask and package stage. All `atScope` tables at the same completed world share the same `coord` and block decorations. A view-only call may change `resolve` and `support` at the same logical cut. `resolve` is exactly the graph from captured arena name slots (via `NameKeyDenotes`) to permitted structural placements in the captured predecessor/stage, not a fresh display lookup. `support k = some o` exactly when the captured placement for the structural builtin name `k` in this scope is `o` (canonical name components, with any recorded writer-to-receiver relocation). Prove that the implementation’s `Known` selection and emitted constructors denote those coordinates; declaration references in older bodies retain their original binding. `Realizes` ties both graphs and the domain of `coord` to the catalogue; each public package has exactly its §3.2 decoration. Distinguish a copied row from its original even when both occur in the same judgment. `env.rs:84-98,290-305`, `nbe.rs:751-770,2941-2968`, `parse/views.rs:501-516,609-674`, `M/Checker/Value/RawSound.lean:65-69`, `M/Syntax/Sig.lean:73-98,287-291`

### 2.2 Universes (`RawUnivDenotes` and `UnivDenotes`)

```lean
/-- Raw ordered universe-tree reading under a duplicate-free parameter vector `ps` (`ps.Nodup`).
Preserves exact tree syntax for source comparison and nested specialization keys
(`level_ast.rs:7-13`, `M/Level/Raw/Basic.lean:15-28`). -/
inductive RawUnivDenotes (levels : Nat → Option Kernel.level_ast.Univ) (ps : List U32)
    (hnodup : ps.Nodup) : U32 → RawLevel ps.length → Prop where
  | zero  {l}     : levels l.val = some .Zero → RawUnivDenotes levels ps hnodup l .zero
  | param {l p} {i : Fin ps.length} :
      levels l.val = some (.Param p) → ps[i] = p →
      RawUnivDenotes levels ps hnodup l (.param i)
  | succ  {l a u} : levels l.val = some (.Succ a) → RawUnivDenotes levels ps hnodup a u →
                    RawUnivDenotes levels ps hnodup l (.succ u)
  | max   {l a b u v} : levels l.val = some (.Max a b) →
      RawUnivDenotes levels ps hnodup a u → RawUnivDenotes levels ps hnodup b v →
      RawUnivDenotes levels ps hnodup l (.max u v)
  | imax  {l a b u v} : levels l.val = some (.IMax a b) →
      RawUnivDenotes levels ps hnodup a u → RawUnivDenotes levels ps hnodup b v →
      RawUnivDenotes levels ps hnodup l (.imax u v)

/-- Calculus universe reading: projects the raw tree into `Metalean.Level ps.length`
(extensional equality at every natural valuation, `M/Level/Quot/Basic.lean:16-50`). -/
def UnivDenotes (levels : Nat → Option Kernel.level_ast.Univ) (ps : List U32) (hnodup : ps.Nodup)
    (l : U32) (u : Level ps.length) : Prop :=
  ∃ r, RawUnivDenotes levels ps hnodup l r ∧ u = ⟦r⟧
```

Both `RawUnivDenotes` and `UnivDenotes` are strictly functional (because `hnodup : ps.Nodup` pins `i : Fin ps.length` uniquely).

### 2.3 Let-bearing local telescopes (`LocalTele`) and `ExprDenotes`

Read every binder annotation. Preserve let syntax in the result, using the simultaneous substitution of local definitions in judgments about dependent selectors. A plain type-only context loses the meaning of `A` in `let A : Type := S; fun x : A => Proj S 0 x`. `M/Syntax/Expr.lean:321-341`, `M/Typing/Defs.lean:203-208`, `ideas/calculus-boundary.md:106-109`

```lean
/-- Local telescope with genuine variables (`snocVar`) and local definitions (`snocLet`),
mapping `n` source binders into a variable-only `Metalean` context `toCtx : Ctx ζ ℓ 0 m`
via the simultaneous let-substitution `letSubst : Subst ζ ℓ n m` (`ideas/calculus-boundary.md:108`). -/
inductive LocalTele (ζ : Sigs) (ℓ : Nat) : (n m : Nat) → Type where
  | nil     : LocalTele ζ ℓ 0 0
  | snocVar {n m} (Ξ : LocalTele ζ ℓ n m) (A : Expr ζ ℓ n) : LocalTele ζ ℓ (n + 1) (m + 1)
  | snocLet {n m} (Ξ : LocalTele ζ ℓ n m) (A v : Expr ζ ℓ n) : LocalTele ζ ℓ (n + 1) m

def LocalTele.letSubst : LocalTele ζ ℓ n m → Subst ζ ℓ n m
  | .nil           => Fin.elim0
  | .snocVar Ξ _   => Subst.lift Ξ.letSubst
  | .snocLet Ξ _ v => Subst.extend Ξ.letSubst (v.subst Ξ.letSubst)

def LocalTele.toCtx : (Ξ : LocalTele ζ ℓ n m) → Ctx ζ ℓ 0 m
  | .nil           => .nil
  | .snocVar Ξ A   => Ξ.toCtx.snoc (A.subst Ξ.letSubst)
  | .snocLet Ξ _ _ => Ξ.toCtx
```

`denoteCoord E B rc us` has exactly the following clauses. A missing decoration or incorrect level arity gives `none`; in-range vectors use their entries in order. `HeadSpec.term` closes the saturated body by λ over its telescope. `M/Checker/Value/PartialHead.lean:149-161`

- An ordinary constant reads as `.const η ls`. A former reads as `(indHeadSpec E η s ls).term`. A constructor reads as `(ctorHeadSpec E η s c ls (d.ctorPerm (.inl s) c) (d.srcFields (.inl s) c){ls}).term`. `M/Checker/Value/PartialHead.lean:707-715,773-790`
- A recursor takes the block levels, prefixed by the motive level unless `onlyProp`, in which case the motive level is zero. `recrHeadSpecWithPerm` denotes the **specified syntax**: λ over the public telescope of §3.2, then the saturated `.recr η s ls l` at its parameters, motives, adapted minors, indices and major. Each core minor adapter is λ over positional fields and IHs followed by the public minor applied to those variables in public field and IH order, including each auxiliary specialization. `recrHeadSpec` itself uses canonical order. `M/Checker/Value/PartialHead.lean:918-937`, `M/Syntax/Inductive/Recursor.lean:709-725`, `ideas/inductive-admission.md:242-252`
- For each quotient coordinate map `HeadSpec.term` over `quotHeadSpec E η kind us`, with arities 1/1/2/1 for type/mk/lift/ind. `M/Checker/Value/PartialHead.lean:967-1013`

Write `C(k,us)` for the partial composition `B.support k >>= B.coord >>= (fun rc => denoteCoord E B rc us)` at this world. Interpret the following as syntax equations in `Option`, propagating a missing head only when used. `N(0)=C(Nat.zero,[])`, `N(k+1)=C(Nat.succ,[]) (N(k))`; the Nat roles in a certified Nat package are its actual family and constructors 0/1. `L([])=C(List.nil,[0]) C(Char,[])`; `L(c::cs)=C(List.cons,[0]) C(Char,[]) (C(Char.ofNat,[]) (N(c.toNat))) (L(cs))`; `S(text)=C(String.ofList,[]) (L(text.toList))`. Juxtaposition builds `.app`; characters are Unicode scalars in order. For each admitted literal prove its expansion has the type at the actual `Nat` or `String` coordinate, respectively. There is **no kind restriction** on the String/List/Char support coordinates in these syntax equations. Axiom-backed `List`, `List.nil`, `List.cons`, `Char` and `Char.ofNat` read by `.const`; a constructor-headed `String.ofList` can use them. Rust’s admission gate tests safe signatures and the `ofList` body shape. Its evaluator can separately check a literal’s own expansion. `Expr.strLit` is a derived specialization only under its stronger head witnesses and typed β-equations. `term.rs:57-73`, `builtins.rs:163-183`, `parse.rs:1804-1827`, `nbe/string_schema.rs:13-63,108-208`, `nbe.rs:2839-2877,2905-2937`, `M/Checker/Acceleration/Literal.lean:119-134,148-164`

```lean
def liftFree (φ : U32 → Option (Var n)) := fun f => (φ f).map Fin.castSucc
/-- Declarative structural reading of a Rust `Expr` handle `e` under duplicate-free universe
parameters `ps`, let-bearing local telescope `Ξ : LocalTele ζ ps.length n m`, and optional
query free-variable map `φ : U32 → Option (Var n)` (empty for all declarations). -/
inductive ExprDenotes {ζ : Sigs} (E : Env ζ) (K : HeadRuleSet ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre)
    (nodes : Nat → Option Kernel.expr_ast.Node)
    (levels : Nat → Option Kernel.level_ast.Univ)
    (ps : List U32) (hnodup : ps.Nodup) :
    {n m : Nat} → LocalTele ζ ps.length n m → (U32 → Option (Var n)) →
    U32 → Expr ζ ps.length n → Prop where
  | bound {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ e} {idx : U32} (hlt : idx.val < n) :
      nodes e.val = some (.Bound idx) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.var ⟨n - 1 - idx.val, by omega⟩)
  | free {Ξ φ e fv v} :
      nodes e.val = some (.Free fv) → φ fv = some v →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.var v)
  | sort {Ξ φ e l u} :
      nodes e.val = some (.Sort l) → UnivDenotes levels ps hnodup l u →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.sort u)
  | const {Ξ φ e cname us ls occ rc t} :
      nodes e.val = some (.Const cname us) →
      B.resolve cname = some occ → B.coord occ = some rc →
      List.Forall₂ (UnivDenotes levels ps hnodup) us.toList ls →
      denoteCoord E B rc ls = some t →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e t.wkClosed
  | app {Ξ φ e f a f' a'} :
      nodes e.val = some (.App f a) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ f f' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ a a' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.app f' a')
  | lam {Ξ φ e t b t' b'} :
      nodes e.val = some (.Lam t b) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ t t' →
      ExprDenotes E K B nodes levels ps hnodup (Ξ.snocVar t') (liftFree φ) b b' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.lam t' b')
  | pi {Ξ φ e t b t' b'} :
      nodes e.val = some (.Pi t b) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ t t' →
      ExprDenotes E K B nodes levels ps hnodup (Ξ.snocVar t') (liftFree φ) b b' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.forallE t' b')
  | letE {Ξ φ e t v b t' v' b'} :
      nodes e.val = some (.Let t v b) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ t t' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ v v' →
      ExprDenotes E K B nodes levels ps hnodup (Ξ.snocLet t' v') (liftFree φ) b b' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.letE t' v' b')
  | natLit : nodes e.val = some (.Nat k) → N E B k.toNat = some t →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e t.wkClosed
  | strLit : nodes e.val = some (.Str s) → S E B (stringContents s) = some t →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e t.wkClosed
  | proj {ι : IndSig} {η : Head ζ (.inductive ι)} {Ξ φ e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx d} :
      nodes e.val = some (.Proj owner idx s) →
      B.resolve owner = some occ → B.coord occ = some (.ind η sSort) →
      B.indDecor η = some d → (∀ c' : Fin (ι.nctors sSort), c' = c) →
      (hlt : idx.val < ι.allCtorArity (.inl sSort) c) →
      fieldIdx = splitFields ((d.ctorPerm (.inl sSort) c).toMeta ⟨idx.val,hlt⟩) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ s s' →
      -- Side typing evaluated in `Ξ.toCtx` under `Ξ.letSubst` (`ideas/calculus-boundary.md:59,108`):
      E[Ξ.toCtx] ⊢[K] s'.subst Ξ.letSubst :
        .ind η sSort ls (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim →
      StageOwnerOK K η → GenericProjOK E η (Head.here.map pre.sigs) sSort c hi ls v fieldIdx →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e
        (canonicalProjTerm E η (Head.here.map pre.sigs) sSort c hi ls v ps_raw fieldIdx s')
```

Use `K = .all` on completed worlds and the §3.2 rule set during formation. `StageOwnerOK K η` means all head rules are permitted at `η` (automatic in a completed world; excludes the new head in F/C/R₀). Obtain the private-stage generic certificate for an older owner by transport from the predecessor, with receiver typing under `K`. `splitFields` splits the positional `Fin (ordinary + recursive)` at the ordinary count. `hi : IsEmpty (Fin (ι.nindices sSort))`. `GenericProjOK` is a calculus `Prop`: it requires a unique constructor, legal elimination, a typed canonical motive, its case equality, and certificates for earlier fields used. It contains no Rust-inferred type, cache bit or computed checker result. `canonicalProjTerm` is explicit recursor syntax. `M/Checker/Value/Projection.lean:1485-1503,1733-1769`

For fixed `E,K,B,nodes,levels,ps,hnodup,Ξ,φ` abbreviate the final two arguments of `ExprDenotes` by `R`, and write `σ := Ξ.letSubst`. Define `TypedRead R h r T := R h r ∧ (E[Ξ.toCtx] ⊢[K] r.subst σ : T) ∧ ∀ r′, R h r′ → (E[Ξ.toCtx] ⊢[K] r.subst σ ≡ r′.subst σ : T)`. Require this universal clause for each typed reading certified below, including signatures, bodies and successful query results. Untyped `App (Sort 0) (Sort 0)` has a structural reading and need not have a typed reflexivity proof. Projection-free readings in a fixed scope are syntactically functional. **Open:** lift selector congruence and level uniqueness through these constructors, local definitions and transport; the existing lemmas require well-formedness and typed premises. `M/Metatheory/Unique.lean:151-156`, `M/Metatheory/Injectivity.lean:34-46`, `M/Checker/Value/Projection.lean:1896-1909,2357-2369`

## 3. Declarations, inductive blocks, and `Realizes`

### 3.1 Ordinary declarations, quotients, flagged rows, and duplicates

`SafeDecl(d) := ¬d.unsafe_ ∧ ¬d.partial` for installed rows (`env.rs:84-92`). Define `StepDecl captured rows W₀ W₁` by cases on the **submitted** variant/flags. Require fresh expected member keys, actual physical name/level/flag/kind and ordered membership equality, preserved old bindings under the prefix embedding and exactly the new bindings stated here. Compare terms in the captured and installed arenas as decoded structural trees, preserving raw universe order. A displayed existential typing includes `TypedRead` at the same type. All captured universe vectors use the caller’s actual ordered structural names. `declaration.rs:61-133,166-189,223-291`

- **`Declaration::Axiom { signature, unsafe_: false }`:** `signature.params.Nodup`, stored `d.ty` equals submitted `signature.ty`, `ExprDenotes E₀ .all B₀ … d.ty A`, `∃ u, E₀[.nil] ⊢ A : .sort u`; extends `E₀` by `Entry.axiom A` (`M/Typing/Env/Defs.lean:22-24`) and binds the new occurrence to `.const .axiom ps.length Head.here`.
- **`Declaration::Definition { signature, value, hints, safety: Safe }`:** `signature.params.Nodup`, stored `d.ty` and `d.kind.value` equal submitted `signature.ty` and `value` (preserving `hints` as metadata), `ExprDenotes E₀ .all B₀ … d.ty A`, `ExprDenotes E₀ .all B₀ … value v`, `∃ u, E₀[.nil] ⊢ A : .sort u`, `E₀[.nil] ⊢ v : A`; extends `E₀` by `Entry.def A v` (`M/Typing/Env/Defs.lean:31-34`) and binds the new occurrence to `.const .def ps.length Head.here`.
- **`Declaration::Theorem { signature, value }` and `Declaration::Opaque { signature, value, unsafe_: false }`:** `signature.params.Nodup`, stored `d.ty` equals submitted `signature.ty`, `d.kind = Kind::Opaque`, `ExprDenotes E₀ .all B₀ … d.ty A`, and **using the submitted `value` captured at submission before erasure** (`declaration.rs:265-278`), `ExprDenotes E₀ .all B₀ … value v`, `∃ u, E₀[.nil] ⊢ A : .sort u` (with `u = .zero` for `Theorem`), `E₀[.nil] ⊢ v : A`; extends `E₀` by `Entry.opaque A` (`M/Typing/Env/Defs.lean:26-29`, justified by witness `v`) and binds the new occurrence to `.const .opaque ps.length Head.here`.
- **`Declaration::Quotient { signature, kind }` (`quotient.rs:16-93`):** binds the submitted primitive at its own step: type before ctor, ctor before either eliminator. For `"type"` (`Quot`), anchors the exact safe predecessor `Eq` family (`(E₀.get ηEq).block = Eq.block`), extends `E₀` by `Entry.quot ηEq` (`M/Typing/Env/Defs.lean:36-38`), and checks the canonical `Quot` type formula; for `"ctor"`, `"lift"`, `"ind"`, extends `B` at that same `ηQuot` head with `.quotMk`/`.quotLift`/`.quotInd`, matching the four canonical signature formulas of `ideas/inductive-admission.md:279-298` and their core quotient computation rules.
- **Flagged rows.** Match the fresh flagged source and installed mixed rows structurally, retaining original kinds and flags under any partial mask. Add no logical head/rule; fresh `MutualDefinitions` with `Safety::Safe` is refused. An all-present group follows the duplicate branch. `parse.rs:1180-1196,1230-1235`, `declaration.rs:296-324`, `parse/views.rs:568-606`
- **Duplicates (`declaration/identical.rs:353-440`):** acknowledged against the exact pre-existing `Occurrence`(s) with their existing status (pending or settled), adding no entry or binding. Require agreement on the submitted signature and the kind-specific identity comparison, which may compare theorem fingerprints. A new proof of the submitted body does not follow from that comparison.

### 3.2 Inductive blocks: full goal vs named weaker positional theorem

For a fresh safe `Declaration::Inductive(block)` the successor is exactly `⟨_, E₁⟩ := ⟨_, E₀.snoc (.inductive I)⟩` for one `I` with `InductiveBlockWF E₀ I`, head `η = Head.here` and both conjunction members below. **Open** for the typed installer. `declaration.rs:64-86,279-282`, `inductive.rs:507-591`, `M/Typing/Env/Defs.lean:40-42`

1. **Submitted block correspondence (`SubmittedIndCorresp E₀ I decor block`):**
   - `ι.nsorts = block.types.length`, `ι.nparams = block.params`, `ι.nlevels = ps.length` (`ps.Nodup`), and `ι.nctors s = block.types[s].constructors.length`, `ι.nindices s = block.types[s].indices`, `ι.allCtorArity (.inl s) c = block.types[s].constructors[c].fields`, preserving family order, constructor order, index counts, and field counts.
   - Each submitted family signature `T_s.ty` reads in predecessor `E₀` to a type `TypeEq`-equal in `E₀` to the telescope of `I`'s sort `s` in `E₀` (whose weakening into `E₁` matches `(indHeadSpec E₁ η s Level.param).type`).
   - Read every **whole** constructor type in the family-only scope, including common parameters, owner and return indices. Require its typed equality to the public constructor telescope ending at that indexed family. `TypedFieldExchange` requires the public and positional field contexts, with common parameters fixed, and the specific two variable substitutions induced by `ctorPerm` and its inverse: each is well typed into the opposite telescope, the composites fix each variable, and they carry domains, result indices and each recursive field/IH at its actual specialization. The exchange need only be typed; convertible written domains need not coincide syntactically. Use the `F`, `C`, `R₀` stage equations of `ideas/inductive-admission.md:30-38` (earlier rules unrestricted; new head `.indDF`, then add `.ctorDF`, then `.recrDF`). Disallow projections of the current block in these stages. Type the applied oriented RHS at the symbolic redex type in `R₀`; prove the computation equation only in the completed world. No new projection/ι shortcut or assumed `EnvWF E₁` justifies formation of `I`. `ideas/inductive-admission.md:26-38,131-175`, `M/Typing/Defs.lean:685-690,696-715`
   - For nested blocks, `I`'s auxiliary sorts match the exact finite closure of public specializations specified by `ideas/inductive-admission.md:145-175,203-211`: structural keys `(predecessor_block, member, raw_level_trees, abstracted_param_trees)` excluding trailing indices, sibling registration in family order, FIFO discovery order, capture-avoiding restoration, and exact selected IH slots.
2. **Generated package correspondence (`GeneratedRecCorresp E₁ η decor installed`):**
   - The expected ordered public roles are the submitted families, their constructors, each `T_s.rec` and each `T₀.rec_(a+1)` for the numbered closure. Compare **exactly** these keys/kinds/arities and physical metadata with the actual delta; require the canonical exposed types of the same block under the typed exchanges. For each recursor `idx`, require its signature read to be `TypeEq`-equal to the adapted public wrapper type at its actual level convention. `env.rs:26-52`, `ideas/inductive-admission.md:203-211,228-249`
   - Compare its ordered rule vector positionwise to the vector indexed by **all** `Fin (ι.allNctors idx)`, with equal lengths. For each expected constructor compare the actual label, field count and **oriented submitted-format syntax** of the stored RHS to the capture-avoiding public schema of §10: λ over parameters/motives/minors/fields, then *that constructor’s* minor applied to its ordered fields and the prescribed IHs, each calling its designated target at its own binders, indices and payload. Compare trees with the specified `eqProj` erasures and structural levels, before conversion or use of the new ι rule. Separately require the actual RHS’s reading and typed equality with the saturated redex under every well-typed instantiation. `ideas/inductive-admission.md:28-32,242-254`, `M/Typing/Defs.lean:233-271`

`PositionalInductiveOnlySound A` is the same boundary proposition with the local inductive clause replaced, for every fresh safe inductive, by existence of a positional `I` with `InductiveBlockWF E₀ I`, successor `⟨_, E₀.snoc (.inductive I)⟩`, and `KInductive.Denotes (E₀.snoc (.inductive I)) .here kI ((E₀.snoc (.inductive I)).get .here).block` for the positional fields of this actual package (same arities, telescopes, indices, targets and auxiliary witnesses), and type formation of each installed recursor signature and typing of each actual rule at its symbolic redex type. It gives no source-field or oriented-generator correspondence for that block. `checkGeneralInductive_sound` supplies the positional extension only for a matching successfully checked `kI` over a valid denoting predecessor with valid acceleration. The Rust bridge remains **Open**. `M/Checker/Value/CheckSound.lean:3576–3587`, `M/Checker/Value/Syntax.lean:1029-1075,1093-1137`

### 3.3 `Realizes` and the bidirectional axiom ledger

For fixed structural plans and root assignments let `D` assign a `World` to each required history cut and its stages. `Diagram` denotes the restriction of the §4.1 family to its required cuts; `D[h]` carries the membership proof, inherited on every recursive predecessor. The completed-history constructors are fresh seed, loaded seed, addition of a submitted block, and replay on a prior history; `h.snoc ev` retains the submission even if its physical delta is empty. Write `D[h]` for the world at cut `h`, including its epoch. Define the following predicates by structural recursion (bracket notation denotes the indicated data equations):

```lean
def Realizes (D : Diagram) : (h : HistoryCut) → Prop
  | .fresh i => FreshSeedEq D[.fresh i]                          -- punitEnv, empty public maps
  | .loaded b => BaseEq D b                                   -- exact selected root or producer
  | .snoc h ev => Realizes D h ∧ StepDecl ev.captured ev.rows D[h] D[h.snoc ev]
  | .imported h acq => Realizes D h ∧ ReplayEq D h acq

def CutOK (D : Diagram) (h : HistoryCut) : Prop :=
  Realizes D h ∧ EnvWF D[h].E ∧ CatalogueEq D h ∧ AxiomLedger h D[h]
```

`FreshSeedEq` fixes `seedEnv = E = punitEnv`, both arrows reflexive, and empty public maps. `BaseEq` fixes `seedEnv = E`, `aboveSeed = refl`, and equates that seed and its public catalogue to the interpretation of the exact acquired bytes in §4.1, transported into this epoch. Root/producer comparisons are under the product’s own encoding projection. `ReplayEq` requires the receiver to extend its preceding world by precisely the section delta, in block order, under an injective map of the actual row/dependency addresses, preserving declared types, transparent bodies, opaque status, rules and flags; every identified source dependency must map to its matching existing receiver coordinate. Both clauses require actual decoding/installation equality and either a prior writer’s certified bytes or that root’s assigned interpretation. Every local/replay step retains the same epoch seed and composes `aboveSeed` with exactly its zero, one or ordered multiple logical snoc steps; it cannot reset the seed after an axiom. Saved cuts and duplicates reuse their original cut. For a section-only cut use its source dependency history as below; its embeddings into a larger writer or receiver need not be prefix arrows. A flagged block is the zero-logical-entry case of `StepDecl`. `artifact/decls.rs:695-741`, `snapshot.rs:260-289,295-325,335-425`

`CatalogueEq` means `dom(B.coord) = safeOccurrences(h)`, each coordinate equals its introducing role under the prefix/relocation map, and the image comprises exactly the public roles introduced so far. Every logical entry arises from a seed, import or specified introduction; uninstalled Quot wrappers, internal auxiliaries and externally omitted recursors are not separate public rows. No root or local step may supply an extra logical entry. For a source base with omitted recursors enumerate actual rows and their fixed role ordinals from the source package. Apply coverage also inside loaded bases. `AxiomLedger h W` is the restriction to axioms: `[(o, position, levelBinders, typeAtIntroduction)]` computed from retained local, loaded and replayed safe axiom occurrences is the graph of a bijection onto *all* `Entry.axiom` positions in `W.E`, with precisely those arities and types under the declared embeddings. An imported or recovery axiom counts. `M/Typing/Env/Defs.lean:20-53`, `M/Syntax/Env.lean:129-139`

`KEnv.Denotes` (`M/Checker/Value/Syntax.lean:1295-1298`) and `checkDecl_sound` (`M/Checker/Value/CheckSound.lean:4184–4242`) are proof devices and do **not** appear anywhere in `Realizes` or the end signature.

## 4. The theorem

### 4.1 Interfaces for provenance, roots, queries, and coherent worlds

For `boundary(e)` with no semantic cut the plan is empty. `EvidencePlan p o` has a node for each actual acquisition supporting `o`’s full retained history, or the producing delta and its dependencies for a section. At each such node choose a matching **earlier** observed writer with identical bytes, compatible pinned format/checking identity and matching source dependency addresses (structural tests) if one exists, otherwise a leaf identified by that outside acquisition. Recurse at the selected writer’s cut. No node for a fresh local submission; a trusted export read by `create` is an acquisition. Define `defaultPlan` by the least matching earlier event index, else the actual external coordinate. Recursion decreases the event index; no typing test guards the default. `unionLeaves` is the finite union of selected leaf coordinates. A root-free singleton always admits the empty assignment.

`RootAssignment L := (b : {k // k ∈ L}) → SourceWorld b.val`. `RootPremises L a := (∀ b, ExternalBytesEq b (a b) ∧ EnvWF (a b).E ∧ CatalogueAndLedgerAtRoot b (a b)) ∧ SharedDependenciesAgree a`. The empty function and empty conjunction discharge this at `L = ∅`. `ExternalBytesEq` fixes independent **source-side** format equations for actual record tags, lengths, pools, structural names, terms, ordered block/row membership and dependency references, and matches public types, transparent bodies, rules and flags by §§2–3. An external erased opaque needs a valid binding; its original submitted proof is not recovered. The root ledger is enumerated from the source records and their safe flags; it matches every root axiom in both directions. Root coverage includes everything above the private seed. On shared dependency coordinates require equal bindings and operations under the stated embeddings. The source evidence for a section covers its declared dependency closure and its ordered delta. Establish the binding-preserving embedding into the receiver as a conclusion. Neither loader correctness nor a local typing verdict is a field. Require digest-to-byte binding only for dependencies identified by digest alone. `flat.rs:72-85,130-205`, `snapshot.rs:260-289,295-325,335-425`, `artifact/arena.rs:405-442,520-576`, `artifact/manifest.rs:58-122`

For a section product select its declared dependency closure and ordered module blocks, with the actual source row addresses, in their producing order. A predecessor in this restricted history is the earlier subsequence of that history. Require every explicit and implicit binding and certified operation used by the delta to be preserved there. Relate it to any selected full writer history by the induced order-preserving head embedding; this restriction and its typing are conclusions, not tests choosing the plan. A full snapshot uses its entire encoded catalogue. `requiredCompletedCuts J plans` is the predecessor closure of the selected observations’ settled cuts, replay-support cuts and recursively selected writers’ cuts. For a pending receipt include its settled base, not its provisional predecessors; the latter become completed cuts at promotion. `WorldFamily p J plans roots` assigns worlds on the union of the selected cuts, **all their predecessors and package stages**, and all cited prior writer cuts (restricted cuts for section products). `Coherent D` requires its root restrictions equal the given assignments and its maps agree on shared cuts, original occurrence coordinates, actual restored frames, dependency embeddings and writer publications. On overlap terms agree after the specified transport, up to typed equality for implicit readings. Equal logical cuts may carry distinct captured lookup scopes. Different placements have distinct occurrence IDs, even when linked by an import embedding.

For `QueryPost D o`, peel the first `n` written λ/let binders of the captured input, in order. Work directly with the remaining raw tree under these de Bruijn binders (`φ` empty for source syntax); this specifies opening independently of worker temporaries. For a semantic query require safe scoped syntax: every bound index lies below its binder depth, no raw free IDs escape, level parameters occur in the ordered duplicate-free vector, and explicit and needed implicit references have safe bindings in the query’s physical scope. These tests do not ask for a reading or typing of the inferred body. For every represented first-operand telescope `Ξ`, require the following when it is well formed: at each prefix `A[σ]` is a type, and a let has `v[σ] : A[σ]`, with `σ = Ξ.letSubst` at that prefix. The empty telescope has its unique representation. For conversion peel both operands and interpret both bodies under the first operand’s locals; comparing independently closed terms with different written telescopes does not follow. No query guard restricts declaration acceptance. `parse/query.rs:14-83`, `check.rs:256-291`

- `inferUnder = Ok res`: require `res` to have the returned `n` Πs with the corresponding domains, a reading `T` of their body, and a reading `e` of the input body with `E[Ξ.toCtx] ⊢ e[σ] : T[σ]`. Require typed coherence of both readings, including type formation for `T[σ]`. Input body reading/typing is a conclusion.
- `whnfUnder = Ok res`: for every read, typed body `e[σ] : T`, require `n` reclosed λs with the corresponding domains and a reading `w` of their body such that `E[Ξ.toCtx] ⊢ e[σ] ≡ w[σ] : T`. Compare domains after prior let substitutions. For `n=0` use the returned term itself.
- `defEqUnder = Ok true`: for read operands typed at a common `T` under the shared opening, require their typed equality there. `Ok false` and refusals carry state framing only. A failed query can still settle declarations (§1.2).

`PhysicalAt (.discrepancy _) := False`. For ordinary observations `PhysicalAt o` compares the captured physical catalogue with `H ++ Q` at a ready current cut or with the recorded catalogue at a saved cut. On poison retain the pre-failure accepted cut and frames; the physical working suffix may contain unjudged debris. Apply the active partial mask when comparing rows. At `boundary(e)` require all mandatory effects of §1: successful snapshot writers have the destination rename, successful section commits their returned bytes and registry entry, successful acquisitions their source and installed delta/epoch. Missing effects, rows or transition data create a discrepancy. Apply structural comparisons to token/epoch, registry, routing and saved frames. This is a structural obligation independent of valid external worlds; lazy acquired rows can be identified by byte addresses. Define `ExactAt D o` by cases with `CutOK D h` for each settled semantic cut of the case. The boundary itself owes its structural effect; it may have no semantic cut. Current/saved cuts owe agreement there; fresh receipt, its settled base `H` and the actual submission/delta in `Q` with its structural predecessor (typing due on promotion); duplicate, exact old occurrences/status with zero delta; successful query, `QueryPost D o`; product, the writer’s expected catalogue projection/delta encodes precisely the published bytes, with the given interface, dependency addresses and occurrence bindings. `CutOK` is also required along each selected producing history. At a snapshot product the cut is the ordered writer `H ++ Q`. A published product retains its producing cut after caller rollback.

### 4.2 The end theorem signature

```lean
abbrev Selection (p : RustPrefix) := List (Fin (observations p).length)
abbrev Plans (p : RustPrefix) (J : Selection p) :=
  (j : Fin (observations p).length) → j ∈ J → EvidencePlan p (observations p)[j]

def FamilyOK {p : RustPrefix} {J : Selection p} {plans : Plans p J}
    {roots : RootAssignment (unionLeaves J plans)} (D : WorldFamily p J plans roots) : Prop :=
  Coherent D ∧ (∀ h ∈ requiredCompletedCuts J plans, CutOK D h) ∧
  ∀ j (hj : j ∈ J), ExactAt D (observations p)[j]

def KernelSound (A : Call → Prop) : Prop :=
  M1Witnesses ∧ ∀ p : RustPrefix, (∀ ev ∈ p, A ev.call) → ExecPinned p → Live p →
    (∀ o ∈ observations p, PhysicalAt o) ∧
    ∀ (J : Selection p) (plans : Plans p J) (roots : RootAssignment (unionLeaves J plans)),
      RootPremises (unionLeaves J plans) roots →
      ∃ D : WorldFamily p J plans roots, FamilyOK D

theorem kernel_entry_points_sound (host : ExtractionAndHostPremises) :
    KernelSound FullAlphabet
```

### 4.3 Clause-by-clause prose reading

For every live returned prefix, structural accounting is unconditional. Select any finite family of compulsory observations, including a singleton. Private formation stages have the restricted obligations of §3.2. Under compatible evidence for exactly their outside roots, one coherent diagram realizes all those histories and returns. A rolled-back bad import cannot defeat a root-free singleton. A successful enqueue owes a receipt immediately and a declaration judgment at settlement.

## 5. Premises by kind

1. **Run selection.** The finite call alphabet, fixed `ExecPinned` equations, documented handle lifetimes and Rust borrow discipline select actual executions. The scope/telescope and typed-input conditions in §4.1 qualify only the semantic result of the corresponding query.
2. **Extraction and host.** `ExtractionAndHostPremises` is a closed set of operational laws for the **fixed** translation and primitive implementations: target integer/layout and borrow semantics, library collections and key equality, BigUint/UTF-8 and the actual host operations for allocation/Arc identity, threads, atomic accesses, mutexes, cancellation and file mappings/I/O. Identity, mutation and scheduling choices that vary between invocations must reach the fixed function through its operational semantics, or the implementation must prove an observationally equivalent representation. Pin the sources, executable configuration and toolchain; separately justify that every real returned Rust call is covered with its actual host choices, effects and mutated state. Rust/MIR translation and the proof checker are metatheoretic trust boundaries. At the native reference cache, justify the slot-indexed initializer and its return/failure effects despite the generated sharing of `OnceLock` values, or represent the real cells. At the checking-cache guard a positive identity test must preserve both immutable map contents; actual misses on equal contents are possible. Lawful sorting at the relevant use sites also requires proof. `size_of` affects cache budgeting and accounting. The three-root image exposes submit/finish and ownership with template externals. The production proof requires a direct validator call under a resource guard, process-wide checkpoint IDs compared by value and a fold of workers’ returned completions after joins. **Open:** produce the deployed root images with their model definitions, enumerate the remaining foreign symbols per root including M4, and exhibit an inhabited operational model covering all real returns. Include concrete in-house bodies or independently proved operational refinements. Rows/page decoding and writer/reader fidelity remain implementation obligations. `native.rs:25-62,349-360`, `inductive.rs:498-505,544-546`, `X/lean/Kernel/Model/Boundaries.md:9-27`, `X/translate.sh:13-50,61-73`

`InHouseShellOps` is separate: universally over the *actual fixed* submit/finish implementation and allowed schedules, results and original-index completion records must arise from the enumerated concrete worker calls for those jobs, with their real arguments, outcomes, joins/replay and post-state even on errors. For fixed transactions require actual ownership checks, flush invocations and concrete journal/restore/move equations. Prove the correlation of completion records with checks in-house, including the earlier successful jobs consulted on a failed batch’s cold replay. The pure signatures for range claim and pool delivery in the diagnostic image do not establish this operational contract. Prefix-valid checking with a fresh-store reference semantics, safe cache transport, stage isolation and source typing must be derived. No shell clause mentions `EnvWF`, a typed batch or an accepted prefix. The older shell axioms illustrate the conditional boundary. `parse.rs:1857-1899,1980-2018,2084-2107,2305-2332`, `parse/transaction.rs:483-556`, `X/lean/Kernel/Shell.lean:317-322,426-434,817-821`

```lean
theorem kernel_entry_points_sound_interim (A : Call → Prop)
    (host : ExtractionAndHostPremises) (ops : InHouseShellOps A) : KernelSound A
```

3. **World.** Only actual outside bytes in the selected evidence plans require source semantic premises (§4.1). Writer and reader fidelity, correct installation in the receiver and preservation of the axiom ledger are conclusions. A digest, toolchain match or `Source` provenance tag alone gives no typing judgment.

## 6. Proof milestones (`M1`–`M4`)

Set `tier(call)` to 1 for creation/builders/declare/flush, 2 for transaction calls, 3 for queries and 4 for the remaining §1 operations. `Allowed m c := tier c ≤ m`, `FullAlphabet := Allowed 4`. Each milestone is `KernelSound (Allowed m)` with the same operational graph, reading, local-postcondition and world quantifiers; restriction follows by implication of alphabets. All four allow concrete per-call resource scopes. Exact host inspections added at M4 can be erased when applying an earlier milestone to the corresponding projected session only after proving their framing.

| Milestone | Call alphabet `A` | External world premises (`RootPremises`) | Significance |
| --- | --- | --- | --- |
| **M1** | `newInput`, `strName`, `numName`, `level`, `node`, `declare`, `flush` | Empty | All declaration variants, real batches, flagged rows, duplicates and errors. |
| **M2** | M1 plus checkpoint, commit and rollback | Empty | Transactional declaration checks, conditional on the covered initial state and call projection. `elab/src/kernel.rs:252-275,915-937` |
| **M3** | M2 plus whnf, infer and conversion | Empty | Local query and rollback over a covered input. `elab/src/kernel.rs:949-987` |
| **M4** | M3 plus remaining calls of §1 | Actual outside acquisitions only | Module views, I/O, product transfer and startup bases. |

Two concrete M1 witnesses use separate `new(1)` inputs, normal allocation/scheduling and sufficient resources. Call `str_name(0,"D")`, `level(Succ(0)) = one`, `node(Sort(0)) = p`, `node(Sort(one)) = t`. With empty level binders and `hints = Abbrev`, `safety = Safe` submit `D : t := p`: `declare = Ok`, `flush = Ok`, one fresh safe definition and an empty root plan. With the same builders submit `D : p := p`: `declare = Ok`, `flush = Err`, retained seed and rejected working row. Rust enqueues before testing the value; `Sort 0` has type `Sort 1`. `M1Witnesses := (∃ p, ExecPinned p ∧ Live p ∧ GoodTranscript p) ∧ (∃ p, ExecPinned p ∧ Live p ∧ BadTranscript p)`. The transcripts fix precisely these ordered calls, arguments at returned handles and verdicts. This closed conjunct of every milestone rules out an always-refusing graph. **Open** for the deployed extraction: exhibit both prefixes through the real builders, duplicate comparator, scoped validator and settlement. The shared import checks entry names only. The Rust test source contains the paired cases and a failed checkpoint after successful settlement. `parse.rs:1236-1256,1961-1969`, `check.rs:64-91`, `parse/transaction.rs:29-42,108-139,143-168`

### M1 unfolded

Apply `KernelSound (Allowed 1)` to all observations of the prefix together. With only `new`, builders, `declare` and `flush`, every evidence plan is empty and the empty assignment satisfies `RootPremises`. The witness gives one chain of worlds from `punitEnv` per input, shared across its returned calls.

```text
∀ p, (∀ ev ∈ p, Allowed 1 ev.call) → ExecPinned p → Live p →
  (∀ o ∈ observations p, PhysicalAt o) ∧
  ∃ D, at every returned call and each settled cut h of its input:
    D[h].seedEnv = punitEnv, D[h].aboveSeed : Env.Prefix punitEnv D[h].E, and EnvWF D[h].E;
    AxiomLedger h D[h]: each settled safe axiom corresponds to exactly one logical axiom, and conversely.
  On fresh declare Ok record the submitted block and installed delta in Q; flush Ok settles Q in order.
  At each promoted ordinary safe declaration, let E₀ be its declaring predecessor and R its captured reading:
    ∃ A u, TypedRead R signature.ty A (.sort u); with a supplied body, ∃ v, TypedRead R value v A.
    Thus E₀[.nil] ⊢ A : .sort u and E₀[.nil] ⊢ v : A for that body, with u = 0 for a theorem.
  A safe quotient binds its submitted primitive as in §3.1. For a fresh safe inductive require InductiveBlockWF E₀ I,
    SubmittedIndCorresp E₀ I decor block and GeneratedRecCorresp E₁ η decor installed at the same extension.
  A duplicate identifies the old occurrences and status, with zero delta; a flagged row adds no logical entry.
  A returned Err retains the settled chain and accounts for its physical post-state; its working suffix earns no judgment.
```

`PositionalInductiveOnlySound (Allowed 1)` substitutes the installed positional judgment of §3.2 for the two inductive correspondences.

M2 adds saved frames and restores the saved cut on rollback. M3 gives a successful query its judgment, under §4.1’s operand conditions, in its own return world. M4 adds module views, external roots and the correspondence between published products and their producing cuts.

## 7. Consistency corollary

For the family witness `D` of §4.2, select one completed cut `h`. Its world carries its actual seed, endpoint and logical prefix between them, including imported entries above the seed. Index the model fold by both that prefix and its endpoint model; at an axiom the membership witness is in the model produced at its immediate predecessor.

```lean
abbrev Support := ∀ {ζ sig}, Env ζ → Entry ζ sig → Prop
abbrev Extend (S : Support) :=
  ∀ {ζ sig} {E : Env ζ} {e : Entry ζ sig}, EnvWF E → EntryWF E e →
    ¬ IsAxiom e → S E e → (m : Env.Model.{0} E) →
    {m' : Env.Model.{0} (E.snoc e) //
      AtomsMap ((Env.Prefix.step Env.Prefix.refl : Env.Prefix E (E.snoc e)).sigs) m.atoms m'.atoms}

inductive ModeledPrefix (S : Support) (ext : Extend S)
    {ζ₀ : Sigs} {E₀ : Env ζ₀} (m₀ : Env.Model.{0} E₀) :
    {ζ : Sigs} → {E : Env ζ} → Env.Prefix E₀ E → Env.Model.{0} E → Type _ where
  | refl : ModeledPrefix S ext m₀ .refl m₀
  | nonAx {ζ sig} {E : Env ζ} {e : Entry ζ sig} {pre : Env.Prefix E₀ E} {m}
      (prev : ModeledPrefix S ext m₀ pre m) (hw : EnvWF E) (he : EntryWF E e)
      (hn : ¬ IsAxiom e) (hs : S E e) :
      ModeledPrefix S ext m₀ pre.step (ext hw he hn hs m).1
  | ax {ζ ℓ} {E : Env ζ} {ty : Expr ζ ℓ 0} {pre : Env.Prefix E₀ E} {m}
      (prev : ModeledPrefix S ext m₀ pre m)
      (hv : ∀ ls : Fin ℓ → Level 0, ∃ v, v ∈ m.atoms[![]]⟦ty{ls}⟧) :
      ModeledPrefix S ext m₀ pre.step (m.addAxiom hv)

theorem kernel_consistent {p : RustPrefix} {J : Selection p} {plans : Plans p J}
    {roots : RootAssignment (unionLeaves J plans)} {D : WorldFamily p J plans roots} (hD : FamilyOK D)
    (h : HistoryCut) (hh : h ∈ requiredCompletedCuts J plans)
    (S : Support) (ext : Extend S) (m₀ : Env.Model.{0} D[h].seedEnv)
    (hm : Nonempty (Σ m, ModeledPrefix S ext m₀ D[h].aboveSeed m)) :
    D[h].E.Con ∧ ¬ ∃ e : Expr D[h].ζ 0 0, D[h].E[.nil] ⊢ e : Expr.falseTy
```

Apply this to the diagram obtained by eliminating the existential in §4.2. `FamilyOK` gives `EnvWF` at that cut; the endpoint model gives `Env.Con` and, separately by soundness and the empty interpretation of `Expr.falseTy`, the displayed exclusion. A ground specialization of any certified closed inhabitant at a convertible type yields the forbidden judgment by conversion. For public `False`, identify its actual empty Prop family (one former, no parameters, indices, constructors or auxiliaries); eliminate its inhabitant with the constant motive into `Expr.falseTy`, at elimination level zero, with no minors. Use the declaring cut or weaken to the selected descendant. A name spelled `False` alone gives neither identification. `M/Typing/Env/Defs.lean:44-53,101-102`, `M/Syntax/Expr.lean:132`, `M/Typing/Defs.lean:152-165`, `M/SetSemantics/Soundness.lean:251-264`

The fresh seed has the PUnit model. A loaded seed requires a model of precisely that seed. For each non-axiom above it, instantiate `Support` with `Entry.SetSupported` at its genuine predecessor: an ordinary inductive supplies `SetSmall`, and a genuinely nested one supplies nonzero view count and `NestedSupported`, including positive primary level at every valuation. Package the one-step extension with its preservation of old atoms. For positional streams `checkDecls_consistent` starts from empty and `checkDecls_classical_consistent` assumes an array denoting the fixed seven-entry `ClassicalEnv.E`; each covers an axiom-free suffix. The three modeled axioms in that base do not identify any real library prefix. `M/Checker/Value/RawSound.lean:63–69,110–116`, `M/SetSemantics/Consistency/Environment.lean:155–180`, `M/SetSemantics/Consistency/Extension.lean:53–95`, `M/SetSemantics/Consistency/NestedModel.lean:3019–3036`, `M/Builtin/Env.lean:304–336`, `M/Checker/Value/CheckSound.lean:4383–4423` at `baa0ff249e`.

**Open — realised prelude.** Construct `ModeledPrefix` along the selected world's prefix in its actual order, transporting the public coordinates, types and level instances at each introduction. The four public roles `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` read as the canonical quotient operations of §3.1 at the actual Eq head: the carrier of equivalence classes, class map, compatible lift and proof-valued induction with the appropriate Prop erasures. Use `nonAx` for the logical quotient entry. Use `ax` for the separate `Quot.sound` (related representatives have equal classes), `propext` (modeled Iff identifies the truth sets at the actual Eq) and `Classical.choice` (choose a member whose existence follows from modeled Nonempty). For each, prove the ledger occurrence's actual formula agrees with the corresponding validity lemma at every ground level in the model of its immediate predecessor. The ambient inaccessible-cardinal assumption is separate. `M/SetSemantics/Consistency/Extension.lean:22–48`, `M/SetSemantics/Consistency/Axioms.lean:34–58,66–98,106–125`, `M/SetTheory/Cardinal/Inaccessible.lean:40–51` at `baa0ff249e`.

Stock `Init.Prelude` declares `Quot.sound`, `Classical.choice` and also the safe `sorryAx`; `Init.Core` declares `propext`. In the checked-in Prelude export the Bool block with its nullary constructors occurs at line 1067, the quotient component rows at 21668–21710 and the axiom rows at 34854, 42897 and 53464. Every additional safe axiom at a selected cut needs its own witness. At any realised cut E containing the stated `sorryAx : (α : Sort u) → Bool → α` and `Bool.false : Bool`, each closed `t : Sort l` with no level parameters has the closed inhabitant `sorryAx.{l} t Bool.false`. Taking `l = 0` and `t = Expr.falseTy` refutes the second conclusion of §7 as well. Thus both conclusions are false at that cut and its model premise is uninhabited. Absence of uses of an axiom does not remove its entry from §3.3's ledger. `kernel/pgo/init-prelude.ndjson.gz` (decompressed line numbers), stock `src/Init/Prelude.lean:107–111,543,794,865`, `src/Init/Core.lean:1612` at `eb6cafb7290e`, `M/Typing/Env/Defs.lean:44–45,101–102`, `M/Typing/Defs.lean:112–116,167–173` at `baa0ff249e`.

**Open — consistency of a dependency-closed library fragment.** The target is both §7 conclusions for a smaller E′, with an order-preserving embedding of its retained occurrences and operations into the realised E. For a §4.1 section product, prove its declared closure preserves the original submitted types and bodies and their derivations, including implicit bindings and rules. A theorem or opaque declaration proved using `sorryAx` installs only `Entry.opaque A`; dependencies read from that entry omit the proof. An external opaque whose body was erased needs independent evidence for its binding in the smaller modelled seed or history (§4.1). Apply `kernel_consistent` when E′ is a required completed cut with its own `FamilyOK` diagram, seed model and `ModeledPrefix`. For arbitrary selections from a full catalogue, define dependency-closed restriction before erasure and prove that replay realises it and preserves the embedding, or prove strengthening of the retained `DefeqR` and `EntryWF` derivations along that embedding and construct the model of E′ directly. `Env.Prefix` removes only a trailing suffix when read backwards, and `DefeqR.map` transports derivations forward. `M/Typing/Env/Defs.lean:26–29,55–62`, `M/Syntax/Env.lean:79–84`, `M/Typing/Map.lean:23–25` at `baa0ff249e`.

## 8. What a hostile reader would try

| Hostile attempt | Concrete instance | Why the statement defeats it |
| --- | --- | --- |
| **Wrong world for a query after rollback** | `new; checkpoint cp; declare (axiom U : Type); declare (def D : Type := Prop); flush; whnf_under([], D, 0) → Ok Prop; rollback cp; declare (axiom U : Type); declare (def D : Type := U); flush`. | `observations p` emits a query observation anchored at its **own** post-flush world `W_q` (before `rollback`), keyed by `Occurrence = (epoch, eventIdx, rowInBlock)`. `W_q` never identifies the rolled-back `D` with the post-rollback `D` even if a raw `U32` handle is reused. |
| **Dropped or altered fresh row** | A buggy kernel returns `Ok ()` for fresh `declare (def D : Type := Prop)` and `flush`, but silently drops `D` from `env.decls` or installs `D : Type := Nat` instead. | The receipt comes from the argument; `PhysicalAt` requires its physical delta and `StepDecl` its exact submitted signature, body and resulting logical entry. An empty post-state difference cannot erase the receipt. |
| Noncanonical literal heads | The alias fixture has `Char := Nat` and `String := Nat`. A separate case uses canonical Nat, safe axioms for Char, Char.ofNat, List, List.nil and List.cons with the required signatures, a one-constructor String and `ofList := fun d => String.mk d`. | The §2.3 scalar-list equations read the actual named applications in both; an axiom head reads by its own coordinate. The latter package meets the read signature and constructor-body tests without inductive Char/List or transparent Char.ofNat. `kernel/verification/counterexamples/string-ordinary.ndjson:117-146`, `builtins.rs:163-183`, `nbe/string_schema.rs:38-63,108-208` |
| Empty or incompatible evidence | Import an externally unsupported section under a checkpoint, roll it back, then settle a clean declaration. | The total default plan exists. Select the later singleton: its retained fresh history has no outside leaf. Agreement is necessary only for roots within the selected family; an incompatible family yields no joint semantic claim. |
| Hidden or imported axiom; wrong consistency world | Omit a replayed `cheat : False` in the ledger, or model a sibling branch. | The two-way ledger at the realized cut fails for an omitted axiom. An accounted axiom above the seed needs its predecessor-model witness; one inside a loaded seed needs a model of that seed. §7 indexes the fold by this diagram’s exact prefix. |
| Missing member or self-redex rule | Drop a recursor, omit its only rule, or replace its RHS by its own saturated redex. | §3.2 fixes the complete expected keys, rule lengths and oriented generator trees independently of the new computation rule. Typed reflexivity alone cannot certify a rule. |
| Shell assumes successful typing | State `∀ j ∈ jobs, WellTyped j` as a concurrency premise. | The fixed call graph and operational contracts in §5 have no typing premise. Only the interim theorem assumes in-house contracts; both still owe the same `KernelSound`. |

## 9. What is not covered

- **Unsafe and partial declarations.** The physical catalogue records flagged members; safe derivations must survive their erasure, including native and cached reductions. Their own bodies receive no typing guarantee. `declaration.rs:37-41,99-133,296-324`
- **Diagnostics.** Error returns carry the specified state and publication obligations; the choice and presentation of diagnostics do not certify a declaration. `error.rs`, `diagnostic.rs`
- **Termination and completeness.** A panic, divergence or false rejection can prevent a verdict; the theorem certifies normally returned boundaries and supplies no liveness bound.
- **The elaborator.** The input is the actual typed declaration passed to the API; a recovery axiom is recorded in the ledger, while source elaboration and module provenance require their own correspondence. `elab/src/kernel.rs:882-1013`, `elab/src/kernel/worker.rs:1397-1462`
- **Export readers.** The CLI and Metalean export readers are outside the incremental goal. A stock export used by snapshot creation supplies an explicit external-root premise. `kernel/verification/README.md:13-16`, `snapshot.rs:73-86`
