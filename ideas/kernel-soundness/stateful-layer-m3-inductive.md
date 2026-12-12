# Stateful layer: milestone 3, simulation of inductive declarations

This document gives the high-level Lean statements and proof sketches for simulating `Input::declare(Declaration::Inductive(block))` under the [stateful layer plan](stateful-layer-plan.md) (§3.4, Milestone 3). Rust references are to `kernel/src` at `fd7185ea7f` (the `kernel/` tree of `origin/main` `5871502385`). Model interfaces are [stateful-layer-m1a.md](stateful-layer-m1a.md), [stateful-layer-m1b.md](stateful-layer-m1b.md), and [stateful-layer-m1c.md](stateful-layer-m1c.md); simulation relations are [stateful-layer-frame.md](stateful-layer-frame.md) and [stateful-layer-rep.md](stateful-layer-rep.md).

State and Lean location: [stateful-layer-plan.md](stateful-layer-plan.md) §4.

---

## 1. Entry-point wrapper (`declaration.rs`, `parse.rs`), `finish_package`, and `RepFailed`

### 1.1 Top-level simulation theorem and the §1 ↔ §2 contract

A session inductive declaration is an immediate, poisoning-mutating call (`stateful-layer-plan.md` §3.4). In addition to `Step`, `Rep`, and `RepFailed`, the simulation states `ArenasExtend s s'` so Milestone 5's `Readable` transports every prior handle denotation across the call.

```lean
/-- What a run of the public declare's body from `s` to `s'` with result `r` establishes (`L/Stateful/PureSim.lean`). -/
def DeclareSimPost (s : parse.Input) (k : K) (g : RepGhost) (ctr : Nat) (raw : declaration.Declaration)
    (r : core.result.Result Unit (error_ast.Error error.Diagnostic)) (s' : parse.Input) : Prop :=
  ∃ k' g',
    g'.marks = g.marks ∧ ArenasExtend s s' ∧
    (r = .Ok () →
      ∃ d, DenotesDeclaration s raw d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = quotName qk) ∧
        Step k (.declare d) .ok k' ∧ Rep s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      (∃ d, Step k (.declare d) .err k') ∧
      k' = { k with failed := true } ∧ RepFailed s' k' g' ctr)

/-- Uniform 3.4 simulation theorem for `Input::declare`, on the generated run of its body. -/
theorem declare_body_simP {o : Option InputId} {q : Cursor pureSignature}
    {s s' : parse.Input} {k : K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Inv k)
    (hstdQuot : StandardQuots k.entries)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare s raw) q = .ok (r, s')) :
    DeclareSimPost s k g ctr raw r s'
```

The denotation of the block is a conclusion on acceptance, not a premise: the kernel validates the submitted block, and a refused argument need not denote anything, so a refusal is `Step.declareRefused` at an arbitrary declaration. In Lean this is the inductive case of `declare_body_simP` (`L/Stateful/PureSim.lean`), stated over the generated run of the public declare's body, which covers all seven kinds of declaration. Its arms are the runs of `declare_inner`: `declare_axiom_armP`, `declare_definition_armP`, `declare_theorem_armP`, `declare_opaque_armP` (`L/Stateful/DeclareInstallP.lean`), `declare_mutual_armP` (`L/Stateful/DeclareMutualP.lean`), `declare_quotient_armP` (`L/Stateful/DeclareInstallP.lean`, open) and `declare_inductive_armP` (`L/Stateful/InductiveRunP.lean`, open), each concluding `DeclareInnerPost`, which keeps the marks on success. The source `quotient_declare_sim` does not supply the quotient arm as stated: `quotient::declare` reaches `cancelNever` and `cancelPoll`, so on the generated run its accepting half applies only through the false-poll simulation of §1.7, the refusal and cancellation frame is on the run, and its conclusion does not state the marks equality, although its witness keeps the marks by construction (`L/Stateful/Declare.lean:2187-2188, 7559-7564`). `StandardQuots k.entries` (`src/LeapRefinement/Statement/ConsistencyBridge.lean`) says that every quotient entry carries its standard name. It holds on a single-process input, where the kernel accepts a quotient only under its primitive name, and the accepting conclusion of `declare_body_simP` gives it for the new entry.

At `fd7185ea7f`, `struct Input` (`parse.rs:349-411`) has S1, S2, and S3 in place: there is no `pending`, `pending_batch`, `defer_submit`, `dep_graph`, `context_source`, `context_reset`, or `checks` field; `package_verdicts : (Known, FxHashMap<Name, bool>)` replaces `checks` (`:370`); and `rollback` calls `refresh_context(true)` (`parse/transaction.rs:607`) and `clear_checking_stores()` (`:582, 617-620`). Consequently, `RepCaches` replaces `checksShape`/`checksHolder` by `packageHolder : HolderOK s.t s.env s.package_verdicts.1 s.package_verdicts.2`, `RepCachesFailed` drops `contextShape` (keeping `baseHolder` and the constant-field clause `recording_deps = false ∧ env.written = none`), and `Unleased s` (`stateful-layer-frame.md:106-116`) includes `s.env.saved_decls_undo = 0#usize` (`env.rs:872, 891, 907`).

The error half of the §1 ↔ §2 contract is captured by `IndFailCore`, which is `RepFailed` before `transaction_result` flips `transaction_failed` to `true`, together with `ArenasExtend` from the entry state `s₀` (which automatically keeps `TermsPrefix` and `NamesPrefix` over every saved mark in `g.marks`):

```lean
/-- Physical core preserved by every mutation inside `inductive::add_typed` on `Err`,
before `transaction_result` sets `transaction_failed = true`. -/
def IndFailCore (s₀ : parse.Input) (k : K) (g : RepGhost) (ctr : Nat) (s : parse.Input) : Prop :=
  s.transaction_failed = false ∧
  ArenasExtend s₀ s ∧
  ∃ rows',
    RepPhysFailed s rows' ∧
    RepRowsForward s k { g with rows := rows' } ∧
    RepMarks s k { g with rows := rows' } ctr ∧
    RepCachesFailed s
```

The §1 ↔ §2 interface is one statement over the generated run of `inductive::add_typed` (`inductive.rs:721-761`) on a legal cursor, stated under `Rep s k g ctr` (after `identical_redeclaration` returned `Ok(false)`); the accepting half concludes the block's denotation:

```lean
/-- §2 contract: on acceptance `add_typed` installs `rs`, establishes `RowsOf` and host-parametric `Checks` at a
spelled list `sp ⊆ spelledNames`, and restores every clause of `Rep` on the new state at a ghost with the entry's
marks; on refusal, cancellation included, it preserves `IndFailCore` without needing `EnvOK`, `StoreInv`,
`DepClosed`, `LiteralAdmission`, or `HolderOK` on `package_verdicts`. -/
theorem inductive_add_typed_runP {s s' : parse.Input} {k : K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature} {block : declaration.InductiveBlock}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Inv k)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.add_typed s block) q = .ok (result, s')) :
    (result = .Ok () →
      ∃ b sp rs g',
        DenotesInductiveBlock s block b ∧
        sp ⊆ spelledNames ∧
        RowsOf k.entries (.inductive b.params b.types) rs ∧
        Checks sp k.entries (.inductive b.params b.types) rs ∧
        ((b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
          RefsInCone sp k.entries (.inductive b.params b.types) rs) ∧
        ArenasExtend s s' ∧
        g'.marks = g.marks ∧
        Rep s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] } g' ctr) ∧
    (∀ err, result = .Err err → IndFailCore s k g ctr s')
```

*Lean names and the count.* Both statements are open: `declare_body_simP` in `L/Stateful/PureSim.lean`, `inductive_add_typed_runP` in `L/Stateful/InductiveRunP.lean`; both are over the generated run on a legal cursor (§1.7), and the `Arc::get_mut` reply of `save_decls` is the cursor's reply. The refusal half keeps the marks through `IndFailCore`. The cone clause holds for a block whose types and constructors are all safe (§2.9). `add_typed` is followed by `finish_package`, which on success adds one to `s.count` with wrapping and changes nothing else (`finish_package_frame`, `parse.rs:1634-1638` at `335557a6e2`); `Rep` constrains only the saved checkpoints' `MarkOK.count` (`stateful-layer-rep.md:64`) and not the live `s.count`, so `finish_package_frame` carries `Rep` across.

### 1.2 Wrapper dispatch (`Input::declare`, `declare_inner`, `finish_package`, `transaction_result`)

*Code:* `declaration.rs:223-296`, `parse.rs:1634-1638` (at `335557a6e2`), `parse/transaction.rs:492-505`, `parse/views.rs:897-904, 1010-1015`.

*Proof sketch of the inductive case of `declare_body_simP`, through its arm `declare_inductive_armP` (`L/Stateful/InductiveRunP.lean`, open), from §1.3 and §2 (`inductive_add_typed_runP`):*

1. `transaction_ready` (`parse/transaction.rs:492-498`) reads `s.transaction_failed`, which is `false` from `Rep s k g ctr`, and returns `Ok(())` without mutating `s`.
2. `declaration.names()` (`declaration.rs:138-163`) and `fresh` (`:227`) are pure reads on `&self`.
3. `self.is_root()` (`:228`) is read before the inner call and is `false` on a session input by `RepMarks.views` (`ViewsIdle`), so `root_declaration` (`:229`) is bypassed. `self.in_module()` (`:241`, `parse/views.rs:905-907`) is read on the state the inner call leaves. It is `false` there: that state satisfies `Rep` after an acceptance and `IndFailCore` after a refusal, and both keep the views idle (`in_module_false`), so `register_installed` (`:242`) is bypassed.
4. `screen_copy_names(&names)` (`:231`, `parse/views.rs:897-904`) is read-only. If it returns `Err`, `s` is unchanged (`IndFailCore s k g ctr s` holds trivially from `Rep s k g ctr`), and `transaction_result` (`:244`) sets `transaction_failed = true`, yielding `Step.declareRefused` and `RepFailed`.
5. When `!fresh`, `check_dependency_visibility` (`:232-238`, `parse/views.rs:1010-1015`) is read-only and returns `Ok(())` unconditionally under `ViewsIdle` (`views.visible` is `true` when `views.current = none`).
6. `declare_inner` (`:257-296`) first runs `identical_redeclaration(&declaration)` (§1.3). On `Ok(true)`, `declare_inner` returns `Ok(())` with `s' = s`, `transaction_result` returns `Ok(())` unchanged, and `Step.declareIdentical` closes the goal with `k' = k` and `Rep s k g ctr`. On `Err`, `s` is unchanged and `transaction_result` poisons to `RepFailed` (`Step.declareRefused`).
7. Otherwise (`Ok(false)`), `declare_inner` calls `inductive::add_typed(self, block)` (`:294`) followed by `finish_package(result)` (`:295`, `parse.rs:1634-1638` at `335557a6e2`). On `Ok(())` from `add_typed`, `finish_package` increments `s₁.count += 1` (leaving all `Rep` fields unaffected), `transaction_result` returns `Ok(())`, and the accepting half of `inductive_add_typed_runP` gives `Step.declareNow` (with `Immediate (.inductive …) = true`, its cone premise supplied by the cone clause, installing `⟨.inductive b.params b.types, rs, true, sp⟩` checked) and `Rep s' k' g' ctr` at a ghost with the entry's marks, as `DeclareInnerPost` and `DeclareSimPost` require. On `Err` from `add_typed`, `finish_package` propagates `Err` without mutating `s₁`, and `transaction_result` sets `s₁.transaction_failed = true`, turning the refusal half's `IndFailCore` directly into `RepFailed s' { k with failed := true } g' ctr` and `Step.declareRefused`.

### 1.3 Identical redeclaration (`identical_redeclaration` for `Declaration::Inductive`)

*Code:* `declaration/identical.rs:18-105, 496-611`.

```lean
/-- `identical_redeclaration` on an inductive block is read-only and sound for `Model.Identical`. -/
theorem identical_inductive_sim
    {s : parse.Input} {k : K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock} {b : BlockDecl}
    {r : core.result.Result Bool error.Error}
    (hrep : Rep s k g ctr) (hden : DenotesInductiveBlock s block b)
    (hrun : declaration.identical.Input.identical_redeclaration s (.Inductive block) = Result.ok r) :
    r = .Ok true → Identical k.entries (.inductive b.params b.types)
```

*Proof sketch:* `identical_redeclaration` takes `&self` and mutates no field of `s`. For `Declaration::Inductive(block)` (`identical.rs:496-531`), the loop over `block.types` and their constructors checks duplicate-freeness via `used.insert` (`allSubmitted.Nodup`) and tracks `occupied`/`missing`: returning `Ok(true)` requires `occupied = true` (hence `allSubmitted ≠ []`) and `missing = false` (every submitted former and constructor name is in `s.env.decls`). Then `identical_type` (`:533-574`) and `identical_constructor` (`:576-611`) verify `eq.signature` (`Equal::expr` and `Equal::level` at `:18-105`, which by structural induction on the visited DAG imply equality of denoted `StructExpr`/`StructLevel` trees under `TermsPhysOK` + `NameKeysOK`), `old.partial = false`, constructor order, and metadata matching `old.identity` (`Identity::Inductive`, `Identity::Constructor`, with fallback to `Kind::Constructor` at `:594-600`).

*M2 interface requirement (`DeclIdentityOK` in `RepRows`):* Because `Model.Row` omits `Decl.identity` (`stateful-layer-m1a.md:43`), `RepRows` (`stateful-layer-rep.md` §6, placeholder #1, being written on `model-wave2`) must include a `DeclIdentityOK` clause tying each installed `d : env.Decl` in `s.env.decls` to its `identity`:
- `d.identity = some (.Inductive params indices ctors all _ _ _ unsafe_)` implies `∃ rec refl nst res idx, d.kind = .Inductive params indices ctors all rec refl nst res idx ∧ d.unsafe_ = unsafe_`;
- `d.identity = some (.Constructor induct params fields unsafe_)` implies `d.kind = .Constructor induct params fields ∧ d.unsafe_ = unsafe_`;
- `d.identity = some (.Body value true)` or `some (.Theorem _)` implies an earlier `.theorem` entry with matching `SigEq`; `some (.Body value false)` implies an earlier `.opaque` entry with matching `SigEq` and `value`.

Every installation site of `Identity::Inductive` (`inductive.rs:1453, 3832, 3856`) populates `d.kind` and `d.identity` from the same `Ind` fields (and `declare_constructors` at `:3875` leaves `d.identity = none`, using the `Kind::Constructor` fallback). Under `DeclIdentityOK` and `RepRows`, `identical_type` and `identical_constructor` directly yield `Model.Identical k.entries (.inductive b.params b.types)` (`stateful-layer-m1a.md:455-464`).

### 1.4 Package store and verdict lifecycle (`take_package_store`, `stage_store`, `return_package_verdicts`)

*Code:* `parse.rs:2691-2719`, `inductive.rs:762-773`, `nbe.rs:878-885`.

```lean
/-- At the front of a returning generated block check, the package-store subrun supplies its
recorder's postcondition and the holder at the exact store passed to the block checker. -/
theorem check_block_recorded_holderP
    (hs : StoreOK inp.t.u.levels inp.t.scope) (hl : LevelArenaWF inp.t.u.levels) (hi : InstOK inp.t)
    (envOK : EnvOK inp.t inp.env inp.context rows) (cached : CachedContextOK inp)
    (closed : DeclsClosed inp.t inp.env)
    (package : HolderOK inp.t inp.env inp.package_verdicts.1 inp.package_verdicts.2)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := Twin.Body.Kernel.inductive.check_block inp inds ctors header recursors
      body.eval body.entry q = .ok ((result, out), rest)) :
    ∃ store recorded cursor,
      (let body := Twin.Body.Kernel.parse.Input.take_package_store inp
       body.eval body.entry q = .ok ((store, recorded), cursor)) ∧
      AllReplies (LegalReply pureClosures owner) cursor ∧
      recorded.env = inp.env ∧ recorded.context = inp.context ∧ recorded.generations = inp.generations ∧
      store.verdict_known = inp.context.known ∧
      NativeRecordPost inp.t recorded.t inp.env inp.context rows store.native ∧
      HolderOK recorded.t inp.env store.verdict_known store.native

/-- `stage_store` preserves `StorePhysOK` and `HolderOK` across every intra-block checker stage.
A generation change clears the cached values and keeps the native verdicts; a known-key mismatch
then clears the native verdicts; when the key matches `base_verdicts`, its entries are merged. -/
theorem stage_store_spec
    {s : parse.Input} {st st' stRem : nbe.Store} {ctx : synthetic.Context}
    (hphys : StorePhysOK st s.t.scope s.env.names)
    (hhold : HolderOK s.t s.env st.verdict_known st.native)
    (hbase : HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2)
    (hcall : parse.Input.stage_store s st ctx = .ok (st', stRem)) :
    StorePhysOK st' s.t.scope s.env.names ∧
    HolderOK s.t s.env st'.verdict_known st'.native ∧
    st'.verdict_known = ctx.known
```

**S0 on the generated run.** A positive native verdict is witnessed by a generated verifier run (`NativeMatch.run`, [host-native-refinement.md](host-native-refinement.md)), so a source equation for `take_package_store` cannot supply the `HolderOK` of `BlockFrontOut`. The generated `check_block` run is split once at `take_package_store` with `body_bind_ok`, keeping both sides. The prefix is handed on as one cursor-free record, `PackageStoreSplit` (`L/Stateful/Inductive.lean`), indexed by the entry of the failed core, the row table, the called input, the recorded input and the recorded store: the output shape of `take_package_store_fieldsP` (only the terms and the package verdicts change), the facts of `take_package_store_frameP` (`NativeRecordPost`, the holder and the known slots at the recorded store), the generation tag of `stage_store`, the arenas extended both ways, `StorePhysOK` of the store, the `StoreInv` witness `BlockStageInv.storeInv` takes, and the failed core at the recorded input. `package_store_split_runP` (`L/Stateful/InductiveRunP.lean`) supplies it from the prefix's run: the shape, the frame facts and the tag (`package_store_tagP`) are proved; the physical backing (`package_store_backingP`) is open. `block_stage_front`, `check_block_with_store_body_frame` and the split forms of §1.7 take the record and no source equation for `take_package_store`. The continuation, the `check_block_with_store` run at the recorded store and the remaining cursor, is not part of the record.

*Proof sketch:* `take_package_store` (`parse.rs:2702-2717`) moves `s.package_verdicts` into `Store::with_verdicts` (which has empty value/env/memo tables, hence `StorePhysOK` trivially, and `HolderOK` from `RepCaches.packageHolder`), runs `stage_store` at `s.context()`, and runs `native::record` (`:2711`) over `visible_operations()`. Its postcondition is `NativeRecordPost` with the holder at the recorded store (`check_block_recorded_holderP`; the verifier steps are in [host-native-refinement.md](host-native-refinement.md)). Inside `check_block_with_store`, no `Checker` method writes `store.native` or `store.verdict_known` (confirmed by exhaustive grep across `kernel/src` at `fd7185ea7f`), so `HolderOK` is preserved monotonically under arena growth and environment extension across every stage, and reset to empty whenever `context.known()` changes (`nbe.rs:849-851`). At exit of `check_block` (`inductive.rs:771`), `return_package_verdicts` (`parse.rs:2715-2717`) stores `checks.into_verdicts()` into `s.package_verdicts`, directly re-establishing `RepCaches.packageHolder` on `Ok` (and needing no invariant on `Err`, since `package_verdicts` is absent from `RepFailed`).

*Consequence for `check_all_restored` and `check_computation_rules`:* Because `Checker` never writes native verdicts and `BlockEv` does not read their outputs (§2), both `check_all_restored` (`inductive.rs:3893`) and `check_computation_rules` (`:1978`) need **only** M2's pure physical `Engine`/`Checker` frame lemma (preserving `TermsPhysOK`, `TermNamesIn`, `ArenasExtend`, `StorePhysOK`, and leaving `env` and `store.native`/`verdict_known` unchanged) on both `Ok` and `Err`.

### 1.5 Local declaration rollback: `with_saved_decls` and `guarded`

*Code:* `parse.rs:2867-2886`, `env.rs:869-911`.

```lean
/-- `with_saved_decls` on `Ok`: restores all declaration lookups, releases the save (`saved_decls_undo`/holder),
keeps outer transaction marks (`EnvJournaled`) intact, and refreshes `context`. -/
theorem with_saved_decls_ok {α : Type}
    {s s' : parse.Input} {k : K} {g : RepGhost} {ctr : Nat} {val : α}
    {f : parse.Input → Result (core.result.Result α error.Error × parse.Input)}
    (hpre : RepPhysFailed s g.rows ∧ RepMarks s k g ctr ∧ CachedContextOK s)
    (hf : ∀ s₁, SavedDeclsActive s s₁ →
      ∀ s₂, f s₁ = Result.ok (.Ok val, s₂) →
        ArenasExtend s₁ s₂ ∧ RepPhysFailedDuringSave s₂ ∧
        EnvJournaledDuringSave s₂ g.marks ∧ OuterMarksUntouched s₁ s₂)
    (hrun : parse.Input.with_saved_decls s f = Result.ok (.Ok val, s')) :
    ArenasExtend s s' ∧
    s'.transaction_failed = s.transaction_failed ∧
    EnvRows s'.env g.rows ∧
    RepPhysFailed s' g.rows ∧
    RepMarks s' k g ctr ∧
    CachedContextOK s'

/-- `with_saved_decls` on `Err`: `discard_decls` releases the save and folds any inner undo frame
into the outer transaction journal, leaving auxiliary debris in `env.decls` while preserving `IndFailCore`. -/
theorem with_saved_decls_err {α : Type}
    {s₀ s s' : parse.Input} {k : K} {g : RepGhost} {ctr : Nat} {err : error.Error}
    {f : parse.Input → Result (core.result.Result α error.Error × parse.Input)}
    (hpre : IndFailCore s₀ k g ctr s)
    (hf : ∀ s₁, SavedDeclsActive s s₁ →
      ∀ s₂, f s₁ = Result.ok (.Err err, s₂) →
        IndFailCoreDuringSave s₀ k g ctr s₂)
    (hrun : parse.Input.with_saved_decls s f = Result.ok (.Err err, s')) :
    IndFailCore s₀ k g ctr s'
```

*Proof sketch:* `env.save_decls()` (`env.rs:869-878`) takes one of two paths:
1. *Exclusive undo path* (`Arc::get_mut(&mut self.decls)` is `Some`): pushes one inner undo frame (`decls.begin()`), increments `saved_decls_undo` (`0 → 1`), and records `SavedDecls { map: None, label }`. Inside `f`, `guarded` (`parse.rs:2881-2886`) temporarily sets `transaction_failed = true` and restores the prior value on normal return (both `Ok` and `Err`). On `Ok`, `restore_decls` (`env.rs:880-896`) clears `checking_cache`, decrements `saved_decls_undo` (`1 → 0`), rolls back the inner undo frame (`decls.rollback()` — restoring every pre-save declaration lookup and preserving the snapshots described by `EnvJournaled`), and restores `decls_ledger.label`; `refresh_context(false)` (`parse.rs:2873`) then re-establishes `CachedContextOK`. On `Err`, `discard_decls` (`env.rs:898-911`) decrements `saved_decls_undo` (`1 → 0`) and commits the inner undo frame (`decls.commit()`), which merges the auxiliary insertions into the enclosing outer transaction frame so an outer `rollback` still undoes all debris cleanly (`EnvJournaled` preserved, `Unleased` restored).
2. *Shared `Arc` fallback* (`Arc::get_mut` is `None`): holds `decls_ledger` and clones `Arc::clone(&self.decls)` into `SavedDecls { map: Some(map), label }`. On `Ok`, `restore_decls` swaps `map` back, restores `label`, and releases the holder; on `Err`, `discard_decls` drops `map` and releases the holder (`Unleased` and `EnvJournaled` preserved in both cases).

At entry to the auxiliary closure, `with_saved_decls_auxiliary` uses `∀ n, lookupDeclInMap inp0.env.decls n = lookupDeclInMap inp.env.decls n`. Opening the inner journal changes the map record while preserving all these observations. On a successful return the same lookup equation holds for the restored environment. Use the pointwise premise of `AuthorizedEnvCongr` with the name-table frame to transport native authorization. Equality to the saved map itself follows on the shared branch from `saved.map = some map`.

### 1.6 Uniform `RepFailed` preservation across `add_typed` (the refusal half of `inductive_add_typed_runP`)

Because `RepFailed` asks nothing of `EnvOK`, `StoreInv`, `CachedContextOK`, `DepClosed`, `LiteralAdmission`, `FingerprintsValidFor`, or `HolderOK` on `package_verdicts`, the refused output needs none of these, and proving the refusal half of `inductive_add_typed_runP` reduces to checking that each primitive mutator reachable inside `add_typed` preserves `IndFailCore`. The input is another matter: the split of the recorded prefix is supplied at a represented input, so `package_store_split_runP` takes `EnvOK` and the other `take_package_store_frameP` premises there, together with `hext₀` and `hrep` beyond the §1.4 display, even on a run that is refused later.

| Mutator class inside `add_typed` | Rust sites (`fd7185ea7f`) | Why `IndFailCore` is preserved (on `Ok` and `Err`) |
|---|---|---|
| Term, level, and name allocation (`t.node`, `t.level`, `t.subst`, `t.instantiate_levels`, `env.str_name`, `env.name`, `env.append_after`, `copy_levels`) | `inductive.rs:42-190, 1014, 1631, 2775, 2882, 3118, 3331` | M2 §1–2: monotone arena growth (`ArenasExtend`), `TermsPhysOK`, `TermNamesIn`, `NameKeysOK`, `InputUnpacked`; `env.decls` and `marks` untouched. |
| Every `Checker` stage (`check_formers_and_domains`, `check_ctors`, `eliminates_only_into_prop`, `recursor_declarations`, `check_occurrences`, `check_original_ctors`, `check_all_restored`, `check_computation_rules`, `Nested::bind`) | `inductive.rs:1236, 1254, 1272, 1297, 1987, 2819, 2845, 2869, 3573` | M2 pure physical `Engine`/`Checker` frame lemma (`stateful-layer-frame.md` §3): uses the physical input and store invariants, plus the names bound for a checker built from the cached context (§2.2) and preserves `TermsPhysOK`, `TermNamesIn`, `ArenasExtend`, `StorePhysOK`, leaving `env` untouched. |
| Row installation & replacement (`insert_decl`, `replace` → `env.insert_arc`, `env.put`, `refresh_context`) | `parse.rs:2852-2863`, `inductive.rs:1468, 1974, 2173, 3842, 3871, 3883, 3889` | Every inserted `Decl` uses in-range names/terms/levels (`DeclNamesIn`), so `EnvRows`, `EnvNamesIn`, `EnvJournaled`, `InputUnpacked` and `Unleased` are preserved. `Environment::put` pushes the row's name onto `written` only when `written` is set (`env.rs:829-834` at `335557a6e2`), and `RepCachesFailed.constant` has `env.written = none`, with or without an active transaction, so the field stays unset. The journal of the declaration map is a separate record, which the insertion keeps (`env_put_journaled`, `L/Session/BlockMeta.lean`). `refresh_context` writes only `context`/`generations` (absent from `RepFailed`). |
| Auxiliary generation (`with_saved_decls`) | `inductive.rs:3783`, `parse.rs:2867-2878` | §1.5 (`with_saved_decls_ok` / `with_saved_decls_err`). |
| Zero-rank check (`check_zero_rank`) | `inductive.rs:2488-2516` | Allocates only terms (never names, `debug_assert_eq!` at `:2514`) and calls `input.t.rewind(t_cp)` at `:2513` on both `Ok` and `Err`; since `t_cp` is at or above `s₀`'s checkpoint, `ArenasExtend s₀ s'`, `TermsPhysOK`, and `TermNamesIn` hold after rewind. |
| Literal check & final dependency/builtin validation (`check_block_literals`, `validate_all`) | `inductive.rs:838-853, 1038-1055`, `parse.rs:2359-2376, 2437-2488` (at `335557a6e2`) | `check_string_literals` mutates only `string_package` (absent from `RepFailed`); `check_dependencies` (with `recording_deps = false` from `RepCachesFailed.constant`) extends `dependencies` to the current node count and marks nodes in it, reuses the `dep_todo` work list, may set `string_package` through `string_literal_support`, and logs each new mark in `dependency_undo` only while a transaction is active. `dep_todo` and `string_package` are absent from `RepFailed`, and `DepUndoOK` is preserved on both `Ok` and `Err`; `builtins::validate` allocates only in-range terms via `&mut input.t`. |
| Package store (`take_package_store`, `stage_store`, `return_package_verdicts`) | `inductive.rs:769-771`, `parse.rs:2684-2710` | §1.4: `native::record` preserves `TermsPhysOK`/`TermNamesIn` and rewinds `t`; `package_verdicts` is absent from `RepFailed`. |
| Error builders (`generation_error`, `package_error`, `source_error`) | `inductive.rs:1170, 1192, 2893` | Take `&Input` immutably; zero state mutation. |
| Untouched fields (`base_verdicts`, `views`, `root`, `root_view`, `names`/`levels`/`exprs`, `jobs`, `transaction`, `recording_deps`, `env.written`) | — | Never written anywhere inside `add_typed`, so `baseHolder`, `ViewsIdle`, `IndexIdle` and `RepCachesFailed.constant` carry through. `RepMarks` is about the ghost marks; it is rebuilt from these fields together with the journal of the declaration map and the growth of the arenas. |

Chaining these local preservation facts along `add_typed` → `check_block` → `check_block_with_store` → `generate_nested` / `generate` gives the refusal half of `inductive_add_typed_runP`, with no `GenerateNestedFrame` obligation on any `Err` branch and no `EnvOK` at the refused output; `EnvOK` at the represented input is still taken where the package store is split (§1.4).

**The failed core across S7.** `validate_all_frame_runP` takes the failed core at the state after `install_inductive_metadata` (`inductive.rs:816-818`). S7 runs only after the route has returned its rows, and the core at the route's exit is the conclusion of the route's frame (`inductive_generate_nested_body_frame` in the Reply form, open; on the run it is part of the continuation's run frame, which has no Lean statement, §1.7); on an accepted run the stage invariant gives it too (`BlockStageInv.failCore`). The metadata step then replaces each former's row through `replace` and `Environment::put`, and it has to carry the core. `install_inductive_metadata_frame` (`L/Stateful/Inductive.lean`) gives the physical part at a row table that keeps every row outside the formers, with the terms unchanged. `install_inductive_metadata_core` (`L/Stateful/Inductive.lean`) carries the rest. The forward rows come from the kept rows, since `FreshOfAccepted` holds for each former name (S0 freshness), so no row of the model is one of the replaced rows. For the marks, each `replace` keeps the declaration map's journal and writes no other field `RepMarks` reads. For the caches, `written` stays unset because `RepCachesFailed.constant` rules out the write log, so `Environment::put` only inserts. The base holder grows from the pre-block base, as in `install_rules_failed_core`. That base's `base_verdicts` are unchanged, the arenas extend from it, and its rows are kept up to the metadata step and are disjoint from the former names. These are premises of the lemma, which the route has to supply. On the successful route `BlockInputFrame` gives the unchanged `base_verdicts`, and `BlockStageInv` gives the arenas and the rows. The physical post of `inductive_generate_nested_body_frame` alone exports neither `baseValue` nor `kept`. The continuation's frame has to keep both, including when validation refuses after the metadata step. At the metadata input, S0 freshness is transported by `FreshOfAccepted.extend` (`L/Stateful/Inductive.lean`), from the name keys, the name bound and the arena growth. The anonymous exception in `BlockFrontOut.freshModel` is discharged before `.extend` applies, from the successful non-root insertion. On the run the source call comes from `install_inductive_metadata_src`, through `install_inductive_metadata_loop_src`, `replace_src` and `Environment.put_src` (`src/LeapRefinement/Transfer/Twin/InductiveInstall.lean`, `EnvInstallM4.lean`). All four transfers take `decls.flat = none`, which `RepPhysFailed.unpacked` supplies at the call. That premise is neither an arena nor a flat-base invariant, so the transfer inventory counts the four as conditional and keeps `install_inductive_metadata`, its loop, `replace` and `Environment::put` as missing.

---

### 1.7 Run premises on the block route

Two inventories record what a body's generated run can be related to. The transfer inventory (`scripts/transfer_inventory.py`, row T) covers the transfer sites, page reads and the exclusive `Arc` borrow, and lists which bodies have a source equation recovered from their runs. The other-site report (`scripts/other_site_contracts.py`) lists every other site a body reaches through its callees, with the transfer sites subtracted. A body absent from the other-site report reaches no *other* site; it may still reach a transfer site. On the inductive arm `declare` and `declare_inner` reach `cancelNever`, `cancelPoll`, `limitsDeclaring` and `mapCapacity`; `add_typed`, `check_block`, `take_package_store` and `check_block_with_store` reach the same except `limitsDeclaring`. A run on a nonempty consumed prefix need not contain a poll; where it does, agreement with the source call cannot be derived from legality alone: the simple host allows any `(false, t')` reply to a poll and an unrestricted `cancelNever` reply, while the source `CancelToken.poll` binds `AtomicBoolAlign1U8.load`, the sealed proof device of value `ok false` (`load.sealed`, `load.eq_source` in `generated/Kernel/FunsExternal.lean`; the host rules in `Statement/PureHost.lean`). The source interprets every poll as `false`. To use a source conclusion at a polling call, prove the comparison for that invocation and transport the conclusion across it ([frame §4.1](stateful-layer-frame.md#41-checker-runs-and-retries)).

**The producer rule.** A statement kept in source form names its producer at the actual call: a proved empty consumed prefix on the actual branch; a row T transfer recovering the source equation under the actual premises (transfer inventory); or, for the other sites, a `_src` theorem listed in `other_site_contracts.toml` that gives the source result from the run by agreement proved under the row T premises or by a checked normalization preserving the required postcondition (as `validate_plain_src` and the budget normalization of `Checker.new` do). A statement with none of these is stated over the run. Recoverability is checked at the call, not by the body's name: a transfer or a mapped site may cover only one branch, and a call that never polls may still read a capacity or choose an `Arc` writeback. The transfers and simulations named below are obligations unless a proof is cited.

**The run form.** Internally a statement quantifies `owner`, `q` and `rest`, takes `AllReplies (LegalReply pureClosures owner) q` and the generated run `let body := Twin.Body.Kernel.<f> args; body.eval body.entry q = .ok ((result, out), rest)`, and concludes on every returned result where a frame is needed, refusal and cancellation included. Each bind of the run is split once with `body_bind_ok`, keeping both sides; `body_prefix` and `allReplies_suffix` give the prefix's run and the continuation's legal cursor, and the continuation receives the same owner, the returned state and the remaining cursor. The entry statements take `SimpleReplies.allLegal`; `BodyRun … used rest` with `SimpleReplies` stays at the boundaries whose reply state is correlated (pool, file and draw effects). Where only `used` is legal, the run is truncated before an internal statement is applied. A statement in run form never concludes the source equation.

**Polling bodies (open).** For a body that reaches `cancelPoll`, the accepting conclusions are to come from the run as follows: a proved simulation from a run whose polls all answered `false` to the false-poll interpretation of the body, equal modulo the token and preserving the budget's remaining count, `reached`, the probe state, `aborted`, the stores and every observable output. The false-poll interpretation is the extracted source function, with `core.sync.atomic.AtomicBoolAlign1U8.load` a sealed proof device of value `ok false`, as `Arc.get_mut` is (`load.source`, the opaque `load.sealed`, `load.eq_source`). Only the load is sealed: `CancelToken.poll` stays pinned to the relaxed load and the unchanged token (with its negative control), and the fine `atomicBoolLoad` read and the unrestricted simple `cancelPoll` are unchanged, so every runtime poll still reads the host site with any reply. The source theorems about polling functions are then theorems about the false-poll interpretation, and the simulation is the bridge to them; it relates arbitrary false-reply token writebacks and the `cancelNever` reply to the source up to the token, and discharges the other sites separately. The reclassification removes the load from the library axioms and adds none; it is accepted only with the exact external reclassification, the generated core and arm checks and the claim dependency checks, source-indexed claims included, since removing an axiom alone does not show the trusted statement unchanged. If isolation fails, the interpretation is the generated run on a cursor whose polls all answer `false`, and the polling statements and the evaluator theorems under them are proved over runs. No axiom on the load and no restriction of the host is added, and a source proof is reused only through a proved bridge to its premises. On the inductive path the checker engines start from `Engine::new` through `Checker::new`, `with_safety` and `continuing` (`check.rs`, `nbe.rs`): recorded native verdicts, `wanted = None`, an unlimited budget, `probe = None` (each new probe gets `PROBE_BUDGET`), `aborted = false`; `Checker::infer` and `whnf` propagate refusals without `finish`. This is the starting invariant, separate from the on-demand retry of the worker. The simulation is scoped to the M3 paths where its side conditions are proved. `aborted = false` is required on entry to each probe computation (`native_arithmetic`, `probe_spines`), because the recovery branch after it tests whether `aborted` is `true` on exit. After a cancelled heartbeat no forward step may run, because `Budget::beat` polls again on a later heartbeat and succeeds on a false reply while heartbeats remain. That the cancellation's failure reaches the return of this M3 invocation with no forward step in between is an obligation, not a fact of the source. It is proved at each recovery and cleanup site and at each caller on the covered recorded paths. The sites include:

- `signature`, which returns when `aborted` or `budget.spent()` holds; `spent` holds because `reached` is set.
- `check_telescope` (`nbe.rs:6685-6729`), which passes an `Unsupported` failure through. On any other error it re-runs `infer` and can restore the earlier error.
- The binder wrappers.
- `take_error_if_msg`.

The propagation is proved separately from the returned engine frame and from the outer continuation's `IndFailCore`; the engine theorems alone do not give `IndFailCore`. Which failure ends up stored, and that no retry runs, are also obligations on the covered paths: `check_typed` re-runs for a diagnostic on errors other than `Unsupported`, and the outer retry of `check::check_declaration` depends on `wanted`. A true poll sets `reached` and is otherwise kept as a refusal on the run, with the frames of both verdicts. The evaluator's mutual group (`eval`, `whnf`, `quote` and the other `Engine` members) has one induction over its runs, instantiated with the semantic, the physical and the name specifications. The `Checker` methods the stages call are outside the group, and each gets its statements from the members it calls by an argument of its own.

**The inductive arm, from the real caller.** "No other site" means absent from the other-site report; such a body may still reach a transfer site and then needs a row T transfer under the actual premises or a run statement. Every body on these paths that the table does not list follows the same rule, among them `Signature.into_decl` for the formers and the constructors before `block_header`, and the post-restore `inductive.dependencies.check`, `inductive.declare`, `install_rules` and `package_error`; the transfer inventory lists these as missing, and the transfer obligations report body frames for `check_block_literals` and `block_header`.

| Step | Body | Other sites reached | Form of the M3 statement |
|---|---|---|---|
| Entry | `declare`, `declare_inner` | poll, `cancelNever`, `limitsDeclaring`, capacity | run |
| Entry | `add_typed`, `add_typed_loop0` | poll, `cancelNever`, capacity | run; split at `block_header`, `ordered_ctors` and `check_block` |
| Entry | `block_header`, `ordered_ctors` | no other site | `block_header`: row T transfer (missing) or run; `ordered_ctors` is in neither list: a proved empty consumed prefix where established |
| Block | `check_block` | poll, `cancelNever`, capacity | run; one split at `take_package_store` (`PackageStoreSplit` from `package_store_split_runP`, §1.4), the continuation is `check_block_with_store` then `return_package_verdicts` |
| S0 | `check_block_closed`, `check_block_literals`, `reserve_names`, `check_ind_metadata`, `check_ctor_params`, `reject_block_nested_names`, `reserved_recursor_names`, `check_recursor_names` | no other site | row T transfers from a legal run (`src/LeapRefinement/Transfer/Twin/InductiveFront.lean`): `check_block_closed_generated_src` on the `.Generated` branch, `reserve_names_src`, `reject_block_nested_names_src` (through `reject_nested_names_src`), `reserved_recursor_names_src` and `check_recursor_names_src`; `check_ind_metadata` has no twin body, so the run evaluates the source function directly; `check_ctor_params_src` through `uniform_src` and `uniform_loop_src`, with the universe arguments of `uniform`'s closure read by derived transfers; `check_block_literals`: `check_block_literals_runP` (open) gives the `.Generated` source equation for the same result and input and, on acceptance, the literal admission of the output, from the input's `RepPhysFailed`, its idle views (`ViewsIdle`: `current` and `localMap` for the spelling lookups) and its admission; the row T transfer it applies, `parse.Input.check_string_literals_src`, is proved, clean in the inventory and general in the views: it takes the flat base of `views.local` when it is nonempty and `FlatBaseOK` on `views.closures` when a view is current. `check_block_literals_runP` itself is open and still takes `ViewsIdle`. The transfers take the physical reads of their input, the name, key and term arenas and the flat maps, from `RepPhysFailed`; `reject_copy_name` also takes `views.minted.flat = none` and `views.copy_of.flat = none` (`ViewsIdle.copyMapsUnpacked`). At S0 `PackageStoreSplit.core` supplies `RepPhysFailed` and `RepMarks.views` at the recorded input; `check_block_closed_generated_src` takes `records = .Generated`, which is the argument of `add_typed`'s call (`inductive.rs:760`). The transfer inventory counts `check_block_closed` and `reject_block_nested_names` as conditional and not as transferred, since the first holds on that branch only and the second under the two idle copy maps. `check_block_literals` is the one S0 body whose source equation has no proved producer: `block_stage_front` takes it as `hlit`, `check_block_literals_runP` is open, and its idle-view premise makes it a statement about a session input |
| S1 | `may_have_nested` | no other site | row T transfer (missing) or run; its callee `literal_has_occ` (also under `has_occ_walk` and `uniform`) has `literal_has_occ_src` |
| Flat S2–S6 | `generate_inner`, `generate`, `check_recursor_rules`, `check_computation_rules` | poll, `cancelNever` | run, by the polling-body argument |
| Flat S2–S6 | `check_type_formers`, `check_ctors`, `eliminates_only_into_prop`, `recursor_declarations` | poll | run, by the polling-body argument |
| Flat S3 | `declare_checked_inductives` | no other site | row T transfer (missing) or run |
| Nested N1–N6 | `generate_nested`, `Nested.new`, `generate_auxiliary`, `check_zero_rank`, `check_original_ctors`, `check_occurrences`, `check_all_restored` | poll, `cancelNever` (`generate_nested`, `check_zero_rank`: capacity) | run, by the polling-body argument |
| Nested | `Nested.replace_ctors`, `restore_recursors` | `cancelNever` | source with a `_src` transfer covering the branches used, or run |
| Nested | `Nested.group_order`, `Nested.recursor_names`, `declare_inductives`, `declare_constructors` | no other site | row T transfer (missing) or run |
| Saved declarations | `with_saved_decls` (`generate_nested`'s closure) | poll, `cancelNever` | run; the `Arc::get_mut` reply and writeback of `save_decls` stay in the continuation, and the restore on acceptance and the discard on refusal are split off it (§1.5) |
| S7 | `install_inductive_metadata` | no other site | row T transfer (conditional: `install_inductive_metadata_src` through `replace_src` and `Environment.put_src`, on `decls.flat = none` from `RepPhysFailed.unpacked`) or run; the failed core across it is `install_inductive_metadata_core`, from the pre-block base supplied by the route (§1.6) |
| S7 | `validate_all`: the whole loop, `check_dependencies` on the type and every rule right-hand side, then `builtins.validate` | `cancelNever` | run over the whole loop, both Rust verdicts, unless a `validate_all_src` covering every branch is proved; the frame is `validate_all_frame_runP` (open), which keeps the failed core from its entry with the bound of the used names, on both verdicts; `check_dependencies` needs a row T transfer (missing) or its run; the plain and axiom replays of `builtins.validate` cover specific branches, and the remaining reserved signatures need the frame on the run or an extended budget normalization under the layout premises |

**The split forms and the continuation bridge.** The internal statements of the block take the split of the recorded prefix, the continuation's equation at the recorded store and the `return_package_verdicts` equation: `check_block_split_safe` (S0, the routes and S7), `check_block_split_safe_route`, `check_block_split_unsafe`, `check_block_split_frame` and parts A and B of §2.9 (`block_installed_syntax_safe_refs`, `block_installed_refs_in_cone`). The caller-facing statements take a legal cursor and the generated run, with no reply function, and no source equation is assumed for a polling body or for the continuation; the one source fact among their premises, `hid : identical_redeclaration s (.Inductive block) = .ok (.Ok false)` of `declare_inductive_armP`, has its producer at fresh dispatch in `identical_redeclaration_src` (`L/Stateful/IdenticalP.lean:578`), applied to the first bind of the run as `L/Stateful/DeclareInstallP.lean:56-61` does. The statements are: `inductive_add_typed_runP`, `check_block_safe_runP`, `check_block_unsafe_runP`, `check_block_frame_runP`, `check_block_route_runP`, `declare_inductive_armP` and the run forms of parts A and B (`block_installed_syntax_safe_refs_runP`, `block_installed_refs_in_cone_runP`). Each is composed from `package_store_split_runP`, the continuation bridge and its split form. The bridge applies to the eligible accepting subruns, those whose polls lie in segments where the false-poll simulation is proved and whose other sites have proved transfers. For such a subrun it goes from the actual `check_block_with_store` run at the recorded store, its legal suffix and the input invariants to the internal reply witness and the continuation's equation for the same result, state and store. The save reply and writeback where reached, the all-false polls of the eligible subsegments and the other transfers are discharged inside it or by proved suppliers at its call, never as premises of the run statements. A flat route reaches no save. The bridge applies the evaluator's simulation theorems as proved theorems with written-out telescopes. `L/Stateful/EvalPollSim.lean` holds their definitions and `EvalTransferWF.of_repPhysFailed`; the simulation theorems themselves have no Lean statement. Neither a specification taken as a hypothesis nor any other stand-in may replace them, because an unproved contract taken as a hypothesis would not show up as an open proof. Until the simulation proofs exist, the bridge has no Lean statement, and the open caller-facing statements carry the obligation visibly. Each of these theorems states the run on its consumed cursor with an empty remainder. The bridge fixes `q` and its remainder `rest`, so it first takes `Body.eval_truncate` (`src/LeapRefinement/Host/SessionPoolBody.lean`) to get `q = used ++ rest` and the same run on `used` with `[]`, and then splits the polls. Its premises at the recorded store come from the split. `EvalTransferWF` is taken together with the term store and environment facts (`ht`, `henv`) and the universe facts of the actual checker store. For the input, `EvalTransferWF.of_repPhysFailed` derives it from `PackageStoreSplit.core`, with no view premise. The store's universe facts come from `PackageStoreSplit.storeInv`, or from the fresh store after a reset, not from the core. The name statements take the engine names invariant of §2.9. Every engine entry, through `Checker::new`, `with_safety` and `continuing`, reaches `Engine::new`, `Known::new` and `synthetic::known` (`nbe.rs:1913`, `synthetic.rs:120-126`). On a live context that function reads `env.name_map`, so when that map is flat the physical frame has to supply `FlatBaseOK` of its entries. A captured context copies `known`. The starting state (`aborted = false`, recorded native verdicts, `wanted = None`, `probe = None`) is a separate preservation fact, carried across the preceding successful calls. `EvalTransferWF` and token equality between two outputs do not export it. Equality modulo the token is not the same as equality on every output. Twenty members of the group return a `Sum`, which the relation compares tag by tag. `conv_pis` and `conv_lambdas` themselves return ordinary pairs of a verdict and an engine. Their members `conv_pis.closure…call_mut` and `conv_lambdas.closure…call_mut` return the closure and writebacks that capture the input engine. Each wrapper consumes two projections: it keeps the verdict, and it takes the engine from the third component of the writeback applied to its own returned closure, resetting `d` to the input depth. For the two `call_mut` members, the relation compares the verdict exactly, and it compares the whole result of the third writeback applied to each side's own returned closure modulo the token. The wrappers then use only the engine field of that result, and the other two writebacks need not agree ([frame §4.1](stateful-layer-frame.md#41-checker-runs-and-retries)). The frame of both exits and the absence of a resumption after a cancelled heartbeat remain separate obligations; neither follows from the step frame or from `reached` at exit. The polling methods the stages call include `Checker::is_prop` (`check.rs:381`, from `has_unfixed_data_field`) and `Checker::telescope` (`check.rs:322`), as well as the evaluator's group. Each needs a false-poll statement, a cancellation statement and a name statement. `telescope` is covered instance by instance. The inventory lists three generic instances that reach the poll, plus the `check_ctor` closure instance (`telescope01check_ctorclosure`, with its loops), and four generic instances that reach only transfer sites. The statements cover the calls in `ctor_fields` (`inductive.rs:672`), `check_ctor_param_domains` (`:1373`), `check_ctor` (`:1547`) and `minor_premise`, which reopens each recursive field's shape (`:1801`). `infer_sort` reaches `infer_term` and `level_of_sort`, not `Checker::infer`. `Checker::bind` and `Checker::local` are row T bodies and need transfers. M3 uses the cancellation statement in contrapositive form: a true poll in a covered segment gives a refusal, so on an accepting run every poll in that segment answered `false`. The frame of a refused or cancelled run does not come from it. That frame comes from the run contracts that hold on every result, with the failed core rebuilt at the stage level (§1.6). The on-demand retry of the worker stays a separate statement. A run outside the eligible subruns, cancellation included, gets no source equation: its frame is composed from the split, the run frame of the continuation and the `return_package_verdicts` frame, which hold on both exits.

**The Reply functions.** The outer chain `declareReply`, `declareInnerReply`, `declareClosure1Reply`, `declareAndThenReply`, `addTypedReply` and `checkBlockReply`, with its `deviceReply` pins (`declare_eq_deviceReply`, `declare_and_then_reply_cases`, `deviceReply_arcReplyOK` and the `*_eq_deviceReply` equations under them), remains in `L/Stateful/Inductive.lean` frozen, because the module declare (`L/Stateful/Module.lean`) consumes it. It has no producer on the generated route, and no theorem over it is kept as a producer for the run statements; it is deleted when the module declare uses the run forms. The inner helpers are not part of it: `saveDeclsReply`, `withSavedDeclsGenAuxReply`, `generateNestedReply` and `checkBlockWithStoreReply` are the continuation the split forms take, `save_decls_reply_of_twin` (`L/Stateful/SaveDeclsBorrow.lean`) relates the save to its twin, and `ContextWellFormed.of_cached` is a context lemma the stage invariant uses; these stay with the split forms.

### 1.8 The checked block without the idle views

`inductive::add_typed` writes none of the `Input` fields `views`, `root`, `root_view` and `transaction` (§1.6, last row). The block does read them. 33 reachable functions read `s.views`, among them dependency visibility (`get_dependency`, `ModuleViews.visible`, `includes`, `check_dependency_visibility`), spelling and copy-name screening (`spelling`, `visible_constant`, `reject_copy_name`, `screen_copy_name`, `has_copy_component`), and `refresh_context`, which every `insert_decl_arc` calls and which re-resolves the spellings in the current view. `is_root` reads `root`; `mark_dependency` and `check_dependencies_loop_loop` read `transaction`. The checker proof is therefore stated once, over the generated run of `add_typed`. It is parametric in the views, takes the reads it makes of them as explicit premises, and admits both storage representations. The statements of §1.1 are its specialization under `Rep`. Milestone 6 applies the same statement under `RepM` (`L/Stateful/Module.lean`), whose active views and root cannot give the idle `Rep`; its generated-run form of `declare_repM_body_sim` consumes it directly, with no reply producer.

**The storage.** `Rep` keeps unpacked bases (`RepPhys`: `InputUnpacked`, no packed hints, zero base length; `L/Stateful/Phys.lean`). `RepM` admits the flat and packed bases of a bootstrap or a thaw (`RepPacked`, `L/Stateful/Module.lean`). Neither implies the other: `RepPacked` adds the UTF-8 facts of the strings and displays, `HintChainsOK`, `OwnerMapOK` and the arena bounds, and `RepPhys` adds unpackedness. The shared input takes their common projections. `RepStoreCore`, in a new module `L/Stateful/PackedPhys.lean` below `InductiveRunP`, has the following parts:

- `EnvRows`, the name keys (`NameKeysOK`, the `keys` projection of `PackedNameKeysOK`) and the physical terms (`TermsPhysOK`, the `phys` projection of `PackedTermsPhysOK`);
- `TermNamesIn`, `EnvNamesIn`, `EnvHandlesIn`, `QuotKindValid`, `Unleased`, `compact_name_intern = none`, `MemoTailClear` on the dependencies and `HintBasesUnpacked`;
- the backing of every base and map read, conditional on the base being flat: `FlatBaseOK` and `FlatMapOK` where flat, vacuous where unpacked.

`HintIndexOK` and `SingleBaseImage` move there from `FlushP` where the core needs them. The statement also concludes, on both exits, the preservation of each caller's own facts: `RepPhys` at the output table when `RepPhys` held at entry, and `RepPacked` when `RepPacked` held. The stage statements S0–S7 and their suppliers, `PackageStoreSplit.core` and the during-save variant of §1.5 included, are re-anchored on `RepStoreCore`. Preservation is proved on both exits, during the save included. The present proofs over `RepPhysFailed` cover only the unpacked case. The row T transfers of the literal check and the dependency walks are already general in the views (`check_string_literals_src`, `check_dependencies_src`). The run proofs of S0 (`check_block_literals_runP`) and of the insertions through `refresh_context` still take `ViewsIdle`, and are restated with the view-read premises below.

**The input.** `BlockInputNeutral s k g rows`, with `rows` the model rows the caller tracks, collects what the route reads:

- `RepStoreCore s g.rows`, `PartialShape s.env`, `DeclIdentityOK s k.entries g.rows` and `s.transaction_failed = false`;
- `EnvOK` at the context the checkers use, `s.context`, and at `synthetic.Context.LIVE` for the installation. Each caller supplies both; the step from the cached context to the live one is not derived from `ViewsIdle`. Under `RepM` the captured `EnvOK` follows the argument of `freezeCapturedEnv` (`L/Stateful/Module.lean`), factored out: it combines `LIVE`, the cached context, `NameMapTotal` from the totality of `packed.nameMapFlat`, and `SpellingRouteTotal` from `repM_active_route_total`. The inactive `freezeRouteTotal` does not apply;
- the rows in both directions:
  - forward, every `r ∈ rows` has a raw row `raw` with `g.rows h = some raw` and `DenotesRow s raw r` (the forward half of `RepRows` under `Rep`, `RepViews.effectiveForward` under `RepM`);
  - backward, on the safe rows the checker reads (the backward half of `RepRows`, `RepViews.effectiveBackward`; the masked rows are unsafe axioms);
- `Model.Inv k`, supplied as `hinv` under `Rep`; under `RepM`, `KM.Inv.base` gives `Model.Inv k.toK`;
- the safety of the rows the block reads:
  - the safe references of the safe rows (`SafeBlockRefs`). The nested route needs them (§2.1, `SafeRowRefs` in `L/Stateful/Inductive.lean`), separately from the backward relation. Under `Rep` they are `RepRows.safeBlockRefs`. Under `RepM` they are open: `RepM` and `RepViews` do not carry them, and `KM.Inv.depsVisible` gives membership and visibility, not safety. The producer is either the safety of the former and constructor types carried across registration, masks, saved marks, artifacts, replay, freeze and bootstrap, or a narrower reachability result at the actual reads;
  - the safety of the string literals: `RepRows.strLitSafe` under `Rep`, `KM.Inv.strLitSafe` under `RepM`;
- `RepCaches s g` and `RepJobs s k g`. These carry `CachedContextOK`, from which `ContextWellFormed.of_cached` gives the context the checkers build from, and the literal facts `LiteralAdmission` and `StringPackageOK`;
- the reads of the marks: `s.env.decls_ledger.holders = []`, `s.env.saved_decls_undo = 0`, `EnvJournaled s.env (g.marks.reverse.map (·.e0))`, and `IndexIdle` on the names, levels and terms;
- the reads of the views:
  - the flat base of `s.views.local` when it is nonempty, and `FlatBaseOK` on `s.views.closures` when a view is current. The literal transfers of S0 take exactly these (`parse.Input.check_string_literals_src`);
  - the same reads with the declaration and name maps, which serve the dependency walks of S7 (`parse.Input.check_dependencies_src`);
  - the unpacked copy maps, which the copy-name screening takes (`ViewsIdle.copyMapsUnpacked` under `Rep`).

  Under `ViewsIdle` the first two are vacuous. Under `RepM` they come from `RepViews.localFlatNone`, `viewsBases.2` and `copyMapsUnpacked`.

The spelling facts are the actual reads of the stages, not a blanket `SpellingNames`. `CachedContextOK` only relates a successful spelling lookup to `resolve`. The literal check and the dependency walks need the current spellings, the safe rows they name and the literal support when a flag changes, and the old view equality with the growth of the names does not give a successful safe lookup at a newly set flag. These are obligations at the stages that read them (§1.7, S0 and S7).

**Acceptance.** On `Ok`, `inductive_checked_block_runP` gives:

- `DenotesInductiveBlock s block b`, the spelled list with `sp ⊆ Model.spelledNames`, and `out.transaction_failed = false`;
- `SafeBlockRefs` and the safety of the string literals at the extended table;
- raw rows `raws` and model rows `rs` with `List.Forall₂ (DenotesRow out) raws rs` (the pairing of `block_flat_reference_post` and `register_checked_block`);
- fresh names (`∀ d ∈ raws, g.rows d.name = none`), the new table `rows'` with `rows' h = some d ↔ g.rows h = some d ∨ (d ∈ raws ∧ d.name = h)`, the installed names in order, `Nodup`, and the primary type names;
- `RowsOf`, `Checks` and, on a safe block, `RefsInCone`, as in §1.1;
- `RepStoreCore out rows'`, `PartialShape out.env` and `EnvOK` at `out`. With `k'` the model extended by the block's entry, it also gives `RepCaches out { g with rows := rows' }`, `RepJobs out k' { g with rows := rows' }`, `DeclIdentityOK out k'.entries rows'`, `StringPackageOK out` and `ArenasExtend s out`;
- the frame `out.views = s.views`, `out.root = s.root`, `out.root_view = s.root_view` and `out.transaction = s.transaction`;
- the refreshed context. `refresh_context` rewrites `context` and `generations`; at `out`, `CachedContextOK out` holds for the context re-resolved in the unchanged current view;
- the reads of the marks at `out`: the holders, `saved_decls_undo`, `EnvJournaled out.env` with the same snapshots, and `IndexIdle`;
- for every mark of `g.marks`: `DepUndoAt`, which is the bound on the undo length and the restoration of every memo flag, and the prefixes of its saved terms and names;
- the empty outermost undo;
- relative to the entry, the saved base image, length and hints, `base_verdicts` and `threads`.

The ghost keeps `g.marks`. From these conclusions and the frame, each caller rebuilds the rest of its marks invariant: `RepMarks` under `Rep`, and `RepMarksM` under `RepM` (`DepUndoAt`, the journal, the prefixes, the saved base image, length and hints, and the constants).

**Refusal.** On `Err`, cancellation included, it gives a failed core without the views:

- `s'.transaction_failed = false` and `ArenasExtend s s'`;
- `RepStoreCore s' rows'` at some table `rows'`, and each caller's failed storage facts: `RepPhysFailed` under `Rep`, the storage part of `RepMFailed` under `RepM`. Neither the full `RepPhys` nor `EnvOK` nor `PartialShape` is required at the refused output;
- the witnesses of the caller's rows: every row of `rows` is still present in `rows'` and still denotes, so the old effective rows are kept under masking;
- `RepCachesFailed s'`;
- the reads and transports of the marks at `s'`, as on acceptance;
- the same frame on `views`, `root`, `root_view` and `transaction`.

It has no `MarkOK` and no forward relation over the unmasked `allRows`. Under `Rep` the caller rebuilds `IndFailCore` from it and the entry's `RepMarks`, with `rows = allRows`. Under `RepM` the caller rebuilds `RepMFailed` after poisoning, with `rows = effectiveRows`, keeping the routing bounds and `RepCachesFailed`.

**Specializations.** `inductive_add_typed_runP` and `declare_inductive_armP` follow from `inductive_checked_block_runP` once `Rep` is shown to give `BlockInputNeutral` and `ViewsIdle` is transported along the frame. Milestone 6 supplies `BlockInputNeutral` from `RepM` and `Model.KM.Inv`; its generated-run form of `declare_repM_body_sim` is a prerequisite for that arm. `BlockFrontOut`, `BlockStageInv` and `block_stage_finish` are re-anchored on the neutral input.

## 2. Inductive block simulation (`inductive.rs`)

Kernel lines are at `fd7185ea7f`. *Read* in full for this section: `inductive.rs:205-272, 337-676, 677-1055, 1197-1475, 1488-1768, 2265-2288, 2366-2461, 2488-2516, 3570-3613, 3648-3898`; `check.rs:165-222, 243-262, 318-470`. The bodies of `group_order`, `check_zero_rank_inner`, `restore_recursors`, `add_auxiliary`, `check_occurrences`, `check_original_ctors` and of the recursor generator below `recursor_declarations` are cited by line range and described from [stateful-layer-m1c.md](stateful-layer-m1c.md) §2 and §2.1.

The reader's `inductive::add` with `BlockRecords::Export` is outside the call alphabet. Every statement is for `BlockRecords::Generated`; `verify_recs`, the `read_*` functions and the first test of `may_have_nested` (`:3654-3658`) are not simulated.

### 2.1 The witness

`BlockRows` and `BlockCheckEv` ask for a `syn : BlockSyn b`. Each field is the tree a named kernel value denotes at the point named; the proof computes none.

| `syn` field | Kernel value |
|---|---|
| `universes`, `recUniverses`, `elim`, `onlyProp`, `kFlag` | `ps`; `recps`, `elim`, `only_prop`, `k` of `generate_inner` (`:1282-1294`) |
| `recursive`, `reflexive`, `resultLevel`, `indexLevels` | the values `generate` returns, as `install_inductive_metadata` installs them (`:3810-3844`) |
| `unaryGadgets`, `binaryGadgets` | the `Some` entries of `Gadgets::find` (`:564-596`) at the context of the run |
| `seeds` | the constructor bodies below the `np` parameter binders |
| `containers` | on both routes, the safe former rows of `logical k.entries` reachable from `seeds` through `DExpr.constNames` and the constructors of rows already taken, each with its siblings and constructor trees. The last clause of `ContainerCatalogueT` forces this: a former a constructor mentions, such as `Nat`, must be listed whether or not it is a nested occurrence |
| `registry`, `outss` | flat route: `[]` and `seeds`. Nested route: `Nested.mapping` in order, and `Nested.ctors` after `replace_ctors` |
| `P`, `ctorParams`, `fields`, `unannotated`, `ret`, `args`, `tails`, `exits` | the locals and terms `check_ctor` and `positive` open, in the run on the block `generate` sees (the submitted block, or the expanded one) |
| `pubParams`, `pubFields`, `pubRet` | nested route: the locals of `check_original_ctors`; flat route: those of the same `check_ctor` run |
| `former`, `arity` | the submitted former types; for an auxiliary, the term `add_auxiliary` returns and the container member's index count |
| `genP`, `genSorts` | the locals `binder_locals`, `motive_infos` and `minor_premises` open in `recursor_declarations` (`:1338-1365`) |
| `restored` | flat route: the generated declarations; nested route: the result of `restore_recursors` |

That every row `containers` lists is a safe row of `logical k.entries` needs a fact about rows installed by earlier calls: a constant or projection owner occurring in the type of an installed safe former or constructor is the name of an installed safe row. Nothing in `Rep` or `Inv` gives it as they stand: the dependency marks say only that a marked node's constants are declared (`DepClosed`, `L/Check/NdjsonDeps.lean:1299-1302`), and `Checks` of the earlier block speaks only where a host exists (which an unchecked ill-typed deferred constant before the container can prevent). So `RepRows` carries it as a clause:

```lean
/-- The types of installed safe formers and constructors mention only installed safe rows. -/
def SafeBlockRefs (s : parse.Input) (rows : U32 → Option env.Decl) : Prop :=
  ∀ n d, rows n = some d → d.unsafe_ = false → (isInductive d.kind ∨ isConstructor d.kind) →
    ∀ m, MentionsName s.t d.ty m → ∃ d', rows m = some d' ∧ d'.unsafe_ = false ∧ d'.partial = false
```

It is kept by a block's own declare because S2 infers every former type (`inductive.rs:1400`, including the primaries in `nested.inds` inside `generate_auxiliary`) and S4 (N5 `check_original_ctors` on the nested route) every submitted constructor type (`inductive.rs:1542`) in a safe checker, which refuses an unsafe or partial constant (`nbe.rs:5014-5027`), an unsafe or partial projection owner (`nbe.rs:5214-5228`), and an undeclared one; the block's own formers are safe rows at exit. It is kept by rollback because a row mentions only rows installed before it or in its own block (and `RepMarksModel` / `MarkOK` holds `RepRows` at each saved mark). Every other call installs no former or constructor. Sibling formers and constructor rows of each earlier safe former (matching `params`, `nparams`, `all`, `unsafeFlag = false`, `partialFlag = false`, `rc.kind`, and closed `rc.type`) come from `Inv.rows` (`declare_inductive_sim` and `add_typed_ok` carry `Inv k` alongside `Rep`, maintained by `inv_step`).

The witness builds the group partition `gp` first: `GroupOrderOK` and `ZeroCheckNestedOK` both take it, and `ZeroCheckNestedOK`'s trigger reads the containers' nested counts from it.

### 2.2 Stage by stage

Each row is one high-level lemma: the stage returned `Ok`, so the listed clauses of `BlockLayoutPos` hold of `syn`, and at every host the listed fields of `BlockEv` exist. "Quarry" names the trunk file whose statement is closest (`L/Check/…` on `origin/kernel-metatheory`); those are stated at the trunk's pin and for the session line, and are reused for their bodies.

| # | Stage (`inductive.rs`) | Clauses of `BlockLayoutPos` | Fields of `BlockEv` | Quarry |
|---|---|---|---|---|
| S0 | front: `check_block_closed`, `check_block_literals`, `reserve_names`, `check_ind_metadata`, `check_ctor_params` with `uniform`, `reject_block_nested_names`, `check_recursor_names` (`:788-799`) | clause 1 header (safety, shared universe parameters), freshness of the submitted and primary recursor names up to the anonymous name (through `taken`), `UniformOccsOK`, closedness of the submitted trees | `universes_nodup`, `primNames_nodup` | `Stateful/Inductive.lean` (`block_stage_front`, open on the generated run, §1.4), `Uniform.lean` |
| S1 | routing: `may_have_nested` (`:3648-3752`) | flat route: `ReplaceQueueAt` at `registry = []` for a catalogue of the same seeds (2.3), the catalogue from S4's `BlockSeedRefs` through `block_catalogue`; `GroupOrderOK` and `ZeroCheckNestedOK` are then vacuous | none | new |
| S2 | formers: `check_type_formers`, `check_ctor_param_domains` (`:1209-1219, 1391-1417`) | `arity`, `former` at the primaries; `indexLevels` | `fe : FormerEv` with `np_eq`, `dims_idx`, `FormerReadsT` | `TypeFormers.lean` |
| S3 | `has_recursive_ctor`, `declare_checked_inductives` (`:1250-1251`) | the `recursive` clause; the former rows' position and provisional kind | none | `GenerateInnerOk.lean` (`generate_phase2`) |
| S4 | constructors: `check_ctors` with `Fields::Positive` (`:1264`; `check_ctor :1531-1614`, `positive :438-486`) | `OpenedCtorT`, `FieldWalkAtT`, the return-spine clause, `reflexive` | `ctor : CtorEv` with exits, `dims_ctor`, `FieldReadsT`, `ExitReadsT`, `ReturnReadsT`, `RootReadsT` (expanded side) | `Ctors.lean`, `CtorFieldsWF.lean`, `CtorRecFields.lean`, `CtorTargets.lean` |
| S5 | elimination: `eliminates_only_into_prop`, `k` (`:1282-1294`) | the `onlyProp` and `kFlag` clauses | `elimination`, `support`, `inc`, `supported`, `restrictedReads` | `InductiveSoundness.lean` (`subsingleton_of_checks`), `GenerateInnerOk.lean` (`generate_phase4`) |
| S6 | recursors: `recursor_declarations`, `dependencies::check`, `declare`, `check_computation_rules`, `install_rules` (`:1305-1313`) | the generator's input in `GenRestoreOK` (`GenSortOfT` in the form of 2.7, `GenCtorOfT`, `GenInputWFT`); `GenerateViewsT` equal to the kernel's package | none: `block_wf` derives the rules; `check_computation_rules` gives the recursors' safe-row references (2.9) | `Recursors.lean`, `RecursorDeclarations.lean`, `RecursorSpec.lean`, `RecursorRow*.lean` |
| N1 | `Nested::new`, `replace_ctors` (`:2368-2461`; `replace_uncached :3094-3152`, `add_auxiliary :3167`) | `ContainerCatalogueT` (conditional on `BlockSeedRefs` from N5's check of the submitted constructors, applied to the implication returned by `block_stage_discover` for these containers and seeds), the seeds clause, `ReplaceQueueAt`, the auxiliary formers clause, `expandedRoot` | `dims_prim_ctors`, `dims_aux_ctors`, `dims_aux_nf` (with `P.denotes` on the containers' rows) | `NestedDecls.lean`, `GenerateNested.lean` |
| N2 | `group_order` (`:2669-2766`), `recursor_names` (`:2775-2800`) | `GroupOrderOK` with the `whole` clause; freshness of the auxiliary recursor names | none | new |
| N3 | `generate_auxiliary` under `with_saved_decls`: S2 to S6 on the expanded block, `check_container_levels`, `restore_recursors` (`:3596-3613`) | as S2 to S6 at the expanded block; `RestoreViewsT` with `restoreMaps`; `pkg.mapM toMemberT?` | the auxiliary half of `fe`, `ctor` at the auxiliaries, the level equation of `EntryEv` | `NestedRestore.lean`, `NestedSetSupported.lean` parts 1 and 2 |
| N4 | `check_zero_rank` (`:2488-2663`, with its free helpers at `:3350-3567`) | `ZeroCheckNestedOK` with the template clause | none | new |
| N5 | `declare_inductives`, `check_original_ctors`, `check_occurrences`, `declare_constructors` (`:3789-3796`) | the public constructor clauses (`pubRoot`, `pubParams`, `pubFields`, `pubRet`) | `pubCtor : PubCtorEv`, `dims_pub`, `nf_eq`, `PublicReadsT`, `entry : EntryEv`, `entryDecor`, `EntryReadsT`, `RootReadsT` (public side) | `GenerateNested.lean` (`OriginalCtorsFrame` and `OccurrencesFrame` become theorems) |
| N6 | `dependencies::check`, `declare(restored)`, `check_all_restored`, `check_computation_rules`, `install_rules` (`:3797-3806`) | `InstalledPackageT`, with `LevelsIn` from the generated package | none; `check_all_restored` and `check_computation_rules` give the restored recursors' safe-row references (2.9) | `GenerateNested.lean` (`generate_nested_restored_ok`) |
| S7 | `install_inductive_metadata`, `validate_all` (`:816-818`) | the former rows' final kinds (`nested`, `reflexive`); `BlockFresh` (from S0's freshness, the stage rows' names not the root handle since their insertions succeeded, and the generated names' freshness, with `blockFresh_of_freshName`); `ReservedOK` of every row; `rs.length` | none | `CheckBlock.lean` (`block_tail_ok`), `CheckBlockBasics.lean` |

Flat route: S0, S1, S2 to S6, S7, with the public constructor fields of `syn` and `pubCtor` taken from S4, since the public block and the expanded block are the same. Nested route: S0, S1, N1, N2, N3, N4, N5, N6, S7.

Beside the stage invariant of 2.4, S0 hands to the routes and the routes to S7 the input frame (`BlockInputFrame`: only the terms, the environment, the context and its generation counter, the package verdicts, the string-package flag, the dependency, level-parameter and parameter-mask memos with their work lists and undo log, and the transaction flag change), the literal admission and the entry clause of `RepCaches` (`BlockFrontOut`, `BlockRouteOk`).

`check_all_restored` and `check_computation_rules` establish no clause of `BlockLayoutPos` and no field of `BlockEv`: the recursors' types and rules are derived by `block_wf` from the generated package. Their acceptance gives the safe-row references of the recursors' types and rule right-hand sides (2.9); for the rest of the stage they need the physical frame of 1.4 alone.

`check_zero_rank` rewinds the term store to the checkpoint it took on entry (`:2511-2513`). It does not take the package store, so every handle that store holds is below the checkpoint, and the trees of the template runs are recorded in the witness before the rewind. This is a rewind site for the frame lemmas of milestone 2 in addition to those [stateful-layer-frame.md](stateful-layer-frame.md) §3 lists.

Checked against the layout (read): the constructor telescope is syntactic (`Checker::telescope`, `check.rs:322-339`), as `OpenedCtorT` says; field walks use source steps only (`expose_head`, `:492-519`), and its δ step refuses unsafe and partial definitions and a level-count mismatch, as `ExposeStepT` does; `recursive = false` gives that every exit is ordinary, because a recursive exit needs a block name in the written domain and `has_recursive_ctor` (`:1419-1433`) walks every leading domain; and a registry entry occurs in a leading domain of some expanded constructor, since `ind_app` refuses a block name in a return index (`:422-427`), so `registry ≠ []` gives `recursive = true`.

**N2, the group queue.** `Nested::group_order` uses a checked increment for each ordinary cross-group edge and refuses on overflow. On a returning path the waiting count is the natural number of pending edges. Removing the matching edges lets a group cross zero and enter the ready queue once. `nested_group_order_sim` gives distinct, in-range group indices. Prove the dependency inequalities and the `whole` clause of `GroupOrderOK` separately. The physical transfer uses the extraction with the checked increment.

**S4 and S6, row handles.** `expose_head_phys_frame`, `positive_phys_frame`, `check_ctor_phys_frame` and `check_ctors_phys_frame` take `EnvHandlesIn ck.en.t rows`. A bare constant can expose a definition’s stored value even when there are no level parameters or arguments. In S6.8, `recursor_app_check_rule_phys_frame` and `recursor_rules_preserve_types_phys_frame` need the same bound on the constructor row’s type. The stage supplies `RepPhysFailed.envHandles` at the checker’s terms by `envHandlesIn_mono_terms`. In S6.3 the loop of `minor_premises_phys_frame` iterates over `ctors.val.zip shapes.val`. The two output lists each have that zipped length.

**S6.8, the checker context.** `check_recursor_rules_phys_frame` and `check_computation_rules_phys_frame` take `ContextNamesIn s.context s.env.names`. Start `CacheTracked` at `input5` using the cached context, the idle spelling route, the unpacked name map and the physical row and key tables. Track the cache through declaration of the formers, constructors and recursors: insertion can refresh the context. The original-constructor and occurrence checks change only terms, so their frames transport the tracked cache. At `input11`, apply `cached_context_names_in` to that input’s tracked cache, spelling route, totality and physical row and key tables. In the computation-rule loop the update `{ input with t := t1 }` preserves both the context and its name arena. This supplies the premise inside `inductive_generate_nested_body_frame`.

**Name frames on a returning source run.** For `Checker.infer_sort`, thread the name frame through `infer_term`, `level_of_sort` and `export_level`. The `engine_sort_level_names_frame` contract takes `EngineTermsPhysOK en`, `NamesKeyOK rows en.t (NamesKey.of en)`, `EngineNamesCore (NamesKey.of en) en` and a successful outer `sort_level` equation. It preserves the same names key even on an inner refusal. Row 5 replays the body induction for cores that read a limit.

### 2.3 Routing

```lean
/-- When `may_have_nested` answers `false`, the discovery run of the nested route would create no
auxiliary for any catalogue of rows of the same seeds, so the flat run is the nested run with an empty
registry. -/
theorem block_stage_route_flat
    (hstage : BlockStageInv s₁ k g ctr [] cur checks)             -- the rows `cur` denotes
    (hden : DenotesBlockInputs cur inds ctors header b)             -- the submitted block
    (hwf : BlockInputsWF cur inds ctors)
    (hunivs : ∀ i₀ rest, inds = i₀ :: rest → Forall₂ (DenotesName cur) i₀.d.params ps)
    (hseeds : Forall₂ (Forall₂ (fun c seed => (c.sig.type.toOpen.toClosedDExpr).bind (peelPis b.params) = some seed))
      (b.types.map (·.ctors)) seeds)                                -- the seeds of the submitted constructors
    (hmay : inductive.may_have_nested cur inds ctors .Generated = ok false) :
    ∀ containers, ContainerCatalogueT (logical k.entries) (b.types.map (·.sig.name)) containers seeds →
      ReplaceQueueAt (containerFn containers) ((b.types.map (·.sig.name)).map .name) SessionHead.priv
        sessionLitSupport b.params (ps.map RawUniv.param) [] seeds seeds []
```

*Sketch.* `false` gives: the first former has `np` leading syntactic Πs (`:3660`), each constructor has them (`:3666-3669`), and no application node below them is a `nested_container_hit` whose parameter prefix mentions the block (`:3721-3736`). `Nested::replace_uncached` creates an auxiliary exactly at such a node, through the same function (`:2963-2969`, with `skip_containers = []` for a block's own run). `mentions` is `has_occ` on the nodes visited, with the same literal and projection-owner cases (`:3687-3695, :3744` against `:245-255`). So `ReplaceBodyAt` is the identity on every seed and the queue stays empty for every catalogue of rows of `logical k.entries` (`ContainerCatalogueT`): its containers are former rows, which the screen sees through the stage invariant's row denotation. A list that called some other head a container could make the queue allocate, so the statement is not for arbitrary `containers`; the catalogue itself comes from the acceptance of the stage that checks the submitted constructors (`BlockSeedRefs`, `block_catalogue`). The converse is not needed: when the answer is `true` the kernel runs the nested route, and `nnested = 0` is then an error (`:3775-3777`), so an accepted nested run has `registry ≠ []`.

### 2.4 The intra-call invariant

Between stages the environment is half built. The invariant is stated on the accepted path only and is private to this proof; refusals go through the frames and `IndFailCore` (1.6). Lean: `Stateful/Inductive.lean`, section "The invariant between the stages of an accepted safe block check".

The stage rows are functions of the lowered inputs: `blockFormerRow i₀ i names recursive result index` is the former row `declare_checked_inductives` inserts (`i.d` with the inductive kind, the first former's parameter count, the block's names, and the inductive identity), `blockCtorRow np c` the constructor row `declare_constructors` inserts (`c.d` with the constructor kind, identity left `none`), and `rowsAfter rows ds` inserts `ds` in order at their names, the form `foldl_update_nodup_get` reads. Consecutive stages therefore compose by equality.

`BlockStageInv s k g ctr ds cur checks` holds after a stage of an accepted run on a safe block from `s`:
- `cur` grew from `s` (`ArenasExtend s cur`), and its rows are the ghost's rows with the stage rows inserted: the failed-level core holds at `rowsAfter g.rows ds` (`RepPhysFailed`, `RepRowsForward`, `RepMarks`, `RepCachesFailed`), and every stage row is fresh in the ghost's rows (S0 `BlockFresh`);
- the semantic handoff to the next stage: every stage row is in range and closed (`DeclNamesIn`, `DeclHandlesIn`, `DeclFacts`), and the checker store is the one `stage_store` (1.4) left or one a checker left over the same terms, physically (`StorePhysOK`, `HolderOK` of its verdicts) and as a `StoreInv` at the world and ghost of the checker that left it. While the store's generation is unset or is the context's (`nbe.Store.for_context`'s keep condition), the static world of `cur`'s context extends that world (`WorldExtends`); `BlockStageInv.stage_store_inv` (proved from `stage_store_inv` and `stage_store_inv_reset`) hands the store to the next stage's `stage_store`, at the kept ghost or, when a spelling insertion (S3, S4, N5) refreshed the context, at `Ghost.init`. The base verdicts' holder is `RepCachesFailed.baseHolder`;
- the cached context is well formed and has progressed from `s`'s (`ContextProgress`), and the input is not poisoned.
`BlockStageInv.failCore` projects it onto `IndFailCore s k g ctr cur`, which is what a refusing stage hands to the frames. Acceptance at S7 takes the entry `Rep` and the installed-row witness for the positive clauses of `Rep` (rows denoted in both directions, the package holder, the jobs); the invariant does not rebuild them.

Inside `with_saved_decls` (N3), `BlockStageInvDuringSave s₀ s saved k g ctr s₁ ds cur checks` replaces the physical core by the during-save one (`RepPhysFailedDuringSave`, which carries the save mode the declaration-map borrow chose), adds the save journal (`EnvJournaledDuringSave`) and the outer fields untouched since the save at `s₁`, and keeps the same semantic handoff. The cached context stays well formed (`CachedContextOK`); its progress from the block's entry and `transaction_failed` are left out: `guarded` sets the flag and a spelling insertion may refresh the context inside the save. Its `failCore` projects onto `IndFailCoreDuringSave`.

The stage rows are: after S3, or after N5's `declare_inductives`, the formers as `Kind::Inductive` rows with no constructor or recursor row present; after `declare_constructors`, the constructors as well; inside `with_saved_decls`, the expanded block's rows, which the `Ok` return removes (1.5). Each checker stage starts from `stage_store` (1.4): values are kept only for the same context generation, and a row inserted at a spelling refreshes the context (`insert_decl_arc`, `parse.rs:2856-2863`). The one carried local context is `Checker::continuing` (`check.rs:197-219`): S4 continues S2's locals and S5 continues S4's, which is why the `params` of S2 are the `P` of S4. The generator of S6 starts a fresh local context (`:1297-1304`), so `genP` are other locals than `P`.

**The zero-rank template run holds names outside the table.** `Nested::new_template` names its auxiliaries by ids counted down from `u32::MAX` (`inductive.rs:2376-2384, 2432-2442`), which no row and no entry of the name table has, and `replace_ctors` stores constants with them in `input.t`. Between that and the rewind at `:2513` the clause `TermNamesIn` of part 1 is false, while `tmpl.bind` and the next group's `new_template` (whose `param_locals` runs the engine) still execute. The frames of N4 inside `check_zero_rank_inner` therefore use only the name-blind half of the engine frame (`EngineTermsPhysOK`, [stateful-layer-frame.md](stateful-layer-frame.md) §3): `TermsPhysOK`, the handle bounds and `TermsPrefix`, none of which mentions a name. The rewind restores the arenas of the state before the run exactly, and with them `TermNamesIn`, on `Ok` and on `Err`; the run's store is local and dropped, and an error it returns is not imported into any input. In Lean the span is a separate name-blind predicate private to the rewind proof (term prefix, kept metadata `TermsMetaKept`, `TermsPhysOK`, the scratch store's terms, nothing but the term store changed), and `check_zero_rank_restores_stage` concludes `cur' = { cur with t := cur'.t }`, the arenas equal in both directions, and `BlockStageInv` again, from the nested state's term bounds, distinct mapping keys and the result level of N1–N3.

At reservation, use the loop’s name-key equation for each primary recursor: its key has the corresponding former as parent and the component `rec`. With distinct formers and compact interning disabled, `reserved_recursor_names_nodup` gives distinct primary recursor handles. For a stage that installs a list of rows with distinct names, `foldl_update_nodup_get` gives the lookup of each member in the resulting map. Use `stage_store_generation` when handing a checker its store. At recursor generation, `recursor_declarations_counts` supplies `CountsBelow` for the generated rows; carry those bounds through `restore_recursors_counts` on the nested route. During auxiliary construction, use the frames of `instantiate_params` and `bind` at their calls inside `add_auxiliary_ctor` and retain the context and generation changes allowed by §1.5.

At each accepted safe block stage, including inside the declaration save, the exact stage rows satisfy `EnvOK` at `Context::LIVE`. This fact comes from the entry representation, follows term and name growth and the `RowOK` of each installed row, and supplies the environment invariant at the captured context through `input_context_envOK`. The latter reads the current cache, name-map totality from unpacked storage, and the idle spelling route. Inside the save, carry the idle view and empty local routing map through the preserved views and rebuild the route at the current input. On successful restore, transport the original environment's invariant through the retained term and name growth and the restored declaration lookups with `EnvOK.restored`.

| Stage | Supplies to the next stage |
| --- | --- |
| S0 | Successful `check_block_closed` gives closed types for the original formers and constructors. |
| S2 | Consumes closed former types and exact lookup absence of the expanded former handles. Full inference of each original type resolves every constant and projection owner, including binder domains and cached inference. This excludes references to the primary or private formers and leaves the host reading independent of its private spellings. On the saved route, the host reading waits for the cone evidence. The successful type-former and parameter-domain checks give the result and index level bounds, strictly increasing parameter indices, and `LocalsIn` for every returned local. |
| S3 | Closed former types and the S2 level bounds give `RowOK` for the installed former rows. Arena growth carries constructor closedness and the S2 local-handle bounds into S4. |
| S4 | Consumes closed constructor types, the former result bound and the continuing local-handle bounds. The recorded local slots and increasing parameter indices give the incoming `OpenedRun` and `ValueFree`. For each accepted constructor, `CtorCert` identifies its field count as the opened run length minus the parameter count. The run's strictly increasing U32 local indices bound its length by $2^{32}$. Use this bound for constructor insertion. The checker frame gives the all-locals bound for S5. In saved mode, the model layout and expanded host readings use N1's cone evidence and N5's exclusion of ordinary heads that alias auxiliary names. Registered private heads resolve through the expanded family roles. |
| S5 | Consumes the all-locals bound and the parameter and result denotations. The parameter denotations give free nodes and their local type slots for `VarOK`. The optional universe allocation preserves the live rows and supplies the elimination level. |
| S6 | The generator supplies closed types and rule right-hand sides. Insert the rule-free recursors and use `install_rules_ok` for the checked full rows. |
| N1 | The nested preparation keeps the expanded former and constructor types closed. Each private head is in registry scope and denotes its actual auxiliary former, whose handle is distinct from the original formers and absent from the entry's row map. Original former handles are absent as well. Conditional on the seed references, copy, substitution, replacement and binding trace ordinary heads, including projection owners, to submitted syntax or predecessor rows in the entry cone. The captured spellings supply the predecessor rows needed by literals. |
| N2 | `set_nested_count` leaves the type and name handles fixed. `recursor_names` grows the name tables. The expanded closedness, registry scope, exact former absence and conditional cone provenance carry to N3. |
| N3 | The save starts with the same declaration reads, including absence of the expanded former handles. The expanded run supplies the physical S2–S6 facts at its own rows. The model layout and expanded readings can use the seed references and the public constructor replay after restore. The restore recovers the original live rows over the grown arenas and carries the private spelling witnesses to N5. |
| N5 | Consumes closed original types and N3's level denotations. The original constructor telescope check supplies the field-count bound by the S4 argument. Its full inference runs after restore with only the original formers installed, so every submitted constructor constant and projection owner resolves without the auxiliary families. This excludes aliases of their private spellings throughout the submitted constructor types. The new former and constructor rows extend the live invariant. |
| N6 | N3 supplies the closed restored types and right-hand sides through `restore_recursors_ok`. Its `RowOK` facts grow with the arenas to N6, which inserts the rule-free rows and installs the checked rules. |
| S7 | The metadata update and validation carry the live environment invariant into the returned representation. |

### 2.5 The evidence at every host

`Checks` asks `BlockCheckEv P (b.rename ν) (rs.map (·.rename ν))` at every host `(P, ν)` of the cone with `RecStable ν rs`. For a safe block, under the antecedent that the renamed row names are unbound at `P`:

1. *Layout.* `blockLayoutPos_hosts` carries `BlockLayoutPos (logical k.entries) b syn rs` to `P.rows` at `syn' := (syn.keep inCone).rename ν`, so the evidence is built at `syn'`.
2. *Evidence.* `BlockEv P (b.rename ν) syn'` is built from one ghost log of the run: each engine result of S2, S4, S5, N3 and N5 with its form and footprint. `Layered/Nbe`'s soundness holds for every logical world that agrees with the run's physical world on the footprint, and a logical world holds no names. For a host, the logical world is `P.E` with the map "kernel name id ↦ `P.ρ.coord (ν.f n)` for the model name `n` the id denotes"; agreement on the footprint is `Hosts P ν (cone …)` with `Rep`'s row denotation, `ν.fixed` for the spelled names, and `HolderOK` for the verdicts. Each logged result is then a judgment in `P.E`.
3. *The three worlds.* A stage runs in the environment with the stage rows, not in `P.E`. Per host, the physical world after the formers are declared agrees with the family-axiom world `fe.pubEnv` (primaries only; N5) or `fe.expEnv` (primaries and auxiliaries; S4, S5, N3), under the names `primNames` and `priv`. A former row without constructor or recursor rows is used by the engine only as a constant of its type: it is weak-head normal (`check.rs:431-455`) and no ι-rule fires without a recursor row, which is what an axiom of that type is. On the nested route the auxiliaries are real interned names in the kernel (`auxiliary_name`, `:3118`) and go to `priv a`, chosen by `exists_fresh_names (P.rows.map (·.name) ++ blockRowNames …)`.

```lean
theorem stage_world_agrees (hmid : Mid s stage cur checks) (hhost : Hosts P ν (cone sp k.entries d rs)) :
    WorldAgreesC (stageWorld cur) g (footprintOf stage) (logicalOf P ν fe stage priv)
```

`sp` is the spelled names resolved in the context at entry, fixed before any row of the block is installed.

### 2.6 Unsafe blocks

`BlockUnsafeLayout` has no lookups and `BlockCheckEv` is vacuous. The run is the same code with `unsafe_ = true`: `check_ctor` classifies fields by `recursive_argument` (`:536-554`), which uses the engine's `whnf`, and nothing of its result enters the layout. Owed: the row positions, kinds and flags, the recursor names `T.rec` and `T₀.rec_{a+1}`, the count `nst` (`Nested.mapping.len()`, and `0` on the flat route), and `ReservedOK`, which refuses every reserved name for an unsafe row. No `BlockSyn` is built.

The header checks each former and constructor against the first former’s unsafe flag. At a successful `generate_inner`, apply `generate_inner_flags` with that common flag and the input declaration lookups. Its `WritesU` conclusion says that every resulting row is either the very same row at the same input key or has the common flag. Freshness excludes the first alternative for new block rows. The constructor and recursor declaration lemmas give the flags of the generated members, and `install_inductive_metadata_flags` carries the result through metadata installation. The nested case also needs the flag of each restored row, and both routes need the independent positions and kinds required by `BlockUnsafeLayout`.

### 2.7 What this milestone needs changed in milestone 1c

**The former's telescope.** `GenSortOfT` with `TeleOpensT` (`Model/Inductive/Generate.lean:35-39, 258-262` on `origin/model-m1c` `f745a67175`) is not what the kernel does, in three ways:

- It strips gadgets from every parameter and index domain before making the local (`type_former_telescope :1658, :1681`, `binder_locals :1701`, `index_locals :1724`, `param_locals :2282`), while `TeleOpensT.peel` records the domain as written. A former `Π (α : outParam (Type u)), …` has the generator binder `Type u`; every class with an `outParam` parameter is such a block.
- Where the remaining type is not syntactically a Π it calls `Checker::whnf` (`:1652, :1685, :1700, :1720`; `check.rs:392-411`), which evaluates with the full engine and returns a read-back term certified by conversion only (`certify`, `check.rs:413-427`). `ExposeStepT` allows β, ζ and δ source steps.
- The generator's parameters come from the first former (`binder_locals` on `inds[0]`, `:1351`). A later former's parameter domains are compared with them by conversion (`:1663-1670`), so they need not be the same trees.

The theory reads little of the clause (measured, `git grep` on `origin/model-m1c`): that the binders are images under `toGen` (`RecRows.lean:954, 973`, `Hosts.lean:4793, 4815`), and that a former built from `.pi`, `.sort` and variables alone has binders of the same kind (`Corresp.lean:1691`, used at the first former). The typed tie between the binders and `fe.params`, `fe.indices` is `FormerReadsT`. The replacement:

```lean
/-- The syntactic cases of `is_whnf` that need no row (`check.rs:431-455`). -/
def OpenTermH.isWhnfShape : OpenTermH Hd → Bool
  | .pi _ _ | .lam _ _ | .sort _ | .free _ | .bound _ | .natLit _ | .strLit _ => true
  | _ => false

/-- The kernel's opening of a former. A Π is peeled; its binder's type is the domain stripped of
gadgets, of which the layout keeps only that a domain built from `.pi`, `.sort` and variables is
unchanged. A term of another shape may be replaced by the weak head normal form the engine certified,
about which the layout says nothing. -/
inductive FormerOpensT : OpenTerm → List OpenBinderT → OpenTerm → Prop where
  | done {x} : FormerOpensT x [] x
  | reduce {x y bs z} : x.isWhnfShape = false → FormerOpensT y bs z → FormerOpensT x bs z
  | peel {A A' B i bs z} : (A.Simple → A' = A) →
      FormerOpensT (B.substOne (.free i) 0) bs z →
      FormerOpensT (.pi A B) ((i, A') :: bs) z

def GenSortOfT {k : Nat} (isFirst : Bool)
    (genP : List (OpenBinderH GenHead)) (former : OpenTerm) (s : GenSortT k) : Prop :=
  ∃ (P' idx : List OpenBinderT) (l : ULevel),
    P'.map Prod.fst = genP.map Prod.fst ∧
    (isFirst = true → P'.map OpenBinderT.toGen = genP) ∧
    idx.map OpenBinderT.toGen = s.indices ∧
    FormerOpensT former (P' ++ idx) (.sort l)
```

`GenRestoreOK` calls it with `isFirst := (j.val == 0)`. It has no row lookup and no gadget list, so it commutes with a renaming and with `syn.keep` as it stands; a peel stated with `UnannotatesT` would not, because the pruned gadget lists of `syn.keep` need the names of the domain in the cone, and nothing constrains the term after a `reduce`. `teleOpensT_simple_binders` keeps its statement: `reduce` cannot start from a term built from `.pi`, `.sort` and variables, and a peel leaves such a domain unchanged. On the kernel's side the peel's condition holds because `unannotated` changes only an application (`:615-624`). At a later former the ids of `P'` are the generator's, because `instantiate_pis` substitutes the generator's parameter locals (`:1709-1714`, `:1737`). The trunk's flat refinement avoided this clause with the coverage restriction `FormersLiteral` (`L/Check/InductiveObligations.lean:154`), which this route does not keep.

**Transport over a row list.** Milestone 6's `rowsOf_rename` carries the layout to `logical before'`, which is not a `Pred`'s rows when entries are unchecked. `blockLayoutPos_hosts` (`Model/Inductive/Hosts.lean:5748`) is therefore stated for a row list `rows'` with `∀ r ∈ cone sp before (.inductive b.params b.types) rs, r.rename ν ∈ rows'`, and the `Pred` form is its corollary.

### 2.8 Size

| Part | Fable | Astra |
|---|---|---|
| Wrapper (section 1) | 400–800 | 500–900 |
| Flat route (S0 to S7) | 3,500–6,500 | 3,500–6,000 |
| Nested route (N1 to N6) | 4,500–8,500 | 4,500–8,000 |
| Evidence at every host (2.5) | 1,200–2,500 | 1,000–2,000 |

Basis of Fable's ranges: the trunk files named in 2.2 total about 30,000 lines for the session-line statements; the stage bodies are reusable, and the frames on refused runs, `CacheTracked` and the cut bookkeeping are not needed. Basis of Astra's ranges (total 9,500–16,900): wrapper adds `Equal` DAG soundness for `identical_redeclaration`, `take_package_store`/`stage_store`/`return_package_verdicts`, `with_saved_decls` dual-path, and the `IndFailCore` mutator chain; flat and nested routes reuse the trunk stage bodies while adding `may_have_nested_false`, `ContainerCatalogueT` closure, `group_order`, `check_zero_rank`, and making `check_all_restored`/`check_computation_rules` physical-only; host evidence reuses `Layered/Nbe`'s `WorldAgreesC` across the three worlds `P.E`, `fe.pubEnv`, `fe.expEnv`.

### 2.9 The names in the installed rows (`RefsInCone`)

`K.Step.declareNow` asks, for a safe block, `RefsInCone sp k.entries d rs` ([stateful-layer-m1a.md](stateful-layer-m1a.md)): a name a row of the block refers to is a row of the block, a name `d` mentions, a name of `sp`, or the name of a row of `cone sp k.entries d []`. The layout cannot give this: `FormerOpensT.reduce` and `peel` leave the reduced telescope free, and it reaches the recursor rows through `GenSortOfT` and `InstalledPackageT`. The stage log of §2.5 records the engine results. The proof must track the origin of each surviving name through those results and the generator.

Fix `d = .inductive b.params b.types` and the S0 spellings `sp` satisfying `BlockStageSpells k sp`. Both branches of `block_route_ok` must prove the following for the list `rs` denoted by the route's final public rows.

```lean
∀ r ∈ rs, ∀ n ∈ r.refs, ConeReachable k.entries d sp (rs.map (·.name)) [] n
```

During generation, `ConeReachable` admits a further list `privHeads` of private auxiliary names. Keep the public heads and the base cone fixed throughout the run. The empty list in the goal requires removing the private names before applying `generate_restore_cone_reachable`.

1. *Formers and constructors.* Their types are the submitted ones (`SigEq`), so a name in them is in `d.mentions`. Their kinds name rows of the block (`ctors`, `all`, `ind`).
2. *Source evaluation.* `RecursorDependencyWalkSound` traces the dependency worklist. `footprintClosed` puts an engine derivation's output in `CFootprint W g K` given `GenKnownMatch` and `Derives`. A returning run still needs a proof that the evaluator preserves the footprint, including while `with_saved_decls` holds the saved declaration table. The preservation proof below is by induction over the evaluator's runs on the current checker store (§1.7), not over the source equations. A source simulation goes from a run to the source and not back, so a source equation does not give the run-form statement. [Engine footprint](../../kernel/verification/refinement/layered/Layered/Nbe/Sound/PreLemmas.lean) · [Physical row edges](../../kernel/verification/refinement/layered/Layered/Nbe/CTermNames.lean)
3. *Reductions outside the engine.* `expose_head` (`inductive.rs:492-519`) does β, ζ and δ steps only; a δ step reads a safe definition row, which is a `Row.refs` edge from a name the term already has. It runs on the checker's term store, so each safe, non-partial definition it can unfold needs its logical row denoted at those terms. For a definition declared before the call that is its row denotation at the input, carried along the checker's extension of the arenas. The block's own stage rows, auxiliary ones included, are formers and constructors by the stage classification, and a δ step unfolds none of them. That the checker's context is not live is a separate condition of the engine's closure invariant and plays no part in the denotation. `unannotated`, `subst`, `instantiate_levels` and `abstract_free` add no constant.
4. *Nested occurrences.* A registry entry's container is the head of an occurrence in a constructor type after `expose_head`, so its former row is reached; its constructor rows are reached from the former (`ctors`), and their types by a further edge. The expanded roots are those types instantiated at the entry's abstracted parameters.
5. *Generation and restoration.* `generate_inner_cone_reachable` must carry closure from the input heads, types, recursor names and checker state through generation to the resulting store and each recursor's type, inductive head, rule constructors and right-hand sides. The flat route uses public heads throughout. The nested route must also discharge the private-head case for every one of these fields. As stated, `generate_inner_cone_reachable` takes the source equation of `generate_inner`; its replacement takes the run. The footprint is applied to the actual run before the split form replaces that run with the continuation's equation. At each stage the premises come from the stage invariant: `BlockStageInv` on the ordinary stages and `BlockStageInvDuringSave` inside `with_saved_decls`. The non-live context comes from `.context` through `ContextWellFormed.of_cached`, the physical facts from `.phys`, the store's backing from `.store` and its universe invariant from `.storeInv`.

**Preservation on raw names.** Fix `P : U32 → Prop` and write `TermNamesPred t P e` for `∀ n, Layered.Sim.MentionsName t e n → P n`. Use `RowsNamesPred` for the edges out of each key satisfying `P` (type, definition body with both flags clear, inductive and constructor links, recursor head, rule constructors and right-hand sides). `StoreNamesPred` covers neutral constant and projection heads, expressions stored in values and local let-values. `EngineNamesPred` covers the rows, the local types and values, the 11 introducing `Known` slots of `en.known` and the 11 `context.names` fallback indices, and nothing else of the context. At a non-live initialization `context.known` supplies `en.known`. With `context.live = false`, these predicates, closure of the input and the engine names invariant below, prove that `eval` preserves store closure for every returning verdict. The proof is by the group's induction over its runs (`Body.mutual_spec`, §1.7), not by a source induction, and the generic run theorem takes no global `EnginePhysOK`. The engine names invariant belongs to the name statements only. It requires that the frozen prefixes of both `en.packed` and `en.extra` agree with `en.t` (`EngineTermsPhysOK` including `.frozen`), that every expression in the store and in the locals be backed by the term arena (`StoreTermsIn`, `LocalsIn`), the row facts `EnvRows` and `EnvHandlesIn`, and that the input handles be in bounds. `EvalTransferWF` alone does not give closure. The engine's view reads `en.packed` before the term store (`nbe.rs:1604-1609`). So if `en.packed` holds an empty-level `Const n` at a handle whose term is a `Sort`, `eval_leaf` (`nbe.rs:3172-3176`) calls `constant` (`nbe.rs:2233-2247`), which pushes a neutral `Const n` even when `n` is undeclared, and `StoreNamesPred` fails. The semantic and physical specifications do not take this invariant, so their zero-rank private-head instances keep their premises. Quoting a stored value, taking WHNF and inferring a type must also give closure of the expression on success. `Checker::pi` returns the reduced node, the domain and the body `(w, a, b)` (`check.rs:367-371`), and its name statement gives closure of all three. `binder_locals` and `instantiate_pis` use the binder and the body as well as the domain (`inductive.rs:1697-1712`). Thread the store invariant through the calls, including cache hits.

**From handles to the model.** Take `P n` to mean `∃ nm, DenotesName s n nm ∧ ConeReachable k.entries d sp blockHeads privHeads nm` at the current stage. For `DenotesTerm s e tm`, `termMentions_iff` equates the raw predicate with closure of `tm.mentions` by tracing mentions in both directions and using `DenotesName.functional`. When the model premise quantifies over all denotations, a raw mention itself witnesses a readable root. With `DenotationArenasOK s` (`NameKeysOK`, `TermsPhysOK` and `TermNamesIn`), `termMentions_of_model` uses this bound and `denotesTerm_total_of_arenas` to obtain the denotation. Apply this conversion field by field to `RowsConeClosed`, `StoreConeClosed` and `EngineConeClosed`. Convert the returned store and successful expressions back at the extended term arena. `core_preserves_storeConeClosed`, `quote_preserves_coneReachable`, `checker_whnf_cone_reachable` and `checker_infer_cone_reachable` (`L/Stateful/Inductive.lean`) take a source equation `hcall` and no run, and their `EnginePhysOK` has no `EnvHandlesIn`. The run proof does not discharge them as stated. Their replacements take the actual run of the generated body on a legal cursor and the engine names invariant with `EnvRows` and `EnvHandlesIn`, and have the same conclusions. No proof consumes the four or `generate_inner_cone_reachable` (item 5), and nothing produces their source equations, so the Lean head that states the run forms deletes these five source-form statements. [Denotation and mentions](../../kernel/verification/refinement/layered/Layered/Stateful/Phys.lean)

**Stage obligations.** Establish closure when the checker store is initialized or reset, carry it across calls and transport name and term denotations across arena extensions. `RowsNamesPred` suffices for the generic induction. Supplying `RowsConeClosed` at a stage requires the outgoing type and metadata edges of every reachable key, including flagged rows. `Engine::decl` reads rows without a safety check and `projection_type` tests flags only in checking mode. Unless the accepted-run invariant supplies all these edges, restate the stage interface to track the old-row reads that contribute names to the store or result, including reads through caches.

For each contributing edge, justify expansion in `Model.cone` through a predecessor with both flags clear or give an independent path to the target. Pending rows with those flags belong to `logical k.entries` regardless of `Entry.checked`. The final flag walk checks surviving syntax and cannot establish this earlier fact about the reads. For stage rows use the heads and fields established at their installation. [Logical rows](../../kernel/verification/refinement/theory/Model/Syntax.lean) · [Model cone](../../kernel/verification/refinement/theory/Model/Host.lean)

With a captured context, successful `synthetic::resolve` and `require` read the slots. The `name_map` lookup in `require` only constructs an error. The generic induction therefore needs only the captured bindings for these reads. At S0, `check_block_split_safe` fixes `sp` by filtering `Model.spelledNames` to `Model.logical k.entries`. `BlockStageSpells` covers these logical spellings. An unrelated flagged `And` can be installed yet absent from both `sp` and the public and private stage heads.

Keep `sp` fixed. The blanket installed-spelling clause of `EngineConeClosed` and `hsp` of `generate_inner_cone_reachable` require restatement. Restrict the corresponding `KnownConeClosed` and `ContextConeClosed` obligations to slots that can supply names, proving that the remaining uses introduce none. For instance, `known.and` compares an inductive head already read and `eager_reduce` tests the head of an existing term. At each refresh account for names emitted via captured bindings by the S0 spellings or the public and private stage heads.

**Inputs to nested restoration.** At N1, `nested_new_capture` identifies the `param_locals` run and the copied `locals` and `local_binders`. Extend the `paramLocalsScopedFrame` induction with closure of the submitted `Pi` spine under the raw name predicate. `OpenedRun` and `ValueFree` track the free parameters at increasing in-range indices with slots `some (domain, none)`. Show that `unannotated` and substitution of earlier free parameters preserve closure of each stored domain with `privHeads = []`. These domains precede discovery. Carry the captures through `replace_ctors` and `group_order`. [Capture](../../kernel/verification/refinement/layered/Layered/Check/ModuleBlockCaptures.lean) · [Parameter opening](../../kernel/verification/refinement/layered/Layered/Check/NestedPrefix.lean)

At N2, supply `p.1.val ≠ 0` for each `nst.mapping` key and `p.2.2.val ≠ 0` for each `nst.ctor_mapping` parent. `Nested.restore` uses zero as the failed-lookup sentinel and tests `aux != 0` before replacing a type or constructor application. Prove nonzero for the interned auxiliary from `auxiliary_name` on the non-template path (`_nested`, `replace_prefix` and `append_after` with a nonempty suffix). `add_auxiliary_ctor` records that same parent. `NestedMappingOK` links each mapping key to a former, so `declared_formers_nonzero` also gives the key bound at successful `declare_checked_inductives` with matching index count.

**Inside the saved table.** In N3 use `BlockStageInvDuringSave` and local frames for the active rows, terms and store. The saved token prevents using a full `Rep` or `Unleased` here. `generate_auxiliary` runs generation, the container checks and `restore_recursors` before the enclosing `with_saved_decls` restores declarations. For `restore_recursors_cone_reachable`, prove that the keys of `nst.mapping`, `nst.ctor_mapping` and `recmap` together cover every private head, and that each substitution term, constructor target and recursor target is reachable with `privHeads = []`.

`hprivCovered` gives membership in the union of the three key sets and `NestedWF` supplies bounds. Neither premise determines which lookup handles an occurrence. `restore_recursor` looks up `induct` only in `mapping` and a rule's constructor only in `ctor_mapping`. `Nested.restore` copies the owner `n` of `Proj(n, i, …)` unchanged. Prove from the generated row shapes that each private-only occurrence is handled by the map its field reads and that every unchanged owner is reachable without private heads. Apply the N2 nonzero bounds at the sentinel test.

`restore_recursor` passes `d.ty` and every `rule.rhs` through `restore_binders`. This substitutes `nst.params`, restores the body and calls `Nested.bind`. `Checker.bind` builds the outer `Pi` or `Lam` binders from the domains in `nst.locals`, abstracting the parameters. Use the N1 free-variable and public-domain evidence here. The premises of `restore_recursors_cone_reachable` leave these links to generation open. [Nested restoration](../../kernel/src/inductive.rs) · [Binder construction](../../kernel/src/check.rs)

Successful enclosing restoration refreshes the context before the subsequent dependency and inference checks. A refusal discards the saved token and goes to the refusal frame.

**Handoff to the safe wrapper.** As stated, `block_flat_reference_post` and `block_route_nested` take only the source equation of `inductive.generate` (`hgen`) or `generateNestedReply`, and an equation cannot re-supply the footprint of a run. A generation footprint for exactly this result is threaded from the actual subrun, through the internal bridge and the split, to the two route proofs and to `BlockRouteOk`. This is an open change of those interfaces; the caller-facing premises stay unchanged. In `block_flat_reference_post`, use that footprint with the `BlockFrontOut`, the post-stage invariant and `List.Forall₂ (DenotesRow out) (blockFlatFinalRaw …) rs`. In `block_route_nested`, use it with the corresponding denotations after restoration. Combine the former, constructor and recursor fields for every `r.refs` above. `generate_restore_cone_reachable` eliminates the empty private case and gives the `RefsInCone` conjunct of `BlockRouteOk`. `check_block_split_safe` takes that conjunct from `block_route_ok` and carries the same `sp` and `rs` through S7 metadata installation and validation; `check_block_safe_runP` and `inductive_add_typed_runP` take it from there. The route supplies its cone conjunct directly. [Block simulation](../../kernel/verification/refinement/layered/Layered/Stateful/Inductive.lean) · [Declare step](../../kernel/verification/refinement/theory/Model/Step.lean)

`BlockFootprint.lean` states `block_installed_syntax_safe_refs` and `block_installed_refs_in_cone` for `InstalledBlockRows` in the final table. For the latter, specialize to the canonical `blockEntrySpellings k` and identify the fresh public rows with the route's rows through S7 using `EnvRows.unique`, `rowsAfter`, freshness and functionality of denotation for the non-quotient rows (formers, constructors and recursors). `DenotesKind` leaves quotient ghost metadata free. Transfer each reference to a route row and each public head used by the cone proof back to the installed list. This needs both inclusions of the relevant names, independently of row order.

The flag proof follows full inference over the installed syntax. `type_former_telescope` checks the reduced domains with `infer_sort(a, true)` or `checked_local`. The generator checks reopened binder domains, `check_ctor` checks the constructor type and field domains, and `minor_premise` checks the assembled premise. `recursor_rules_preserve_types` checks each final recursor type, including those with no rules, and `RecursorApp.check_rule` checks the application containing the stored RHS. The nested route also checks the restored type and RHSs in `restored_types`. At the five explicit calls to `Checker::whnf` in `inductive.rs` (lines 545, 1652, 1685, 1720, 2117), the checker runs `reduce` and then `certify` (`check.rs:392-426`). For a changed reduct `certify` runs `infer_sort(e, true)`, `infer_sort(w, true)` and `defeq(e, w)` in the checker's mode; that certification is evidence for the flag proof. When the reduct equals its input the input's evidence carries over. `expose_head` (defined at `inductive.rs:492`, called at `:454`) is a separate, uncertified syntactic step at the head: β of a head lambda, ζ of a head `let`, or δ of a definition with both flags clear, with no ι and nothing under a binder; the binder domains it exposes are then checked by `checked_local`. The passage from this evidence to all installed syntax remains to be proved, and the origin of each surviving name is a separate argument. Full inference reaches `check_constant` or the checking branch of `projection_type`, and both test `unsafe_` and `partial`. A constant-inference cache hit reuses the test only at the same scope stamp. `ConstInferOK` and `ScopeStoreOK` relate that stamp to the tested flags. The unfolded-value cache has its own body provenance in `CacheOK.unfolded`. The recursors' references come from the accepted `check_computation_rules` of S6 and N6: each recursor is checked by a fresh checker at its own flag, and `computation_rules_safe_heads` reads, at every constant head and projection owner of a safe recursor's type and rule right-hand sides, a row with both flags clear. [Inductive checker](../../kernel/src/inductive.rs) · [Engine](../../kernel/src/nbe.rs) · [Scope invariants](../../kernel/verification/refinement/layered/Layered/Nbe/Physical/Inv.lean) · [Unfolded-value invariant](../../kernel/verification/refinement/layered/Layered/Nbe/Physical/CacheOK.lean)

For provenance, a δ step has the body edge `Kind.refs (.definition v _) = v.mentions`. An ι step uses the earlier recursor's rule RHS and constructor edges. `RulesOK` retains evaluation of the keyed RHS on a cache hit. The lookup in the current recursor supplies rule membership, and the generation argument supplies the logical path to that recursor. K and structure η use the recursor-to-former and former-to-constructor edges, with structure η retaining the former as the projection owner. Generation reads back reduced source domains. K and η can also copy parameters from a major premise’s inferred type into a term consumed by a rule. If one of these parameters survives, follow its type computation. A contributing predecessor constant must be on the logical path, with `Row.type` supplying the signature edge. Projection reduction selects a constructor argument or retains the owner and subject. A quotient step applies the existing eliminator function to the representative from its major premise and the remaining arguments. Literal expansion and native results use the corresponding spellings. The proof must establish that any earlier row furnishing a new emitted reference has a logical path; the evaluator can inspect rows during reduction before the full-inference walk tests the surviving names. [Engine](../../kernel/src/nbe.rs) · [Model reference edges](../../kernel/verification/refinement/theory/Model/Host.lean)

The following typed-declaration fixtures leave the alias pending and inspect the recursor at the block's declare result. The dependent example uses a safe `Index : Type → Type → Type`.

| Fixture | Unsafe or partial `Exotic` | Safe `Exotic` |
| --- | --- | --- |
| `FormerTy := Exotic → Type` | Block refused, no recursor | Block accepted, recursor type mentions `Family` and `Exotic` |
| `FormerTy := (fun A : Type => A → Type) Exotic` | Block refused, no recursor | Block accepted, recursor type mentions `Family` and `Exotic` |
| `FormerTy := (fun E : Type => (A : Type) → Index A E → Type) Exotic` | Block refused, no recursor | Block accepted, recursor type mentions `Family`, `Exotic`, and `Index` |
| `FieldTy := Exotic`, `Family.mk : FieldTy → Family` | Block accepted, then `flush` refuses `FieldTy` | Block accepted and `flush` succeeds |

In the first three fixtures, the safe block's submitted former type is `FormerTy`. The unsafe and partial variants both reach `check_constant` when `type_former_telescope` checks the exposed index domain. In the safe variants `Family` is an installed block head, and the extra names `Exotic` and, where present, `Index` have cone paths through the pending definition's body. All three safe variants flush successfully. In the constructor-field fixture, all three recursor types and rule RHSs mention `Family`, `Family.mk`, and `FieldTy`. The first two are block heads, and `FieldTy` is a submitted mention. The later refusal of the pending alias in the flagged variants is a separate step.

The following runs exercise unsafe recursor and structure cases. In the recursor rows `U` is unsafe with `leaf : U` and `mk : (C → U) → U`, where `C := Nat`, unless the row says otherwise; the generated rule RHS for `mk` mentions `C` in the domain of its induction-hypothesis lambda. Each run declares a pending safe `FormerTy` and then the safe block `Family : FormerTy`.

| `FormerTy` | Block's declare |
|---|---|
| `U.rec (fun _ => Type 1) Type (fun f ih => Pred ih → Type) (U.mk (fun _ => U.leaf))`, also with the induction hypothesis applied inside `Pred` | Refused, unsafe `U.rec` |
| `U.rec … (fun f ih => (x : Nat) → ih x) (U.mk …)`, the hypothesis applied at the head under a binder | Refused, unsafe `U.rec` |
| `mk : (C → D → U) → U`, minor `fun f ih => Pred (ih c0) → Type` | Refused, unsafe `U.rec` |
| Unsafe structure `S` with a field of type `C`, pending safe `axiom s0 : S`, `S.rec (fun _ => Type 1) (fun a => Pred a → Type) s0` | Refused, naming the unsafe `S` (the projection-owner test prints the owner's name, `nbe.rs:5209-5215`) |
| `U.rec (fun _ => Type 1) (Nat → Type) (fun f ih => Type) U.leaf` | Accepted; the recursor type mentions `Family` and `Nat`; `flush` later refuses `FormerTy` |

In the refused `U.rec` rows the diagnostic names `U.rec`, and in the structure row it names `S`; an exact rejection site needs separate evidence. These refusals are consistent with read-back, which goes under binders with eager β but fires δ and ι only in `weak_head`, leaving an induction-hypothesis lambda with `U.rec` at the head of its body. The last row shows that an unsafe ι at the head can fire in an accepted declare: the name `Nat` it leaves comes from the redex's arguments, and it has a cone path through the pending body of `FormerTy`, not through the row of the recursor that reduced, and here also an S0 spelling, since its logical row is installed; the alternatives of `RefsInCone` can overlap. The general claim about the references a selected rule RHS contributes remains open. The runs are on the kernel at `d6ad1657d3`.

Size: 600 to 1,100 lines, most of it item 5.
