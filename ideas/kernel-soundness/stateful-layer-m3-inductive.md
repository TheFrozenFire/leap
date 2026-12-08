# Stateful layer: milestone 3, simulation of inductive declarations

This document gives the high-level Lean statements and proof sketches for simulating `Input::declare(Declaration::Inductive(block))` under the [stateful layer plan](stateful-layer-plan.md) (§3.4, Milestone 3). Rust references are to `kernel/src` at `9584a131c6` (`origin/ingest-train-2`, which carries S1–S3, `check_zero_rank`, `may_have_nested`, `nested_container_hit`, and the `nnested == 0` error). Model interfaces are [stateful-layer-m1a.md](stateful-layer-m1a.md), [stateful-layer-m1b.md](stateful-layer-m1b.md), and [stateful-layer-m1c.md](stateful-layer-m1c.md); simulation relations are [stateful-layer-frame.md](stateful-layer-frame.md) and [stateful-layer-rep.md](stateful-layer-rep.md) (updated for landed S1–S3 at `9584a131c6`).

**Division:** §1 (`declaration.rs` / `parse.rs` wrapper, `finish_package`, identical redeclaration, package store, `with_saved_decls`, and `RepFailed`) is by Astra; §2 (`inductive.rs` flat and nested runs against `BlockLayoutPos` / `BlockEv` / `GenRestoreOK`) is by Fable. Each reviewer re-derives the other's section before co-signing.

---

## 1. Entry-point wrapper (`declaration.rs`, `parse.rs`), `finish_package`, and `RepFailed`

### 1.1 Top-level simulation theorem and the §1 ↔ §2 contract

A session inductive declaration is an immediate, poisoning-mutating call (`stateful-layer-plan.md` §3.4). In addition to `Step`, `Rep`, and `RepFailed`, the simulation states `ArenasExtend s s'` so Milestone 5's `Readable` transports every prior handle denotation across the call.

```lean
/-- Uniform 3.4 simulation theorem for `Input::declare(Declaration::Inductive block)`. -/
theorem declare_inductive_sim
    {s s' : parse.Input} {k : K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock} {b : BlockDecl}
    {r : core.result.Result Unit error.Error}
    (hrep : Rep s k g ctr)
    (hden : DenotesInductiveBlock s block b)
    (hrun : declaration.Input.declare s (.Inductive block) = Result.ok (r, s')) :
    ∃ k' g',
      Step k (.declare (.inductive b.params b.types)) (outcomeOf r) k' ∧
      ArenasExtend s s' ∧
      (r = .Ok () → Rep s' k' g' ctr) ∧
      (r = .Err _ → k' = { k with failed := true } ∧ RepFailed s' k' g' ctr)
```

At `9584a131c6`, `struct Input` (`parse.rs:349-405`) has S1, S2, and S3 in place: there is no `pending`, `pending_batch`, `defer_submit`, `dep_graph`, `context_source`, `context_reset`, or `checks` field; `package_verdicts : (Known, FxHashMap<Name, bool>)` replaces `checks` (`:370`); and `rollback` calls `refresh_context(true)` (`parse/transaction.rs:607`) and `clear_checking_stores()` (`:582, 617-620`). Consequently, `RepCaches` replaces `checksShape`/`checksHolder` by `packageHolder : HolderOK s.t s.env s.package_verdicts.1 s.package_verdicts.2`, `RepCachesFailed` drops `contextShape` (keeping `baseHolder` and the constant-field clause `recording_deps = false ∧ env.written = none`), and `Unleased s` (`stateful-layer-frame.md:106-116`) includes `s.env.saved_decls_undo = 0#usize` (`env.rs:872, 891, 907`).

The error half of the §1 ↔ §2 contract is captured by `IndFailCore`, which is `RepFailed` before `transaction_result` flips `transaction_failed` to `true`, together with `ArenasExtend` from the entry state `s₀` (which automatically keeps `TermsPrefix` and `NamesPrefix` over every saved mark in `g.marks`):

```lean
/-- Physical core preserved by every mutation inside `inductive::add_typed` on `Err`,
before `transaction_result` sets `transaction_failed = true`. -/
def IndFailCore (s₀ : parse.Input) (k : K) (g : RepGhost) (ctr : Nat) (s : parse.Input) : Prop :=
  s.transaction_failed = false ∧
  ArenasExtend s₀ s ∧
  ∃ rows',
    RepPhysFailed s rows' ∧
    RepMarks s k { g with rows := rows' } ctr ∧
    RepCachesFailed s ∧
    RepJobsFailed s
```

The §1 ↔ §2 interface consists of two theorems for `inductive::add_typed` (`inductive.rs:721-761`), stated under `Rep s k g ctr` and `DenotesInductiveBlock s block b` (after `identical_redeclaration` returned `Ok(false)`):

```lean
/-- §2 contract on acceptance: `add_typed` installs `rs`, establishes `RowsOf` and host-parametric
`Checks` at a spelled list `sp ⊆ spelledNames`, and restores every clause of `Rep` on the new state. -/
theorem add_typed_ok
    {s s₁ : parse.Input} {k : K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock} {b : BlockDecl}
    (hrep : Rep s k g ctr) (hden : DenotesInductiveBlock s block b)
    (hrun : inductive.add_typed s block = Result.ok (.Ok (), s₁)) :
    ∃ (rs : List Row) (sp : List Name) (rows₁ : U32 → Option env.Decl),
      sp ⊆ spelledNames ∧
      RowsOf k.entries (.inductive b.params b.types) rs ∧
      Checks sp k.entries (.inductive b.params b.types) rs ∧
      ArenasExtend s s₁ ∧
      s₁.count = s.count ∧
      let k' := { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] }
      Rep s₁ k' { g with rows := rows₁ } ctr

/-- §2 contract on refusal: `add_typed` preserves `IndFailCore` without needing `EnvOK`, `StoreInv`,
`DepClosed`, `LiteralAdmission`, or `HolderOK` on `package_verdicts`. -/
theorem add_typed_err
    {s s₁ : parse.Input} {k : K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock} {b : BlockDecl} {err : error.Error}
    (hrep : Rep s k g ctr) (hden : DenotesInductiveBlock s block b)
    (hrun : inductive.add_typed s block = Result.ok (.Err err, s₁)) :
    IndFailCore s k g ctr s₁
```

*Note on `add_typed_ok` and `s₁.count`:* `add_typed` never mutates `s.count`, and `finish_package` increments it by 1 (`parse.rs:1627`). Because `Rep` constrains only saved checkpoints' `MarkOK.count` (`stateful-layer-rep.md:64`) and not live `s.count`, `Rep` is invariant under `count += 1`.

### 1.2 Wrapper dispatch (`Input::declare`, `declare_inner`, `finish_package`, `transaction_result`)

*Code:* `declaration.rs:223-296`, `parse.rs:1625-1629`, `parse/transaction.rs:492-505`, `parse/views.rs:897-904, 1010-1015`.

*Proof sketch of `declare_inductive_sim` from §1.3 and §2 (`add_typed_ok`, `add_typed_err`):*

1. `transaction_ready` (`parse/transaction.rs:492-498`) reads `s.transaction_failed`, which is `false` from `Rep s k g ctr`, and returns `Ok(())` without mutating `s`.
2. `declaration.names()` (`declaration.rs:138-163`) and `fresh` (`:227`) are pure reads on `&self`.
3. `self.is_root()` (`:228`) and `self.in_module()` (`:241`, `parse/views.rs:905-907`) are both `false` on a session input by `RepMarks.views` (`ViewsIdle`), so both `root_declaration` (`:229`) and `register_installed` (`:242`) are bypassed.
4. `screen_copy_names(&names)` (`:231`, `parse/views.rs:897-904`) is read-only. If it returns `Err`, `s` is unchanged (`IndFailCore s k g ctr s` holds trivially from `Rep s k g ctr`), and `transaction_result` (`:244`) sets `transaction_failed = true`, yielding `Step.declareRefused` and `RepFailed`.
5. When `!fresh`, `check_dependency_visibility` (`:232-238`, `parse/views.rs:1010-1015`) is read-only and returns `Ok(())` unconditionally under `ViewsIdle` (`views.visible` is `true` when `views.current = none`).
6. `declare_inner` (`:257-296`) first runs `identical_redeclaration(&declaration)` (§1.3). On `Ok(true)`, `declare_inner` returns `Ok(())` with `s' = s`, `transaction_result` returns `Ok(())` unchanged, and `Step.declareIdentical` closes the goal with `k' = k` and `Rep s k g ctr`. On `Err`, `s` is unchanged and `transaction_result` poisons to `RepFailed` (`Step.declareRefused`).
7. Otherwise (`Ok(false)`), `declare_inner` calls `inductive::add_typed(self, block)` (`:294`) followed by `finish_package(result)` (`:295`, `parse.rs:1625-1629`). On `Ok(())` from `add_typed`, `finish_package` increments `s₁.count += 1` (leaving all `Rep` fields unaffected), `transaction_result` returns `Ok(())`, and `add_typed_ok` gives `Step.declare` (with `Immediate (.inductive …) = true`, installing `⟨.inductive b.params b.types, rs, true, sp⟩` checked) and `Rep s' k' g' ctr`. On `Err` from `add_typed`, `finish_package` propagates `Err` without mutating `s₁`, and `transaction_result` sets `s₁.transaction_failed = true`, turning `add_typed_err`'s `IndFailCore` directly into `RepFailed s' { k with failed := true } g' ctr` and `Step.declareRefused`.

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

Every installation site of `Identity::Inductive` (`inductive.rs:1453, 3743, 3767`) populates `d.kind` and `d.identity` from the same `Ind` fields (and `declare_constructors` at `:3786` leaves `d.identity = none`, using the `Kind::Constructor` fallback). Under `DeclIdentityOK` and `RepRows`, `identical_type` and `identical_constructor` directly yield `Model.Identical k.entries (.inductive b.params b.types)` (`stateful-layer-m1a.md:455-464`).

### 1.4 Package store and verdict lifecycle (`take_package_store`, `stage_store`, `return_package_verdicts`)

*Code:* `parse.rs:2677-2703`, `inductive.rs:762-773`, `nbe.rs:835-882`.

```lean
/-- `take_package_store` builds a fresh `Store` with `StorePhysOK` and `HolderOK`, growing arenas
at most monotonically (`native::record` rewinds its schema terms) and preserving `Rep` apart from
temporarily moving out `package_verdicts`. -/
theorem take_package_store_spec
    {s s₁ : parse.Input} {st : nbe.Store} {k : K} {g : RepGhost} {ctr : Nat}
    (hrep : Rep s k g ctr)
    (hrun : parse.Input.take_package_store s = Result.ok (st, s₁)) :
    ArenasExtend s s₁ ∧ s₁.env = s.env ∧
    StorePhysOK st s₁.t.scope.nodes s₁.env.names ∧
    HolderOK s₁.t s₁.env st.verdict_known st.native ∧
    Rep { s₁ with package_verdicts := s.package_verdicts } k g ctr

/-- `stage_store` preserves `StorePhysOK` and `HolderOK` across every intra-block checker stage,
resetting values/verdicts whenever `context.known()` changes and merging `base_verdicts` when
`known` matches. -/
theorem stage_store_spec
    {s : parse.Input} {st st' : nbe.Store} {ctx : synthetic.Context}
    (hphys : StorePhysOK st s.t.scope.nodes s.env.names)
    (hhold : HolderOK s.t s.env st.verdict_known st.native)
    (hbase : HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2)
    (hrun : parse.Input.stage_store s st ctx = Result.ok (st', _)) :
    StorePhysOK st' s.t.scope.nodes s.env.names ∧
    HolderOK s.t s.env st'.verdict_known st'.native ∧
    st'.verdict_known = ctx.known
```

*Proof sketch:* `take_package_store` (`parse.rs:2688-2699`) moves `s.package_verdicts` into `Store::with_verdicts` (which has empty value/env/memo tables, hence `StorePhysOK` trivially, and `HolderOK` from `RepCaches.packageHolder`), runs `stage_store` at `s.context()`, and runs `native::record` (`:2697`) over `visible_operations()`. Each `native::verify` call uses M2's `native_authorized_phys_frame` (`stateful-layer-frame.md` §3 step 6: preserves `TermsPhysOK`/`TermNamesIn` and rewinds `t` to its pre-verify checkpoint) and extends `HolderOK` by `VerdictProvenance` (with M1b's `native_row_sound` supplying the calculus equations when `nbe::Engine` later consumes a verdict). Inside `check_block_with_store`, no `Checker` method writes `store.native` or `store.verdict_known` (confirmed by exhaustive grep across `kernel/src` at `9584a131c6`), so `HolderOK` is preserved monotonically under arena growth and environment extension across every stage, and reset to empty whenever `context.known()` changes (`nbe.rs:849-851`). At exit of `check_block` (`inductive.rs:771`), `return_package_verdicts` (`parse.rs:2701-2703`) stores `checks.into_verdicts()` into `s.package_verdicts`, directly re-establishing `RepCaches.packageHolder` on `Ok` (and needing no invariant on `Err`, since `package_verdicts` is absent from `RepFailed`).

*Consequence for `check_all_restored` and `check_computation_rules`:* Because `Checker` never writes native verdicts and `BlockEv` does not read their outputs (§2), both `check_all_restored` (`inductive.rs:3804`) and `check_computation_rules` (`:1978`) need **only** M2's pure physical `Engine`/`Checker` frame lemma (preserving `TermsPhysOK`, `TermNamesIn`, `ArenasExtend`, `StorePhysOK`, and leaving `env` and `store.native`/`verdict_known` unchanged) on both `Ok` and `Err`.

### 1.5 Local declaration rollback: `with_saved_decls` and `guarded`

*Code:* `parse.rs:2859-2878`, `env.rs:869-911`.

```lean
/-- `with_saved_decls` on `Ok`: restores `env.decls`, releases the save (`saved_decls_undo`/holder),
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
1. *Exclusive undo path* (`Arc::get_mut(&mut self.decls)` is `Some`): pushes one inner undo frame (`decls.begin()`), increments `saved_decls_undo` (`0 → 1`), and records `SavedDecls { map: None, label }`. Inside `f`, `guarded` (`parse.rs:2873-2878`) temporarily sets `transaction_failed = true` and restores the prior value on normal return (both `Ok` and `Err`). On `Ok`, `restore_decls` (`env.rs:880-896`) clears `checking_cache`, decrements `saved_decls_undo` (`1 → 0`), rolls back the inner undo frame (`decls.rollback()` — restoring exact pre-save `decls` while keeping every outer transaction frame in `EnvJournaled` untouched), and restores `decls_ledger.label`; `refresh_context(false)` (`parse.rs:2865`) then re-establishes `CachedContextOK`. On `Err`, `discard_decls` (`env.rs:898-911`) decrements `saved_decls_undo` (`1 → 0`) and commits the inner undo frame (`decls.commit()`), which merges the auxiliary insertions into the enclosing outer transaction frame so an outer `rollback` still undoes all debris cleanly (`EnvJournaled` preserved, `Unleased` restored).
2. *Shared `Arc` fallback* (`Arc::get_mut` is `None`): holds `decls_ledger` and clones `Arc::clone(&self.decls)` into `SavedDecls { map: Some(map), label }`. On `Ok`, `restore_decls` swaps `map` back, restores `label`, and releases the holder; on `Err`, `discard_decls` drops `map` and releases the holder (`Unleased` and `EnvJournaled` preserved in both cases).

### 1.6 Uniform `RepFailed` preservation across `add_typed` (`add_typed_err`)

Because `RepFailed` asks nothing of `EnvOK`, `StoreInv`, `CachedContextOK`, `DepClosed`, `LiteralAdmission`, `FingerprintsValidFor`, or `HolderOK` on `package_verdicts`, proving `add_typed_err` reduces to checking that each primitive mutator reachable inside `add_typed` preserves `IndFailCore`:

| Mutator class inside `add_typed` | Rust sites (`9584a131c6`) | Why `IndFailCore` is preserved (on `Ok` and `Err`) |
|---|---|---|
| Term, level, and name allocation (`t.node`, `t.level`, `t.subst`, `t.instantiate_levels`, `env.str_name`, `env.name`, `env.append_after`, `copy_levels`) | `inductive.rs:42-190, 1014, 1631, 2906, 3013, 3249, 3462` | M2 §1–2: monotone arena growth (`ArenasExtend`), `TermsPhysOK`, `TermNamesIn`, `NameKeysOK`, `InputUnpacked`; `env.decls` and `marks` untouched. |
| Every `Checker` stage (`check_formers_and_domains`, `check_ctors`, `eliminates_only_into_prop`, `recursor_declarations`, `check_occurrences`, `check_original_ctors`, `check_all_restored`, `check_computation_rules`, `Nested::bind`) | `inductive.rs:1236, 1254, 1272, 1297, 1987, 2950, 2976, 3000, 3484` | M2 pure physical `Engine`/`Checker` frame lemma (`stateful-layer-frame.md` §3): requires only `RepPhysFailed` + `StorePhysOK` (zero `EnvOK`/`StoreInv` premise) and preserves `TermsPhysOK`, `TermNamesIn`, `ArenasExtend`, `StorePhysOK`, leaving `env` untouched. |
| Row installation & replacement (`insert_decl`, `replace` → `env.insert_arc`, `env.put`, `refresh_context`) | `parse.rs:2844-2855`, `inductive.rs:1468, 1974, 2173, 3753, 3782, 3794, 3800` | Every inserted `Decl` uses in-range names/terms/levels (`DeclNamesIn`), so `EnvRows`, `EnvNamesIn`, `EnvJournaled`, `InputUnpacked`, `Unleased`, and `env.written = none` are preserved; `refresh_context` writes only `context`/`generations` (absent from `RepFailed`). |
| Auxiliary generation (`with_saved_decls`) | `inductive.rs:3694`, `parse.rs:2859-2870` | §1.5 (`with_saved_decls_ok` / `with_saved_decls_err`). |
| Zero-rank check (`check_zero_rank`) | `inductive.rs:2488-2516` | Allocates only terms (never names, `debug_assert_eq!` at `:2514`) and calls `input.t.rewind(t_cp)` at `:2513` on both `Ok` and `Err`; since `t_cp` is at or above `s₀`'s checkpoint, `ArenasExtend s₀ s'`, `TermsPhysOK`, and `TermNamesIn` hold after rewind. |
| Literal check & final dependency/builtin validation (`check_block_literals`, `validate_all`) | `inductive.rs:838-853, 1038-1055`, `parse.rs:2350-2369` | `check_string_literals` mutates only `string_package` (absent from `RepFailed`); `check_dependencies` (with `recording_deps = false` from `RepCachesFailed.constant`) only marks `dependencies` and logs each flip in `dependency_undo`, preserving `DepUndoOK` on both `Ok` and `Err`; `builtins::validate` allocates only in-range terms via `&mut input.t`. |
| Package store (`take_package_store`, `stage_store`, `return_package_verdicts`) | `inductive.rs:769-771`, `parse.rs:2677-2703` | §1.4: `native::record` preserves `TermsPhysOK`/`TermNamesIn` and rewinds `t`; `package_verdicts` is absent from `RepFailed`. |
| Error builders (`generation_error`, `package_error`, `source_error`) | `inductive.rs:1170, 1192, 3024` | Take `&Input` immutably; zero state mutation. |
| Untouched fields (`base_verdicts`, `views`, `names`/`levels`/`exprs`, `jobs`, `transaction`, `marks`, `recording_deps`, `env.written`) | — | Never written anywhere inside `add_typed`, so `baseHolder`, `ViewsIdle`, `IndexIdle`, `RepMarks`, `RepJobsFailed`, and `RepCachesFailed.constant` carry straight through. |

Chaining these local preservation facts along `add_typed` → `check_block` → `check_block_with_store` → `generate_nested` / `generate` establishes `add_typed_err` in full, with no `GenerateNestedFrame` or `EnvOK` obligation on any `Err` branch.

---

## 2. Inductive block simulation (`inductive.rs`)

*(Owned by Fable.)*
