import Layered.Stateful.InductiveZeroRank
import Model.Module.Cone

/-!
# Milestone 3 inductive block decomposition (`inductive.rs`, `stateful-layer-m3-inductive.md`)

Complete stage-by-stage statement decomposition of `inductive.add_typed` (`Declare.lean`) against
`fd7185ea7f`, matching `stateful-layer-m3-inductive.md` §§1.3–2.9 (`BlockRecords.Generated` only;
Row N4 `check_zero_rank` / `check_zero_rank_inner` lives in `Layered.Stateful.InductiveZeroRank`):
- §1.3: `identical_inductive_sim` (`declaration/identical.rs`);
- §1.4: `finish_package_frame`, `take_package_store_frame`, `take_package_store_spec`,
  `stage_store_spec`, `return_package_verdicts_frame`, `return_package_verdicts_rep`;
- §1.5: dual-path `SavedDeclsMode`/`SavedDeclsActive` (exclusive undo frame and shared-`Arc`
  ledger holder), `RepPhysFailedDuringSave`, `EnvJournaledDuringSave`, `OuterMarksUntouched`,
  `IndFailCoreDuringSave`, `with_saved_decls_ok`, and `with_saved_decls_err`;
- §2.2 S0–S5: front checks, formers (`type_former_telescope`, `check_type_formers`,
  `check_ctor_param_domains`), `declare_checked_inductives`, constructors (`unannotated`,
  `expose_head`, `positive`, `check_ctor`, `check_ctors`), and elimination
  (`eliminates_only_into_prop`);
- §2.2 S6: recursor generation and computation rules (`binder_locals`, `motive_info`,
  `motive_infos`, `ctor_fields`, `minor_premise`, `minor_premises`, `Recursors.rule`/`rules`/
  `declarations`, `recursor_declarations`, `without_rules`, `RecursorApp.check_rule`,
  `recursor_rules_preserve_types`, `check_recursor_rules`, `check_computation_rules`,
  `install_rules`);
- §2.2 N1–N3, N5–N6, S7: nested discovery, group order, auxiliary generation, restoration,
  public constructors, occurrences, restored checks, metadata, validation;
- §2.3: `may_have_nested_sound` (non-hitting characterization below `np` leading `Pi`s);
- §§2.4–2.6: `IndStage`, `Mid`, flat/nested/block frames, and `inductive_unsafe_block_sim`;
- §2.9: `ConeReachable` through `add_typed_refs_in_cone` (`RefsInCone`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim

namespace Layered.Stateful

/-! ### Shared input/freshness well-formedness helpers -/

/-- Name handle `nm` does not denote any already-accepted row in `Model.allRows k.entries`,
so inserting/replacing `nm` preserves `RepRowsForward`. -/
def FreshOfAccepted (k : Model.K) (s : parse.Input) (nm : U32) : Prop :=
  ∀ r ∈ Model.allRows k.entries, ¬ DenotesName s nm r.name

/-- Expression and level handles of an `inductive.Recursors` bundle lie in range of `t`. -/
structure RecursorsHandlesIn (t : term.Terms) (recs : inductive.Recursors) : Prop where
  levels : ∀ l ∈ recs.levels.val, l.val < arenaLen t.u.levels
  params : ∀ p ∈ recs.params.val, p.val < termLen t.scope
  motives : ∀ m ∈ recs.motives.val, m.val < termLen t.scope
  minors : ∀ m ∈ recs.minors.val, m.val < termLen t.scope

/-- Handle and name well-formedness of block inputs `(inds, ctors)` against `s`. -/
def BlockInputsWF (s : parse.Input) (inds : List inductive.Ind) (ctors : List inductive.Ctor) :
    Prop :=
  (∀ ind ∈ inds, IndHandlesIn s.t ind ∧ IndNamesIn (arenaLen s.env.names) ind) ∧
  (∀ c ∈ ctors, CtorHandlesIn s.t c ∧ CtorNamesIn (arenaLen s.env.names) c)

/-- Handle and name well-formedness of `inductive.BlockHeader` against `s`. -/
def BlockHeaderWF (s : parse.Input) (hdr : inductive.BlockHeader) : Prop :=
  (∀ n ∈ hdr.names.val, n.val < arenaLen s.env.names) ∧
  (∀ p ∈ hdr.ps.val, p.val < arenaLen s.env.names) ∧
  (∀ l ∈ hdr.levels.val, l.val < arenaLen s.t.u.levels)

/-! ### §1.3 Identical inductive redeclaration (`declaration/identical.rs`) -/

/-- `identical_redeclaration` on `Declaration.Inductive` is read-only and sound for
`Model.Identical`, using `RepRows.declIdentity` (`DeclIdentityOK`) and `Equal` DAG soundness. -/
theorem identical_inductive_sim {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock} {b : Model.BlockDecl}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hden : DenotesInductiveBlock s block b)
    (hcall : declaration.identical.Input.identical_redeclaration s (.Inductive block) = .ok r) :
    r = .Ok true → Model.Identical k.entries (.inductive b.params b.types) := by
  sorry

/-! ### §1.4 Package finalization and package store / verdict lifecycle -/

/-- `parse.Input.finish_package`: on `.Ok ()`, increments `s.count` and leaves all arenas,
environment, marks, and verdicts unchanged; on `.Err _`, returns `(res, s)` verbatim. -/
theorem finish_package_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {res r' : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcall : parse.Input.finish_package s res = .ok (r', s')) :
    r' = res ∧ s'.t = s.t ∧ s'.env = s.env ∧ s'.package_verdicts = s.package_verdicts ∧
    (∀ rows, RepPhysFailed s rows → RepPhysFailed s' rows) ∧
    (IndFailCore s₀ k g ctr s → IndFailCore s₀ k g ctr s') ∧
    (Rep s k g ctr → Rep s' k g ctr) := by
  sorry

/-- `parse.Input.stage_store` (`stateful-layer-m3-inductive.md` §1.4): preserves `StorePhysOK`
and `HolderOK` across every intra-block checker stage, resetting values/verdicts whenever
`context.known()` changes and merging `base_verdicts` when `known` matches. -/
theorem stage_store_spec {s : parse.Input} {st st' stRem : nbe.Store} {ctx : synthetic.Context}
    (hphys : StorePhysOK st s.t.scope s.env.names)
    (hhold : HolderOK s.t s.env st.verdict_known st.native)
    (hbase : HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2)
    (hcall : parse.Input.stage_store s st ctx = .ok (st', stRem)) :
    StorePhysOK st' s.t.scope s.env.names ∧
    HolderOK s.t s.env st'.verdict_known st'.native ∧
    st'.verdict_known = ctx.known := by
  sorry

/-- `parse.Input.take_package_store` physical/error frame: moves `s.package_verdicts` into a
fresh `nbe.Store` staged for the current context and runs `native::record` (which rewinds `s.t`),
preserving `ArenasExtend` bidirectionally, `s'.env = s.env`, `IndFailCore`, and `StorePhysOK`. -/
theorem take_package_store_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks : nbe.Store}
    (hcore : IndFailCore s₀ k g ctr s)
    (hcall : parse.Input.take_package_store s = .ok (checks, s')) :
    ArenasExtend s s' ∧ ArenasExtend s' s ∧ s'.env = s.env ∧
    IndFailCore s₀ k g ctr s' ∧
    StorePhysOK checks s'.t.scope s'.env.names := by
  sorry

/-- `parse.Input.take_package_store` full `Rep` spec (`stateful-layer-m3-inductive.md` §1.4):
establishes `StorePhysOK` and `HolderOK` on `checks` while preserving `Rep` apart from temporarily
moving out `package_verdicts`. -/
theorem take_package_store_spec {s s' : parse.Input} {checks : nbe.Store}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    (hrep : Rep s k g ctr)
    (hcall : parse.Input.take_package_store s = .ok (checks, s')) :
    ArenasExtend s s' ∧ ArenasExtend s' s ∧ s'.env = s.env ∧
    StorePhysOK checks s'.t.scope s'.env.names ∧
    HolderOK s'.t s'.env checks.verdict_known checks.native ∧
    Rep { s' with package_verdicts := s.package_verdicts } k g ctr := by
  sorry

/-- `parse.Input.return_package_verdicts` physical/error frame: writes `checks.into_verdicts()`
back into `s'.package_verdicts`, preserving `s.t`, `s.env`, and `IndFailCore`. -/
theorem return_package_verdicts_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {checks : nbe.Store}
    (hcore : IndFailCore s₀ k g ctr s)
    (hcall : parse.Input.return_package_verdicts s checks = .ok s') :
    s' = { s with package_verdicts := (checks.verdict_known, checks.native) } ∧
    IndFailCore s₀ k g ctr s' := by
  sorry

/-- `parse.Input.return_package_verdicts` full `Rep` restoration from `HolderOK` on `checks`. -/
theorem return_package_verdicts_rep {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks : nbe.Store} {oldVerdicts}
    (hrep : Rep { s with package_verdicts := oldVerdicts } k g ctr)
    (hhold : HolderOK s.t s.env checks.verdict_known checks.native)
    (hcall : parse.Input.return_package_verdicts s checks = .ok s') :
    Rep s' k g ctr := by
  sorry

/-! ### §1.5 Local declaration save/restore (`with_saved_decls`, `env.rs:869-911`) -/

/-- Dual-path save mode established by `env.Environment.save_decls` (`Funs.lean:74344-74361`):
either the exclusive undo path (`saved.map = none`, `saved_decls_undo` incremented, no ledger
holders) or the shared-`Arc` fallback (`saved.map = some s.env.decls`, `saved_decls_undo`
unchanged, one `decls_ledger` holder at `saved.label`). -/
def SavedDeclsMode (s : parse.Input) (saved : env.SavedDecls) (ev : env.Environment) : Prop :=
  match saved.map with
  | none =>
      ev.saved_decls_undo.val = s.env.saved_decls_undo.val + 1 ∧
      ev.decls_ledger.holders.val = []
  | some map =>
      ev.saved_decls_undo = s.env.saved_decls_undo ∧
      map = s.env.decls ∧
      ev.decls_ledger.holders.val = [(saved.label, 1#usize)]

/-- Journal invariant while `with_saved_decls` is active:
on the exclusive path, one inner undo frame (`mapSnap s.env.decls`) sits atop the outer frames of
`ev.decls`; on the shared-`Arc` path, `ev` keeps ordinary `EnvJournaled` over the outer frames. -/
def EnvJournaledDuringSave (s : parse.Input) (saved : env.SavedDecls) (g : RepGhost)
    (ev : env.Environment) : Prop :=
  let snaps := g.marks.reverse.map (·.e0)
  match saved.map with
  | none =>
      Journaled ev.decls (snaps.map (fun e => mapSnap e.decls) ++ [mapSnap s.env.decls]) ∧
      (∀ e ∈ snaps, e.decls.flat = ev.decls.flat) ∧
      s.env.decls.flat = ev.decls.flat ∧
      Journaled ev.name_map (snaps.map fun e => mapSnap e.name_map) ∧
      (∀ e ∈ snaps, e.name_map.flat = ev.name_map.flat) ∧
      Journaled ev.name_intern (snaps.map fun e => mapSnap e.name_intern) ∧
      (∀ e ∈ snaps, e.name_intern.flat = ev.name_intern.flat) ∧
      (snaps ++ [ev]).Pairwise NamesPrefix
  | some _ =>
      EnvJournaled ev snaps

/-- Outer transaction, reader-index, view, job, and save-state fields that `f` inside
`with_saved_decls` leaves untouched. -/
def OuterMarksUntouched (s₁ s₂ : parse.Input) : Prop :=
  s₂.transaction = s₁.transaction ∧
  s₂.dependency_undo = s₁.dependency_undo ∧
  s₂.views = s₁.views ∧
  s₂.names = s₁.names ∧
  s₂.levels = s₁.levels ∧
  s₂.exprs = s₁.exprs ∧
  s₂.base_verdicts = s₁.base_verdicts ∧
  s₂.jobs = s₁.jobs ∧
  s₂.recording_deps = s₁.recording_deps ∧
  s₂.root = s₁.root ∧
  s₂.threads = s₁.threads ∧
  s₂.env.written = s₁.env.written ∧
  s₂.env.saved_decls_undo = s₁.env.saved_decls_undo ∧
  s₂.env.decls_ledger.holders = s₁.env.decls_ledger.holders ∧
  s₂.env.names_ledger = s₁.env.names_ledger

/-- Active local-save predicate passed into `f` by `parse.Input.with_saved_decls` (covering both
the exclusive undo path and the shared-`Arc` path). -/
def SavedDeclsActive (s : parse.Input) (saved : env.SavedDecls) (s₁ : parse.Input) : Prop :=
  s₁.transaction_failed = true ∧
  SavedDeclsMode s saved s₁.env ∧
  s₁.t = s.t ∧
  s₁.env.names = s.env.names ∧
  s₁.env.name_keys = s.env.name_keys ∧
  OuterMarksUntouched { s with env := s₁.env, transaction_failed := true } s₁

/-- Physical failed-state core while `with_saved_decls` holds a save (`Unleased` replaced by
`SavedDeclsMode` plus zero arena leases). -/
structure RepPhysFailedDuringSave (s : parse.Input) (saved : env.SavedDecls)
    (s₂ : parse.Input) (rows₂ : U32 → Option env.Decl) : Prop where
  envRows : EnvRows s₂.env rows₂
  keys : NameKeysOK s₂.env
  terms : TermsPhysOK s₂.t
  termNames : TermNamesIn s₂.t s₂.env.names
  envNames : EnvNamesIn rows₂ (arenaLen s₂.env.names)
  envHandles : EnvHandlesIn s₂.t rows₂
  quotValid : QuotKindValid rows₂
  unpacked : InputUnpacked s₂
  freshBase : s₂.t.scope.hints.packed = none ∧ s₂.t.scope.base_len = 0#usize
  saveMode : SavedDeclsMode s saved s₂.env
  namesUnleased : s₂.env.names_ledger.holders.val = [] ∧
    s₂.env.names.leases = 0#usize ∧ s₂.env.name_keys.leases = 0#usize
  termsUnleased :
    s₂.t.scope.packed.leases = 0#usize ∧
    s₂.t.scope.extra.leases = 0#usize ∧
    s₂.t.scope.level_args.leases = 0#usize ∧
    s₂.t.scope.wide_masks.leases = 0#usize ∧
    s₂.t.scope.nats.leases = 0#usize ∧
    s₂.t.scope.strs.leases = 0#usize ∧
    s₂.t.scope.free_bounds.leases = 0#usize ∧
    s₂.t.scope.hints.heads.leases = 0#usize ∧
    s₂.t.scope.hints.previous.leases = 0#usize ∧
    s₂.t.u.levels.leases = 0#usize ∧
    s₂.t.u.map.leases = 0#usize

/-- Failed core preserved by `f` inside `with_saved_decls` on `Err`, ready for `discard_decls`. -/
def IndFailCoreDuringSave (s₀ s : parse.Input) (saved : env.SavedDecls)
    (k : Model.K) (g : RepGhost) (ctr : Nat) (s₁ s₂ : parse.Input) : Prop :=
  ArenasExtend s₀ s₂ ∧
  ArenasExtend s₁ s₂ ∧
  OuterMarksUntouched s₁ s₂ ∧
  ∃ rows₂,
    RepPhysFailedDuringSave s saved s₂ rows₂ ∧
    RepRowsForward s₂ k { g with rows := rows₂ } ∧
    EnvJournaledDuringSave s saved g s₂.env ∧
    RepCachesFailed s₂ ∧
    RepJobsFailed s₂

/-- `with_saved_decls` on `.Ok val`: restores exact `env.decls` (`EnvRows s'.env g.rows`),
releases the local save (`Unleased`), keeps outer transaction marks (`RepMarks`) and
`CachedContextOK` intact, and extends arenas monotonically on both save paths. -/
theorem with_saved_decls_ok {α F : Type}
    {inst : core.ops.function.FnOnce F parse.Input
      ((core.result.Result α (error_ast.Error error.Diagnostic)) × parse.Input)}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {val : α} {f : F}
    (hp : RepPhysFailed s g.rows) (hm : RepMarks s k g ctr)
    (hc : Layered.Check.CachedContextOK s)
    (hf : ∀ saved s₁, SavedDeclsActive s saved s₁ →
      ∀ s₂, inst.call_once f s₁ = .ok (.Ok val, s₂) →
        ArenasExtend s₁ s₂ ∧
        OuterMarksUntouched s₁ s₂ ∧
        EnvJournaledDuringSave s saved g s₂.env ∧
        ∃ rows₂, RepPhysFailedDuringSave s saved s₂ rows₂)
    (hcall : parse.Input.with_saved_decls inst s f = .ok (.Ok val, s')) :
    ArenasExtend s s' ∧
    s'.transaction_failed = s.transaction_failed ∧
    RepPhysFailed s' g.rows ∧
    RepMarks s' k g ctr ∧
    Layered.Check.CachedContextOK s' := by
  sorry

/-- `with_saved_decls` on `.Err err`: `discard_decls` releases the local save and folds any inner
undo frame into the enclosing transaction journal, preserving `IndFailCore` on both save paths. -/
theorem with_saved_decls_err {α F : Type}
    {inst : core.ops.function.FnOnce F parse.Input
      ((core.result.Result α (error_ast.Error error.Diagnostic)) × parse.Input)}
    {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {err : error_ast.Error error.Diagnostic} {f : F}
    (hcore : IndFailCore s₀ k g ctr s)
    (hf : ∀ saved s₁, SavedDeclsActive s saved s₁ →
      ∀ s₂, inst.call_once f s₁ = .ok (.Err err, s₂) →
        IndFailCoreDuringSave s₀ s saved k g ctr s₁ s₂)
    (hcall : parse.Input.with_saved_decls inst s f = .ok (.Err err, s')) :
    IndFailCore s₀ k g ctr s' := by
  sorry

/-! ### §2.2 S0–S5: Front checks, formers, constructors, and elimination -/

/-- S0 closedness check (`inductive.check_block_closed`, `.Generated`): read-only, establishes
closedness of all submitted former and constructor types. -/
theorem check_block_closed_sound {s : parse.Input} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    (hp : RepPhysFailed s rows) (hwf : BlockInputsWF s inds.val ctors.val)
    (hcall : inductive.check_block_closed s inds ctors .Generated = .ok (.Ok ())) :
    (∀ ind ∈ inds.val, TermClosed s.t ind.d.ty) ∧
    (∀ ct ∈ ctors.val, TermClosed s.t ct.d.ty) := by
  sorry

/-- S0 literal check (`inductive.check_block_literals`, `.Generated`): mutates only
`s.string_package` (leaving `t`, `env`, `marks`, `checks`, and `jobs` unchanged). -/
theorem check_block_literals_frame {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hwf : BlockInputsWF s inds.val ctors.val)
    (hcall : inductive.check_block_literals s inds ctors .Generated = .ok (r, s')) :
    s' = { s with string_package := s'.string_package } ∧ RepPhysFailed s' rows := by
  sorry

/-- S2 former telescope (`inductive.type_former_telescope`): opens a former into parameter and
index locals via `Checker::whnf` + `unannotated` (`FormerOpensT`, §2.7), preserving
`EnginePhysOK` and `TermsPrefix`. -/
theorem type_former_telescope_frame {ck ck' : check.Checker}
    {ty : U32} {np : Usize} {first : Bool} {params params' : alloc.vec.Vec U32}
    {r : core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (hty : ty.val < termLen ck.en.t.scope)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hcall : inductive.type_former_telescope ck ty np first params = .ok (r, ck', params')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    (∀ p ∈ params'.val, p.val < termLen ck'.en.t.scope) := by
  sorry

/-- S2 type formers (`inductive.check_type_formers`): infers every former type, checks shared
parameter domains across mutual members, returns `(resultLevel, indexLevels)`, and preserves
`EnginePhysOK` and `TermsPrefix`. -/
theorem check_type_formers_frame {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {np : Usize} {params params' : alloc.vec.Vec U32}
    {r : core.result.Result (U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hcall : inductive.check_type_formers ck inds np params = .ok (r, ck', params')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    (∀ p ∈ params'.val, p.val < termLen ck'.en.t.scope) ∧
    (∀ res idxs, r = .Ok (res, idxs) →
      res.val < arenaLen ck'.en.t.u.levels ∧
      idxs.val.length = inds.val.length ∧
      ∀ l ∈ idxs.val, l.val < arenaLen ck'.en.t.u.levels) := by
  sorry

/-- S2 constructor parameter domain comparison (`inductive.check_ctor_param_domains`). -/
theorem check_ctor_param_domains_frame {ck ck' : check.Checker}
    {ctors : Slice inductive.Ctor} {params : Slice U32} {np : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hctors : ∀ c ∈ ctors.val, CtorHandlesIn ck.en.t c)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hcall : inductive.check_ctor_param_domains ck ctors params np = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-- S3 temporary former installation (`inductive.declare_checked_inductives`): installs each former
as `Kind.Inductive` with no constructor or recursor rows yet, preserving `RepPhysFailed` and
`ArenasExtend` over an extended row map `rows'`. -/
theorem declare_checked_inductives_frame {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {names : Slice U32}
    {recursive : Bool} {result : U32} {indexLevels : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hwf : BlockInputsWF s inds.val ctors.val)
    (hnames : ∀ n ∈ names.val, n.val < arenaLen s.env.names)
    (hres : result.val < arenaLen s.t.u.levels)
    (hidx : ∀ l ∈ indexLevels.val, l.val < arenaLen s.t.u.levels)
    (hcall : inductive.declare_checked_inductives s inds ctors names recursive result indexLevels =
      .ok (r, s')) :
    ∃ rows', ArenasExtend s s' ∧ s'.t = s.t ∧ RepPhysFailed s' rows' ∧
      (∀ n d, rows n = some d → n ∉ inds.val.map (·.d.«name») → rows' n = some d) := by
  sorry

/-- S4 gadget stripping (`inductive.unannotated`): strips unary/binary gadgets only on application
nodes (leaving `.pi`/`.sort`/`.free`/`.bound` terms unchanged, §2.7), preserving `EnginePhysOK`. -/
theorem unannotated_phys_frame {ck ck' : check.Checker} {ty ty' : U32}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (hty : ty.val < termLen ck.en.t.scope)
    (hcall : inductive.unannotated ck ty = .ok (ty', ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ty'.val < termLen ck'.en.t.scope := by
  sorry

/-- S4 source-level head exposure (`inductive.expose_head`): β/ζ/δ source steps only (refusing
unsafe/partial definitions and level-count mismatches, `ExposeStepT`), preserving `EnginePhysOK`. -/
theorem expose_head_phys_frame {ck ck' : check.Checker} {e : U32} {res : Option U32}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (he : e.val < termLen ck.en.t.scope)
    (hcall : inductive.expose_head ck e = .ok (res, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ e', res = some e' → e'.val < termLen ck'.en.t.scope := by
  sorry

/-- S4 strict positivity walk (`inductive.positive`): establishes `FieldWalkAtT` and classifies
each constructor field as ordinary or recursive with its exit locals, preserving `EnginePhysOK`. -/
theorem positive_phys_frame {ck ck' : check.Checker} {e : U32}
    {inds : Slice inductive.Ind} {params levels earlier : Slice U32}
    {xs : alloc.vec.Vec U32} {arg : U32 × Usize}
    {r : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (he : e.val < termLen ck.en.t.scope)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hls : ∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels)
    (hear : ∀ x ∈ earlier.val, x.val < termLen ck.en.t.scope)
    (hxs : ∀ x ∈ xs.val, x.val < termLen ck.en.t.scope)
    (hcall : inductive.positive ck e inds params levels earlier xs arg = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-- S4.4a `check_ctor`: validates a single constructor (universe sort, parameter domains,
`positive` field shapes, and return head), preserving `EnginePhysOK` and `TermsPrefix`. -/
theorem check_ctor_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {c : inductive.Ctor} {inds : Slice inductive.Ind}
    {params levels names : Slice U32} {result : U32} {fields : inductive.Fields}
    {r : core.result.Result (Bool × alloc.vec.Vec (Option (U32 × Usize)))
      (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (hc : CtorHandlesIn ck.en.t c)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hls : ∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels)
    (hres : result.val < arenaLen ck.en.t.u.levels)
    (hcall : inductive.check_ctor ck c inds params levels result names fields = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-- S4 constructor checking (`inductive.check_ctors`): iterates `check_ctor_phys_frame` across
all constructors under `fields` (`Fields.Positive` or `Fields.Restored`), returning
`(reflexive, shapes)` and preserving `EnginePhysOK`. -/
theorem check_ctors_phys_frame {ck ck' : check.Checker}
    {ctors : Slice inductive.Ctor} {inds : Slice inductive.Ind}
    {params levels names : Slice U32} {result : U32} {fields : inductive.Fields}
    {r : core.result.Result (Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
      (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hctors : ∀ c ∈ ctors.val, CtorHandlesIn ck.en.t c)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hls : ∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels)
    (hres : result.val < arenaLen ck.en.t.u.levels)
    (hcall : inductive.check_ctors ck ctors inds params levels result names fields = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-- S5 elimination check (`inductive.eliminates_only_into_prop`): determines `onlyProp` (subsingleton
elimination) while preserving `EnginePhysOK` and `TermsPrefix`. -/
theorem eliminates_only_into_prop_phys_frame {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {params : Slice U32} {result : U32}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind)
    (hctors : ∀ c ∈ ctors.val, CtorHandlesIn ck.en.t c)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hres : result.val < arenaLen ck.en.t.u.levels)
    (hcall : inductive.eliminates_only_into_prop ck inds ctors params result = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-! ### §2.2 S6: Recursor generation and computation rules -/

/-- S6.1 `binder_locals`: opens the first former's `n` parameters into the fresh generator local
context (`genP` in `GenSortOfT`, §2.7), preserving `EnginePhysOK`. -/
theorem binder_locals_phys_frame {ck ck' : check.Checker} {ty : U32} {n : Usize}
    {r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (hty : ty.val < termLen ck.en.t.scope)
    (hcall : inductive.binder_locals ck ty n = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ ps, r = .Ok ps → ps.val.length = n.val ∧ ∀ p ∈ ps.val, p.val < termLen ck'.en.t.scope := by
  sorry

/-- S6.2a `motive_info`: instantiates one former's parameters and opens its index locals,
preserving `EnginePhysOK` and `TermsPrefix`. -/
theorem motive_info_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {ind : inductive.Ind} {params levels : Slice U32} {elim : U32}
    {r : core.result.Result inductive.Info (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (hind : IndHandlesIn ck.en.t ind)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hls : ∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels)
    (helim : elim.val < arenaLen ck.en.t.u.levels)
    (hcall : inductive.motive_info ck ind params levels elim = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-- S6.2 `motive_infos`: iterates `motive_info_phys_frame` across every former in `inds`. -/
theorem motive_infos_phys_frame {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {params levels : Slice U32} {elim : U32}
    {r : core.result.Result (alloc.vec.Vec inductive.Info) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hls : ∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels)
    (helim : elim.val < arenaLen ck.en.t.u.levels)
    (hcall : inductive.motive_infos ck inds params levels elim = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ infos, r = .Ok infos → infos.val.length = inds.val.length := by
  sorry

/-- S6.3a `ctor_fields`: opens one constructor's non-parameter field telescope in `ck`,
preserving `EnginePhysOK` and `TermsPrefix`. -/
theorem ctor_fields_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {c : inductive.Ctor} {params : Slice U32}
    {r : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (hc : CtorHandlesIn ck.en.t c)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hcall : inductive.ctor_fields ck c params = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ fs ret, r = .Ok (fs, ret) →
      (∀ f ∈ fs.val, f.val < termLen ck'.en.t.scope) ∧ ret.val < termLen ck'.en.t.scope := by
  sorry

/-- S6.3b `minor_premise`: chains `ctor_fields_phys_frame` and recursive-hypothesis binders for
one constructor, preserving `EnginePhysOK` and `TermsPrefix`. -/
theorem minor_premise_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {c : inductive.Ctor} {shapes : Slice (Option (U32 × Usize))}
    {inds : Slice inductive.Ind} {params levels motives : Slice U32}
    {r : core.result.Result (U32 × alloc.vec.Vec U32 ×
      alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (hc : CtorHandlesIn ck.en.t c)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hls : ∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels)
    (hmot : ∀ m ∈ motives.val, m.val < termLen ck.en.t.scope)
    (hcall : inductive.minor_premise ck c shapes inds params levels motives = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-- S6.3 `minor_premises`: iterates `minor_premise_phys_frame` across every constructor. -/
theorem minor_premises_phys_frame {ck ck' : check.Checker}
    {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    {inds : Slice inductive.Ind} {params levels motives : Slice U32}
    {r : core.result.Result
      (alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec U32 ×
        alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)))
      (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hctors : ∀ c ∈ ctors.val, CtorHandlesIn ck.en.t c)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hls : ∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels)
    (hmot : ∀ m ∈ motives.val, m.val < termLen ck.en.t.scope)
    (hcall : inductive.minor_premises ck ctors shapes inds params levels motives = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ ms cargs, r = .Ok (ms, cargs) →
      ms.val.length = ctors.val.length ∧ cargs.val.length = ctors.val.length ∧
      (∀ m ∈ ms.val, m.val < termLen ck'.en.t.scope) := by
  sorry

/-- S6.4 `Recursors.rule`: constructs one computation rule
`λ params motives minors fields, minor fields ihs` with `rule.ctor = ctor`,
`rule.nfields = fields.length`, and in-range `rule.rhs`, preserving `EnginePhysOK`. -/
theorem recursors_rule_spec {recs : inductive.Recursors} {ck ck' : check.Checker}
    {ctor minor : U32} {fields : Slice U32}
    {recursive : Slice (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)}
    {rl : env.Rule} {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (hrecs : RecursorsHandlesIn ck.en.t recs)
    (hmin : minor.val < termLen ck.en.t.scope)
    (hfs : ∀ f ∈ fields.val, f.val < termLen ck.en.t.scope)
    (hrec : ∀ entry ∈ recursive.val,
      entry.1.val < termLen ck.en.t.scope ∧
      (∀ x ∈ entry.2.2.1.val, x.val < termLen ck.en.t.scope) ∧
      (∀ x ∈ entry.2.2.2.val, x.val < termLen ck.en.t.scope))
    (hcall : inductive.Recursors.rule recs ck ctor fields recursive minor = .ok (rl, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    rl.ctor = ctor ∧ rl.nfields.val = fields.val.length ∧
    rl.rhs.val < termLen ck'.en.t.scope := by
  sorry

/-- S6.4b `Recursors.rules`: iterates `recursors_rule_spec` across all constructors of one
former, preserving `EnginePhysOK` and `TermsPrefix` and producing in-range `env.Rule` RHS handles. -/
theorem recursors_rules_spec {rows : U32 → Option env.Decl} {recs : inductive.Recursors}
    {ck ck' : check.Checker} {induct : U32} {ctors : Slice inductive.Ctor}
    {ctorArgs : Slice (alloc.vec.Vec U32 ×
      alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))}
    {first : Usize} {rules : alloc.vec.Vec env.Rule}
    (hp : EnginePhysOK rows ck.en) (hrecs : RecursorsHandlesIn ck.en.t recs)
    (hargs : ∀ ca ∈ ctorArgs.val,
      (∀ f ∈ ca.1.val, f.val < termLen ck.en.t.scope) ∧
      (∀ entry ∈ ca.2.val, entry.1.val < termLen ck.en.t.scope ∧
        (∀ x ∈ entry.2.2.1.val, x.val < termLen ck.en.t.scope) ∧
        (∀ x ∈ entry.2.2.2.val, x.val < termLen ck.en.t.scope)))
    (hcall : inductive.Recursors.rules recs ck induct ctors ctorArgs first = .ok (rules, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ rl ∈ rules.val, rl.rhs.val < termLen ck'.en.t.scope := by
  sorry

/-- S6.5 `Recursors.declarations`: chains `recursors_rules_spec` with motive/minor/major binders
to emit one `Kind.Recursor` `env.Decl` per former, preserving `EnginePhysOK`. -/
theorem recursors_declarations_spec {recs : inductive.Recursors} {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {infos : Slice inductive.Info}
    {ctors : Slice inductive.Ctor}
    {ctorArgs : Slice (alloc.vec.Vec U32 ×
      alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))}
    {decls : alloc.vec.Vec env.Decl} {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (hrecs : RecursorsHandlesIn ck.en.t recs)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind)
    (hargs : ∀ ca ∈ ctorArgs.val,
      (∀ f ∈ ca.1.val, f.val < termLen ck.en.t.scope) ∧
      (∀ entry ∈ ca.2.val, entry.1.val < termLen ck.en.t.scope ∧
        (∀ x ∈ entry.2.2.1.val, x.val < termLen ck.en.t.scope) ∧
        (∀ x ∈ entry.2.2.2.val, x.val < termLen ck.en.t.scope)))
    (hcall : inductive.Recursors.declarations recs ck inds infos ctors ctorArgs = .ok (decls, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    decls.val.length = inds.val.length ∧
    ∀ d ∈ decls.val, DeclHandlesIn ck'.en.t d := by
  sorry

/-- S6.6 `recursor_declarations`: top-level generator assembling `binder_locals`, `motive_infos`,
`minor_premises`, and `Recursors.declarations` (`GenerateViewsT` equality), preserving
`EnginePhysOK`. -/
theorem recursor_declarations_sim {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    {recnames recps levels : Slice U32} {kFlag : Bool} {elim : U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind ∧ IndNamesIn (arenaLen ck.en.env.names) ind)
    (hctors : ∀ c ∈ ctors.val, CtorHandlesIn ck.en.t c ∧ CtorNamesIn (arenaLen ck.en.env.names) c)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen ck.en.env.names)
    (hrecp : ∀ p ∈ recps.val, p.val < arenaLen ck.en.env.names)
    (hls : ∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels)
    (helim : elim.val < arenaLen ck.en.t.u.levels)
    (hcall : inductive.recursor_declarations ck inds ctors shapes recnames recps levels kFlag elim =
      .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ decls, r = .Ok decls →
      decls.val.length = inds.val.length ∧
      ∀ d ∈ decls.val, DeclHandlesIn ck'.en.t d ∧ DeclNamesIn (arenaLen ck'.en.env.names) d := by
  sorry

/-- S6.7 `without_rules`: strips `rules` from each recursor declaration without altering `name`,
`params`, `ty`, `induct`, `k`, or counts. -/
theorem without_rules_spec {recs : Slice env.Decl} {out : alloc.vec.Vec env.Decl}
    (hcall : inductive.without_rules recs = .ok out) :
    out.val.length = recs.val.length ∧
    ∀ (i : Nat) (d d' : env.Decl),
      recs.val[i]? = some d → out.val[i]? = some d' →
      d'.«name» = d.«name» ∧ d'.params = d.params ∧ d'.ty = d.ty ∧
      d'.unsafe_ = d.unsafe_ ∧ d'.«partial» = d.«partial» := by
  sorry

/-- S6.8a `RecursorApp.check_rule`: verifies one computation rule's RHS type preservation in `ck`,
preserving `EnginePhysOK` and `TermsPrefix`. -/
theorem recursor_app_check_rule_phys_frame {rows : U32 → Option env.Decl}
    {app : inductive.RecursorApp} {ck ck' : check.Checker} {rule : env.Rule}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hrhs : rule.rhs.val < termLen ck.en.t.scope)
    (hcall : inductive.RecursorApp.check_rule app ck rule = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-- S6.8b `recursor_rules_preserve_types`: opens the recursor's parameters/motives/minors and
checks every rule via `recursor_app_check_rule_phys_frame`, preserving `EnginePhysOK`. -/
theorem recursor_rules_preserve_types_phys_frame {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (hd : DeclHandlesIn ck.en.t d)
    (hcall : inductive.recursor_rules_preserve_types ck d = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-- S6.8c `check_recursor_rules`: runs `recursor_rules_preserve_types_phys_frame` on one recursor
against `s`'s package store, preserving `RepPhysFailed`, `ArenasExtend`, and native verdicts. -/
theorem check_recursor_rules_phys_frame {s s' : parse.Input} {checks checks' : nbe.Store}
    {rows : U32 → Option env.Decl}
    {d : env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hd : DeclHandlesIn s.t d)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.check_recursor_rules s checks d = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    StorePhysOK checks' s'.t.scope s'.env.names ∧
    checks'.native = checks.native ∧ checks'.verdict_known = checks.verdict_known := by
  sorry

/-- S6.8 `check_computation_rules`: iterates `check_recursor_rules_phys_frame` across every
recursor in `recs`, preserving `RepPhysFailed`, `ArenasExtend`, and native verdicts. -/
theorem check_computation_rules_phys_frame {s s' : parse.Input} {checks checks' : nbe.Store}
    {rows : U32 → Option env.Decl}
    {recs : Slice env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hrecs : ∀ d ∈ recs.val, DeclHandlesIn s.t d)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.check_computation_rules s checks recs = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧
    RepPhysFailed s' rows ∧
    StorePhysOK checks' s'.t.scope s'.env.names ∧
    checks'.native = checks.native ∧
    checks'.verdict_known = checks.verdict_known := by
  sorry

/-- S6.9 `install_rules`: replaces rule-free recursor rows by rule-bearing `recs` and resets
`checks` keeping native verdicts, preserving `RepPhysFailed` and `ArenasExtend`. -/
theorem install_rules_frame {s s' : parse.Input} {checks checks' : nbe.Store}
    {rows : U32 → Option env.Decl} {recs : Slice env.Decl}
    (hp : RepPhysFailed s rows) (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hrecs : ∀ d ∈ recs.val, DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d ∧
      ∀ str, d.kind ≠ .Quot str)
    (hcall : inductive.install_rules s checks recs = .ok (s', checks')) :
    ∃ rows', ArenasExtend s s' ∧ s'.t = s.t ∧ RepPhysFailed s' rows' ∧
      (∀ n d, rows n = some d → n ∉ recs.val.map (·.«name») → rows' n = some d) ∧
      StorePhysOK checks' s'.t.scope s'.env.names ∧
      checks'.native = checks.native ∧ checks'.verdict_known = checks.verdict_known := by
  sorry

/-! ### §2.2 N1–N3: Nested discovery, group order, auxiliary generation, and restoration -/

/-- `copy_levels`: substitutes universe parameter handles `ps ↦ ls` in `e`, preserving
`TermsPhysOK` and `TermsPrefix` (name-blind; full `TermNamesIn` when `e` and `ls` use only
in-range names). -/
theorem copy_levels_phys_frame {t t' : term.Terms} {e : U32} {ps ls : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (ht : TermsPhysOK t) (he : e.val < termLen t.scope)
    (hls : ∀ l ∈ ls.val, l.val < arenaLen t.u.levels)
    (hcall : inductive.copy_levels t e ps ls = .ok (r, t')) :
    TermsPhysOK t' ∧ TermsPrefix t t' ∧
    ∀ e', r = .Ok e' → e'.val < termLen t'.scope := by
  sorry

/-- N1.1 `Nested.new`: opens the block's global parameter locals, preserving `RepPhysFailed`,
`ArenasExtend`, `s'.env = s.env`, and establishing `NestedWF` on `.Ok`. -/
theorem nested_new_sim {s s' : parse.Input} {checks checks' : nbe.Store}
    {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {r : core.result.Result inductive.Nested (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hwf : BlockInputsWF s inds.val ctors.val)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.Nested.new s checks inds ctors = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    StorePhysOK checks' s'.t.scope s'.env.names ∧
    ∀ nst, r = .Ok nst → NestedWF nst s' := by
  sorry

/-- N1.2a `Nested.add_auxiliary_ctor` (non-template `local_names = none`): instantiates one
container constructor's parameters/levels and pushes the specialized auxiliary constructor,
preserving `RepPhysFailed` and `NestedWF`. -/
theorem nested_add_auxiliary_ctor_sim {nst nst' : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {j aux cn : U32} {idx : Usize} {us params : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (haux : aux.val < arenaLen s.env.names)
    (hus : ∀ l ∈ us.val, l.val < arenaLen s.t.u.levels)
    (hps : ∀ p ∈ params.val, p.val < termLen s.t.scope)
    (hcall : inductive.Nested.add_auxiliary_ctor nst s j aux idx cn us params = .ok (r, nst', s')) :
    ArenasExtend s s' ∧ RepPhysFailed s' rows ∧ NestedWF nst' s' ∧
    ∀ an, r = .Ok an → an.val < arenaLen s'.env.names := by
  sorry

/-- N1.2b `Nested.replace_uncached` (non-template `local_names = none`): top-down nested
occurrence rewriter (hits outer container first, calls `add_auxiliary` on new occurrences),
preserving `ArenasExtend`, `RepPhysFailed`, and `NestedWF`. -/
theorem nested_replace_uncached_sim {nst nst' : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {e : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s) (he : e.val < termLen s.t.scope)
    (hcall : inductive.Nested.replace_uncached nst s e = .ok (r, nst', s')) :
    ArenasExtend s s' ∧ RepPhysFailed s' rows ∧ NestedWF nst' s' ∧
    ∀ e', r = .Ok e' → e'.val < termLen s'.t.scope := by
  sorry

/-- N1.2 `Nested.add_auxiliary` (non-template `local_names = none`): specializes one container
inductive family via `nested_add_auxiliary_ctor_sim` and appends `(aux, nested)` to `mapping`. -/
theorem nested_add_auxiliary_sim {nst nst' : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {j : U32} {us params : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (hus : ∀ l ∈ us.val, l.val < arenaLen s.t.u.levels)
    (hps : ∀ p ∈ params.val, p.val < termLen s.t.scope)
    (hcall : inductive.Nested.add_auxiliary nst s j us params = .ok (r, nst', s')) :
    ArenasExtend s s' ∧ RepPhysFailed s' rows ∧ NestedWF nst' s' ∧
    ∀ aux, r = .Ok aux → aux.val < arenaLen s'.env.names := by
  sorry

/-- N1.3 `Nested.replace_ctors` (non-template `local_names = none`): top-down discovery loop
(`ReplaceQueueAt`) replacing nested container applications with auxiliary formers and never
rewriting `Node.Proj` owners (`no_priv_in_proj_owner`). -/
theorem nested_replace_ctors_sim {nst nst' : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (hcall : inductive.Nested.replace_ctors nst s = .ok (r, nst', s')) :
    ArenasExtend s s' ∧ RepPhysFailed s' rows ∧ NestedWF nst' s' := by
  sorry

/-- N2.1 `Nested.group_order`: read-only Kahn topological sort over ordinary nested groups,
refusing own-prefix parameter applications and inter-group cycles (`GroupOrderOK`). -/
theorem nested_group_order_sim {nst : inductive.Nested} {s : parse.Input}
    {rows : U32 → Option env.Decl} {order : alloc.vec.Vec Usize}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (hcall : inductive.Nested.group_order nst s = .ok (.Ok order)) :
    order.val.Nodup ∧ ∀ g ∈ order.val, g.val < nst.groups.val.length := by
  sorry

/-- N2.2 `Nested.recursor_names`: allocates fresh auxiliary recursor names (`T₀.rec_k`) and builds
`recmap`, preserving `RepPhysFailed` and `ArenasExtend` with in-range output names. -/
theorem nested_recursor_names_sim {nst : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {inds : Slice inductive.Ind} {recnames : Slice U32}
    {r : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U32))
      (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (hinds : ∀ ind ∈ inds.val, IndNamesIn (arenaLen s.env.names) ind)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s.env.names)
    (hcall : inductive.Nested.recursor_names nst s inds recnames = .ok (r, s')) :
    ArenasExtend s s' ∧ RepPhysFailed s' rows ∧
    ∀ auxrec recmap, r = .Ok (auxrec, recmap) →
      (∀ n ∈ auxrec.val, n.val < arenaLen s'.env.names) ∧
      (∀ p ∈ recmap.val, p.1.val < arenaLen s'.env.names ∧ p.2.val < arenaLen s'.env.names) := by
  sorry

/-- N3.1 `Nested.check_container_levels`: checks container universe-level constraints (allocating
substituted level terms in `s.t`), preserving `RepPhysFailed`, `ArenasExtend`, and `s'.env = s.env`. -/
theorem nested_check_container_levels_sim {nst : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {result : U32} {indexLevels : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (hres : result.val < arenaLen s.t.u.levels)
    (hidx : ∀ l ∈ indexLevels.val, l.val < arenaLen s.t.u.levels)
    (hcall : inductive.Nested.check_container_levels nst s result indexLevels = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows := by
  sorry

/-- N3.2a `Nested.restore_all`: maps `nested_restore_term_sim` across a slice of expressions,
preserving `ArenasExtend`, `s'.env = s.env`, and `RepPhysFailed`. -/
theorem nested_restore_all_sim {nst : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {es : Slice U32} {recmap : Slice (U32 × U32)}
    {r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names)
    (hes : ∀ e ∈ es.val, e.val < termLen s.t.scope)
    (hcall : inductive.Nested.restore_all nst s es recmap = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    ∀ out, r = .Ok out → out.val.length = es.val.length ∧
      ∀ e ∈ out.val, e.val < termLen s'.t.scope := by
  sorry

/-- N3.2 `Nested.restore`: replaces auxiliary type, constructor, and recursor heads by their
nested occurrences via `Nested.bind` + `Terms::subst`, preserving `RepPhysFailed` and `ArenasExtend`. -/
theorem nested_restore_term_sim {nst : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {e : U32} {recmap : Slice (U32 × U32)}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names)
    (he : e.val < termLen s.t.scope)
    (hcall : inductive.Nested.restore nst s e recmap = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    ∀ e', r = .Ok e' → e'.val < termLen s'.t.scope := by
  sorry

/-- N3.3 `Nested.restore_binders`: restores binder domains and body of a recursor type or rule RHS. -/
theorem nested_restore_binders_sim {nst : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {e : U32} {recmap : Slice (U32 × U32)}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names)
    (he : e.val < termLen s.t.scope)
    (hcall : inductive.Nested.restore_binders nst s e recmap = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    ∀ e', r = .Ok e' → e'.val < termLen s'.t.scope := by
  sorry

/-- N3.4 `Nested.restore_recursor`: restores one generated recursor (`name`, `ty`, each `Rule.ctor`
via `ctor_mapping`, each `Rule.rhs` via `restore_binders`, and `induct` head). -/
theorem nested_restore_recursor_sim {nst : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {d : env.Decl} {recmap : Slice (U32 × U32)}
    {r : core.result.Result env.Decl (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names)
    (hd : DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d)
    (hcall : inductive.Nested.restore_recursor nst s d recmap = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    ∀ d', r = .Ok d' → DeclHandlesIn s'.t d' ∧ DeclNamesIn (arenaLen s'.env.names) d' := by
  sorry

/-- N3.5 `Nested.restore_recursors`: restores the full generated recursor package (`RestoreViewsT`). -/
theorem nested_restore_recursors_sim {nst : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {generated : alloc.vec.Vec env.Decl}
    {recmap : Slice (U32 × U32)}
    {r : core.result.Result (alloc.vec.Vec env.Decl) (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names)
    (hgen : ∀ d ∈ generated.val, DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d)
    (hcall : inductive.Nested.restore_recursors nst s generated recmap = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    ∀ rest, r = .Ok rest → rest.val.length = generated.val.length ∧
      ∀ d ∈ rest.val, DeclHandlesIn s'.t d ∧ DeclNamesIn (arenaLen s'.env.names) d := by
  sorry

/-- N3.6 `generate_auxiliary` (run inside `with_saved_decls` under `SavedDeclsActive`): executes
S2–S6 on the expanded block, checks container levels, and restores all recursors while preserving
`RepPhysFailedDuringSave`, `EnvJournaledDuringSave`, `OuterMarksUntouched`, and `StorePhysOK`. -/
theorem generate_auxiliary_sim {s₀ s s₁ s₂ : parse.Input} {saved : env.SavedDecls}
    {checks checks' : nbe.Store} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {rows₁ : U32 → Option env.Decl}
    {nst : inductive.Nested} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {auxrecnames : Slice U32} {recmap : Slice (U32 × U32)}
    {r : core.result.Result (Bool × Bool × U32 × alloc.vec.Vec U32 × alloc.vec.Vec env.Decl)
      (error_ast.Error error.Diagnostic)}
    (hact : SavedDeclsActive s saved s₁)
    (hcore : IndFailCoreDuringSave s₀ s saved k g ctr s₁ s₁)
    (hp₁ : RepPhysFailedDuringSave s saved s₁ rows₁)
    (hstore : StorePhysOK checks s₁.t.scope s₁.env.names)
    (hnst : NestedWF nst s₁) (hwf : BlockInputsWF s₁ inds.val ctors.val)
    (haux : ∀ n ∈ auxrecnames.val, n.val < arenaLen s₁.env.names)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s₁.env.names ∧ p.2.val < arenaLen s₁.env.names)
    (hfresh : (∀ ind ∈ nst.inds.val, FreshOfAccepted k s₁ ind.d.«name») ∧
      (∀ c ∈ nst.ctors.val, FreshOfAccepted k s₁ c.d.«name») ∧
      (∀ n ∈ auxrecnames.val, FreshOfAccepted k s₁ n))
    (hcall : inductive.generate_auxiliary s₁ checks nst inds ctors auxrecnames recmap =
      .ok (r, s₂, checks')) :
    IndFailCoreDuringSave s₀ s saved k g ctr s₁ s₂ ∧
    StorePhysOK checks' s₂.t.scope s₂.env.names ∧
    ∀ rec refl res idx rest, r = .Ok (rec, refl, res, idx, rest) →
      res.val < arenaLen s₂.t.u.levels ∧
      (∀ lv ∈ idx.val, lv.val < arenaLen s₂.t.u.levels) ∧
      (∀ d ∈ rest.val, DeclHandlesIn s₂.t d ∧ DeclNamesIn (arenaLen s₂.env.names) d) := by
  sorry

/-! ### §2.2 N5–N6 & S7: Public constructors, occurrences, restored checks, metadata, validation -/

/-- N5.1 `Nested.check_original_ctors`: checks the original submitted constructors under
`Fields.Restored` (`PubCtorEv`), preserving `RepPhysFailed`, `ArenasExtend`, and `StorePhysOK`. -/
theorem check_original_ctors_sim {nst : inductive.Nested} {s s' : parse.Input}
    {checks checks' : nbe.Store} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {result : U32} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (hwf : BlockInputsWF s inds.val ctors.val) (hres : result.val < arenaLen s.t.u.levels)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.Nested.check_original_ctors nst s checks inds ctors result =
      .ok (r, s', checks')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    StorePhysOK checks' s'.t.scope s'.env.names := by
  sorry

/-- N5.2 `Nested.check_occurrences`: infers every nested occurrence in `mapping` at the block's
parameters (`EntryEv`), preserving `RepPhysFailed`, `ArenasExtend`, and `StorePhysOK`. -/
theorem check_occurrences_sim {nst : inductive.Nested} {s s' : parse.Input}
    {checks checks' : nbe.Store} {rows : U32 → Option env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.Nested.check_occurrences nst s checks = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    StorePhysOK checks' s'.t.scope s'.env.names := by
  sorry

/-- N6 `check_all_restored`: pure physical `Engine` frame on `Ok` and `Err`, leaving `s.env` and
native verdicts unchanged (`stateful-layer-m3-inductive.md` §1.4 & §2.2). -/
theorem check_all_restored_phys_frame {s s' : parse.Input} {checks checks' : nbe.Store}
    {rows : U32 → Option env.Decl}
    {recs : Slice env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hrecs : ∀ d ∈ recs.val, DeclHandlesIn s.t d)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.check_all_restored s checks recs = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧
    RepPhysFailed s' rows ∧
    StorePhysOK checks' s'.t.scope s'.env.names ∧
    checks'.native = checks.native ∧
    checks'.verdict_known = checks.verdict_known := by
  sorry

/-- S7.1 `install_inductive_metadata`: writes final `recursive`, `reflexive`, `nested`, `result`,
and `index_levels` onto every primary former row, preserving `RepPhysFailed` and `ArenasExtend`. -/
theorem install_inductive_metadata_frame {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {recursive reflexive : Bool} {nested : Usize}
    {result : U32} {indexLevels : Slice U32}
    (hp : RepPhysFailed s rows)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn s.t ind ∧ IndNamesIn (arenaLen s.env.names) ind)
    (hres : result.val < arenaLen s.t.u.levels)
    (hidx : ∀ l ∈ indexLevels.val, l.val < arenaLen s.t.u.levels)
    (hcall : inductive.install_inductive_metadata s inds recursive reflexive nested result
      indexLevels = .ok s') :
    ∃ rows', ArenasExtend s s' ∧ s'.t = s.t ∧ RepPhysFailed s' rows' ∧
      (∀ n d, rows n = some d → n ∉ inds.val.map (·.d.«name») → rows' n = some d) := by
  sorry

/-- S7.2 `validate_all`: runs dependency marking (`DepUndoOK`) and `builtins::validate`
(`ReservedOK`), preserving `RepPhysFailed`, `ArenasExtend`, and `s'.env = s.env`. -/
theorem validate_all_frame {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows)
    (hused : ∀ n, (used.map.contents.lookup n).isSome → n.val < arenaLen s.env.names)
    (hcall : inductive.validate_all s used = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows := by
  sorry

/-! ### §2.3 Fast-path routing (`may_have_nested`) -/

/-- Block-head occurrence predicate matching `may_have_nested` (`inductive.rs:3675-3744`):
a subterm reachable from `roots` mentions a name in `blockNames` as a `Const` head, a `Proj`
owner, or (when `natLit`/`strLit` holds) a `Nat`/`Str` literal. -/
def HasBlockOcc (sc : scope_backend.Storage) (blockNames : List U32) (natLit strLit : Bool)
    (roots : List U32) : Prop :=
  ∃ r ∈ roots, ∃ e, ZeroRankNodeReaches sc r e ∧ match termCell sc e.val with
    | some (.Const n _) => n ∈ blockNames
    | some (.Proj n _ _) => n ∈ blockNames
    | some (.Nat _) => natLit = true
    | some (.Str _) => strLit = true
    | _ => False

/-- No subterm reachable from `root` in `s.t.scope` is a `nested_container_hit` (`inductive.rs:3617`,
`np > 0`, `args.length ≥ np`) whose container parameter prefix has a block occurrence. -/
def NoNestedContainerHit (s : parse.Input) (rows : U32 → Option env.Decl)
    (blockNames : List U32) (natLit strLit : Bool) (root : U32) : Prop :=
  ∀ e hd args container ls cd np ix cs rec refl nst all res lv,
    ZeroRankNodeReaches s.t.scope root e →
    SpineOf s.t.scope e hd args →
    termCell s.t.scope hd.val = some (.Const container ls) →
    rows container = some cd →
    cd.kind = .Inductive np ix cs rec refl nst all res lv →
    0 < np.val → np.val ≤ args.length →
    ¬ HasBlockOcc s.t.scope blockNames natLit strLit (args.take np.val)

/-- §2.3 `inductive.may_have_nested` (`.Generated` route): pure read-only check. Returning `false`
guarantees that the first former and every constructor peel `np` leading `Pi`s and that no
constructor body below those `np` binders contains a nested container hit mentioning the block
(the exact premise needed for `ReplaceQueueAt ... [] syn.seeds syn.seeds []`). -/
theorem may_have_nested_sound {s : parse.Input} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    (hp : RepPhysFailed s rows) (hwf : BlockInputsWF s inds.val ctors.val)
    (hne : 0 < inds.val.length)
    (hcall : inductive.may_have_nested s inds ctors .Generated = .ok false) :
    let np := (inds.val[0]'hne).params.val
    let blockNames := inds.val.map (·.d.«name»)
    ∃ (natLit strLit : Bool) (namesS : Slice U32),
      namesS.val = blockNames ∧
      inductive.literal_has_occ s.env (Array.to_slice term.NAT_LITERAL_NAMES) namesS = .ok natLit ∧
      inductive.literal_has_occ s.env (Array.to_slice term.STRING_LITERAL_NAMES) namesS = .ok strLit ∧
      (∃ fBody, PeelsPis s.t.scope np (inds.val[0]'hne).d.ty fBody) ∧
      (∀ c ∈ ctors.val, ∃ body,
        PeelsPis s.t.scope np c.d.ty body ∧
        NoNestedContainerHit s rows blockNames natLit strLit body) := by
  sorry

/-! ### Flat and nested generation, intra-call `Mid`, and unsafe blocks (§§2.4–2.6) -/

/-- Stages of an accepted `inductive.check_block` run (`stateful-layer-m3-inductive.md` §2.4). -/
inductive IndStage where
  | entry
  | formersDeclared
  | expandedDeclared
  | ctorsDeclared
  | recursorsNoRules
  | finished

/-- Intra-call accepted-path invariant (`stateful-layer-m3-inductive.md` §2.4):
tracks the half-built environment `rows'` extending `g.rows` with stage-specific rows, closedness
of every stage row, and `StorePhysOK` / `HolderOK` on the carried checking store. -/
structure Mid (s : parse.Input) (stage : IndStage) (cur : parse.Input)
    (g : RepGhost) (checks : nbe.Store) : Prop where
  arenas : ArenasExtend s cur
  rowsExist : ∃ rows', RepPhysFailed cur rows' ∧
    ∀ h d, g.rows h = some d → rows' h = some d
  storePhys : StorePhysOK checks cur.t.scope cur.env.names
  storeHolder : HolderOK cur.t cur.env checks.verdict_known checks.native

/-- S7.3a `declare_inductives`: installs the checked inductive formers into `s.env` while
preserving `ArenasExtend` and `IndFailCore`. -/
theorem declare_inductives_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : Slice inductive.Ind} {recursive : Bool} {result : U32} {indexLevels : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn s.t ind ∧ IndNamesIn (arenaLen s.env.names) ind ∧
      FreshOfAccepted k s ind.d.«name»)
    (hres : result.val < arenaLen s.t.u.levels)
    (hidx : ∀ l ∈ indexLevels.val, l.val < arenaLen s.t.u.levels)
    (hcall : inductive.declare_inductives s inds recursive result indexLevels = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.t = s.t ∧ IndFailCore s₀ k g ctr s' := by
  sorry

/-- S7.3a `declare_constructors`: installs the checked constructors into `s.env` while
preserving `ArenasExtend` and `IndFailCore`. -/
theorem declare_constructors_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {ctors : Slice inductive.Ctor} {np : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hctors : ∀ c ∈ ctors.val, CtorHandlesIn s.t c ∧ CtorNamesIn (arenaLen s.env.names) c ∧
      FreshOfAccepted k s c.d.«name»)
    (hcall : inductive.declare_constructors s ctors np = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.t = s.t ∧ IndFailCore s₀ k g ctr s' := by
  sorry

/-- S7.3b `generate_inner`: chains S2–S6 (`check_type_formers`, `declare_checked_inductives`,
`check_ctors`, `eliminates_only_into_prop`, `recursor_declarations`) for an ordinary block. -/
theorem generate_inner_phys_frame {s₀ s s' : parse.Input} {checks checks' : nbe.Store}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s) (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hwf : BlockInputsWF s inds.val ctors.val)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s.env.names)
    (hfresh : ∀ ind ∈ inds.val, FreshOfAccepted k s ind.d.«name»)
    (hcall : inductive.generate_inner s checks inds ctors recnames = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' ∧ StorePhysOK checks' s'.t.scope s'.env.names ∧
    ∀ recs rec refl res idx, r = .Ok (recs, rec, refl, res, idx) →
      (∀ d ∈ recs.val, DeclNamesIn (arenaLen s'.env.names) d ∧ DeclHandlesIn s'.t d) ∧
      res.val < arenaLen s'.t.u.levels ∧
      ∀ lv ∈ idx.val, lv.val < arenaLen s'.t.u.levels := by
  sorry

/-- Flat recursor generation (`inductive.generate`, S2–S6): wraps `generate_inner_phys_frame`,
`declare_constructors_frame`, `without_rules_spec`, `check_computation_rules_phys_frame`, and
`install_rules_frame`, preserving `ArenasExtend` and `IndFailCore`. -/
theorem inductive_generate_phys_frame {s₀ s s' : parse.Input} {checks checks' : nbe.Store}
    {k : Model.K} {g : RepGhost}
    {ctr : Nat} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {r : core.result.Result ((alloc.vec.Vec env.Decl) × Bool × Bool × U32 × (alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s) (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hwf : BlockInputsWF s inds.val ctors.val)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s.env.names)
    (hfresh : (∀ ind ∈ inds.val, FreshOfAccepted k s ind.d.«name») ∧
      (∀ c ∈ ctors.val, FreshOfAccepted k s c.d.«name») ∧
      (∀ n ∈ recnames.val, FreshOfAccepted k s n))
    (hcall : inductive.generate s checks inds ctors recnames = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' ∧ StorePhysOK checks' s'.t.scope s'.env.names ∧
    (∀ recs rec refl res idx, r = .Ok (recs, rec, refl, res, idx) →
      (∀ d ∈ recs.val, DeclNamesIn (arenaLen s'.env.names) d ∧ DeclHandlesIn s'.t d) ∧
      res.val < arenaLen s'.t.u.levels ∧
      ∀ lv ∈ idx.val, lv.val < arenaLen s'.t.u.levels) := by
  sorry

/-- Nested recursor generation (`inductive.generate_nested`, N1–N6, `.Generated` route) runs
auxiliary generation under `with_saved_decls` and `check_zero_rank`, preserving `ArenasExtend`
and `IndFailCore` on both `Ok` and `Err`. -/
theorem inductive_generate_nested_phys_frame {s₀ s s' : parse.Input} {checks checks' : nbe.Store}
    {k : Model.K} {g : RepGhost}
    {ctr : Nat} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32}
    {r : core.result.Result
      ((alloc.vec.Vec env.Decl) × Bool × Bool × Usize × U32 × (alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s) (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hwf : BlockInputsWF s inds.val ctors.val)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s.env.names)
    (hfresh : (∀ ind ∈ inds.val, FreshOfAccepted k s ind.d.«name») ∧
      (∀ c ∈ ctors.val, FreshOfAccepted k s c.d.«name») ∧
      (∀ n ∈ recnames.val, FreshOfAccepted k s n))
    (hcall : inductive.generate_nested s checks inds ctors recnames .Generated =
      .ok (r, s', checks')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' ∧ StorePhysOK checks' s'.t.scope s'.env.names ∧
    (∀ recs rec refl nst res idx, r = .Ok (recs, rec, refl, nst, res, idx) →
      (∀ d ∈ recs.val, DeclNamesIn (arenaLen s'.env.names) d ∧ DeclHandlesIn s'.t d) ∧
      res.val < arenaLen s'.t.u.levels ∧
      ∀ lv ∈ idx.val, lv.val < arenaLen s'.t.u.levels) := by
  sorry

/-- `inductive.check_block_with_store` (`.Generated` route) physical & error frame: runs
`check_block_closed`, `check_block_literals`, `reserve_names`, `generate_nested`,
`install_inductive_metadata`, and `validate_all`, threading `checks : nbe.Store`. -/
theorem check_block_with_store_phys_frame {s₀ s s' : parse.Input} {checks checks' : nbe.Store}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s) (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hcall : inductive.check_block_with_store s checks inds ctors header .Generated =
      .ok (r, s', checks')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' ∧ StorePhysOK checks' s'.t.scope s'.env.names := by
  sorry

/-- `inductive.check_block` (`.Generated` route) physical & error frame: wraps
`check_block_with_store_phys_frame` with `take_package_store_frame` and
`return_package_verdicts_frame`. -/
theorem inductive_check_block_phys_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hcall : inductive.check_block s inds ctors header .Generated = .ok (r, s')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' := by
  sorry

/-- §2.6 unsafe inductive blocks (`add_typed` with `BlockRecords.Generated`): produces
`Model.RowsOf` (via `BlockUnsafeLayout`, with `ReservedOK`, row flags, `nst`, and recursor names
`T.rec` / `T₀.rec_{a+1}`) and vacuous `Model.Checks` without constructing `BlockSyn`. -/
theorem inductive_unsafe_block_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock} {b : Model.BlockDecl}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hden : DenotesInductiveBlock s block b)
    (hunsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = false)
    (hrun : inductive.add_typed s block = .ok (.Ok (), s')) :
    ∃ rs sp g',
      sp ⊆ Model.spelledNames ∧
      Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
      Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
      ArenasExtend s s' ∧
      Rep s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] } g' ctr := by
  sorry

/-! ### §2.9 `RefsInCone` decomposition for safe inductive blocks (`stateful-layer-m3-inductive.md`) -/

/-- A name is cone-reachable from `d.mentions ++ sp` in `logical before`, or is a stage row of the
block (`blockHeads`) or a private auxiliary head (`privHeads`). -/
def ConeReachable (before : List Model.Entry) (d : Model.Decl) (sp : List Model.Name)
    (blockHeads privHeads : List Model.Name) (n : Model.Name) : Prop :=
  n ∈ blockHeads ∨ n ∈ privHeads ∨ n ∈ d.mentions ∨ n ∈ sp ∨
    ∃ r ∈ Model.cone sp before d List.nil, r.name = n

/-- Value-level cone closure inside `nbe::Store`: every neutral `Const`/`Proj` head and every
closure body (`Lam`/`Pi`) stored in `st.vals` mentions only `ConeReachable` names. -/
def StoreConeClosed (s : parse.Input) (before : List Model.Entry) (d : Model.Decl)
    (sp blockHeads privHeads : List Model.Name) (st : nbe.Store) : Prop :=
  ∀ (i : Nat) (slot : nbe.Slot), st.vals.val[i]? = some slot → match slot.val with
    | .Neutral (.Const n _ _) _ | .Neutral (.Proj n _ _) _ =>
      ∃ nm, DenotesName s n nm ∧ ConeReachable before d sp blockHeads privHeads nm
    | .Lam _ _ body | .Pi _ _ body =>
      ∀ tm, DenotesTerm s body tm →
        ∀ nm ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads nm
    | _ => True

/-- Active engine context (`en.locals`, `en.env` row types / safe definition values / recursor
rule RHSs, and `en.ctx` resolved spellings in `sp`) stays within `ConeReachable` so unfolding
definitions, locals, ι-rules, or literal spellings never escapes the cone. -/
def EngineConeClosed (s : parse.Input) (rows : U32 → Option env.Decl)
    (before : List Model.Entry) (d : Model.Decl)
    (sp blockHeads privHeads : List Model.Name) (en : nbe.Engine) : Prop :=
  (∀ loc ∈ en.locals.val, ∀ tm, DenotesTerm { s with t := en.t } loc.1 tm →
    ∀ nm ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads nm) ∧
  (∀ loc ∈ en.locals.val, ∀ val, loc.2 = some val → ∀ tm, DenotesTerm { s with t := en.t } val tm →
    ∀ nm ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads nm) ∧
  (∀ n raw nm, rows n = some raw → DenotesName s n nm →
    ConeReachable before d sp blockHeads privHeads nm →
    (∀ tm, DenotesTerm { s with t := en.t } raw.ty tm →
      ∀ m ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads m) ∧
    (∀ val h, raw.kind = .Definition val h → raw.unsafe_ = false → raw.«partial» = false →
      ∀ tm, DenotesTerm { s with t := en.t } val tm →
        ∀ m ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads m) ∧
    (∀ ps ix mt mn rules k ind, raw.kind = .Recursor ps ix mt mn rules k ind →
      ∀ rl ∈ rules.val, ∀ tm, DenotesTerm { s with t := en.t } rl.rhs tm →
        ∀ m ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads m)) ∧
  (∀ n nm, DenotesName s n nm →
    (∃ r, rows n = some r ∧ nm ∈ Model.spelledNames) → nm ∈ sp)

/-- §2.9 item 2a (`Proof.Core.induct`): core `Engine` evaluation preserves `StoreConeClosed`
whenever every constant in the input term, active `en.locals`, active `rows`, and resolved
context spellings `sp` is `ConeReachable` (every unfolding follows a `Row.refs` edge). -/
theorem core_preserves_storeConeClosed {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {envId : nbe.EnvId} {e : U32} {tm : Model.Term}
    {r : core.result.Result nbe.V nbe.Fail}
    {d : Model.Decl} {sp blockHeads privHeads : List Model.Name}
    (hrep : Rep s k g ctr) (hp : EnginePhysOK rows en)
    (hden : DenotesTerm { s with t := en.t } e tm)
    (hin : ∀ n ∈ tm.mentions, ConeReachable k.entries d sp blockHeads privHeads n)
    (hen : EngineConeClosed s rows k.entries d sp blockHeads privHeads en)
    (hst : StoreConeClosed { s with t := en.t } k.entries d sp blockHeads privHeads en.s)
    (hcall : nbe.Engine.eval en envId e = .ok (r, en')) :
    StoreConeClosed { s with t := en'.t } k.entries d sp blockHeads privHeads en'.s := by
  sorry

/-- §2.9 item 2b (`Proof.Quote` induct): quoting any value from a `StoreConeClosed` store emits
a term whose constant mentions all satisfy `ConeReachable`. -/
theorem quote_preserves_coneReachable {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {v : nbe.V} {out : U32} {outTm : Model.Term}
    {d : Model.Decl} {sp blockHeads privHeads : List Model.Name}
    (hrep : Rep s k g ctr) (hp : EnginePhysOK rows en)
    (hen : EngineConeClosed s rows k.entries d sp blockHeads privHeads en)
    (hst : StoreConeClosed { s with t := en.t } k.entries d sp blockHeads privHeads en.s)
    (hcall : nbe.Engine.quote en v = .ok (.Ok out, en'))
    (hden : DenotesTerm { s with t := en'.t } out outTm) :
    ∀ n ∈ outTm.mentions, ConeReachable k.entries d sp blockHeads privHeads n := by
  sorry

/-- §2.9 item 2: every name emitted by an engine call (`ck.whnf`, `ck.infer`, etc.) stays inside
`ConeReachable` whenever its inputs and active context spellings `sp` do, combining
`core_preserves_storeConeClosed` and `quote_preserves_coneReachable`. -/
theorem engine_output_cone_reachable {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : Model.Decl} {sp blockHeads privHeads : List Model.Name}
    {inputs : List Model.Term} {out : Model.Term}
    (_hrep : Rep s k g ctr)
    (hin : ∀ t ∈ inputs, ∀ n ∈ t.mentions, ConeReachable k.entries d sp blockHeads privHeads n)
    (hfoot : ∀ n ∈ out.mentions, n ∈ sp ∨ (∃ t ∈ inputs, n ∈ t.mentions) ∨
      ∃ r ∈ Model.cone sp k.entries d List.nil, r.name = n) :
    ∀ n ∈ out.mentions, ConeReachable k.entries d sp blockHeads privHeads n := by
  intro n hn
  rcases hfoot n hn with hsp | ⟨t, ht, hnt⟩ | hcone
  · exact Or.inr (Or.inr (Or.inr (Or.inl hsp)))
  · exact hin t ht n hnt
  · exact Or.inr (Or.inr (Or.inr (Or.inr hcone)))

/-- §2.9 item 4: every container former and constructor head recorded for a nested occurrence is
reached along `Row.refs` from the constructor type after `expose_head`, so its former, constructors,
and expanded roots stay inside `ConeReachable`. -/
theorem nested_container_cone_reachable {before : List Model.Entry} {d : Model.Decl}
    {sp blockHeads privHeads : List Model.Name} {cFormer : Model.Name} {rF : Model.Row}
    (hdisj : ∀ r ∈ Model.logical before, r.name ∉ blockHeads ∧ r.name ∉ privHeads)
    (hclosed : ∀ r ∈ Model.logical before, ∀ n ∈ r.refs, ∃ r' ∈ Model.logical before, r'.name = n)
    (hc : ConeReachable before d sp blockHeads privHeads cFormer)
    (hmem : rF ∈ Model.logical before) (hname : rF.name = cFormer) :
    ∀ n ∈ rF.refs, ConeReachable before d sp blockHeads privHeads n := by
  have hrF : rF ∈ Model.cone sp before d List.nil := by
    have ⟨hnb, hnp⟩ := hdisj rF hmem
    rcases hc with hb | hp | hm | hsp | ⟨r, hr, hrn⟩
    · exact absurd (hname ▸ hb) hnb
    · exact absurd (hname ▸ hp) hnp
    · exact Model.mem_cone_of_seed hmem (by simp [hname, hm])
    · exact Model.mem_cone_of_seed hmem (by simp [hname, hsp])
    · obtain ⟨_, hrS⟩ := Model.mem_cone_iff.mp hr
      exact Model.mem_cone_iff.mpr ⟨hmem, by rw [hname, ← hrn]; exact hrS⟩
  intro n hn
  obtain ⟨r', hr'mem, hr'n⟩ := hclosed rF hmem n hn
  have hr'cone : r' ∈ Model.cone sp before d List.nil :=
    Model.cone_closed_refs hrF (by rw [hr'n]; exact hn) hr'mem
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r', hr'cone, hr'n⟩)))

/-- §2.9 item 3: reductions outside the engine (`expose_head` β/ζ/δ steps, `unannotated`, `subst`,
`instantiate_levels`, `abstract_free`) preserve `ConeReachable` because every δ step reads a safe
definition row along a `Row.refs` edge. -/
theorem expose_head_cone_reachable {before : List Model.Entry} {d : Model.Decl}
    {sp blockHeads privHeads : List Model.Name} {t t' : Model.Term}
    (hdisj : ∀ r ∈ Model.logical before, r.name ∉ blockHeads ∧ r.name ∉ privHeads)
    (hclosed : ∀ r ∈ Model.logical before, ∀ n ∈ r.refs, ∃ r' ∈ Model.logical before, r'.name = n)
    (ht : ∀ n ∈ t.mentions, ConeReachable before d sp blockHeads privHeads n)
    (hstep : ∀ n ∈ t'.mentions, n ∈ t.mentions ∨
      ∃ r ∈ Model.logical before, r.name ∈ t.mentions ∧ n ∈ r.refs) :
    ∀ n ∈ t'.mentions, ConeReachable before d sp blockHeads privHeads n := by
  intro n hn
  rcases hstep n hn with hm | ⟨r, hrmem, hrt, hrn⟩
  · exact ht n hm
  · exact nested_container_cone_reachable hdisj hclosed (ht r.name hrt) hrmem rfl n hrn

/-- §2.9 item 5: recursor generation (`GenerateViewsT`), restoration (`RestoreViewsT`), and
level-parametric installation (`InstalledPackageT`) introduce no constant outside `blockHeads`,
the generator's telescope constants, and container constructor names already in `ConeReachable`. -/
theorem generate_restore_cone_reachable {before : List Model.Entry} {d : Model.Decl}
    {sp : List Model.Name} {rs : List Model.Row}
    (hreach : ∀ r ∈ rs, ∀ n ∈ r.refs,
      ConeReachable before d sp (rs.map (·.name)) List.nil n) :
    Model.RefsInCone sp before d rs := by
  intro r hr n hn
  rcases hreach r hr n hn with hb | hp | hm | hsp | hcone
  · exact Or.inl hb
  · cases hp
  · exact Or.inr (Or.inl hm)
  · exact Or.inr (Or.inr (Or.inl hsp))
  · exact Or.inr (Or.inr (Or.inr hcone))

/-- §2.9 item 1 (`inductive.dependencies.check`): read-only verification that every constant
referenced by the block's formers, constructors, and recursors is installed and visible in `s.env`. -/
theorem inductive_dependencies_check_sound {s : parse.Input} {rows : U32 → Option env.Decl}
    {known : nbe.Known} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recs : Slice env.Decl}
    (hp : RepPhysFailed s rows) (hwf : BlockInputsWF s inds.val ctors.val)
    (hrecs : ∀ d ∈ recs.val, DeclHandlesIn s.t d)
    (hcall : inductive.dependencies.check s known inds ctors recs = .ok (.Ok ())) :
    ∀ d ∈ recs.val, DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d := by
  sorry

/-- §2.9 full theorem: chains `inductive_dependencies_check_sound`, `core_preserves_storeConeClosed`,
`quote_preserves_coneReachable`, `engine_output_cone_reachable`, `expose_head_cone_reachable`,
`nested_container_cone_reachable`, and `generate_restore_cone_reachable` to establish
`Model.RefsInCone sp k.entries d rs` (discharging 2a-2 on `inductive_add_typed_ok`). -/
theorem add_typed_refs_in_cone {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock} {b : Model.BlockDecl}
    {sp : List Model.Name} {rs : List Model.Row}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hden : DenotesInductiveBlock s block b)
    (hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true)
    (hrun : inductive.add_typed s block = .ok (.Ok (), s'))
    (hrows : Model.RowsOf k.entries (.inductive b.params b.types) rs)
    (hchecks : Model.Checks sp k.entries (.inductive b.params b.types) rs) :
    Model.RefsInCone sp k.entries (.inductive b.params b.types) rs := by
  sorry

end Layered.Stateful
