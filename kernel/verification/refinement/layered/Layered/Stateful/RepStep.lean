import Layered.Stateful.Query
import Layered.Check.WorkerCalls
import Layered.Check.BuiltinsValidateFrame
import Layered.Check.InstallFrame
import Layered.Check.RawReaders
import Layered.Check.ValidateAllLits
import Layered.Session.InstallFrames
import Layered.Session.TermsGrow
import Layered.Session.Transactions

/-!
# Input-field preservation (`RepStep`), declaration-pass frames, and `Input::new` fresh invariants

Provides three shared building blocks for `Marks`, `Declare`, `Inductive`, and `Module`:
1. `RepFieldsEq` / `RepStep`: exact preservation of every `parse.Input` field read by `Rep` and
   `IndFailCore` (everything except `count`, `checkers`, `import_hints`, `stream_memo`,
   `large_checking_release`, `dep_todo`, and the six universe-scope memo fields), plus
   `LiteralAdmission` monotonicity for `string_package`, with sorry-free transport theorems
   `Rep.of_repStep` and `RepPhysFailed.of_repFields`;
2. Per-pass frames for `string_literal_support`, `check_uninterpreted_expr`,
   `check_universe_scope`, `check_dependencies`, and `parse.validate_signature`;
3. `Input::new` / `Input::new_root` fresh physical facts (`Unleased`, `compact_name_intern = none`,
   `written = none`, `hints.packed = none`, `base_len = 0#usize`, `root`, `root_view`), closing
   the missing base invariants for `Marks.rep_init` and `Module.new_root_sim`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim

namespace Layered.Stateful

/-! ### 1. `RepFieldsEq` and `RepStep` -/

/-- Exact equality of every `parse.Input` field read by `Rep` / `RepFailed` (outside
`string_package`, which is tracked via `LiteralAdmission` in `RepStep`). Leaves the seven
universe-scope/stream memo caches (`level_param_ids`, `level_masks`, `param_mask_table`,
`param_mask_ids`, `expr_param_ok`, `param_todo`, `stream_memo`) as well as `count`, `checkers`,
`import_hints`, `large_checking_release`, `dep_todo`, and `root_view` unconstrained. -/
structure RepFieldsEq (s s' : parse.Input) : Prop where
  t : s'.t = s.t
  env : s'.env = s.env
  names : s'.names = s.names
  levels : s'.levels = s.levels
  exprs : s'.exprs = s.exprs
  threads : s'.threads = s.threads
  jobs : s'.jobs = s.jobs
  recording_deps : s'.recording_deps = s.recording_deps
  stores : s'.stores = s.stores
  package_verdicts : s'.package_verdicts = s.package_verdicts
  base_verdicts : s'.base_verdicts = s.base_verdicts
  context : s'.context = s.context
  generations : s'.generations = s.generations
  dependencies : s'.dependencies = s.dependencies
  transaction : s'.transaction = s.transaction
  dependency_undo : s'.dependency_undo = s.dependency_undo
  transaction_failed : s'.transaction_failed = s.transaction_failed
  clique : s'.clique = s.clique
  views : s'.views = s.views
  fingerprints : s'.fingerprints = s.fingerprints
  root : s'.root = s.root

theorem RepFieldsEq.refl (s : parse.Input) : RepFieldsEq s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

theorem RepFieldsEq.trans {a b c : parse.Input} (h₁ : RepFieldsEq a b) (h₂ : RepFieldsEq b c) :
    RepFieldsEq a c :=
  ⟨h₂.t.trans h₁.t, h₂.env.trans h₁.env, h₂.names.trans h₁.names, h₂.levels.trans h₁.levels,
    h₂.exprs.trans h₁.exprs, h₂.threads.trans h₁.threads, h₂.jobs.trans h₁.jobs,
    h₂.recording_deps.trans h₁.recording_deps, h₂.stores.trans h₁.stores,
    h₂.package_verdicts.trans h₁.package_verdicts, h₂.base_verdicts.trans h₁.base_verdicts,
    h₂.context.trans h₁.context, h₂.generations.trans h₁.generations,
    h₂.dependencies.trans h₁.dependencies, h₂.transaction.trans h₁.transaction,
    h₂.dependency_undo.trans h₁.dependency_undo, h₂.transaction_failed.trans h₁.transaction_failed,
    h₂.clique.trans h₁.clique, h₂.views.trans h₁.views, h₂.fingerprints.trans h₁.fingerprints,
    h₂.root.trans h₁.root⟩

theorem RepFieldsEq.of_restoreUniverseScopeCaches {s s' : parse.Input}
    (h : restoreUniverseScopeCaches s s' = s) : RepFieldsEq s s' :=
  ⟨by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl,
    by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl,
    by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl,
    by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl,
    by rw [← h]; rfl⟩

theorem RepFieldsEq.of_count {s : parse.Input} (c : Usize) :
    RepFieldsEq s { s with count := c } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

/-- Full `Rep`-preserving step between two `parse.Input` states: all 21 `RepFieldsEq` fields are
unchanged and `LiteralAdmission` transfers (handling `string_package` turning `true` after
`string_literal_support` certifies the canonical `String` package). -/
structure RepStep (s s' : parse.Input) : Prop where
  fields : RepFieldsEq s s'
  lit : s.recording_deps = false → LiteralAdmission s → LiteralAdmission s'

theorem RepStep.refl (s : parse.Input) : RepStep s s :=
  ⟨RepFieldsEq.refl s, fun _ h => h⟩

theorem RepStep.trans {a b c : parse.Input} (h₁ : RepStep a b) (h₂ : RepStep b c) :
    RepStep a c :=
  ⟨h₁.fields.trans h₂.fields, fun hr h => h₂.lit (h₁.fields.recording_deps.trans hr) (h₁.lit hr h)⟩

theorem RepStep.of_fields_string {s s' : parse.Input} (hf : RepFieldsEq s s')
    (hsp : s'.string_package = s.string_package) : RepStep s s' := by
  refine ⟨hf, fun hr h => ?_⟩
  have hrec' : s'.recording_deps = false := hf.recording_deps.trans hr
  refine ⟨fun hs => ?_, fun root nm hdep hlit => ?_⟩
  · rw [hf.env]; exact h.cached (hsp.symm.trans hs)
  · rw [hf.env]
    apply h.memo root nm
    · simpa only [DepMarked, hr, hrec', Bool.false_eq_true, ↓reduceIte, hf.dependencies] using hdep
    · simpa only [hf.t] using hlit

theorem RepStep.of_restoreUniverseScopeCaches {s s' : parse.Input}
    (h : restoreUniverseScopeCaches s s' = s) : RepStep s s' :=
  RepStep.of_fields_string (RepFieldsEq.of_restoreUniverseScopeCaches h) (by rw [← h]; rfl)

theorem RepStep.of_count {s : parse.Input} (c : Usize) :
    RepStep s { s with count := c } :=
  RepStep.of_fields_string (RepFieldsEq.of_count c) rfl

/-! ### Transport of every `Rep` and `RepFailed` component along `RepFieldsEq` / `RepStep` -/

theorem RepPhysFailed.of_repFields {s s' : parse.Input} {rows : U32 → Option env.Decl}
    (h : RepPhysFailed s rows) (hf : RepFieldsEq s s') : RepPhysFailed s' rows := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.quotValid, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf.env]; exact h.envRows
  · rw [hf.env]; exact h.keys
  · rw [hf.t]; exact h.terms
  · rw [hf.t, hf.env]; exact h.termNames
  · rw [hf.env]; exact h.envNames
  · rw [hf.t]; exact h.envHandles
  · have hu := h.unpacked
    unfold InputUnpacked at hu ⊢
    rw [hf.t, hf.env]; exact hu
  · rw [hf.t]; exact h.freshBase
  · rw [hf.env]; exact h.compactNone
  · have hu := h.unleased
    unfold Unleased at hu ⊢
    rw [hf.t, hf.env]; exact hu
  · rw [hf.dependencies]; exact h.depsTail

theorem RepPhys.of_repFields {s s' : parse.Input} {rows : U32 → Option env.Decl}
    (h : RepPhys s rows) (hf : RepFieldsEq s s') : RepPhys s' rows :=
  ⟨h.core.of_repFields hf, by rw [hf.env]; exact h.partialShape, by rw [hf.t, hf.env]; exact h.live⟩

theorem ArenasExtend.of_repFields {s s' : parse.Input} (hf : RepFieldsEq s s') :
    ArenasExtend s s' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf.t]; exact Layered.Check.TermsPrefix.refl _
  · rw [hf.env]; exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  · rw [hf.t]; exact TermArenasExtend.refl _
  · rw [hf.t]; exact fun _ _ h => h
  · rw [hf.env]; exact fun _ _ h => h
  · rw [hf.env]; exact fun _ _ h => h

theorem RepRows.of_repFields {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    (h : RepRows s k g) (hf : RepFieldsEq s s') : RepRows s' k g :=
  h.of_arenasExtend (ArenasExtend.of_repFields hf) (by rw [hf.env]; exact h.envRows)

theorem RepRowsForward.of_repFields {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    (h : RepRowsForward s k g) (hf : RepFieldsEq s s') : RepRowsForward s' k g := by
  intro r hr
  obtain ⟨hd, raw, hrow, hden⟩ := h r hr
  exact ⟨hd, raw, hrow, DenotesRow.mono (ArenasExtend.of_repFields hf) hden⟩

theorem RepMarks.of_repFields {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : RepMarks s k g ctr) (hf : RepFieldsEq s s') : RepMarks s' k g ctr := by
  refine ⟨h.mark, h.views.congr hf.views hf.root, ?_, ?_, h.parents, h.owners, ?_, ?_, ?_, ?_, ?_,
    h.depUndoDesc, h.outermostUndo, ?_, h.model⟩
  · rw [hf.names, hf.levels, hf.exprs]; exact h.readers
  · rw [hf.transaction]; exact h.transaction
  · rw [hf.env]; exact h.journaled
  · rw [hf.t]; exact h.chain
  · rw [hf.env]; exact h.nameChain
  · intro m hm
    have hd := h.depUndo m hm
    unfold DepUndoAt at hd ⊢
    rw [hf.dependency_undo, hf.dependencies]; exact hd
  · intro hm; rw [hf.dependency_undo]; exact h.outermost hm
  · intro m hm
    rw [hf.base_verdicts, hf.root, hf.threads]; exact h.constant m hm

private theorem spelling_eq_of_repFields {s s' : parse.Input} (hf : RepFieldsEq s s')
    (text : Str) :
    parse.views.Input.spelling s' text = parse.views.Input.spelling s text := by
  unfold parse.views.Input.spelling parse.views.Input.visible_constant
  rw [hf.env, hf.views]

private theorem poolEligible_iff_of_repFields {s s' : parse.Input} (hf : RepFieldsEq s s')
    {reader : env.Environment} {ctx : synthetic.Context} :
    PoolEligible s' reader ctx ↔ PoolEligible s reader ctx := by
  constructor
  · intro hp
    cases hp with
    | captured => rw [hf.env, hf.context]; exact .captured
    | queued hj => rw [hf.env]; exact .queued (hf.jobs ▸ hj)
  · intro hp
    cases hp with
    | captured => rw [← hf.env, ← hf.context]; exact .captured
    | queued hj => rw [← hf.env]; exact .queued (hf.jobs.symm ▸ hj)

private theorem storePoolEntryOK_of_repFields {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {st : nbe.Store} (hf : RepFieldsEq s s') (h : StorePoolEntryOK s rows st) :
    StorePoolEntryOK s' rows st := by
  rcases h with ⟨hgen, hold, hinv⟩ | ⟨tag, hgen, hlive, hle, hold, hdom, hall⟩
  · exact .inl ⟨hgen, by rw [hf.t, hf.env]; exact hold, hinv⟩
  · refine .inr ⟨tag, hgen, hlive, by rw [hf.generations]; exact hle,
      by rw [hf.t, hf.env]; exact hold, by rw [hf.env]; exact hdom, ?_⟩
    intro reader ctx helig htag
    obtain ⟨rfl, jobRows, G, hreq, hkn, henv, hsi, hloc⟩ :=
      hall reader ctx ((poolEligible_iff_of_repFields hf).mp helig) htag
    exact ⟨rfl, jobRows, G, fun hr => hreq (hr.trans hf.env), hkn,
      by rw [hf.t]; exact henv, by rw [hf.t]; exact hsi, hloc⟩

theorem RepCachesFailed.of_repFields {s s' : parse.Input}
    (h : RepCachesFailed s) (hf : RepFieldsEq s s') : RepCachesFailed s' :=
  ⟨by rw [hf.t, hf.env, hf.base_verdicts]; exact h.baseHolder,
    by rw [hf.recording_deps, hf.env]; exact h.constant⟩

theorem RepCaches.of_repStep {s s' : parse.Input} {g : RepGhost}
    (h : RepCaches s g) (hs : RepStep s s') : RepCaches s' g := by
  have hf := hs.fields
  have hr : s.recording_deps = false := h.constant.1
  have hr' : s'.recording_deps = false := hf.recording_deps.trans hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hs.lit hr h.literals, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h.cached
    refine ⟨by rw [hf.env, hf.context]; exact h1, by rw [hf.context]; exact h2,
      by rw [hf.context, hf.generations]; exact h3, ?_⟩
    intro text htext o hsp
    rw [spelling_eq_of_repFields hf] at hsp
    rw [hf.env, hf.context]
    exact h4 text htext o hsp
  · rw [hf.t, hf.env, hf.package_verdicts]; exact h.packageHolder
  · rw [hf.t, hf.env, hf.base_verdicts]; exact h.baseHolder
  · intro st hst
    rw [hf.stores] at hst
    exact storePoolEntryOK_of_repFields hf (h.pool st hst)
  · intro st hst
    rw [hf.stores] at hst
    rw [hf.t, hf.env]
    exact h.poolPhys st hst
  · obtain ⟨⟨⟨hn, hl, he⟩, -, hdep⟩, hcl⟩ := h.entry
    refine ⟨⟨⟨?_, ?_, ?_⟩, hr', ?_⟩, by rw [hf.clique]; exact hcl⟩
    · rw [hf.env, hf.names]; exact hn
    · rw [hf.t, hf.levels]; exact hl
    · rw [hf.t, hf.exprs]; exact he
    · unfold DepClosed at hdep ⊢
      simp only [hr, hr', Bool.false_eq_true, ↓reduceIte] at hdep ⊢
      rw [hf.t, hf.dependencies]
      have hdecl : ∀ nm, Declared s' nm ↔ Declared s nm := by
        intro nm
        unfold Declared parse.views.Input.get_dependency parse.views.Input.check_dependency_visibility
        rw [hf.env, hf.views]
      refine ⟨fun u x hm hcell => ?_, hdep.present, hdep.tail⟩
      rcases hdep.closed u x hm hcell with hmem | ⟨hcs, hch⟩
      · exact .inl hmem
      · exact .inr ⟨fun n hn => (hdecl n).mpr (hcs n hn), hch⟩
  · have hagree : FingerprintsAgree s s' :=
      ⟨fun _ _ h => hf.t ▸ h, fun _ _ h => hf.t ▸ h, fun _ _ h => hf.env ▸ h,
       fun n d h => by
         unfold parse.views.Input.declaration_identity at h ⊢
         rw [hf.views, hf.env]; exact h⟩
    rw [hf.fingerprints]
    exact h.fingerprints.mono hagree
  · rw [hf.recording_deps, hf.env]; exact h.constant

theorem RepJobs.of_repFields {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    (h : RepJobs s k g) (hf : RepFieldsEq s s') : RepJobs s' k g := by
  refine ⟨fun job hj => ?_, ?_⟩
  · rw [hf.jobs] at hj
    have hjo := h.jobs job hj
    exact ⟨hjo.row, hjo.safe, hjo.params,
      ⟨hjo.dead.1, by rw [hf.generations]; exact hjo.dead.2⟩,
      by rw [hf.env]; exact hjo.known,
      by rw [hf.t, hf.env]; exact hjo.env,
      ⟨by rw [hf.t]; exact hjo.closed.1, fun e he => by rw [hf.t]; exact hjo.closed.2 e he⟩⟩
  · obtain ⟨hlen, hmap⟩ := h.model
    have hext := ArenasExtend.of_repFields hf
    refine ⟨by rw [hf.jobs]; exact hlen, fun i hi => ?_⟩
    have hi' : i < s.jobs.val.length := by rw [← hf.jobs]; exact hi
    obtain ⟨e, he, hchk, ⟨r, her, hgr, hdr⟩, hbm, hment, hres, hsp⟩ := hmap i hi'
    refine ⟨e, he, hchk, ⟨r, her, ?_, ?_⟩, ?_, hment, ?_, ?_⟩
    · simpa only [hf.jobs] using hgr
    · simpa only [hf.jobs] using DenotesRow.mono hext hdr
    · have hbm' : JobBodyMatches s' (s.jobs.val[i]'hi') e.decl := by
        cases hdec : e.decl with
        | «axiom» sig u =>
          rw [hdec] at hbm
          cases u <;> simp only [JobBodyMatches] at hbm ⊢ <;> exact hbm
        | definition sig v h sf =>
          rw [hdec] at hbm
          cases sf <;> simp only [JobBodyMatches] at hbm ⊢
          obtain ⟨vh, h1, h2, h3⟩ := hbm
          exact ⟨vh, h1, DenotesTerm.mono hext h2, h3⟩
        | «theorem» sig v =>
          rw [hdec] at hbm
          obtain ⟨vh, h1, h2, h3⟩ := hbm
          exact ⟨vh, h1, DenotesTerm.mono hext h2, h3⟩
        | «opaque» sig v u =>
          rw [hdec] at hbm
          cases u <;> simp only [JobBodyMatches] at hbm ⊢
          obtain ⟨vh, h1, h2, h3⟩ := hbm
          exact ⟨vh, h1, DenotesTerm.mono hext h2, h3⟩
        | «inductive» _ _ => rw [hdec] at hbm; exact hbm
        | quotient _ _ => rw [hdec] at hbm; exact hbm
        | mutualDefs _ _ => rw [hdec] at hbm; exact hbm
      simpa only [hf.jobs] using hbm'
    · intro text htext h0
      have hres' := hres text htext h0
      simp only [hf.env, hf.jobs] at hres' ⊢
      refine hres'.trans ⟨?_, ?_⟩
      · rintro ⟨nm, hdn, hcell, hmem⟩
        exact ⟨nm, DenotesName.mono hext hdn, hcell, hmem⟩
      · rintro ⟨nm, hdn, hcell, hmem⟩
        exact ⟨nm, by unfold DenotesName at hdn ⊢; rwa [hf.env] at hdn, hcell, hmem⟩
    · intro nm
      have hsp' := hsp nm
      simp only [hf.env, hf.jobs] at hsp' ⊢
      refine hsp'.trans ⟨?_, ?_⟩
      · rintro ⟨text, h0, ht, hr, hdn⟩
        exact ⟨text, h0, ht, hr, DenotesName.mono hext hdn⟩
      · rintro ⟨text, h0, ht, hr, hdn⟩
        exact ⟨text, h0, ht, hr, by unfold DenotesName at hdn ⊢; rwa [hf.env] at hdn⟩

theorem Rep.of_repStep {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : Rep s k g ctr) (hs : RepStep s s') : Rep s' k g ctr := by
  obtain ⟨htf, hkf, hphys, hrows, hmarks, hcaches, hjobs⟩ := h
  exact ⟨hs.fields.transaction_failed.trans htf, hkf, hphys.of_repFields hs.fields,
    RepRows.of_repFields hrows hs.fields, hmarks.of_repFields hs.fields, hcaches.of_repStep hs,
    hjobs.of_repFields hs.fields⟩

/-! ### 2. Per-pass frames for `Declare` -/

/-- `string_literal_support` preserves all 21 `RepFieldsEq` fields and transfers `LiteralAdmission`
(certifying `Spelled` on every `strLitNames` entry when flipping `string_package` to `true`). -/
theorem string_literal_support_repStep {s s' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hnt : NameTablesOK s.env)
    (hcall : parse.Input.string_literal_support s = .ok (r, s')) :
    RepStep s s' := by
  have hcall' := hcall
  unfold parse.Input.string_literal_support at hcall
  unwind hcall
  all_goals
    cases Result.ok_injective hcall
    first
    | exact RepStep.refl s
    | (refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl⟩, fun hr hlit => ?_⟩
       refine ⟨fun _ => string_support_spelled (input := s) hnt hlit.cached hcall', fun root nm hdep hlt => ?_⟩
       exact hlit.memo root nm
         (by simpa only [DepMarked, hr, Bool.false_eq_true, ↓reduceIte] using hdep) hlt)

private theorem check_uninterpreted_expr_loop0_repStep (params : Slice U32)
    (scope : Slice (U32 × Usize)) (root : U32) (rejects_unsafe : Bool) (m : scope_backend.Meta) :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (res : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      NameTablesOK self.env →
      parse.Input.check_uninterpreted_expr_loop0 params scope todo self root rejects_unsafe m seen = .ok res →
      RepStep self (litOut res) := by
  partial_induct parse.Input.check_uninterpreted_expr_loop0
  intro loop ih todo self seen res hnt h
  unwind h using [check_uninterpreted_expr_loop0_loop0_eq']
  all_goals first
    | (cases Result.ok_injective h
       first
       | exact string_literal_support_repStep hnt ‹_›
       | (clear_steps; simp_all only [litOut, ueOut]; exact RepStep.refl _))
    | exact ih _ _ _ _ hnt h
    | (have hs := string_literal_support_repStep hnt ‹_›
       exact hs.trans (ih _ _ _ _ (by rw [hs.fields.env]; exact hnt) h))
    | (have hEq := ‹ueOut _ = self›
       simp only [ueOut] at hEq
       have h1 := ih _ _ _ _ (by rw [hEq]; exact hnt) h
       rwa [hEq] at h1)

/-- `check_uninterpreted_expr` is a `RepStep` on every verdict (`Ok` and `Err`). -/
theorem check_uninterpreted_expr_repStep {s s' : parse.Input}
    {root : U32} {params : Slice U32} {scope : Slice (U32 × Usize)} {rejects_unsafe : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hnt : NameTablesOK s.env)
    (hcall : parse.Input.check_uninterpreted_expr s root params scope rejects_unsafe = .ok (r, s')) :
    RepStep s s' := by
  unfold parse.Input.check_uninterpreted_expr at hcall
  unwind hcall
  all_goals first
    | (cases Result.ok_injective hcall; exact RepStep.refl _)
    | (cases Result.ok_injective hcall
       exact check_uninterpreted_expr_loop0_repStep params scope root rejects_unsafe _ _ _ _ _ hnt ‹_›)

/-- `check_universe_scope` is a `RepStep` on every verdict (`Ok` and `Err`): the fast path only
writes the seven universe-scope memo caches (`params_within_fast_frame`), and the slow diagnostic
path calls `check_uninterpreted_expr` (`check_uninterpreted_expr_repStep`). -/
theorem check_universe_scope_repStep {s s' : parse.Input}
    {root nm : U32} {params : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hnt : NameTablesOK s.env)
    (hcall : parse.Input.check_universe_scope s root params nm = .ok (r, s')) :
    RepStep s s' := by
  unfold parse.Input.check_universe_scope at hcall
  unwind hcall
  all_goals first
    | (simp at hcall; done)
    | (cases Result.ok_injective hcall; exact RepStep.refl _)
    | (cases Result.ok_injective hcall
       exact RepStep.of_restoreUniverseScopeCaches (params_within_fast_frame ‹_›))
    | (cases Result.ok_injective hcall
       have h1 := RepStep.of_restoreUniverseScopeCaches (params_within_fast_frame ‹_›)
       have h2 := check_uninterpreted_expr_repStep (by rw [h1.fields.env]; exact hnt) ‹_›
       exact h1.trans h2)

private theorem string_literal_support_fields {s s' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support s = .ok (r, s')) : RepFieldsEq s s' := by
  unfold parse.Input.string_literal_support at h
  unwind h
  all_goals
    cases Result.ok_injective h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩

private structure DependencyFields (s s' : parse.Input) : Prop where
  fields : ∀ deps undo, RepFieldsEq { s with dependencies := deps, dependency_undo := undo }
    { s' with dependencies := deps, dependency_undo := undo }
  tail : MemoTailClear s.dependencies → MemoTailClear s'.dependencies
  undo : s.transaction = none → s'.dependency_undo = s.dependency_undo

private theorem DependencyFields.of_fields {s s' : parse.Input} (h : RepFieldsEq s s') :
    DependencyFields s s' :=
  ⟨fun _ _ => ⟨h.t, h.env, h.names, h.levels, h.exprs, h.threads, h.jobs, h.recording_deps,
    h.stores, h.package_verdicts, h.base_verdicts, h.context, h.generations, rfl, h.transaction,
    rfl, h.transaction_failed, h.clique, h.views, h.fingerprints, h.root⟩,
    fun ht => h.dependencies.symm ▸ ht, fun _ => h.dependency_undo⟩

private theorem DependencyFields.trans {s m s' : parse.Input}
    (h₁ : DependencyFields s m) (h₂ : DependencyFields m s') : DependencyFields s s' :=
  ⟨fun deps undo => (h₁.fields deps undo).trans (h₂.fields deps undo), h₂.tail ∘ h₁.tail,
    fun ht => (h₂.undo ((h₁.fields _ _).transaction.trans ht)).trans (h₁.undo ht)⟩

private theorem DependencyFields.update (s : parse.Input) (deps : node_memo.NodeMemo Bool)
    (undo : alloc.vec.Vec Usize) (todo : alloc.vec.Vec U32)
    (htail : MemoTailClear s.dependencies → MemoTailClear deps)
    (hundo : s.transaction = none → undo = s.dependency_undo) :
    DependencyFields s { s with dependencies := deps, dependency_undo := undo, dep_todo := todo } :=
  ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩, htail, hundo⟩

private theorem dependency_transaction_present {s : parse.Input}
    (flag : core.option.Option.is_some s.transaction = true) (h : s.transaction = none) : False := by
  simp [h, core.option.Option.is_some] at flag

private theorem dep_loop_fields : ∀ (todo : alloc.vec.Vec U32) (s : parse.Input) out,
    parse.Input.check_dependencies_loop_loop todo s = .ok out → DependencyFields s out.2.1 := by
  partial_induct parse.Input.check_dependencies_loop_loop
  intro loop ih todo s out h
  unwind h using [string_literal_support_fields]
  all_goals first
    | (cases Result.ok_injective h
       first
       | exact .of_fields ‹RepFieldsEq _ _›
       | exact .of_fields (.refl _)
       | (refine DependencyFields.update s _ _ _ (fun ht => ?_) (fun ht => ?_)
          · repeat' first | exact ht | apply memo_replace_tail (by assumption)
          · first | rfl | exact (dependency_transaction_present (s := s) (by assumption) ht).elim))
    | exact ih _ _ _ h
    | exact (DependencyFields.of_fields ‹RepFieldsEq _ _›).trans (ih _ _ _ h)
    | (have rest := ih _ _ _ h
       refine DependencyFields.trans ?_ rest
       refine DependencyFields.update s _ _ _ (fun ht => ?_) (fun ht => ?_)
       · repeat' first | exact ht | apply memo_replace_tail (by assumption)
       · first | rfl | exact (dependency_transaction_present (s := s) (by assumption) ht).elim)

private theorem mark_dependency_dep_fields {s s' : parse.Input} {e : U32} {old : Bool}
    (h : parse.Input.mark_dependency s e = .ok (old, s')) : DependencyFields s s' := by
  unfold parse.Input.mark_dependency at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨flag, deps⟩, replaced, h⟩ := bind_eq_ok h
  unwind h
  all_goals
    cases Result.ok_injective h
    exact DependencyFields.update s deps _ _ (memo_replace_tail replaced) (fun ht => by
      first | rfl | exact (dependency_transaction_present (s := s) (by assumption) ht).elim)

private theorem check_dependencies_fields {s s' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrec : s.recording_deps = false)
    (hcall : parse.Input.check_dependencies s e = .ok (r, s')) : DependencyFields s s' := by
  unfold parse.Input.check_dependencies at hcall
  rw [ite_eq_right (by rw [hrec]; decide)] at hcall
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at hcall
  peel hcall as ⟨unused, _ignored⟩
  peel hcall as ⟨deps, hcover⟩
  peel hcall as ⟨product, hmark⟩
  obtain ⟨old, marked⟩ := product
  have hf := (DependencyFields.update s deps s.dependency_undo s.dep_todo
    (memo_cover_tail hcover) (fun _ => rfl)).trans (mark_dependency_dep_fields hmark)
  try dsimp only at hcall
  cases old with
  | true =>
    cases Result.ok_injective hcall
    exact hf
  | false =>
    try simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hcall
    peel hcall as ⟨product, _ignored⟩
    obtain ⟨todo, rest⟩ := product
    peel hcall as ⟨cleared, _ignored⟩
    peel hcall as ⟨todo', _ignored⟩
    peel hcall as ⟨product, hwalk⟩
    obtain ⟨verdict, visited, remaining⟩ := product
    cases Result.ok_injective hcall
    exact hf.trans ((DependencyFields.update marked _ _ rest id (fun _ => rfl)).trans
      ((dep_loop_fields _ _ _ hwalk).trans (DependencyFields.update visited _ _ remaining id (fun _ => rfl))))

/-- `check_dependencies` in non-recording mode (`s.recording_deps = false`) leaves every `Rep`
field except `dependencies`, `dependency_undo`, and `string_package` identically equal, preserves
`MemoTailClear`, and keeps `dependency_undo` empty outside a transaction. (`DepUndoAt` for open
marks is supplied separately by `Marks.depUndoAt_check_dependencies` / `Session.check_dependencies_undo`.) -/
theorem check_dependencies_rep_fields {s s' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrec : s.recording_deps = false) (htail : MemoTailClear s.dependencies)
    (hcall : parse.Input.check_dependencies s e = .ok (r, s')) :
    s'.t = s.t ∧ s'.env = s.env ∧ s'.names = s.names ∧ s'.levels = s.levels ∧
    s'.exprs = s.exprs ∧ s'.threads = s.threads ∧ s'.jobs = s.jobs ∧
    s'.recording_deps = false ∧ s'.stores = s.stores ∧
    s'.package_verdicts = s.package_verdicts ∧ s'.base_verdicts = s.base_verdicts ∧
    s'.context = s.context ∧ s'.generations = s.generations ∧
    s'.transaction = s.transaction ∧ s'.transaction_failed = s.transaction_failed ∧
    s'.clique = s.clique ∧ s'.views = s.views ∧ s'.fingerprints = s.fingerprints ∧
    s'.root = s.root ∧
    MemoTailClear s'.dependencies ∧
    (s.transaction = none → s'.dependency_undo = s.dependency_undo) := by
  have step := check_dependencies_fields hrec hcall
  have hf := step.fields s.dependencies s.dependency_undo
  exact ⟨hf.t, hf.env, hf.names, hf.levels, hf.exprs, hf.threads, hf.jobs,
    hf.recording_deps.trans hrec, hf.stores, hf.package_verdicts, hf.base_verdicts, hf.context,
    hf.generations, hf.transaction, hf.transaction_failed, hf.clique, hf.views, hf.fingerprints,
    hf.root, step.tail htail, step.undo⟩

private theorem validation_checkpoint_lengths {t : term.Terms} {cp : term.TermsCheckpoint}
    (ht : TermsPhysOK t) (h : term.Terms.checkpoint t = .ok cp) :
    cp.storage.packed.val = arenaLen t.scope.packed ∧
    cp.storage.extra.val = arenaLen t.scope.extra ∧
    cp.storage.level_args.val = arenaLen t.scope.level_args ∧
    cp.storage.wide_masks.val = arenaLen t.scope.wide_masks ∧
    cp.storage.nats.val = arenaLen t.scope.nats ∧
    cp.storage.strs.val = arenaLen t.scope.strs ∧ cp.levels.val = arenaLen t.u.levels := by
  unfold term.Terms.checkpoint at h
  peel h as ⟨mark, hm⟩
  peel h as ⟨levels, hl⟩
  cases Result.ok_injective h
  unfold scope_backend.Storage.checkpoint at hm
  peel hm as ⟨packed, hp⟩
  peel hm as ⟨extra, he⟩
  peel hm as ⟨args, ha⟩
  peel hm as ⟨wide, hw⟩
  peel hm as ⟨nats, hn⟩
  peel hm as ⟨strs, hs⟩
  cases Result.ok_injective hm
  let w := ht.store.terms.store
  exact ⟨arena_len_of_bounded w.packed.bounded hp, arena_len_of_bounded w.extra.bounded he,
    arena_len_of_bounded w.level_args.bounded ha, arena_len_of_bounded w.wide_masks.bounded hw,
    arena_len_of_bounded w.nats.bounded hn, arena_len_of_bounded w.strs.bounded hs,
    arena_len_of_bounded ht.levels.mem.bounded hl⟩

private theorem validation_same_checkpoint {t t' : term.Terms} {cp : term.TermsCheckpoint}
    (ht : TermsPhysOK t) (ht' : TermsPhysOK t') (pre : TermsPrefix t t')
    (ha : term.Terms.checkpoint t = .ok cp) (hb : term.Terms.checkpoint t' = .ok cp) :
    TermArenasEq t'.scope t.scope ∧ arenaVals t'.u.levels = arenaVals t.u.levels := by
  have restore {T : Type} [ArenaRecord T] {a b : verified_arena.Arena T}
      (wa : ArenaWF a) (wb : ArenaWF b) (p : arenaVals a <+: arenaVals b)
      (len : arenaLen a = arenaLen b) : arenaVals b = arenaVals a := by
    obtain ⟨extra, parts⟩ := p
    have hl := congrArg List.length parts
    rw [List.length_append, arenaVals_length wa, arenaVals_length wb, len] at hl
    have nil : extra = [] := List.length_eq_zero_iff.mp (by omega)
    simpa only [nil, List.append_nil] using parts.symm
  obtain ⟨ap, ae, aa, aw, an, astr, al⟩ := validation_checkpoint_lengths ht ha
  obtain ⟨bp, be, ba, bw, bn, bs, bl⟩ := validation_checkpoint_lengths ht' hb
  let w := ht.store.terms.store
  let w' := ht'.store.terms.store
  exact ⟨⟨restore w.packed w'.packed pre.packed (ap.symm.trans bp),
    restore w.extra w'.extra pre.extra (ae.symm.trans be),
    restore w.level_args w'.level_args pre.level_args (aa.symm.trans ba),
    restore w.wide_masks w'.wide_masks pre.wide_masks (aw.symm.trans bw),
    restore w.nats w'.nats pre.nats (an.symm.trans bn), restore w.strs w'.strs pre.strs (astr.symm.trans bs)⟩,
    restore ht.levels.mem ht'.levels.mem pre.levels (al.symm.trans bl)⟩

/-- `parse.validate_signature` (`parse.rs:3717-3724`): runs `builtins::validate` and rewinds `t`
back to its pre-call checkpoint on every verdict (`Ok` or `Err`), keeping all arena values,
backing flags, leases, and `Rep` invariants intact while exposing `builtins.validate = .Ok ()`
on success. -/
theorem validate_signature_rep_frame {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {ctx : synthetic.Context} {d : env.Decl} {t' : term.Terms}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr)
    (hcall : parse.validate_signature s.t s.env ctx d = .ok (r, t')) :
    ArenasExtend s { s with t := t' } ∧
    ArenasExtend { s with t := t' } s ∧
    Rep { s with t := t' } k g ctr ∧
    (r = .Ok () → ∃ t₁, builtins.validate s.t s.env ctx d = .ok (.Ok (), t₁)) := by
  obtain ⟨base, checked, mark, baseCall, validate, markCall, finish⟩ := validate_signature_calls hcall
  obtain ⟨htf, hkf, hp, hr, hm, hc, hj⟩ := hrep
  let orig := hp.core.terms
  have grow := builtins_validate_priv_ext orig.store orig.levels orig.inst validate
  let ht : TermsPhysOK checked := ⟨grow.1, grow.2.1, grow.2.2.1⟩
  let w := orig.store.terms.store
  let w' := ht.store.terms.store
  have pre : TermsPrefix s.t checked :=
    ⟨arenaVals_prefix_of_extends w.packed w'.packed grow.nodesExt.packed,
     arenaVals_prefix_of_extends w.extra w'.extra grow.nodesExt.extra,
     arenaVals_prefix_of_extends w.level_args w'.level_args grow.nodesExt.level_args,
     arenaVals_prefix_of_extends w.wide_masks w'.wide_masks grow.nodesExt.wide_masks,
     arenaVals_prefix_of_extends w.nats w'.nats grow.nodesExt.nats,
     arenaVals_prefix_of_extends w.strs w'.strs grow.nodesExt.strs,
     arenaVals_prefix_of_extends orig.levels.mem ht.levels.mem grow.levelsExt⟩
  have keep := builtins_validate_backing validate
  have baseLen : checked.scope.base_len.val ≤ termLen s.t.scope := by
    have h := grow.2.2.2.2.2.2.2.trans hp.core.freshBase.2
    rw [h]
    exact Nat.zero_le _
  have result : TermsPhysOK t' ∧ TermArenasEq t'.scope s.t.scope ∧
      arenaVals t'.u.levels = arenaVals s.t.u.levels ∧ TermsBackingKept s.t t' := by
    rcases finish with ⟨rfl, rfl⟩ | ⟨_, rewind⟩
    · obtain ⟨eq, lev⟩ := validation_same_checkpoint orig ht pre baseCall markCall
      exact ⟨ht, eq, lev, keep⟩
    · obtain ⟨store, eq, lev⟩ := terms_rewind_store_frame orig ht pre baseLen baseCall rewind
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hd, pv, _⟩ := keep
      have hd0 := hd.trans hp.core.unleased.2.2.2.2.2.2.2.2.2.2.2.1
      have pv0 := pv.trans hp.core.unleased.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨store, eq, lev, (builtins_validate_backing validate).trans (terms_rewind_backing_kept hd0 pv0 rewind)⟩
  obtain ⟨ht', eq, levels, kept⟩ := result
  have sameNodes := eq.cells_eq ht'.store.terms.store w
  have sameLevels : ∀ i, arenaCell t'.u.levels i = arenaCell s.t.u.levels i := fun i => by
    rw [arenaCell_eq_vals ht'.levels.mem, arenaCell_eq_vals orig.levels.mem, levels]
  have names : TermNamesIn t' s.env.names :=
    ⟨fun i u hu => hp.core.termNames.levels i u (sameLevels i ▸ hu),
      fun i x hx => hp.core.termNames.nodes i x (sameNodes ▸ hx)⟩
  have fwd := TermsPrefix.of_arenasEq (Layered.Check.TermsPrefix.refl s.t) eq levels
  have rev : TermsPrefix t' s.t :=
    ⟨eq.packed.symm ▸ List.prefix_refl _, eq.extra.symm ▸ List.prefix_refl _,
     eq.level_args.symm ▸ List.prefix_refl _, eq.wide_masks.symm ▸ List.prefix_refl _,
     eq.nats.symm ▸ List.prefix_refl _, eq.strs.symm ▸ List.prefix_refl _,
     levels.symm ▸ List.prefix_refl _⟩
  have eb : EnvBackingKept s.env ({ s with t := t' } : parse.Input).env := by simp [EnvBackingKept]
  have unpack := InputUnpacked.of_backing hp.core.unpacked eb kept
  have unlease := Unleased.of_backing hp.core.unleased eb kept
  have fresh : t'.scope.hints.packed = none ∧ t'.scope.base_len = 0#usize := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hint, len, _⟩ := kept
    exact ⟨hint.trans hp.core.freshBase.1, len.trans hp.core.freshBase.2⟩
  obtain ⟨hp', hm', hc', hj'⟩ := rep_phys_after_refused_query hp hm hc hj ht' names fwd unpack fresh unlease
  have namesPre : NamesPrefix s.env s.env := ⟨List.prefix_refl _, List.prefix_refl _⟩
  have fwdExt := arenasExtend_of_prefix_wf hp.core hp'.core fwd namesPre
  have revExt := arenasExtend_of_prefix_wf hp'.core hp.core rev namesPre
  exact ⟨fwdExt, revExt, ⟨htf, hkf, hp', hr.of_arenasExtend fwdExt hp'.core.envRows, hm', hc', hj'⟩,
    fun successful => ⟨checked, successful ▸ validate⟩⟩

/-! ### 3. `Input::new` and `Input::new_root` fresh physical invariants -/

/-- `MapLedger.default` starts with an empty holder list. -/
theorem mapLedger_default_holders {l : env.MapLedger}
    (h : env.MapLedger.Insts.CoreDefaultDefault.default = .ok l) :
    l.holders.val = [] := by
  unfold env.MapLedger.Insts.CoreDefaultDefault.default at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hv
  cases Result.ok_injective hv
  rfl

private theorem arena_default_leases_rs {T : Type} {a : verified_arena.Arena T}
    (h : verified_arena.Arena.Insts.CoreDefaultDefault.default T = .ok a) : a.leases = 0#usize := by
  unfold verified_arena.Arena.Insts.CoreDefaultDefault.default at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

private theorem arena_push_leases_rs {T : Type} {self : verified_arena.Arena T} {value : T}
    {a : verified_arena.Arena T} (h : verified_arena.Arena.push self value = .ok a) :
    a.leases = self.leases := by
  unfold verified_arena.Arena.push at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

private theorem interner_insert_leases_rs {K V : Type} {hoh : core.hash.Hash K} {hec : core.cmp.Eq K}
    {hs : storage.StableHash K} {hc : core.clone.Clone K} {hp : storage.PageRecord (K × V)}
    {self : verified_interner.Interner K V} {k : K} {v : V} {I' : verified_interner.Interner K V}
    (h : verified_interner.Interner.insert hoh hec hs hc hp self k v = .ok I') :
    I'.leases = self.leases := by
  unfold verified_interner.Interner.insert at h
  unwind h
  all_goals (cases Result.ok_injective h; rfl)

private theorem intern_leases_rs {src : verified_arena.Arena level_ast.Univ}
    {hints : verified_interner.Interner level_ast.Univ Std.U32} {node : level_ast.Univ}
    {o : Option Std.U32} {a : verified_arena.Arena level_ast.Univ}
    {i : verified_interner.Interner level_ast.Univ Std.U32}
    (h : verified_level_store.intern src hints node = .ok (o, a, i)) :
    a.leases = src.leases ∧ i.leases = hints.leases := by
  unfold verified_level_store.intern at h
  unwind h
  all_goals (cases Result.ok_injective h)
  all_goals first
    | exact ⟨rfl, rfl⟩
    | exact ⟨arena_push_leases_rs (by assumption), interner_insert_leases_rs (by assumption)⟩

/-- `Terms.new` starts with zero leases on every arena and hint interner, `hints.packed = none`,
and `base_len = 0#usize`. -/
theorem terms_new_fresh_facts {t : term.Terms} (ht : term.Terms.new = .ok t) :
    t.scope.packed.leases = 0#usize ∧ t.scope.extra.leases = 0#usize ∧
    t.scope.level_args.leases = 0#usize ∧ t.scope.wide_masks.leases = 0#usize ∧
    t.scope.nats.leases = 0#usize ∧ t.scope.strs.leases = 0#usize ∧
    t.scope.free_bounds.leases = 0#usize ∧ t.scope.hints.heads.leases = 0#usize ∧
    t.scope.hints.previous.leases = 0#usize ∧
    t.u.levels.leases = 0#usize ∧ t.u.map.leases = 0#usize ∧
    t.scope.hints.packed = none ∧ t.scope.base_len = 0#usize := by
  unfold term.Terms.new term.Terms.Insts.CoreDefaultDefault.default at ht
  obtain ⟨sc, hsc, ht⟩ := bind_eq_ok ht
  obtain ⟨u, hu, ht⟩ := bind_eq_ok ht
  iterate 3 obtain ⟨_, -, ht⟩ := bind_eq_ok ht
  cases Result.ok_injective ht
  have hsc' := hsc
  unfold scope_backend.Storage.Insts.CoreDefaultDefault.default at hsc
  obtain ⟨a, ha, hsc⟩ := bind_eq_ok hsc
  obtain ⟨a1, ha1, hsc⟩ := bind_eq_ok hsc
  obtain ⟨a2, ha2, hsc⟩ := bind_eq_ok hsc
  obtain ⟨a3, ha3, hsc⟩ := bind_eq_ok hsc
  obtain ⟨a4, ha4, hsc⟩ := bind_eq_ok hsc
  obtain ⟨a5, ha5, hsc⟩ := bind_eq_ok hsc
  obtain ⟨a6, ha6, hsc⟩ := bind_eq_ok hsc
  obtain ⟨th, hth, hsc⟩ := bind_eq_ok hsc
  iterate 4 obtain ⟨_, -, hsc⟩ := bind_eq_ok hsc
  cases Result.ok_injective hsc
  unfold scope_backend.TermHints.Insts.CoreDefaultDefault.default at hth
  obtain ⟨i0, hi0, hth⟩ := bind_eq_ok hth
  obtain ⟨i1, hi1, hth⟩ := bind_eq_ok hth
  cases Result.ok_injective hth
  unfold term.Universes.Insts.CoreDefaultDefault.default at hu
  obtain ⟨la, hla, hu⟩ := bind_eq_ok hu
  obtain ⟨lm, hlm, hu⟩ := bind_eq_ok hu
  obtain ⟨⟨_, u0⟩, hu0, hu⟩ := bind_eq_ok hu
  cases Result.ok_injective hu
  unfold term.Universes.level at hu0
  obtain ⟨⟨o, la1, lm1⟩, hint, hu0⟩ := bind_eq_ok hu0
  obtain ⟨_, -, hu0⟩ := bind_eq_ok hu0
  cases Result.ok_injective hu0
  obtain ⟨hl1, hl2⟩ := intern_leases_rs hint
  exact ⟨arena_default_leases_rs ha, arena_default_leases_rs ha1, arena_default_leases_rs ha2,
    arena_default_leases_rs ha3, arena_default_leases_rs ha4, arena_default_leases_rs ha5,
    arena_default_leases_rs ha6, interner_default_leases hi0, interner_default_leases hi1,
    by rw [hl1, arena_default_leases_rs hla], by rw [hl2, interner_default_leases hlm],
    rfl, rfl⟩

/-- `Environment.new` starts with empty ledger holders, zero name/key leases,
`compact_name_intern = none`, `checking_cache = none`, `saved_decls_undo = 0#usize`,
and `written = none`. -/
theorem env_new_fresh_facts {ev : env.Environment} (he : env.Environment.new = .ok ev) :
    ev.decls_ledger.holders.val = [] ∧ ev.names_ledger.holders.val = [] ∧
    ev.names.leases = 0#usize ∧ ev.name_keys.leases = 0#usize ∧
    ev.compact_name_intern = none ∧ ev.checking_cache = none ∧
    ev.saved_decls_undo = 0#usize ∧ ev.written = none := by
  unfold env.Environment.new at he
  obtain ⟨e0, he0, he⟩ := bind_eq_ok he
  obtain ⟨_, -, he⟩ := bind_eq_ok he
  obtain ⟨a1, ha1, he⟩ := bind_eq_ok he
  obtain ⟨a2, ha2, he⟩ := bind_eq_ok he
  obtain ⟨_, -, he⟩ := bind_eq_ok he
  obtain ⟨⟨_, back⟩, hnm, he⟩ := bind_eq_ok he
  obtain ⟨_, -, he⟩ := bind_eq_ok he
  obtain ⟨m2, -, he⟩ := bind_eq_ok he
  cases Result.ok_injective he
  unfold env.Environment.name_map_mut at hnm
  obtain ⟨⟨_, _⟩, -, hnm⟩ := bind_eq_ok hnm
  obtain ⟨⟨_, _⟩, -, hnm⟩ := bind_eq_ok hnm
  cases Result.ok_injective hnm
  unfold env.Environment.Insts.CoreDefaultDefault.default at he0
  obtain ⟨_, -, he0⟩ := bind_eq_ok he0
  obtain ⟨na, hna, he0⟩ := bind_eq_ok he0
  obtain ⟨_, -, he0⟩ := bind_eq_ok he0
  obtain ⟨nka, hnka, he0⟩ := bind_eq_ok he0
  obtain ⟨_, -, he0⟩ := bind_eq_ok he0
  obtain ⟨oc, hoc, he0⟩ := bind_eq_ok he0
  obtain ⟨occ, hocc, he0⟩ := bind_eq_ok he0
  obtain ⟨dl, hdl, he0⟩ := bind_eq_ok he0
  obtain ⟨nl, hnl, he0⟩ := bind_eq_ok he0
  obtain ⟨ow, how, he0⟩ := bind_eq_ok he0
  cases Result.ok_injective he0
  simp only [core.option.Option.Insts.CoreDefaultDefault.default] at hoc hocc how
  cases Result.ok_injective hoc
  cases Result.ok_injective hocc
  cases Result.ok_injective how
  refine ⟨mapLedger_default_holders hdl, by dsimp only; exact mapLedger_default_holders hnl,
    (arena_push_leases_rs ha1).trans (arena_default_leases_rs hna),
    (arena_push_leases_rs ha2).trans (arena_default_leases_rs hnka),
    rfl, rfl, rfl, rfl⟩

/-- `parse.Input.new` starts unleased with `compact_name_intern = none`, `written = none`,
`checking_cache = none`, `hints.packed = none`, `base_len = 0#usize`, `root = false`,
and `root_view = none`. -/
theorem input_new_fresh_facts {threads : NonZeroUsize} {s : parse.Input}
    (hcall : parse.Input.new threads = .ok s) :
    Unleased s ∧
    s.env.compact_name_intern = none ∧
    s.env.checking_cache = none ∧
    s.env.written = none ∧
    s.t.scope.hints.packed = none ∧
    s.t.scope.base_len = 0#usize ∧
    s.root = false ∧
    s.root_view = none := by
  have hrep := input_new_rep hcall
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hpk, hbl⟩ := terms_new_fresh_facts hrep.1
  obtain ⟨hd, hn, hnl, hnkl, hcomp, hcc, hsdu, hwr⟩ := env_new_fresh_facts hrep.2.1
  have hroot : s.root = false ∧ s.root_view = none := by
    unfold parse.Input.new at hcall
    iterate 18 obtain ⟨_, -, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    exact ⟨rfl, rfl⟩
  exact ⟨⟨hd, hn, hnl, hnkl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hsdu⟩,
    hcomp, hcc, hwr, hpk, hbl, hroot.1, hroot.2⟩

/-- `parse.Input.new_root` delegates to `parse.Input.new` and flips only `root := true`. -/
theorem input_new_root_eq {threads : NonZeroUsize} {s : parse.Input}
    (hcall : parse.Input.new_root threads = .ok s) :
    ∃ s₀, parse.Input.new threads = .ok s₀ ∧ s = { s₀ with root := true } := by
  unfold parse.Input.new_root at hcall
  obtain ⟨s₀, h0, hcall⟩ := bind_eq_ok hcall
  unfold parse.Input.into_root at hcall
  cases Result.ok_injective hcall
  exact ⟨s₀, h0, rfl⟩

end Layered.Stateful
