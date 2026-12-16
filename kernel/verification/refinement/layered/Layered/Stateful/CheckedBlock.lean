import Layered.Stateful.DeclareInstallP
import Layered.Stateful.EvalPollSimInductive
import Layered.Stateful.InductiveFrontP
import Layered.Stateful.PackedPhys
import Layered.Check.AddTyped
import Layered.Check.AddTypedRecords
import LeapRefinement.Transfer.Twin.InductiveHeader
import LeapRefinement.Transfer.Twin.InductiveInstall

/-!
# The checked inductive block without the idle views (m3-inductive §1.8)

`inductive::add_typed` writes none of `views`, `root`, `root_view` and `transaction`. The checker proof is stated once,
over the generated run of `add_typed`, from an input that admits both storage representations and takes the reads of
the views as premises. `inductive_add_typed_runP` is its specialization under `Rep`, through `BlockInputNeutral.of_rep`.
The module declaration's generated run consumes it under `RepM`, through `BlockInputNeutral.of_repM`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Host.Accessors
open Layered.Terms Layered.Check Layered.Session Layered.Sim

namespace Layered.Stateful

/-- The lowered input differs from the entry only in its terms, so the block frame from the lowered input is one from
the entry. -/
private theorem BlockFrame.of_lowered {s s₁ s' : parse.Input} (shape : s₁ = { s with t := s₁.t })
    (h : BlockFrame s₁ s') : BlockFrame s s' := by
  rw [shape] at h
  exact h

private theorem BlockMarksKept.of_lowered {s s₁ s' : parse.Input} (shape : s₁ = { s with t := s₁.t })
    (h : BlockMarksKept s₁ s') : BlockMarksKept s s' := by
  rw [shape] at h
  exact h

private theorem NeutralFailCore.of_lowered {s s₁ s' : parse.Input} {g : RepGhost} {rows : List Model.Row}
    (shape : s₁ = { s with t := s₁.t }) (grow : ArenasExtend s s₁) (h : NeutralFailCore s₁ s' g rows) :
    NeutralFailCore s s' g rows :=
  ⟨h.unpoisoned, grow.trans h.grow, h.table, h.caches, h.marks, BlockMarksKept.of_lowered shape h.kept,
    BlockFrame.of_lowered shape h.frame⟩

/-- Consecutive failed cores compose. -/
private theorem NeutralFailCore.trans {s a b : parse.Input} {g : RepGhost} {rows : List Model.Row}
    (h₁ : NeutralFailCore s a g rows) (h₂ : NeutralFailCore a b g rows) : NeutralFailCore s b g rows :=
  ⟨h₂.unpoisoned, h₁.grow.trans h₂.grow, h₂.table, h₂.caches, h₂.marks,
    ⟨h₂.kept.1.trans h₁.kept.1, h₂.kept.2.trans h₁.kept.2⟩,
    ⟨h₂.frame.1.trans h₁.frame.1, h₂.frame.2.1.trans h₁.frame.2.1, h₂.frame.2.2.1.trans h₁.frame.2.2.1,
      h₂.frame.2.2.2.1.trans h₁.frame.2.2.2.1, h₂.frame.2.2.2.2.trans h₁.frame.2.2.2.2⟩⟩

/-- Writing the package verdicts back keeps the failed core and the packed frame. -/
private theorem NeutralFailCore.packageVerdicts {s a : parse.Input} {g : RepGhost} {rows : List Model.Row} {pv}
    (h : NeutralFailCore s a g rows) : NeutralFailCore s { a with package_verdicts := pv } g rows :=
  ⟨h.unpoisoned, h.grow.trans arenasExtend_of_packageVerdicts,
    let ⟨rows', store, forward⟩ := h.table
    ⟨rows', { store with }, fun r mem => let ⟨n, raw, row, den⟩ := forward r mem; ⟨n, raw, row, den.mono arenasExtend_of_packageVerdicts⟩⟩,
    { h.caches with }, { h.marks with }, h.kept, h.frame⟩

private theorem BlockResolutionWitness.of_lowered {s s₁ out : parse.Input} {rows : U32 → Option env.Decl}
    {b : Model.BlockDecl} {sp : List Model.Name} {rs : List Model.Row} (shape : s₁ = { s with t := s₁.t })
    (declared : ∀ h, Declared s₁ h ↔ Declared s h) (w : BlockResolutionWitness s₁ out rows b sp rs) :
    BlockResolutionWitness s out rows b sp rs := by
  have views : s₁.views = s.views := by rw [shape]
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun hn nm hnm => ?_, fun hn nm hnm => ?_⟩
  · obtain ⟨fixed, spelled, h, den, dec⟩ := w.spelled n hn
    exact ⟨fixed, spelled, h, den, (declared h).mp dec⟩
  · rcases w.deps n hn with mem | ⟨h, den, dec⟩
    · exact .inl mem
    · exact .inr ⟨h, den, (declared h).mp dec⟩
  · obtain ⟨h, d0, den, row, u, p, vis⟩ := w.natLit hn nm hnm
    exact ⟨h, d0, den, row, u, p, views ▸ vis⟩
  · obtain ⟨h, d0, den, row, u, p, vis⟩ := w.strLit hn nm hnm
    exact ⟨h, d0, den, row, u, p, views ▸ vis⟩

/-- m3-inductive §1.7: the records a successful lowering of `block` at `s` builds (`inductive.rs:724-759`). Each type
gives an `Ind` whose declaration is `Signature::into_decl` of its signature, with the block's parameters, the type's
indices, its constructor names in submission order and the names of all the block's types; each constructor, in
submission order, gives a `Ctor` whose declaration is `Signature::into_decl` of its signature, with its type's name
and its position among that type's constructors. `block_header` gives the header and the input `s₁` with the header's
levels interned; `ordered_ctors` orders the constructors by family. -/
structure LoweredBlock (s : parse.Input) (block : declaration.InductiveBlock) (inds : alloc.vec.Vec inductive.Ind)
    (ctors0 ctors : alloc.vec.Vec inductive.Ctor) (header : inductive.BlockHeader) (s₁ : parse.Input) : Prop where
  types : List.Forall₂ (fun (tyb : declaration.Inductive) (ind : inductive.Ind) =>
      declaration.Signature.into_decl tyb.signature s .Axiom tyb.unsafe_ false = .ok (.Ok ind.d) ∧
      ind.params.val = block.params.val ∧ ind.indices.val = tyb.indices.val ∧
      ind.ctors.val = tyb.constructors.val.map (·.signature.name) ∧ ind.nested.val = 0 ∧
      ind.recursive = false ∧ ind.reflexive = false ∧ ind.all.val = block.types.val.map (·.signature.name))
    block.types.val inds.val
  submitted : List.Forall₂
    (fun (p : declaration.Inductive × Nat × declaration.Constructor) (c : inductive.Ctor) =>
      declaration.Signature.into_decl p.2.2.signature s .Axiom p.2.2.unsafe_ false = .ok (.Ok c.d) ∧
      c.induct = p.1.signature.name ∧ c.index.val = p.2.1 ∧ c.params.val = block.params.val ∧
      c.fields.val = p.2.2.fields.val)
    (block.types.val.flatMap fun t => t.constructors.val.zipIdx.map fun (cb, j) => (t, j, cb)) ctors0.val
  header : inductive.block_header s (alloc.vec.Vec.deref inds) = .ok (.Ok header, s₁)
  ordered : inductive.ordered_ctors (alloc.vec.Vec.deref inds) ctors0 = .ok (.Ok ctors)

/-- The `Ind` the lowering builds from the type `tyb` at `s`, in a block with `np` parameters whose types are named
`names`. -/
private def LoweredInd (s : parse.Input) (np : U32) (names : List U32) (tyb : declaration.Inductive)
    (ind : inductive.Ind) : Prop :=
  declaration.Signature.into_decl tyb.signature s .Axiom tyb.unsafe_ false = .ok (.Ok ind.d) ∧
    ind.params.val = np.val ∧ ind.indices.val = tyb.indices.val ∧
    ind.ctors.val = tyb.constructors.val.map (·.signature.name) ∧ ind.nested.val = 0 ∧
    ind.recursive = false ∧ ind.reflexive = false ∧ ind.all.val = names

/-- The `Ctor` the lowering builds at `s` from the constructor `p.2.2` at position `p.2.1` of the type `p.1`. -/
private def LoweredSubmitted (s : parse.Input) (np : U32)
    (p : declaration.Inductive × Nat × declaration.Constructor) (c : inductive.Ctor) : Prop :=
  declaration.Signature.into_decl p.2.2.signature s .Axiom p.2.2.unsafe_ false = .ok (.Ok c.d) ∧
    c.induct = p.1.signature.name ∧ c.index.val = p.2.1 ∧ c.params.val = np.val ∧ c.fields.val = p.2.2.fields.val

/-- The constructors of `types` in submission order, each with its type and position. -/
private def submittedOf (types : List declaration.Inductive) :
    List (declaration.Inductive × Nat × declaration.Constructor) :=
  types.flatMap fun t => t.constructors.val.zipIdx.map fun (cb, j) => (t, j, cb)

/-- The outcome of the generated type loop of `add_typed` at `s` over the remaining `types`, after the records
`inds` and `ctors`: a refusal that leaves the input, or the records of the remaining types with the header
`block_header` gives, and either the refusal of `ordered_ctors` or the generated `check_block` run on a legal suffix
of the cursor `q`. -/
private def LoopOutcome (s : parse.Input) (np : U32) (names : List U32) (types : List declaration.Inductive)
    (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) (o : Option InputId)
    (q : Cursor pureSignature) (result : core.result.Result Unit (error_ast.Error error.Diagnostic))
    (s' : parse.Input) : Prop :=
  (∃ err, result = .Err err ∧ s' = s) ∨
  ∃ (indsA : List inductive.Ind) (ctorsA : List inductive.Ctor) (inds' : alloc.vec.Vec inductive.Ind)
    (ctors' : alloc.vec.Vec inductive.Ctor) (header : inductive.BlockHeader) (s₁ : parse.Input),
    inds'.val = inds.val ++ indsA ∧ ctors'.val = ctors.val ++ ctorsA ∧
    List.Forall₂ (LoweredInd s np names) types indsA ∧
    List.Forall₂ (LoweredSubmitted s np) (submittedOf types) ctorsA ∧
    inductive.block_header s (alloc.vec.Vec.deref inds') = .ok (.Ok header, s₁) ∧
    ((∃ err, inductive.ordered_ctors (alloc.vec.Vec.deref inds') ctors' = .ok (.Err err) ∧
        result = .Err err ∧ s' = s₁) ∨
      ∃ ctorsO q₁, inductive.ordered_ctors (alloc.vec.Vec.deref inds') ctors' = .ok (.Ok ctorsO) ∧
        (∃ used, q = used ++ q₁) ∧ AllReplies (LegalReply pureClosures o) q₁ ∧
        bodyAt (Twin.Body.Kernel.inductive.check_block s₁ inds' ctorsO header .Generated) q₁ = .ok (result, s'))

/-- `block_header` returns its input unchanged when it refuses. -/
private theorem block_header_err_input {s s' : parse.Input} {inds : Slice inductive.Ind}
    {err : error_ast.Error error.Diagnostic}
    (call : inductive.block_header s inds = .ok (.Err err, s')) : s' = s := by
  unfold inductive.block_header at call
  obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  split at call
  · obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    exact (Prod.mk.inj (Result.ok_injective call)).2.symm
  · iterate 5 obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨⟨_, _⟩, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    cases (Prod.mk.inj (Result.ok_injective call)).1

private abbrev TypeLoopArgs :=
  alloc.vec.into_iter.IntoIter declaration.Inductive × parse.Input × U32 × alloc.vec.Vec U32 ×
    alloc.vec.Vec inductive.Ind × alloc.vec.Vec inductive.Ctor

/-- The generated type loop of `add_typed` on a legal cursor: a refusal that leaves the input, or the records of the
remaining types, the header, and the `ordered_ctors` refusal or the `check_block` run on a legal suffix. -/
private theorem add_typed_loop_run {rows : U32 → Option env.Decl} {o : Option InputId}
    {iter : alloc.vec.into_iter.IntoIter declaration.Inductive} {s : parse.Input} {np : U32}
    {names : alloc.vec.Vec U32} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {q rest : Cursor pureSignature} {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {s' : parse.Input}
    (store : RepStoreCore s rows) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.inductive.add_typed_loop0 iter s np names inds ctors).eval
      (Twin.Body.Kernel.inductive.add_typed_loop0 iter s np names inds ctors).entry q = .ok ((result, s'), rest)) :
    LoopOutcome s np names.val iter.val inds ctors o q result s' := by
  rw [Twin.Body.Kernel.inductive.add_typed_loop0.eq_body] at run
  let spec (_ : Unit) (p : TypeLoopArgs) (cursor : Cursor pureSignature)
      (out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)
      (_ : Cursor pureSignature) : Prop :=
    let (iter, s, np, names, inds, ctors) := p
    RepStoreCore s rows → AllReplies (LegalReply pureClosures o) cursor →
      LoopOutcome s np names.val iter.val inds ctors o cursor out.1 out.2
  refine Body.mutual_spec (spec := spec) _ ?_ () (iter, s, np, names, inds, ctors) q (result, s') rest run
    store legal
  intro _ ⟨iter, s, np, names, inds, ctors⟩ cc ih cursor out tail run store legal
  have wf := store.terms.store.terms.store
  obtain ⟨⟨item, nextIter⟩, iterRun, run⟩ := bind_lift_ok run
  rcases intoIter_next iterRun with ⟨rfl, empty⟩ | ⟨tyb, rfl, order⟩
  · obtain ⟨⟨r, s₁⟩, mid, headerRun, run⟩ := bind_body_ok run
    have header := Leap.Host.Transfer.inductive.block_header_src store.terms.levels.mem store.levelMap legal headerRun
    obtain ⟨used, rfl⟩ := body_prefix _ _ headerRun
    cases r with
    | Err err =>
      obtain ⟨eq, -⟩ := MBody.evalWith_lift_ok run
      obtain rfl := Result.ok_injective eq
      exact .inl ⟨err, rfl, block_header_err_input header⟩
    | Ok hdr =>
      obtain ⟨r1, orderRun, run⟩ := bind_lift_ok run
      cases r1 with
      | Err err =>
        obtain ⟨eq, -⟩ := MBody.evalWith_lift_ok run
        obtain rfl := Result.ok_injective eq
        exact .inr ⟨[], [], inds, ctors, hdr, s₁, by simp, by simp, by simp [empty],
          by simp [empty, submittedOf], header, .inl ⟨err, orderRun, rfl, rfl⟩⟩
      | Ok ctorsO =>
        exact .inr ⟨[], [], inds, ctors, hdr, s₁, by simp, by simp, by simp [empty],
          by simp [empty, submittedOf], header,
          .inr ⟨ctorsO, mid, orderRun, ⟨used, rfl⟩, allReplies_suffix legal,
            bodyAt_of (MBody.evalWith_ofBody_ok run)⟩⟩
  · obtain ⟨sl, slRun, run⟩ := bind_lift_ok run
    obtain ⟨m, mapRun, run⟩ := bind_lift_ok run
    obtain ⟨ctorNames, collectRun, run⟩ := bind_lift_ok run
    obtain ⟨decl, mid, declRun, run⟩ := bind_body_ok run
    have lowered := Leap.Host.Transfer.declaration.Signature.into_decl_flat_src store.keys.tables.1 wf.packed.base wf.extra.base
      wf.wide_masks.base wf.free_bounds.base legal declRun
    obtain ⟨used, rfl⟩ := body_prefix _ _ declRun
    have legalMid := allReplies_suffix legal
    cases decl with
    | Err err =>
      obtain ⟨eq, -⟩ := MBody.evalWith_lift_ok run
      obtain rfl := Result.ok_injective eq
      exact .inl ⟨err, rfl, rfl⟩
    | Ok d =>
      obtain ⟨i3, cast1, run⟩ := bind_lift_ok run
      obtain ⟨i4, cast2, run⟩ := bind_lift_ok run
      obtain ⟨all, cloneRun, run⟩ := bind_lift_ok run
      obtain ⟨inds1, push, run⟩ := bind_lift_ok run
      obtain ⟨ii, intoRun, run⟩ := bind_lift_ok run
      obtain ⟨iter2, enumRun, run⟩ := bind_lift_ok run
      obtain ⟨branch, mid2, ctorRun, run⟩ := bind_body_ok run
      obtain ⟨ctorSrc, used2, rfl⟩ := Leap.Host.Transfer.inductive.add_typed_loop0_loop0_src store.keys.tables.1 wf.packed.base
        wf.extra.base wf.wide_masks.base wf.free_bounds.base legalMid ctorRun
      have legalMid2 := allReplies_suffix legalMid
      simp only [lift] at cast1 cast2
      cases Result.ok_injective cast1
      cases Result.ok_injective cast2
      rw [vec_clone_ok (fun _ => rfl)] at cloneRun
      cases Result.ok_injective cloneRun
      unfold alloc.vec.IntoIteratorVec.into_iter at intoRun
      cases Result.ok_injective intoRun
      simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
        core.iter.traits.iterator.Iterator.enumerate.default] at enumRun
      cases Result.ok_injective enumRun
      unfold core.slice.Slice.iter at slRun
      cases Result.ok_injective slRun
      simp only [core.iter.traits.iterator.Iterator.map.default] at mapRun
      cases Result.ok_injective mapRun
      have namesEq := collect_map_slice (g := fun c : declaration.Constructor => c.signature.name)
        (fun _ _ => ⟨(), rfl⟩) collectRun
      cases branch with
      | inr r =>
        obtain ⟨err, rfl⟩ := add_typed_ctors_err _ _ _ _ _ _ _ _ _ _ _ ctorSrc
        obtain ⟨eq, -⟩ := MBody.evalWith_lift_ok run
        obtain rfl := Result.ok_injective eq
        exact .inl ⟨err, rfl, rfl⟩
      | inl v1 =>
        obtain ⟨added, addedEq, records⟩ := add_typed_ctors_records _ _ _ _ _ _ _ _ _ _ _ ctorSrc
        have next := ih () (nextIter, s, np, names, inds1, v1) _ _ _ (MBody.evalWith_call_ok run) store legalMid2
        rcases next with refused | ⟨indsA, ctorsA, inds', ctors', hdr, s₁, indsEq, ctorsEq, indRows, ctorRows,
          header, finish⟩
        · exact .inl refused
        rw [order]
        let ind : inductive.Ind :=
          { d := d, params := UScalar.cast .Usize np, indices := UScalar.cast .Usize tyb.indices,
            ctors := ctorNames, nested := 0#usize, recursive := false, reflexive := false, all := names }
        refine .inr ⟨ind :: indsA, added ++ ctorsA, inds', ctors', hdr, s₁, ?_, ?_,
          .cons ⟨lowered, Layered.Terms.cast_usize_val np, Layered.Terms.cast_usize_val tyb.indices,
            by simpa [sliceRest, vec_deref_val] using namesEq, rfl, rfl, rfl, rfl⟩ indRows, ?_, header, ?_⟩
        · rw [indsEq, Layered.Nbe.vec_push push, List.append_assoc]
          rfl
        · rw [ctorsEq, addedEq, List.append_assoc]
        · simp only [submittedOf, List.flatMap_cons] at ctorRows ⊢
          exact List.rel_append (List.forall₂_map_left_iff.mpr (records.imp fun ⟨_, _⟩ _ h => h)) ctorRows
        · rcases finish with refusal | ⟨ctorsO, q₁, orderRun, ⟨used3, rfl⟩, legal₁, check⟩
          · exact .inl refusal
          · exact .inr ⟨ctorsO, q₁, orderRun, ⟨used ++ used2 ++ used3, by simp⟩, legal₁, check⟩

/-- m3-inductive §1.7: interning the header's parameter levels (`block_header`) changes only the terms, and keeps the
neutral block input, the packed storage and the session's physical facts. -/
theorem BlockInputNeutral.param_levels {s : parse.Input} {k : Model.K} {g : RepGhost} {rows : List Model.Row}
    {ps : Slice U32} {levels : alloc.vec.Vec U32} {t : term.Terms}
    (hin : BlockInputNeutral s k g rows) (names : ∀ p ∈ ps.val, p.val < arenaLen s.env.names)
    (call : term.Terms.param_levels s.t ps = .ok (levels, t)) :
    BlockInputNeutral { s with t } k g rows ∧ ArenasExtend s { s with t } ∧ BlockPackedFrame s { s with t } ∧
      (RepPhys s g.rows → RepPhys { s with t } g.rows) := by
  obtain ⟨terms, termNames, termPrefix, -⟩ :=
    terms_param_levels_frame hin.store.terms hin.store.termNames names call
  obtain ⟨scopeEq, -, -, -, -⟩ := (terms_param_levels_steps call).ok
    hin.store.terms.store hin.store.terms.levels hin.store.terms.inst
  have backing := termsParamLevelsBacking call
  have bases := termsParamLevelsPackedBacking call
  have utf8 : StrsUtf8 s.t → StrsUtf8 t := by
    intro valid
    unfold StrsUtf8 at valid ⊢
    rw [scopeEq]
    exact valid
  have grow : ArenasExtend s { s with t } := arenasExtend_terms_of_prefix hin.store.terms terms termPrefix
  have store : RepStoreCore { s with t } g.rows :=
    hin.store.of_terms_growth terms termNames termPrefix backing bases.2.2.2.2.2.2.2.2
  have frame := BlockPackedFrame.of_terms_growth (s := s) hin.store.terms terms termPrefix backing bases utf8
  have envGrow : ∀ {ctx : synthetic.Context}, EnvOK s.t s.env ctx g.rows → EnvOK t s.env ctx g.rows :=
    fun h => h.grow grow.2.2.1 hin.store.terms.store.terms.levelsWF terms.store.terms.levelsWF grow.2.2.2.1
  obtain ⟨caches, jobs⟩ :=
    term_growth_caches_jobs hin.live hin.store.terms terms hin.caches hin.jobs grow
  have live := envGrow hin.live
  refine ⟨{ hin with
      store, live, caches, jobs
      checkers := envGrow hin.checkers
      marks := ⟨hin.marks.holders, hin.marks.savedUndo, hin.marks.journaled, hin.marks.readers,
        hin.marks.transaction, hin.marks.depUndo, hin.marks.outermost⟩
      views := ⟨hin.views.closures⟩
      identity := hin.identity.of_arenasExtend grow
      forward := fun r mem => by
        obtain ⟨h, raw, row, den⟩ := hin.forward r mem
        exact ⟨h, raw, row, den.mono grow⟩
      backward := fun h raw row => by
        obtain ⟨r, mem, den⟩ := hin.backward h raw row
        exact ⟨r, mem, den.mono grow⟩ }, grow, frame, fun phys => ⟨phys.core.of_core_frame store frame,
      phys.partialShape, live⟩⟩

/-- The entry refusing: the input is unchanged and keeps the failed core. -/
private theorem BlockInputNeutral.failCore {s : parse.Input} {k : Model.K} {g : RepGhost} {rows : List Model.Row}
    (hin : BlockInputNeutral s k g rows) : NeutralFailCore s s g rows :=
  ⟨hin.unpoisoned, ArenasExtend.refl _, ⟨g.rows, hin.store, hin.forward⟩,
    ⟨hin.caches.baseHolder, hin.caches.constant⟩, hin.marks, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- m3-inductive §1.7, §1.8: the lowering of a generated `add_typed` run on a legal cursor. Either it refuses before
`check_block`, with the failed core, or it reaches `check_block` on a legal suffix of the cursor at the lowered input
`s₁`, which differs from `s` only in its terms (the header's universe levels), with the source facts of the lowering
(`LoweredBlock`). -/
theorem add_typed_lowering_runP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {rows : List Model.Row}
    {o : Option InputId} {q : Cursor pureSignature} {block : declaration.InductiveBlock}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hin : BlockInputNeutral s k g rows)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.add_typed s block) q = .ok (result, s')) :
    (∃ err, result = .Err err ∧ NeutralFailCore s s' g rows ∧ BlockPackedFrame s s' ∧
      (RepPhys s g.rows → ∃ rows', RepPhysFailed s' rows' ∧
        ∀ r ∈ rows, ∃ h raw, rows' h = some raw ∧ DenotesRow s' raw r)) ∨
    ∃ (inds : alloc.vec.Vec inductive.Ind) (ctors0 ctors : alloc.vec.Vec inductive.Ctor)
      (header : inductive.BlockHeader) (s₁ : parse.Input) (q₁ : Cursor pureSignature),
      (∃ used, q = used ++ q₁) ∧ AllReplies (LegalReply pureClosures o) q₁ ∧
      bodyAt (Twin.Body.Kernel.inductive.check_block s₁ inds ctors header .Generated) q₁ = .ok (result, s') ∧
      LoweredBlock s block inds ctors0 ctors header s₁ ∧
      s₁ = { s with t := s₁.t } ∧ (∀ h, Declared s₁ h ↔ Declared s h) ∧
      BlockInputNeutral s₁ k g rows ∧ ArenasExtend s s₁ ∧ BlockPackedFrame s s₁ ∧
      (RepPhys s g.rows → RepPhys s₁ g.rows) := by
  obtain ⟨rest, run⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.inductive.add_typed.eq_body] at run
  obtain ⟨it, itRun, run⟩ := body_bind_lift_ok run
  obtain ⟨m, mapRun, run⟩ := body_bind_lift_ok run
  obtain ⟨names, namesRun, run⟩ := body_bind_lift_ok run
  obtain ⟨iter, iterRun, run⟩ := body_bind_lift_ok run
  unfold core.slice.Slice.iter at itRun
  cases Result.ok_injective itRun
  simp only [core.iter.traits.iterator.Iterator.map.default] at mapRun
  cases Result.ok_injective mapRun
  have namesEq : names.val = block.types.val.map (·.signature.name) := by
    simpa [sliceRest, vec_deref_val] using collect_map_slice (g := fun t : declaration.Inductive => t.signature.name)
      (fun _ _ => ⟨(), rfl⟩) namesRun
  unfold alloc.vec.IntoIteratorVec.into_iter at iterRun
  cases Result.ok_injective iterRun
  rcases add_typed_loop_run hin.store hq run with ⟨err, rfl, hs⟩ |
    ⟨indsA, ctorsA, inds, ctors0, header, s₁, indsEq, ctorsEq, indRows, ctorRows, headerRun, finish⟩
  · subst s'
    exact .inl ⟨err, rfl, hin.failCore, BlockPackedFrame.refl s, fun phys => ⟨g.rows, phys.core, hin.forward⟩⟩
  have indsVal : inds.val = indsA := by simpa [alloc.vec.Vec.new] using indsEq
  have ctorsVal : ctors0.val = ctorsA := by simpa [alloc.vec.Vec.new] using ctorsEq
  obtain ⟨-, i0, first, -, psEq, levelsRun, shape⟩ := block_header_ok headerRun
  have i0mem : i0 ∈ indsA := by
    rw [← indsVal]
    exact List.mem_of_getElem? (by simpa [vec_deref_val] using first)
  obtain ⟨tyb, -, lowered, -⟩ := HostBridge.forall₂_mem_right indRows i0mem
  obtain ⟨-, -, -, -, -, -, -, hparams, -, -⟩ := into_decl_ok lowered
  have namesBound : ∀ p ∈ (alloc.vec.Vec.deref header.ps).val, p.val < arenaLen s.env.names := by
    intro p hp
    rw [psEq, vec_deref_val] at hp
    obtain ⟨_, cell⟩ := hparams p hp
    exact hin.store.keys.tables.1.some_lt cell
  obtain ⟨hin₁, grow, packed, physStep⟩ := BlockInputNeutral.param_levels hin namesBound levelsRun
  rw [← shape] at hin₁ grow packed physStep
  rcases finish with ⟨err, -, rfl, hs⟩ | ⟨ctors, q₁, orderRun, used, legal₁, check⟩
  · subst s'
    exact .inl ⟨err, rfl, NeutralFailCore.of_lowered shape grow hin₁.failCore, packed,
      fun phys => ⟨g.rows, (physStep phys).core, hin₁.forward⟩⟩
  refine .inr ⟨inds, ctors0, ctors, header, s₁, q₁, used, legal₁, check, ⟨?_, ?_, headerRun, orderRun⟩, shape,
    fun h => ?_, hin₁, grow, packed, physStep⟩
  · rw [indsVal]
    exact indRows.imp fun _ _ ⟨a, b, c, d, e, f, g', h'⟩ => ⟨a, b, c, d, e, f, g', h'.trans namesEq⟩
  · rw [ctorsVal]
    exact ctorRows
  · rw [shape]
    exact Iff.rfl

/-- A signature `Signature::into_decl` accepts as an axiom gives a row whose handles and names lie in the input's
arenas, named as the signature, with distinct parameters and no identity. -/
private theorem lowered_axiom_bounds {s : parse.Input}
    {raw : declaration.Signature} {u : Bool} {d : env.Decl}
    (keys : NameKeysOK s.env) (terms : TermsPhysOK s.t)
    (call : declaration.Signature.into_decl raw s .Axiom u false = .ok (.Ok d)) :
    DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d ∧ d.name = raw.name ∧
      d.params.val.Nodup ∧ d.identity = none := by
  obtain ⟨same, _, _, kind, _, _, hname, hparams, nodup, hty⟩ := into_decl_ok call
  have identity := (signature_into_decl_ok call).2.2.2.2.2.2.1
  have nameBound := let ⟨_, cell⟩ := hname; keys.tables.1.some_lt cell
  have paramsBound : ∀ p ∈ d.params.val, p.val < arenaLen s.env.names := fun p hp =>
    let ⟨_, cell⟩ := hparams p hp; keys.tables.1.some_lt cell
  have typeBound := let ⟨_, cell⟩ := hty; terms.store.terms.store.packed.some_lt cell
  refine ⟨⟨typeBound, ?_⟩, ⟨nameBound, paramsBound, ?_⟩, same, nodup, identity⟩ <;> rw [kind] <;> trivial

/-- m3-inductive §1.8: the lowered records and the header are well formed at the input with the header's levels. -/
private theorem LoweredBlock.inputsWF {s₀ s : parse.Input} {block : declaration.InductiveBlock}
    {inds : alloc.vec.Vec inductive.Ind} {ctors0 ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader}
    (keys : NameKeysOK s₀.env) (terms : TermsPhysOK s₀.t) (termNames : TermNamesIn s₀.t s₀.env.names)
    (lowered : LoweredBlock s₀ block inds ctors0 ctors header s) :
    BlockInputsWF s inds.val ctors.val ∧ BlockHeaderWF s header := by
  obtain ⟨namesEq, i0, first, -, psEq, levelsRun, shape⟩ := block_header_ok lowered.header
  have env : s.env = s₀.env := by rw [shape]
  -- Each type's record and its name bound at the entry.
  have typeOf : ∀ ind ∈ inds.val, ∃ tyb ∈ block.types.val,
      DeclHandlesIn s₀.t ind.d ∧ DeclNamesIn (arenaLen s₀.env.names) ind.d ∧ ind.d.name = tyb.signature.name ∧
      ind.ctors.val = tyb.constructors.val.map (·.signature.name) ∧
      ind.all.val = block.types.val.map (·.signature.name) := by
    intro ind mem
    obtain ⟨tyb, tybMem, rel⟩ := HostBridge.forall₂_mem_right lowered.types mem
    obtain ⟨h, n, nm, -, -⟩ := lowered_axiom_bounds keys terms rel.1
    exact ⟨tyb, tybMem, h, n, nm, rel.2.2.2.1, rel.2.2.2.2.2.2.2⟩
  have typeName : ∀ tyb ∈ block.types.val, tyb.signature.name.val < arenaLen s₀.env.names := by
    intro tyb mem
    obtain ⟨ind, -, rel⟩ := HostBridge.forall₂_mem_right lowered.types.flip mem
    obtain ⟨-, n, nm, -, -⟩ := lowered_axiom_bounds keys terms rel.1
    exact nm ▸ n.1
  have submittedOf : ∀ c ∈ ctors0.val, ∃ tyb ∈ block.types.val,
      DeclHandlesIn s₀.t c.d ∧ DeclNamesIn (arenaLen s₀.env.names) c.d ∧ c.induct = tyb.signature.name := by
    intro c mem
    obtain ⟨p, pMem, rel⟩ := HostBridge.forall₂_mem_right lowered.submitted mem
    obtain ⟨tyb, tybMem, inner⟩ := List.mem_flatMap.mp pMem
    obtain ⟨⟨cb, j⟩, -, rfl⟩ := List.mem_map.mp inner
    obtain ⟨h, n, -, -, -⟩ := lowered_axiom_bounds keys terms rel.1
    exact ⟨tyb, tybMem, h, n, rel.2.1⟩
  have ctorName : ∀ tyb ∈ block.types.val, ∀ cb ∈ tyb.constructors.val,
      cb.signature.name.val < arenaLen s₀.env.names := by
    intro tyb tybMem cb cbMem
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp cbMem
    have zmem : (cb, j) ∈ tyb.constructors.val.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (by simp [hj, hget])
    have pMem : (tyb, j, cb) ∈ block.types.val.flatMap fun t => t.constructors.val.zipIdx.map fun (cb, j) => (t, j, cb) :=
      List.mem_flatMap.mpr ⟨tyb, tybMem, List.mem_map.mpr ⟨(cb, j), zmem, rfl⟩⟩
    obtain ⟨c, -, rel⟩ := HostBridge.forall₂_mem_right lowered.submitted.flip pMem
    obtain ⟨-, n, nm, -, -⟩ := lowered_axiom_bounds keys terms rel.1
    exact nm ▸ n.1
  -- The header's parameter levels.
  have i0Mem : i0 ∈ inds.val := List.mem_of_getElem? (by simpa [vec_deref_val] using first)
  obtain ⟨-, -, -, i0Names, -⟩ := typeOf i0 i0Mem
  have psBound : ∀ p ∈ (alloc.vec.Vec.deref header.ps).val, p.val < arenaLen s₀.env.names := by
    intro p hp
    rw [psEq, vec_deref_val] at hp
    exact i0Names.2.1 p hp
  obtain ⟨terms', -, pre, levelBounds⟩ := terms_param_levels_frame terms termNames psBound levelsRun
  obtain ⟨termLe, levelLe⟩ := terms_prefix_lens terms terms' pre
  refine ⟨⟨fun ind mem => ?_, fun c mem => ?_⟩, ⟨fun n mem => ?_, fun p mem => ?_, fun l mem => levelBounds l mem⟩⟩
  · obtain ⟨tyb, tybMem, h, n, -, ctorsEq, allEq⟩ := typeOf ind mem
    rw [env]
    refine ⟨DeclHandlesIn.grow_bounds termLe levelLe h, n, fun c cm => ?_, fun a am => ?_⟩
    · rw [ctorsEq] at cm
      obtain ⟨cb, cbMem, rfl⟩ := List.mem_map.mp cm
      exact ctorName tyb tybMem cb cbMem
    · rw [allEq] at am
      obtain ⟨tyb', tybMem', rfl⟩ := List.mem_map.mp am
      exact typeName tyb' tybMem'
  · obtain ⟨tyb, tybMem, h, n, induct⟩ := submittedOf c (ordered_ctors_mem lowered.ordered c mem)
    rw [env]
    exact ⟨DeclHandlesIn.grow_bounds termLe levelLe h, n, induct ▸ typeName tyb tybMem⟩
  · rw [namesEq] at mem
    obtain ⟨ind, indMem, rfl⟩ := List.mem_map.mp (by simpa [vec_deref_val] using mem)
    obtain ⟨-, -, -, n, -⟩ := typeOf ind indMem
    rw [env]; exact n.1
  · rw [env]; exact psBound p (by simpa [vec_deref_val] using mem)

/-- m3-inductive §1.8: every lowered constructor has `identity = none`, from `ordered_ctors_mem`,
`lowered.submitted`, and `signature_into_decl_ok`. -/
private theorem LoweredBlock.ctors_identity {s₀ s : parse.Input} {block : declaration.InductiveBlock}
    {inds : alloc.vec.Vec inductive.Ind} {ctors0 ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    (lowered : LoweredBlock s₀ block inds ctors0 ctors header s) : ∀ c ∈ ctors.val, c.d.identity = none := by
  intro c hc
  have hc0 : c ∈ ctors0.val := ordered_ctors_mem lowered.ordered c hc
  obtain ⟨p, -, hsub⟩ := forall₂_exists_left lowered.submitted c hc0
  exact (signature_into_decl_ok hsub.1).2.2.2.2.2.2.1

/-- m3-inductive §1.8: every lowered constructor's field count fits in `U32` (so `≤ 2 ^ 32`), from
`ordered_ctors_mem`, `lowered.submitted`, and the source `U32` field bound. -/
private theorem LoweredBlock.ctors_fields {s₀ s : parse.Input} {block : declaration.InductiveBlock}
    {inds : alloc.vec.Vec inductive.Ind} {ctors0 ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    (lowered : LoweredBlock s₀ block inds ctors0 ctors header s) : ∀ c ∈ ctors.val, c.fields.val ≤ 2 ^ 32 := by
  intro c hc
  have hc0 : c ∈ ctors0.val := ordered_ctors_mem lowered.ordered c hc
  obtain ⟨p, -, hsub⟩ := forall₂_exists_left lowered.submitted c hc0
  rw [hsub.2.2.2.2]
  exact Nat.le_of_lt p.2.2.fields.hBounds

/-- The constructor row built from one source constructor at its position in the former's list. -/
private def LoweredCtor (s : parse.Input) (np parent : U32)
    (raw : declaration.Constructor × Nat) (ctor : inductive.Ctor) : Prop :=
  declaration.Signature.into_decl raw.1.signature s .Axiom raw.1.unsafe_ false = .ok (.Ok ctor.d) ∧
  ctor.induct = parent ∧ ctor.index.val = raw.2 ∧ ctor.params.val = np.val ∧
  ctor.fields.val = raw.1.fields.val

/-- One former and its own constructors before the final ordering step. -/
private def LoweredFormer (s : parse.Input) (np : U32) (names : List U32)
    (raw : declaration.Inductive) (group : inductive.Ind × List inductive.Ctor) : Prop :=
  declaration.Signature.into_decl raw.signature s .Axiom raw.unsafe_ false = .ok (.Ok group.1.d) ∧
  group.1.params.val = np.val ∧ group.1.indices.val = raw.indices.val ∧
  group.1.all.val = names ∧
  group.1.ctors.val = raw.constructors.val.map (·.signature.name) ∧
  List.Forall₂ (LoweredCtor s np raw.signature.name) raw.constructors.val.zipIdx group.2

private theorem lowered_group_names {s : parse.Input} {np : U32} {names : List U32}
    {source : List declaration.Inductive} {groups : List (inductive.Ind × List inductive.Ctor)}
    (lowered : List.Forall₂ (LoweredFormer s np names) source groups) :
    (groups.map fun g => g.1.d.name) = source.map (·.signature.name) := by
  induction lowered with
  | nil => rfl
  | cons lowered _ ih =>
    simp only [List.map_cons, (into_decl_ok lowered.1).1, ih]

private theorem lowered_group_ctor_names {s : parse.Input} {np : U32} {names : List U32}
    {source : List declaration.Inductive} {groups : List (inductive.Ind × List inductive.Ctor)}
    (lowered : List.Forall₂ (LoweredFormer s np names) source groups) :
    groups.flatMap (fun g => g.1.ctors.val) = (groups.flatMap Prod.snd).map (·.d.name) := by
  induction lowered with
  | nil => rfl
  | @cons raw group raws groups first others ih =>
    have aligned := List.Forall₂.imp
      (S := fun (pair : declaration.Constructor × Nat) (c : inductive.Ctor) =>
        pair.1.signature.name = c.d.name) (fun _ _ h => (into_decl_ok h.1).1.symm)
      first.2.2.2.2.2
    have groupNames : raw.constructors.val.map (·.signature.name) = group.2.map (·.d.name) := by
      have namesEq : ∀ {xs ys}, List.Forall₂
          (fun (pair : declaration.Constructor × Nat) (c : inductive.Ctor) => pair.1.signature.name = c.d.name) xs ys →
          xs.map (fun p => p.1.signature.name) = ys.map (·.d.name) := by
        intro xs ys h
        induction h with
        | nil => rfl
        | cons h _ ih => simp only [List.map_cons, h, ih]
      have h := namesEq aligned
      change ((raw.constructors.val.zipIdx).map ((·.signature.name) ∘ Prod.fst)) = _ at h
      rw [← List.map_map, List.zipIdx_map_fst] at h
      exact h
    simp only [List.flatMap_cons, List.map_append, first.2.2.2.2.1, groupNames, ih]

private theorem ctor_position_loop_index (c : inductive.Ctor) :
    ∀ (iter out : core.slice.iter.Iter U32) (start : Usize) (found : Option Usize),
      StdModel.positionLoop (core.iter.traits.iterator.IteratorSliceIter U32)
        inductive.ctor_position.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool iter c start =
          .ok (found, out) →
      start.val + (sliceRest iter).length ≤ Usize.max →
      c.d.name ∈ sliceRest iter →
      ∃ k, found = some k ∧ k.val = start.val + (sliceRest iter).idxOf c.d.name := by
  partial_induct StdModel.positionLoop
  intro loop ih iter out start found call fits member
  beta_reduce at call
  obtain ⟨⟨o, iter'⟩, next, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  obtain ⟨head, tail⟩ := slice_next_rest next
  cases h : sliceRest iter with
  | nil => simp [h] at member
  | cons nm ns =>
    rw [h] at head tail
    simp only [List.head?_cons, List.tail_cons] at head tail
    subst o
    obtain ⟨⟨keep, c'⟩, tested, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    simp only [inductive.ctor_position.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut] at tested
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective tested)
    by_cases same : nm = c.d.name
    · simp [same] at call
      refine ⟨start, call.1.symm, ?_⟩
      simp [same]
    · simp only [same, decide_false] at call
      have fits' : start.val + (ns.length + 1) ≤ Usize.max := by simpa [h] using fits
      have inc := Leap.Refinement.Models.usize_wrapping_succ_val start
        (len := start.val + (ns.length + 1)) (by omega) fits'
      have mem' : c.d.name ∈ sliceRest iter' := by
        rw [tail]
        simpa [h, Ne.symm same] using member
      obtain ⟨k, hk, index⟩ := ih iter' out _ found call (by rw [tail, inc]; omega) mem'
      refine ⟨k, hk, ?_⟩
      rw [List.idxOf_cons_ne _ same, index, tail, inc]
      omega

private theorem ctor_position_index {order : Slice U32} {c : inductive.Ctor} {found : Option Usize}
    (call : inductive.ctor_position order c = .ok found) (mem : c.d.name ∈ order.val) :
    ∃ k, found = some k ∧ k.val = order.val.idxOf c.d.name := by
  unfold inductive.ctor_position at call
  simp only [core.slice.Slice.iter, bind_ok] at call
  obtain ⟨⟨o, out⟩, hpos, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  cases Result.ok_injective call
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position StdModel.position at hpos
  obtain ⟨k, hk, idx⟩ := ctor_position_loop_index c _ _ _ _ hpos
    (by have h := order.property; simp only [sliceRest, List.drop_zero]; change 0 + _ ≤ _; omega)
    (by simpa [sliceRest] using mem)
  exact ⟨k, hk, by simpa [sliceRest] using idx⟩

private theorem lowered_ctor_keys (order : alloc.vec.Vec U32) :
    ∀ (ctors : List inductive.Ctor) (keys : List (inductive.Ctor × Option Usize))
      (order' : alloc.vec.Vec U32),
      StdModel.mapKeys
        inductive.ordered_ctors.closure.Insts.CoreOpsFunctionFnMutTupleShared1CtorOptionUsize.call_mut
        order ctors = .ok (keys, order') →
      (∀ c ∈ ctors, c.d.name ∈ order.val) →
      keys.map Prod.fst = ctors ∧
        ∀ x ∈ keys, ∃ k, x.2 = some k ∧ k.val = order.val.idxOf x.1.d.name := by
  intro ctors
  induction ctors with
  | nil =>
    intro keys order' call _
    cases Result.ok_injective call
    exact ⟨rfl, by simp⟩
  | cons c cs ih =>
    intro keys order' call valid
    simp only [StdModel.mapKeys] at call
    obtain ⟨⟨i, mid⟩, key, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    unfold inductive.ordered_ctors.closure.Insts.CoreOpsFunctionFnMutTupleShared1CtorOptionUsize.call_mut at key
    obtain ⟨found, pos, key⟩ := Leap.Refinement.Fixpoint.bind_eq_ok key
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective key)
    obtain ⟨⟨rest, last⟩, hrest, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    obtain ⟨firsts, hk⟩ := ih rest last hrest (fun x hx => valid x (List.mem_cons_of_mem _ hx))
    refine ⟨by simp [firsts], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have h := ctor_position_index (order := alloc.vec.Vec.deref order) (c := c) pos
        (by simpa [alloc.vec.Vec.deref] using valid c List.mem_cons_self)
      simpa [alloc.vec.Vec.deref] using h
    · exact hk x hx

private theorem insertByKey_append_of_gt {α β : Type} (cmp : β → β → Result Ordering)
    (x : α × β) (xs : List (α × β))
    (h : ∀ y ∈ xs, cmp x.2 y.2 = .ok .gt) :
    StdModel.insertByKey cmp x xs = .ok (xs ++ [x]) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [StdModel.insertByKey, h y List.mem_cons_self, bind_ok,
      ih (fun z hz => h z (List.mem_cons_of_mem _ hz)), List.cons_append]

private theorem insertionSortByKeyGo_of_ordered {α β : Type} (cmp : β → β → Result Ordering)
    (outer inner : List (α × β))
    (ord : List.Pairwise (fun a b => cmp b.2 a.2 = .ok .gt) (outer ++ inner)) :
    StdModel.insertionSortByKeyGo cmp outer inner = .ok (outer ++ inner) := by
  induction inner generalizing outer with
  | nil => simp only [StdModel.insertionSortByKeyGo, List.append_nil]
  | cons x xs ih =>
    have ins := insertByKey_append_of_gt cmp x outer
      (fun y hy => (List.pairwise_append.mp ord).2.2 y hy x List.mem_cons_self)
    simp only [StdModel.insertionSortByKeyGo, ins, bind_ok]
    simpa only [List.append_assoc, List.singleton_append] using
      ih (outer ++ [x]) (by simpa only [List.append_assoc, List.singleton_append] using ord)

private theorem ordered_ctors_sorted_input {inds : Slice inductive.Ind}
    {ctors ordered : alloc.vec.Vec inductive.Ctor}
    (orderMatches : inds.val.flatMap (·.ctors.val) = ctors.val.map (·.d.name))
    (distinct : (ctors.val.map (·.d.name)).Nodup)
    (call : inductive.ordered_ctors inds ctors = .ok (.Ok ordered)) :
    ordered.val = ctors.val := by
  unfold inductive.ordered_ctors at call
  obtain ⟨order, generated, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  have orderEq := (ctor_order_val generated).trans orderMatches
  dsimp only at call
  split at call
  · obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    cases Result.ok_injective call
  · obtain ⟨b, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    cases b with
    | false =>
      obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      cases Result.ok_injective call
    | true =>
      simp only [↓reduceIte, lift, alloc.vec.Vec.deref_mut, bind_ok] at call
      obtain ⟨out, sort, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      cases Result.ok_injective call
      unfold alloc.slice.Slice.sort_by_key at sort
      obtain ⟨⟨keyed, order'⟩, setKeys, sort⟩ := Leap.Refinement.Fixpoint.bind_eq_ok sort
      obtain ⟨sorted, hsorted, sort⟩ := Leap.Refinement.Fixpoint.bind_eq_ok sort
      have ⟨items, eachKey⟩ := lowered_ctor_keys order _ _ order' setKeys
        (fun c hc => by rw [orderEq]; exact List.mem_map.mpr ⟨c, hc, rfl⟩)
      change keyed.map Prod.fst = ctors.val at items
      have fit : List.Pairwise (fun a b : inductive.Ctor × Option Usize =>
          (core.option.Option.Insts.CoreCmpOrd core.cmp.OrdUsize).cmp b.2 a.2 = .ok .gt) keyed := by
        apply List.pairwise_iff_getElem.mpr
        intro i j hi hj lt
        obtain ⟨ki, hki, vi⟩ := eachKey keyed[i] (List.getElem_mem hi)
        obtain ⟨kj, hkj, vj⟩ := eachKey keyed[j] (List.getElem_mem hj)
        have hkeyAt : ∀ (n : Nat) (hn : n < keyed.length),
            order.val.idxOf keyed[n].1.d.name = n := by
          intro n hn
          have hm : n < order.val.length := by rw [orderEq, List.length_map, ← items, List.length_map]; exact hn
          have atN : order.val[n] = keyed[n].1.d.name := by
            simp only [orderEq, ← items, List.getElem_map]
          have mem : keyed[n].1.d.name ∈ order.val := atN ▸ List.getElem_mem hm
          have index := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem)
          exact (List.Nodup.getElem_inj_iff (orderEq.symm ▸ distinct)).mp (index.trans atN.symm)
        rw [hkeyAt i hi] at vi
        rw [hkeyAt j hj] at vj
        rw [hki, hkj]
        change lift (core.cmp.impls.OrdUsize.cmp kj ki) = .ok .gt
        change lift (compare kj.val ki.val) = .ok .gt
        rw [Nat.compare_eq_gt.mpr (by omega : ki.val < kj.val)]
        rfl
      have fixed : StdModel.insertionSortByKey
          (core.option.Option.Insts.CoreCmpOrd core.cmp.OrdUsize).cmp keyed = .ok keyed := by
        cases keyed with
        | nil => rfl
        | cons a rest => exact insertionSortByKeyGo_of_ordered _ ([a]) rest fit
      rw [fixed] at hsorted
      cases Result.ok_injective hsorted
      dsimp only at sort
      split at sort
      · cases Result.ok_injective sort
        simpa only [alloc.vec.Vec.val, Slice.from_val] using items
      · simp at sort

private theorem lowered_parent {s : parse.Input} {np : U32} {names : List U32}
    {source : List declaration.Inductive} {groups : List (inductive.Ind × List inductive.Ctor)}
    (lowered : List.Forall₂ (LoweredFormer s np names) source groups) :
    ∀ g ∈ groups, ∀ c ∈ g.2, c.induct = g.1.d.name := by
  intro g hg c hc
  obtain ⟨raw, _, lower⟩ := forall₂_mem_right' lowered hg
  obtain ⟨_, _, step⟩ := forall₂_mem_right' lower.2.2.2.2.2 hc
  exact step.2.1.trans (into_decl_ok lower.1).1.symm

private theorem filter_lowered_group
    (groups : List (inductive.Ind × List inductive.Ctor))
    (distinct : (groups.map (fun g => g.1.d.name)).Nodup)
    (parent : ∀ g ∈ groups, ∀ c ∈ g.2, c.induct = g.1.d.name)
    (g : inductive.Ind × List inductive.Ctor) (mem : g ∈ groups) :
    (groups.flatMap Prod.snd).filter (fun c => c.induct == g.1.d.name) = g.2 := by
  induction groups with
  | nil => cases mem
  | cons first tail ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp mem with rfl | inTail
    · have hself : g.2.filter (fun c => c.induct == g.1.d.name) = g.2 := by
        apply List.filter_eq_self.mpr
        intro c hc
        simp [parent g List.mem_cons_self c hc]
      have hothers : (tail.flatMap Prod.snd).filter (fun c => c.induct == g.1.d.name) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro c hc
        obtain ⟨other, ho, hm⟩ := List.mem_flatMap.mp hc
        have hne : other.1.d.name ≠ g.1.d.name := fun eq =>
          distinct.1 (List.mem_map.mpr ⟨other, ho, eq⟩)
        simp [parent other (List.mem_cons_of_mem _ ho) c hm, hne]
      simp only [List.flatMap_cons, List.filter_append, hself, hothers, List.append_nil]
    · have hne : first.1.d.name ≠ g.1.d.name := fun eq =>
        distinct.1 (List.mem_map.mpr ⟨g, inTail, eq.symm⟩)
      have hfirst : first.2.filter (fun c => c.induct == g.1.d.name) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro c hc
        simp [parent first List.mem_cons_self c hc, hne]
      have rest := ih distinct.2 (fun other ho => parent other (List.mem_cons_of_mem _ ho)) inTail
      simp only [List.flatMap_cons, List.filter_append, hfirst, List.nil_append, rest]

private theorem lowered_ctors_denote {s after : parse.Input}
    {np nm : U32} (phys : DenotationArenasOK s) (grow : ArenasExtend s after) :
    ∀ (raw : List declaration.Constructor) (ctors : List inductive.Ctor) (offset : Nat),
      List.Forall₂ (LoweredCtor s np nm) (raw.zipIdx offset) ctors →
      ∃ models,
        List.Forall₂ (DenotesCtorDecl s) raw models ∧
        List.Forall₂ (fun (p : inductive.Ctor × Nat) (cd : Model.CtorDecl) =>
          DenotesSig after p.1.d cd.sig ∧ p.1.d.params.val.Nodup ∧ p.1.d.«partial» = false ∧
          p.1.induct = nm ∧ p.1.index.val = p.2 ∧ p.1.params.val = np.val ∧
          p.1.fields.val = cd.fields ∧ p.1.d.unsafe_ = cd.unsafeFlag)
          (ctors.zipIdx offset) models := by
  intro raw
  induction raw with
  | nil =>
    intro ctors offset lower
    cases lower
    exact ⟨[], .nil, .nil⟩
  | cons src srcs ih =>
    intro ctors offset lower
    rw [List.zipIdx_cons] at lower
    cases lower with
    | @cons _ ctor _ rest step tail =>
      obtain ⟨sig, rawDen, den, nodup, _, safe, part, _⟩ := into_decl_denotes_of_arenas phys step.1
      obtain ⟨models, rawModels, ctorModels⟩ := ih rest (offset + 1) tail
      refine ⟨⟨sig, src.fields.val, src.unsafe_⟩ :: models, .cons ⟨rawDen, rfl, rfl⟩ rawModels, ?_⟩
      rw [List.zipIdx_cons]
      exact .cons ⟨den.mono grow, nodup, part, step.2.1, step.2.2.1, step.2.2.2.1,
        step.2.2.2.2, safe⟩ ctorModels

private theorem lowered_formers_denote {s after : parse.Input}
    {np : U32} {names : List U32}
    (phys : DenotationArenasOK s) (grow : ArenasExtend s after)
    (ctors : List inductive.Ctor) :
    ∀ (source : List declaration.Inductive) (groups : List (inductive.Ind × List inductive.Ctor)),
      List.Forall₂ (LoweredFormer s np names) source groups →
      (∀ g ∈ groups, (ctors.filter (fun c => c.induct == g.1.d.name)) = g.2) →
      ∃ models,
        List.Forall₂ (DenotesIndDecl s) source models ∧
        List.Forall₂ (fun (ind : inductive.Ind) (t : Model.IndDecl) =>
          DenotesSig after ind.d t.sig ∧ ind.d.params.val.Nodup ∧ ind.d.«partial» = false ∧
          ind.all.val = names ∧ ind.ctors.val = (ctors.filter (fun c => c.induct == ind.d.name)).map (·.d.name) ∧
          ind.params.val = np.val ∧ ind.indices.val = t.indices ∧ ind.d.unsafe_ = t.unsafeFlag ∧
          List.Forall₂ (fun (p : inductive.Ctor × Nat) (cd : Model.CtorDecl) =>
            DenotesSig after p.1.d cd.sig ∧ p.1.d.params.val.Nodup ∧ p.1.d.«partial» = false ∧
            p.1.induct = ind.d.name ∧ p.1.index.val = p.2 ∧ p.1.params.val = np.val ∧
            p.1.fields.val = cd.fields ∧ p.1.d.unsafe_ = cd.unsafeFlag)
            ((ctors.filter (fun c => c.induct == ind.d.name)).zipIdx) t.ctors)
          (groups.map Prod.fst) models := by
  intro source groups lower
  induction lower with
  | nil => intro _; exact ⟨[], .nil, .nil⟩
  | @cons raw g src gs h tail ih =>
    intro filtering
    obtain ⟨sig, rawDen, den, nodup, _, safe, part, _⟩ := into_decl_denotes_of_arenas phys h.1
    have nameEq := (into_decl_ok h.1).1
    obtain ⟨ctorsModel, rawCtors, ctorDen⟩ := lowered_ctors_denote phys grow _ _ 0 h.2.2.2.2.2
    have ctorNames := lowered_group_ctor_names
      (List.Forall₂.cons h (List.Forall₂.nil : List.Forall₂ (LoweredFormer s np names) ([]) ([])))
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at ctorNames
    have same := filtering g List.mem_cons_self
    obtain ⟨rest, rawRest, denRest⟩ := ih (fun other ho => filtering other (List.mem_cons_of_mem _ ho))
    refine ⟨⟨sig, raw.indices.val, ctorsModel, raw.unsafe_⟩ :: rest,
      .cons ⟨rawDen, rfl, rawCtors, rfl⟩ rawRest, .cons ?_ denRest⟩
    refine ⟨den.mono grow, nodup, part, h.2.2.2.1, ?_, h.2.1, h.2.2.1, safe, ?_⟩
    · rw [same]; exact ctorNames
    · rw [same, nameEq]; exact ctorDen

/-- Split the submission at the constructor count of each source former. -/
private theorem lowered_submission_groups {s : parse.Input} {np : U32} {names : List U32}
    {types : List declaration.Inductive} {inds : List inductive.Ind} {ctors : List inductive.Ctor}
    (typesRun : List.Forall₂ (LoweredInd s np names) types inds)
    (submitted : List.Forall₂ (LoweredSubmitted s np) (submittedOf types) ctors) :
    ∃ groups, List.Forall₂ (LoweredFormer s np names) types groups ∧
      groups.map Prod.fst = inds ∧ groups.flatMap Prod.snd = ctors := by
  induction typesRun generalizing ctors with
  | nil =>
    cases submitted
    exact ⟨[], .nil, rfl, rfl⟩
  | @cons raw ind types inds step _ ih =>
    unfold submittedOf at submitted
    rw [List.flatMap_cons] at submitted
    obtain ⟨cs, rest, rfl, first, tail⟩ := forall₂_append_left_inv submitted
    rw [List.forall₂_map_left_iff] at first
    obtain ⟨gs, other, rfl, rfl⟩ := ih tail
    exact ⟨(ind, cs) :: gs, .cons ⟨step.1, step.2.1, step.2.2.1, step.2.2.2.2.2.2.2,
      step.2.2.2.1, first⟩ other, rfl, rfl⟩

/-- Distinct names make the submitted family order stable under sorting and recover each group by filtering. -/
private theorem LoweredBlock.group_order {s₀ s : parse.Input} {block : declaration.InductiveBlock}
    {inds : alloc.vec.Vec inductive.Ind} {ctors0 ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    (lowered : LoweredBlock s₀ block inds ctors0 ctors header s)
    (hdistinct : (blockNames inds.val ctors.val List.nil).Nodup) :
    ∃ groups, List.Forall₂ (LoweredFormer s₀ block.params header.names.val) block.types.val groups ∧
      groups.map Prod.fst = inds.val ∧ groups.flatMap Prod.snd = ctors.val ∧
      ∀ g ∈ groups, ctors.val.filter (fun c => c.induct == g.1.d.name) = g.2 := by
  obtain ⟨gs, rel, hi, hc⟩ := lowered_submission_groups
    (names := block.types.val.map (fun t : declaration.Inductive => t.signature.name))
    (types := block.types.val) (inds := inds.val) (ctors := ctors0.val)
    (np := block.params) (s := s₀) lowered.types lowered.submitted
  have hn := (block_header_ok lowered.header).1
  rw [vec_deref_val, ← hi, List.map_map] at hn
  have names : header.names.val = block.types.val.map (·.signature.name) :=
    hn.trans (lowered_group_names rel)
  simp only [blockNames, List.map_nil, List.append_nil, List.nodup_append] at hdistinct
  have orderEq : (alloc.vec.Vec.deref inds).val.flatMap (·.ctors.val) = ctors0.val.map (·.d.name) := by
    rw [vec_deref_val, ← hi, ← hc, List.flatMap_map]
    exact lowered_group_ctor_names rel
  have distinct := ((ordered_ctors_ok lowered.ordered).1.map (·.d.name)).nodup_iff.mp hdistinct.2.1
  have sorted := ordered_ctors_sorted_input orderEq distinct lowered.ordered
  have formerDistinct := hdistinct.1
  rw [← hi, List.map_map] at formerDistinct
  rw [names, sorted, ← hc]
  exact ⟨gs, rel, hi, rfl, filter_lowered_group gs formerDistinct (lowered_parent rel)⟩

/-- m3-inductive §1.8: on acceptance, distinctness of the reserved block names together with the lowering records
and `ordered_ctors` sort equation yields the model block, its denotation at `s₀` and `s`, and `CtorsFamilyMajor`. -/
private theorem LoweredBlock.denotes {s₀ s : parse.Input} {k : Model.K} {g : RepGhost} {rows : List Model.Row}
    {block : declaration.InductiveBlock} {inds : alloc.vec.Vec inductive.Ind}
    {ctors0 ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    (hin₀ : BlockInputNeutral s₀ k g rows) (lowered : LoweredBlock s₀ block inds ctors0 ctors header s)
    (shape : s = { s₀ with t := s.t })
    (hdistinct : (blockNames inds.val ctors.val List.nil).Nodup) :
    ∃ b : Model.BlockDecl, DenotesInductiveBlock s₀ block b ∧ DenotesBlockInputs s inds.val ctors.val header b ∧
      CtorsFamilyMajor inds.val ctors.val := by
  obtain ⟨gs, rel, hi, hc, filtering⟩ := lowered.group_order hdistinct
  obtain ⟨names, i₀, first, np, ps, levels, -⟩ := block_header_ok lowered.header
  rw [vec_deref_val] at names first
  obtain ⟨raw, -, step⟩ := HostBridge.forall₂_mem_right lowered.types (List.mem_of_getElem? first)
  obtain ⟨-, bounds, -, nodup, -⟩ := lowered_axiom_bounds hin₀.store.keys hin₀.store.terms step.1
  have psBound : ∀ p ∈ (alloc.vec.Vec.deref header.ps).val, p.val < arenaLen s₀.env.names := by
    rw [vec_deref_val, ps]
    exact bounds.2.1
  have grow := (hin₀.param_levels psBound levels).2.1
  rw [← shape] at grow
  have arenas : DenotationArenasOK s₀ := ⟨hin₀.store.keys, hin₀.store.terms, hin₀.store.termNames⟩
  obtain ⟨models, den, inputs⟩ := lowered_formers_denote arenas grow ctors.val _ _ rel filtering
  rw [hi] at inputs
  refine ⟨⟨block.params.val, models⟩, ⟨rfl, den⟩,
    ⟨?_, ?_, names, ?_, ?_, ?_, ?_, ?_, inputs⟩, ?_⟩
  · intro empty
    simp [empty] at first
  · rw [np]; exact step.2.1
  · rw [ps]; exact nodup
  · intro i rest eq
    rw [eq, List.getElem?_cons_zero] at first
    rw [ps, Option.some.inj first]
  · have cells := (terms_param_levels_cells levels hin₀.store.terms.levels).flip
    rwa [vec_deref_val] at cells
  · intro c mem
    rw [← hc] at mem
    obtain ⟨g, hg, hm⟩ := List.mem_flatMap.mp mem
    rw [names, ← hi, List.map_map, lowered_parent rel g hg c hm]
    exact List.mem_map_of_mem hg
  · obtain ⟨perm, -, len⟩ := ordered_ctors_ok lowered.ordered
    rw [vec_deref_val, List.length_flatMap] at len
    exact perm.length_eq.trans len.symm
  · unfold CtorsFamilyMajor
    rw [← hi, List.flatMap_map]
    exact hc.symm.trans (List.flatMap_congr fun g hg => (filtering g hg).symm)

/-- m3-inductive §1.7, §2.1: an accepting generated `check_block_with_store` run (`.Generated`) splits into the
actual sub-runs of its stages, on consecutive segments of the cursor, in the order of `inductive.rs:774-819`. The
stage bodies are kept as runs: the front stages, `install_inductive_metadata` and `validate_all` never poll and are
source calls through their transfers, while `generate_nested` reaches the cancellation poll. -/
private theorem check_block_with_store_accepted_runs {s s' : parse.Input} {checks checks' : nbe.Store}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    {q rest : Cursor pureSignature}
    (hrun : (Twin.Body.Kernel.inductive.check_block_with_store s checks inds ctors header .Generated).eval
      (Twin.Body.Kernel.inductive.check_block_with_store s checks inds ctors header .Generated).entry q =
        .ok ((.Ok (), s', checks'), rest)) :
    ∃ (first : inductive.Ind) (input1 input3 input4 input5 : parse.Input) (used : NameSet)
      (recnames : alloc.vec.Vec U32) (generated : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize)
      (result : U32) (idx : alloc.vec.Vec U32) (used' : NameSet) (recs : Slice inductive.Rec)
      (q₁ q₂ q₃ q₄ q₅ q₆ q₇ q₈ q₉ : Cursor pureSignature),
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice inductive.Ind) inds 0#usize = .ok first ∧
      lift (Array.to_slice (Std.Array.empty inductive.Rec)) = .ok recs ∧
      (Twin.Body.Kernel.inductive.check_block_closed s inds.deref ctors.deref .Generated).eval
        (Twin.Body.Kernel.inductive.check_block_closed s inds.deref ctors.deref .Generated).entry q =
          .ok (.Ok (), q₁) ∧
      (Twin.Body.Kernel.inductive.check_block_literals s inds.deref ctors.deref .Generated).eval
        (Twin.Body.Kernel.inductive.check_block_literals s inds.deref ctors.deref .Generated).entry q₁ =
          .ok ((.Ok (), input1), q₂) ∧
      (Twin.Body.Kernel.inductive.reserve_names input1 inds.deref ctors.deref recs).eval
        (Twin.Body.Kernel.inductive.reserve_names input1 inds.deref ctors.deref recs).entry q₂ =
          .ok (.Ok used, q₃) ∧
      inductive.check_ind_metadata inds.deref header.np header.ps.deref header.names.deref first.d.unsafe_ =
        .ok (.Ok ()) ∧
      (Twin.Body.Kernel.inductive.check_ctor_params input1 ctors.deref header.ps.deref header.np header.names.deref
          header.levels.deref first.d.unsafe_).eval
        (Twin.Body.Kernel.inductive.check_ctor_params input1 ctors.deref header.ps.deref header.np header.names.deref
          header.levels.deref first.d.unsafe_).entry q₃ = .ok (.Ok (), q₄) ∧
      (Twin.Body.Kernel.inductive.reject_block_nested_names input1 inds.deref ctors.deref).eval
        (Twin.Body.Kernel.inductive.reject_block_nested_names input1 inds.deref ctors.deref).entry q₄ =
          .ok (.Ok (), q₅) ∧
      (Twin.Body.Kernel.inductive.reserved_recursor_names input1 header.names.deref).eval
        (Twin.Body.Kernel.inductive.reserved_recursor_names input1 header.names.deref).entry q₅ =
          .ok ((recnames, input3), q₆) ∧
      (Twin.Body.Kernel.inductive.check_recursor_names input3 recnames.deref header.names.deref ctors.deref).eval
        (Twin.Body.Kernel.inductive.check_recursor_names input3 recnames.deref header.names.deref ctors.deref).entry
          q₆ = .ok (.Ok (), q₇) ∧
      (Twin.Body.Kernel.inductive.generate_nested input3 checks inds.deref ctors.deref recnames.deref
          .Generated).eval
        (Twin.Body.Kernel.inductive.generate_nested input3 checks inds.deref ctors.deref recnames.deref
          .Generated).entry q₇ =
          .ok ((.Ok (generated, recursive, reflexive, nested, result, idx), input4, checks'), q₈) ∧
      inductive.check_block_with_store_loop { slice := generated.slice, i := 0 } used = .ok used' ∧
      (Twin.Body.Kernel.inductive.install_inductive_metadata input4 inds.deref recursive reflexive nested result
          idx.deref).eval
        (Twin.Body.Kernel.inductive.install_inductive_metadata input4 inds.deref recursive reflexive nested result
          idx.deref).entry q₈ = .ok (input5, q₉) ∧
      (Twin.Body.Kernel.inductive.validate_all input5 used').eval
        (Twin.Body.Kernel.inductive.validate_all input5 used').entry q₉ = .ok ((.Ok (), s'), rest) := by
  rw [Twin.Body.Kernel.inductive.check_block_with_store.eq_body] at hrun
  obtain ⟨rClosed, q₁, closed, hrun⟩ := body_bind_ok hrun
  cases rClosed with
  | Err _ => obtain ⟨h, -⟩ := body_lift_ok hrun; cases Result.ok_injective h
  | Ok _ =>
  obtain ⟨⟨rLit, input1⟩, q₂, lit, hrun⟩ := body_bind_ok hrun
  cases rLit with
  | Err _ => obtain ⟨h, -⟩ := body_lift_ok hrun; cases Result.ok_injective h
  | Ok _ =>
  obtain ⟨s4, q₃, front, hrun⟩ := body_bind_ok hrun
  obtain ⟨recs, hrecs, front⟩ := body_bind_lift_ok front
  obtain ⟨rNames, q₃', names, front⟩ := body_bind_ok front
  obtain ⟨hs4, hq₃⟩ := body_lift_ok front
  subst hq₃
  cases rNames with
  | Err _ =>
    cases Result.ok_injective hs4
    obtain ⟨h, -⟩ := body_lift_ok hrun; cases Result.ok_injective h
  | Ok used =>
  cases Result.ok_injective hs4
  dsimp only at hrun
  obtain ⟨first, hfirst, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨rMeta, hmeta, hrun⟩ := body_bind_lift_ok hrun
  cases rMeta with
  | Err _ => obtain ⟨h, -⟩ := body_lift_ok hrun; cases Result.ok_injective h
  | Ok _ =>
  obtain ⟨rParams, q₄, params, hrun⟩ := body_bind_ok hrun
  cases rParams with
  | Err _ => obtain ⟨h, -⟩ := body_lift_ok hrun; cases Result.ok_injective h
  | Ok _ =>
  obtain ⟨rNested, q₅, noNested, hrun⟩ := body_bind_ok hrun
  cases rNested with
  | Err _ => obtain ⟨h, -⟩ := body_lift_ok hrun; cases Result.ok_injective h
  | Ok _ =>
  obtain ⟨⟨recnames, input3⟩, q₆, recRun, hrun⟩ := body_bind_ok hrun
  obtain ⟨rRec, q₇, validRec, hrun⟩ := body_bind_ok hrun
  cases rRec with
  | Err _ => obtain ⟨h, -⟩ := body_lift_ok hrun; cases Result.ok_injective h
  | Ok _ =>
  obtain ⟨⟨answer, input4, outChecks⟩, q₈, generate, hrun⟩ := body_bind_ok hrun
  cases answer with
  | Err _ => obtain ⟨h, -⟩ := body_lift_ok hrun; cases Result.ok_injective h
  | Ok package =>
  obtain ⟨generated, recursive, reflexive, nested, result, idx⟩ := package
  dsimp only at hrun
  obtain ⟨iter, startIter, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨used', extend, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨input5, q₉, install, hrun⟩ := body_bind_ok hrun
  obtain ⟨⟨answer, out⟩, q₁₀, validate, hrun⟩ := body_bind_ok hrun
  obtain ⟨mapped, q₁₁, map, hrun⟩ := body_bind_ok hrun
  obtain ⟨h, hq⟩ := body_lift_ok hrun
  subst hq
  cases Result.ok_injective h
  cases answer with
  | Err _ =>
    obtain ⟨_, _, _, map⟩ := body_bind_ok map
    obtain ⟨h, -⟩ := body_lift_ok map; cases Result.ok_injective h
  | Ok _ =>
  obtain ⟨h, hq⟩ := body_lift_ok map
  subst hq
  cases Result.ok_injective h
  unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter core.slice.Slice.iter at startIter
  cases Result.ok_injective startIter
  exact ⟨first, input1, input3, input4, input5, used, recnames, generated, recursive, reflexive, nested, result,
    idx, used', recs, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉, hfirst, hrecs, closed, lit,
    names, hmeta, params, noNested, recRun, validRec, generate, extend, install, validate⟩

/-- m3-inductive §1.8, §2.3: a generated `generate_nested` run (`.Generated`) on a legal cursor, from the block stage,
keeps the neutral failed core and the packed storage on every result, cancellation included. On success it also keeps
the cache track, every lookup of the entry table and a row for every former, and bounds the generated rows and levels. -/
theorem generate_nested_run_frame {s₀ s s' : parse.Input} {checks checks' : nbe.Store} {g : RepGhost}
    {rows : List Model.Row} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × Usize × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstage : BlockStageCore s₀ g rows List.nil s checks)
    (hwf : BlockInputsWF s inds.val ctors.val)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s.env.names)
    (hfresh : (∀ ind ∈ inds.val, ∀ row ∈ rows, ¬ DenotesName s ind.d.«name» row.name) ∧
      (∀ c ∈ ctors.val, ∀ row ∈ rows, ¬ DenotesName s c.d.«name» row.name) ∧
      (∀ n ∈ recnames.val, ∀ row ∈ rows, ¬ DenotesName s n row.name))
    (hstoreLevels : ArenaWF checks.u.levels) (hstoreMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : let body := Twin.Body.Kernel.inductive.generate_nested s checks inds ctors recnames .Generated
      body.eval body.entry q = .ok ((r, s', checks'), rest)) :
    ArenasExtend s s' ∧ NeutralFailCore s₀ s' g rows ∧ BlockPackedFrame s₀ s' ∧
    (∀ recs rec refl nst res idx, r = .Ok (recs, rec, refl, nst, res, idx) →
      CacheTracked s' ∧ (∀ ind ∈ inds.val, ∃ x, lookupDeclInMap s'.env.decls ind.d.«name» = .ok (some x)) ∧
      (∀ n d, g.rows n = some d → lookupDeclInMap s'.env.decls n = .ok (some d)) ∧
      (∀ d ∈ recs.val, DeclNamesIn (arenaLen s'.env.names) d ∧ DeclHandlesIn s'.t d) ∧
      res.val < arenaLen s'.t.u.levels ∧ ∀ lv ∈ idx.val, lv.val < arenaLen s'.t.u.levels) := by
  sorry

/-- m3-inductive §1.8: an accepted legal generated `generate_nested` run on the flat branch (`may_have_nested = false`)
replays to `generateNestedReply deviceReply`, using only the §6.1 stage and store invariants. -/
private theorem generate_nested_accepted_replay_flat {s₀ s s' : parse.Input} {checks checks' : nbe.Store} {g : RepGhost}
    {rows : List Model.Row} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {nested : Usize} {result : U32}
    {idx : alloc.vec.Vec U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstage : BlockStageCore s₀ g rows List.nil s checks)
    (hstoreLevels : ArenaWF checks.u.levels) (hstoreMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (hflat : inductive.may_have_nested s inds ctors .Generated = .ok false)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : let body := Twin.Body.Kernel.inductive.generate_nested s checks inds ctors recnames .Generated
      body.eval body.entry q = .ok ((.Ok (generated, recursive, reflexive, nested, result, idx), s', checks'), rest)) :
    ∃ reply : env.Environment → DeclMapReply, (∀ ev, Leap.Host.Transfer.ArcReplyOK ev.decls (reply ev)) ∧
      generateNestedReply reply s checks inds ctors recnames .Generated =
        .ok (.Ok (generated, recursive, reflexive, nested, result, idx), s', checks') := by
  refine ⟨deviceReply, deviceReply_arcReplyOK, ?_⟩
  rw [generate_nested_eq_deviceReply]
  have hterms : EvalPollSim.TermsFlatWF s.t :=
    ⟨hstage.store.terms.store.terms.store, hstage.store.terms.levels.mem⟩
  exact EvalPollSim.inductive_generate_nested_flat_accepted hterms hstage.store.levelMap hstage.store.keys.tables.1
    hstage.store.keys.tables.2.1.base hstage.store.nameIntern hstage.store.declMap hstage.store.nameMap
    hstage.views.closures hstoreLevels hstoreMap hflat hq hrun

/-- m3-inductive §1.8: an accepted legal generated `generate_nested` run replays to `generateNestedReply` for some
observed `ArcReplyOK` borrow reply. The flat branch (`may_have_nested = false`) is proved via
`generate_nested_accepted_replay_flat`; only the nested branch (`may_have_nested = true`) remains admitted. -/
private theorem generate_nested_accepted_replay {s₀ s s' : parse.Input} {checks checks' : nbe.Store} {g : RepGhost}
    {rows : List Model.Row} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {nested : Usize} {result : U32}
    {idx : alloc.vec.Vec U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstage : BlockStageCore s₀ g rows List.nil s checks)
    (hwf : BlockInputsWF s inds.val ctors.val)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s.env.names)
    (hstoreLevels : ArenaWF checks.u.levels) (hstoreMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : let body := Twin.Body.Kernel.inductive.generate_nested s checks inds ctors recnames .Generated
      body.eval body.entry q = .ok ((.Ok (generated, recursive, reflexive, nested, result, idx), s', checks'), rest)) :
    ∃ reply : env.Environment → DeclMapReply, (∀ ev, Leap.Host.Transfer.ArcReplyOK ev.decls (reply ev)) ∧
      generateNestedReply reply s checks inds ctors recnames .Generated =
        .ok (.Ok (generated, recursive, reflexive, nested, result, idx), s', checks') := by
  have hrun' := hrun
  rw [Twin.Body.Kernel.inductive.generate_nested.eq_body] at hrun'
  obtain ⟨b, _, mayRun, _⟩ := body_bind_ok hrun'
  have hmay := Leap.Host.Transfer.inductive.may_have_nested_src
    hstage.store.terms.store.terms.store.packed.base hstage.store.terms.store.terms.store.extra.base
    hstage.store.declMap hstage.store.nameMap hq mayRun
  cases b with
  | false => exact generate_nested_accepted_replay_flat hstage hstoreLevels hstoreMap hmay hq hrun
  | true => sorry

/-- m3-inductive §2.2 S0: accepted name reservation leaves the formers and constructors untaken, so no caller row
denotes or holds them. -/
theorem BlockStageCore.reserve_names_fresh {s₀ s : parse.Input} {g : RepGhost} {rows : List Model.Row}
    {checks : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recs : Slice inductive.Rec}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hstage : BlockStageCore s₀ g rows List.nil s checks)
    (hcall : inductive.reserve_names s inds ctors recs = .ok (.Ok used)) :
    (∀ ind ∈ inds.val, ∀ row ∈ rows, ¬ DenotesName s ind.d.«name» row.name) ∧
    (∀ c ∈ ctors.val, ∀ row ∈ rows, ¬ DenotesName s c.d.«name» row.name) ∧
    (∀ n d, g.rows n = some d → n ∉ inds.val.map (·.d.«name»)) := by
  obtain ⟨_, untaken, _⟩ := reserve_names_sound hcall
  have absent : ∀ n ∈ blockNames inds.val ctors.val recs.val, g.rows n = none :=
    fun n mem => taken_false_rows hstage.store.envRows (untaken n mem)
  have fresh : ∀ n ∈ blockNames inds.val ctors.val recs.val, ∀ row ∈ rows, ¬ DenotesName s n row.name := by
    intro n mem row rowMem den
    obtain ⟨h, raw, present, rowDen⟩ := hstage.forward row rowMem
    change g.rows h = some raw at present
    have named : DenotesName s h row.name := hstage.store.envRows.names h raw present ▸ rowDen.name
    have same := DenotesName.inj hstage.store.keys den named
    subst same
    rw [absent n mem] at present
    cases present
  refine ⟨fun ind mem => fresh _ (List.mem_append.mpr (.inl (List.mem_append.mpr
      (.inl (List.mem_map.mpr ⟨ind, mem, rfl⟩))))),
    fun c mem => fresh _ (List.mem_append.mpr (.inl (List.mem_append.mpr
      (.inr (List.mem_map.mpr ⟨c, mem, rfl⟩))))),
    fun n d present mem => ?_⟩
  rw [absent n (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl mem))))] at present
  cases present

/-- m3-inductive §2.2 S0: an accepted recursor-name check leaves the primary recursor names untaken, so no caller row
denotes them. -/
theorem BlockStageCore.check_recursor_names_fresh {s₀ s : parse.Input} {g : RepGhost} {rows : List Model.Row}
    {checks : nbe.Store} {recnames names : Slice U32} {ctors : Slice inductive.Ctor}
    (hstage : BlockStageCore s₀ g rows List.nil s checks)
    (hcall : inductive.check_recursor_names s recnames names ctors = .ok (.Ok ())) :
    ∀ n ∈ recnames.val, ∀ row ∈ rows, ¬ DenotesName s n row.name := by
  intro n mem row rowMem den
  have absent := taken_false_rows hstage.store.envRows (check_recursor_names_sound hcall n mem).1
  obtain ⟨h, raw, present, rowDen⟩ := hstage.forward row rowMem
  have named : DenotesName s h row.name := hstage.store.envRows.names h raw present ▸ rowDen.name
  have same := DenotesName.inj hstage.store.keys den named
  subst same
  rw [absent] at present
  cases present

/-- m3-inductive §1.8: shared per-segment stage and source-equation derivations for `check_block_with_store`,
used by both `check_block_with_store_run_frame` (both exits) and `check_block_with_store_accepted_src` (accepted). -/
private theorem check_block_with_store_stages {s taken : parse.Input} {k : Model.K} {g : RepGhost}
    {rows : List Model.Row} {rowsFn : U32 → Option env.Decl} {checks : nbe.Store} {o : Option InputId}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    (hin : BlockInputNeutral s k g rows) (hsplit : PackageStoreSplit g rows rowsFn s taken checks)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header) :
    BlockStageCore taken g rows List.nil taken checks ∧
    (∀ r q q₁, AllReplies (LegalReply pureClosures o) q →
      (Twin.Body.Kernel.inductive.check_block_closed taken (alloc.vec.Vec.deref inds)
          (alloc.vec.Vec.deref ctors) .Generated).eval
        (Twin.Body.Kernel.inductive.check_block_closed taken (alloc.vec.Vec.deref inds)
          (alloc.vec.Vec.deref ctors) .Generated).entry q = .ok (r, q₁) →
      inductive.check_block_closed taken (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated = .ok r) ∧
    (∀ r input1 q q₂, AllReplies (LegalReply pureClosures o) q →
      (Twin.Body.Kernel.inductive.check_block_literals taken (alloc.vec.Vec.deref inds)
          (alloc.vec.Vec.deref ctors) .Generated).eval
        (Twin.Body.Kernel.inductive.check_block_literals taken (alloc.vec.Vec.deref inds)
          (alloc.vec.Vec.deref ctors) .Generated).entry q = .ok ((r, input1), q₂) →
      inductive.check_block_literals taken (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated =
        .ok (r, input1) ∧
      BlockStageCore taken g rows List.nil input1 checks ∧ input1.env = taken.env) ∧
    (∀ input1 (recs : Slice inductive.Rec) r q q₃,
      BlockStageCore taken g rows List.nil input1 checks →
      AllReplies (LegalReply pureClosures o) q →
      (Twin.Body.Kernel.inductive.reserve_names input1 (alloc.vec.Vec.deref inds)
          (alloc.vec.Vec.deref ctors) recs).eval
        (Twin.Body.Kernel.inductive.reserve_names input1 (alloc.vec.Vec.deref inds)
          (alloc.vec.Vec.deref ctors) recs).entry q = .ok (r, q₃) →
      inductive.reserve_names input1 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) recs = .ok r ∧
      ∀ used, r = .Ok used →
        (∀ ind ∈ (alloc.vec.Vec.deref inds).val, ∀ row ∈ rows, ¬ DenotesName input1 ind.d.«name» row.name) ∧
        (∀ c ∈ (alloc.vec.Vec.deref ctors).val, ∀ row ∈ rows, ¬ DenotesName input1 c.d.«name» row.name) ∧
        (∀ n d, g.rows n = some d → n ∉ (alloc.vec.Vec.deref inds).val.map (·.d.«name»))) ∧
    (∀ input1 u r q q₄,
      BlockStageCore taken g rows List.nil input1 checks →
      AllReplies (LegalReply pureClosures o) q →
      (Twin.Body.Kernel.inductive.check_ctor_params input1 (alloc.vec.Vec.deref ctors)
          (alloc.vec.Vec.deref header.ps) header.np (alloc.vec.Vec.deref header.names)
          (alloc.vec.Vec.deref header.levels) u).eval
        (Twin.Body.Kernel.inductive.check_ctor_params input1 (alloc.vec.Vec.deref ctors)
          (alloc.vec.Vec.deref header.ps) header.np (alloc.vec.Vec.deref header.names)
          (alloc.vec.Vec.deref header.levels) u).entry q = .ok (r, q₄) →
      inductive.check_ctor_params input1 (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref header.ps)
        header.np (alloc.vec.Vec.deref header.names) (alloc.vec.Vec.deref header.levels) u = .ok r) ∧
    (∀ input1 r q q₅,
      BlockStageCore taken g rows List.nil input1 checks →
      AllReplies (LegalReply pureClosures o) q →
      (Twin.Body.Kernel.inductive.reject_block_nested_names input1 (alloc.vec.Vec.deref inds)
          (alloc.vec.Vec.deref ctors)).eval
        (Twin.Body.Kernel.inductive.reject_block_nested_names input1 (alloc.vec.Vec.deref inds)
          (alloc.vec.Vec.deref ctors)).entry q = .ok (r, q₅) →
      inductive.reject_block_nested_names input1 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) = .ok r) ∧
    (∀ input1 recnames input3 q q₆,
      BlockStageCore taken g rows List.nil input1 checks →
      input1.env = taken.env →
      AllReplies (LegalReply pureClosures o) q →
      (Twin.Body.Kernel.inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names)).eval
        (Twin.Body.Kernel.inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names)).entry q =
        .ok ((recnames, input3), q₆) →
      inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names) = .ok (recnames, input3) ∧
      ArenasExtend input1 input3 ∧ BlockStageCore taken g rows List.nil input3 checks ∧
      (∀ n ∈ recnames.val, n.val < arenaLen input3.env.names) ∧
      BlockInputsWF input1 (alloc.vec.Vec.deref inds).val (alloc.vec.Vec.deref ctors).val ∧
      BlockInputsWF input3 (alloc.vec.Vec.deref inds).val (alloc.vec.Vec.deref ctors).val) ∧
    (∀ input3 recnames r q q₇,
      BlockStageCore taken g rows List.nil input3 checks →
      AllReplies (LegalReply pureClosures o) q →
      (Twin.Body.Kernel.inductive.check_recursor_names input3 (alloc.vec.Vec.deref recnames)
          (alloc.vec.Vec.deref header.names) (alloc.vec.Vec.deref ctors)).eval
        (Twin.Body.Kernel.inductive.check_recursor_names input3 (alloc.vec.Vec.deref recnames)
          (alloc.vec.Vec.deref header.names) (alloc.vec.Vec.deref ctors)).entry q = .ok (r, q₇) →
      inductive.check_recursor_names input3 (alloc.vec.Vec.deref recnames) (alloc.vec.Vec.deref header.names)
        (alloc.vec.Vec.deref ctors) = .ok r ∧
      (r = .Ok () → ∀ n ∈ recnames.val, ∀ row ∈ rows, ¬ DenotesName input3 n row.name)) ∧
    (∀ input3 input4 input5 (recursive reflexive : Bool) (nested : Usize) (result : U32) (idx : alloc.vec.Vec U32)
        q q₉,
      BlockStageCore taken g rows List.nil input3 checks →
      BlockInputsWF input3 (alloc.vec.Vec.deref inds).val (alloc.vec.Vec.deref ctors).val →
      ArenasExtend input3 input4 → NeutralFailCore taken input4 g rows → CacheTracked input4 →
      (∀ ind ∈ (alloc.vec.Vec.deref inds).val, ∃ x, lookupDeclInMap input4.env.decls ind.d.«name» = .ok (some x)) →
      (∀ n d, g.rows n = some d → lookupDeclInMap input4.env.decls n = .ok (some d)) →
      (∀ n d, g.rows n = some d → n ∉ (alloc.vec.Vec.deref inds).val.map (·.d.«name»)) →
      result.val < arenaLen input4.t.u.levels →
      (∀ lv ∈ idx.val, lv.val < arenaLen input4.t.u.levels) →
      (∀ ind ∈ (alloc.vec.Vec.deref inds).val, ∀ row ∈ rows, ¬ DenotesName input3 ind.d.«name» row.name) →
      AllReplies (LegalReply pureClosures o) q →
      (Twin.Body.Kernel.inductive.install_inductive_metadata input4 (alloc.vec.Vec.deref inds) recursive reflexive
          nested result (alloc.vec.Vec.deref idx)).eval
        (Twin.Body.Kernel.inductive.install_inductive_metadata input4 (alloc.vec.Vec.deref inds) recursive reflexive
          nested result (alloc.vec.Vec.deref idx)).entry q = .ok (input5, q₉) →
      inductive.install_inductive_metadata input4 (alloc.vec.Vec.deref inds) recursive reflexive nested result
        (alloc.vec.Vec.deref idx) = .ok input5 ∧
      ArenasExtend input4 input5 ∧ NeutralFailCore taken input5 g rows ∧ BlockPackedFrame input4 input5 ∧
      CacheTracked input5) ∧
    (∀ input5 used' r out q q₁₀,
      NeutralFailCore taken input5 g rows → CacheTracked input5 →
      AllReplies (LegalReply pureClosures o) q →
      (Twin.Body.Kernel.inductive.validate_all input5 used').eval
        (Twin.Body.Kernel.inductive.validate_all input5 used').entry q = .ok ((r, out), q₁₀) →
      inductive.validate_all input5 used' = .ok (r, out) ∧
      NeutralFailCore taken out g rows ∧ BlockPackedFrame input5 out) := by
  have entry := BlockStageCore.of_split hin hsplit
  have wf0 : BlockInputsWF taken (alloc.vec.Vec.deref inds).val (alloc.vec.Vec.deref ctors).val := by
    simpa only [vec_deref_val] using hwf.extend hin.store entry.store hsplit.core.grow
  have headerNames : ∀ n ∈ header.names.val, n.val < arenaLen taken.env.names := by
    intro n mem
    rw [hsplit.env_eq]
    exact hhdr.1 n mem
  refine ⟨entry, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r q q₁ hq closed
    exact Leap.Host.Transfer.inductive.check_block_closed_src entry.store.keys.tables.1
      entry.store.terms.store.terms.store.packed hq closed
  · intro r input1 q q₂ hq lit
    have litSrc := check_block_literals_src entry.store entry.views hq lit
    have stage1 := entry.check_block_literals litSrc
    obtain ⟨_, litShape⟩ := check_block_literals_spk litSrc
    exact ⟨litSrc, stage1, by rw [litShape]⟩
  · intro input1 recs r q q₃ stage1 hq names
    have namesSrc := Leap.Host.Transfer.inductive.reserve_names_src stage1.store.declMap
      stage1.store.keys.tables.2.1.base stage1.store.keys.tables.1.base hq names
    refine ⟨namesSrc, fun used hr => ?_⟩
    subst hr
    exact stage1.reserve_names_fresh namesSrc
  · intro input1 u r q q₄ stage1 hq params
    exact Leap.Host.Transfer.inductive.check_ctor_params_src stage1.store.terms.store.terms.store.packed
      stage1.store.terms.store.terms.store.extra stage1.store.terms.store.terms.store.level_args
      stage1.store.keys.tables.1 stage1.store.nameMap hq params
  · intro input1 r q q₅ stage1 hq noNested
    exact Leap.Host.Transfer.inductive.reject_block_nested_names_src stage1.store.terms.store.terms.store.packed
      stage1.store.terms.store.terms.store.extra stage1.store.keys.tables.2.1 stage1.store.keys.tables.1 hq noNested
  · intro input1 recnames input3 q q₆ stage1 env1 hq recRun
    have recSrc := Leap.Host.Transfer.inductive.reserved_recursor_names_src stage1.store.keys.tables.1.base
      stage1.store.keys.tables.2.1.base stage1.store.nameIntern stage1.store.nameMap hq recRun
    obtain ⟨grow3, stage3, recBound⟩ := stage1.reserved_recursor_names
      (by intro n mem; rw [env1]; exact headerNames n (by simpa only [vec_deref_val] using mem)) recSrc
    have wf1 := wf0.extend entry.store stage1.store stage1.arenas
    have wf3 := wf1.extend stage1.store stage3.store grow3
    exact ⟨recSrc, grow3, stage3, recBound, wf1, wf3⟩
  · intro input3 recnames r q q₇ stage3 hq validRec
    have recOk := Leap.Host.Transfer.inductive.check_recursor_names_src stage3.store.declMap
      stage3.store.keys.tables.2.1.base hq validRec
    refine ⟨recOk, fun hr => ?_⟩
    subst hr
    simpa only [vec_deref_val] using stage3.check_recursor_names_fresh recOk
  · intro input3 input4 input5 recursive reflexive nested result idx q q₉ stage3 wf3 grow4 core4 track4
      present4 kept4 baseFresh resultBound idxBound formers3 hq install
    obtain ⟨_, store4, _⟩ := core4.table
    have installSrc := Leap.Host.Transfer.inductive.install_inductive_metadata_src store4.declMap hq install
    have wf4 := wf3.extend stage3.store store4 grow4
    obtain ⟨grow5, core5, packed5⟩ := install_inductive_metadata_core core4 entry.caches entry.store.envRows
      core4.kept.1 core4.grow kept4 baseFresh wf4.1
      resultBound (by simpa only [vec_deref_val] using idxBound)
      (fun ind mem => fresh_names_extend (formers3 ind mem) stage3.store.keys ((wf3.1 ind mem).2.1.1) grow4)
      installSrc
    have track5 := install_inductive_metadata_trackP cacheTracked_trackPred installSrc track4 present4
    exact ⟨installSrc, grow5, core5, packed5, track5⟩
  · intro input5 used' r out q q₁₀ core5 track5 hq validate
    obtain ⟨_, store5, _⟩ := core5.table
    have views5 : BlockViewReads input5 := by
      have same : input5.views = taken.views := core5.frame.1
      exact ⟨fun current => same ▸ entry.views.closures current⟩
    have validateSrc := Leap.Host.Transfer.inductive.validate_all_src store5 views5.closures hq validate
    obtain ⟨-, -, core6, packed6⟩ := validate_all_neutral_frame core5 track5 validateSrc
    exact ⟨validateSrc, core6, packed6⟩

/-- m3-inductive §1.6, §1.8: on every result, cancellation included, the generated `check_block_with_store` run
(`.Generated`) from the recorded input of the split keeps the failed core without the views and the packed storage. -/
private theorem check_block_with_store_run_frame {s taken checked : parse.Input} {k : Model.K} {g : RepGhost}
    {rows : List Model.Row} {rowsFn : U32 → Option env.Decl} {checks checks' : nbe.Store}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hin : BlockInputNeutral s k g rows) (hsplit : PackageStoreSplit g rows rowsFn s taken checks)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : let body := Twin.Body.Kernel.inductive.check_block_with_store taken checks inds ctors header .Generated
      body.eval body.entry q = .ok ((result, checked, checks'), rest)) :
    NeutralFailCore taken checked g rows ∧ BlockPackedFrame taken checked := by
  obtain ⟨entry, -, hLitStage, hReserveStage, -, -, hRecNameStage, hCheckRecStage, hInstallStage, hValStage⟩ :=
    check_block_with_store_stages (o := o) hin hsplit hwf hhdr
  have exit {cur : parse.Input} (stage : BlockStageCore taken g rows List.nil cur checks) :
      NeutralFailCore taken cur g rows ∧ BlockPackedFrame taken cur :=
    ⟨stage.neutralFailCore, stage.packed⟩
  dsimp only at hrun
  rw [Twin.Body.Kernel.inductive.check_block_with_store.eq_body] at hrun
  obtain ⟨rClosed, q₁, closed, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut₁⟩ := body_prefix _ _ closed
  have hq₁ : AllReplies (LegalReply pureClosures o) q₁ := allReplies_suffix (cut₁ ▸ hq)
  cases rClosed with
  | Err _ =>
    obtain ⟨h, -⟩ := body_lift_ok hrun
    cases Result.ok_injective h
    exact exit entry
  | Ok _ =>
  obtain ⟨⟨rLit, input1⟩, q₂, lit, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut₂⟩ := body_prefix _ _ lit
  have hq₂ : AllReplies (LegalReply pureClosures o) q₂ := allReplies_suffix (cut₂ ▸ hq₁)
  obtain ⟨-, stage1, env1⟩ := hLitStage rLit input1 q₁ q₂ hq₁ lit
  cases rLit with
  | Err _ =>
    obtain ⟨h, -⟩ := body_lift_ok hrun
    cases Result.ok_injective h
    exact exit stage1
  | Ok _ =>
  obtain ⟨s4, q₃, front, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, -, front⟩ := body_bind_lift_ok front
  obtain ⟨rNames, q₃', names, front⟩ := body_bind_ok front
  obtain ⟨hs4, hq₃⟩ := body_lift_ok front
  subst hq₃
  obtain ⟨_, cut₃⟩ := body_prefix _ _ names
  have hq₃ := allReplies_suffix (cut₃ ▸ hq₂)
  cases rNames with
  | Err _ =>
    cases Result.ok_injective hs4
    obtain ⟨h, -⟩ := body_lift_ok hrun
    cases Result.ok_injective h
    exact exit stage1
  | Ok used =>
  cases Result.ok_injective hs4
  dsimp only at hrun
  obtain ⟨-, hFresh1⟩ := hReserveStage input1 _ (.Ok used) q₂ q₃ stage1 hq₂ names
  obtain ⟨formersFresh, ctorsFresh, baseFresh⟩ := hFresh1 used rfl
  obtain ⟨first, hfirst, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨rMeta, hmeta, hrun⟩ := body_bind_lift_ok hrun
  cases rMeta with
  | Err _ =>
    obtain ⟨h, -⟩ := body_lift_ok hrun
    cases Result.ok_injective h
    exact exit stage1
  | Ok _ =>
  obtain ⟨rParams, q₄, params, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut₄⟩ := body_prefix _ _ params
  have hq₄ : AllReplies (LegalReply pureClosures o) q₄ := allReplies_suffix (cut₄ ▸ hq₃)
  cases rParams with
  | Err _ =>
    obtain ⟨h, -⟩ := body_lift_ok hrun
    cases Result.ok_injective h
    exact exit stage1
  | Ok _ =>
  obtain ⟨rNested, q₅, noNested, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut₅⟩ := body_prefix _ _ noNested
  have hq₅ : AllReplies (LegalReply pureClosures o) q₅ := allReplies_suffix (cut₅ ▸ hq₄)
  cases rNested with
  | Err _ =>
    obtain ⟨h, -⟩ := body_lift_ok hrun
    cases Result.ok_injective h
    exact exit stage1
  | Ok _ =>
  obtain ⟨⟨recnames, input3⟩, q₆, recRun, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut₆⟩ := body_prefix _ _ recRun
  have hq₆ : AllReplies (LegalReply pureClosures o) q₆ := allReplies_suffix (cut₆ ▸ hq₅)
  obtain ⟨-, grow3, stage3, recBound, wf1, wf3⟩ := hRecNameStage input1 recnames input3 q₅ q₆ stage1 env1 hq₅ recRun
  obtain ⟨rRec, q₇, validRec, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut₇⟩ := body_prefix _ _ validRec
  have hq₇ : AllReplies (LegalReply pureClosures o) q₇ := allReplies_suffix (cut₇ ▸ hq₆)
  cases rRec with
  | Err _ =>
    obtain ⟨h, -⟩ := body_lift_ok hrun
    cases Result.ok_injective h
    exact exit stage3
  | Ok _ =>
  obtain ⟨-, hRecFresh⟩ := hCheckRecStage input3 recnames (.Ok ()) q₆ q₇ stage3 hq₆ validRec
  have recFresh := hRecFresh rfl
  have formers3 : ∀ ind ∈ (alloc.vec.Vec.deref inds).val, ∀ row ∈ rows, ¬ DenotesName input3 ind.d.«name» row.name :=
    fun ind mem => fresh_names_extend (formersFresh ind mem) stage1.store.keys ((wf1.1 ind mem).2.1.1) grow3
  have ctors3 : ∀ c ∈ (alloc.vec.Vec.deref ctors).val, ∀ row ∈ rows, ¬ DenotesName input3 c.d.«name» row.name :=
    fun c mem => fresh_names_extend (ctorsFresh c mem) stage1.store.keys ((wf1.2 c mem).2.1.1) grow3
  obtain ⟨⟨answer, input4, outChecks⟩, q₈, generate, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut₈⟩ := body_prefix _ _ generate
  have hq₈ : AllReplies (LegalReply pureClosures o) q₈ := allReplies_suffix (cut₈ ▸ hq₇)
  obtain ⟨_, _, storeInv, -⟩ := hsplit.storeInv
  obtain ⟨grow4, core4, packed4, accepted⟩ := generate_nested_run_frame stage3 wf3
    (by simpa only [vec_deref_val] using recBound)
    ⟨formers3, ctors3, by simpa only [vec_deref_val] using recFresh⟩
    storeInv.levels.mem storeInv.clearable.uFlat hq₇ generate
  cases answer with
  | Err _ =>
    obtain ⟨h, -⟩ := body_lift_ok hrun
    cases Result.ok_injective h
    exact ⟨core4, packed4⟩
  | Ok package =>
  obtain ⟨generated, recursive, reflexive, nested, result, idx⟩ := package
  dsimp only at hrun
  obtain ⟨track4, present4, kept4, -, resultBound, idxBound⟩ := accepted _ _ _ _ _ _ rfl
  obtain ⟨iter, startIter, hrun⟩ := body_bind_lift_ok hrun
  unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter core.slice.Slice.iter at startIter
  cases Result.ok_injective startIter
  obtain ⟨_, -, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨input5, q₉, install, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, cut₉⟩ := body_prefix _ _ install
  have hq₉ : AllReplies (LegalReply pureClosures o) q₉ := allReplies_suffix (cut₉ ▸ hq₈)
  obtain ⟨-, -, core5, packed5, track5⟩ := hInstallStage input3 input4 input5 recursive reflexive nested result idx
    q₈ q₉ stage3 wf3 grow4 core4 track4 present4 kept4 baseFresh resultBound idxBound formers3 hq₈ install
  obtain ⟨⟨answer, out⟩, q₁₀, validate, hrun⟩ := body_bind_ok hrun
  obtain ⟨-, core6, packed6⟩ := hValStage input5 _ answer out q₉ q₁₀ core5 track5 hq₉ validate
  obtain ⟨mapped, q₁₁, map, hrun⟩ := body_bind_ok hrun
  obtain ⟨h, -⟩ := body_lift_ok hrun
  cases Result.ok_injective h
  exact ⟨core6, packed4.trans (packed5.trans packed6)⟩

/-- m3-inductive §1.8: an accepted legal generated `check_block_with_store` run replays once to
`checkBlockWithStoreReply` for an `ArcReplyOK` borrow reply, carrying the written-out legal generation subrun.
The two store invariants for `generate_nested_accepted_replay` come from `hsplit.storeInv`. -/
private theorem check_block_with_store_accepted_src {s taken checked : parse.Input} {k : Model.K} {g : RepGhost}
    {rows : List Model.Row} {rowsFn : U32 → Option env.Decl} {checks checks' : nbe.Store}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    (hin : BlockInputNeutral s k g rows) (hsplit : PackageStoreSplit g rows rowsFn s taken checks)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : let body := Twin.Body.Kernel.inductive.check_block_with_store taken checks inds ctors header .Generated
      body.eval body.entry q = .ok ((.Ok (), checked, checks'), rest)) :
    ∃ reply : env.Environment → DeclMapReply, (∀ ev, Leap.Host.Transfer.ArcReplyOK ev.decls (reply ev)) ∧
      checkBlockWithStoreReply reply taken checks inds ctors header .Generated = .ok (.Ok (), checked, checks') ∧
      (∀ input1 input3 recnames pkg out outStore,
        inductive.check_block_literals taken (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated =
          .ok (.Ok (), input1) →
        inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names) = .ok (recnames, input3) →
        generateNestedReply reply input3 checks (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
          (alloc.vec.Vec.deref recnames) .Generated = .ok (.Ok pkg, out, outStore) →
        ∃ q' rest', AllReplies (LegalReply pureClosures o) q' ∧
          (Twin.Body.Kernel.inductive.generate_nested input3 checks (alloc.vec.Vec.deref inds)
            (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref recnames) .Generated).eval
          (Twin.Body.Kernel.inductive.generate_nested input3 checks (alloc.vec.Vec.deref inds)
            (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref recnames) .Generated).entry q' =
            .ok ((.Ok pkg, out, outStore), rest')) := by
  obtain ⟨first, input1, input3, input4, input5, used, recnames, generated, recursive, reflexive, nested, result,
    idx, used', recs, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉, hfirst, hrecs, closed, lit, names, hmeta, params,
    noNested, recRun, validRec, generate, extend, install, validate⟩ := check_block_with_store_accepted_runs hrun
  obtain ⟨_, cut₁⟩ := body_prefix _ _ closed
  have hq₁ : AllReplies (LegalReply pureClosures o) q₁ := allReplies_suffix (cut₁ ▸ hq)
  obtain ⟨_, cut₂⟩ := body_prefix _ _ lit
  have hq₂ : AllReplies (LegalReply pureClosures o) q₂ := allReplies_suffix (cut₂ ▸ hq₁)
  obtain ⟨_, cut₃⟩ := body_prefix _ _ names
  have hq₃ : AllReplies (LegalReply pureClosures o) q₃ := allReplies_suffix (cut₃ ▸ hq₂)
  obtain ⟨_, cut₄⟩ := body_prefix _ _ params
  have hq₄ : AllReplies (LegalReply pureClosures o) q₄ := allReplies_suffix (cut₄ ▸ hq₃)
  obtain ⟨_, cut₅⟩ := body_prefix _ _ noNested
  have hq₅ : AllReplies (LegalReply pureClosures o) q₅ := allReplies_suffix (cut₅ ▸ hq₄)
  obtain ⟨_, cut₆⟩ := body_prefix _ _ recRun
  have hq₆ : AllReplies (LegalReply pureClosures o) q₆ := allReplies_suffix (cut₆ ▸ hq₅)
  obtain ⟨_, cut₇⟩ := body_prefix _ _ validRec
  have hq₇ : AllReplies (LegalReply pureClosures o) q₇ := allReplies_suffix (cut₇ ▸ hq₆)
  obtain ⟨_, cut₈⟩ := body_prefix _ _ generate
  have hq₈ : AllReplies (LegalReply pureClosures o) q₈ := allReplies_suffix (cut₈ ▸ hq₇)
  obtain ⟨_, cut₉⟩ := body_prefix _ _ install
  have hq₉ : AllReplies (LegalReply pureClosures o) q₉ := allReplies_suffix (cut₉ ▸ hq₈)
  obtain ⟨-, hClosedStage, hLitStage, hReserveStage, hParamsStage, hNestedStage, hRecNameStage, hCheckRecStage,
    hInstallStage, hValStage⟩ := check_block_with_store_stages (o := o) hin hsplit hwf hhdr
  have closedSrc := hClosedStage (.Ok ()) q q₁ hq closed
  obtain ⟨litSrc, stage1, env1⟩ := hLitStage (.Ok ()) input1 q₁ q₂ hq₁ lit
  obtain ⟨namesSrc, hFresh1⟩ := hReserveStage input1 recs (.Ok used) q₂ q₃ stage1 hq₂ names
  obtain ⟨formersFresh, ctorsFresh, baseFresh⟩ := hFresh1 used rfl
  have paramsSrc := hParamsStage input1 first.d.unsafe_ (.Ok ()) q₃ q₄ stage1 hq₃ params
  have nestedSrc := hNestedStage input1 (.Ok ()) q₄ q₅ stage1 hq₄ noNested
  obtain ⟨recSrc, grow3, stage3, recBound, wf1, wf3⟩ := hRecNameStage input1 recnames input3 q₅ q₆ stage1 env1 hq₅ recRun
  obtain ⟨checkRecSrc, hRecFresh⟩ := hCheckRecStage input3 recnames (.Ok ()) q₆ q₇ stage3 hq₆ validRec
  have recFresh := hRecFresh rfl
  have formers3 : ∀ ind ∈ (alloc.vec.Vec.deref inds).val, ∀ row ∈ rows, ¬ DenotesName input3 ind.d.«name» row.name :=
    fun ind mem => fresh_names_extend (formersFresh ind mem) stage1.store.keys ((wf1.1 ind mem).2.1.1) grow3
  have ctors3 : ∀ c ∈ (alloc.vec.Vec.deref ctors).val, ∀ row ∈ rows, ¬ DenotesName input3 c.d.«name» row.name :=
    fun c mem => fresh_names_extend (ctorsFresh c mem) stage1.store.keys ((wf1.2 c mem).2.1.1) grow3
  obtain ⟨_, _, storeInv, -⟩ := hsplit.storeInv
  obtain ⟨grow4, core4, -, accepted⟩ := generate_nested_run_frame stage3 wf3
    (by simpa only [vec_deref_val] using recBound)
    ⟨formers3, ctors3, by simpa only [vec_deref_val] using recFresh⟩
    storeInv.levels.mem storeInv.clearable.uFlat hq₇ generate
  obtain ⟨track4, present4, kept4, -, resultBound, idxBound⟩ := accepted _ _ _ _ _ _ rfl
  obtain ⟨reply, hreply, genSrc⟩ := generate_nested_accepted_replay stage3 wf3
    (by simpa only [vec_deref_val] using recBound) storeInv.levels.mem storeInv.clearable.uFlat hq₇ generate
  obtain ⟨installSrc, -, core5, -, track5⟩ := hInstallStage input3 input4 input5 recursive reflexive nested result idx
    q₈ q₉ stage3 wf3 grow4 core4 track4 present4 kept4 baseFresh resultBound idxBound formers3 hq₈ install
  obtain ⟨validateSrc, -, -⟩ := hValStage input5 used' (.Ok ()) checked q₉ rest core5 track5 hq₉ validate
  refine ⟨reply, hreply, ?_, ?_⟩
  · unfold checkBlockWithStoreReply
    have hiter : SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
        alloc.alloc.Global generated = .ok { slice := generated.slice, i := 0 } := rfl
    have hmap : core.result.Result.map_err
        inductive.check_block_with_store.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
        (.Ok ()) (checked, inds, ctors, generated) = .ok (.Ok ()) := rfl
    exact EvalPollSim.bind_ok_of closedSrc
      (EvalPollSim.bind_ok_of litSrc
        (EvalPollSim.bind_ok_of
          (EvalPollSim.bind_ok_of hrecs (EvalPollSim.bind_ok_of namesSrc rfl))
          (EvalPollSim.bind_ok_of hfirst
            (EvalPollSim.bind_ok_of hmeta
              (EvalPollSim.bind_ok_of paramsSrc
                (EvalPollSim.bind_ok_of nestedSrc
                  (EvalPollSim.bind_ok_of recSrc
                    (EvalPollSim.bind_ok_of checkRecSrc
                      (EvalPollSim.bind_ok_of genSrc
                        (EvalPollSim.bind_ok_of hiter
                          (EvalPollSim.bind_ok_of extend
                            (EvalPollSim.bind_ok_of installSrc
                              (EvalPollSim.bind_ok_of validateSrc
                                (EvalPollSim.bind_ok_of hmap rfl))))))))))))))
  · intro input1' input3' recnames' pkg' out' outStore' hlit' hrecn' hgen'
    have h1 : input1' = input1 := by
      have := Result.ok_injective (hlit'.symm.trans litSrc)
      exact (Prod.mk.inj this).2
    subst h1
    have h3 := Result.ok_injective (hrecn'.symm.trans recSrc)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
    have h4 := Result.ok_injective (hgen'.symm.trans genSrc)
    obtain ⟨hOk, rfl, rfl⟩ := Prod.mk.inj h4
    cases hOk
    exact ⟨q₇, q₈, hq₇, generate⟩

/-- m3-inductive §1.8: arm-facing split for an accepted generated `check_block_with_store` run. Replays once via
`check_block_with_store_accepted_src`, derives distinctness for `LoweredBlock.denotes` from that replay, and invokes
`check_block_split_route`. -/
private theorem check_block_accepted_split {s₀ s taken checked s' : parse.Input} {k : Model.K} {g : RepGhost}
    {rows : List Model.Row} {rowsFn : U32 → Option env.Decl} {checks checks' : nbe.Store}
    {o : Option InputId} {q rest : Cursor pureSignature} {block : declaration.InductiveBlock}
    {inds : alloc.vec.Vec inductive.Ind} {ctors0 ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    (hin₀ : BlockInputNeutral s₀ k g rows) (hin : BlockInputNeutral s k g rows) (hinv : Model.Inv k)
    (lowered : LoweredBlock s₀ block inds ctors0 ctors header s) (shape : s = { s₀ with t := s.t })
    (hsplit : PackageStoreSplit g rows rowsFn s taken checks)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : let body := Twin.Body.Kernel.inductive.check_block_with_store taken checks inds ctors header .Generated
      body.eval body.entry q = .ok ((.Ok (), checked, checks'), rest))
    (hreturn : parse.Input.return_package_verdicts checked checks' = .ok s') :
    ∃ b : Model.BlockDecl, DenotesInductiveBlock s₀ block b ∧
      ∃ (first : inductive.Ind) (recursive reflexive : Bool) (nested : Usize) (result : U32)
        (idx : alloc.vec.Vec U32) (generated : alloc.vec.Vec env.Decl) (sp : List Model.Name) (rs : List Model.Row),
        sp ⊆ Model.spelledNames ∧
        Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
        Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
        (blockSafeB b = true → Model.RefsInCone sp k.entries (.inductive b.params b.types) rs) ∧
        BlockResolutionWitness s s' g.rows b sp rs ∧
        DeclCountGrowth s.env s'.env
          (blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
            blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val).length ∧
        ∃ rows' : U32 → Option env.Decl,
          List.Forall₂ (DenotesRow s')
            (blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
              blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val) rs ∧
          (∀ d ∈ blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
              blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val, g.rows d.«name» = none) ∧
          (∀ h d, rows' h = some d ↔ g.rows h = some d ∨
            (d ∈ blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
              blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val ∧ d.«name» = h)) ∧
          ((blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
              blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val).map (·.«name»)).Nodup ∧
          Model.BlockFresh (Model.logical k.entries) (Model.flaggedNames k.entries) rs ∧
          (∀ r ∈ rs, Model.ReservedOK (Model.logical k.entries) r) ∧
          SafeRowRefs (Model.logical (k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩])) ∧
          (∀ d ∈ blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
              blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val,
            d.unsafe_ = false → (isInductiveKind d.kind ∨ isConstructorKind d.kind) →
            ∀ m, MentionsName s'.t d.ty m → ∃ d', rows' m = some d' ∧ d'.unsafe_ = false ∧ d'.«partial» = false) ∧
          RepStoreCore s' rows' ∧ PartialShape s'.env ∧ EnvOK s'.t s'.env synthetic.Context.LIVE rows' ∧
          RepCaches s' { g with rows := rows' } ∧
          RepJobs s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] }
            { g with rows := rows' } ∧
          DeclIdentityOK s' (k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩]) rows' ∧
          (RepPhys s g.rows → RepPhys s' rows') := by
  have wf := LoweredBlock.inputsWF hin₀.store.keys hin₀.store.terms hin₀.store.termNames lowered
  obtain ⟨reply, hreply, hcheck, hgenRun⟩ := check_block_with_store_accepted_src hin hsplit wf.1 wf.2 hq hrun
  obtain ⟨_, recs, _, _, _, _, _, _, _, _, _, _, _, _, _, -, hrecs, -, -, hreserve, -⟩ :=
    check_block_with_store_reply_accepted hcheck
  have hdistinct : (blockNames inds.val ctors.val List.nil).Nodup := by
    simpa only [vec_deref_val, hrecs] using (reserve_names_sound hreserve).1
  obtain ⟨b, hdenBlock, hdenInputs, hord⟩ := LoweredBlock.denotes hin₀ lowered shape hdistinct
  have hidC := LoweredBlock.ctors_identity lowered
  have hfieldsC := LoweredBlock.ctors_fields lowered
  exact ⟨b, hdenBlock,
    check_block_split_route hin hinv wf.1 wf.2 hdenInputs
      (by rw [← hdenBlock.1]; exact block.params.hBounds) hidC hfieldsC hord hsplit hreply hcheck hgenRun hreturn⟩

/-- m3-inductive §1.6, §1.8: on every result, cancellation included, the generated `check_block` run (`.Generated`)
from the neutral block input keeps the failed core without the views and the packed storage frame. -/
private theorem check_block_run_frame {s s' : parse.Input} {k : Model.K} {g : RepGhost} {rows : List Model.Row}
    {o : Option InputId} {q : Cursor pureSignature}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hin : BlockInputNeutral s k g rows) (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.check_block s inds ctors header .Generated) q = .ok (result, s')) :
    NeutralFailCore s s' g rows ∧ BlockPackedFrame s s' := by
  obtain ⟨rest, run0⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.inductive.check_block.eq_body] at run0
  obtain ⟨⟨checks, taken⟩, mid, takeRun, run1⟩ := body_bind_ok run0
  have split := package_store_split_runP (g := g) (modelRows := rows) hin.store hin.unpoisoned hin.forward hin.marks
    ⟨hin.caches.baseHolder, hin.caches.constant⟩ hin.checkers hin.caches.cached hin.caches.declsClosed
    hin.caches.packageHolder hq takeRun
  obtain ⟨used, rfl⟩ := body_prefix _ _ takeRun
  obtain ⟨⟨r, checked, checks'⟩, mid₂, contRun, run2⟩ := body_bind_ok run1
  obtain ⟨cont, contPacked⟩ := check_block_with_store_run_frame hin split hwf hhdr (allReplies_suffix hq) contRun
  obtain ⟨writeback, -⟩ := body_lift_ok run2
  obtain ⟨s₃, returned, eq⟩ := Leap.Refinement.Fixpoint.bind_eq_ok writeback
  cases Result.ok_injective eq
  rw [return_package_verdicts_eq returned]
  exact ⟨(split.core.trans cont).packageVerdicts, split.packed.trans (contPacked.trans { BlockPackedFrame.refl checked with
      extending := fun _ base => let ⟨witness⟩ := base; ⟨{ witness with }⟩ })⟩

/-- m3-inductive §1.4, §1.7, §1.8: a generated `check_block` run (`.Generated`) on a legal cursor, from the neutral
input before and after the lowering, accepts with the checked block or refuses with the failed core without the views,
cancellation included. On acceptance the submitted block denotes the checked model block; a refusal carries no
denotation. Validation (S7) is part of this run. On acceptance the declaration map grows by the installed rows
when it has room (the `mapLen` conjunct), which the module route uses for its declaration count. -/
theorem check_block_neutral_runP {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {rows : List Model.Row} {o : Option InputId} {q : Cursor pureSignature}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {s₀ : parse.Input} {block : declaration.InductiveBlock} {ctors0 : alloc.vec.Vec inductive.Ctor}
    (hin₀ : BlockInputNeutral s₀ k g rows) (hin : BlockInputNeutral s k g rows) (hinv : Model.Inv k)
    (lowered : LoweredBlock s₀ block inds ctors0 ctors header s) (shape : s = { s₀ with t := s.t })
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.check_block s inds ctors header .Generated) q = .ok (result, s')) :
    (result = .Ok () →
      ∃ (b : Model.BlockDecl) (sp : List Model.Name) (rs : List Model.Row) (raws : List env.Decl)
        (rows' : U32 → Option env.Decl),
        DenotesInductiveBlock s₀ block b ∧
        sp ⊆ Model.spelledNames ∧
        s'.transaction_failed = false ∧
        List.Forall₂ (DenotesRow s') raws rs ∧
        (∀ d ∈ raws, g.rows d.«name» = none) ∧
        (∀ h d, rows' h = some d ↔ g.rows h = some d ∨ (d ∈ raws ∧ d.«name» = h)) ∧
        (raws.map (·.«name»)).Nodup ∧
        Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
        Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
        ((b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
          Model.RefsInCone sp k.entries (.inductive b.params b.types) rs) ∧
        SafeRowRefs (Model.logical (k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩])) ∧
        (∀ d ∈ raws, d.unsafe_ = false → (isInductiveKind d.kind ∨ isConstructorKind d.kind) →
          ∀ m, MentionsName s'.t d.ty m → ∃ d', rows' m = some d' ∧ d'.unsafe_ = false ∧ d'.«partial» = false) ∧
        BlockResolutionWitness s s' g.rows b sp rs ∧
        RepStoreCore s' rows' ∧ PartialShape s'.env ∧ EnvOK s'.t s'.env synthetic.Context.LIVE rows' ∧
        RepCaches s' { g with rows := rows' } ∧
        RepJobs s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] }
          { g with rows := rows' } ∧
        DeclIdentityOK s' (k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩]) rows' ∧
        StringPackageOK s' ∧ CachedContextOK s' ∧
        ArenasExtend s s' ∧ BlockFrame s s' ∧ BlockMarksReads s' g ∧ BlockMarksKept s s' ∧
        BlockPackedFrame s s' ∧
        (∀ n, Layered.Session.mapLen s.env.decls = .ok n → n.val + raws.length ≤ Usize.max →
          ∃ n', Layered.Session.mapLen s'.env.decls = .ok n' ∧ n'.val = n.val + raws.length) ∧
        (RepPhys s g.rows → RepPhys s' rows')) ∧
    (∀ err, result = .Err err →
      NeutralFailCore s s' g rows ∧ BlockPackedFrame s s' ∧
      (RepPhys s g.rows → ∃ rows', RepPhysFailed s' rows' ∧
        ∀ r ∈ rows, ∃ h raw, rows' h = some raw ∧ DenotesRow s' raw r)) := by
  have wf := LoweredBlock.inputsWF hin₀.store.keys hin₀.store.terms hin₀.store.termNames lowered
  obtain ⟨core, packed⟩ := check_block_run_frame hin wf.1 wf.2 hq hrun
  refine ⟨fun accepted => ?_, fun _ _ => ⟨core, packed, fun phys => ?_⟩⟩
  · subst accepted
    obtain ⟨rest, run0⟩ := of_bodyAt hrun
    rw [Twin.Body.Kernel.inductive.check_block.eq_body] at run0
    obtain ⟨⟨checks, taken⟩, mid, takeRun, run1⟩ := body_bind_ok run0
    have split := package_store_split_runP (g := g) (modelRows := rows) hin.store hin.unpoisoned hin.forward hin.marks
      ⟨hin.caches.baseHolder, hin.caches.constant⟩ hin.checkers hin.caches.cached hin.caches.declsClosed
      hin.caches.packageHolder hq takeRun
    obtain ⟨used, rfl⟩ := body_prefix _ _ takeRun
    obtain ⟨⟨r, checked, checks'⟩, mid₂, contRun, run2⟩ := body_bind_ok run1
    obtain ⟨writeback, -⟩ := body_lift_ok run2
    obtain ⟨s₃, returned, eq⟩ := Leap.Refinement.Fixpoint.bind_eq_ok writeback
    cases Result.ok_injective eq
    obtain ⟨b, denBlock, first, recursive, reflexive, nested, result, idx, generated, sp, rs, spelled, rowsOf, checksM,
      cone, witness, count, rows', denote, fresh, table, nodup, -, -, safeRefs, mentions, store, partialShape, live,
      caches, jobs, identity, physKeep⟩ :=
      check_block_accepted_split hin₀ hin hinv lowered shape split (allReplies_suffix hq) contRun returned
    exact ⟨b, sp, rs, _, rows', denBlock, spelled, core.unpoisoned, denote, fresh, table, nodup, rowsOf, checksM,
      cone, safeRefs, mentions, witness, store, partialShape, live, caches, jobs, identity,
      caches.stringPackageSafe, caches.cached, core.grow, core.frame, core.marks, core.kept, packed, count, physKeep⟩
  · obtain ⟨rows', store, forward⟩ := core.table
    exact ⟨rows', phys.core.of_core_frame store packed, forward⟩

/-- m3-inductive §1.8: a generated `add_typed` run on a legal cursor, from the neutral input, accepts with the checked
block or refuses with the failed core without the views, cancellation included, from the lowering (`add_typed_lowering_runP`) and the check-block run
(`check_block_neutral_runP`). On a session input (`RepPhys`) the output keeps `RepPhys` on acceptance and `RepPhysFailed` on refusal. On both exits `BlockPackedFrame` gives what
the module caller needs to keep `RepPacked`. -/
theorem inductive_checked_block_runP {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {rows : List Model.Row} {o : Option InputId} {q : Cursor pureSignature} {block : declaration.InductiveBlock}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hin : BlockInputNeutral s k g rows) (hinv : Model.Inv k)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.add_typed s block) q = .ok (result, s')) :
    (result = .Ok () →
      ∃ (b : Model.BlockDecl) (sp : List Model.Name) (rs : List Model.Row) (raws : List env.Decl)
        (rows' : U32 → Option env.Decl),
        DenotesInductiveBlock s block b ∧
        sp ⊆ Model.spelledNames ∧
        s'.transaction_failed = false ∧
        List.Forall₂ (DenotesRow s') raws rs ∧
        (∀ d ∈ raws, g.rows d.«name» = none) ∧
        (∀ h d, rows' h = some d ↔ g.rows h = some d ∨ (d ∈ raws ∧ d.«name» = h)) ∧
        (raws.map (·.«name»)).Nodup ∧
        Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
        Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
        ((b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
          Model.RefsInCone sp k.entries (.inductive b.params b.types) rs) ∧
        SafeRowRefs (Model.logical (k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩])) ∧
        (∀ d ∈ raws, d.unsafe_ = false → (isInductiveKind d.kind ∨ isConstructorKind d.kind) →
          ∀ m, MentionsName s'.t d.ty m → ∃ d', rows' m = some d' ∧ d'.unsafe_ = false ∧ d'.«partial» = false) ∧
        BlockResolutionWitness s s' g.rows b sp rs ∧
        RepStoreCore s' rows' ∧ PartialShape s'.env ∧ EnvOK s'.t s'.env synthetic.Context.LIVE rows' ∧
        RepCaches s' { g with rows := rows' } ∧
        RepJobs s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] }
          { g with rows := rows' } ∧
        DeclIdentityOK s' (k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩]) rows' ∧
        StringPackageOK s' ∧ CachedContextOK s' ∧
        ArenasExtend s s' ∧ BlockFrame s s' ∧ BlockMarksReads s' g ∧ BlockMarksKept s s' ∧
        BlockPackedFrame s s' ∧
        (∀ n, Layered.Session.mapLen s.env.decls = .ok n → n.val + raws.length ≤ Usize.max →
          ∃ n', Layered.Session.mapLen s'.env.decls = .ok n' ∧ n'.val = n.val + raws.length) ∧
        (RepPhys s g.rows → RepPhys s' rows')) ∧
    (∀ err, result = .Err err →
      NeutralFailCore s s' g rows ∧ BlockPackedFrame s s' ∧
      (RepPhys s g.rows → ∃ rows', RepPhysFailed s' rows' ∧
        ∀ r ∈ rows, ∃ h raw, rows' h = some raw ∧ DenotesRow s' raw r)) := by
  rcases add_typed_lowering_runP hin hq hrun with ⟨err, rfl, fail, packed, phys⟩ |
    ⟨inds, ctors0, ctors, header, s₁, q₁, -, hq₁, hrun₁, lowered, shape, declared, hin₁, grow₁, packed₁, phys₁⟩
  · refine ⟨(fun bad => by cases bad), fun e he => ?_⟩
    cases he
    exact ⟨fail, packed, phys⟩
  have post := check_block_neutral_runP hin hin₁ hinv lowered shape hq₁ hrun₁
  have env : s₁.env = s.env := by rw [shape]
  refine ⟨fun accepted => ?_, fun err refused => ?_⟩
  · obtain ⟨b, sp, rs, raws, rows', den, spelled, unpoisoned, denote, fresh, table, nodup, rowsOf, checks, cone,
      safeRefs, mentions, witness, store, partialShape, live, caches, jobs, identity, spk, cached, grow, frame,
      reads, kept, packed, count, physKeep⟩ := post.1 accepted
    refine ⟨b, sp, rs, raws, rows', den, spelled, unpoisoned, denote, fresh, table, nodup, rowsOf, checks,
      cone, safeRefs, mentions, BlockResolutionWitness.of_lowered shape declared witness, store, partialShape, live,
      caches, jobs, identity, spk, cached, grow₁.trans grow, BlockFrame.of_lowered shape frame, reads,
      BlockMarksKept.of_lowered shape kept, packed₁.trans packed, fun n hn room => count n (by rw [env]; exact hn) room,
      fun p => physKeep (phys₁ p)⟩
  · obtain ⟨fail, packed, phys⟩ := post.2 err refused
    exact ⟨NeutralFailCore.of_lowered shape grow₁ fail, packed₁.trans packed, fun p => phys (phys₁ p)⟩


end Layered.Stateful
