import Layered.Stateful.EvalPollSimRel
import Layered.Stateful.EvalPollSimTelescope
import Layered.Stateful.EvalPollSimEntry
import Layered.Stateful.PackedPhys
import Layered.Check.PackageVerdicts
import Layered.Check.RecursorDeclarations
import Layered.Stateful.EvalPollSimCancel
import LeapRefinement.Transfer.Twin.InductiveHeader
import Layered.Stateful.DeclareSignatureP

/-! # False-poll simulations of the inductive checking bodies

The polling bodies of `inductive::generate` above the checker, simulated through `FalsePollSim`: a generated run on a
legal cursor whose consumed polls answered `false` returns what the source returns from a checker equal up to the
cancellation token. -/

set_option autoImplicit false

namespace Layered.Stateful.EvalPollSim

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Layered.Terms Layered.Check Layered.Stateful

/-- The checker facts a polling step keeps from `ck` to `ck'`. -/
def CheckerStepPost (ck ck' : check.Checker) : Prop :=
  EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧ (RecordedModeOK ck.en → RecordedModeOK ck'.en)

theorem CheckerStepPost.refl {ck : check.Checker} (h : EvalTransferWF ck.en) : CheckerStepPost ck ck :=
  ⟨h, EngineStepFrame.refl _, id⟩

theorem CheckerStepPost.trans {a b c : check.Checker} (h₁ : CheckerStepPost a b) (h₂ : CheckerStepPost b c) :
    CheckerStepPost a c :=
  ⟨h₂.1, h₁.2.1.trans h₂.2.1, fun h => h₂.2.2 (h₁.2.2 h)⟩

theorem CheckerStepPost.of_en_eq {a a' b : check.Checker} (he : a'.en = a.en) (h : CheckerStepPost a' b) :
    CheckerStepPost a b := by
  unfold CheckerStepPost at h ⊢
  rw [← he]
  exact h

/-- The source value of a generated value at the source token: a checker takes the source token, and products and
sums map their components. -/
class TokMap (α : Type) where
  tmap : limits.CancelToken → α → α

/-- Every other type is kept as it is, including a container holding a checker: such a type needs its own instance. -/
instance (priority := low) TokMap.keep {α : Type} : TokMap α := ⟨fun _ a => a⟩
instance : TokMap check.Checker := ⟨withTokenChecker⟩
instance {α β : Type} [TokMap α] [TokMap β] : TokMap (α × β) := ⟨fun t p => (TokMap.tmap t p.1, TokMap.tmap t p.2)⟩
instance {α β : Type} [TokMap α] [TokMap β] : TokMap (Sum α β) := ⟨fun t => Sum.map (TokMap.tmap t) (TokMap.tmap t)⟩

/-- A generated value and the source value it simulates from the source token `tok₀`: the source value is the generated
one with the source token, and the checker `ckOf` reads from it keeps the step facts from `ck`. -/
def TokRel {α : Type} [TokMap α] (tok₀ : limits.CancelToken) (ck : check.Checker) (ckOf : α → check.Checker)
    (a b : α) : Prop :=
  b = TokMap.tmap tok₀ a ∧ CheckerStepPost ck (ckOf a)

section
variable {I : Type} {In Out : I → Type} {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
variable {own : Option InputId}

/-- A checker call whose generated runs simulate the source at the source token. -/
theorem FalsePollSim.checker {α : Type} [TokMap α] {b : Body pureSignature (α × check.Checker)}
    {src : Result (α × check.Checker)} {tok₀ : limits.CancelToken} {ck : check.Checker}
    (h : ∀ q a rest, b.eval b.entry q = .ok (a, rest) → AllReplies (LegalReply pureClosures own) q →
      (∀ u, q = u ++ rest → AllFalsePolls u) →
      src = .ok (a.1, withTokenChecker tok₀ a.2) ∧ EvalTransferWF a.2.en ∧ EngineStepFrame ck.en a.2.en ∧
        (RecordedModeOK ck.en → RecordedModeOK a.2.en))
    (keep : ∀ x : α, TokMap.tmap tok₀ x = x) :
    MBodySpec spec (FalsePollSim own src (TokRel tok₀ ck Prod.snd)) (MBody.ofBody b) :=
  FalsePollSim.ofBody fun q a rest run legal hfalse =>
    let ⟨hsrc, wf, frame, mode⟩ := h q a rest run legal hfalse
    ⟨_, hsrc, congrArg₂ Prod.mk (keep a.1).symm rfl, wf, frame, mode⟩
end

/-- A legal run of `term::Terms::max` is the source maximum. -/
theorem terms_max_flat_src {t : term.Terms} {a b : U32} {r : U32 × term.Terms} {own : Option InputId}
    {q rest : Cursor pureSignature} (hw : ArenaWF t.u.levels) (hfm : Layered.Nbe.LevelMapFlatOK t.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.max t a b).eval (Twin.Body.Kernel.term.Terms.max t a b).entry q =
      .ok (r, rest)) :
    t.max a b = .ok r := by
  rw [Twin.Body.Kernel.term.Terms.max.eq_body] at run
  unfold term.Terms.max
  obtain ⟨⟨i, u⟩, _, maxRun, run⟩ := body_bind_ok run
  rw [term.Universes.max_src hw hfm legal maxRun, bind_ok]
  exact (body_lift_ok run).1

/-- The engine after `term::Terms::max` keeps the transfer invariants and extends its terms. -/
theorem terms_max_engine {en : nbe.Engine} {a b i : U32} {t' : term.Terms} (hwf : EvalTransferWF en)
    (h : en.t.max a b = .ok (i, t')) :
    EvalTransferWF { en with t := t' } ∧ EngineStepFrame en { en with t := t' } := by
  unfold term.Terms.max at h
  obtain ⟨⟨i0, u⟩, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hw, hfm⟩ := Ext.universes_max_wf hwf.termLevelsWF hwf.termLevelMapFlat hu
  have ext := universes_max_extends hwf.termLevelsWF hu
  refine ⟨evalTransferWF_withTerms_levels hwf ⟨hwf.storeWF, hw, ⟨hwf.hintHeadsFlat, hwf.hintPrevFlat⟩⟩ hfm,
    rfl, rfl, ?_⟩
  exact ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
    List.prefix_refl _, arenaVals_prefix_of_extends hwf.termLevelsWF hw ext⟩

/-- A checker call whose generated runs simulate the source at the source token, as a body. -/
theorem BodySim.checker {own : Option InputId} {α : Type} [TokMap α] {b : Body pureSignature (α × check.Checker)}
    {src : Result (α × check.Checker)} {tok₀ : limits.CancelToken} {ck : check.Checker}
    (h : ∀ q a rest, b.eval b.entry q = .ok (a, rest) → AllReplies (LegalReply pureClosures own) q →
      (∀ u, q = u ++ rest → AllFalsePolls u) →
      src = .ok (a.1, withTokenChecker tok₀ a.2) ∧ EvalTransferWF a.2.en ∧ EngineStepFrame ck.en a.2.en ∧
        (RecordedModeOK ck.en → RecordedModeOK a.2.en))
    (keep : ∀ x : α, TokMap.tmap tok₀ x = x) :
    BodySim own b src (TokRel tok₀ ck Prod.snd) :=
  fun q a rest run legal hfalse =>
    let ⟨hsrc, wf, frame, mode⟩ := h q a rest run legal hfalse
    ⟨_, hsrc, congrArg₂ Prod.mk (keep a.1).symm rfl, wf, frame, mode⟩

/-- The result of one step of `type_former_telescope_loop`. -/
private abbrev TypeFormerOut :=
  Sum (Usize × U32 × U32 × check.Checker × alloc.vec.Vec U32)
    (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker × alloc.vec.Vec U32)

/-- The checker of a `type_former_telescope_loop` result. -/
private def typeFormerChecker : TypeFormerOut → check.Checker
  | .inl (_, _, _, c, _) => c
  | .inr (_, c, _) => c

/-- The value a `type_former_telescope_loop` step binds after its parameter or index check. -/
private abbrev TypeFormerStep :=
  Sum (check.Checker × alloc.vec.Vec U32 × Option U32 × U32 × U32)
    (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)

private def typeFormerStepChecker : TypeFormerStep → check.Checker
  | .inl (c, _, _, _, _) => c
  | .inr (_, c) => c

/-- The arguments of the next `type_former_telescope_loop` iteration. -/
private abbrev TypeFormerArgs :=
  check.Checker × U32 × Usize × Bool × alloc.vec.Vec U32 × U32 × Usize × Option U32

/-- The value a `type_former_telescope_loop` step binds after substituting and normalizing the codomain. -/
private abbrev TypeFormerNext :=
  Sum (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
    (Sum TypeFormerArgs (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) ×
      check.Checker × alloc.vec.Vec U32))

private def typeFormerNextChecker : TypeFormerNext → check.Checker
  | .inl (_, c) => c
  | .inr (.inl (c, _, _, _, _, _, _, _)) => c
  | .inr (.inr (_, c, _)) => c

/-- The value a `type_former_telescope_loop` step decides to return or to continue with. -/
private abbrev TypeFormerExit := Sum (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) ×
  check.Checker × alloc.vec.Vec U32) TypeFormerArgs

private def typeFormerExitChecker : TypeFormerExit → check.Checker
  | .inl (_, c, _) => c
  | .inr (c, _, _, _, _, _, _, _) => c

/-- The value a parameter step of `type_former_telescope_loop` binds. -/
private abbrev TypeFormerParam :=
  Sum (check.Checker × alloc.vec.Vec U32 × U32)
    (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)

private def typeFormerParamChecker : TypeFormerParam → check.Checker
  | .inl (c, _, _) => c
  | .inr (_, c) => c

/-- The value the parameter comparison of `type_former_telescope_loop` binds after the sort check. -/
private abbrev TypeFormerSorted :=
  Sum check.Checker (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)

private def typeFormerSortedChecker : TypeFormerSorted → check.Checker
  | .inl c => c
  | .inr (_, c) => c

/-- The value the parameter comparison of `type_former_telescope_loop` binds after the definitional check. -/
private abbrev TypeFormerCompared :=
  Sum (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
    (check.Checker × alloc.vec.Vec U32 × U32)

private def typeFormerComparedChecker : TypeFormerCompared → check.Checker
  | .inl (_, c) => c
  | .inr (c, _, _) => c

private theorem inductive_type_former_telescope_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {ty : U32} {np : Usize} {first : Bool} {params : alloc.vec.Vec U32} {ty1 : U32}
    {count : Usize} {indexLevel : Option U32} {q rest : Cursor pureSignature} {w : TypeFormerOut}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.type_former_telescope_loop ck ty np first params ty1 count indexLevel).eval
      (Twin.Body.Kernel.inductive.type_former_telescope_loop ck ty np first params ty1 count indexLevel).entry q =
        .ok (w, rest)) :
    FalsePollSim own
      (inductive.type_former_telescope_loop (withTokenChecker tok₀ ck) ty np first params ty1 count indexLevel)
      (TokRel tok₀ ck typeFormerChecker) q w rest := by
  rw [Twin.Body.Kernel.inductive.type_former_telescope_loop.eq_body] at run
  let spec (_ : Unit)
      (p : check.Checker × U32 × Usize × Bool × alloc.vec.Vec U32 × U32 × Usize × Option U32)
      (start : Cursor pureSignature) (out : TypeFormerOut) (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.1.en →
        FalsePollSim own (inductive.type_former_telescope_loop (withTokenChecker tok₀ p.1) p.2.1 p.2.2.1
          p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2)
          (TokRel tok₀ p.1 typeFormerChecker) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (ck, ty, np, first, params, ty1, count, indexLevel)
    q w rest run).2 hwf
  intro _ ⟨c, tyA, npA, firstA, paramsA, tyB, countA, levelA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.type_former_telescope_loop (withTokenChecker tok₀ c) tyA npA
    firstA paramsA tyB countA levelA) (TokRel tok₀ c typeFormerChecker)) _) callCore hcalls start value finish run
  rw [inductive.type_former_telescope_loop.eq_def]
  refine FalsePollSim.bind (R := fun s s' => s = s' ∧ s = c.en.t.scope) hpre
    (FalsePollSim.lift fun s hs => ⟨s, hs, rfl, (Result.ok_injective hs).symm⟩) fun s s' hs => ?_
  obtain ⟨rfl, rfl⟩ := hs
  refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.ofBody fun q nv rest nodeRun legal _ =>
    ⟨nv, scope_backend.Storage.view_node_src hwfC.storeWF.packed hwfC.storeWF.extra legal nodeRun, rfl⟩)
    fun nv nv' hnv => ?_
  subst hnv
  cases nv
  case Pi a b =>
    refine FalsePollSim.bind (R := TokRel tok₀ c typeFormerStepChecker) hpre ?_ fun s1 s1' hs1 => ?_
    · refine FalsePollSim.dite (fun hlt => ?_) (fun hlt => ?_)
      · rw [ite_eq_left hlt]
        refine FalsePollSim.bind (R := TokRel tok₀ c typeFormerParamChecker) hpre ?_ fun s2 s2' hs2 => ?_
        · refine FalsePollSim.dite (fun hf => ?_) (fun hf => ?_)
          · rw [ite_eq_left hf]
            refine FalsePollSim.bind (R := fun r r' => r' = (r.1, withTokenChecker tok₀ r.2) ∧ r.2.en = c.en) hpre
              (FalsePollSim.ofBody fun q r rest uRun legal _ => ?_) fun r r' hr => ?_
            · obtain ⟨src, hen⟩ := inductive_unannotated_flat_src hwfC legal uRun
              exact ⟨_, (inductive_unannotated_tok tok₀ c r.2 a r.1 src).1, rfl, hen⟩
            · obtain ⟨rfl, hen⟩ := hr
              rcases r with ⟨a1, c1⟩
              have hwf1 : EvalTransferWF c1.en := hen ▸ hwfC
              refine FalsePollSim.bind (R := TokRel tok₀ c1 Prod.snd) hpre
                (FalsePollSim.checker (fun q r rest clRun legal hfalse =>
                  checker_checked_local_false_poll_sim_gen tok₀ hwf1 legal hfalse clRun) fun _ => rfl)
                fun r r' hr => ?_
              obtain ⟨rfl, post⟩ := hr
              have post' : CheckerStepPost c r.2 := CheckerStepPost.of_en_eq hen post
              rcases r with ⟨r1 | e1, c2⟩
              · refine FalsePollSim.lift fun x hx => ?_
                obtain ⟨p1, hp1, hx⟩ := bind_eq_ok hx
                cases Result.ok_injective hx
                exact ⟨_, bind_ok_of hp1 rfl, rfl, post'⟩
              · refine FalsePollSim.lift fun x hx => ?_
                cases Result.ok_injective hx
                exact ⟨_, rfl, rfl, post'⟩
          · rw [ite_eq_right hf]
            refine FalsePollSim.lift_bind fun p hp => ?_
            rw [hp, bind_ok]
            refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.ofBody fun q pt rest aRun legal _ =>
              ⟨pt, (checker_annotation_tok tok₀ c p).trans (check.Checker.annotation_src hwfC.storeWF.packed.base
                hwfC.storeWF.extra.base legal aRun), rfl⟩) fun pt pt' hpt => ?_
            subst hpt
            refine FalsePollSim.bind (R := TokRel tok₀ c typeFormerSortedChecker) hpre ?_ fun s3 s3' hs3 => ?_
            · refine FalsePollSim.dite (fun hne => ?_) (fun hne => ?_)
              · rw [ite_eq_left hne]
                refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
                  (FalsePollSim.checker (fun q r rest sortRun legal hfalse =>
                    checker_infer_sort_false_poll_sim_gen tok₀ hwfC legal hfalse sortRun) fun _ => rfl)
                  fun r r' hr => ?_
                obtain ⟨rfl, post⟩ := hr
                refine FalsePollSim.lift fun x hx => ?_
                rcases r with ⟨r1 | e1, c1⟩
                all_goals
                  cases Result.ok_injective hx
                  exact ⟨_, rfl, rfl, post⟩
              · rw [ite_eq_right hne]
                refine FalsePollSim.lift fun x hx => ?_
                cases Result.ok_injective hx
                exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
            · obtain ⟨rfl, post3⟩ := hs3
              refine FalsePollSim.bind (R := TokRel tok₀ c typeFormerComparedChecker) hpre ?_
                fun s4 s4' hs4 => ?_
              · rcases s3 with c1 | ⟨r1, c1⟩
                · refine FalsePollSim.bind (R := TokRel tok₀ c1 Prod.snd) hpre
                    (FalsePollSim.checker (fun q r rest defeqRun legal hfalse =>
                      checker_defeq_false_poll_sim_gen tok₀ post3.1 legal hfalse defeqRun) fun _ => rfl)
                    fun r r' hr => ?_
                  obtain ⟨rfl, post⟩ := hr
                  have post' := CheckerStepPost.trans post3 post
                  refine FalsePollSim.lift fun x hx => ?_
                  obtain ⟨s5, hs5, hx⟩ := bind_eq_ok hx
                  rcases r with ⟨(_ | _) | e1, c2⟩
                  · obtain ⟨e, he, hs5⟩ := bind_eq_ok hs5
                    cases Result.ok_injective hs5
                    cases Result.ok_injective hx
                    exact ⟨_, bind_ok_of (bind_ok_of he rfl) rfl, rfl, post'⟩
                  · cases Result.ok_injective hs5
                    cases Result.ok_injective hx
                    exact ⟨_, bind_ok_of rfl rfl, rfl, post'⟩
                  · cases Result.ok_injective hs5
                    cases Result.ok_injective hx
                    exact ⟨_, bind_ok_of rfl rfl, rfl, post'⟩
                · refine FalsePollSim.lift fun x hx => ?_
                  cases Result.ok_injective hx
                  exact ⟨_, rfl, rfl, post3⟩
              · obtain ⟨rfl, post4⟩ := hs4
                refine FalsePollSim.lift fun x hx => ?_
                rcases s4 with ⟨r1, c1⟩ | ⟨c1, v1, p1⟩
                all_goals
                  cases Result.ok_injective hx
                  exact ⟨_, rfl, rfl, post4⟩
        · obtain ⟨rfl, post2⟩ := hs2
          refine FalsePollSim.lift fun x hx => ?_
          rcases s2 with ⟨c1, params1, x1⟩ | ⟨r1, c1⟩
          all_goals
            obtain ⟨s3, hs3, hx⟩ := bind_eq_ok hx
            cases Result.ok_injective hs3
            cases Result.ok_injective hx
            exact ⟨_, bind_ok_of rfl rfl, rfl, post2⟩
      · rw [ite_eq_right hlt]
        refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
          (FalsePollSim.checker (fun q r rest sortRun legal hfalse =>
            checker_infer_sort_false_poll_sim_gen tok₀ hwfC legal hfalse sortRun) fun _ => rfl)
          fun r r' hr => ?_
        obtain ⟨rfl, post⟩ := hr
        rcases r with ⟨val | e1, c1⟩
        · refine FalsePollSim.bind (R := fun r r' => r' = (withTokenChecker tok₀ r.1, r.2) ∧ CheckerStepPost c r.1)
            hpre ?_ fun r r' hr => ?_
          · rcases levelA with _ | m
            · refine FalsePollSim.lift fun x hx => ?_
              cases Result.ok_injective hx
              exact ⟨_, rfl, rfl, post⟩
            · refine FalsePollSim.bind (R := fun r r' => r = r' ∧ c1.en.t.max m val = .ok r) hpre
                (FalsePollSim.ofBody fun q r rest maxRun legal _ =>
                  have src := terms_max_flat_src post.1.termLevelsWF post.1.termLevelMapFlat legal maxRun
                  ⟨r, src, rfl, src⟩) fun r r' hr => ?_
              obtain ⟨rfl, hmax⟩ := hr
              obtain ⟨hwf2, frame2⟩ := terms_max_engine post.1 hmax
              refine FalsePollSim.lift fun x hx => ?_
              cases Result.ok_injective hx
              exact ⟨_, rfl, rfl, CheckerStepPost.trans post ⟨hwf2, frame2, id⟩⟩
          · obtain ⟨rfl, post2⟩ := hr
            rcases r with ⟨c2, i⟩
            refine FalsePollSim.bind (R := fun r r' => r' = (r.1, withTokenChecker tok₀ r.2) ∧ r.2.en = c2.en) hpre
              (FalsePollSim.ofBody fun q r rest uRun legal _ => ?_) fun r r' hr => ?_
            · obtain ⟨src, hen⟩ := inductive_unannotated_flat_src post2.1 legal uRun
              exact ⟨_, (inductive_unannotated_tok tok₀ c2 r.2 a r.1 src).1, rfl, hen⟩
            · obtain ⟨rfl, hen⟩ := hr
              rcases r with ⟨a1, c3⟩
              have hwf3 : EvalTransferWF c3.en := hen ▸ post2.1
              refine FalsePollSim.bind (R := TokRel tok₀ c3 Prod.snd) hpre
                (FalsePollSim.checker (fun q r rest localRun legal _ =>
                  checker_local_flat_sim_gen tok₀ hwf3 legal localRun) fun _ => rfl)
                fun r r' hr => ?_
              obtain ⟨rfl, post4⟩ := hr
              have post' : CheckerStepPost c r.2 := CheckerStepPost.trans post2 (CheckerStepPost.of_en_eq hen post4)
              refine FalsePollSim.lift fun x hx => ?_
              rcases r with ⟨x4, c4⟩
              cases Result.ok_injective hx
              exact ⟨_, rfl, rfl, post'⟩
        · refine FalsePollSim.lift fun x hx => ?_
          cases Result.ok_injective hx
          exact ⟨_, rfl, rfl, post⟩
    · obtain ⟨rfl, post1⟩ := hs1
      refine FalsePollSim.bind (R := TokRel tok₀ c typeFormerNextChecker) hpre ?_ fun s2 s2' hs2 => ?_
      · rcases s1 with ⟨c1, params1, level1, b1, x⟩ | ⟨r1, c1⟩
        · refine FalsePollSim.bind (R := fun r r' => r = r' ∧ TermsFlatWF r.2 ∧ r.2.u = c1.en.t.u ∧
            TermsPrefix c1.en.t r.2) hpre (FalsePollSim.ofBody fun q r rest substRun legal _ => ?_)
            fun r r' hr => ?_
          · obtain ⟨src, wf, hu, pre⟩ := terms_subst_flat_src (TermsFlatWF.of_evalTransferWF post1.1) legal substRun
            exact ⟨r, src, rfl, wf, hu, pre⟩
          · obtain ⟨rfl, wf2, hu2, pre2⟩ := hr
            rcases r with ⟨ty2, t1⟩
            have hwf2 : EvalTransferWF { c1 with en := { c1.en with t := t1 } }.en :=
              EvalTransferWF.withTerms post1.1 wf2 hu2
            refine FalsePollSim.bind (R := TokRel tok₀ { c1 with en := { c1.en with t := t1 } } Prod.snd) hpre
              (FalsePollSim.checker (fun q r rest whnfRun legal hfalse =>
                checker_whnf_false_poll_sim_gen tok₀ hwf2 legal hfalse whnfRun) fun _ => rfl)
              fun r r' hr => ?_
            obtain ⟨rfl, post2⟩ := hr
            have post12 : CheckerStepPost c r.2 :=
              CheckerStepPost.trans post1 (CheckerStepPost.trans (c := r.2) ⟨hwf2, ⟨rfl, rfl, pre2⟩, id⟩ post2)
            rcases r with ⟨r2 | e2, c2⟩
            · refine FalsePollSim.lift fun x hx => ?_
              obtain ⟨n1, hn1, hx⟩ := bind_eq_ok hx
              cases Result.ok_injective hx
              exact ⟨_, by rw [hn1]; simp only [TokMap.tmap, Sum.map, Sum.elim, Function.comp, bind_ok]; rfl, rfl, post12⟩
            · refine FalsePollSim.lift fun x hx => ?_
              cases Result.ok_injective hx
              exact ⟨_, rfl, rfl, post12⟩
        · refine FalsePollSim.lift fun x hx => ?_
          cases Result.ok_injective hx
          exact ⟨_, rfl, rfl, post1⟩
      · obtain ⟨rfl, post2⟩ := hs2
        refine FalsePollSim.bind (R := TokRel tok₀ c typeFormerExitChecker) hpre
          (FalsePollSim.lift fun x hx => ?_) fun s3 s3' hs3 => ?_
        · rcases s2 with ⟨r1, c1⟩ | ⟨c1, n1, n2, n3, n4, n5, n6, n7⟩ | ⟨r1, c1, v1⟩
          all_goals
            cases Result.ok_injective hx
            exact ⟨_, rfl, rfl, post2⟩
        · obtain ⟨rfl, post3⟩ := hs3
          rcases s3 with ⟨r1, c1, v1⟩ | ⟨c1, n1, n2, n3, n4, n5, n6, n7⟩
          · refine FalsePollSim.lift fun x hx => ?_
            cases Result.ok_injective hx
            exact ⟨_, rfl, rfl, post3⟩
          · refine FalsePollSim.call fun q w mid hspec => ?_
            exact (hspec.2 post3.1).mono fun w w' hw => ⟨hw.1, post3.trans hw.2⟩
  all_goals
    refine FalsePollSim.lift fun x hx => ?_
    obtain ⟨i, hi, hx⟩ := bind_eq_ok hx
    cases Result.ok_injective hx
    exact ⟨_, by rw [hi, bind_ok]; rfl, rfl, CheckerStepPost.refl hwfC⟩

/-- The result of `type_former_telescope`. -/
private abbrev TypeFormerResult :=
  core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker × alloc.vec.Vec U32

theorem inductive_type_former_telescope_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {ty : U32} {np : Usize} {first : Bool} {params : alloc.vec.Vec U32}
    (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.type_former_telescope ck ty np first params)
      (inductive.type_former_telescope (withTokenChecker tok₀ ck) ty np first params)
      (TokRel tok₀ ck fun r => r.2.1) := by
  rw [Twin.Body.Kernel.inductive.type_former_telescope.eq_body]
  unfold inductive.type_former_telescope
  refine BodySim.bind (R := TokRel tok₀ ck Prod.snd) (BodySim.checker (fun q r rest whnfRun legal hfalse =>
    checker_whnf_false_poll_sim_gen tok₀ hwf legal hfalse whnfRun) fun _ => rfl) fun r r' hr => ?_
  obtain ⟨rfl, post⟩ := hr
  rcases r with ⟨val | e, c1⟩
  · refine BodySim.bind (R := TokRel tok₀ c1 typeFormerChecker) (fun q w rest run =>
      inductive_type_former_telescope_loop_false_poll_sim tok₀ post.1 run) fun s s' hs => ?_
    obtain ⟨rfl, post2⟩ := hs
    refine BodySim.lift fun x hx => ?_
    rcases s with ⟨n, t, l, c2, v⟩ | ⟨r, c2, v⟩
    all_goals
      cases Result.ok_injective hx
      exact ⟨_, rfl, rfl, CheckerStepPost.trans post post2⟩
  · refine BodySim.lift fun x hx => ?_
    cases Result.ok_injective hx
    exact ⟨_, rfl, rfl, post⟩

/-- The result of `check_type_formers`. -/
private abbrev TypeFormersResult :=
  core.result.Result (U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker ×
    alloc.vec.Vec U32

private theorem inductive_check_type_formers_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind)} {ck : check.Checker}
    {np : Usize} {params : alloc.vec.Vec U32} {result : U32} {levels : alloc.vec.Vec U32}
    {q rest : Cursor pureSignature} {w : TypeFormersResult}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.check_type_formers_loop iter ck np params result levels).eval
      (Twin.Body.Kernel.inductive.check_type_formers_loop iter ck np params result levels).entry q =
        .ok (w, rest)) :
    FalsePollSim own (inductive.check_type_formers_loop iter (withTokenChecker tok₀ ck) np params result levels)
      (TokRel tok₀ ck fun r : TypeFormersResult => r.2.1) q w rest := by
  rw [Twin.Body.Kernel.inductive.check_type_formers_loop.eq_body] at run
  let spec (_ : Unit)
      (p : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind) × check.Checker × Usize ×
        alloc.vec.Vec U32 × U32 × alloc.vec.Vec U32)
      (start : Cursor pureSignature) (out : TypeFormersResult) (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.1.en →
        FalsePollSim own (inductive.check_type_formers_loop p.1 (withTokenChecker tok₀ p.2.1) p.2.2.1 p.2.2.2.1
          p.2.2.2.2.1 p.2.2.2.2.2) (TokRel tok₀ p.2.1 fun r : TypeFormersResult => r.2.1) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, ck, np, params, result, levels) q w rest run).2 hwf
  intro _ ⟨it, c, npA, paramsA, resultA, levelsA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.check_type_formers_loop it (withTokenChecker tok₀ c) npA
    paramsA resultA levelsA) (TokRel tok₀ c fun r : TypeFormersResult => r.2.1)) _) callCore hcalls start value
    finish run
  rw [inductive.check_type_formers_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | ⟨idx, i⟩, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
      (FalsePollSim.checker (fun q r rest sortRun legal hfalse =>
        checker_infer_sort_false_poll_sim_gen tok₀ hwfC legal hfalse sortRun) fun _ => rfl)
      fun r r' hr => ?_
    obtain ⟨rfl, post1⟩ := hr
    rcases r with ⟨_ | e1, c1⟩
    · refine FalsePollSim.bind (R := TokRel tok₀ c1 fun r : TypeFormerResult => r.2.1) hpre
        (FalsePollSim.ofBody (inductive_type_former_telescope_false_poll_sim tok₀ post1.1)) fun r r' hr => ?_
      obtain ⟨rfl, post2⟩ := hr
      have post12 := CheckerStepPost.trans post1 post2
      rcases r with ⟨⟨count, ty, level⟩ | e2, c2, params1⟩
      · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun ls ls' hls => ?_
        subst hls
        refine FalsePollSim.ite (fun hlt => ?_) (fun hlt => ?_)
        · refine FalsePollSim.lift fun y hy => ?_
          obtain ⟨e, he, hy⟩ := bind_eq_ok hy
          cases Result.ok_injective hy
          exact ⟨_, bind_ok_of he rfl, rfl, post12⟩
        · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩)
            fun i1 i1' hi1 => ?_
          subst hi1
          refine FalsePollSim.ite (fun hne => ?_) (fun hne => ?_)
          · refine FalsePollSim.lift fun y hy => ?_
            obtain ⟨e, he, hy⟩ := bind_eq_ok hy
            cases Result.ok_injective hy
            exact ⟨_, bind_ok_of he rfl, rfl, post12⟩
          · refine FalsePollSim.bind (R := TokRel tok₀ c2 Prod.snd) hpre
              (FalsePollSim.checker (fun q r rest sortRun legal hfalse =>
                checker_ensure_sort_false_poll_sim_gen tok₀ post12.1 legal hfalse sortRun) fun _ => rfl)
              fun r r' hr => ?_
            obtain ⟨rfl, post3⟩ := hr
            have post123 := CheckerStepPost.trans post12 post3
            rcases r with ⟨val1 | e3, c3⟩
            · refine FalsePollSim.ite (fun hidx => ?_) (fun hidx => ?_)
              · refine FalsePollSim.call fun q w mid hspec => ?_
                exact (hspec.2 post123.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post123 hw.2⟩
              · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.ofBody fun q b rest eqRun legal _ =>
                  ⟨b, universe.Terms.level_eq_src post123.1.termLevelsWF legal eqRun, rfl⟩) fun b b' hb => ?_
                subst hb
                refine FalsePollSim.ite (fun hb => ?_) (fun hb => ?_)
                · refine FalsePollSim.call fun q w mid hspec => ?_
                  exact (hspec.2 post123.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post123 hw.2⟩
                · refine FalsePollSim.lift fun y hy => ?_
                  obtain ⟨e, he, hy⟩ := bind_eq_ok hy
                  cases Result.ok_injective hy
                  exact ⟨_, bind_ok_of he rfl, rfl, post123⟩
            · refine FalsePollSim.lift fun y hy => ?_
              cases Result.ok_injective hy
              exact ⟨_, rfl, rfl, post123⟩
      · refine FalsePollSim.lift fun y hy => ?_
        cases Result.ok_injective hy
        exact ⟨_, rfl, rfl, post12⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post1⟩

theorem inductive_check_type_formers_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {inds : Slice inductive.Ind} {np : Usize} {params : alloc.vec.Vec U32}
    (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.check_type_formers ck inds np params)
      (inductive.check_type_formers (withTokenChecker tok₀ ck) inds np params) (TokRel tok₀ ck fun r => r.2.1) := by
  rw [Twin.Body.Kernel.inductive.check_type_formers.eq_body]
  unfold inductive.check_type_formers
  refine BodySim.lift_bind fun it hit => ?_
  rw [hit, bind_ok]
  refine BodySim.lift_bind fun en hen => ?_
  rw [hen, bind_ok]
  exact fun q w rest run => inductive_check_type_formers_loop_false_poll_sim tok₀ hwf run

private theorem inductive_check_ctor_param_domains_loop_false_poll_sim {own : Option InputId}
    (tok₀ : limits.CancelToken) {params : Slice U32} {iter : core.slice.iter.Iter inductive.Ctor}
    {ck : check.Checker} {np : Usize} {q rest : Cursor pureSignature}
    {w : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.check_ctor_param_domains_loop params iter ck np).eval
      (Twin.Body.Kernel.inductive.check_ctor_param_domains_loop params iter ck np).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.check_ctor_param_domains_loop params iter (withTokenChecker tok₀ ck) np)
      (TokRel tok₀ ck Prod.snd) q w rest := by
  rw [Twin.Body.Kernel.inductive.check_ctor_param_domains_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice U32 × core.slice.iter.Iter inductive.Ctor × check.Checker × Usize)
      (start : Cursor pureSignature) (out : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.2.1.en →
        FalsePollSim own (inductive.check_ctor_param_domains_loop p.1 p.2.1 (withTokenChecker tok₀ p.2.2.1) p.2.2.2)
          (TokRel tok₀ p.2.2.1 Prod.snd) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (params, iter, ck, np) q w rest run).2 hwf
  intro _ ⟨ps, it, c, npA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.check_ctor_param_domains_loop ps it
    (withTokenChecker tok₀ c) npA) (TokRel tok₀ c Prod.snd)) _) callCore hcalls start value finish run
  rw [inductive.check_ctor_param_domains_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | ctor, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
      (FalsePollSim.checker (fun q r rest telRun legal hfalse =>
        checker_telescope_param_domains_false_poll_sim_gen tok₀ hwfC legal hfalse telRun) fun _ => rfl)
      fun r r' hr => ?_
    obtain ⟨rfl, post⟩ := hr
    rcases r with ⟨_ | e, c1⟩
    · refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 post.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post hw.2⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post⟩

theorem inductive_check_ctor_param_domains_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {ctors : Slice inductive.Ctor} {params : Slice U32} {np : Usize}
    (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.check_ctor_param_domains ck ctors params np)
      (inductive.check_ctor_param_domains (withTokenChecker tok₀ ck) ctors params np) (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.check_ctor_param_domains.eq_body]
  unfold inductive.check_ctor_param_domains
  refine BodySim.lift_bind fun it hit => ?_
  rw [hit, bind_ok]
  exact fun q w rest run => inductive_check_ctor_param_domains_loop_false_poll_sim tok₀ hwf run

theorem inductive_check_formers_and_domains_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {np : Usize}
    {params : alloc.vec.Vec U32} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.check_formers_and_domains ck inds ctors np params)
      (inductive.check_formers_and_domains (withTokenChecker tok₀ ck) inds ctors np params)
      (TokRel tok₀ ck fun r => r.2.1) := by
  rw [Twin.Body.Kernel.inductive.check_formers_and_domains.eq_body]
  unfold inductive.check_formers_and_domains
  refine BodySim.bind (R := TokRel tok₀ ck fun r => r.2.1) (inductive_check_type_formers_false_poll_sim tok₀ hwf)
    fun r r' hr => ?_
  obtain ⟨rfl, post⟩ := hr
  rcases r with ⟨_ | e, c1, params1⟩
  · refine BodySim.bind (R := TokRel tok₀ c1 Prod.snd) (inductive_check_ctor_param_domains_false_poll_sim tok₀ post.1)
      fun r r' hr => ?_
    obtain ⟨rfl, post2⟩ := hr
    refine BodySim.lift fun y hy => ?_
    rcases r with ⟨_ | e2, c2⟩
    all_goals
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, CheckerStepPost.trans post post2⟩
  · refine BodySim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, post⟩

/-! ### The checker at a section entry -/

/-- The store a stage checks with keeps well-formed universes: the selected store keeps those of the checking store
or starts from the default ones. -/
theorem stage_store_universes {inp : parse.Input} {checks st rest : nbe.Store} {ctx : synthetic.Context}
    (levels : ArenaWF checks.u.levels) (map : Layered.Nbe.LevelMapFlatOK checks.u)
    (h : parse.Input.stage_store inp checks ctx = .ok (st, rest)) :
    ArenaWF st.u.levels ∧ Layered.Nbe.LevelMapFlatOK st.u := by
  obtain ⟨selected, -, select, shape⟩ := Layered.Check.stage_store_fields h
  have same : st.u = selected.u := by rw [shape]
  rw [same]
  unfold nbe.Store.for_context at select
  obtain ⟨b, -, select⟩ := bind_eq_ok select
  cases b with
  | true =>
    obtain ⟨⟨hm, _⟩, -, select⟩ := bind_eq_ok select
    obtain ⟨fresh, freshAt, select⟩ := bind_eq_ok select
    obtain ⟨k, -, select⟩ := bind_eq_ok select
    obtain ⟨kept, keptAt, select⟩ := bind_eq_ok select
    cases Result.ok_injective select
    have universes := store_default_universes freshAt
    rw [store_keep_verdicts_universes keptAt]
    exact ⟨(Layered.Nbe.Physical.universes_default_wf universes).mem, Layered.Nbe.universes_default_uFlat universes⟩
  | false =>
    obtain ⟨k, -, select⟩ := bind_eq_ok select
    obtain ⟨kept, keptAt, select⟩ := bind_eq_ok select
    cases Result.ok_injective select
    rw [store_keep_verdicts_universes keptAt]
    exact ⟨levels, map⟩

/-- A checker started from terms, an environment and a store with the transfer reads replays with a source token, is
well formed for the transfers and is ready. -/
theorem checker_with_safety_entry {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {st : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker}
    {q rest : Cursor pureSignature}
    (terms : TermsFlatWF t) (levelMap : Layered.Nbe.LevelMapFlatOK t.u) (names : ArenaWF ev.names)
    (decls : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK ev) (storeLevels : ArenaWF st.u.levels)
    (storeMap : Layered.Nbe.LevelMapFlatOK st.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.with_safety t ev ctx st params unsafe_).eval
      (Twin.Body.Kernel.check.Checker.with_safety t ev ctx st params unsafe_).entry q = .ok (ck, rest)) :
    ∃ tok, check.Checker.with_safety t ev ctx st params unsafe_ = .ok (withTokenChecker tok ck) ∧
      EvalTransferWF ck.en ∧ RecordedModeOK ck.en := by
  obtain ⟨used, -, legalUsed, exact⟩ := eval_to_consumed _ legal run
  obtain ⟨ck₀, src, heq, ready, ht, henv⟩ := checker_with_safety_sim (fun _ => nameMap) legalUsed exact
  have src' := src.trans (congrArg Result.ok (checkerEqModToken_eq_withToken heq))
  have sameU : ck.en.s.u = st.u := checker_with_safety_universes (ck := withTokenChecker ck₀.en.budget.cancel ck) src'
  refine ⟨_, src', ?_, ready⟩
  exact
    { storeWF := by rw [ht]; exact terms.storeWF
      termLevelsWF := by rw [ht]; exact terms.levelsWF
      termLevelMapFlat := by rw [ht]; exact levelMap
      hintHeadsFlat := by rw [ht]; exact terms.hints.heads
      hintPrevFlat := by rw [ht]; exact terms.hints.previous
      namesWF := by rw [henv]; exact names
      declsFlat := by rw [henv]; exact decls
      nameMapFlat := by rw [henv]; exact nameMap
      storeLevelsWF := by rw [sameU]; exact storeLevels
      storeLevelMapFlat := by rw [sameU]; exact storeMap }

/-- The first section of `generate_inner` (`inductive.rs`), from the checker's start to the end of
`check_formers_and_domains`, simulates the source at the source token of its checker. -/
theorem check_formers_and_domains_section_sim {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {st : nbe.Store} {ps : alloc.vec.Vec U32} {unsafe_ : Bool}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {np : Usize} {params : alloc.vec.Vec U32}
    (terms : TermsFlatWF t) (levelMap : Layered.Nbe.LevelMapFlatOK t.u) (names : ArenaWF ev.names)
    (decls : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK ev) (storeLevels : ArenaWF st.u.levels)
    (storeMap : Layered.Nbe.LevelMapFlatOK st.u) :
    BodySim own ((Twin.Body.Kernel.check.Checker.with_safety t ev ctx st ps unsafe_).bind fun ck =>
        Twin.Body.Kernel.inductive.check_formers_and_domains ck inds ctors np params)
      (Aeneas.Std.bind (check.Checker.with_safety t ev ctx st ps unsafe_) fun ck =>
        inductive.check_formers_and_domains ck inds ctors np params)
      (fun a b => ∃ tok, b = TokMap.tmap tok a ∧ EvalTransferWF a.2.1.en) := by
  refine BodySim.bind (R := fun ck b => ∃ tok, b = withTokenChecker tok ck ∧ EvalTransferWF ck.en)
    (fun q ck rest run legal _ => ?_) fun ck b hb => ?_
  · obtain ⟨tok, src, wf, -⟩ := checker_with_safety_entry terms levelMap names decls nameMap storeLevels storeMap
      legal run
    exact ⟨_, src, tok, rfl, wf⟩
  · obtain ⟨tok, rfl, wf⟩ := hb
    intro q w rest run legal hfalse
    obtain ⟨b, src, rfl, post⟩ := inductive_check_formers_and_domains_false_poll_sim tok wf q w rest run legal hfalse
    exact ⟨_, src, tok, rfl, post.1⟩

/-! ### Success of the first section -/

/-- A result pair whose result is `Ok`. -/
def okResult {β γ : Type} (p : core.result.Result β (error_ast.Error error.Diagnostic) × γ) : Prop :=
  ∃ v, p.1 = .Ok v


section Success
variable {I : Type} {In Out : I → Type} {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
variable {own : Option InputId}

/-- A checker call returning `Ok` from a ready checker consumed only `false` polls and leaves a ready checker. -/
theorem SuccessPolls.checker {β : Type} {b : Body pureSignature (core.result.Result β (error_ast.Error error.Diagnostic) ×
      check.Checker)}
    (h : ∀ q v ck' rest used, b.eval b.entry q = .ok ((.Ok v, ck'), rest) → AllReplies (LegalReply pureClosures own) q →
      q = used ++ rest → AllFalsePolls used ∧ ck'.en.aborted = false) :
    MBodySpec spec (SuccessPolls own (fun r => ∃ v, r.1 = .Ok v) (fun r => r.2.en.aborted = false))
      (MBody.ofBody b) :=
  SuccessPolls.ofBody fun q r rest run legal accepted => by
    obtain ⟨v, hv⟩ := accepted
    rcases r with ⟨r1, ck'⟩
    cases hv
    obtain ⟨used, cut⟩ := body_prefix _ _ run
    exact ⟨fun u hu => (h q v ck' rest u run legal hu).1, (h q v ck' rest used run legal cut).2⟩

/-- A checker call returning `Ok` from a ready checker consumed only `false` polls and leaves a ready checker, as a
body. -/
theorem BodySuccess.checker {β : Type} {b : Body pureSignature (core.result.Result β (error_ast.Error error.Diagnostic) ×
      check.Checker)}
    (h : ∀ q v ck' rest used, b.eval b.entry q = .ok ((.Ok v, ck'), rest) → AllReplies (LegalReply pureClosures own) q →
      q = used ++ rest → AllFalsePolls used ∧ ck'.en.aborted = false) :
    BodySuccess own b okResult (fun r => r.2.en.aborted = false) := fun q r rest run legal accepted => by
  obtain ⟨v, hv⟩ := accepted
  rcases r with ⟨r1, ck'⟩
  cases hv
  obtain ⟨used, cut⟩ := body_prefix _ _ run
  exact ⟨fun u hu => (h q v ck' rest u run legal hu).1, (h q v ck' rest used run legal cut).2⟩

/-- A step whose value is not accepted leads to a continuation that refuses, when the continuation is a lift. -/
theorem refuses_lift {β : Type} {v : Result β} {accept : β → Prop} (h : ∀ y, v = .ok y → ¬ accept y) :
    MBodySpec spec (fun _ y _ => ¬ accept y) (MBody.lift (I := I) (In := In) (Out := Out) v) :=
  (MBodySpec.lift v).mono fun _ y _ hy => h y hy.1

/-- A sequence refuses when its continuation refuses at every value. -/
theorem refuses_bind {α β : Type} {m : MBody pureSignature I In Out α} {g : α → MBody pureSignature I In Out β}
    {accept : β → Prop} (h : ∀ a, MBodySpec spec (fun _ y _ => ¬ accept y) (g a)) :
    MBodySpec spec (fun _ y _ => ¬ accept y) (m.bind g) :=
  (MBodySpec.bind (S₁ := fun _ _ _ => True) (S₂ := fun _ _ y _ => ¬ accept y) (MBodySpec.true fun _ _ _ => trivial)
    h).mono fun _ _ _ ⟨_, _, _, h⟩ => h

/-- A sequence whose first part reads no cancellation poll is accepted when its continuation is. -/
theorem SuccessPolls.quiet_bind (hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid) {α β : Type}
    {b : Body pureSignature α} {g : α → MBody pureSignature I In Out β} {accept ready : β → Prop}
    (quiet : b.ReadsWithin (fun site : PureSite => site ≠ .cancelPoll))
    (hg : ∀ a, MBodySpec spec (SuccessPolls own accept ready) (g a)) :
    MBodySpec spec (SuccessPolls own accept ready) ((MBody.ofBody b).bind g) :=
  SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre
    (SuccessPolls.quiet quiet fun _ _ _ _ _ _ => trivial) (fun a _ => hg a) fun _ h => absurd trivial h

/-- A lifted step whose continuation refuses at its value refuses. -/
theorem refuses_lift_bind {α β : Type} {v : Result α} {g : α → MBody pureSignature I In Out β} {accept : β → Prop}
    (h : ∀ a, v = .ok a → MBodySpec spec (fun _ y _ => ¬ accept y) (g a)) :
    MBodySpec spec (fun _ y _ => ¬ accept y) ((MBody.lift v).bind g) :=
  MBodySpec.lift_bind h

end Success

/-- A sequence whose first part reads no cancellation poll is accepted when its continuation is, as a body. -/
theorem BodySuccess.quiet_bind {own : Option InputId} {α β : Type} {b : Body pureSignature α}
    {g : α → Body pureSignature β} {accept ready : β → Prop}
    (quiet : b.ReadsWithin (fun site : PureSite => site ≠ .cancelPoll))
    (hg : ∀ a, BodySuccess own (g a) accept ready) : BodySuccess own (b.bind g) accept ready :=
  BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True)
    (fun _ _ _ run _ _ => ⟨allFalsePolls_of_quiet quiet run, trivial⟩) (fun a _ => hg a) fun _ h => absurd trivial h

/-- An accepted `type_former_telescope_loop` step ends the telescope or returns an `Ok` result. -/
private def typeFormerAccept : TypeFormerOut → Prop := Sum.elim (fun _ => True) okResult

private theorem inductive_type_former_telescope_loop_success {own : Option InputId}
    {ck : check.Checker} {ty : U32} {np : Usize} {first : Bool} {params : alloc.vec.Vec U32} {ty1 : U32}
    {count : Usize} {indexLevel : Option U32} {q rest : Cursor pureSignature} {w : TypeFormerOut}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.type_former_telescope_loop ck ty np first params ty1 count indexLevel).eval
      (Twin.Body.Kernel.inductive.type_former_telescope_loop ck ty np first params ty1 count indexLevel).entry q =
        .ok (w, rest)) :
    SuccessPolls own typeFormerAccept (fun w => (typeFormerChecker w).en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.type_former_telescope_loop.eq_body] at run
  let spec (_ : Unit)
      (p : check.Checker × U32 × Usize × Bool × alloc.vec.Vec U32 × U32 × Usize × Option U32)
      (start : Cursor pureSignature) (out : TypeFormerOut) (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.1.en.aborted = false →
        SuccessPolls own typeFormerAccept (fun w => (typeFormerChecker w).en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (ck, ty, np, first, params, ty1, count, indexLevel)
    q w rest run).2 ready
  intro _ ⟨c, tyA, npA, firstA, paramsA, tyB, countA, levelA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own typeFormerAccept
    (fun w => (typeFormerChecker w).en.aborted = false)) _) callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun sc hsc => ?_
  refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre
    (SuccessPolls.quiet (by reads_within) fun _ _ _ _ _ _ => trivial) (fun nv _ => ?_)
    fun _ h => absurd trivial h
  cases nv
  case Pi a b =>
    refine SuccessPolls.bind (accept₁ := (Sum.elim (fun _ => True) okResult : TypeFormerStep → Prop))
      (ready₁ := fun s1 => (typeFormerStepChecker s1).en.aborted = false) hpre ?_ (fun s1 ready1 => ?_)
      fun s1 bad => ?_
    · refine SuccessPolls.dite (fun hlt => ?_) (fun hlt => ?_)
      · refine SuccessPolls.bind (accept₁ := (Sum.elim (fun _ => True) okResult : TypeFormerParam → Prop))
          (ready₁ := fun s2 => (typeFormerParamChecker s2).en.aborted = false) hpre ?_ (fun s2 ready2 => ?_)
          fun s2 bad => ?_
        · refine SuccessPolls.dite (fun hf => ?_) (fun hf => ?_)
          · refine SuccessPolls.bind (accept₁ := fun _ => True)
              (ready₁ := fun r : U32 × check.Checker => r.2.en.aborted = false) hpre
              (SuccessPolls.quiet (by reads_within) fun q r rest uRun _ _ => by
                rw [inductive_unannotated_en uRun]; exact readyC) (fun r ready1 => ?_) fun _ h => absurd trivial h
            refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used clRun legal cut =>
              checker_checked_local_success_control ready1 legal clRun cut) (fun r ready2 => ?_) fun r bad => ?_
            · refine SuccessPolls.lift fun x hx _ => ?_
              rcases r with ⟨r1 | e1, c2⟩
              · obtain ⟨p1, -, hx⟩ := bind_eq_ok hx
                cases Result.ok_injective hx
                exact ready2
              · cases Result.ok_injective hx
                exact ready2
            · refine refuses_lift fun y hy => ?_
              rcases r with ⟨r1 | e1, c2⟩
              · exact absurd ⟨r1, rfl⟩ bad
              · cases Result.ok_injective hy
                rintro ⟨x, hx⟩
                cases hx
          · refine SuccessPolls.lift_bind fun p hp => ?_
            refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre
              (SuccessPolls.quiet (by reads_within) fun _ _ _ _ _ _ => trivial) (fun pt _ => ?_)
              fun _ h => absurd trivial h
            refine SuccessPolls.bind (accept₁ := (Sum.elim (fun _ => True) okResult : TypeFormerSorted → Prop))
              (ready₁ := fun s3 => (typeFormerSortedChecker s3).en.aborted = false) hpre ?_ (fun s3 ready3 => ?_)
              fun s3 bad => ?_
            · refine SuccessPolls.dite (fun hne => ?_) (fun hne => ?_)
              · refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used sortRun legal cut =>
                  checker_infer_sort_success_control readyC legal sortRun cut) (fun r ready1 => ?_) fun r bad => ?_
                · refine SuccessPolls.lift fun x hx _ => ?_
                  rcases r with ⟨r1 | e1, c1⟩
                  all_goals
                    cases Result.ok_injective hx
                    exact ready1
                · refine refuses_lift fun y hy => ?_
                  rcases r with ⟨r1 | e1, c1⟩
                  · exact absurd ⟨r1, rfl⟩ bad
                  · cases Result.ok_injective hy
                    rintro ⟨x, hx⟩
                    cases hx
              · refine SuccessPolls.lift fun x hx _ => ?_
                cases Result.ok_injective hx
                exact readyC
            · refine SuccessPolls.bind (accept₁ := (Sum.elim okResult (fun _ => True) : TypeFormerCompared → Prop))
                (ready₁ := fun s4 => (typeFormerComparedChecker s4).en.aborted = false) hpre ?_
                (fun s4 ready4 => ?_) fun s4 bad => ?_
              · rcases s3 with c1 | ⟨r1, c1⟩
                · refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used defeqRun legal cut =>
                    checker_defeq_success_control ready3 legal defeqRun cut) (fun r ready1 => ?_)
                    fun r bad => ?_
                  · refine SuccessPolls.lift fun x hx _ => ?_
                    obtain ⟨s5, hs5, hx⟩ := bind_eq_ok hx
                    rcases r with ⟨(_ | _) | e1, c2⟩
                    · obtain ⟨e, -, hs5⟩ := bind_eq_ok hs5
                      cases Result.ok_injective hs5
                      cases Result.ok_injective hx
                      exact ready1
                    · cases Result.ok_injective hs5
                      cases Result.ok_injective hx
                      exact ready1
                    · cases Result.ok_injective hs5
                      cases Result.ok_injective hx
                      exact ready1
                  · refine refuses_lift fun y hy => ?_
                    rcases r with ⟨r1 | e1, c2⟩
                    · exact absurd ⟨r1, rfl⟩ bad
                    · obtain ⟨s5, hs5, hy⟩ := bind_eq_ok hy
                      cases Result.ok_injective hs5
                      cases Result.ok_injective hy
                      rintro ⟨x, hx⟩
                      cases hx
                · refine SuccessPolls.lift fun x hx accepted => ?_
                  cases Result.ok_injective hx
                  exact ready3
              · refine SuccessPolls.lift fun x hx _ => ?_
                rcases s4 with ⟨r1, c1⟩ | ⟨c1, v1, p1⟩
                all_goals
                  cases Result.ok_injective hx
                  exact ready4
              · refine refuses_lift fun y hy => ?_
                rcases s4 with ⟨r1, c1⟩ | ⟨c1, v1, p1⟩
                · cases Result.ok_injective hy
                  exact bad
                · exact absurd trivial bad
            · rcases s3 with c1 | ⟨r1, c1⟩
              · exact absurd trivial bad
              · refine MBodySpec.lift_bind fun s4 hs4 => ?_
                cases Result.ok_injective hs4
                refine refuses_lift fun y hy => ?_
                cases Result.ok_injective hy
                exact bad
        · refine SuccessPolls.lift fun x hx accepted => ?_
          rcases s2 with ⟨c1, params1, x1⟩ | ⟨r1, c1⟩
          · obtain ⟨s3, hs3, hx⟩ := bind_eq_ok hx
            cases Result.ok_injective hs3
            cases Result.ok_injective hx
            exact ready2
          · obtain ⟨s3, hs3, hx⟩ := bind_eq_ok hx
            cases Result.ok_injective hs3
            cases Result.ok_injective hx
            exact ready2
        · refine refuses_lift fun y hy => ?_
          rcases s2 with ⟨c1, params1, x1⟩ | ⟨r1, c1⟩
          · exact absurd trivial bad
          · obtain ⟨s3, hs3, hy⟩ := bind_eq_ok hy
            cases Result.ok_injective hs3
            cases Result.ok_injective hy
            exact bad
      · refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used sortRun legal cut =>
          checker_infer_sort_success_control readyC legal sortRun cut) (fun r ready1 => ?_) fun r bad => ?_
        · rcases r with ⟨val | e1, c1⟩
          · refine SuccessPolls.bind (accept₁ := fun _ => True)
              (ready₁ := fun r : check.Checker × U32 => r.1.en.aborted = false) hpre ?_ (fun r ready2 => ?_)
              fun _ h => absurd trivial h
            · rcases levelA with _ | m
              · refine SuccessPolls.lift fun x hx _ => ?_
                cases Result.ok_injective hx
                exact ready1
              · refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre
                  (SuccessPolls.quiet (by reads_within) fun _ _ _ _ _ _ => trivial) (fun r _ => ?_)
                  fun _ h => absurd trivial h
                refine SuccessPolls.lift fun x hx _ => ?_
                cases Result.ok_injective hx
                exact ready1
            · rcases r with ⟨c2, i⟩
              refine SuccessPolls.bind (accept₁ := fun _ => True)
                (ready₁ := fun r : U32 × check.Checker => r.2.en.aborted = false) hpre
                (SuccessPolls.quiet (by reads_within) fun q r rest uRun _ _ => by
                  rw [inductive_unannotated_en uRun]; exact ready2) (fun r ready3 => ?_) fun _ h => absurd trivial h
              refine SuccessPolls.bind (accept₁ := fun _ => True)
                (ready₁ := fun r : U32 × check.Checker => r.2.en.aborted = false) hpre
                (SuccessPolls.ofBody fun q r rest localRun _ _ => by
                  obtain ⟨used, cut⟩ := body_prefix _ _ localRun
                  refine ⟨fun u hu => (checker_local_success_control localRun hu).1, ?_⟩
                  rw [(checker_local_success_control localRun cut).2]
                  exact ready3) (fun r ready4 => ?_) fun _ h => absurd trivial h
              refine SuccessPolls.lift fun x hx _ => ?_
              cases Result.ok_injective hx
              exact ready4
          · refine SuccessPolls.lift fun x hx accepted => ?_
            cases Result.ok_injective hx
            obtain ⟨_, h⟩ := accepted
            cases h
        · rcases r with ⟨r1 | e1, c1⟩
          · exact absurd ⟨r1, rfl⟩ bad
          · refine refuses_lift fun y hy => ?_
            cases Result.ok_injective hy
            rintro ⟨x, hx⟩
            cases hx
    · refine SuccessPolls.bind (accept₁ := (Sum.elim okResult (Sum.elim (fun _ => True) okResult) : TypeFormerNext → Prop))
        (ready₁ := fun s2 => (typeFormerNextChecker s2).en.aborted = false) hpre ?_ (fun s2 ready2 => ?_)
        fun s2 bad => ?_
      · rcases s1 with ⟨c1, params1, level1, b1, x⟩ | ⟨r1, c1⟩
        · refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre
            (SuccessPolls.quiet (by reads_within) fun _ _ _ _ _ _ => trivial) (fun r _ => ?_)
            fun _ h => absurd trivial h
          refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used whnfRun legal cut =>
            checker_whnf_success_control (ck := { c1 with en := { c1.en with t := r.2 } }) ready1 legal whnfRun cut)
            (fun r ready3 => ?_) fun r bad => ?_
          · refine SuccessPolls.lift fun x hx _ => ?_
            rcases r with ⟨r2 | e2, c2⟩
            · obtain ⟨n1, -, hx⟩ := bind_eq_ok hx
              cases Result.ok_injective hx
              exact ready3
            · cases Result.ok_injective hx
              exact ready3
          · refine refuses_lift fun y hy => ?_
            rcases r with ⟨r2 | e2, c2⟩
            · exact absurd ⟨r2, rfl⟩ bad
            · cases Result.ok_injective hy
              rintro ⟨x, hx⟩
              cases hx
        · refine SuccessPolls.lift fun x hx accepted => ?_
          cases Result.ok_injective hx
          exact ready1
      · refine SuccessPolls.bind (accept₁ := (Sum.elim okResult (fun _ => True) : TypeFormerExit → Prop))
          (ready₁ := fun s3 => (typeFormerExitChecker s3).en.aborted = false) hpre
          (SuccessPolls.lift fun x hx _ => ?_) (fun s3 ready3 => ?_) fun s3 bad => ?_
        · rcases s2 with ⟨r1, c1⟩ | ⟨c1, n1, n2, n3, n4, n5, n6, n7⟩ | ⟨r1, c1, v1⟩
          all_goals
            cases Result.ok_injective hx
            exact ready2
        · rcases s3 with ⟨r1, c1, v1⟩ | ⟨c1, n1, n2, n3, n4, n5, n6, n7⟩
          · refine SuccessPolls.lift fun x hx accepted => ?_
            cases Result.ok_injective hx
            exact ready3
          · exact SuccessPolls.call fun q w mid hspec => hspec.2 ready3
        · rcases s3 with ⟨r1, c1, v1⟩ | ⟨c1, n1, n2, n3, n4, n5, n6, n7⟩
          · refine refuses_lift fun y hy => ?_
            cases Result.ok_injective hy
            exact bad
          · exact absurd trivial bad
      · rcases s2 with ⟨r1, c1⟩ | ⟨c1, n1, n2, n3, n4, n5, n6, n7⟩ | ⟨r1, c1, v1⟩
        · refine MBodySpec.lift_bind fun s3 hs3 => ?_
          cases Result.ok_injective hs3
          refine refuses_lift fun y hy => ?_
          cases Result.ok_injective hy
          exact bad
        · exact absurd trivial bad
        · refine MBodySpec.lift_bind fun s3 hs3 => ?_
          cases Result.ok_injective hs3
          refine refuses_lift fun y hy => ?_
          cases Result.ok_injective hy
          exact bad
    · rcases s1 with ⟨c1, params1, level1, b1, x⟩ | ⟨r1, c1⟩
      · exact absurd trivial bad
      · refine MBodySpec.lift_bind fun s2 hs2 => ?_
        cases Result.ok_injective hs2
        refine MBodySpec.lift_bind fun s3 hs3 => ?_
        cases Result.ok_injective hs3
        refine refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        exact bad
  all_goals
    refine SuccessPolls.lift fun x hx _ => ?_
    obtain ⟨i, -, hx⟩ := bind_eq_ok hx
    cases Result.ok_injective hx
    exact readyC

theorem inductive_type_former_telescope_success {own : Option InputId} {ck : check.Checker} {ty : U32} {np : Usize}
    {first : Bool} {params : alloc.vec.Vec U32} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.type_former_telescope ck ty np first params) okResult
      (fun r => r.2.1.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.type_former_telescope.eq_body]
  refine BodySuccess.bind (BodySuccess.checker fun q v ck' rest used whnfRun legal cut =>
    checker_whnf_success_control ready legal whnfRun cut) (fun r ready1 => ?_) fun r bad => ?_
  · rcases r with ⟨val | e, c1⟩
    · refine BodySuccess.bind (accept₁ := typeFormerAccept) (ready₁ := fun w => (typeFormerChecker w).en.aborted = false)
        (fun q w rest run => inductive_type_former_telescope_loop_success ready1 run) (fun s ready2 => ?_)
        fun s bad => ?_
      · refine BodySuccess.lift fun x hx _ => ?_
        rcases s with ⟨n, t, l, c2, v⟩ | ⟨r, c2, v⟩
        all_goals
          cases Result.ok_injective hx
          exact ready2
      · refine BodyRefuses.lift fun y hy => ?_
        rcases s with ⟨n, t, l, c2, v⟩ | ⟨r, c2, v⟩
        · exact absurd trivial bad
        · cases Result.ok_injective hy
          exact bad
    · refine BodySuccess.lift fun x hx accepted => ?_
      cases Result.ok_injective hx
      obtain ⟨_, h⟩ := accepted
      cases h
  · rcases r with ⟨val | e, c1⟩
    · exact absurd ⟨val, rfl⟩ bad
    · refine BodyRefuses.lift fun y hy => ?_
      cases Result.ok_injective hy
      rintro ⟨x, hx⟩
      cases hx

private theorem inductive_check_type_formers_loop_success {own : Option InputId}
    {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind)} {ck : check.Checker}
    {np : Usize} {params : alloc.vec.Vec U32} {result : U32} {levels : alloc.vec.Vec U32}
    {q rest : Cursor pureSignature} {w : TypeFormersResult}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.check_type_formers_loop iter ck np params result levels).eval
      (Twin.Body.Kernel.inductive.check_type_formers_loop iter ck np params result levels).entry q =
        .ok (w, rest)) :
    SuccessPolls own okResult (fun r : TypeFormersResult => r.2.1.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.check_type_formers_loop.eq_body] at run
  let spec (_ : Unit)
      (p : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind) × check.Checker × Usize ×
        alloc.vec.Vec U32 × U32 × alloc.vec.Vec U32)
      (start : Cursor pureSignature) (out : TypeFormersResult) (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.1.en.aborted = false →
        SuccessPolls own okResult (fun r : TypeFormersResult => r.2.1.en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, ck, np, params, result, levels) q w rest run).2 ready
  intro _ ⟨it, c, npA, paramsA, resultA, levelsA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own okResult
    (fun r : TypeFormersResult => r.2.1.en.aborted = false)) _) callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | ⟨idx, i⟩, it1⟩
  · refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used sortRun legal cut =>
      checker_infer_sort_success_control readyC legal sortRun cut) (fun r ready1 => ?_) fun r bad => ?_
    · rcases r with ⟨_ | e1, c1⟩
      · refine SuccessPolls.bind (accept₁ := okResult) (ready₁ := fun r : TypeFormerResult => r.2.1.en.aborted = false)
          hpre (SuccessPolls.ofBody (inductive_type_former_telescope_success ready1)) (fun r ready2 => ?_)
          fun r bad => ?_
        · rcases r with ⟨⟨count, ty, level⟩ | e2, c2, params1⟩
          · refine SuccessPolls.lift_bind fun ls hls => ?_
            refine SuccessPolls.dite (fun hlt => ?_) (fun hlt => ?_)
            · refine SuccessPolls.lift fun y hy accepted => ?_
              obtain ⟨e, -, hy⟩ := bind_eq_ok hy
              cases Result.ok_injective hy
              obtain ⟨_, h⟩ := accepted
              cases h
            · refine SuccessPolls.lift_bind fun i1 hi1 => ?_
              refine SuccessPolls.dite (fun hne => ?_) (fun hne => ?_)
              · refine SuccessPolls.lift fun y hy accepted => ?_
                obtain ⟨e, -, hy⟩ := bind_eq_ok hy
                cases Result.ok_injective hy
                obtain ⟨_, h⟩ := accepted
                cases h
              · refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used sortRun legal cut =>
                  checker_ensure_sort_success_control ready2 legal sortRun cut) (fun r ready3 => ?_)
                  fun r bad => ?_
                · rcases r with ⟨val1 | e3, c3⟩
                  · refine SuccessPolls.dite (fun hidx => ?_) (fun hidx => ?_)
                    · exact SuccessPolls.call fun q w mid hspec => hspec.2 ready3
                    · refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre
                        (SuccessPolls.quiet (by reads_within) fun _ _ _ _ _ _ => trivial) (fun b _ => ?_)
                        fun _ h => absurd trivial h
                      refine SuccessPolls.dite (fun hb => ?_) (fun hb => ?_)
                      · exact SuccessPolls.call fun q w mid hspec => hspec.2 ready3
                      · refine SuccessPolls.lift fun y hy accepted => ?_
                        obtain ⟨e, -, hy⟩ := bind_eq_ok hy
                        cases Result.ok_injective hy
                        obtain ⟨_, h⟩ := accepted
                        cases h
                  · refine SuccessPolls.lift fun y hy accepted => ?_
                    cases Result.ok_injective hy
                    obtain ⟨_, h⟩ := accepted
                    cases h
                · rcases r with ⟨val1 | e3, c3⟩
                  · exact absurd ⟨val1, rfl⟩ bad
                  · refine refuses_lift fun y hy => ?_
                    cases Result.ok_injective hy
                    rintro ⟨x, hx⟩
                    cases hx
          · refine SuccessPolls.lift fun y hy accepted => ?_
            cases Result.ok_injective hy
            obtain ⟨_, h⟩ := accepted
            cases h
        · rcases r with ⟨⟨count, ty, level⟩ | e2, c2, params1⟩
          · exact absurd ⟨_, rfl⟩ bad
          · refine refuses_lift fun y hy => ?_
            cases Result.ok_injective hy
            rintro ⟨x, hx⟩
            cases hx
      · refine SuccessPolls.lift fun y hy accepted => ?_
        cases Result.ok_injective hy
        obtain ⟨_, h⟩ := accepted
        cases h
    · rcases r with ⟨v | e1, c1⟩
      · exact absurd ⟨v, rfl⟩ bad
      · refine refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        rintro ⟨x, hx⟩
        cases hx

theorem inductive_check_type_formers_success {own : Option InputId} {ck : check.Checker}
    {inds : Slice inductive.Ind} {np : Usize} {params : alloc.vec.Vec U32} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.check_type_formers ck inds np params) okResult
      (fun r => r.2.1.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.check_type_formers.eq_body]
  refine BodySuccess.lift_bind fun it _ => ?_
  refine BodySuccess.lift_bind fun en _ => ?_
  exact fun q w rest run => inductive_check_type_formers_loop_success ready run

private theorem inductive_check_ctor_param_domains_loop_success {own : Option InputId}
    {params : Slice U32} {iter : core.slice.iter.Iter inductive.Ctor}
    {ck : check.Checker} {np : Usize} {q rest : Cursor pureSignature}
    {w : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.check_ctor_param_domains_loop params iter ck np).eval
      (Twin.Body.Kernel.inductive.check_ctor_param_domains_loop params iter ck np).entry q = .ok (w, rest)) :
    SuccessPolls own okResult (fun r : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker =>
      r.2.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.check_ctor_param_domains_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice U32 × core.slice.iter.Iter inductive.Ctor × check.Checker × Usize)
      (start : Cursor pureSignature) (out : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.2.1.en.aborted = false →
        SuccessPolls own okResult (fun r : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker =>
          r.2.en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (params, iter, ck, np) q w rest run).2 ready
  intro _ ⟨ps, it, c, npA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own okResult
    (fun r : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker => r.2.en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | ctor, it1⟩
  · refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used telRun legal cut =>
      checker_telescope_param_domains_success_control readyC legal telRun cut) (fun r ready1 => ?_)
      fun r bad => ?_
    · rcases r with ⟨_ | e, c1⟩
      · exact SuccessPolls.call fun q w mid hspec => hspec.2 ready1
      · refine SuccessPolls.lift fun y hy accepted => ?_
        cases Result.ok_injective hy
        obtain ⟨_, h⟩ := accepted
        cases h
    · rcases r with ⟨v | e, c1⟩
      · exact absurd ⟨v, rfl⟩ bad
      · refine refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        rintro ⟨x, hx⟩
        cases hx

theorem inductive_check_ctor_param_domains_success {own : Option InputId} {ck : check.Checker}
    {ctors : Slice inductive.Ctor} {params : Slice U32} {np : Usize} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.check_ctor_param_domains ck ctors params np) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.check_ctor_param_domains.eq_body]
  refine BodySuccess.lift_bind fun it _ => ?_
  exact fun q w rest run => inductive_check_ctor_param_domains_loop_success ready run

theorem inductive_check_formers_and_domains_success {own : Option InputId} {ck : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {np : Usize} {params : alloc.vec.Vec U32}
    (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.check_formers_and_domains ck inds ctors np params) okResult
      (fun r => r.2.1.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.check_formers_and_domains.eq_body]
  refine BodySuccess.bind (inductive_check_type_formers_success ready) (fun r ready1 => ?_) fun r bad => ?_
  · rcases r with ⟨_ | e, c1, params1⟩
    · refine BodySuccess.bind (inductive_check_ctor_param_domains_success ready1) (fun r ready2 => ?_)
        fun r bad => ?_
      · refine BodySuccess.lift fun y hy _ => ?_
        rcases r with ⟨_ | e2, c2⟩
        all_goals
          cases Result.ok_injective hy
          exact ready2
      · refine BodyRefuses.lift fun y hy => ?_
        rcases r with ⟨v | e2, c2⟩
        · exact absurd ⟨v, rfl⟩ bad
        · cases Result.ok_injective hy
          rintro ⟨x, hx⟩
          cases hx
    · refine BodySuccess.lift fun y hy accepted => ?_
      cases Result.ok_injective hy
      obtain ⟨_, h⟩ := accepted
      cases h
  · rcases r with ⟨v | e, c1, params1⟩
    · exact absurd ⟨v, rfl⟩ bad
    · refine BodyRefuses.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact bad

/-- The first section of `generate_inner` is accepted when `check_formers_and_domains` returns `Ok`: the checker
starts ready from a quiet start, and the section's polls answered `false`. -/
theorem check_formers_and_domains_section_success {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {st : nbe.Store} {ps : alloc.vec.Vec U32} {unsafe_ : Bool}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {np : Usize} {params : alloc.vec.Vec U32}
    (nameMap : NameMapFlatOK ev) :
    BodySuccess own ((Twin.Body.Kernel.check.Checker.with_safety t ev ctx st ps unsafe_).bind fun ck =>
        Twin.Body.Kernel.inductive.check_formers_and_domains ck inds ctors np params)
      okResult (fun r => r.2.1.en.aborted = false) := by
  refine BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun ck : check.Checker => ck.en.aborted = false)
    (fun q ck rest run legal _ => ⟨allFalsePolls_of_quiet (by reads_within) run, ?_⟩)
    (fun ck ready => inductive_check_formers_and_domains_success ready) fun _ h => absurd trivial h
  obtain ⟨used, -, legalUsed, exact⟩ := eval_to_consumed _ legal run
  exact (checker_with_safety_sim (fun _ => nameMap) legalUsed exact).choose_spec.2.2.1.1

/-- An accepted first section of `generate_inner` is the source section at a source token, and leaves a ready
checker. -/
theorem check_formers_and_domains_section_accepted {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {st : nbe.Store} {ps : alloc.vec.Vec U32} {unsafe_ : Bool}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {np : Usize} {params : alloc.vec.Vec U32}
    {q rest : Cursor pureSignature}
    {w : core.result.Result (U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker ×
      alloc.vec.Vec U32}
    (terms : TermsFlatWF t) (levelMap : Layered.Nbe.LevelMapFlatOK t.u) (names : ArenaWF ev.names)
    (decls : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK ev) (storeLevels : ArenaWF st.u.levels)
    (storeMap : Layered.Nbe.LevelMapFlatOK st.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : let stage := (Twin.Body.Kernel.check.Checker.with_safety t ev ctx st ps unsafe_).bind fun ck =>
        Twin.Body.Kernel.inductive.check_formers_and_domains ck inds ctors np params
      stage.eval stage.entry q = .ok (w, rest))
    (accepted : okResult w) :
    ∃ b, (Aeneas.Std.bind (check.Checker.with_safety t ev ctx st ps unsafe_) fun ck =>
        inductive.check_formers_and_domains ck inds ctors np params) = .ok b ∧
      (∃ tok, b = TokMap.tmap tok w ∧ EvalTransferWF w.2.1.en) ∧ w.2.1.en.aborted = false :=
  FalsePollSim.accepted
    (check_formers_and_domains_section_sim terms levelMap names decls nameMap storeLevels storeMap q w rest run)
    (check_formers_and_domains_section_success nameMap q w rest run) legal accepted

/-- The arguments of `check_ctor_loop` after the formers. -/
private abbrev CtorLoopRest := check.Checker × inductive.Ctor × U32 × inductive.Fields × Usize × Bool × alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize)) × alloc.vec.Vec U32 × U32 × Usize × Usize × alloc.vec.Vec U32 × core.slice.iter.Iter U32 × inductive.Ind × Slice scope_backend.PackedNode × Slice (Array U32 2#usize) × Slice env.DeclMeta × env.Environment × synthetic.Context × Slice scope_backend.PackedNode × Slice (Array U32 2#usize) × Slice env.DeclMeta × env.Environment × synthetic.Context

/-- The arguments of `check_ctor_loop`. -/
private abbrev CtorLoopArgs := Slice inductive.Ind × CtorLoopRest

/-- The result of `check_ctor_loop`. -/
private abbrev CtorLoopOut :=
  Sum (core.result.Result (Bool × alloc.vec.Vec (Option (U32 × Usize))) (error_ast.Error error.Diagnostic) ×
    check.Checker) (Bool × check.Checker)

private def ctorLoopChecker : CtorLoopOut → check.Checker := Sum.elim Prod.snd Prod.snd

/-- The value `check_ctor_loop` binds before deciding whether to continue. -/
private abbrev CtorLoopStep :=
  Sum (core.result.Result (Bool × alloc.vec.Vec (Option (U32 × Usize))) (error_ast.Error error.Diagnostic))
    (Sum CtorLoopRest (Bool × check.Checker))

private def ctorLoopStepChecker (ck : check.Checker) : CtorLoopStep → check.Checker :=
  Sum.elim (fun _ => ck) (Sum.elim (fun t => t.1) Prod.snd)

/-- The source `check_ctor_loop` at the source token. -/
private noncomputable def ctorLoopSrc (tok₀ : limits.CancelToken) : CtorLoopArgs → Result CtorLoopOut
  | ⟨inds, ck, c, result, fields, np, reflexive, recursive_fields, opened, shapes, values, ty, count, idx, indices, iter, i, s, s1, s2, e, c1, s3, s4, s5, e1, c2⟩ => inductive.check_ctor_loop inds (withTokenChecker tok₀ ck) c result fields np reflexive recursive_fields opened shapes values ty count idx indices iter i s s1 s2 e c1 s3 s4 s5 e1 c2

private theorem inductive_check_ctor_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {inds : Slice inductive.Ind}
    {ck : check.Checker}
    {c : inductive.Ctor}
    {result : U32}
    {fields : inductive.Fields}
    {np : Usize}
    {reflexive : Bool}
    {recursive_fields : alloc.vec.Vec U32}
    {opened : alloc.vec.Vec U32}
    {shapes : alloc.vec.Vec (Option (U32 × Usize))}
    {values : alloc.vec.Vec U32}
    {ty : U32}
    {count : Usize}
    {idx : Usize}
    {indices : alloc.vec.Vec U32}
    {iter : core.slice.iter.Iter U32}
    {i : inductive.Ind}
    {s : Slice scope_backend.PackedNode}
    {s1 : Slice (Array U32 2#usize)}
    {s2 : Slice env.DeclMeta}
    {e : env.Environment}
    {c1 : synthetic.Context}
    {s3 : Slice scope_backend.PackedNode}
    {s4 : Slice (Array U32 2#usize)}
    {s5 : Slice env.DeclMeta}
    {e1 : env.Environment}
    {c2 : synthetic.Context}
    {q rest : Cursor pureSignature} {w : CtorLoopOut}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.check_ctor_loop inds ck c result fields np reflexive recursive_fields opened shapes values ty count idx indices iter i s s1 s2 e c1 s3 s4 s5 e1 c2).eval
      (Twin.Body.Kernel.inductive.check_ctor_loop inds ck c result fields np reflexive recursive_fields opened shapes values ty count idx indices iter i s s1 s2 e c1 s3 s4 s5 e1 c2).entry q = .ok (w, rest)) :
    FalsePollSim own (ctorLoopSrc tok₀ (inds, ck, c, result, fields, np, reflexive, recursive_fields, opened, shapes, values, ty, count, idx, indices, iter, i, s, s1, s2, e, c1, s3, s4, s5, e1, c2)) (TokRel tok₀ ck ctorLoopChecker) q w rest := by
  rw [Twin.Body.Kernel.inductive.check_ctor_loop.eq_body] at run
  let spec (_ : Unit) (p : CtorLoopArgs) (start : Cursor pureSignature) (out : CtorLoopOut)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.1.en →
        FalsePollSim own (ctorLoopSrc tok₀ p) (TokRel tok₀ p.2.1 ctorLoopChecker) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (inds, ck, c, result, fields, np, reflexive, recursive_fields, opened, shapes, values, ty, count, idx, indices, iter, i, s, s1, s2, e, c1, s3, s4, s5, e1, c2) q w rest run).2 hwf
  intro _ ⟨inds, ck, c, result, fields, np, reflexive, recursive_fields, opened, shapes, values, ty, count, idx, indices, iter, i, s, s1, s2, e, c1, s3, s4, s5, e1, c2⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.check_ctor_loop inds (withTokenChecker tok₀ ck) c result fields np reflexive recursive_fields opened shapes values ty count idx indices iter i s s1 s2 e c1 s3 s4 s5 e1 c2)
    (TokRel tok₀ ck ctorLoopChecker)) _) callCore hcalls start value finish run
  rw [inductive.check_ctor_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  obtain ⟨o, iter1⟩ := x
  refine FalsePollSim.bind (R := TokRel tok₀ ck (ctorLoopStepChecker ck)) hpre ?_ fun s6 s6' hs6 => ?_
  · rcases o with _ | index
    · refine FalsePollSim.lift fun x hx => ?_
      refine ⟨TokMap.tmap tok₀ x, ?_⟩
      obtain ⟨i1, hi1, hx⟩ := bind_eq_ok hx
      rw [hi1, bind_ok]
      obtain ⟨s7, hs7, hx⟩ := bind_eq_ok hx
      by_cases h1 : (i1.d.name != c.induct) = true
      · rw [ite_eq_left h1] at hs7 ⊢
        cases Result.ok_injective hs7
        obtain ⟨e2, he2, hx⟩ := bind_eq_ok hx
        cases Result.ok_injective hx
        exact ⟨by rw [bind_ok, he2, bind_ok]; rfl, rfl, CheckerStepPost.refl hwfC⟩
      · rw [ite_eq_right h1] at hs7 ⊢
        obtain ⟨s8, hs8, hs7⟩ := bind_eq_ok hs7
        by_cases h2 : count < np
        · rw [ite_eq_left h2] at hs8 ⊢
          cases Result.ok_injective hs8
          cases Result.ok_injective hs7
          obtain ⟨e2, he2, hx⟩ := bind_eq_ok hx
          cases Result.ok_injective hx
          exact ⟨by simp only [bind_ok, he2]; rfl, rfl, CheckerStepPost.refl hwfC⟩
        · rw [ite_eq_right h2] at hs8 ⊢
          obtain ⟨i2, hi2, hs8⟩ := bind_eq_ok hs8
          obtain ⟨s9, hs9, hs8⟩ := bind_eq_ok hs8
          rw [hi2, bind_ok]
          by_cases h3 : (i2 != c.fields) = true
          · rw [ite_eq_left h3] at hs9 ⊢
            cases Result.ok_injective hs9
            cases Result.ok_injective hs8
            cases Result.ok_injective hs7
            obtain ⟨e2, he2, hx⟩ := bind_eq_ok hx
            cases Result.ok_injective hx
            exact ⟨by simp only [bind_ok, he2]; rfl, rfl, CheckerStepPost.refl hwfC⟩
          · rw [ite_eq_right h3] at hs9 ⊢
            obtain ⟨i3, hi3, hs9⟩ := bind_eq_ok hs9
            obtain ⟨o1, ho1, hs9⟩ := bind_eq_ok hs9
            obtain ⟨b, hb, hs9⟩ := bind_eq_ok hs9
            obtain rfl : i3 = i1 := Result.ok_injective (hi3.symm.trans hi1)
            simp only [bind_ok] at ho1 ⊢
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at hs9
              cases Result.ok_injective hs9
              cases Result.ok_injective hs8
              cases Result.ok_injective hs7
              cases Result.ok_injective hx
              exact ⟨by simp only [ho1, hb, bind_ok, Bool.false_eq_true, ↓reduceIte]; rfl, rfl,
                CheckerStepPost.refl hwfC⟩
            · simp only [↓reduceIte] at hs9
              cases Result.ok_injective hs9
              cases Result.ok_injective hs8
              cases Result.ok_injective hs7
              obtain ⟨e2, he2, hx⟩ := bind_eq_ok hx
              cases Result.ok_injective hx
              exact ⟨by simp only [ho1, hb, bind_ok, ↓reduceIte, he2]; rfl, rfl, CheckerStepPost.refl hwfC⟩
    · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.ofBody fun q r rest indRun legal _ =>
        ⟨r, inductive_independent_flat_src hwfC.storeWF legal indRun, rfl⟩) fun r r' hr => ?_
      subst hr
      refine FalsePollSim.bind (R := Eq) hpre ?_ fun r1 r1' hr1 => ?_
      · rcases r with u | err
        · exact FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩
        · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.ofBody fun q m rest closRun legal _ =>
            ⟨m, inductive.check_ctor.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticString.call_once_src
              hwfC.namesWF.base legal closRun, rfl⟩) fun m m' hm => ?_
          subst hm
          exact FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩
      · subst hr1
        refine FalsePollSim.lift fun x hx => ?_
        rcases r1 with u | e2
        · cases Result.ok_injective hx
          exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
        · obtain ⟨e3, he3, hx⟩ := bind_eq_ok hx
          cases Result.ok_injective hx
          exact ⟨_, bind_ok_of he3 rfl, rfl, CheckerStepPost.refl hwfC⟩
  · obtain ⟨rfl, post⟩ := hs6
    rcases s6 with r | ⟨c3, c4, i1, f, i2, b, v, v1, v2, v3, i3, i4, i5, v4, i6, i7, s8, s9, s10, e2, c5, s11, s12,
      s13, e3, c6⟩ | p
    · refine FalsePollSim.lift fun x hx => ?_
      cases Result.ok_injective hx
      exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
    · refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 post.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post hw.2⟩
    · refine FalsePollSim.lift fun x hx => ?_
      cases Result.ok_injective hx
      exact ⟨_, rfl, rfl, post⟩

theorem inductive_check_ctor_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {c : inductive.Ctor} {inds : Slice inductive.Ind} {params levels names : Slice U32}
    {result : U32} {fields : inductive.Fields} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.check_ctor ck c inds params levels result names fields)
      (inductive.check_ctor (withTokenChecker tok₀ ck) c inds params levels result names fields)
      (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.check_ctor.eq_body]
  unfold inductive.check_ctor
  refine BodySim.lift_bind fun i hi => ?_
  rw [hi, bind_ok]
  refine BodySim.bind (R := TokRel tok₀ ck Prod.snd) (BodySim.checker (fun q r rest sortRun legal hfalse =>
    checker_infer_sort_false_poll_sim_gen tok₀ hwf legal hfalse sortRun) fun _ => rfl) fun r r' hr => ?_
  obtain ⟨rfl, post1⟩ := hr
  rcases r with ⟨_ | e1, c1⟩
  · refine BodySim.bind (R := TokRel tok₀ c1 fun r => r.2.1) (fun q r rest telRun legal hfalse => ?_)
      fun r r' hr => ?_
    · obtain ⟨src, wf, frame, mode⟩ := checker_telescope_check_ctor_false_poll_sim_gen tok₀ post1.1 legal hfalse telRun
      exact ⟨_, src, rfl, wf, frame, mode⟩
    · obtain ⟨rfl, post2⟩ := hr
      have post12 := CheckerStepPost.trans post1 post2
      rcases r with ⟨⟨values, ty⟩ | e2, c2, cl1, cl2, cl3, cl4⟩
      · refine BodySim.bind (R := fun r r' => r' = (r.1, withTokenChecker tok₀ r.2) ∧ r.2 = c2)
          (fun q r rest appRun legal _ => ?_) fun r r' hr => ?_
        · obtain ⟨src, same⟩ := inductive_ind_app_flat_src tok₀ post12.1 legal appRun
          exact ⟨_, src, rfl, same⟩
        · obtain ⟨rfl, same⟩ := hr
          rcases r with ⟨_ | ⟨idx, indices⟩, c3⟩
          · dsimp only at same
            subst same
            refine BodySim.bind (R := fun a a' => a = a' ∧ a = c3.en.env.names)
              (BodySim.lift fun a ha => ⟨a, ha, rfl, (Result.ok_injective ha).symm⟩) fun a a' ha => ?_
            obtain ⟨rfl, rfl⟩ := ha
            refine BodySim.bind (R := Eq) (BodySim.lift fun i1 hi1 => ⟨i1, hi1, rfl⟩) fun i1 i1' hi1 => ?_
            subst hi1
            refine BodySim.bind (R := Eq) (fun q args rest ixRun legal _ =>
              ⟨args, Leap.Host.Accessors.arena_index_transfer .ArcStr post12.1.namesWF.base legal ixRun, rfl⟩) fun args args' hargs => ?_
            · subst hargs
              refine BodySim.lift fun x hx => ?_
              obtain ⟨a1, ha1, hx⟩ := bind_eq_ok hx
              obtain ⟨a2, ha2, hx⟩ := bind_eq_ok hx
              obtain ⟨s, hs, hx⟩ := bind_eq_ok hx
              obtain ⟨s1, hs1, hx⟩ := bind_eq_ok hx
              obtain ⟨e, he, hx⟩ := bind_eq_ok hx
              cases Result.ok_injective hx
              exact ⟨_, by rw [ha1, bind_ok, ha2, bind_ok, hs, bind_ok, hs1, bind_ok, he, bind_ok]; rfl, rfl, post12⟩
          · dsimp only at same
            subst same
            refine BodySim.bind (R := Eq) (BodySim.lift fun iter hiter => ⟨iter, hiter, rfl⟩)
              fun iter iter' hiter => ?_
            subst hiter
            rcases cl1 with ⟨_, _, _, opened, _, _, _, _, _, _, _, _⟩
            rcases cl2 with ⟨_, _, _, _, _, _, _, _, recursive_fields, _, _, _⟩
            rcases cl3 with ⟨_, _, _, _, _, _, _, _, _, _, reflexive, _⟩
            rcases cl4 with ⟨_, _, _, _, _, _, _, _, _, _, _, shapes⟩
            refine BodySim.bind (R := TokRel tok₀ c3 ctorLoopChecker) (fun q w rest loopRun =>
              inductive_check_ctor_loop_false_poll_sim tok₀ post12.1 loopRun) fun w w' hw => ?_
            obtain ⟨rfl, post3⟩ := hw
            refine BodySim.lift fun x hx => ?_
            rcases w with ⟨r, c4⟩ | ⟨b, c4⟩
            all_goals
              cases Result.ok_injective hx
              exact ⟨_, rfl, rfl, CheckerStepPost.trans post12 post3⟩
      · refine BodySim.lift fun x hx => ?_
        cases Result.ok_injective hx
        exact ⟨_, rfl, rfl, post12⟩
  · refine BodySim.lift fun x hx => ?_
    cases Result.ok_injective hx
    exact ⟨_, rfl, rfl, post1⟩

private theorem inductive_check_ctors_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {inds : Slice inductive.Ind} {params levels names : Slice U32} {iter : core.slice.iter.Iter inductive.Ctor}
    {ck : check.Checker} {result : U32} {fields : inductive.Fields} {reflexive : Bool}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))}
    {q rest : Cursor pureSignature}
    {w : core.result.Result (Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
      (error_ast.Error error.Diagnostic) × check.Checker}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.check_ctors_loop inds params levels names iter ck result fields reflexive
      shapes).eval (Twin.Body.Kernel.inductive.check_ctors_loop inds params levels names iter ck result fields
        reflexive shapes).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.check_ctors_loop inds params levels names iter (withTokenChecker tok₀ ck) result fields
      reflexive shapes) (TokRel tok₀ ck Prod.snd) q w rest := by
  rw [Twin.Body.Kernel.inductive.check_ctors_loop.eq_body] at run
  let spec (_ : Unit)
      (p : Slice inductive.Ind × Slice U32 × Slice U32 × Slice U32 × core.slice.iter.Iter inductive.Ctor ×
        check.Checker × U32 × inductive.Fields × Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
      (start : Cursor pureSignature)
      (out : core.result.Result (Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
        (error_ast.Error error.Diagnostic) × check.Checker) (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.2.2.2.2.1.en →
        FalsePollSim own (inductive.check_ctors_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
          (withTokenChecker tok₀ p.2.2.2.2.2.1) p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2) (TokRel tok₀ p.2.2.2.2.2.1 Prod.snd) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (inds, params, levels, names, iter, ck, result, fields, reflexive,
    shapes) q w rest run).2 hwf
  intro _ ⟨indsA, paramsA, levelsA, namesA, it, c, resultA, fieldsA, reflexiveA, shapesA⟩ callCore hcalls start value
    finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.check_ctors_loop indsA paramsA levelsA namesA it
    (withTokenChecker tok₀ c) resultA fieldsA reflexiveA shapesA) (TokRel tok₀ c Prod.snd)) _) callCore hcalls start
    value finish run
  rw [inductive.check_ctors_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | ctor, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
      (FalsePollSim.ofBody (inductive_check_ctor_false_poll_sim tok₀ hwfC)) fun r r' hr => ?_
    obtain ⟨rfl, post⟩ := hr
    rcases r with ⟨⟨r1, sh⟩ | err, c1⟩
    · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun b b' hb => ?_
      subst hb
      refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun v v' hv => ?_
      subst hv
      refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 post.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post hw.2⟩
    · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.ofBody fun q e rest oRun legal _ =>
        ⟨e, Leap.Host.Transfer.inductive.constructor_field_origins_src post.1.storeWF.packed.base
          post.1.storeWF.extra.base legal oRun, rfl⟩) fun e e' he => ?_
      subst he
      refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post⟩

theorem inductive_check_ctors_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {ctors : Slice inductive.Ctor} {inds : Slice inductive.Ind} {params levels names : Slice U32}
    {result : U32} {fields : inductive.Fields} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.check_ctors ck ctors inds params levels result names fields)
      (inductive.check_ctors (withTokenChecker tok₀ ck) ctors inds params levels result names fields)
      (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.check_ctors.eq_body]
  unfold inductive.check_ctors
  refine BodySim.lift_bind fun it hit => ?_
  rw [hit, bind_ok]
  exact fun q w rest run => inductive_check_ctors_loop_false_poll_sim tok₀ hwf run

/-- `check_ctor_loop` is accepted with an `Ok` result or a decision to continue. -/
private def ctorLoopAccept : CtorLoopOut → Prop := Sum.elim okResult (fun _ => True)

/-- `check_ctor_loop` reads no cancellation poll and returns the checker it was given, so an accepted run consumed only
`false` polls and stays ready. -/
private theorem inductive_check_ctor_loop_success {own : Option InputId}
    {inds : Slice inductive.Ind}
    {ck : check.Checker}
    {c : inductive.Ctor}
    {result : U32}
    {fields : inductive.Fields}
    {np : Usize}
    {reflexive : Bool}
    {recursive_fields : alloc.vec.Vec U32}
    {opened : alloc.vec.Vec U32}
    {shapes : alloc.vec.Vec (Option (U32 × Usize))}
    {values : alloc.vec.Vec U32}
    {ty : U32}
    {count : Usize}
    {idx : Usize}
    {indices : alloc.vec.Vec U32}
    {iter : core.slice.iter.Iter U32}
    {i : inductive.Ind}
    {s : Slice scope_backend.PackedNode}
    {s1 : Slice (Array U32 2#usize)}
    {s2 : Slice env.DeclMeta}
    {e : env.Environment}
    {c1 : synthetic.Context}
    {s3 : Slice scope_backend.PackedNode}
    {s4 : Slice (Array U32 2#usize)}
    {s5 : Slice env.DeclMeta}
    {e1 : env.Environment}
    {c2 : synthetic.Context}
    {q rest : Cursor pureSignature} {w : CtorLoopOut}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.check_ctor_loop inds ck c result fields np reflexive recursive_fields opened shapes values ty count idx indices iter i s s1 s2 e c1 s3 s4 s5 e1 c2).eval
      (Twin.Body.Kernel.inductive.check_ctor_loop inds ck c result fields np reflexive recursive_fields opened shapes values ty count idx indices iter i s s1 s2 e c1 s3 s4 s5 e1 c2).entry q = .ok (w, rest)) :
    SuccessPolls own ctorLoopAccept (fun w => (ctorLoopChecker w).en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.check_ctor_loop.eq_body] at run
  let spec (_ : Unit) (p : CtorLoopArgs) (start : Cursor pureSignature) (out : CtorLoopOut)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.1.en.aborted = false →
        SuccessPolls own ctorLoopAccept (fun w => (ctorLoopChecker w).en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (inds, ck, c, result, fields, np, reflexive, recursive_fields, opened, shapes, values, ty, count, idx, indices, iter, i, s, s1, s2, e, c1, s3, s4, s5, e1, c2) q w rest run).2 ready
  intro _ ⟨inds, ck, c, result, fields, np, reflexive, recursive_fields, opened, shapes, values, ty, count, idx, indices, iter, i, s, s1, s2, e, c1, s3, s4, s5, e1, c2⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own ctorLoopAccept
    (fun w => (ctorLoopChecker w).en.aborted = false)) _) callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  obtain ⟨o, iter1⟩ := x
  refine SuccessPolls.bind (accept₁ := fun _ => True)
    (ready₁ := fun s6 : CtorLoopStep => (ctorLoopStepChecker ck s6).en.aborted = false) hpre ?_
    (fun s6 ready6 => ?_) fun _ h => absurd trivial h
  · rcases o with _ | index
    · refine SuccessPolls.lift fun x hx _ => ?_
      obtain ⟨i1, -, hx⟩ := bind_eq_ok hx
      obtain ⟨s7, hs7, hx⟩ := bind_eq_ok hx
      by_cases h1 : (i1.d.name != c.induct) = true
      · rw [ite_eq_left h1] at hs7
        cases Result.ok_injective hs7
        obtain ⟨e2, -, hx⟩ := bind_eq_ok hx
        cases Result.ok_injective hx
        exact readyC
      · rw [ite_eq_right h1] at hs7
        obtain ⟨s8, hs8, hs7⟩ := bind_eq_ok hs7
        by_cases h2 : count < np
        · rw [ite_eq_left h2] at hs8
          cases Result.ok_injective hs8
          cases Result.ok_injective hs7
          obtain ⟨e2, -, hx⟩ := bind_eq_ok hx
          cases Result.ok_injective hx
          exact readyC
        · rw [ite_eq_right h2] at hs8
          obtain ⟨i2, -, hs8⟩ := bind_eq_ok hs8
          obtain ⟨s9, hs9, hs8⟩ := bind_eq_ok hs8
          by_cases h3 : (i2 != c.fields) = true
          · rw [ite_eq_left h3] at hs9
            cases Result.ok_injective hs9
            cases Result.ok_injective hs8
            cases Result.ok_injective hs7
            obtain ⟨e2, -, hx⟩ := bind_eq_ok hx
            cases Result.ok_injective hx
            exact readyC
          · rw [ite_eq_right h3] at hs9
            obtain ⟨i3, -, hs9⟩ := bind_eq_ok hs9
            obtain ⟨o1, -, hs9⟩ := bind_eq_ok hs9
            obtain ⟨b, -, hs9⟩ := bind_eq_ok hs9
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at hs9
              cases Result.ok_injective hs9
              cases Result.ok_injective hs8
              cases Result.ok_injective hs7
              cases Result.ok_injective hx
              exact readyC
            · simp only [↓reduceIte] at hs9
              cases Result.ok_injective hs9
              cases Result.ok_injective hs8
              cases Result.ok_injective hs7
              obtain ⟨e2, -, hx⟩ := bind_eq_ok hx
              cases Result.ok_injective hx
              exact readyC
    · refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre
        (SuccessPolls.quiet (by reads_within) fun _ _ _ _ _ _ => trivial) (fun r _ => ?_)
        fun _ h => absurd trivial h
      refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre ?_ (fun r1 _ => ?_)
        fun _ h => absurd trivial h
      · rcases r with u | err
        · exact SuccessPolls.lift fun _ _ _ => trivial
        · refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre
            (SuccessPolls.quiet (by reads_within) fun _ _ _ _ _ _ => trivial) (fun _ _ => ?_)
            fun _ h => absurd trivial h
          exact SuccessPolls.lift fun _ _ _ => trivial
      · refine SuccessPolls.lift fun x hx _ => ?_
        rcases r1 with u | e2
        · cases Result.ok_injective hx
          exact readyC
        · obtain ⟨e3, -, hx⟩ := bind_eq_ok hx
          cases Result.ok_injective hx
          exact readyC
  · rcases s6 with r | ⟨c3, c4, i1, f, i2, b, v, v1, v2, v3, i3, i4, i5, v4, i6, i7, s8, s9, s10, e2, c5, s11, s12,
      s13, e3, c6⟩ | p
    · refine SuccessPolls.lift fun x hx _ => ?_
      cases Result.ok_injective hx
      exact ready6
    · exact SuccessPolls.call fun q w mid hspec => hspec.2 ready6
    · refine SuccessPolls.lift fun x hx _ => ?_
      cases Result.ok_injective hx
      exact ready6

theorem inductive_check_ctor_success {own : Option InputId} {ck : check.Checker} {c : inductive.Ctor}
    {inds : Slice inductive.Ind} {params levels names : Slice U32} {result : U32} {fields : inductive.Fields}
    (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.check_ctor ck c inds params levels result names fields) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.check_ctor.eq_body]
  refine BodySuccess.lift_bind fun i _ => ?_
  refine BodySuccess.bind (BodySuccess.checker fun q v ck' rest used sortRun legal cut =>
    checker_infer_sort_success_control ready legal sortRun cut) (fun r ready1 => ?_) fun r bad => ?_
  · rcases r with ⟨_ | e1, c1⟩
    · refine BodySuccess.bind (accept₁ := fun r => ∃ v, r.1 = .Ok v) (ready₁ := fun r => r.2.1.en.aborted = false)
        (fun q r rest telRun legal accepted => ?_) (fun r ready2 => ?_) fun r bad => ?_
      · rcases r with ⟨r1, c2, cl1, cl2, cl3, cl4⟩
        obtain ⟨⟨vals, body⟩, hv⟩ := accepted
        cases hv
        obtain ⟨used, cut⟩ := body_prefix _ _ telRun
        exact ⟨fun u hu => (checker_telescope_check_ctor_success_control ready1 legal telRun hu).1,
          (checker_telescope_check_ctor_success_control ready1 legal telRun cut).2⟩
      · rcases r with ⟨⟨values, ty⟩ | e2, c2, cl1, cl2, cl3, cl4⟩
        · refine BodySuccess.bind (accept₁ := fun _ => True)
            (ready₁ := fun r : Option (Usize × alloc.vec.Vec U32) × check.Checker => r.2.en.aborted = false)
            (fun q r rest appRun _ _ => ⟨allFalsePolls_of_quiet (by reads_within) appRun,
              (congrArg (fun c : check.Checker => c.en.aborted = false) (ctor_ind_app_same appRun)).mpr ready2⟩)
            (fun r ready3 => ?_) fun _ h => absurd trivial h
          rcases r with ⟨_ | ⟨idx, indices⟩, c3⟩
          · refine BodySuccess.lift_bind fun a _ => ?_
            refine BodySuccess.lift_bind fun i1 _ => ?_
            refine BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True)
              (fun q a rest ixRun _ _ => ⟨allFalsePolls_of_quiet (by reads_within) ixRun, trivial⟩) (fun _ _ => ?_)
              fun _ h => absurd trivial h
            refine BodySuccess.lift fun x hx accepted => ?_
            iterate 5 obtain ⟨_, -, hx⟩ := bind_eq_ok hx
            cases Result.ok_injective hx
            obtain ⟨_, h⟩ := accepted
            cases h
          · refine BodySuccess.lift_bind fun iter _ => ?_
            rcases cl1 with ⟨_, _, _, opened, _, _, _, _, _, _, _, _⟩
            rcases cl2 with ⟨_, _, _, _, _, _, _, _, recursive_fields, _, _, _⟩
            rcases cl3 with ⟨_, _, _, _, _, _, _, _, _, _, reflexive, _⟩
            rcases cl4 with ⟨_, _, _, _, _, _, _, _, _, _, _, shapes⟩
            refine BodySuccess.bind (accept₁ := ctorLoopAccept)
              (ready₁ := fun w => (ctorLoopChecker w).en.aborted = false)
              (fun q w rest loopRun => inductive_check_ctor_loop_success ready3 loopRun) (fun w ready4 => ?_)
              fun w bad => ?_
            · refine BodySuccess.lift fun x hx _ => ?_
              rcases w with ⟨r, c4⟩ | ⟨b, c4⟩
              all_goals
                cases Result.ok_injective hx
                exact ready4
            · refine BodyRefuses.lift fun y hy => ?_
              rcases w with ⟨r, c4⟩ | ⟨b, c4⟩
              · cases Result.ok_injective hy
                exact bad
              · exact absurd trivial bad
        · refine BodySuccess.lift fun x hx accepted => ?_
          cases Result.ok_injective hx
          obtain ⟨_, h⟩ := accepted
          cases h
      · rcases r with ⟨r1 | e2, c2, cl1, cl2, cl3, cl4⟩
        · exact absurd ⟨r1, rfl⟩ bad
        · refine BodyRefuses.lift fun y hy => ?_
          cases Result.ok_injective hy
          rintro ⟨x, hx⟩
          cases hx
    · refine BodySuccess.lift fun x hx accepted => ?_
      cases Result.ok_injective hx
      obtain ⟨_, h⟩ := accepted
      cases h
  · rcases r with ⟨v | e1, c1⟩
    · exact absurd ⟨v, rfl⟩ bad
    · refine BodyRefuses.lift fun y hy => ?_
      cases Result.ok_injective hy
      rintro ⟨x, hx⟩
      cases hx

private theorem inductive_check_ctors_loop_success {own : Option InputId}
    {inds : Slice inductive.Ind} {params levels names : Slice U32} {iter : core.slice.iter.Iter inductive.Ctor}
    {ck : check.Checker} {result : U32} {fields : inductive.Fields} {reflexive : Bool}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))}
    {q rest : Cursor pureSignature}
    {w : core.result.Result (Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
      (error_ast.Error error.Diagnostic) × check.Checker}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.check_ctors_loop inds params levels names iter ck result fields reflexive
      shapes).eval (Twin.Body.Kernel.inductive.check_ctors_loop inds params levels names iter ck result fields
        reflexive shapes).entry q = .ok (w, rest)) :
    SuccessPolls own okResult (fun r : core.result.Result (Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
      (error_ast.Error error.Diagnostic) × check.Checker => r.2.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.check_ctors_loop.eq_body] at run
  let spec (_ : Unit)
      (p : Slice inductive.Ind × Slice U32 × Slice U32 × Slice U32 × core.slice.iter.Iter inductive.Ctor ×
        check.Checker × U32 × inductive.Fields × Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
      (start : Cursor pureSignature)
      (out : core.result.Result (Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
        (error_ast.Error error.Diagnostic) × check.Checker) (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.2.2.2.2.1.en.aborted = false →
        SuccessPolls own okResult (fun r : core.result.Result (Bool × alloc.vec.Vec (alloc.vec.Vec (Option
          (U32 × Usize)))) (error_ast.Error error.Diagnostic) × check.Checker => r.2.en.aborted = false)
          start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (inds, params, levels, names, iter, ck, result, fields, reflexive,
    shapes) q w rest run).2 ready
  intro _ ⟨indsA, paramsA, levelsA, namesA, it, c, resultA, fieldsA, reflexiveA, shapesA⟩ callCore hcalls start value
    finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own okResult (fun r : core.result.Result (Bool × alloc.vec.Vec
    (alloc.vec.Vec (Option (U32 × Usize)))) (error_ast.Error error.Diagnostic) × check.Checker =>
      r.2.en.aborted = false)) _) callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | ctor, it1⟩
  · refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.bind hpre (SuccessPolls.ofBody (inductive_check_ctor_success readyC)) (fun r ready1 => ?_)
      fun r bad => ?_
    · rcases r with ⟨⟨r1, sh⟩ | err, c1⟩
      · refine SuccessPolls.lift_bind fun _ _ => ?_
        refine SuccessPolls.lift_bind fun _ _ => ?_
        exact SuccessPolls.call fun q w mid hspec => hspec.2 ready1
      · refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre
          (SuccessPolls.quiet (by reads_within) fun _ _ _ _ _ _ => trivial) (fun _ _ => ?_) fun _ h => absurd trivial h
        refine SuccessPolls.lift fun y hy accepted => ?_
        cases Result.ok_injective hy
        obtain ⟨_, h⟩ := accepted
        cases h
    · rcases r with ⟨v | err, c1⟩
      · exact absurd ⟨v, rfl⟩ bad
      · refine refuses_bind fun _ => refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        rintro ⟨x, hx⟩
        cases hx

theorem inductive_check_ctors_success {own : Option InputId} {ck : check.Checker} {ctors : Slice inductive.Ctor}
    {inds : Slice inductive.Ind} {params levels names : Slice U32} {result : U32} {fields : inductive.Fields}
    (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.check_ctors ck ctors inds params levels result names fields) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.check_ctors.eq_body]
  refine BodySuccess.lift_bind fun it _ => ?_
  exact fun q w rest run => inductive_check_ctors_loop_success ready run

/-! ### Third section: `eliminates_only_into_prop` -/

theorem inductive_ctor_fields_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {c : inductive.Ctor} {params : Slice U32} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.ctor_fields ck c params)
      (inductive.ctor_fields (withTokenChecker tok₀ ck) c params) (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.ctor_fields.eq_body]
  unfold inductive.ctor_fields
  refine BodySim.bind (R := TokRel tok₀ ck Prod.snd) (BodySim.checker (fun q r rest telRun legal _ =>
    checker_telescope_ctor_fields_params_false_poll_sim_gen tok₀ hwf legal telRun) fun _ => rfl)
    fun r r' hr => ?_
  obtain ⟨rfl, post⟩ := hr
  rcases r with ⟨⟨ps, ty⟩ | e, c1⟩
  · refine BodySim.ite (fun hlt => ?_) (fun hlt => ?_)
    · refine BodySim.lift fun x hx => ?_
      obtain ⟨e, he, hx⟩ := bind_eq_ok hx
      cases Result.ok_injective hx
      exact ⟨_, bind_ok_of he rfl, rfl, post⟩
    · intro q w rest telRun legal hfalse
      obtain ⟨src, wf, frame, mode⟩ := checker_telescope_ctor_fields_false_poll_sim_gen tok₀ post.1 legal hfalse telRun
      exact ⟨_, src, rfl, CheckerStepPost.trans post ⟨wf, frame, mode⟩⟩
  · refine BodySim.lift fun x hx => ?_
    cases Result.ok_injective hx
    exact ⟨_, rfl, rfl, post⟩

/-- The result of one step of `has_unfixed_data_field_loop`. -/
private abbrev UnfixedOut :=
  Sum (check.Checker × Bool) (core.result.Result Bool (error_ast.Error error.Diagnostic) × check.Checker)

private def unfixedChecker : UnfixedOut → check.Checker := Sum.elim Prod.fst Prod.snd

private theorem inductive_has_unfixed_data_field_loop_false_poll_sim {own : Option InputId}
    (tok₀ : limits.CancelToken) {iter : alloc.vec.into_iter.IntoIter U32} {ck : check.Checker}
    {ra : small_args.Arguments} {found : Bool} {q rest : Cursor pureSignature} {w : UnfixedOut}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.has_unfixed_data_field_loop iter ck ra found).eval
      (Twin.Body.Kernel.inductive.has_unfixed_data_field_loop iter ck ra found).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.has_unfixed_data_field_loop iter (withTokenChecker tok₀ ck) ra found)
      (TokRel tok₀ ck unfixedChecker) q w rest := by
  rw [Twin.Body.Kernel.inductive.has_unfixed_data_field_loop.eq_body] at run
  let spec (_ : Unit) (p : alloc.vec.into_iter.IntoIter U32 × check.Checker × small_args.Arguments × Bool)
      (start : Cursor pureSignature) (out : UnfixedOut) (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.1.en →
        FalsePollSim own (inductive.has_unfixed_data_field_loop p.1 (withTokenChecker tok₀ p.2.1) p.2.2.1 p.2.2.2)
          (TokRel tok₀ p.2.1 unfixedChecker) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, ck, ra, found) q w rest run).2 hwf
  intro _ ⟨it, c, raA, foundA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.has_unfixed_data_field_loop it (withTokenChecker tok₀ c)
    raA foundA) (TokRel tok₀ c unfixedChecker)) _) callCore hcalls start value finish run
  rw [inductive.has_unfixed_data_field_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | f, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.ofBody fun q ft rest aRun legal _ =>
      ⟨ft, (checker_annotation_tok tok₀ c f).trans (check.Checker.annotation_src hwfC.storeWF.packed.base
        hwfC.storeWF.extra.base legal aRun), rfl⟩) fun ft ft' hft => ?_
    subst hft
    refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
      (FalsePollSim.checker (fun q r rest propRun legal hfalse =>
        checker_is_prop_false_poll_sim_gen tok₀ hwfC legal hfalse propRun) fun _ => rfl) fun r r' hr => ?_
    obtain ⟨rfl, post⟩ := hr
    rcases r with ⟨val | e, c1⟩
    · refine FalsePollSim.ite (fun hval => ?_) (fun hval => ?_)
      · refine FalsePollSim.call fun q w mid hspec => ?_
        exact (hspec.2 post.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post hw.2⟩
      · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun sl sl' hsl => ?_
        subst hsl
        refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun b b' hb => ?_
        subst hb
        refine FalsePollSim.ite (fun hb => ?_) (fun hb => ?_)
        all_goals
          refine FalsePollSim.call fun q w mid hspec => ?_
          exact (hspec.2 post.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post hw.2⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post⟩

theorem inductive_has_unfixed_data_field_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {c : inductive.Ctor} {params : Slice U32} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.has_unfixed_data_field ck c params)
      (inductive.has_unfixed_data_field (withTokenChecker tok₀ ck) c params) (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.has_unfixed_data_field.eq_body]
  unfold inductive.has_unfixed_data_field
  refine BodySim.bind (R := TokRel tok₀ ck Prod.snd) (inductive_ctor_fields_false_poll_sim tok₀ hwf)
    fun r r' hr => ?_
  obtain ⟨rfl, post⟩ := hr
  rcases r with ⟨⟨fields, ret⟩ | e, c1⟩
  · refine BodySim.bind (R := Eq) (fun q r rest spRun legal _ =>
      ⟨r, term.Terms.spine_src post.1.storeWF.packed.base post.1.storeWF.extra.base legal spRun, rfl⟩)
      fun r r' hr => ?_
    subst hr
    refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun it it' hit => ?_
    subst hit
    refine BodySim.bind (R := TokRel tok₀ c1 unfixedChecker) (fun q w rest loopRun =>
      inductive_has_unfixed_data_field_loop_false_poll_sim tok₀ post.1 loopRun) fun s s' hs => ?_
    obtain ⟨rfl, post2⟩ := hs
    refine BodySim.lift fun x hx => ?_
    rcases s with ⟨c2, found⟩ | ⟨r, c2⟩
    all_goals
      cases Result.ok_injective hx
      exact ⟨_, rfl, rfl, CheckerStepPost.trans post post2⟩
  · refine BodySim.lift fun x hx => ?_
    cases Result.ok_injective hx
    exact ⟨_, rfl, rfl, post⟩

theorem inductive_eliminates_only_into_prop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {params : Slice U32}
    {result : U32} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.eliminates_only_into_prop ck inds ctors params result)
      (inductive.eliminates_only_into_prop (withTokenChecker tok₀ ck) inds ctors params result)
      (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.eliminates_only_into_prop.eq_body]
  unfold inductive.eliminates_only_into_prop
  refine BodySim.bind (R := Eq) (fun q b rest posRun legal _ =>
    ⟨b, term.Terms.positive_src hwf.termLevelsWF legal posRun, rfl⟩) fun b b' hb => ?_
  subst hb
  refine BodySim.ite (fun h1 => ?_) (fun h1 => ?_)
  · refine BodySim.ite (fun h2 => ?_) (fun h2 => ?_)
    · refine BodySim.ite (fun h3 => ?_) (fun h3 => ?_)
      · refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun c c' hc => ?_
        subst hc
        exact inductive_has_unfixed_data_field_false_poll_sim tok₀ hwf
      · exact BodySim.lift fun x hx => ⟨_, rfl, by cases Result.ok_injective hx; rfl, by
          cases Result.ok_injective hx; exact CheckerStepPost.refl hwf⟩
    · exact BodySim.lift fun x hx => ⟨_, rfl, by cases Result.ok_injective hx; rfl, by
        cases Result.ok_injective hx; exact CheckerStepPost.refl hwf⟩
  · exact BodySim.lift fun x hx => ⟨_, rfl, by cases Result.ok_injective hx; rfl, by
      cases Result.ok_injective hx; exact CheckerStepPost.refl hwf⟩

/-! ### Success of the third section -/

theorem inductive_ctor_fields_success {own : Option InputId} {ck : check.Checker} {c : inductive.Ctor}
    {params : Slice U32} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.ctor_fields ck c params) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.ctor_fields.eq_body]
  refine BodySuccess.bind (BodySuccess.checker fun q v ck' rest used telRun _ cut =>
    checker_telescope_ctor_fields_params_success_control ready telRun cut) (fun r ready1 => ?_) fun r bad => ?_
  · rcases r with ⟨⟨ps, ty⟩ | e, c1⟩
    · refine BodySuccess.dite (fun hlt => ?_) (fun hlt => ?_)
      · refine BodySuccess.lift fun x hx accepted => ?_
        obtain ⟨_, _, hx⟩ := bind_eq_ok hx
        cases Result.ok_injective hx
        obtain ⟨_, h⟩ := accepted
        cases h
      · exact BodySuccess.checker fun q v ck' rest used telRun legal cut =>
          checker_telescope_ctor_fields_success_control ready1 legal telRun cut
    · refine BodySuccess.lift fun x hx accepted => ?_
      cases Result.ok_injective hx
      obtain ⟨_, h⟩ := accepted
      cases h
  · rcases r with ⟨v | e, c1⟩
    · exact absurd ⟨v, rfl⟩ bad
    · refine BodyRefuses.lift fun y hy => ?_
      cases Result.ok_injective hy
      rintro ⟨x, hx⟩
      cases hx

private def unfixedAccept : UnfixedOut → Prop := Sum.elim (fun _ => True) okResult

/-- An accepted run of `has_unfixed_data_field_loop` polls only inside `is_prop` and keeps the checker ready. -/
private theorem inductive_has_unfixed_data_field_loop_success {own : Option InputId}
    {iter : alloc.vec.into_iter.IntoIter U32} {ck : check.Checker} {ra : small_args.Arguments} {found : Bool}
    {q rest : Cursor pureSignature} {w : UnfixedOut}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.has_unfixed_data_field_loop iter ck ra found).eval
      (Twin.Body.Kernel.inductive.has_unfixed_data_field_loop iter ck ra found).entry q = .ok (w, rest)) :
    SuccessPolls own unfixedAccept (fun w => (unfixedChecker w).en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.has_unfixed_data_field_loop.eq_body] at run
  let spec (_ : Unit) (p : alloc.vec.into_iter.IntoIter U32 × check.Checker × small_args.Arguments × Bool)
      (start : Cursor pureSignature) (out : UnfixedOut) (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.1.en.aborted = false →
        SuccessPolls own unfixedAccept (fun w => (unfixedChecker w).en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, ck, ra, found) q w rest run).2 ready
  intro _ ⟨it, c, raA, foundA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own unfixedAccept (fun w => (unfixedChecker w).en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | f, it1⟩
  · refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre
      (SuccessPolls.quiet (by reads_within) fun _ _ _ _ _ _ => trivial) (fun ft _ => ?_) fun _ h => absurd trivial h
    refine SuccessPolls.bind hpre
      (SuccessPolls.ofBody (BodySuccess.checker fun q v ck' rest used propRun legal cut =>
        checker_is_prop_success_control readyC legal propRun cut)) (fun r ready1 => ?_) fun r bad => ?_
    · rcases r with ⟨val | e, c1⟩
      · refine SuccessPolls.dite (fun hval => ?_) (fun hval => ?_)
        · exact SuccessPolls.call fun q w mid hspec => hspec.2 ready1
        · refine SuccessPolls.lift_bind fun _ _ => ?_
          refine SuccessPolls.lift_bind fun _ _ => ?_
          refine SuccessPolls.dite (fun _ => ?_) (fun _ => ?_)
          all_goals exact SuccessPolls.call fun q w mid hspec => hspec.2 ready1
      · refine SuccessPolls.lift fun y hy accepted => ?_
        cases Result.ok_injective hy
        obtain ⟨_, h⟩ := accepted
        cases h
    · rcases r with ⟨v | e, c1⟩
      · exact absurd ⟨v, rfl⟩ bad
      · refine refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        rintro ⟨x, hx⟩
        cases hx

theorem inductive_has_unfixed_data_field_success {own : Option InputId} {ck : check.Checker} {c : inductive.Ctor}
    {params : Slice U32} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.has_unfixed_data_field ck c params) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.has_unfixed_data_field.eq_body]
  refine BodySuccess.bind (inductive_ctor_fields_success ready) (fun r ready1 => ?_) fun r bad => ?_
  · rcases r with ⟨⟨fields, ret⟩ | e, c1⟩
    · refine BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True)
        (fun q r rest spRun _ _ => ⟨allFalsePolls_of_quiet (by reads_within) spRun, trivial⟩) (fun _ _ => ?_)
        fun _ h => absurd trivial h
      refine BodySuccess.lift_bind fun it _ => ?_
      refine BodySuccess.bind (accept₁ := unfixedAccept) (ready₁ := fun w => (unfixedChecker w).en.aborted = false)
        (fun q w rest loopRun => inductive_has_unfixed_data_field_loop_success ready1 loopRun) (fun s ready2 => ?_)
        fun s bad => ?_
      · refine BodySuccess.lift fun x hx _ => ?_
        rcases s with ⟨c2, found⟩ | ⟨r, c2⟩
        all_goals
          cases Result.ok_injective hx
          exact ready2
      · refine BodyRefuses.lift fun y hy => ?_
        rcases s with ⟨c2, found⟩ | ⟨r, c2⟩
        · exact absurd trivial bad
        · cases Result.ok_injective hy
          exact bad
    · refine BodySuccess.lift fun x hx accepted => ?_
      cases Result.ok_injective hx
      obtain ⟨_, h⟩ := accepted
      cases h
  · rcases r with ⟨v | e, c1⟩
    · exact absurd ⟨v, rfl⟩ bad
    · refine BodyRefuses.lift fun y hy => ?_
      cases Result.ok_injective hy
      rintro ⟨x, hx⟩
      cases hx

theorem inductive_eliminates_only_into_prop_success {own : Option InputId} {ck : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {params : Slice U32} {result : U32}
    (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.eliminates_only_into_prop ck inds ctors params result) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.eliminates_only_into_prop.eq_body]
  refine BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True)
    (fun q b rest posRun _ _ => ⟨allFalsePolls_of_quiet (by reads_within) posRun, trivial⟩) (fun b _ => ?_)
    fun _ h => absurd trivial h
  refine BodySuccess.dite (fun h1 => ?_) (fun h1 => ?_)
  · refine BodySuccess.dite (fun h2 => ?_) (fun h2 => ?_)
    · refine BodySuccess.dite (fun h3 => ?_) (fun h3 => ?_)
      · refine BodySuccess.lift_bind fun c _ => ?_
        exact inductive_has_unfixed_data_field_success ready
      · exact BodySuccess.lift fun x hx _ => by cases Result.ok_injective hx; exact ready
    · exact BodySuccess.lift fun x hx _ => by cases Result.ok_injective hx; exact ready
  · exact BodySuccess.lift fun x hx _ => by cases Result.ok_injective hx; exact ready

/-! ### Fourth section: `recursor_declarations` -/

/-- A `term.Terms` step from `ck`'s terms whose result keeps the checker step facts. -/
def CheckerTermsRel {α : Type} (ck : check.Checker) (r r' : α × term.Terms) : Prop :=
  r = r' ∧ CheckerStepPost ck { ck with en := { ck.en with t := r.2 } }

theorem CheckerStepPost.withTerms {c : check.Checker} {t' : term.Terms} (hwf : EvalTransferWF c.en)
    (ht : TermsFlatWF t') (hu : t'.u = c.en.t.u) (hp : TermsPrefix c.en.t t') :
    CheckerStepPost c { c with en := { c.en with t := t' } } :=
  ⟨EvalTransferWF.withTerms hwf ht hu, ⟨rfl, rfl, hp⟩, fun h => h⟩

private theorem CheckerStepPost.trans_t {a c : check.Checker} {t₁ t₂ : term.Terms}
    (h₁ : CheckerStepPost a { c with en := { c.en with t := t₁ } })
    (h₂ : CheckerStepPost { c with en := { c.en with t := t₁ } }
      { { c with en := { c.en with t := t₁ } } with en := { { c with en := { c.en with t := t₁ } }.en with t := t₂ } }) :
    CheckerStepPost a { c with en := { c.en with t := t₂ } } :=
  h₁.trans h₂

private theorem terms_apps_from {own : Option InputId} {ck : check.Checker} {t : term.Terms} {f : U32}
    {args : Slice U32} {q rest : Cursor pureSignature} {r : U32 × term.Terms}
    (post : CheckerStepPost ck { ck with en := { ck.en with t := t } })
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.apps t f args).eval
      (Twin.Body.Kernel.term.Terms.apps t f args).entry q = .ok (r, rest)) :
    ∃ b, t.apps f args = .ok b ∧ CheckerTermsRel ck r b := by
  let ⟨src, wf, u, pre⟩ := terms_apps_flat_src (TermsFlatWF.of_evalTransferWF post.1) legal run
  exact ⟨r, src, rfl, CheckerStepPost.trans_t post (CheckerStepPost.withTerms post.1 wf u pre)⟩

private theorem terms_app_from {own : Option InputId} {ck : check.Checker} {t : term.Terms} {f a : U32}
    {q rest : Cursor pureSignature} {r : U32 × term.Terms}
    (post : CheckerStepPost ck { ck with en := { ck.en with t := t } })
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.app t f a).eval
      (Twin.Body.Kernel.term.Terms.app t f a).entry q = .ok (r, rest)) :
    ∃ b, t.app f a = .ok b ∧ CheckerTermsRel ck r b := by
  rw [Twin.Body.Kernel.term.Terms.app.eq_body] at run
  obtain ⟨src, wf, u, pre⟩ := term_node_flat_src (TermsFlatWF.of_evalTransferWF post.1) legal run
  exact ⟨r, src, rfl, CheckerStepPost.trans_t post (CheckerStepPost.withTerms post.1 wf u pre)⟩

private theorem terms_subst_rel {own : Option InputId} {ck : check.Checker} {e v : U32}
    {q rest : Cursor pureSignature} {r : U32 × term.Terms} (hwf : EvalTransferWF ck.en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.subst ck.en.t e v).eval
      (Twin.Body.Kernel.term.Terms.subst ck.en.t e v).entry q = .ok (r, rest)) :
    ∃ b, ck.en.t.subst e v = .ok b ∧ CheckerTermsRel ck r b :=
  let ⟨src, wf, u, pre⟩ := terms_subst_flat_src (TermsFlatWF.of_evalTransferWF hwf) legal run
  ⟨r, src, rfl, CheckerStepPost.withTerms hwf wf u pre⟩

private theorem terms_apps_rel {own : Option InputId} {ck : check.Checker} {f : U32} {args : Slice U32}
    {q rest : Cursor pureSignature} {r : U32 × term.Terms} (hwf : EvalTransferWF ck.en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.apps ck.en.t f args).eval
      (Twin.Body.Kernel.term.Terms.apps ck.en.t f args).entry q = .ok (r, rest)) :
    ∃ b, ck.en.t.apps f args = .ok b ∧ CheckerTermsRel ck r b :=
  let ⟨src, wf, u, pre⟩ := terms_apps_flat_src (TermsFlatWF.of_evalTransferWF hwf) legal run
  ⟨r, src, rfl, CheckerStepPost.withTerms hwf wf u pre⟩

private theorem terms_app_rel {own : Option InputId} {ck : check.Checker} {f a : U32}
    {q rest : Cursor pureSignature} {r : U32 × term.Terms} (hwf : EvalTransferWF ck.en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.app ck.en.t f a).eval
      (Twin.Body.Kernel.term.Terms.app ck.en.t f a).entry q = .ok (r, rest)) :
    ∃ b, ck.en.t.app f a = .ok b ∧ CheckerTermsRel ck r b := by
  rw [Twin.Body.Kernel.term.Terms.app.eq_body] at run
  obtain ⟨src, wf, u, pre⟩ := term_node_flat_src (TermsFlatWF.of_evalTransferWF hwf) legal run
  exact ⟨r, src, rfl, CheckerStepPost.withTerms hwf wf u pre⟩

private theorem terms_constant_rel {own : Option InputId} {ck : check.Checker} {nm : U32} {us : Slice U32}
    {q rest : Cursor pureSignature} {r : U32 × term.Terms} (hwf : EvalTransferWF ck.en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.constant ck.en.t nm us).eval
      (Twin.Body.Kernel.term.Terms.constant ck.en.t nm us).entry q = .ok (r, rest)) :
    ∃ b, ck.en.t.constant nm us = .ok b ∧ CheckerTermsRel ck r b :=
  let ⟨src, wf, u, pre⟩ := term_constant_flat_src (TermsFlatWF.of_evalTransferWF hwf) legal run
  ⟨r, src, rfl, CheckerStepPost.withTerms hwf wf u pre⟩

private theorem terms_node_rel {own : Option InputId} {ck : check.Checker} {node : expr_ast.Node}
    {q rest : Cursor pureSignature} {r : U32 × term.Terms} (hwf : EvalTransferWF ck.en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.node ck.en.t node).eval
      (Twin.Body.Kernel.term.Terms.node ck.en.t node).entry q = .ok (r, rest)) :
    ∃ b, ck.en.t.node node = .ok b ∧ CheckerTermsRel ck r b :=
  let ⟨src, wf, u, pre⟩ := term_node_flat_src (TermsFlatWF.of_evalTransferWF hwf) legal run
  ⟨r, src, rfl, CheckerStepPost.withTerms hwf wf u pre⟩

/-- `inductive.unannotated` keeps the checker's engine, so it simulates at the source token. -/
theorem inductive_unannotated_rel {own : Option InputId} (tok₀ : limits.CancelToken) {ck : check.Checker} {ty : U32}
    {q rest : Cursor pureSignature} {r : U32 × check.Checker} (hwf : EvalTransferWF ck.en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.unannotated ck ty).eval (Twin.Body.Kernel.inductive.unannotated ck ty).entry q =
      .ok (r, rest)) :
    ∃ b, inductive.unannotated (withTokenChecker tok₀ ck) ty = .ok b ∧ TokRel tok₀ ck Prod.snd r b := by
  obtain ⟨src, same⟩ := inductive_unannotated_flat_src hwf legal run
  exact ⟨_, (inductive_unannotated_tok tok₀ ck r.2 ty r.1 src).1, rfl,
    CheckerStepPost.of_en_eq same (CheckerStepPost.refl (same ▸ hwf))⟩

private theorem inductive_instantiate_pis_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {iter : core.slice.iter.Iter U32} {ck : check.Checker} {ty : U32} {q rest : Cursor pureSignature}
    {w : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.instantiate_pis_loop iter ck ty).eval
      (Twin.Body.Kernel.inductive.instantiate_pis_loop iter ck ty).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.instantiate_pis_loop iter (withTokenChecker tok₀ ck) ty) (TokRel tok₀ ck Prod.snd)
      q w rest := by
  rw [Twin.Body.Kernel.inductive.instantiate_pis_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter U32 × check.Checker × U32) (start : Cursor pureSignature)
      (out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.1.en →
        FalsePollSim own (inductive.instantiate_pis_loop p.1 (withTokenChecker tok₀ p.2.1) p.2.2)
          (TokRel tok₀ p.2.1 Prod.snd) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, ck, ty) q w rest run).2 hwf
  intro _ ⟨it, c, tyA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.instantiate_pis_loop it (withTokenChecker tok₀ c) tyA)
    (TokRel tok₀ c Prod.snd)) _) callCore hcalls start value finish run
  rw [inductive.instantiate_pis_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | p, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
      (FalsePollSim.checker (fun q r rest piRun legal hfalse =>
        checker_pi_false_poll_sim_gen tok₀ hwfC legal hfalse piRun) fun _ => rfl) fun r r' hr => ?_
    obtain ⟨rfl, post⟩ := hr
    rcases r with ⟨⟨_, _, b⟩ | e, c1⟩
    · refine FalsePollSim.bind (R := CheckerTermsRel c1) hpre (FalsePollSim.ofBody fun q r rest sRun legal _ =>
        terms_subst_rel post.1 legal sRun) fun r r' hr => ?_
      obtain ⟨rfl, postS⟩ := hr
      have post2 := CheckerStepPost.trans post postS
      refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 post2.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post2 hw.2⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post⟩

theorem inductive_instantiate_pis_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {ty : U32} {values : Slice U32} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.instantiate_pis ck ty values)
      (inductive.instantiate_pis (withTokenChecker tok₀ ck) ty values) (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.instantiate_pis.eq_body]
  unfold inductive.instantiate_pis
  refine BodySim.lift_bind fun it hit => ?_
  rw [hit, bind_ok]
  exact fun q w rest run => inductive_instantiate_pis_loop_false_poll_sim tok₀ hwf run

private theorem inductive_binder_locals_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {iter : core.ops.range.Range Usize} {ck : check.Checker} {ty : U32} {locals : alloc.vec.Vec U32}
    {q rest : Cursor pureSignature}
    {w : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.binder_locals_loop iter ck ty locals).eval
      (Twin.Body.Kernel.inductive.binder_locals_loop iter ck ty locals).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.binder_locals_loop iter (withTokenChecker tok₀ ck) ty locals)
      (TokRel tok₀ ck Prod.snd) q w rest := by
  rw [Twin.Body.Kernel.inductive.binder_locals_loop.eq_body] at run
  let spec (_ : Unit) (p : core.ops.range.Range Usize × check.Checker × U32 × alloc.vec.Vec U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.1.en →
        FalsePollSim own (inductive.binder_locals_loop p.1 (withTokenChecker tok₀ p.2.1) p.2.2.1 p.2.2.2)
          (TokRel tok₀ p.2.1 Prod.snd) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, ck, ty, locals) q w rest run).2 hwf
  intro _ ⟨it, c, tyA, ls⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.binder_locals_loop it (withTokenChecker tok₀ c) tyA ls)
    (TokRel tok₀ c Prod.snd)) _) callCore hcalls start value finish run
  rw [inductive.binder_locals_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | _, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
      (FalsePollSim.checker (fun q r rest piRun legal hfalse =>
        checker_pi_false_poll_sim_gen tok₀ hwfC legal hfalse piRun) fun _ => rfl) fun r r' hr => ?_
    obtain ⟨rfl, post⟩ := hr
    rcases r with ⟨⟨binder, a, b⟩ | e, c1⟩
    · refine FalsePollSim.bind (R := TokRel tok₀ c1 Prod.snd) hpre (FalsePollSim.ofBody fun q r rest uRun legal _ =>
        inductive_unannotated_rel tok₀ post.1 legal uRun) fun r r' hr => ?_
      obtain ⟨rfl, post1⟩ := hr
      have post12 := CheckerStepPost.trans post post1
      rcases r with ⟨a1, c2⟩
      refine FalsePollSim.bind (R := TokRel tok₀ c2 Prod.snd) hpre
        (FalsePollSim.checker (fun q r rest clRun legal hfalse =>
          checker_checked_local_false_poll_sim_gen tok₀ post12.1 legal hfalse clRun) fun _ => rfl) fun r r' hr => ?_
      obtain ⟨rfl, post2⟩ := hr
      have post3 := CheckerStepPost.trans post12 post2
      rcases r with ⟨val1 | e1, c3⟩
      · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun ls1 ls1' hls => ?_
        subst hls
        refine FalsePollSim.bind (R := CheckerTermsRel c3) hpre (FalsePollSim.ofBody fun q r rest sRun legal _ =>
          terms_subst_rel post3.1 legal sRun) fun r r' hr => ?_
        obtain ⟨rfl, postS⟩ := hr
        have post4 := CheckerStepPost.trans post3 postS
        refine FalsePollSim.call fun q w mid hspec => ?_
        exact (hspec.2 post4.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post4 hw.2⟩
      · refine FalsePollSim.lift fun y hy => ?_
        cases Result.ok_injective hy
        exact ⟨_, rfl, rfl, post3⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post⟩

theorem inductive_binder_locals_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {ty : U32} {n : Usize} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.binder_locals ck ty n)
      (inductive.binder_locals (withTokenChecker tok₀ ck) ty n) (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.binder_locals.eq_body]
  exact fun q w rest run => inductive_binder_locals_loop_false_poll_sim tok₀ hwf run

/-- The result of one step of `index_locals_loop`. -/
private abbrev IndexStep :=
  Sum (core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker)
    (check.Checker × U32 × alloc.vec.Vec U32 × env.Environment × synthetic.Context)

private def indexStepChecker : IndexStep → check.Checker := Sum.elim Prod.snd Prod.fst

private theorem inductive_index_locals_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {ty : U32} {indices : alloc.vec.Vec U32} {ev : env.Environment} {cx : synthetic.Context}
    {q rest : Cursor pureSignature}
    {w : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.index_locals_loop ck ty indices ev cx).eval
      (Twin.Body.Kernel.inductive.index_locals_loop ck ty indices ev cx).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.index_locals_loop (withTokenChecker tok₀ ck) ty indices ev cx)
      (TokRel tok₀ ck Prod.snd) q w rest := by
  rw [Twin.Body.Kernel.inductive.index_locals_loop.eq_body] at run
  let spec (_ : Unit) (p : check.Checker × U32 × alloc.vec.Vec U32 × env.Environment × synthetic.Context)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.1.en →
        FalsePollSim own (inductive.index_locals_loop (withTokenChecker tok₀ p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
          (TokRel tok₀ p.1 Prod.snd) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (ck, ty, indices, ev, cx) q w rest run).2 hwf
  intro _ ⟨c, tyA, is, evA, cxA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.index_locals_loop (withTokenChecker tok₀ c) tyA is evA cxA)
    (TokRel tok₀ c Prod.snd)) _) callCore hcalls start value finish run
  rw [inductive.index_locals_loop.eq_def]
  refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
    (FalsePollSim.checker (fun q r rest wRun legal hfalse =>
      checker_whnf_false_poll_sim_gen tok₀ hwfC legal hfalse wRun) fun _ => rfl) fun r r' hr => ?_
  obtain ⟨rfl, post⟩ := hr
  rcases r with ⟨res, c1⟩
  refine FalsePollSim.bind (R := TokRel tok₀ c indexStepChecker) hpre ?_ fun s s' hs => ?_
  · cases res with
    | Ok val =>
      refine FalsePollSim.bind (R := fun x x' => x' = x ∧ x = c1.en.t.scope) hpre
        (FalsePollSim.lift fun x hx => ⟨x, hx, rfl, (Result.ok_injective hx).symm⟩) fun sc sc' hsc => ?_
      obtain ⟨rfl, rfl⟩ := hsc
      refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.ofBody fun q nv rest vRun legal _ =>
        ⟨nv, scope_backend.Storage.view_node_src post.1.storeWF.packed post.1.storeWF.extra legal vRun, rfl⟩)
        fun nv nv' hnv => ?_
      subst hnv
      cases nv with
      | Pi a b =>
        refine FalsePollSim.bind (R := TokRel tok₀ c1 Prod.snd) hpre (FalsePollSim.ofBody fun q r rest uRun legal _ =>
          inductive_unannotated_rel tok₀ post.1 legal uRun) fun r r' hr => ?_
        obtain ⟨rfl, post1⟩ := hr
        have post12 := CheckerStepPost.trans post post1
        rcases r with ⟨a1, c2⟩
        refine FalsePollSim.bind (R := TokRel tok₀ c2 Prod.snd) hpre
          (FalsePollSim.checker (fun q r rest clRun legal hfalse =>
            checker_checked_local_false_poll_sim_gen tok₀ post12.1 legal hfalse clRun) fun _ => rfl) fun r r' hr => ?_
        obtain ⟨rfl, post2⟩ := hr
        have post3 := CheckerStepPost.trans post12 post2
        rcases r with ⟨val1 | e1, c3⟩
        · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun is1 is1' his => ?_
          subst his
          refine FalsePollSim.bind (R := CheckerTermsRel c3) hpre (FalsePollSim.ofBody fun q r rest sRun legal _ =>
            terms_subst_rel post3.1 legal sRun) fun r r' hr => ?_
          obtain ⟨rfl, postS⟩ := hr
          refine FalsePollSim.lift fun y hy => ?_
          cases Result.ok_injective hy
          exact ⟨_, rfl, rfl, CheckerStepPost.trans post3 postS⟩
        · refine FalsePollSim.lift fun y hy => ?_
          cases Result.ok_injective hy
          exact ⟨_, rfl, rfl, post3⟩
      | _ =>
        refine FalsePollSim.lift fun y hy => ?_
        cases Result.ok_injective hy
        exact ⟨_, rfl, rfl, post⟩
    | Err e1 =>
      refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post⟩
  · obtain ⟨rfl, post2⟩ := hs
    rcases s with p | ⟨c2, i, v, e1, c3⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post2⟩
    · refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 post2.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post2 hw.2⟩

theorem inductive_index_locals_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {ty : U32} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.index_locals ck ty)
      (inductive.index_locals (withTokenChecker tok₀ ck) ty) (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.index_locals.eq_body]
  exact fun q w rest run => inductive_index_locals_loop_false_poll_sim tok₀ hwf run

theorem inductive_motive_info_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {i : inductive.Ind} {params levels : Slice U32} {elim : U32} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.motive_info ck i params levels elim)
      (inductive.motive_info (withTokenChecker tok₀ ck) i params levels elim) (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.motive_info.eq_body]
  unfold inductive.motive_info
  refine BodySim.bind (R := TokRel tok₀ ck Prod.snd) (inductive_instantiate_pis_false_poll_sim tok₀ hwf)
    fun r r' hr => ?_
  obtain ⟨rfl, post⟩ := hr
  rcases r with ⟨val | e, c1⟩
  · refine BodySim.bind (R := TokRel tok₀ c1 Prod.snd) (inductive_index_locals_false_poll_sim tok₀ post.1)
      fun r r' hr => ?_
    obtain ⟨rfl, post1⟩ := hr
    have post12 := CheckerStepPost.trans post post1
    rcases r with ⟨val1 | e1, c2⟩
    · refine BodySim.ite (fun hne => ?_) (fun hne => ?_)
      · refine BodySim.lift fun x hx => ?_
        obtain ⟨e2, he2, hx⟩ := bind_eq_ok hx
        cases Result.ok_injective hx
        exact ⟨_, bind_ok_of he2 rfl, rfl, post12⟩
      · refine BodySim.bind (R := CheckerTermsRel c2) (fun q r rest cRun legal _ =>
          terms_constant_rel post12.1 legal cRun) fun r r' hr => ?_
        obtain ⟨rfl, step1⟩ := hr
        have postT1 := CheckerStepPost.trans post12 step1
        rcases r with ⟨cf, t⟩
        refine BodySim.bind (R := CheckerTermsRel { c2 with en := { c2.en with t := t } })
          (fun q r rest aRun legal _ => terms_apps_rel postT1.1 legal aRun) fun r r' hr => ?_
        obtain ⟨rfl, step2⟩ := hr
        have postT2 := CheckerStepPost.trans postT1 step2
        rcases r with ⟨it, t1⟩
        refine BodySim.bind (R := CheckerTermsRel { c2 with en := { c2.en with t := t1 } })
          (fun q r rest aRun legal _ => terms_apps_rel postT2.1 legal aRun) fun r r' hr => ?_
        obtain ⟨rfl, step3⟩ := hr
        have postT := CheckerStepPost.trans postT2 step3
        rcases r with ⟨it1, t2⟩
        refine BodySim.bind (R := TokRel tok₀ { c2 with en := { c2.en with t := t2 } } Prod.snd)
          (BodySim.checker (fun q r rest clRun legal hfalse =>
            checker_checked_local_false_poll_sim_gen tok₀ postT.1 legal hfalse clRun) fun _ => rfl) fun r r' hr => ?_
        obtain ⟨rfl, post3⟩ := hr
        have post4 := CheckerStepPost.trans postT post3
        rcases r with ⟨val2 | e2, c3⟩
        · refine BodySim.bind (R := CheckerTermsRel c3) (fun q r rest nRun legal _ =>
            terms_node_rel post4.1 legal nRun) fun r r' hr => ?_
          obtain ⟨rfl, step4⟩ := hr
          rcases r with ⟨sort, t3⟩
          have post5 := CheckerStepPost.trans post4 step4
          refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun s1 s1' hs => ?_
          subst hs
          refine BodySim.bind (R := TokRel tok₀ { c3 with en := { c3.en with t := t3 } } Prod.snd)
            (BodySim.checker (fun q r rest bRun legal _ =>
              checker_bind_flat_sim_gen tok₀ post5.1 legal bRun) fun _ => rfl) fun r r' hr => ?_
          obtain ⟨rfl, post6⟩ := hr
          have post7 := CheckerStepPost.trans post5 post6
          rcases r with ⟨mt, c4⟩
          refine BodySim.bind (R := TokRel tok₀ c4 Prod.snd)
            (BodySim.checker (fun q r rest bRun legal _ =>
              checker_bind_flat_sim_gen tok₀ post7.1 legal bRun) fun _ => rfl) fun r r' hr => ?_
          obtain ⟨rfl, post8⟩ := hr
          have post9 := CheckerStepPost.trans post7 post8
          rcases r with ⟨mt1, c5⟩
          refine BodySim.bind (R := TokRel tok₀ c5 Prod.snd)
            (BodySim.checker (fun q r rest clRun legal hfalse =>
              checker_checked_local_false_poll_sim_gen tok₀ post9.1 legal hfalse clRun) fun _ => rfl)
            fun r r' hr => ?_
          obtain ⟨rfl, post10⟩ := hr
          have post11 := CheckerStepPost.trans post9 post10
          rcases r with ⟨val3 | e3, c6⟩
          all_goals
            refine BodySim.lift fun x hx => ?_
            cases Result.ok_injective hx
            exact ⟨_, rfl, rfl, post11⟩
        · refine BodySim.lift fun x hx => ?_
          cases Result.ok_injective hx
          exact ⟨_, rfl, rfl, post4⟩
    · refine BodySim.lift fun x hx => ?_
      cases Result.ok_injective hx
      exact ⟨_, rfl, rfl, post12⟩
  · refine BodySim.lift fun x hx => ?_
    cases Result.ok_injective hx
    exact ⟨_, rfl, rfl, post⟩

private theorem inductive_motive_infos_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {params levels : Slice U32} {iter : core.slice.iter.Iter inductive.Ind} {ck : check.Checker} {elim : U32}
    {infos : alloc.vec.Vec inductive.Info} {q rest : Cursor pureSignature}
    {w : core.result.Result (alloc.vec.Vec inductive.Info) (error_ast.Error error.Diagnostic) × check.Checker}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.motive_infos_loop params levels iter ck elim infos).eval
      (Twin.Body.Kernel.inductive.motive_infos_loop params levels iter ck elim infos).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.motive_infos_loop params levels iter (withTokenChecker tok₀ ck) elim infos)
      (TokRel tok₀ ck Prod.snd) q w rest := by
  rw [Twin.Body.Kernel.inductive.motive_infos_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice U32 × Slice U32 × core.slice.iter.Iter inductive.Ind × check.Checker × U32 ×
        alloc.vec.Vec inductive.Info)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec inductive.Info) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.2.2.1.en →
        FalsePollSim own (inductive.motive_infos_loop p.1 p.2.1 p.2.2.1 (withTokenChecker tok₀ p.2.2.2.1)
          p.2.2.2.2.1 p.2.2.2.2.2) (TokRel tok₀ p.2.2.2.1 Prod.snd) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (params, levels, iter, ck, elim, infos) q w rest run).2 hwf
  intro _ ⟨ps, ls, it, c, el, is⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.motive_infos_loop ps ls it (withTokenChecker tok₀ c) el is)
    (TokRel tok₀ c Prod.snd)) _) callCore hcalls start value finish run
  rw [inductive.motive_infos_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | i, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
      (FalsePollSim.ofBody (inductive_motive_info_false_poll_sim tok₀ hwfC)) fun r r' hr => ?_
    obtain ⟨rfl, post⟩ := hr
    rcases r with ⟨val | e, c1⟩
    · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun is1 is1' his => ?_
      subst his
      refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 post.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post hw.2⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post⟩

theorem inductive_motive_infos_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {inds : Slice inductive.Ind} {params levels : Slice U32} {elim : U32}
    (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.motive_infos ck inds params levels elim)
      (inductive.motive_infos (withTokenChecker tok₀ ck) inds params levels elim) (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.motive_infos.eq_body]
  unfold inductive.motive_infos
  refine BodySim.lift_bind fun it hit => ?_
  rw [hit, bind_ok]
  exact fun q w rest run => inductive_motive_infos_loop_false_poll_sim tok₀ hwf run

private theorem inductive_recursors_rule_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {self : inductive.Recursors} {iter : core.slice.iter.Iter (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)}
    {ck : check.Checker} {ihs : alloc.vec.Vec U32} {q rest : Cursor pureSignature}
    {w : check.Checker × alloc.vec.Vec U32}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.Recursors.rule_loop self iter ck ihs).eval
      (Twin.Body.Kernel.inductive.Recursors.rule_loop self iter ck ihs).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.Recursors.rule_loop self iter (withTokenChecker tok₀ ck) ihs)
      (TokRel tok₀ ck Prod.fst) q w rest := by
  rw [Twin.Body.Kernel.inductive.Recursors.rule_loop.eq_body] at run
  let spec (_ : Unit) (p : inductive.Recursors × core.slice.iter.Iter (U32 × Usize × alloc.vec.Vec U32 ×
        alloc.vec.Vec U32) × check.Checker × alloc.vec.Vec U32)
      (start : Cursor pureSignature) (out : check.Checker × alloc.vec.Vec U32) (finish : Cursor pureSignature) :
      Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.2.1.en →
        FalsePollSim own (inductive.Recursors.rule_loop p.1 p.2.1 (withTokenChecker tok₀ p.2.2.1) p.2.2.2)
          (TokRel tok₀ p.2.2.1 Prod.fst) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (self, iter, ck, ihs) q w rest run).2 hwf
  intro _ ⟨sf, it, c, hs⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.Recursors.rule_loop sf it (withTokenChecker tok₀ c) hs)
    (TokRel tok₀ c Prod.fst)) _) callCore hcalls start value finish run
  rw [inductive.Recursors.rule_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | ⟨f, j, is, xs⟩, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun i i' hi => ?_
    subst hi
    refine FalsePollSim.bind (R := CheckerTermsRel c) hpre (FalsePollSim.ofBody fun q r rest run legal _ =>
      terms_constant_rel hwfC legal run) fun r r' hr => ?_
    obtain ⟨rfl, p1⟩ := hr
    refine FalsePollSim.bind (R := CheckerTermsRel { c with en := { c.en with t := r.2 } }) hpre
      (FalsePollSim.ofBody fun q r rest run legal _ => terms_apps_rel p1.1 legal run) fun r r' hr => ?_
    obtain ⟨rfl, s2⟩ := hr
    have p2 := CheckerStepPost.trans p1 s2
    refine FalsePollSim.bind (R := CheckerTermsRel { c with en := { c.en with t := r.2 } }) hpre
      (FalsePollSim.ofBody fun q r rest run legal _ => terms_apps_rel p2.1 legal run) fun r r' hr => ?_
    obtain ⟨rfl, s3⟩ := hr
    have p3 := CheckerStepPost.trans p2 s3
    refine FalsePollSim.bind (R := CheckerTermsRel { c with en := { c.en with t := r.2 } }) hpre
      (FalsePollSim.ofBody fun q r rest run legal _ => terms_apps_rel p3.1 legal run) fun r r' hr => ?_
    obtain ⟨rfl, s4⟩ := hr
    have p4 := CheckerStepPost.trans p3 s4
    refine FalsePollSim.bind (R := CheckerTermsRel { c with en := { c.en with t := r.2 } }) hpre
      (FalsePollSim.ofBody fun q r rest run legal _ => terms_apps_rel p4.1 legal run) fun r r' hr => ?_
    obtain ⟨rfl, s5⟩ := hr
    have p5 := CheckerStepPost.trans p4 s5
    refine FalsePollSim.bind (R := CheckerTermsRel { c with en := { c.en with t := r.2 } }) hpre
      (FalsePollSim.ofBody fun q r rest run legal _ => terms_apps_rel p5.1 legal run) fun r r' hr => ?_
    obtain ⟨rfl, s6⟩ := hr
    have p6 := CheckerStepPost.trans p5 s6
    refine FalsePollSim.bind (R := CheckerTermsRel { c with en := { c.en with t := r.2 } }) hpre
      (FalsePollSim.ofBody fun q r rest run legal _ => terms_app_rel p6.1 legal run) fun r r' hr => ?_
    obtain ⟨rfl, s7⟩ := hr
    have post := CheckerStepPost.trans p6 s7
    refine FalsePollSim.bind (R := TokRel tok₀ { c with en := { c.en with t := r.2 } } Prod.snd) hpre
      (FalsePollSim.checker (fun q r rest bRun legal _ =>
        checker_bind_flat_sim_gen tok₀ post.1 legal bRun) fun _ => rfl) fun r r' hr => ?_
    obtain ⟨rfl, post1⟩ := hr
    have post2 := CheckerStepPost.trans post post1
    refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun is1 is1' his => ?_
    subst his
    refine FalsePollSim.call fun q w mid hspec => ?_
    exact (hspec.2 post2.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post2 hw.2⟩

theorem inductive_recursors_rule_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {self : inductive.Recursors} {ck : check.Checker} {ctor : U32} {fields : Slice U32}
    {recursive : Slice (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)} {minor : U32}
    (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.Recursors.rule self ck ctor fields recursive minor)
      (inductive.Recursors.rule self (withTokenChecker tok₀ ck) ctor fields recursive minor)
      (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.Recursors.rule.eq_body]
  unfold inductive.Recursors.rule
  refine BodySim.lift_bind fun it hit => ?_
  rw [hit, bind_ok]
  refine BodySim.bind (R := TokRel tok₀ ck Prod.fst) (fun q w rest run =>
    inductive_recursors_rule_loop_false_poll_sim tok₀ hwf run) fun r r' hr => ?_
  obtain ⟨rfl, post⟩ := hr
  rcases r with ⟨c, ihs⟩
  refine BodySim.bind (R := CheckerTermsRel c) (fun q r rest run legal _ =>
    terms_apps_rel post.1 legal run) fun r r' hr => ?_
  obtain ⟨rfl, s1⟩ := hr
  have p1 := CheckerStepPost.trans post s1
  refine BodySim.bind (R := CheckerTermsRel { c with en := { c.en with t := r.2 } })
    (fun q r rest run legal _ => terms_apps_rel p1.1 legal run) fun r r' hr => ?_
  obtain ⟨rfl, s2⟩ := hr
  have post1 := CheckerStepPost.trans p1 s2
  refine BodySim.bind (R := TokRel tok₀ { c with en := { c.en with t := r.2 } } Prod.snd)
    (BodySim.checker (fun q r rest bRun legal _ => checker_bind_flat_sim_gen tok₀ post1.1 legal bRun) fun _ => rfl)
    fun r r' hr => ?_
  obtain ⟨rfl, post2⟩ := hr
  have post3 := CheckerStepPost.trans post1 post2
  rcases r with ⟨rhs2, c1⟩
  refine BodySim.bind (R := TokRel tok₀ c1 Prod.snd)
    (BodySim.checker (fun q r rest bRun legal _ => checker_bind_flat_sim_gen tok₀ post3.1 legal bRun) fun _ => rfl)
    fun r r' hr => ?_
  obtain ⟨rfl, post4⟩ := hr
  have post5 := CheckerStepPost.trans post3 post4
  rcases r with ⟨rhs3, c2⟩
  refine BodySim.bind (R := TokRel tok₀ c2 Prod.snd)
    (BodySim.checker (fun q r rest bRun legal _ => checker_bind_flat_sim_gen tok₀ post5.1 legal bRun) fun _ => rfl)
    fun r r' hr => ?_
  obtain ⟨rfl, post6⟩ := hr
  have post7 := CheckerStepPost.trans post5 post6
  rcases r with ⟨rhs4, c3⟩
  refine BodySim.bind (R := TokRel tok₀ c3 Prod.snd)
    (BodySim.checker (fun q r rest bRun legal _ => checker_bind_flat_sim_gen tok₀ post7.1 legal bRun) fun _ => rfl)
    fun r r' hr => ?_
  obtain ⟨rfl, post8⟩ := hr
  have post9 := CheckerStepPost.trans post7 post8
  refine BodySim.lift fun x hx => ?_
  cases Result.ok_injective hx
  exact ⟨_, rfl, rfl, post9⟩

private theorem inductive_recursors_rules_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {self : inductive.Recursors}
    {iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ctor)
      (core.slice.iter.Iter (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)))}
    {b : Bool} {ck : check.Checker} {induct : U32} {first : Usize} {rules : alloc.vec.Vec env.Rule}
    {q rest : Cursor pureSignature} {w : alloc.vec.Vec env.Rule × check.Checker}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.Recursors.rules_loop self iter b ck induct first rules).eval
      (Twin.Body.Kernel.inductive.Recursors.rules_loop self iter b ck induct first rules).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.Recursors.rules_loop self iter b (withTokenChecker tok₀ ck) induct first rules)
      (TokRel tok₀ ck Prod.snd) q w rest := by
  rw [Twin.Body.Kernel.inductive.Recursors.rules_loop.eq_body] at run
  let spec (_ : Unit) (p : inductive.Recursors × core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ctor)
        (core.slice.iter.Iter (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 ×
          alloc.vec.Vec U32))) × Bool × check.Checker × U32 × Usize × alloc.vec.Vec env.Rule)
      (start : Cursor pureSignature) (out : alloc.vec.Vec env.Rule × check.Checker) (finish : Cursor pureSignature) :
      Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.2.2.1.en →
        FalsePollSim own (inductive.Recursors.rules_loop p.1 p.2.1 p.2.2.1 (withTokenChecker tok₀ p.2.2.2.1)
          p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2) (TokRel tok₀ p.2.2.2.1 Prod.snd) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (self, iter, b, ck, induct, first, rules) q w rest run).2 hwf
  intro _ ⟨sf, it, bA, c, ind, fst, rs⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.Recursors.rules_loop sf it bA (withTokenChecker tok₀ c)
    ind fst rs) (TokRel tok₀ c Prod.snd)) _) callCore hcalls start value finish run
  rw [inductive.Recursors.rules_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | ⟨ctor, fields, recursive⟩, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.ite (fun hne => ?_) (fun hne => ?_)
    · exact FalsePollSim.call fun q w mid hspec => hspec.2 hwfC
    · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun i1 i1' hi => ?_
      subst hi
      refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun mn mn' hmn => ?_
      subst hmn
      refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
        (FalsePollSim.ofBody (inductive_recursors_rule_false_poll_sim tok₀ hwfC)) fun r r' hr => ?_
      obtain ⟨rfl, post⟩ := hr
      refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun rs1 rs1' hrs => ?_
      subst hrs
      refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 post.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post hw.2⟩

theorem inductive_recursors_rules_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {self : inductive.Recursors} {ck : check.Checker} {induct : U32} {ctors : Slice inductive.Ctor}
    {ctorArgs : Slice (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))}
    {first : Usize} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.Recursors.rules self ck induct ctors ctorArgs first)
      (inductive.Recursors.rules self (withTokenChecker tok₀ ck) induct ctors ctorArgs first)
      (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.Recursors.rules.eq_body]
  unfold inductive.Recursors.rules
  refine BodySim.lift_bind fun i hi => ?_
  rw [hi, bind_ok]
  refine BodySim.lift_bind fun it hit => ?_
  rw [hit, bind_ok]
  exact fun q w rest run => inductive_recursors_rules_loop_false_poll_sim tok₀ hwf run

private theorem inductive_recursors_declarations_loop_false_poll_sim {own : Option InputId}
    (tok₀ : limits.CancelToken) {self : inductive.Recursors} {inds : Slice inductive.Ind}
    {infos : Slice inductive.Info} {ctors : Slice inductive.Ctor}
    {ctorArgs : Slice (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))}
    {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind)} {b : Bool}
    {ck : check.Checker} {generated : alloc.vec.Vec env.Decl} {minorIdx : Usize}
    {q rest : Cursor pureSignature} {w : alloc.vec.Vec env.Decl × check.Checker}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.Recursors.declarations_loop self inds infos ctors ctorArgs iter b ck generated
      minorIdx).eval (Twin.Body.Kernel.inductive.Recursors.declarations_loop self inds infos ctors ctorArgs iter b ck
        generated minorIdx).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.Recursors.declarations_loop self inds infos ctors ctorArgs iter b
      (withTokenChecker tok₀ ck) generated minorIdx) (TokRel tok₀ ck Prod.snd) q w rest := by
  rw [Twin.Body.Kernel.inductive.Recursors.declarations_loop.eq_body] at run
  let spec (_ : Unit) (p : inductive.Recursors × Slice inductive.Ind × Slice inductive.Info × Slice inductive.Ctor ×
        Slice (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)) ×
        core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind) × Bool × check.Checker ×
        alloc.vec.Vec env.Decl × Usize)
      (start : Cursor pureSignature) (out : alloc.vec.Vec env.Decl × check.Checker) (finish : Cursor pureSignature) :
      Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.2.2.2.2.2.2.1.en →
        FalsePollSim own (inductive.Recursors.declarations_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
          p.2.2.2.2.2.2.1 (withTokenChecker tok₀ p.2.2.2.2.2.2.2.1) p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2)
          (TokRel tok₀ p.2.2.2.2.2.2.2.1 Prod.snd) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (self, inds, infos, ctors, ctorArgs, iter, b, ck, generated,
    minorIdx) q w rest run).2 hwf
  intro _ ⟨sf, is, ifs, cs, cas, it, bA, c, gen, mi⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.Recursors.declarations_loop sf is ifs cs cas it bA
    (withTokenChecker tok₀ c) gen mi) (TokRel tok₀ c Prod.snd)) _) callCore hcalls start value finish run
  rw [inductive.Recursors.declarations_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | ⟨idx, i⟩, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun info info' hi => ?_
    subst hi
    refine FalsePollSim.bind (R := CheckerTermsRel c) hpre (FalsePollSim.ofBody fun q r rest run legal _ =>
      terms_apps_rel hwfC legal run) fun r r' hr => ?_
    obtain ⟨rfl, p1⟩ := hr
    refine FalsePollSim.bind (R := CheckerTermsRel { c with en := { c.en with t := r.2 } }) hpre
      (FalsePollSim.ofBody fun q r rest run legal _ => terms_app_rel p1.1 legal run) fun r r' hr => ?_
    obtain ⟨rfl, s2⟩ := hr
    have post := CheckerStepPost.trans p1 s2
    refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun s1 s1' hs1 => ?_
    subst hs1
    refine FalsePollSim.bind (R := TokRel tok₀ { c with en := { c.en with t := r.2 } } Prod.snd) hpre
      (FalsePollSim.checker (fun q r rest bRun legal _ =>
        checker_bind_flat_sim_gen tok₀ post.1 legal bRun) fun _ => rfl) fun r r' hr => ?_
    obtain ⟨rfl, post1⟩ := hr
    have post2 := CheckerStepPost.trans post post1
    rcases r with ⟨ty, c1⟩
    refine FalsePollSim.bind (R := TokRel tok₀ c1 Prod.snd) hpre
      (FalsePollSim.checker (fun q r rest bRun legal _ =>
        checker_bind_flat_sim_gen tok₀ post2.1 legal bRun) fun _ => rfl) fun r r' hr => ?_
    obtain ⟨rfl, post3⟩ := hr
    have post4 := CheckerStepPost.trans post2 post3
    rcases r with ⟨ty1, c2⟩
    refine FalsePollSim.bind (R := TokRel tok₀ c2 Prod.snd) hpre
      (FalsePollSim.checker (fun q r rest bRun legal _ =>
        checker_bind_flat_sim_gen tok₀ post4.1 legal bRun) fun _ => rfl) fun r r' hr => ?_
    obtain ⟨rfl, post5⟩ := hr
    have post6 := CheckerStepPost.trans post4 post5
    rcases r with ⟨ty2, c3⟩
    refine FalsePollSim.bind (R := TokRel tok₀ c3 Prod.snd) hpre
      (FalsePollSim.checker (fun q r rest bRun legal _ =>
        checker_bind_flat_sim_gen tok₀ post6.1 legal bRun) fun _ => rfl) fun r r' hr => ?_
    obtain ⟨rfl, post7⟩ := hr
    have post8 := CheckerStepPost.trans post6 post7
    rcases r with ⟨ty3, c4⟩
    refine FalsePollSim.bind (R := TokRel tok₀ c4 Prod.snd) hpre
      (FalsePollSim.checker (fun q r rest bRun legal _ =>
        checker_bind_flat_sim_gen tok₀ post8.1 legal bRun) fun _ => rfl) fun r r' hr => ?_
    obtain ⟨rfl, post9⟩ := hr
    have post10 := CheckerStepPost.trans post8 post9
    rcases r with ⟨ty4, c5⟩
    refine FalsePollSim.bind (R := TokRel tok₀ c5 Prod.snd) hpre
      (FalsePollSim.ofBody (inductive_recursors_rules_false_poll_sim tok₀ post10.1)) fun r r' hr => ?_
    obtain ⟨rfl, post11⟩ := hr
    have post12 := CheckerStepPost.trans post10 post11
    refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun m m' hm => ?_
    subst hm
    refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun n n' hn => ?_
    subst hn
    refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun v v' hv => ?_
    subst hv
    refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun i3 i3' hi3 => ?_
    subst hi3
    refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun g g' hg => ?_
    subst hg
    refine FalsePollSim.call fun q w mid hspec => ?_
    exact (hspec.2 post12.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post12 hw.2⟩

theorem inductive_recursors_declarations_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {self : inductive.Recursors} {ck : check.Checker} {inds : Slice inductive.Ind} {infos : Slice inductive.Info}
    {ctors : Slice inductive.Ctor}
    {ctorArgs : Slice (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))}
    (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.Recursors.declarations self ck inds infos ctors ctorArgs)
      (inductive.Recursors.declarations self (withTokenChecker tok₀ ck) inds infos ctors ctorArgs)
      (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.Recursors.declarations.eq_body]
  unfold inductive.Recursors.declarations
  refine BodySim.lift_bind fun i hi => ?_
  rw [hi, bind_ok]
  refine BodySim.lift_bind fun it hit => ?_
  rw [hit, bind_ok]
  exact fun q w rest run => inductive_recursors_declarations_loop_false_poll_sim tok₀ hwf run

/-- A recursive field of a minor premise: the field, its family, its indices and its arguments. -/
private abbrev RecField := U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32

/-- The field iterator of `minor_premise_loop`. -/
private abbrev MinorZip :=
  core.iter.adapters.zip.Zip (core.slice.iter.Iter U32) (core.slice.iter.Iter (Option (U32 × Usize)))

/-- The arguments of `minor_premise_loop` after the slices it reads. -/
private abbrev MinorRest := check.Checker × inductive.Ctor × alloc.vec.Vec U32 × U32 × Usize × alloc.vec.Vec U32 ×
  U32 × U32 × U32 × U32 × U32 × alloc.vec.Vec U32 × alloc.vec.Vec RecField × alloc.vec.Vec U32 × Slice U32 ×
  MinorZip × U32 × Str × Slice scope_backend.PackedNode × Slice (Array U32 2#usize) × Slice env.DeclMeta ×
  env.Environment × synthetic.Context × Slice scope_backend.PackedNode × Slice (Array U32 2#usize) ×
  Slice env.DeclMeta × env.Environment × synthetic.Context

/-- The arguments of `minor_premise_loop`. -/
private abbrev MinorArgs := Slice inductive.Ind × Slice U32 × Slice U32 × Slice U32 × MinorRest

/-- The result of `minor_premise_loop`. -/
private abbrev MinorOut :=
  Sum (core.result.Result (U32 × alloc.vec.Vec U32 × alloc.vec.Vec RecField) (error_ast.Error error.Diagnostic) ×
    check.Checker) (U32 × alloc.vec.Vec RecField × check.Checker)

private def minorChecker : MinorOut → check.Checker := Sum.elim Prod.snd fun p => p.2.2

/-- The value `minor_premise_loop` binds before deciding whether to continue. -/
private abbrev MinorStep :=
  Sum (core.result.Result (U32 × alloc.vec.Vec U32 × alloc.vec.Vec RecField) (error_ast.Error error.Diagnostic) ×
    check.Checker) (Sum MinorRest (U32 × alloc.vec.Vec RecField × check.Checker))

private def minorStepChecker : MinorStep → check.Checker :=
  Sum.elim Prod.snd (Sum.elim (fun t => t.1) fun p => p.2.2)

/-- A field step of `minor_premise_loop` that continues: the checker, the hypotheses, the recursive fields, the
iterator and the field. -/
private abbrev MinorNext := check.Checker × alloc.vec.Vec U32 × alloc.vec.Vec RecField × MinorZip × U32

/-- The failure of a field step of `minor_premise_loop`. -/
private abbrev MinorFail :=
  core.result.Result (U32 × alloc.vec.Vec U32 × alloc.vec.Vec RecField) (error_ast.Error error.Diagnostic) ×
    check.Checker

private def minorFieldChecker : Sum MinorNext MinorFail → check.Checker := Sum.elim (fun t => t.1) Prod.snd

private def minorShapeChecker : Sum MinorFail MinorNext → check.Checker := Sum.elim Prod.snd fun t => t.1

/-- The source `minor_premise_loop` at the source token. -/
private noncomputable def minorLoopSrc (tok₀ : limits.CancelToken) : MinorArgs → Result MinorOut
  | ⟨inds, params, levels, motives, c, c1, fields, ret, idx, is, cf, cv, cv1, mt, mt1, ihs, recursive, opened, s,
      iter, i, s1, s2, s3, s4, e, c2, s5, s6, s7, e1, c3⟩ =>
    inductive.minor_premise_loop inds params levels motives (withTokenChecker tok₀ c) c1 fields ret idx is cf cv cv1 mt
      mt1 ihs recursive opened s iter i s1 s2 s3 s4 e c2 s5 s6 s7 e1 c3

private theorem inductive_minor_premise_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {inds : Slice inductive.Ind} {params levels motives : Slice U32} {ck : check.Checker} {c1 : inductive.Ctor}
    {fields : alloc.vec.Vec U32} {ret : U32} {idx : Usize} {is : alloc.vec.Vec U32} {cf cv cv1 mt mt1 : U32}
    {ihs : alloc.vec.Vec U32} {recursive : alloc.vec.Vec RecField} {opened : alloc.vec.Vec U32} {s : Slice U32}
    {iter : MinorZip} {i : U32} {s1 : Str} {s2 : Slice scope_backend.PackedNode} {s3 : Slice (Array U32 2#usize)}
    {s4 : Slice env.DeclMeta} {e : env.Environment} {c2 : synthetic.Context} {s5 : Slice scope_backend.PackedNode}
    {s6 : Slice (Array U32 2#usize)} {s7 : Slice env.DeclMeta} {e1 : env.Environment} {c3 : synthetic.Context}
    {q rest : Cursor pureSignature} {w : MinorOut}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.minor_premise_loop inds params levels motives ck c1 fields ret idx is cf cv cv1
      mt mt1 ihs recursive opened s iter i s1 s2 s3 s4 e c2 s5 s6 s7 e1 c3).eval
      (Twin.Body.Kernel.inductive.minor_premise_loop inds params levels motives ck c1 fields ret idx is cf cv cv1 mt
        mt1 ihs recursive opened s iter i s1 s2 s3 s4 e c2 s5 s6 s7 e1 c3).entry q = .ok (w, rest)) :
    FalsePollSim own (minorLoopSrc tok₀ (inds, params, levels, motives, ck, c1, fields, ret, idx, is, cf, cv, cv1, mt,
      mt1, ihs, recursive, opened, s, iter, i, s1, s2, s3, s4, e, c2, s5, s6, s7, e1, c3))
      (TokRel tok₀ ck minorChecker) q w rest := by
  rw [Twin.Body.Kernel.inductive.minor_premise_loop.eq_body] at run
  let spec (_ : Unit) (p : MinorArgs) (start : Cursor pureSignature) (out : MinorOut)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.2.2.2.1.en →
        FalsePollSim own (minorLoopSrc tok₀ p) (TokRel tok₀ p.2.2.2.2.1 minorChecker) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (inds, params, levels, motives, ck, c1, fields, ret, idx, is, cf,
    cv, cv1, mt, mt1, ihs, recursive, opened, s, iter, i, s1, s2, s3, s4, e, c2, s5, s6, s7, e1, c3) q w rest run).2 hwf
  intro _ ⟨inds, params, levels, motives, c, c1, fields, ret, idx, is, cf, cv, cv1, mt, mt1, ihs, recursive, opened,
    s, iter, i, s1, s2, s3, s4, e, c2, s5, s6, s7, e1, c3⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.minor_premise_loop inds params levels motives
    (withTokenChecker tok₀ c) c1 fields ret idx is cf cv cv1 mt mt1 ihs recursive opened s iter i s1 s2 s3 s4 e c2 s5
    s6 s7 e1 c3) (TokRel tok₀ c minorChecker)) _) callCore hcalls start value finish run
  rw [inductive.minor_premise_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  obtain ⟨o, iter1⟩ := x
  refine FalsePollSim.bind (R := TokRel tok₀ c minorStepChecker) hpre ?_ fun s8 s8' hs8 => ?_
  · rcases o with _ | ⟨f, shape⟩
    · refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
        (FalsePollSim.checker (fun q r rest bRun legal _ =>
          checker_bind_flat_sim_gen tok₀ hwfC legal bRun) fun _ => rfl) fun r r' hr => ?_
      obtain ⟨rfl, post1⟩ := hr
      rcases r with ⟨mt2, k1⟩
      refine FalsePollSim.bind (R := TokRel tok₀ k1 Prod.snd) hpre
        (FalsePollSim.checker (fun q r rest bRun legal _ =>
          checker_bind_flat_sim_gen tok₀ post1.1 legal bRun) fun _ => rfl) fun r r' hr => ?_
      obtain ⟨rfl, post2⟩ := hr
      have post12 := CheckerStepPost.trans post1 post2
      rcases r with ⟨mt3, k2⟩
      refine FalsePollSim.bind (R := TokRel tok₀ k2 Prod.snd) hpre
        (FalsePollSim.checker (fun q r rest clRun legal hfalse =>
          checker_checked_local_false_poll_sim_gen tok₀ post12.1 legal hfalse clRun) fun _ => rfl) fun r r' hr => ?_
      obtain ⟨rfl, post3⟩ := hr
      have post4 := CheckerStepPost.trans post12 post3
      rcases r with ⟨val | e2, k3⟩
      all_goals
        refine FalsePollSim.lift fun y hy => ?_
        cases Result.ok_injective hy
        exact ⟨_, rfl, rfl, post4⟩
    · refine FalsePollSim.bind (R := TokRel tok₀ c minorFieldChecker) hpre ?_ fun s9 s9' hs9 => ?_
      · rcases shape with _ | ⟨shape1, nargs⟩
        · refine FalsePollSim.lift fun y hy => ?_
          cases Result.ok_injective hy
          exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
        · refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
            (FalsePollSim.checker (fun q r rest telRun legal hfalse =>
              checker_telescope_minor_premise_false_poll_sim_gen tok₀ hwfC legal hfalse telRun) fun _ => rfl)
            fun r r' hr => ?_
          obtain ⟨rfl, post1⟩ := hr
          rcases r with ⟨r, k⟩
          refine FalsePollSim.bind (R := TokRel tok₀ c minorShapeChecker) hpre ?_ fun s10 s10' hs10 => ?_
          · cases r with
            | Ok val =>
              rcases val with ⟨values, family⟩
              refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩)
                fun i3 i3' hi3 => ?_
              subst hi3
              refine FalsePollSim.bind (R := TokRel tok₀ c minorShapeChecker) hpre ?_ fun s11 s11' hs11 => ?_
              · refine FalsePollSim.ite (fun hne => ?_) (fun hne => ?_)
                · refine FalsePollSim.lift fun y hy => ?_
                  obtain ⟨e2, he2, hy⟩ := bind_eq_ok hy
                  cases Result.ok_injective hy
                  exact ⟨_, bind_ok_of he2 rfl, rfl, post1⟩
                · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩)
                    fun s12 s12' hs12 => ?_
                  subst hs12
                  refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩)
                    fun xs xs' hxs => ?_
                  subst hxs
                  refine FalsePollSim.bind (R := fun r r' => r' = (r.1, withTokenChecker tok₀ r.2) ∧ r.2 = k) hpre
                    (FalsePollSim.ofBody fun q r rest appRun legal _ => ?_) fun r r' hr => ?_
                  · obtain ⟨src, same⟩ := inductive_ind_app_flat_src tok₀ post1.1 legal appRun
                    exact ⟨_, src, rfl, same⟩
                  obtain ⟨rfl, same⟩ := hr
                  rcases r with ⟨o1, k1⟩
                  dsimp only at same
                  subst same
                  refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩)
                    fun r1 r1' hr1 => ?_
                  subst hr1
                  refine FalsePollSim.bind (R := TokRel tok₀ c minorShapeChecker) hpre ?_ fun s13 s13' hs13 => ?_
                  · cases r1 with
                    | Ok val1 =>
                      rcases val1 with ⟨idx1, is1⟩
                      refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩)
                        fun i5 i5' hi5 => ?_
                      subst hi5
                      refine FalsePollSim.bind (R := CheckerTermsRel k1) hpre (FalsePollSim.ofBody fun q r rest run legal _ =>
                        terms_apps_rel post1.1 legal run) fun r r' hr => ?_
                      obtain ⟨rfl, s1⟩ := hr
                      refine FalsePollSim.bind (R := CheckerTermsRel k1) hpre
                        (FalsePollSim.ofBody fun q r rest run legal _ => terms_apps_from s1 legal run) fun r r' hr => ?_
                      obtain ⟨rfl, s2⟩ := hr
                      refine FalsePollSim.bind (R := CheckerTermsRel k1) hpre
                        (FalsePollSim.ofBody fun q r rest run legal _ => terms_app_from s2 legal run) fun r r' hr => ?_
                      obtain ⟨rfl, s3⟩ := hr
                      have post2 := CheckerStepPost.trans post1 s3
                      refine FalsePollSim.bind (R := TokRel tok₀ { k1 with en := { k1.en with t := r.2 } } Prod.snd)
                        hpre (FalsePollSim.checker (fun q r rest bRun legal _ =>
                          checker_bind_flat_sim_gen tok₀ post2.1 legal bRun) fun _ => rfl) fun r r' hr => ?_
                      obtain ⟨rfl, post3⟩ := hr
                      have post4 := CheckerStepPost.trans post2 post3
                      rcases r with ⟨it2, k2⟩
                      refine FalsePollSim.bind (R := TokRel tok₀ k2 Prod.snd) hpre
                        (FalsePollSim.checker (fun q r rest clRun legal hfalse =>
                          checker_checked_local_false_poll_sim_gen tok₀ post4.1 legal hfalse clRun) fun _ => rfl)
                        fun r r' hr => ?_
                      obtain ⟨rfl, post5⟩ := hr
                      have post6 := CheckerStepPost.trans post4 post5
                      rcases r with ⟨val2 | e2, k3⟩
                      · refine FalsePollSim.lift fun y hy => ?_
                        obtain ⟨ihs1, hihs, hy⟩ := bind_eq_ok hy
                        obtain ⟨rec1, hrec, hy⟩ := bind_eq_ok hy
                        cases Result.ok_injective hy
                        exact ⟨_, bind_ok_of hihs (bind_ok_of hrec rfl), rfl, post6⟩
                      · refine FalsePollSim.lift fun y hy => ?_
                        cases Result.ok_injective hy
                        exact ⟨_, rfl, rfl, post6⟩
                    | Err e2 =>
                      refine FalsePollSim.lift fun y hy => ?_
                      obtain ⟨e3, he3, hy⟩ := bind_eq_ok hy
                      cases Result.ok_injective hy
                      exact ⟨_, bind_ok_of he3 rfl, rfl, post1⟩
                  · obtain ⟨rfl, post7⟩ := hs13
                    refine FalsePollSim.lift fun y hy => ?_
                    rcases s13 with p | t
                    all_goals
                      cases Result.ok_injective hy
                      exact ⟨_, rfl, rfl, post7⟩
              · obtain ⟨rfl, post7⟩ := hs11
                refine FalsePollSim.lift fun y hy => ?_
                rcases s11 with p | t
                all_goals
                  cases Result.ok_injective hy
                  exact ⟨_, rfl, rfl, post7⟩
            | Err e2 =>
              refine FalsePollSim.lift fun y hy => ?_
              cases Result.ok_injective hy
              exact ⟨_, rfl, rfl, post1⟩
          · obtain ⟨rfl, post8⟩ := hs10
            refine FalsePollSim.lift fun y hy => ?_
            rcases s10 with p | t
            all_goals
              cases Result.ok_injective hy
              exact ⟨_, rfl, rfl, post8⟩
      · obtain ⟨rfl, post9⟩ := hs9
        rcases s9 with ⟨k, ihs1, rec1, iter2, f1⟩ | p
        · refine FalsePollSim.lift fun y hy => ?_
          obtain ⟨op, hop, hy⟩ := bind_eq_ok hy
          cases Result.ok_injective hy
          exact ⟨_, bind_ok_of hop rfl, rfl, post9⟩
        · refine FalsePollSim.lift fun y hy => ?_
          cases Result.ok_injective hy
          exact ⟨_, rfl, rfl, post9⟩
  · obtain ⟨rfl, post⟩ := hs8
    rcases s8 with p | t | t
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post⟩
    · refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 post.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post hw.2⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post⟩

theorem inductive_minor_premise_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {c : inductive.Ctor} {shapes : Slice (Option (U32 × Usize))} {inds : Slice inductive.Ind}
    {params levels motives : Slice U32} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.minor_premise ck c shapes inds params levels motives)
      (inductive.minor_premise (withTokenChecker tok₀ ck) c shapes inds params levels motives)
      (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.minor_premise.eq_body]
  unfold inductive.minor_premise
  refine BodySim.bind (R := TokRel tok₀ ck Prod.snd) (inductive_ctor_fields_false_poll_sim tok₀ hwf)
    fun r r' hr => ?_
  obtain ⟨rfl, post⟩ := hr
  rcases r with ⟨⟨fields, ret⟩ | e, c1⟩
  · refine BodySim.ite (fun hne => ?_) (fun hne => ?_)
    · refine BodySim.lift fun x hx => ?_
      obtain ⟨e2, he2, hx⟩ := bind_eq_ok hx
      cases Result.ok_injective hx
      exact ⟨_, bind_ok_of he2 rfl, rfl, post⟩
    · refine BodySim.bind (R := fun r r' => r' = (r.1, withTokenChecker tok₀ r.2) ∧ r.2 = c1)
        (fun q r rest appRun legal _ => ?_) fun r r' hr => ?_
      · obtain ⟨src, same⟩ := inductive_ind_app_flat_src tok₀ post.1 legal appRun
        exact ⟨_, src, rfl, same⟩
      obtain ⟨rfl, same⟩ := hr
      rcases r with ⟨o, c2⟩
      dsimp only at same
      subst same
      refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun r1 r1' hr1 => ?_
      subst hr1
      rcases r1 with ⟨idx, is⟩ | e1
      · refine BodySim.bind (R := CheckerTermsRel c2) (fun q r rest run legal _ =>
          terms_constant_rel post.1 legal run) fun r r' hr => ?_
        obtain ⟨rfl, s1⟩ := hr
        have p1 := CheckerStepPost.trans post s1
        refine BodySim.bind (R := CheckerTermsRel { c2 with en := { c2.en with t := r.2 } })
          (fun q r rest run legal _ => terms_apps_rel p1.1 legal run) fun r r' hr => ?_
        obtain ⟨rfl, s2⟩ := hr
        have p2 := CheckerStepPost.trans p1 s2
        refine BodySim.bind (R := CheckerTermsRel { c2 with en := { c2.en with t := r.2 } })
          (fun q r rest run legal _ => terms_apps_rel p2.1 legal run) fun r r' hr => ?_
        obtain ⟨rfl, s3⟩ := hr
        have p3 := CheckerStepPost.trans p2 s3
        refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun i2 i2' hi2 => ?_
        subst hi2
        refine BodySim.bind (R := CheckerTermsRel { c2 with en := { c2.en with t := r.2 } })
          (fun q r rest run legal _ => terms_apps_rel p3.1 legal run) fun r r' hr => ?_
        obtain ⟨rfl, s4⟩ := hr
        have p4 := CheckerStepPost.trans p3 s4
        refine BodySim.bind (R := CheckerTermsRel { c2 with en := { c2.en with t := r.2 } })
          (fun q r rest run legal _ => terms_app_rel p4.1 legal run) fun r r' hr => ?_
        obtain ⟨rfl, s5⟩ := hr
        have post1 := CheckerStepPost.trans p4 s5
        refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun op op' hop => ?_
        subst hop
        refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun i3 i3' hi3 => ?_
        subst hi3
        refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun it it' hit => ?_
        subst hit
        refine BodySim.bind (R := TokRel tok₀ { c2 with en := { c2.en with t := r.2 } } minorChecker)
          (fun q w rest loopRun => inductive_minor_premise_loop_false_poll_sim tok₀ post1.1 loopRun)
          fun s s' hs => ?_
        obtain ⟨rfl, post2⟩ := hs
        have post3 := CheckerStepPost.trans post1 post2
        refine BodySim.lift fun x hx => ?_
        rcases s with p | ⟨i4, v, c3⟩
        all_goals
          cases Result.ok_injective hx
          exact ⟨_, rfl, rfl, post3⟩
      · refine BodySim.lift fun x hx => ?_
        obtain ⟨e2, he2, hx⟩ := bind_eq_ok hx
        cases Result.ok_injective hx
        exact ⟨_, bind_ok_of he2 rfl, rfl, post⟩
  · refine BodySim.lift fun x hx => ?_
    cases Result.ok_injective hx
    exact ⟨_, rfl, rfl, post⟩

/-- The constructor iterator of `minor_premises_loop`. -/
private abbrev MinorsZip :=
  core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ctor)
    (core.slice.iter.Iter (alloc.vec.Vec (Option (U32 × Usize))))

private theorem inductive_minor_premises_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {inds : Slice inductive.Ind} {params levels motives : Slice U32} {iter : MinorsZip} {ck : check.Checker}
    {minors : alloc.vec.Vec U32} {ctorArgs : alloc.vec.Vec (alloc.vec.Vec U32 × alloc.vec.Vec RecField)}
    {q rest : Cursor pureSignature}
    {w : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec U32 × alloc.vec.Vec RecField))
      (error_ast.Error error.Diagnostic) × check.Checker}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.minor_premises_loop inds params levels motives iter ck minors ctorArgs).eval
      (Twin.Body.Kernel.inductive.minor_premises_loop inds params levels motives iter ck minors ctorArgs).entry q =
        .ok (w, rest)) :
    FalsePollSim own (inductive.minor_premises_loop inds params levels motives iter (withTokenChecker tok₀ ck) minors
      ctorArgs) (TokRel tok₀ ck Prod.snd) q w rest := by
  rw [Twin.Body.Kernel.inductive.minor_premises_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice inductive.Ind × Slice U32 × Slice U32 × Slice U32 × MinorsZip × check.Checker ×
        alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec U32 × alloc.vec.Vec RecField))
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec U32 × alloc.vec.Vec RecField))
        (error_ast.Error error.Diagnostic) × check.Checker) (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.2.2.2.2.1.en →
        FalsePollSim own (inductive.minor_premises_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
          (withTokenChecker tok₀ p.2.2.2.2.2.1) p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2)
          (TokRel tok₀ p.2.2.2.2.2.1 Prod.snd) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (inds, params, levels, motives, iter, ck, minors, ctorArgs) q w rest
    run).2 hwf
  intro _ ⟨is, ps, ls, ms, it, c, mns, cas⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.minor_premises_loop is ps ls ms it (withTokenChecker tok₀ c)
    mns cas) (TokRel tok₀ c Prod.snd)) _) callCore hcalls start value finish run
  rw [inductive.minor_premises_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | ⟨ctor, sh⟩, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
      (FalsePollSim.ofBody (inductive_minor_premise_false_poll_sim tok₀ hwfC)) fun r r' hr => ?_
    obtain ⟨rfl, post⟩ := hr
    rcases r with ⟨⟨minor, fields, recursive⟩ | e, c1⟩
    · refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun m m' hm => ?_
      subst hm
      refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun a a' ha => ?_
      subst ha
      refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 post.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post hw.2⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post⟩

theorem inductive_minor_premises_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {ctors : Slice inductive.Ctor} {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    {inds : Slice inductive.Ind} {params levels motives : Slice U32} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.minor_premises ck ctors shapes inds params levels motives)
      (inductive.minor_premises (withTokenChecker tok₀ ck) ctors shapes inds params levels motives)
      (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.minor_premises.eq_body]
  unfold inductive.minor_premises
  refine BodySim.lift_bind fun i hi => ?_
  rw [hi, bind_ok]
  refine BodySim.lift_bind fun it hit => ?_
  rw [hit, bind_ok]
  exact fun q w rest run => inductive_minor_premises_loop_false_poll_sim tok₀ hwf run

/-- The engine after `term::Terms::param_levels` keeps the transfer invariants and extends its terms. -/
theorem terms_param_levels_engine {en : nbe.Engine} {ps : Slice U32} {ls : alloc.vec.Vec U32} {t' : term.Terms}
    (hwf : EvalTransferWF en) (h : en.t.param_levels ps = .ok (ls, t')) :
    EvalTransferWF { en with t := t' } ∧ EngineStepFrame en { en with t := t' } := by
  have ext := (terms_param_levels_steps h).arena_growth.levels
  unfold term.Terms.param_levels at h
  obtain ⟨⟨ls0, u⟩, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hw, hfm⟩ := Ext.universes_param_levels_wf hwf.termLevelsWF hwf.termLevelMapFlat hu
  refine ⟨evalTransferWF_withTerms_levels hwf ⟨hwf.storeWF, hw, ⟨hwf.hintHeadsFlat, hwf.hintPrevFlat⟩⟩ hfm,
    rfl, rfl, ?_⟩
  exact ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
    List.prefix_refl _, arenaVals_prefix_of_extends hwf.termLevelsWF hw (ext.cells hwf.termLevelsWF hw)⟩

/-- A legal run of `term::Terms::param_levels` on the checker's terms is the source call, and the checker with its
result keeps the step facts. -/
theorem checker_param_levels_rel {own : Option InputId} {ck : check.Checker} {ps : Slice U32}
    {q rest : Cursor pureSignature} {r : alloc.vec.Vec U32 × term.Terms} (hwf : EvalTransferWF ck.en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.param_levels ck.en.t ps).eval
      (Twin.Body.Kernel.term.Terms.param_levels ck.en.t ps).entry q = .ok (r, rest)) :
    ∃ b, ck.en.t.param_levels ps = .ok b ∧ CheckerTermsRel ck r b := by
  have src := term.Terms.param_levels_src hwf.termLevelsWF hwf.termLevelMapFlat legal run
  obtain ⟨wf, frame⟩ := terms_param_levels_engine hwf src
  exact ⟨r, src, rfl, wf, frame, fun h => h⟩

theorem inductive_recursor_declarations_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))} {recnames recps levels : Slice U32} {k : Bool}
    {elim : U32} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.recursor_declarations ck inds ctors shapes recnames recps levels k elim)
      (inductive.recursor_declarations (withTokenChecker tok₀ ck) inds ctors shapes recnames recps levels k elim)
      (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.recursor_declarations.eq_body]
  unfold inductive.recursor_declarations
  refine BodySim.bind (R := CheckerTermsRel ck)
    (fun q r rest run legal _ => checker_param_levels_rel hwf legal run) fun r r' hr => ?_
  obtain ⟨rfl, post⟩ := hr
  rcases r with ⟨reclevels, t⟩
  refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun i i' hi => ?_
  subst hi
  refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun i1 i1' hi1 => ?_
  subst hi1
  refine BodySim.bind (R := TokRel tok₀ { ck with en := { ck.en with t := t } } Prod.snd)
    (inductive_binder_locals_false_poll_sim tok₀ post.1) fun r r' hr => ?_
  obtain ⟨rfl, post1⟩ := hr
  have post2 := CheckerStepPost.trans post post1
  rcases r with ⟨val | e, c1⟩
  · refine BodySim.bind (R := TokRel tok₀ c1 Prod.snd) (inductive_motive_infos_false_poll_sim tok₀ post2.1)
      fun r r' hr => ?_
    obtain ⟨rfl, post3⟩ := hr
    have post4 := CheckerStepPost.trans post2 post3
    rcases r with ⟨val1 | e1, c2⟩
    · refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun i2 i2' hi2 => ?_
      subst hi2
      refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun m m' hm => ?_
      subst hm
      refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun ms ms' hms => ?_
      subst hms
      refine BodySim.bind (R := TokRel tok₀ c2 Prod.snd) (inductive_minor_premises_false_poll_sim tok₀ post4.1)
        fun r r' hr => ?_
      obtain ⟨rfl, post5⟩ := hr
      have post6 := CheckerStepPost.trans post4 post5
      rcases r with ⟨⟨minors, ctorArgs⟩ | e2, c3⟩
      · refine BodySim.bind (R := TokRel tok₀ c3 Prod.snd)
          (inductive_recursors_declarations_false_poll_sim tok₀ post6.1) fun r r' hr => ?_
        obtain ⟨rfl, post7⟩ := hr
        have post8 := CheckerStepPost.trans post6 post7
        refine BodySim.lift fun x hx => ?_
        cases Result.ok_injective hx
        exact ⟨_, rfl, rfl, post8⟩
      · refine BodySim.lift fun x hx => ?_
        cases Result.ok_injective hx
        exact ⟨_, rfl, rfl, post6⟩
    · refine BodySim.lift fun x hx => ?_
      cases Result.ok_injective hx
      exact ⟨_, rfl, rfl, post4⟩
  · refine BodySim.lift fun x hx => ?_
    cases Result.ok_injective hx
    exact ⟨_, rfl, rfl, post2⟩

/-! ### Success of the fourth section -/

/-- `Checker::bind` keeps the checker's abort flag. -/
theorem checker_bind_aborted {ck ck' : check.Checker} {xs : Slice U32} {body i : U32} {lam : Bool}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.check.Checker.bind ck xs body lam).eval
      (Twin.Body.Kernel.check.Checker.bind ck xs body lam).entry q = .ok ((i, ck'), rest)) :
    ck'.en.aborted = ck.en.aborted := by
  rw [Twin.Body.Kernel.check.Checker.bind.eq_body] at run
  obtain ⟨first, _, run⟩ := body_bind_lift_ok run
  obtain ⟨last, _, run⟩ := body_bind_lift_ok run
  obtain ⟨choice, _, select, run⟩ := body_bind_ok run
  cases choice
  case inl =>
    iterate 2 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨_, _⟩, _, _, run⟩ := body_bind_ok run
    cases Result.ok_injective (body_lift_ok run).1
    rfl
  cases Result.ok_injective (body_lift_ok run).1
  cases first
  case none => cases Result.ok_injective (body_lift_ok select).1
  obtain ⟨fast, _, build, wrap⟩ := body_bind_ok select
  cases fast <;> cases Result.ok_injective (body_lift_ok wrap).1
  cases last
  case none => cases Result.ok_injective (body_lift_ok build).1
  obtain ⟨yes, _, _, build⟩ := body_bind_ok build
  by_cases consecutive : yes = true
  case neg => cases Result.ok_injective (body_lift_ok ((body_dite_neg consecutive).symm.trans build)).1
  replace build := (body_dite_pos consecutive).symm.trans build
  iterate 2 obtain ⟨_, _, _, build⟩ := body_bind_ok build
  obtain ⟨⟨_, _⟩, _, _, build⟩ := body_bind_ok build
  iterate 3 obtain ⟨_, _, build⟩ := body_bind_lift_ok build
  obtain ⟨⟨_, _⟩, _, _, build⟩ := body_bind_ok build
  cases Result.ok_injective (body_lift_ok build).1
  rfl

/-- `Checker::bind` reads no cancellation poll and keeps a ready checker ready. -/
theorem checker_bind_success {own : Option InputId} {ck : check.Checker} {xs : Slice U32} {body : U32} {lam : Bool}
    (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.check.Checker.bind ck xs body lam) (fun _ => True)
      (fun r => r.2.en.aborted = false) := fun _ _ _ run _ _ =>
  ⟨allFalsePolls_of_quiet (by reads_within) run, (checker_bind_aborted run).trans ready⟩

/-- `inductive.unannotated` reads no cancellation poll and keeps a ready checker ready. -/
theorem inductive_unannotated_success {own : Option InputId} {ck : check.Checker} {ty : U32}
    (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.unannotated ck ty) (fun _ => True)
      (fun r => r.2.en.aborted = false) := fun _ _ _ run _ _ =>
  ⟨allFalsePolls_of_quiet (by reads_within) run, (congrArg nbe.Engine.aborted (inductive_unannotated_en run)).trans ready⟩

private theorem inductive_instantiate_pis_loop_success {own : Option InputId}
    {iter : core.slice.iter.Iter U32} {ck : check.Checker} {ty : U32} {q rest : Cursor pureSignature}
    {w : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.instantiate_pis_loop iter ck ty).eval
      (Twin.Body.Kernel.inductive.instantiate_pis_loop iter ck ty).entry q = .ok (w, rest)) :
    SuccessPolls own okResult (fun r => r.2.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.instantiate_pis_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter U32 × check.Checker × U32) (start : Cursor pureSignature)
      (out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.1.en.aborted = false → SuccessPolls own okResult (fun r => r.2.en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, ck, ty) q w rest run).2 ready
  intro _ ⟨it, c, tyA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own okResult (fun r => r.2.en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | p, it1⟩
  · refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.bind hpre
      (SuccessPolls.ofBody (BodySuccess.checker fun q v ck' rest used piRun legal cut =>
        checker_pi_success_control readyC legal piRun cut)) (fun r ready1 => ?_) fun r bad => ?_
    · rcases r with ⟨⟨_, _, b⟩ | e, c1⟩
      · refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True) hpre
          (SuccessPolls.quiet (by reads_within) fun _ _ _ _ _ _ => trivial) (fun _ _ => ?_) fun _ h => absurd trivial h
        exact SuccessPolls.call fun q w mid hspec => hspec.2 ready1
      · refine SuccessPolls.lift fun y hy accepted => ?_
        cases Result.ok_injective hy
        obtain ⟨_, h⟩ := accepted
        cases h
    · rcases r with ⟨v | e, c1⟩
      · exact absurd ⟨v, rfl⟩ bad
      · refine refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        rintro ⟨x, hx⟩
        cases hx

theorem inductive_instantiate_pis_success {own : Option InputId} {ck : check.Checker} {ty : U32}
    {values : Slice U32} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.instantiate_pis ck ty values) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.instantiate_pis.eq_body]
  refine BodySuccess.lift_bind fun it _ => ?_
  exact fun q w rest run => inductive_instantiate_pis_loop_success ready run

private theorem inductive_binder_locals_loop_success {own : Option InputId}
    {iter : core.ops.range.Range Usize} {ck : check.Checker} {ty : U32} {locals : alloc.vec.Vec U32}
    {q rest : Cursor pureSignature}
    {w : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.binder_locals_loop iter ck ty locals).eval
      (Twin.Body.Kernel.inductive.binder_locals_loop iter ck ty locals).entry q = .ok (w, rest)) :
    SuccessPolls own okResult (fun r => r.2.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.binder_locals_loop.eq_body] at run
  let spec (_ : Unit) (p : core.ops.range.Range Usize × check.Checker × U32 × alloc.vec.Vec U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.1.en.aborted = false → SuccessPolls own okResult (fun r => r.2.en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, ck, ty, locals) q w rest run).2 ready
  intro _ ⟨it, c, tyA, ls⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own okResult (fun r => r.2.en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | _, it1⟩
  · refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used piRun legal cut =>
      checker_pi_success_control readyC legal piRun cut) (fun r ready1 => ?_) fun r bad => ?_
    · rcases r with ⟨⟨binder, a, b⟩ | e, c1⟩
      · refine SuccessPolls.bind hpre (SuccessPolls.ofBody (inductive_unannotated_success ready1))
          (fun r ready2 => ?_) fun _ h => absurd trivial h
        rcases r with ⟨a1, c2⟩
        refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used clRun legal cut =>
          checker_checked_local_success_control (by exact ready2) legal clRun cut) (fun r ready3 => ?_) fun r bad => ?_
        · rcases r with ⟨val1 | e1, c3⟩
          · refine SuccessPolls.lift_bind fun _ _ => ?_
            refine SuccessPolls.quiet_bind hpre (by reads_within) fun _ => ?_
            exact SuccessPolls.call fun q w mid hspec => hspec.2 ready3
          · refine SuccessPolls.lift fun y hy accepted => ?_
            cases Result.ok_injective hy
            obtain ⟨_, h⟩ := accepted
            cases h
        · rcases r with ⟨v | e1, c3⟩
          · exact absurd ⟨v, rfl⟩ bad
          · refine refuses_lift fun y hy => ?_
            cases Result.ok_injective hy
            rintro ⟨x, hx⟩
            cases hx
      · refine SuccessPolls.lift fun y hy accepted => ?_
        cases Result.ok_injective hy
        obtain ⟨_, h⟩ := accepted
        cases h
    · rcases r with ⟨v | e, c1⟩
      · exact absurd ⟨v, rfl⟩ bad
      · refine refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        rintro ⟨x, hx⟩
        cases hx

theorem inductive_binder_locals_success {own : Option InputId} {ck : check.Checker} {ty : U32} {n : Usize}
    (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.binder_locals ck ty n) okResult (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.binder_locals.eq_body]
  exact fun q w rest run => inductive_binder_locals_loop_success ready run

private def indexStepAccept : IndexStep → Prop := Sum.elim okResult fun _ => True

private theorem inductive_index_locals_loop_success {own : Option InputId}
    {ck : check.Checker} {ty : U32} {indices : alloc.vec.Vec U32} {ev : env.Environment} {cx : synthetic.Context}
    {q rest : Cursor pureSignature}
    {w : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.index_locals_loop ck ty indices ev cx).eval
      (Twin.Body.Kernel.inductive.index_locals_loop ck ty indices ev cx).entry q = .ok (w, rest)) :
    SuccessPolls own okResult (fun r => r.2.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.index_locals_loop.eq_body] at run
  let spec (_ : Unit) (p : check.Checker × U32 × alloc.vec.Vec U32 × env.Environment × synthetic.Context)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.1.en.aborted = false → SuccessPolls own okResult (fun r => r.2.en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (ck, ty, indices, ev, cx) q w rest run).2 ready
  intro _ ⟨c, tyA, is, evA, cxA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own okResult (fun r => r.2.en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used wRun legal cut =>
    checker_whnf_success_control readyC legal wRun cut) (fun r ready1 => ?_) fun r bad => ?_
  · rcases r with ⟨val | e1, c1⟩
    · refine SuccessPolls.bind (accept₁ := indexStepAccept)
        (ready₁ := fun s => (indexStepChecker s).en.aborted = false) hpre ?_ (fun s ready2 => ?_) fun s bad => ?_
      · refine SuccessPolls.lift_bind fun _ _ => ?_
        refine SuccessPolls.quiet_bind hpre (by reads_within) fun nv => ?_
        cases nv with
        | Pi a b =>
          refine SuccessPolls.bind hpre (SuccessPolls.ofBody (inductive_unannotated_success ready1))
            (fun r ready2 => ?_) fun _ h => absurd trivial h
          rcases r with ⟨a1, c2⟩
          refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used clRun legal cut =>
            checker_checked_local_success_control (by exact ready2) legal clRun cut) (fun r ready3 => ?_) fun r bad => ?_
          · rcases r with ⟨val1 | e2, c3⟩
            · refine SuccessPolls.lift_bind fun _ _ => ?_
              refine SuccessPolls.quiet_bind hpre (by reads_within) fun _ => ?_
              exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact ready3
            · exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact ready3
          · rcases r with ⟨v | e2, c3⟩
            · exact absurd ⟨v, rfl⟩ bad
            · refine refuses_lift fun y hy => ?_
              cases Result.ok_injective hy
              rintro ⟨x, hx⟩
              cases hx
        | _ => exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact ready1
      · rcases s with p | ⟨c2, i, v, e2, c3⟩
        · exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact ready2
        · exact SuccessPolls.call fun q w mid hspec => hspec.2 ready2
      · rcases s with p | t
        · exact refuses_lift fun y hy => by cases Result.ok_injective hy; exact bad
        · exact absurd trivial bad
    · refine SuccessPolls.lift_bind fun s hs => ?_
      cases Result.ok_injective hs
      refine SuccessPolls.lift fun y hy accepted => ?_
      cases Result.ok_injective hy
      obtain ⟨_, h⟩ := accepted
      cases h
  · rcases r with ⟨v | e1, c1⟩
    · exact absurd ⟨v, rfl⟩ bad
    · refine refuses_lift_bind fun s hs => ?_
      cases Result.ok_injective hs
      refine refuses_lift fun y hy => ?_
      cases Result.ok_injective hy
      rintro ⟨x, hx⟩
      cases hx

theorem inductive_index_locals_success {own : Option InputId} {ck : check.Checker} {ty : U32}
    (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.index_locals ck ty) okResult (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.index_locals.eq_body]
  exact fun q w rest run => inductive_index_locals_loop_success ready run

theorem inductive_motive_info_success {own : Option InputId} {ck : check.Checker} {i : inductive.Ind}
    {params levels : Slice U32} {elim : U32} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.motive_info ck i params levels elim) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.motive_info.eq_body]
  refine BodySuccess.bind (inductive_instantiate_pis_success ready) (fun r ready1 => ?_) fun r bad => ?_
  · rcases r with ⟨val | e, c1⟩
    · refine BodySuccess.bind (inductive_index_locals_success ready1) (fun r ready2 => ?_) fun r bad => ?_
      · rcases r with ⟨val1 | e1, c2⟩
        · refine BodySuccess.dite (fun hne => ?_) (fun hne => ?_)
          · refine BodySuccess.lift fun x hx accepted => ?_
            obtain ⟨_, _, hx⟩ := bind_eq_ok hx
            cases Result.ok_injective hx
            obtain ⟨_, h⟩ := accepted
            cases h
          · refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
            refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
            refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
            refine BodySuccess.bind (BodySuccess.checker fun q v ck' rest used clRun legal cut =>
              checker_checked_local_success_control (by exact ready2) legal clRun cut) (fun r ready3 => ?_) fun r bad => ?_
            · rcases r with ⟨val2 | e2, c3⟩
              · refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
                refine BodySuccess.lift_bind fun _ _ => ?_
                refine BodySuccess.bind (checker_bind_success (by exact ready3)) (fun r ready4 => ?_) fun _ h => absurd trivial h
                refine BodySuccess.bind (checker_bind_success (by exact ready4)) (fun r ready5 => ?_) fun _ h => absurd trivial h
                refine BodySuccess.bind (BodySuccess.checker fun q v ck' rest used clRun legal cut =>
                  checker_checked_local_success_control (by exact ready5) legal clRun cut) (fun r ready6 => ?_) fun r bad => ?_
                · rcases r with ⟨val3 | e3, c6⟩
                  all_goals exact BodySuccess.lift fun x hx _ => by cases Result.ok_injective hx; exact ready6
                · rcases r with ⟨v | e3, c6⟩
                  · exact absurd ⟨v, rfl⟩ bad
                  · refine BodyRefuses.lift fun y hy => ?_
                    cases Result.ok_injective hy
                    rintro ⟨x, hx⟩
                    cases hx
              · refine BodySuccess.lift fun x hx accepted => ?_
                cases Result.ok_injective hx
                obtain ⟨_, h⟩ := accepted
                cases h
            · rcases r with ⟨v | e2, c3⟩
              · exact absurd ⟨v, rfl⟩ bad
              · refine BodyRefuses.lift fun y hy => ?_
                cases Result.ok_injective hy
                rintro ⟨x, hx⟩
                cases hx
        · refine BodySuccess.lift fun x hx accepted => ?_
          cases Result.ok_injective hx
          obtain ⟨_, h⟩ := accepted
          cases h
      · rcases r with ⟨v | e1, c2⟩
        · exact absurd ⟨v, rfl⟩ bad
        · refine BodyRefuses.lift fun y hy => ?_
          cases Result.ok_injective hy
          rintro ⟨x, hx⟩
          cases hx
    · refine BodySuccess.lift fun x hx accepted => ?_
      cases Result.ok_injective hx
      obtain ⟨_, h⟩ := accepted
      cases h
  · rcases r with ⟨v | e, c1⟩
    · exact absurd ⟨v, rfl⟩ bad
    · refine BodyRefuses.lift fun y hy => ?_
      cases Result.ok_injective hy
      rintro ⟨x, hx⟩
      cases hx

private theorem inductive_motive_infos_loop_success {own : Option InputId}
    {params levels : Slice U32} {iter : core.slice.iter.Iter inductive.Ind} {ck : check.Checker} {elim : U32}
    {infos : alloc.vec.Vec inductive.Info} {q rest : Cursor pureSignature}
    {w : core.result.Result (alloc.vec.Vec inductive.Info) (error_ast.Error error.Diagnostic) × check.Checker}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.motive_infos_loop params levels iter ck elim infos).eval
      (Twin.Body.Kernel.inductive.motive_infos_loop params levels iter ck elim infos).entry q = .ok (w, rest)) :
    SuccessPolls own okResult (fun r => r.2.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.motive_infos_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice U32 × Slice U32 × core.slice.iter.Iter inductive.Ind × check.Checker × U32 ×
        alloc.vec.Vec inductive.Info)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec inductive.Info) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.2.2.1.en.aborted = false → SuccessPolls own okResult (fun r => r.2.en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (params, levels, iter, ck, elim, infos) q w rest run).2 ready
  intro _ ⟨ps, ls, it, c, el, is⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own okResult (fun r => r.2.en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | i, it1⟩
  · refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.bind hpre (SuccessPolls.ofBody (inductive_motive_info_success readyC)) (fun r ready1 => ?_)
      fun r bad => ?_
    · rcases r with ⟨val | e, c1⟩
      · refine SuccessPolls.lift_bind fun _ _ => ?_
        exact SuccessPolls.call fun q w mid hspec => hspec.2 ready1
      · refine SuccessPolls.lift fun y hy accepted => ?_
        cases Result.ok_injective hy
        obtain ⟨_, h⟩ := accepted
        cases h
    · rcases r with ⟨v | e, c1⟩
      · exact absurd ⟨v, rfl⟩ bad
      · refine refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        rintro ⟨x, hx⟩
        cases hx

theorem inductive_motive_infos_success {own : Option InputId} {ck : check.Checker} {inds : Slice inductive.Ind}
    {params levels : Slice U32} {elim : U32} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.motive_infos ck inds params levels elim) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.motive_infos.eq_body]
  refine BodySuccess.lift_bind fun it _ => ?_
  exact fun q w rest run => inductive_motive_infos_loop_success ready run

private theorem inductive_recursors_rule_loop_success {own : Option InputId}
    {self : inductive.Recursors} {iter : core.slice.iter.Iter RecField} {ck : check.Checker}
    {ihs : alloc.vec.Vec U32} {q rest : Cursor pureSignature} {w : check.Checker × alloc.vec.Vec U32}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.Recursors.rule_loop self iter ck ihs).eval
      (Twin.Body.Kernel.inductive.Recursors.rule_loop self iter ck ihs).entry q = .ok (w, rest)) :
    SuccessPolls own (fun _ => True) (fun r => r.1.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.Recursors.rule_loop.eq_body] at run
  let spec (_ : Unit) (p : inductive.Recursors × core.slice.iter.Iter RecField × check.Checker × alloc.vec.Vec U32)
      (start : Cursor pureSignature) (out : check.Checker × alloc.vec.Vec U32) (finish : Cursor pureSignature) :
      Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.2.1.en.aborted = false → SuccessPolls own (fun _ => True) (fun r => r.1.en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (self, iter, ck, ihs) q w rest run).2 ready
  intro _ ⟨sf, it, c, hs⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own (fun _ => True) (fun r => r.1.en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | ⟨f, j, is, xs⟩, it1⟩
  · refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.lift_bind fun _ _ => ?_
    iterate 7 refine SuccessPolls.quiet_bind hpre (by reads_within) fun _ => ?_
    refine SuccessPolls.bind hpre (SuccessPolls.ofBody (checker_bind_success (by exact readyC)))
      (fun r ready1 => ?_) fun _ h => absurd trivial h
    refine SuccessPolls.lift_bind fun _ _ => ?_
    exact SuccessPolls.call fun q w mid hspec => hspec.2 ready1

theorem inductive_recursors_rule_success {own : Option InputId} {self : inductive.Recursors} {ck : check.Checker}
    {ctor : U32} {fields : Slice U32} {recursive : Slice RecField} {minor : U32} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.Recursors.rule self ck ctor fields recursive minor) (fun _ => True)
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.Recursors.rule.eq_body]
  refine BodySuccess.lift_bind fun it _ => ?_
  refine BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun r => r.1.en.aborted = false)
    (fun q w rest run => inductive_recursors_rule_loop_success ready run) (fun r ready1 => ?_)
    fun _ h => absurd trivial h
  rcases r with ⟨c, ihs⟩
  refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
  refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
  refine BodySuccess.bind (checker_bind_success (by exact ready1)) (fun r ready2 => ?_) fun _ h => absurd trivial h
  refine BodySuccess.bind (checker_bind_success ready2) (fun r ready3 => ?_) fun _ h => absurd trivial h
  refine BodySuccess.bind (checker_bind_success ready3) (fun r ready4 => ?_) fun _ h => absurd trivial h
  refine BodySuccess.bind (checker_bind_success ready4) (fun r ready5 => ?_) fun _ h => absurd trivial h
  exact BodySuccess.lift fun x hx _ => by cases Result.ok_injective hx; exact ready5

private theorem inductive_recursors_rules_loop_success {own : Option InputId}
    {self : inductive.Recursors}
    {iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ctor)
      (core.slice.iter.Iter (alloc.vec.Vec U32 × alloc.vec.Vec RecField))}
    {b : Bool} {ck : check.Checker} {induct : U32} {first : Usize} {rules : alloc.vec.Vec env.Rule}
    {q rest : Cursor pureSignature} {w : alloc.vec.Vec env.Rule × check.Checker}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.Recursors.rules_loop self iter b ck induct first rules).eval
      (Twin.Body.Kernel.inductive.Recursors.rules_loop self iter b ck induct first rules).entry q = .ok (w, rest)) :
    SuccessPolls own (fun _ => True) (fun r => r.2.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.Recursors.rules_loop.eq_body] at run
  let spec (_ : Unit) (p : inductive.Recursors × core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ctor)
        (core.slice.iter.Iter (alloc.vec.Vec U32 × alloc.vec.Vec RecField)) × Bool × check.Checker × U32 × Usize ×
        alloc.vec.Vec env.Rule)
      (start : Cursor pureSignature) (out : alloc.vec.Vec env.Rule × check.Checker) (finish : Cursor pureSignature) :
      Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.2.2.1.en.aborted = false →
        SuccessPolls own (fun _ => True) (fun r => r.2.en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (self, iter, b, ck, induct, first, rules) q w rest run).2 ready
  intro _ ⟨sf, it, bA, c, ind, fst, rs⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own (fun _ => True) (fun r => r.2.en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | ⟨ctor, fields, recursive⟩, it1⟩
  · refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.dite (fun hne => ?_) (fun hne => ?_)
    · exact SuccessPolls.call fun q w mid hspec => hspec.2 readyC
    · refine SuccessPolls.lift_bind fun _ _ => ?_
      refine SuccessPolls.lift_bind fun _ _ => ?_
      refine SuccessPolls.bind hpre (SuccessPolls.ofBody (inductive_recursors_rule_success readyC))
        (fun r ready1 => ?_) fun _ h => absurd trivial h
      refine SuccessPolls.lift_bind fun _ _ => ?_
      exact SuccessPolls.call fun q w mid hspec => hspec.2 ready1

theorem inductive_recursors_rules_success {own : Option InputId} {self : inductive.Recursors} {ck : check.Checker}
    {induct : U32} {ctors : Slice inductive.Ctor} {ctorArgs : Slice (alloc.vec.Vec U32 × alloc.vec.Vec RecField)}
    {first : Usize} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.Recursors.rules self ck induct ctors ctorArgs first) (fun _ => True)
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.Recursors.rules.eq_body]
  refine BodySuccess.lift_bind fun _ _ => ?_
  refine BodySuccess.lift_bind fun _ _ => ?_
  exact fun q w rest run => inductive_recursors_rules_loop_success ready run

private theorem inductive_recursors_declarations_loop_success {own : Option InputId}
    {self : inductive.Recursors} {inds : Slice inductive.Ind} {infos : Slice inductive.Info}
    {ctors : Slice inductive.Ctor} {ctorArgs : Slice (alloc.vec.Vec U32 × alloc.vec.Vec RecField)}
    {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind)} {b : Bool}
    {ck : check.Checker} {generated : alloc.vec.Vec env.Decl} {minorIdx : Usize}
    {q rest : Cursor pureSignature} {w : alloc.vec.Vec env.Decl × check.Checker}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.Recursors.declarations_loop self inds infos ctors ctorArgs iter b ck generated
      minorIdx).eval (Twin.Body.Kernel.inductive.Recursors.declarations_loop self inds infos ctors ctorArgs iter b ck
        generated minorIdx).entry q = .ok (w, rest)) :
    SuccessPolls own (fun _ => True) (fun r => r.2.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.Recursors.declarations_loop.eq_body] at run
  let spec (_ : Unit) (p : inductive.Recursors × Slice inductive.Ind × Slice inductive.Info × Slice inductive.Ctor ×
        Slice (alloc.vec.Vec U32 × alloc.vec.Vec RecField) ×
        core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind) × Bool × check.Checker ×
        alloc.vec.Vec env.Decl × Usize)
      (start : Cursor pureSignature) (out : alloc.vec.Vec env.Decl × check.Checker) (finish : Cursor pureSignature) :
      Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.2.2.2.2.2.2.1.en.aborted = false →
        SuccessPolls own (fun _ => True) (fun r => r.2.en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (self, inds, infos, ctors, ctorArgs, iter, b, ck, generated,
    minorIdx) q w rest run).2 ready
  intro _ ⟨sf, is, ifs, cs, cas, it, bA, c, gen, mi⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own (fun _ => True) (fun r => r.2.en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | ⟨idx, i⟩, it1⟩
  · refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.lift_bind fun _ _ => ?_
    refine SuccessPolls.quiet_bind hpre (by reads_within) fun _ => ?_
    refine SuccessPolls.quiet_bind hpre (by reads_within) fun _ => ?_
    refine SuccessPolls.lift_bind fun _ _ => ?_
    refine SuccessPolls.bind hpre (SuccessPolls.ofBody (checker_bind_success (by exact readyC)))
      (fun r ready1 => ?_) fun _ h => absurd trivial h
    refine SuccessPolls.bind hpre (SuccessPolls.ofBody (checker_bind_success ready1))
      (fun r ready2 => ?_) fun _ h => absurd trivial h
    refine SuccessPolls.bind hpre (SuccessPolls.ofBody (checker_bind_success ready2))
      (fun r ready3 => ?_) fun _ h => absurd trivial h
    refine SuccessPolls.bind hpre (SuccessPolls.ofBody (checker_bind_success ready3))
      (fun r ready4 => ?_) fun _ h => absurd trivial h
    refine SuccessPolls.bind hpre (SuccessPolls.ofBody (checker_bind_success ready4))
      (fun r ready5 => ?_) fun _ h => absurd trivial h
    refine SuccessPolls.bind hpre (SuccessPolls.ofBody (inductive_recursors_rules_success ready5))
      (fun r ready6 => ?_) fun _ h => absurd trivial h
    iterate 5 refine SuccessPolls.lift_bind fun _ _ => ?_
    exact SuccessPolls.call fun q w mid hspec => hspec.2 ready6

theorem inductive_recursors_declarations_success {own : Option InputId} {self : inductive.Recursors}
    {ck : check.Checker} {inds : Slice inductive.Ind} {infos : Slice inductive.Info} {ctors : Slice inductive.Ctor}
    {ctorArgs : Slice (alloc.vec.Vec U32 × alloc.vec.Vec RecField)} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.Recursors.declarations self ck inds infos ctors ctorArgs)
      (fun _ => True) (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.Recursors.declarations.eq_body]
  refine BodySuccess.lift_bind fun _ _ => ?_
  refine BodySuccess.lift_bind fun _ _ => ?_
  exact fun q w rest run => inductive_recursors_declarations_loop_success ready run

private def minorAccept : MinorOut → Prop := Sum.elim okResult fun _ => True

private def minorStepAccept : MinorStep → Prop := Sum.elim okResult fun _ => True

private def minorFieldAccept : Sum MinorNext MinorFail → Prop := Sum.elim (fun _ => True) okResult

private def minorShapeAccept : Sum MinorFail MinorNext → Prop := Sum.elim okResult fun _ => True

private theorem inductive_minor_premise_loop_success {own : Option InputId}
    {inds : Slice inductive.Ind} {params levels motives : Slice U32} {ck : check.Checker} {c1 : inductive.Ctor}
    {fields : alloc.vec.Vec U32} {ret : U32} {idx : Usize} {is : alloc.vec.Vec U32} {cf cv cv1 mt mt1 : U32}
    {ihs : alloc.vec.Vec U32} {recursive : alloc.vec.Vec RecField} {opened : alloc.vec.Vec U32} {s : Slice U32}
    {iter : MinorZip} {i : U32} {s1 : Str} {s2 : Slice scope_backend.PackedNode} {s3 : Slice (Array U32 2#usize)}
    {s4 : Slice env.DeclMeta} {e : env.Environment} {c2 : synthetic.Context} {s5 : Slice scope_backend.PackedNode}
    {s6 : Slice (Array U32 2#usize)} {s7 : Slice env.DeclMeta} {e1 : env.Environment} {c3 : synthetic.Context}
    {q rest : Cursor pureSignature} {w : MinorOut}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.minor_premise_loop inds params levels motives ck c1 fields ret idx is cf cv cv1
      mt mt1 ihs recursive opened s iter i s1 s2 s3 s4 e c2 s5 s6 s7 e1 c3).eval
      (Twin.Body.Kernel.inductive.minor_premise_loop inds params levels motives ck c1 fields ret idx is cf cv cv1 mt
        mt1 ihs recursive opened s iter i s1 s2 s3 s4 e c2 s5 s6 s7 e1 c3).entry q = .ok (w, rest)) :
    SuccessPolls own minorAccept (fun w => (minorChecker w).en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.minor_premise_loop.eq_body] at run
  let spec (_ : Unit) (p : MinorArgs) (start : Cursor pureSignature) (out : MinorOut)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.2.2.2.1.en.aborted = false →
        SuccessPolls own minorAccept (fun w => (minorChecker w).en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (inds, params, levels, motives, ck, c1, fields, ret, idx, is, cf,
    cv, cv1, mt, mt1, ihs, recursive, opened, s, iter, i, s1, s2, s3, s4, e, c2, s5, s6, s7, e1, c3) q w rest run).2
    ready
  intro _ ⟨inds, params, levels, motives, c, c1, fields, ret, idx, is, cf, cv, cv1, mt, mt1, ihs, recursive, opened,
    s, iter, i, s1, s2, s3, s4, e, c2, s5, s6, s7, e1, c3⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own minorAccept (fun w => (minorChecker w).en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  obtain ⟨o, iter1⟩ := x
  refine SuccessPolls.bind (accept₁ := minorStepAccept) (ready₁ := fun s => (minorStepChecker s).en.aborted = false)
    hpre ?_ (fun s8 ready8 => ?_) fun s8 bad8 => ?_
  · rcases o with _ | ⟨f, shape⟩
    · refine SuccessPolls.bind hpre (SuccessPolls.ofBody (checker_bind_success readyC)) (fun r ready1 => ?_)
        fun _ h => absurd trivial h
      refine SuccessPolls.bind hpre (SuccessPolls.ofBody (checker_bind_success ready1)) (fun r ready2 => ?_)
        fun _ h => absurd trivial h
      refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used clRun legal cut =>
        checker_checked_local_success_control ready2 legal clRun cut) (fun r ready3 => ?_) fun r bad => ?_
      · rcases r with ⟨val | e2, k3⟩
        all_goals exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact ready3
      · rcases r with ⟨v | e2, k3⟩
        · exact absurd ⟨v, rfl⟩ bad
        · refine refuses_lift fun y hy => ?_
          cases Result.ok_injective hy
          rintro ⟨x, hx⟩
          cases hx
    · refine SuccessPolls.bind (accept₁ := minorFieldAccept)
        (ready₁ := fun s => (minorFieldChecker s).en.aborted = false) hpre ?_ (fun s9 ready9 => ?_)
        fun s9 bad9 => ?_
      · rcases shape with _ | ⟨shape1, nargs⟩
        · exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact readyC
        · refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used telRun legal cut =>
            checker_telescope_minor_premise_success_control readyC legal telRun cut) (fun r ready1 => ?_)
            fun r bad => ?_
          · rcases r with ⟨⟨values, family⟩ | e2, k⟩
            · refine SuccessPolls.bind (accept₁ := minorShapeAccept)
                (ready₁ := fun s => (minorShapeChecker s).en.aborted = false) hpre ?_ (fun s10 ready10 => ?_)
                fun s10 bad10 => ?_
              · refine SuccessPolls.lift_bind fun _ _ => ?_
                refine SuccessPolls.bind (accept₁ := minorShapeAccept)
                  (ready₁ := fun s => (minorShapeChecker s).en.aborted = false) hpre ?_ (fun s11 ready11 => ?_)
                  fun s11 bad11 => ?_
                · refine SuccessPolls.dite (fun hne => ?_) (fun hne => ?_)
                  · refine SuccessPolls.lift fun y hy _ => ?_
                    obtain ⟨_, _, hy⟩ := bind_eq_ok hy
                    cases Result.ok_injective hy
                    exact ready1
                  · refine SuccessPolls.lift_bind fun _ _ => ?_
                    refine SuccessPolls.lift_bind fun _ _ => ?_
                    refine SuccessPolls.bind (accept₁ := fun _ => True) (ready₁ := fun r => r.2.en.aborted = false)
                      hpre (SuccessPolls.quiet (by reads_within) fun q r rest appRun _ _ =>
                        (congrArg (fun c : check.Checker => c.en.aborted = false) (ctor_ind_app_same appRun)).mpr
                          ready1) (fun r ready2 => ?_) fun _ h => absurd trivial h
                    rcases r with ⟨o1, k1⟩
                    refine SuccessPolls.lift_bind fun r1 _ => ?_
                    refine SuccessPolls.bind (accept₁ := minorShapeAccept)
                      (ready₁ := fun s => (minorShapeChecker s).en.aborted = false) hpre ?_ (fun s13 ready13 => ?_)
                      fun s13 bad13 => ?_
                    · rcases r1 with ⟨idx1, is1⟩ | e2
                      · refine SuccessPolls.lift_bind fun _ _ => ?_
                        iterate 3 refine SuccessPolls.quiet_bind hpre (by reads_within) fun _ => ?_
                        refine SuccessPolls.bind hpre (SuccessPolls.ofBody (checker_bind_success (by exact ready2)))
                          (fun r ready3 => ?_) fun _ h => absurd trivial h
                        refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used clRun legal cut =>
                          checker_checked_local_success_control ready3 legal clRun cut) (fun r ready4 => ?_)
                          fun r bad => ?_
                        · rcases r with ⟨val2 | e3, k3⟩
                          · refine SuccessPolls.lift fun y hy _ => ?_
                            obtain ⟨_, _, hy⟩ := bind_eq_ok hy
                            obtain ⟨_, _, hy⟩ := bind_eq_ok hy
                            cases Result.ok_injective hy
                            exact ready4
                          · exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact ready4
                        · rcases r with ⟨v | e3, k3⟩
                          · exact absurd ⟨v, rfl⟩ bad
                          · refine refuses_lift fun y hy => ?_
                            cases Result.ok_injective hy
                            rintro ⟨x, hx⟩
                            cases hx
                      · refine SuccessPolls.lift fun y hy _ => ?_
                        obtain ⟨_, _, hy⟩ := bind_eq_ok hy
                        cases Result.ok_injective hy
                        exact ready2
                    · refine SuccessPolls.lift fun y hy _ => ?_
                      rcases s13 with p | t
                      all_goals
                        cases Result.ok_injective hy
                        exact ready13
                    · refine refuses_lift fun y hy => ?_
                      rcases s13 with p | t
                      all_goals
                        cases Result.ok_injective hy
                        exact bad13
                · refine SuccessPolls.lift fun y hy _ => ?_
                  rcases s11 with p | t
                  all_goals
                    cases Result.ok_injective hy
                    exact ready11
                · refine refuses_lift fun y hy => ?_
                  rcases s11 with p | t
                  all_goals
                    cases Result.ok_injective hy
                    exact bad11
              · refine SuccessPolls.lift fun y hy _ => ?_
                rcases s10 with p | t
                all_goals
                  cases Result.ok_injective hy
                  exact ready10
              · refine refuses_lift fun y hy => ?_
                rcases s10 with p | t
                all_goals
                  cases Result.ok_injective hy
                  exact bad10
            · refine SuccessPolls.lift_bind fun s10 hs => ?_
              cases Result.ok_injective hs
              refine SuccessPolls.lift fun y hy accepted => ?_
              cases Result.ok_injective hy
              obtain ⟨_, h⟩ := accepted
              cases h
          · rcases r with ⟨v | e2, k⟩
            · exact absurd ⟨v, rfl⟩ bad
            · refine refuses_lift_bind fun s10 hs => ?_
              cases Result.ok_injective hs
              refine refuses_lift fun y hy => ?_
              cases Result.ok_injective hy
              rintro ⟨x, hx⟩
              cases hx
      · rcases s9 with ⟨k, ihs1, rec1, iter2, f1⟩ | p
        · refine SuccessPolls.lift fun y hy _ => ?_
          obtain ⟨_, _, hy⟩ := bind_eq_ok hy
          cases Result.ok_injective hy
          exact ready9
        · exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact ready9
      · rcases s9 with t | p
        · exact absurd trivial bad9
        · exact refuses_lift fun y hy => by cases Result.ok_injective hy; exact bad9
  · rcases s8 with p | t | t
    · exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact ready8
    · exact SuccessPolls.call fun q w mid hspec => hspec.2 ready8
    · exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact ready8
  · rcases s8 with p | t | t
    · exact refuses_lift fun y hy => by cases Result.ok_injective hy; exact bad8
    · exact absurd trivial bad8
    · exact absurd trivial bad8

theorem inductive_minor_premise_success {own : Option InputId} {ck : check.Checker} {c : inductive.Ctor}
    {shapes : Slice (Option (U32 × Usize))} {inds : Slice inductive.Ind} {params levels motives : Slice U32}
    (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.minor_premise ck c shapes inds params levels motives) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.minor_premise.eq_body]
  refine BodySuccess.bind (inductive_ctor_fields_success ready) (fun r ready1 => ?_) fun r bad => ?_
  · rcases r with ⟨⟨fields, ret⟩ | e, c1⟩
    · refine BodySuccess.dite (fun hne => ?_) (fun hne => ?_)
      · refine BodySuccess.lift fun x hx accepted => ?_
        obtain ⟨_, _, hx⟩ := bind_eq_ok hx
        cases Result.ok_injective hx
        obtain ⟨_, h⟩ := accepted
        cases h
      · refine BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun r => r.2.en.aborted = false)
          (fun q r rest appRun _ _ => ⟨allFalsePolls_of_quiet (by reads_within) appRun,
            (congrArg (fun c : check.Checker => c.en.aborted = false) (ctor_ind_app_same appRun)).mpr ready1⟩)
          (fun r ready2 => ?_) fun _ h => absurd trivial h
        rcases r with ⟨o, c2⟩
        refine BodySuccess.lift_bind fun r1 _ => ?_
        rcases r1 with ⟨idx, is⟩ | e1
        · iterate 3 refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
          refine BodySuccess.lift_bind fun _ _ => ?_
          iterate 2 refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
          iterate 3 refine BodySuccess.lift_bind fun _ _ => ?_
          refine BodySuccess.bind (accept₁ := minorAccept) (ready₁ := fun w => (minorChecker w).en.aborted = false)
            (fun q w rest loopRun => inductive_minor_premise_loop_success (by exact ready2) loopRun)
            (fun s ready3 => ?_) fun s bad => ?_
          · refine BodySuccess.lift fun x hx _ => ?_
            rcases s with p | ⟨i4, v, c3⟩
            all_goals
              cases Result.ok_injective hx
              exact ready3
          · refine BodyRefuses.lift fun y hy => ?_
            rcases s with p | ⟨i4, v, c3⟩
            · cases Result.ok_injective hy
              exact bad
            · exact absurd trivial bad
        · refine BodySuccess.lift fun x hx accepted => ?_
          obtain ⟨_, _, hx⟩ := bind_eq_ok hx
          cases Result.ok_injective hx
          obtain ⟨_, h⟩ := accepted
          cases h
    · refine BodySuccess.lift fun x hx accepted => ?_
      cases Result.ok_injective hx
      obtain ⟨_, h⟩ := accepted
      cases h
  · rcases r with ⟨v | e, c1⟩
    · exact absurd ⟨v, rfl⟩ bad
    · refine BodyRefuses.lift fun y hy => ?_
      cases Result.ok_injective hy
      rintro ⟨x, hx⟩
      cases hx

private theorem inductive_minor_premises_loop_success {own : Option InputId}
    {inds : Slice inductive.Ind} {params levels motives : Slice U32} {iter : MinorsZip} {ck : check.Checker}
    {minors : alloc.vec.Vec U32} {ctorArgs : alloc.vec.Vec (alloc.vec.Vec U32 × alloc.vec.Vec RecField)}
    {q rest : Cursor pureSignature}
    {w : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec U32 × alloc.vec.Vec RecField))
      (error_ast.Error error.Diagnostic) × check.Checker}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.minor_premises_loop inds params levels motives iter ck minors ctorArgs).eval
      (Twin.Body.Kernel.inductive.minor_premises_loop inds params levels motives iter ck minors ctorArgs).entry q =
        .ok (w, rest)) :
    SuccessPolls own okResult (fun r => r.2.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.minor_premises_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice inductive.Ind × Slice U32 × Slice U32 × Slice U32 × MinorsZip × check.Checker ×
        alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec U32 × alloc.vec.Vec RecField))
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec U32 × alloc.vec.Vec RecField))
        (error_ast.Error error.Diagnostic) × check.Checker) (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.2.2.2.2.1.en.aborted = false →
        SuccessPolls own okResult (fun r => r.2.en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (inds, params, levels, motives, iter, ck, minors, ctorArgs) q w rest
    run).2 ready
  intro _ ⟨is, ps, ls, ms, it, c, mns, cas⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own okResult (fun r => r.2.en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | ⟨ctor, sh⟩, it1⟩
  · refine SuccessPolls.lift fun y hy _ => ?_
    cases Result.ok_injective hy
    exact readyC
  · refine SuccessPolls.bind hpre (SuccessPolls.ofBody (inductive_minor_premise_success readyC))
      (fun r ready1 => ?_) fun r bad => ?_
    · rcases r with ⟨⟨minor, fields, recursive⟩ | e, c1⟩
      · refine SuccessPolls.lift_bind fun _ _ => ?_
        refine SuccessPolls.lift_bind fun _ _ => ?_
        exact SuccessPolls.call fun q w mid hspec => hspec.2 ready1
      · refine SuccessPolls.lift fun y hy accepted => ?_
        cases Result.ok_injective hy
        obtain ⟨_, h⟩ := accepted
        cases h
    · rcases r with ⟨v | e, c1⟩
      · exact absurd ⟨v, rfl⟩ bad
      · refine refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        rintro ⟨x, hx⟩
        cases hx

theorem inductive_minor_premises_success {own : Option InputId} {ck : check.Checker} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))} {inds : Slice inductive.Ind}
    {params levels motives : Slice U32} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.minor_premises ck ctors shapes inds params levels motives) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.minor_premises.eq_body]
  refine BodySuccess.lift_bind fun _ _ => ?_
  refine BodySuccess.lift_bind fun _ _ => ?_
  exact fun q w rest run => inductive_minor_premises_loop_success ready run

theorem inductive_recursor_declarations_success {own : Option InputId} {ck : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))} {recnames recps levels : Slice U32} {k : Bool}
    {elim : U32} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.recursor_declarations ck inds ctors shapes recnames recps levels k elim)
      okResult (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.recursor_declarations.eq_body]
  refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
  iterate 2 refine BodySuccess.lift_bind fun _ _ => ?_
  refine BodySuccess.bind (inductive_binder_locals_success (by exact ready)) (fun r ready1 => ?_) fun r bad => ?_
  · rcases r with ⟨val | e, c1⟩
    · refine BodySuccess.bind (inductive_motive_infos_success ready1) (fun r ready2 => ?_) fun r bad => ?_
      · rcases r with ⟨val1 | e1, c2⟩
        · iterate 3 refine BodySuccess.lift_bind fun _ _ => ?_
          refine BodySuccess.bind (inductive_minor_premises_success ready2) (fun r ready3 => ?_) fun r bad => ?_
          · rcases r with ⟨⟨minors, ctorArgs⟩ | e2, c3⟩
            · refine BodySuccess.bind (inductive_recursors_declarations_success ready3) (fun r ready4 => ?_)
                fun _ h => absurd trivial h
              exact BodySuccess.lift fun x hx _ => by cases Result.ok_injective hx; exact ready4
            · refine BodySuccess.lift fun x hx accepted => ?_
              cases Result.ok_injective hx
              obtain ⟨_, h⟩ := accepted
              cases h
          · rcases r with ⟨v | e2, c3⟩
            · exact absurd ⟨v, rfl⟩ bad
            · refine BodyRefuses.lift fun y hy => ?_
              cases Result.ok_injective hy
              rintro ⟨x, hx⟩
              cases hx
        · refine BodySuccess.lift fun x hx accepted => ?_
          cases Result.ok_injective hx
          obtain ⟨_, h⟩ := accepted
          cases h
      · rcases r with ⟨v | e1, c2⟩
        · exact absurd ⟨v, rfl⟩ bad
        · refine BodyRefuses.lift fun y hy => ?_
          cases Result.ok_injective hy
          rintro ⟨x, hx⟩
          cases hx
    · refine BodySuccess.lift fun x hx accepted => ?_
      cases Result.ok_injective hx
      obtain ⟨_, h⟩ := accepted
      cases h
  · rcases r with ⟨v | e, c1⟩
    · exact absurd ⟨v, rfl⟩ bad
    · refine BodyRefuses.lift fun y hy => ?_
      cases Result.ok_injective hy
      rintro ⟨x, hx⟩
      cases hx

/-- The fourth section of `generate_inner` (`inductive.rs`), from the checker's start to the end of
`recursor_declarations`, simulates the source at the source token of its checker. -/
theorem recursor_declarations_section_sim {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {st : nbe.Store} {ps : alloc.vec.Vec U32} {unsafe_ : Bool}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))} {recnames recps levels : Slice U32} {k : Bool}
    {elim : U32}
    (terms : TermsFlatWF t) (levelMap : Layered.Nbe.LevelMapFlatOK t.u) (names : ArenaWF ev.names)
    (decls : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK ev) (storeLevels : ArenaWF st.u.levels)
    (storeMap : Layered.Nbe.LevelMapFlatOK st.u) :
    BodySim own ((Twin.Body.Kernel.check.Checker.with_safety t ev ctx st ps unsafe_).bind fun ck =>
        Twin.Body.Kernel.inductive.recursor_declarations ck inds ctors shapes recnames recps levels k elim)
      (Aeneas.Std.bind (check.Checker.with_safety t ev ctx st ps unsafe_) fun ck =>
        inductive.recursor_declarations ck inds ctors shapes recnames recps levels k elim)
      (fun a b => ∃ tok, b = TokMap.tmap tok a ∧ EvalTransferWF a.2.en) := by
  refine BodySim.bind (R := fun ck b => ∃ tok, b = withTokenChecker tok ck ∧ EvalTransferWF ck.en)
    (fun q ck rest run legal _ => ?_) fun ck b hb => ?_
  · obtain ⟨tok, src, wf, -⟩ := checker_with_safety_entry terms levelMap names decls nameMap storeLevels storeMap
      legal run
    exact ⟨_, src, tok, rfl, wf⟩
  · obtain ⟨tok, rfl, wf⟩ := hb
    intro q w rest run legal hfalse
    obtain ⟨b, src, rfl, post⟩ := inductive_recursor_declarations_false_poll_sim tok wf q w rest run legal hfalse
    exact ⟨_, src, tok, rfl, post.1⟩

/-- The fourth section of `generate_inner` is accepted when `recursor_declarations` returns `Ok`: the checker starts
ready from a quiet start, and the section's polls answered `false`. -/
theorem recursor_declarations_section_success {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {st : nbe.Store} {ps : alloc.vec.Vec U32} {unsafe_ : Bool}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))} {recnames recps levels : Slice U32} {k : Bool}
    {elim : U32} (nameMap : NameMapFlatOK ev) :
    BodySuccess own ((Twin.Body.Kernel.check.Checker.with_safety t ev ctx st ps unsafe_).bind fun ck =>
        Twin.Body.Kernel.inductive.recursor_declarations ck inds ctors shapes recnames recps levels k elim)
      okResult (fun r => r.2.en.aborted = false) := by
  refine BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun ck : check.Checker => ck.en.aborted = false)
    (fun q ck rest run legal _ => ⟨allFalsePolls_of_quiet (by reads_within) run, ?_⟩)
    (fun ck ready => inductive_recursor_declarations_success ready) fun _ h => absurd trivial h
  obtain ⟨used, -, legalUsed, exact⟩ := eval_to_consumed _ legal run
  exact (checker_with_safety_sim (fun _ => nameMap) legalUsed exact).choose_spec.2.2.1.1

/-- An accepted fourth section of `generate_inner` is the source section at a source token, and leaves a ready
checker. -/
theorem recursor_declarations_section_accepted {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {st : nbe.Store} {ps : alloc.vec.Vec U32} {unsafe_ : Bool}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))} {recnames recps levels : Slice U32} {k : Bool}
    {elim : U32} {q rest : Cursor pureSignature}
    {w : core.result.Result (alloc.vec.Vec env.Decl) (error_ast.Error error.Diagnostic) × check.Checker}
    (terms : TermsFlatWF t) (levelMap : Layered.Nbe.LevelMapFlatOK t.u) (names : ArenaWF ev.names)
    (decls : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK ev) (storeLevels : ArenaWF st.u.levels)
    (storeMap : Layered.Nbe.LevelMapFlatOK st.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : let stage := (Twin.Body.Kernel.check.Checker.with_safety t ev ctx st ps unsafe_).bind fun ck =>
        Twin.Body.Kernel.inductive.recursor_declarations ck inds ctors shapes recnames recps levels k elim
      stage.eval stage.entry q = .ok (w, rest))
    (accepted : okResult w) :
    ∃ b, (Aeneas.Std.bind (check.Checker.with_safety t ev ctx st ps unsafe_) fun ck =>
        inductive.recursor_declarations ck inds ctors shapes recnames recps levels k elim) = .ok b ∧
      (∃ tok, b = TokMap.tmap tok w ∧ EvalTransferWF w.2.en) ∧ w.2.en.aborted = false :=
  FalsePollSim.accepted
    (recursor_declarations_section_sim terms levelMap names decls nameMap storeLevels storeMap q w rest run)
    (recursor_declarations_section_success nameMap q w rest run) legal accepted

/-! ### Fifth section: `check_computation_rules` -/

/-- The result of one step of `whnf_fields_loop`. -/
private abbrev FieldsStep :=
  Sum (core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
    (check.Checker × U32 × alloc.vec.Vec U32 × env.Environment × synthetic.Context)

private def fieldsStepChecker : FieldsStep → check.Checker := Sum.elim Prod.snd Prod.fst

private theorem inductive_whnf_fields_loop_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {cty : U32} {fields : alloc.vec.Vec U32} {ev : env.Environment} {cx : synthetic.Context}
    {q rest : Cursor pureSignature}
    {w : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.whnf_fields_loop ck cty fields ev cx).eval
      (Twin.Body.Kernel.inductive.whnf_fields_loop ck cty fields ev cx).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.whnf_fields_loop (withTokenChecker tok₀ ck) cty fields ev cx)
      (TokRel tok₀ ck Prod.snd) q w rest := by
  rw [Twin.Body.Kernel.inductive.whnf_fields_loop.eq_body] at run
  let spec (_ : Unit) (p : check.Checker × U32 × alloc.vec.Vec U32 × env.Environment × synthetic.Context)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.1.en →
        FalsePollSim own (inductive.whnf_fields_loop (withTokenChecker tok₀ p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
          (TokRel tok₀ p.1 Prod.snd) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (ck, cty, fields, ev, cx) q w rest run).2 hwf
  intro _ ⟨c, ctyA, fs, evA, cxA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.whnf_fields_loop (withTokenChecker tok₀ c) ctyA fs evA cxA)
    (TokRel tok₀ c Prod.snd)) _) callCore hcalls start value finish run
  rw [inductive.whnf_fields_loop.eq_def]
  refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
    (FalsePollSim.checker (fun q r rest telRun legal _ =>
      checker_telescope_whnf_fields_false_poll_sim_gen tok₀ hwfC legal telRun) fun _ => rfl) fun r r' hr => ?_
  obtain ⟨rfl, post⟩ := hr
  rcases r with ⟨res, c1⟩
  refine FalsePollSim.bind (R := TokRel tok₀ c fieldsStepChecker) hpre ?_ fun s s' hs => ?_
  · cases res with
    | Ok val =>
      rcases val with ⟨fs1, rst⟩
      refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.lift fun x hx => ⟨x, hx, rfl⟩) fun f1 f1' hf => ?_
      subst hf
      refine FalsePollSim.bind (R := TokRel tok₀ c1 Prod.snd) hpre
        (FalsePollSim.checker (fun q r rest wRun legal hfalse =>
          checker_whnf_false_poll_sim_gen tok₀ post.1 legal hfalse wRun) fun _ => rfl) fun r r' hr => ?_
      obtain ⟨rfl, post1⟩ := hr
      have post2 := CheckerStepPost.trans post post1
      rcases r with ⟨r1, c2⟩
      refine FalsePollSim.bind (R := TokRel tok₀ c fieldsStepChecker) hpre ?_ fun s1 s1' hs1 => ?_
      · cases r1 with
        | Ok val1 =>
          refine FalsePollSim.bind (R := fun x x' => x' = x ∧ x = c2.en.t.scope) hpre
            (FalsePollSim.lift fun x hx => ⟨x, hx, rfl, (Result.ok_injective hx).symm⟩) fun sc sc' hsc => ?_
          obtain ⟨rfl, rfl⟩ := hsc
          refine FalsePollSim.bind (R := Eq) hpre (FalsePollSim.ofBody fun q nv rest vRun legal _ =>
            ⟨nv, scope_backend.Storage.view_node_src post2.1.storeWF.packed post2.1.storeWF.extra legal vRun, rfl⟩)
            fun nv nv' hnv => ?_
          subst hnv
          refine FalsePollSim.lift fun y hy => ?_
          cases nv
          all_goals
            dsimp only at hy ⊢
            rw [bind_ok] at hy ⊢
            simp only [↓reduceIte, Bool.false_eq_true] at hy ⊢
            cases Result.ok_injective hy
            exact ⟨_, rfl, rfl, post2⟩
        | Err e1 =>
          refine FalsePollSim.lift fun y hy => ?_
          cases Result.ok_injective hy
          exact ⟨_, rfl, rfl, post2⟩
      · obtain ⟨rfl, post3⟩ := hs1
        refine FalsePollSim.lift fun y hy => ?_
        rcases s1 with p | t
        all_goals
          cases Result.ok_injective hy
          exact ⟨_, rfl, rfl, post3⟩
    | Err e1 =>
      refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post⟩
  · obtain ⟨rfl, post2⟩ := hs
    rcases s with p | ⟨c2, i, v, e1, c3⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post2⟩
    · refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 post2.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post2 hw.2⟩

theorem inductive_whnf_fields_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {cty : U32} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.whnf_fields ck cty)
      (inductive.whnf_fields (withTokenChecker tok₀ ck) cty) (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.whnf_fields.eq_body]
  exact fun q w rest run => inductive_whnf_fields_loop_false_poll_sim tok₀ hwf run

/-- A legal run of `term::Terms::instantiate_levels` on the checker's terms is the source call, and the checker with
its result keeps the step facts. -/
theorem checker_instantiate_levels_rel {own : Option InputId} {ck : check.Checker} {e : U32} {ps us : Slice U32}
    {q rest : Cursor pureSignature} {r : U32 × term.Terms} (hwf : EvalTransferWF ck.en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels ck.en.t e ps us).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels ck.en.t e ps us).entry q = .ok (r, rest)) :
    ∃ b, ck.en.t.instantiate_levels e ps us = .ok b ∧ CheckerTermsRel ck r b := by
  obtain ⟨src, ht, hlm, hp⟩ :=
    terms_instantiate_levels_flat_src (TermsFlatWF.of_evalTransferWF hwf) hwf.termLevelMapFlat legal run
  exact ⟨r, src, rfl, evalTransferWF_withTerms_levels hwf ht hlm, ⟨rfl, rfl, hp⟩, fun h => h⟩

theorem inductive_check_rule_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {self : inductive.RecursorApp} {ck : check.Checker} {rule : env.Rule} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.RecursorApp.check_rule self ck rule)
      (inductive.RecursorApp.check_rule self (withTokenChecker tok₀ ck) rule) (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.RecursorApp.check_rule.eq_body]
  unfold inductive.RecursorApp.check_rule
  refine BodySim.bind (R := Eq) (fun q r rest run legal _ =>
    ⟨r, env.Environment.get_src hwf.declsFlat hwf.namesWF legal run, rfl⟩) fun r r' hr => ?_
  subst hr
  rcases r with val | e
  · dsimp only
    generalize val.kind = kd
    cases kd with
    | Constructor induct ctorParams _ =>
      refine BodySim.ite (fun hne => ?_) (fun hne => ?_)
      · refine BodySim.lift fun x hx => ?_
        obtain ⟨e2, he2, hx⟩ := bind_eq_ok hx
        cases Result.ok_injective hx
        exact ⟨_, bind_ok_of he2 rfl, rfl, CheckerStepPost.refl hwf⟩
      · refine BodySim.ite (fun hlt => ?_) (fun hlt => ?_)
        · refine BodySim.lift fun x hx => ?_
          obtain ⟨e2, he2, hx⟩ := bind_eq_ok hx
          cases Result.ok_injective hx
          exact ⟨_, bind_ok_of he2 rfl, rfl, CheckerStepPost.refl hwf⟩
        · refine BodySim.bind (R := CheckerTermsRel ck) (fun q r rest run legal _ =>
            checker_instantiate_levels_rel hwf legal run) fun r r' hr => ?_
          obtain ⟨rfl, post⟩ := hr
          rcases r with ⟨cty, t⟩
          refine BodySim.bind (R := TokRel tok₀ { ck with en := { ck.en with t := t } } Prod.snd)
            (BodySim.checker (fun q r rest telRun legal _ =>
              checker_telescope_check_rule_false_poll_sim_gen tok₀ post.1 legal telRun) fun _ => rfl)
            fun r r' hr => ?_
          obtain ⟨rfl, post1⟩ := hr
          have post2 := CheckerStepPost.trans post post1
          rcases r with ⟨⟨ps, cty1⟩ | e1, c1⟩
          · refine BodySim.ite (fun hlt2 => ?_) (fun hlt2 => ?_)
            · refine BodySim.lift fun x hx => ?_
              obtain ⟨e2, he2, hx⟩ := bind_eq_ok hx
              cases Result.ok_injective hx
              exact ⟨_, bind_ok_of he2 rfl, rfl, post2⟩
            · refine BodySim.bind (R := TokRel tok₀ c1 Prod.snd) (inductive_whnf_fields_false_poll_sim tok₀ post2.1)
                fun r r' hr => ?_
              obtain ⟨rfl, post3⟩ := hr
              have post4 := CheckerStepPost.trans post2 post3
              rcases r with ⟨⟨fields, cty2⟩ | e2, c2⟩
              · refine BodySim.bind (R := Eq) (fun q r rest spRun legal _ =>
                  ⟨r, term.Terms.spine_src post4.1.storeWF.packed.base post4.1.storeWF.extra.base legal spRun, rfl⟩)
                  fun r r' hr => ?_
                subst hr
                rcases r with ⟨_, retargs⟩
                refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun s1 s1' hs1 => ?_
                subst hs1
                refine BodySim.ite (fun hlt3 => ?_) (fun hlt3 => ?_)
                · refine BodySim.lift fun x hx => ?_
                  obtain ⟨e3, he3, hx⟩ := bind_eq_ok hx
                  cases Result.ok_injective hx
                  exact ⟨_, bind_ok_of he3 rfl, rfl, post4⟩
                · refine BodySim.bind (R := CheckerTermsRel c2) (fun q r rest run legal _ =>
                    terms_constant_rel post4.1 legal run) fun r r' hr => ?_
                  obtain ⟨rfl, s1⟩ := hr
                  have p1 := CheckerStepPost.trans post4 s1
                  refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun s2 s2' hs2 => ?_
                  subst hs2
                  refine BodySim.bind (R := CheckerTermsRel { c2 with en := { c2.en with t := r.2 } })
                    (fun q r rest run legal _ => terms_apps_rel p1.1 legal run) fun r r' hr => ?_
                  obtain ⟨rfl, s2⟩ := hr
                  have p2 := CheckerStepPost.trans p1 s2
                  refine BodySim.bind (R := CheckerTermsRel { c2 with en := { c2.en with t := r.2 } })
                    (fun q r rest run legal _ => terms_apps_rel p2.1 legal run) fun r r' hr => ?_
                  obtain ⟨rfl, s3⟩ := hr
                  have p3 := CheckerStepPost.trans p2 s3
                  rcases r with ⟨cv1, t3⟩
                  refine BodySim.bind (R := CheckerTermsRel { c2 with en := { c2.en with t := t3 } })
                    (fun q r rest run legal _ => terms_constant_rel p3.1 legal run) fun r r' hr => ?_
                  obtain ⟨rfl, s4⟩ := hr
                  have p4 := CheckerStepPost.trans p3 s4
                  refine BodySim.bind (R := CheckerTermsRel { c2 with en := { c2.en with t := r.2 } })
                    (fun q r rest run legal _ => terms_apps_rel p4.1 legal run) fun r r' hr => ?_
                  obtain ⟨rfl, s5⟩ := hr
                  have p5 := CheckerStepPost.trans p4 s5
                  refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun s4 s4' hs4 => ?_
                  subst hs4
                  refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun s5 s5' hs5 => ?_
                  subst hs5
                  refine BodySim.bind (R := CheckerTermsRel { c2 with en := { c2.en with t := r.2 } })
                    (fun q r rest run legal _ => terms_apps_rel p5.1 legal run) fun r r' hr => ?_
                  obtain ⟨rfl, s6⟩ := hr
                  have p6 := CheckerStepPost.trans p5 s6
                  refine BodySim.bind (R := CheckerTermsRel { c2 with en := { c2.en with t := r.2 } })
                    (fun q r rest run legal _ => terms_app_rel p6.1 legal run) fun r r' hr => ?_
                  obtain ⟨rfl, s7⟩ := hr
                  have post5 := CheckerStepPost.trans p6 s7
                  refine BodySim.bind (R := TokRel tok₀ { c2 with en := { c2.en with t := r.2 } } Prod.snd)
                    (BodySim.checker (fun q r rest iRun legal hfalse =>
                      checker_infer_false_poll_sim_gen tok₀ post5.1 legal hfalse iRun) fun _ => rfl)
                    fun r r' hr => ?_
                  obtain ⟨rfl, post6⟩ := hr
                  have post7 := CheckerStepPost.trans post5 post6
                  rcases r with ⟨val3 | e3, c3⟩
                  · refine BodySim.bind (R := CheckerTermsRel c3) (fun q r rest run legal _ =>
                      terms_apps_rel post7.1 legal run) fun r r' hr => ?_
                    obtain ⟨rfl, sR1⟩ := hr
                    have pR1 := CheckerStepPost.trans post7 sR1
                    refine BodySim.bind (R := CheckerTermsRel { c3 with en := { c3.en with t := r.2 } })
                      (fun q r rest run legal _ => terms_apps_rel pR1.1 legal run) fun r r' hr => ?_
                    obtain ⟨rfl, sR2⟩ := hr
                    have post8 := CheckerStepPost.trans pR1 sR2
                    refine BodySim.bind (R := TokRel tok₀ { c3 with en := { c3.en with t := r.2 } } Prod.snd)
                      (BodySim.checker (fun q r rest iRun legal hfalse =>
                        checker_infer_false_poll_sim_gen tok₀ post8.1 legal hfalse iRun) fun _ => rfl)
                      fun r r' hr => ?_
                    obtain ⟨rfl, post9⟩ := hr
                    have post10 := CheckerStepPost.trans post8 post9
                    rcases r with ⟨val4 | e4, c4⟩
                    · refine BodySim.bind (R := TokRel tok₀ c4 Prod.snd)
                        (BodySim.checker (fun q r rest dRun legal hfalse =>
                          checker_defeq_false_poll_sim_gen tok₀ post10.1 legal hfalse dRun) fun _ => rfl)
                        fun r r' hr => ?_
                      obtain ⟨rfl, post11⟩ := hr
                      have post12 := CheckerStepPost.trans post10 post11
                      rcases r with ⟨val5 | e5, c5⟩
                      · refine BodySim.ite (fun hv => ?_) (fun hv => ?_)
                        · refine BodySim.lift fun x hx => ?_
                          cases Result.ok_injective hx
                          exact ⟨_, rfl, rfl, post12⟩
                        · refine BodySim.bind (R := fun a a' => a = a' ∧ a = c5.en.env.names)
                            (BodySim.lift fun a ha => ⟨a, ha, rfl, (Result.ok_injective ha).symm⟩) fun a a' ha => ?_
                          obtain ⟨rfl, rfl⟩ := ha
                          refine BodySim.bind (R := Eq) (BodySim.lift fun i hi => ⟨i, hi, rfl⟩) fun i i' hi => ?_
                          subst hi
                          refine BodySim.bind (R := Eq) (fun q args rest ixRun legal _ =>
                            ⟨args, Leap.Host.Accessors.arena_index_transfer .ArcStr post12.1.namesWF.base legal ixRun,
                              rfl⟩) fun args args' hargs => ?_
                          subst hargs
                          refine BodySim.lift fun x hx => ?_
                          obtain ⟨a1, ha1, hx⟩ := bind_eq_ok hx
                          obtain ⟨a2, ha2, hx⟩ := bind_eq_ok hx
                          obtain ⟨s7, hs7, hx⟩ := bind_eq_ok hx
                          obtain ⟨s8, hs8, hx⟩ := bind_eq_ok hx
                          obtain ⟨e6, he6, hx⟩ := bind_eq_ok hx
                          cases Result.ok_injective hx
                          exact ⟨_, by rw [ha1, bind_ok, ha2, bind_ok, hs7, bind_ok, hs8, bind_ok, he6, bind_ok]; rfl,
                            rfl, post12⟩
                      · refine BodySim.lift fun x hx => ?_
                        cases Result.ok_injective hx
                        exact ⟨_, rfl, rfl, post12⟩
                    · refine BodySim.lift fun x hx => ?_
                      cases Result.ok_injective hx
                      exact ⟨_, rfl, rfl, post10⟩
                  · refine BodySim.lift fun x hx => ?_
                    cases Result.ok_injective hx
                    exact ⟨_, rfl, rfl, post7⟩
              · refine BodySim.lift fun x hx => ?_
                cases Result.ok_injective hx
                exact ⟨_, rfl, rfl, post4⟩
          · refine BodySim.lift fun x hx => ?_
            cases Result.ok_injective hx
            exact ⟨_, rfl, rfl, post2⟩
    | _ =>
      refine BodySim.lift fun x hx => ?_
      obtain ⟨e2, he2, hx⟩ := bind_eq_ok hx
      cases Result.ok_injective hx
      exact ⟨_, bind_ok_of he2 rfl, rfl, CheckerStepPost.refl hwf⟩
  · refine BodySim.lift fun x hx => ?_
    cases Result.ok_injective hx
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwf⟩

private def rulesLoopChecker : Sum check.Checker
    (core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker) → check.Checker :=
  Sum.elim id Prod.snd

private theorem inductive_recursor_rules_preserve_types_loop_false_poll_sim {own : Option InputId}
    (tok₀ : limits.CancelToken) {iter : core.slice.iter.Iter env.Rule} {ck : check.Checker}
    {ra : inductive.RecursorApp} {q rest : Cursor pureSignature}
    {w : Sum check.Checker (core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker)}
    (hwf : EvalTransferWF ck.en)
    (run : (Twin.Body.Kernel.inductive.recursor_rules_preserve_types_loop iter ck ra).eval
      (Twin.Body.Kernel.inductive.recursor_rules_preserve_types_loop iter ck ra).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.recursor_rules_preserve_types_loop iter (withTokenChecker tok₀ ck) ra)
      (TokRel tok₀ ck rulesLoopChecker) q w rest := by
  rw [Twin.Body.Kernel.inductive.recursor_rules_preserve_types_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter env.Rule × check.Checker × inductive.RecursorApp)
      (start : Cursor pureSignature)
      (out : Sum check.Checker (core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker))
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (EvalTransferWF p.2.1.en →
        FalsePollSim own (inductive.recursor_rules_preserve_types_loop p.1 (withTokenChecker tok₀ p.2.1) p.2.2)
          (TokRel tok₀ p.2.1 rulesLoopChecker) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, ck, ra) q w rest run).2 hwf
  intro _ ⟨it, c, raA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun hwfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.recursor_rules_preserve_types_loop it
    (withTokenChecker tok₀ c) raA) (TokRel tok₀ c rulesLoopChecker)) _) callCore hcalls start value finish run
  rw [inductive.recursor_rules_preserve_types_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | rule, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, CheckerStepPost.refl hwfC⟩
  · refine FalsePollSim.bind (R := TokRel tok₀ c Prod.snd) hpre
      (FalsePollSim.ofBody (inductive_check_rule_false_poll_sim tok₀ hwfC)) fun r r' hr => ?_
    obtain ⟨rfl, post⟩ := hr
    rcases r with ⟨_ | e, c1⟩
    · refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 post.1).mono fun w w' hw => ⟨hw.1, CheckerStepPost.trans post hw.2⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, post⟩

theorem inductive_recursor_rules_preserve_types_false_poll_sim {own : Option InputId} (tok₀ : limits.CancelToken)
    {ck : check.Checker} {d : env.Decl} (hwf : EvalTransferWF ck.en) :
    BodySim own (Twin.Body.Kernel.inductive.recursor_rules_preserve_types ck d)
      (inductive.recursor_rules_preserve_types (withTokenChecker tok₀ ck) d) (TokRel tok₀ ck Prod.snd) := by
  rw [Twin.Body.Kernel.inductive.recursor_rules_preserve_types.eq_body]
  unfold inductive.recursor_rules_preserve_types
  generalize d.kind = kd
  cases kd with
  | Recursor params indices motives minors rules k elim =>
    refine BodySim.bind (R := CheckerTermsRel ck) (fun q r rest run legal _ => checker_param_levels_rel hwf legal run)
      fun r r' hr => ?_
    obtain ⟨rfl, post⟩ := hr
    rcases r with ⟨us, t⟩
    refine BodySim.bind (R := TokRel tok₀ { ck with en := { ck.en with t := t } } Prod.snd)
      (BodySim.checker (fun q r rest sRun legal hfalse =>
        checker_infer_sort_false_poll_sim_gen tok₀ post.1 legal hfalse sRun) fun _ => rfl) fun r r' hr => ?_
    obtain ⟨rfl, post1⟩ := hr
    have post2 := CheckerStepPost.trans post post1
    rcases r with ⟨_ | e, c1⟩
    · refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun i i' hi => ?_
      subst hi
      refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun i1 i1' hi1 => ?_
      subst hi1
      refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun ld ld' hld => ?_
      subst hld
      refine BodySim.bind (R := TokRel tok₀ c1 Prod.snd)
        (BodySim.checker (fun q r rest telRun legal _ =>
          checker_telescope_recursor_rules_false_poll_sim_gen tok₀ post2.1 legal telRun) fun _ => rfl)
        fun r r' hr => ?_
      obtain ⟨rfl, post3⟩ := hr
      have post4 := CheckerStepPost.trans post2 post3
      rcases r with ⟨⟨pre, rst⟩ | e1, c2⟩
      · refine BodySim.ite (fun hlt => ?_) (fun hlt => ?_)
        · refine BodySim.lift fun x hx => ?_
          obtain ⟨e2, he2, hx⟩ := bind_eq_ok hx
          cases Result.ok_injective hx
          exact ⟨_, bind_ok_of he2 rfl, rfl, post4⟩
        · refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun i3 i3' hi3 => ?_
          subst hi3
          refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun i4 i4' hi4 => ?_
          subst hi4
          refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun p1 p1' hp1 => ?_
          subst hp1
          refine BodySim.bind (R := TokRel tok₀ c2 Prod.snd)
            (BodySim.checker (fun q r rest piRun legal hfalse =>
              checker_pi_false_poll_sim_gen tok₀ post4.1 legal hfalse piRun) fun _ => rfl) fun r r' hr => ?_
          obtain ⟨rfl, post5⟩ := hr
          have post6 := CheckerStepPost.trans post4 post5
          rcases r with ⟨⟨_, majorTy, _⟩ | e2, c3⟩
          · refine BodySim.bind (R := Eq) (fun q r rest spRun legal _ =>
              ⟨r, term.Terms.spine_src post6.1.storeWF.packed.base post6.1.storeWF.extra.base legal spRun, rfl⟩)
              fun r r' hr => ?_
            subst hr
            rcases r with ⟨majorFn, majorArgs⟩
            refine BodySim.bind (R := fun x x' => x' = x ∧ x = c3.en.t.scope)
              (BodySim.lift fun x hx => ⟨x, hx, rfl, (Result.ok_injective hx).symm⟩) fun sc sc' hsc => ?_
            obtain ⟨rfl, rfl⟩ := hsc
            refine BodySim.bind (R := Eq) (fun q nv rest vRun legal _ =>
              ⟨nv, scope_backend.Storage.view_node_src post6.1.storeWF.packed post6.1.storeWF.extra legal vRun, rfl⟩)
              fun nv nv' hnv => ?_
            subst hnv
            cases nv with
            | Const majorName empty =>
              refine BodySim.bind (R := Eq) (BodySim.ite (fun he => ?_) (fun he => ?_)) fun cls cls' hcls => ?_
              · exact BodySim.lift fun x hx => ⟨x, hx, rfl⟩
              · refine BodySim.bind (R := fun x x' => x' = x ∧ x = c3.en.t.scope)
                  (BodySim.lift fun x hx => ⟨x, hx, rfl, (Result.ok_injective hx).symm⟩) fun sc sc' hsc => ?_
                obtain ⟨rfl, rfl⟩ := hsc
                exact fun q r rest uRun legal _ => ⟨r, scope_backend.Storage.const_universe_args_src
                  post6.1.storeWF.packed post6.1.storeWF.level_args legal uRun, rfl⟩
              · subst hcls
                refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun s4 s4' hs4 => ?_
                subst hs4
                refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun s5 s5' hs5 => ?_
                subst hs5
                refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun it it' hit => ?_
                subst hit
                refine BodySim.bind (R := TokRel tok₀ c3 rulesLoopChecker) (fun q w rest loopRun =>
                  inductive_recursor_rules_preserve_types_loop_false_poll_sim tok₀ post6.1 loopRun)
                  fun s s' hs => ?_
                obtain ⟨rfl, post7⟩ := hs
                have post8 := CheckerStepPost.trans post6 post7
                refine BodySim.lift fun x hx => ?_
                rcases s with c4 | p
                all_goals
                  cases Result.ok_injective hx
                  exact ⟨_, rfl, rfl, post8⟩
            | _ =>
              refine BodySim.lift fun x hx => ?_
              obtain ⟨e3, he3, hx⟩ := bind_eq_ok hx
              cases Result.ok_injective hx
              exact ⟨_, bind_ok_of he3 rfl, rfl, post6⟩
          · refine BodySim.lift fun x hx => ?_
            cases Result.ok_injective hx
            exact ⟨_, rfl, rfl, post6⟩
      · refine BodySim.lift fun x hx => ?_
        cases Result.ok_injective hx
        exact ⟨_, rfl, rfl, post4⟩
    · refine BodySim.lift fun x hx => ?_
      cases Result.ok_injective hx
      exact ⟨_, rfl, rfl, post2⟩
  | _ => exact BodySim.lift fun x hx => absurd hx (by simp)

/-! ### Success of the fifth section -/

private def fieldsStepAccept : FieldsStep → Prop := Sum.elim okResult fun _ => True

private theorem inductive_whnf_fields_loop_success {own : Option InputId}
    {ck : check.Checker} {cty : U32} {fields : alloc.vec.Vec U32} {ev : env.Environment} {cx : synthetic.Context}
    {q rest : Cursor pureSignature}
    {w : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.whnf_fields_loop ck cty fields ev cx).eval
      (Twin.Body.Kernel.inductive.whnf_fields_loop ck cty fields ev cx).entry q = .ok (w, rest)) :
    SuccessPolls own okResult (fun r => r.2.en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.whnf_fields_loop.eq_body] at run
  let spec (_ : Unit) (p : check.Checker × U32 × alloc.vec.Vec U32 × env.Environment × synthetic.Context)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.1.en.aborted = false → SuccessPolls own okResult (fun r => r.2.en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (ck, cty, fields, ev, cx) q w rest run).2 ready
  intro _ ⟨c, ctyA, fs, evA, cxA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own okResult (fun r => r.2.en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used telRun _ cut =>
    checker_telescope_whnf_fields_success_control readyC telRun cut) (fun r ready1 => ?_) fun r bad => ?_
  · rcases r with ⟨⟨fs1, rst⟩ | e, c1⟩
    · refine SuccessPolls.bind (accept₁ := fieldsStepAccept)
        (ready₁ := fun s => (fieldsStepChecker s).en.aborted = false) hpre ?_ (fun s ready2 => ?_) fun s bad => ?_
      · refine SuccessPolls.lift_bind fun _ _ => ?_
        refine SuccessPolls.bind hpre (SuccessPolls.checker fun q v ck' rest used wRun legal cut =>
          checker_whnf_success_control ready1 legal wRun cut) (fun r ready3 => ?_) fun r bad => ?_
        · refine SuccessPolls.bind (accept₁ := fieldsStepAccept)
            (ready₁ := fun s => (fieldsStepChecker s).en.aborted = false) hpre ?_ (fun s1 ready4 => ?_)
            fun s1 bad1 => ?_
          · rcases r with ⟨val1 | e1, c2⟩
            · refine SuccessPolls.lift_bind fun _ _ => ?_
              refine SuccessPolls.quiet_bind hpre (by reads_within) fun nv => ?_
              refine SuccessPolls.lift fun y hy _ => ?_
              cases nv
              all_goals
                dsimp only at hy
                rw [bind_ok] at hy
                simp only [↓reduceIte, Bool.false_eq_true] at hy
                cases Result.ok_injective hy
                exact ready3
            · exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact ready3
          · refine SuccessPolls.lift fun y hy _ => ?_
            rcases s1 with p | t
            all_goals
              cases Result.ok_injective hy
              exact ready4
          · refine refuses_lift fun y hy => ?_
            rcases s1 with p | t
            all_goals
              cases Result.ok_injective hy
              exact bad1
        · rcases r with ⟨v | e1, c2⟩
          · exact absurd ⟨v, rfl⟩ bad
          · refine refuses_lift_bind fun s1 hs1 => ?_
            cases Result.ok_injective hs1
            refine refuses_lift fun y hy => ?_
            cases Result.ok_injective hy
            rintro ⟨x, hx⟩
            cases hx
      · rcases s with p | ⟨c2, i, v, e1, c3⟩
        · exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact ready2
        · exact SuccessPolls.call fun q w mid hspec => hspec.2 ready2
      · rcases s with p | t
        · exact refuses_lift fun y hy => by cases Result.ok_injective hy; exact bad
        · exact absurd trivial bad
    · refine SuccessPolls.lift_bind fun s hs => ?_
      cases Result.ok_injective hs
      refine SuccessPolls.lift fun y hy accepted => ?_
      cases Result.ok_injective hy
      obtain ⟨_, h⟩ := accepted
      cases h
  · rcases r with ⟨v | e, c1⟩
    · exact absurd ⟨v, rfl⟩ bad
    · refine refuses_lift_bind fun s hs => ?_
      cases Result.ok_injective hs
      refine refuses_lift fun y hy => ?_
      cases Result.ok_injective hy
      rintro ⟨x, hx⟩
      cases hx

theorem inductive_whnf_fields_success {own : Option InputId} {ck : check.Checker} {cty : U32}
    (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.whnf_fields ck cty) okResult (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.whnf_fields.eq_body]
  exact fun q w rest run => inductive_whnf_fields_loop_success ready run

/-- A lifted step returning an `Err` result is refused. -/
private theorem refuses_err {β γ : Type} {v : Result (core.result.Result β (error_ast.Error error.Diagnostic) × γ)}
    (h : ∀ y, v = .ok y → ∃ e, y.1 = .Err e) : BodyRefuses (Body.lift v) okResult :=
  BodyRefuses.lift fun y hy => by
    obtain ⟨e, he⟩ := h y hy
    rintro ⟨x, hx⟩
    rw [he] at hx
    cases hx

theorem inductive_check_rule_success {own : Option InputId} {self : inductive.RecursorApp} {ck : check.Checker}
    {rule : env.Rule} (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.RecursorApp.check_rule self ck rule) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.RecursorApp.check_rule.eq_body]
  refine BodySuccess.quiet_bind (by reads_within) fun r => ?_
  rcases r with val | e
  · dsimp only
    generalize val.kind = kd
    cases kd with
    | Constructor induct ctorParams _ =>
      refine BodySuccess.dite (fun hne => ?_) (fun hne => ?_)
      · refine BodySuccess.lift fun x hx accepted => ?_
        obtain ⟨_, _, hx⟩ := bind_eq_ok hx
        cases Result.ok_injective hx
        obtain ⟨_, h⟩ := accepted
        cases h
      · refine BodySuccess.dite (fun hlt => ?_) (fun hlt => ?_)
        · refine BodySuccess.lift fun x hx accepted => ?_
          obtain ⟨_, _, hx⟩ := bind_eq_ok hx
          cases Result.ok_injective hx
          obtain ⟨_, h⟩ := accepted
          cases h
        · refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
          refine BodySuccess.bind (BodySuccess.checker fun q v ck' rest used telRun _ cut =>
            checker_telescope_check_rule_success_control (by exact ready) telRun cut) (fun r ready1 => ?_)
            fun r bad => ?_
          · rcases r with ⟨⟨ps, cty1⟩ | e1, c1⟩
            · refine BodySuccess.dite (fun hlt2 => ?_) (fun hlt2 => ?_)
              · refine BodySuccess.lift fun x hx accepted => ?_
                obtain ⟨_, _, hx⟩ := bind_eq_ok hx
                cases Result.ok_injective hx
                obtain ⟨_, h⟩ := accepted
                cases h
              · refine BodySuccess.bind (inductive_whnf_fields_success ready1) (fun r ready2 => ?_) fun r bad => ?_
                · rcases r with ⟨⟨fields, cty2⟩ | e2, c2⟩
                  · refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
                    refine BodySuccess.lift_bind fun _ _ => ?_
                    refine BodySuccess.dite (fun hlt3 => ?_) (fun hlt3 => ?_)
                    · refine BodySuccess.lift fun x hx accepted => ?_
                      obtain ⟨_, _, hx⟩ := bind_eq_ok hx
                      cases Result.ok_injective hx
                      obtain ⟨_, h⟩ := accepted
                      cases h
                    · refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
                      refine BodySuccess.lift_bind fun _ _ => ?_
                      iterate 4 refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
                      iterate 2 refine BodySuccess.lift_bind fun _ _ => ?_
                      iterate 2 refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
                      refine BodySuccess.bind (BodySuccess.checker fun q v ck' rest used iRun legal cut =>
                        checker_infer_success_control (by exact ready2) legal iRun cut) (fun r ready3 => ?_)
                        fun r bad => ?_
                      · rcases r with ⟨val3 | e3, c3⟩
                        · iterate 2 refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
                          refine BodySuccess.bind (BodySuccess.checker fun q v ck' rest used iRun legal cut =>
                            checker_infer_success_control (by exact ready3) legal iRun cut) (fun r ready4 => ?_)
                            fun r bad => ?_
                          · rcases r with ⟨val4 | e4, c4⟩
                            · refine BodySuccess.bind (BodySuccess.checker fun q v ck' rest used dRun legal cut =>
                                checker_defeq_success_control ready4 legal dRun cut) (fun r ready5 => ?_)
                                fun r bad => ?_
                              · rcases r with ⟨val5 | e5, c5⟩
                                · refine BodySuccess.dite (fun hv => ?_) (fun hv => ?_)
                                  · exact BodySuccess.lift fun x hx _ => by cases Result.ok_injective hx; exact ready5
                                  · iterate 2 refine BodySuccess.lift_bind fun _ _ => ?_
                                    refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
                                    refine BodySuccess.lift fun x hx accepted => ?_
                                    iterate 5 obtain ⟨_, _, hx⟩ := bind_eq_ok hx
                                    cases Result.ok_injective hx
                                    obtain ⟨_, h⟩ := accepted
                                    cases h
                                · refine BodySuccess.lift fun x hx accepted => ?_
                                  cases Result.ok_injective hx
                                  obtain ⟨_, h⟩ := accepted
                                  cases h
                              · rcases r with ⟨v | e5, c5⟩
                                · exact absurd ⟨v, rfl⟩ bad
                                · exact refuses_err fun y hy => by cases Result.ok_injective hy; exact ⟨_, rfl⟩
                            · refine BodySuccess.lift fun x hx accepted => ?_
                              cases Result.ok_injective hx
                              obtain ⟨_, h⟩ := accepted
                              cases h
                          · rcases r with ⟨v | e4, c4⟩
                            · exact absurd ⟨v, rfl⟩ bad
                            · exact refuses_err fun y hy => by cases Result.ok_injective hy; exact ⟨_, rfl⟩
                        · refine BodySuccess.lift fun x hx accepted => ?_
                          cases Result.ok_injective hx
                          obtain ⟨_, h⟩ := accepted
                          cases h
                      · rcases r with ⟨v | e3, c3⟩
                        · exact absurd ⟨v, rfl⟩ bad
                        · exact refuses_err fun y hy => by cases Result.ok_injective hy; exact ⟨_, rfl⟩
                  · refine BodySuccess.lift fun x hx accepted => ?_
                    cases Result.ok_injective hx
                    obtain ⟨_, h⟩ := accepted
                    cases h
                · rcases r with ⟨v | e2, c2⟩
                  · exact absurd ⟨v, rfl⟩ bad
                  · exact refuses_err fun y hy => by cases Result.ok_injective hy; exact ⟨_, rfl⟩
            · refine BodySuccess.lift fun x hx accepted => ?_
              cases Result.ok_injective hx
              obtain ⟨_, h⟩ := accepted
              cases h
          · rcases r with ⟨v | e1, c1⟩
            · exact absurd ⟨v, rfl⟩ bad
            · exact refuses_err fun y hy => by cases Result.ok_injective hy; exact ⟨_, rfl⟩
    | _ =>
      refine BodySuccess.lift fun x hx accepted => ?_
      obtain ⟨_, _, hx⟩ := bind_eq_ok hx
      cases Result.ok_injective hx
      obtain ⟨_, h⟩ := accepted
      cases h
  · refine BodySuccess.lift fun x hx accepted => ?_
    cases Result.ok_injective hx
    obtain ⟨_, h⟩ := accepted
    cases h

private def rulesLoopAccept : Sum check.Checker
    (core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker) → Prop :=
  Sum.elim (fun _ => True) okResult

private theorem inductive_recursor_rules_preserve_types_loop_success {own : Option InputId}
    {iter : core.slice.iter.Iter env.Rule} {ck : check.Checker} {ra : inductive.RecursorApp}
    {q rest : Cursor pureSignature}
    {w : Sum check.Checker (core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker)}
    (ready : ck.en.aborted = false)
    (run : (Twin.Body.Kernel.inductive.recursor_rules_preserve_types_loop iter ck ra).eval
      (Twin.Body.Kernel.inductive.recursor_rules_preserve_types_loop iter ck ra).entry q = .ok (w, rest)) :
    SuccessPolls own rulesLoopAccept (fun w => (rulesLoopChecker w).en.aborted = false) q w rest := by
  rw [Twin.Body.Kernel.inductive.recursor_rules_preserve_types_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter env.Rule × check.Checker × inductive.RecursorApp)
      (start : Cursor pureSignature)
      (out : Sum check.Checker (core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker))
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (p.2.1.en.aborted = false →
        SuccessPolls own rulesLoopAccept (fun w => (rulesLoopChecker w).en.aborted = false) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, ck, ra) q w rest run).2 ready
  intro _ ⟨it, c, raA⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun readyC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own rulesLoopAccept (fun w => (rulesLoopChecker w).en.aborted = false)) _)
    callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | rule, it1⟩
  · exact SuccessPolls.lift fun y hy _ => by cases Result.ok_injective hy; exact readyC
  · refine SuccessPolls.bind hpre (SuccessPolls.ofBody (inductive_check_rule_success readyC)) (fun r ready1 => ?_)
      fun r bad => ?_
    · rcases r with ⟨_ | e, c1⟩
      · exact SuccessPolls.call fun q w mid hspec => hspec.2 ready1
      · refine SuccessPolls.lift fun y hy accepted => ?_
        cases Result.ok_injective hy
        obtain ⟨_, h⟩ := accepted
        cases h
    · rcases r with ⟨v | e, c1⟩
      · exact absurd ⟨v, rfl⟩ bad
      · refine refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        rintro ⟨x, hx⟩
        cases hx

theorem inductive_recursor_rules_preserve_types_success {own : Option InputId} {ck : check.Checker} {d : env.Decl}
    (ready : ck.en.aborted = false) :
    BodySuccess own (Twin.Body.Kernel.inductive.recursor_rules_preserve_types ck d) okResult
      (fun r => r.2.en.aborted = false) := by
  rw [Twin.Body.Kernel.inductive.recursor_rules_preserve_types.eq_body]
  generalize d.kind = kd
  cases kd with
  | Recursor params indices motives minors rules k elim =>
    refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
    refine BodySuccess.bind (BodySuccess.checker fun q v ck' rest used sRun legal cut =>
      checker_infer_sort_success_control (by exact ready) legal sRun cut) (fun r ready1 => ?_) fun r bad => ?_
    · rcases r with ⟨_ | e, c1⟩
      · iterate 3 refine BodySuccess.lift_bind fun _ _ => ?_
        refine BodySuccess.bind (BodySuccess.checker fun q v ck' rest used telRun _ cut =>
          checker_telescope_recursor_rules_success_control ready1 telRun cut) (fun r ready2 => ?_) fun r bad => ?_
        · rcases r with ⟨⟨pre, rst⟩ | e1, c2⟩
          · refine BodySuccess.dite (fun hlt => ?_) (fun hlt => ?_)
            · refine BodySuccess.lift fun x hx accepted => ?_
              obtain ⟨_, _, hx⟩ := bind_eq_ok hx
              cases Result.ok_injective hx
              obtain ⟨_, h⟩ := accepted
              cases h
            · iterate 3 refine BodySuccess.lift_bind fun _ _ => ?_
              refine BodySuccess.bind (BodySuccess.checker fun q v ck' rest used piRun legal cut =>
                checker_pi_success_control ready2 legal piRun cut) (fun r ready3 => ?_) fun r bad => ?_
              · rcases r with ⟨⟨_, majorTy, _⟩ | e2, c3⟩
                · refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
                  refine BodySuccess.lift_bind fun _ _ => ?_
                  refine BodySuccess.quiet_bind (by reads_within) fun nv => ?_
                  cases nv with
                  | Const majorName empty =>
                    refine BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun _ => True)
                      (BodySuccess.dite (fun _ => BodySuccess.lift fun _ _ _ => trivial)
                        (fun _ => BodySuccess.lift_bind fun _ _ => fun q r rest run _ _ =>
                          ⟨allFalsePolls_of_quiet (by reads_within) run, trivial⟩))
                      (fun _ _ => ?_) fun _ h => absurd trivial h
                    iterate 3 refine BodySuccess.lift_bind fun _ _ => ?_
                    refine BodySuccess.bind (accept₁ := rulesLoopAccept)
                      (ready₁ := fun w => (rulesLoopChecker w).en.aborted = false)
                      (fun q w rest loopRun => inductive_recursor_rules_preserve_types_loop_success ready3 loopRun)
                      (fun s ready4 => ?_) fun s bad => ?_
                    · refine BodySuccess.lift fun x hx _ => ?_
                      rcases s with c4 | p
                      all_goals
                        cases Result.ok_injective hx
                        exact ready4
                    · refine BodyRefuses.lift fun y hy => ?_
                      rcases s with c4 | p
                      · exact absurd trivial bad
                      · cases Result.ok_injective hy
                        exact bad
                  | _ =>
                    refine BodySuccess.lift fun x hx accepted => ?_
                    obtain ⟨_, _, hx⟩ := bind_eq_ok hx
                    cases Result.ok_injective hx
                    obtain ⟨_, h⟩ := accepted
                    cases h
                · refine BodySuccess.lift fun x hx accepted => ?_
                  cases Result.ok_injective hx
                  obtain ⟨_, h⟩ := accepted
                  cases h
              · rcases r with ⟨v | e2, c3⟩
                · exact absurd ⟨v, rfl⟩ bad
                · exact refuses_err fun y hy => by cases Result.ok_injective hy; exact ⟨_, rfl⟩
          · refine BodySuccess.lift fun x hx accepted => ?_
            cases Result.ok_injective hx
            obtain ⟨_, h⟩ := accepted
            cases h
        · rcases r with ⟨v | e1, c2⟩
          · exact absurd ⟨v, rfl⟩ bad
          · exact refuses_err fun y hy => by cases Result.ok_injective hy; exact ⟨_, rfl⟩
      · refine BodySuccess.lift fun x hx accepted => ?_
        cases Result.ok_injective hx
        obtain ⟨_, h⟩ := accepted
        cases h
    · rcases r with ⟨v | e, c1⟩
      · exact absurd ⟨v, rfl⟩ bad
      · exact refuses_err fun y hy => by cases Result.ok_injective hy; exact ⟨_, rfl⟩
  | _ => exact BodySuccess.lift fun x hx _ => absurd hx (by simp)

/-- The inputs a checking section reads: flat terms with their universe map, a well-formed environment, and
well-formed store universes. -/
private def SectionInputs (input : parse.Input) (checks : nbe.Store) : Prop :=
  TermsFlatWF input.t ∧ Layered.Nbe.LevelMapFlatOK input.t.u ∧ ArenaWF input.env.names ∧
    (∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
    NameMapFlatOK input.env ∧ ArenaWF checks.u.levels ∧ Layered.Nbe.LevelMapFlatOK checks.u

/-- `check_recursor_rules` (`inductive.rs`) on section inputs simulates the source: the checker it starts is dropped
into its terms and store, so the source returns the same value, whose terms and store are section inputs again. -/
private theorem inductive_check_recursor_rules_false_poll_sim {own : Option InputId}
    {input : parse.Input} {checks : nbe.Store} {d : env.Decl} (wf : SectionInputs input checks) :
    BodySim own (Twin.Body.Kernel.inductive.check_recursor_rules input checks d)
      (inductive.check_recursor_rules input checks d)
      (fun a b => b = a ∧ a.2.1.env = input.env ∧ SectionInputs a.2.1 a.2.2) := by
  obtain ⟨terms, levelMap, names, decls, nameMap, storeLevels, storeMap⟩ := wf
  rw [Twin.Body.Kernel.inductive.check_recursor_rules.eq_body]
  unfold inductive.check_recursor_rules
  refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun cx cx' hcx => ?_
  subst hcx
  refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun c c' hc => ?_
  subst hc
  refine BodySim.bind (R := fun a b => b = a ∧ ArenaWF a.1.u.levels ∧ Layered.Nbe.LevelMapFlatOK a.1.u)
    (fun q r rest run legal _ => ?_) fun st st' hst => ?_
  · have src := stage_store_replayP legal run
    exact ⟨r, src, rfl, stage_store_universes storeLevels storeMap src⟩
  obtain ⟨rfl, stLevels, stMap⟩ := hst
  refine BodySim.bind (R := fun r r' => r = r' ∧ r.1 = input.t) (fun q r rest run legal _ => ?_)
    fun tt tt' htt => ?_
  · obtain ⟨value, mid, makeTerms, take⟩ := body_bind_ok run
    have src := term.Terms.Insts.CoreDefaultDefault.default_src legal makeTerms
    cases Result.ok_injective (body_lift_ok take).1
    exact ⟨_, by simp only [core.mem.take, src, bind_ok], rfl, rfl⟩
  obtain ⟨rfl, htt⟩ := htt
  rcases tt with ⟨t0, repl⟩
  dsimp only at htt
  subst htt
  refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun c1 c1' hc1 => ?_
  subst hc1
  refine BodySim.bind (R := Eq) (BodySim.lift fun x hx => ⟨x, hx, rfl⟩) fun v v' hv => ?_
  subst hv
  refine BodySim.bind (R := fun ck b => ∃ tok, b = withTokenChecker tok ck ∧ EvalTransferWF ck.en)
    (fun q ck rest run legal _ => ?_) fun ck b hb => ?_
  · obtain ⟨tok, src, wf, -⟩ := checker_with_safety_entry terms levelMap names decls nameMap stLevels stMap legal run
    exact ⟨_, src, tok, rfl, wf⟩
  obtain ⟨tok, rfl, ckWF⟩ := hb
  refine BodySim.bind (R := TokRel tok ck Prod.snd) (inductive_recursor_rules_preserve_types_false_poll_sim tok ckWF)
    fun r r' hr => ?_
  obtain ⟨rfl, post⟩ := hr
  rcases r with ⟨r, ck1⟩
  refine BodySim.lift fun x hx => ?_
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at hx ⊢
  cases Result.ok_injective hx
  exact ⟨_, rfl, rfl, rfl, TermsFlatWF.of_evalTransferWF post.1, post.1.termLevelMapFlat, names, decls, nameMap,
    post.1.storeLevelsWF, post.1.storeLevelMapFlat⟩

/-- `check_recursor_rules` keeps the input's environment. -/
private theorem inductive_check_recursor_rules_env {input : parse.Input} {checks : nbe.Store} {d : env.Decl}
    {q rest : Cursor pureSignature}
    {a : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store}
    (run : (Twin.Body.Kernel.inductive.check_recursor_rules input checks d).eval
      (Twin.Body.Kernel.inductive.check_recursor_rules input checks d).entry q = .ok (a, rest)) :
    a.2.1.env = input.env := by
  rw [Twin.Body.Kernel.inductive.check_recursor_rules.eq_body] at run
  iterate 2 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  iterate 2 obtain ⟨_, _, _, run⟩ := body_bind_ok run
  iterate 2 obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, _, run⟩ := body_bind_ok run
  obtain ⟨⟨r, ck1⟩, _, _, run⟩ := body_bind_ok run
  have fin := (body_lift_ok run).1
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at fin
  cases Result.ok_injective fin
  rfl

private theorem inductive_check_computation_rules_loop_false_poll_sim {own : Option InputId}
    {iter : core.slice.iter.Iter env.Decl} {input : parse.Input} {checks : nbe.Store} {q rest : Cursor pureSignature}
    {w : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store}
    (wf : SectionInputs input checks)
    (run : (Twin.Body.Kernel.inductive.check_computation_rules_loop iter input checks).eval
      (Twin.Body.Kernel.inductive.check_computation_rules_loop iter input checks).entry q = .ok (w, rest)) :
    FalsePollSim own (inductive.check_computation_rules_loop iter input checks)
      (fun a b => b = a ∧ a.2.1.env = input.env ∧ SectionInputs a.2.1 a.2.2) q w rest := by
  rw [Twin.Body.Kernel.inductive.check_computation_rules_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter env.Decl × parse.Input × nbe.Store) (start : Cursor pureSignature)
      (out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (SectionInputs p.2.1 p.2.2 →
        FalsePollSim own (inductive.check_computation_rules_loop p.1 p.2.1 p.2.2)
          (fun a b => b = a ∧ a.2.1.env = p.2.1.env ∧ SectionInputs a.2.1 a.2.2) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, input, checks) q w rest run).2 wf
  intro _ ⟨it, inp, chk⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun wfC => ?_⟩
  refine (?_ : MBodySpec spec (FalsePollSim own (inductive.check_computation_rules_loop it inp chk)
    (fun a b => b = a ∧ a.2.1.env = inp.env ∧ SectionInputs a.2.1 a.2.2)) _) callCore hcalls start value finish run
  rw [inductive.check_computation_rules_loop.eq_def]
  refine FalsePollSim.lift_bind fun x hx => ?_
  rw [hx, bind_ok]
  rcases x with ⟨_ | d, it1⟩
  · refine FalsePollSim.lift fun y hy => ?_
    cases Result.ok_injective hy
    exact ⟨_, rfl, rfl, rfl, wfC⟩
  · refine FalsePollSim.bind
      (R := fun (a b : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store) =>
        b = a ∧ a.2.1.env = inp.env ∧ SectionInputs a.2.1 a.2.2) hpre
      (FalsePollSim.ofBody fun q a rest run => inductive_check_recursor_rules_false_poll_sim wfC q a rest run)
      fun r r' hr => ?_
    obtain ⟨rfl, env1, wf1⟩ := hr
    rcases r' with ⟨_ | e, inp1, chk1⟩
    · refine FalsePollSim.call fun q w mid hspec => ?_
      exact (hspec.2 wf1).mono fun a b hab => ⟨hab.1, hab.2.1.trans env1, hab.2.2⟩
    · refine FalsePollSim.lift fun y hy => ?_
      cases Result.ok_injective hy
      exact ⟨_, rfl, rfl, env1, wf1⟩

/-- `check_computation_rules` (`inductive.rs`) on section inputs simulates the source: each recursor's checker is
dropped into the input's terms and store, so the source returns the same value, and the environment is kept. -/
theorem inductive_check_computation_rules_false_poll_sim {own : Option InputId}
    {input : parse.Input} {checks : nbe.Store} {recs : Slice env.Decl}
    (terms : TermsFlatWF input.t) (levelMap : Layered.Nbe.LevelMapFlatOK input.t.u) (names : ArenaWF input.env.names)
    (decls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK input.env) (storeLevels : ArenaWF checks.u.levels)
    (storeMap : Layered.Nbe.LevelMapFlatOK checks.u) :
    BodySim own (Twin.Body.Kernel.inductive.check_computation_rules input checks recs)
      (inductive.check_computation_rules input checks recs) (fun a b => b = a ∧ a.2.1.env = input.env) := by
  rw [Twin.Body.Kernel.inductive.check_computation_rules.eq_body]
  unfold inductive.check_computation_rules
  refine BodySim.lift_bind fun it hit => ?_
  rw [hit, bind_ok]
  exact fun q w rest run => (inductive_check_computation_rules_loop_false_poll_sim
    ⟨terms, levelMap, names, decls, nameMap, storeLevels, storeMap⟩ run).mono fun a b hab => ⟨hab.1, hab.2.1⟩

private theorem inductive_check_recursor_rules_success {own : Option InputId}
    {input : parse.Input} {checks : nbe.Store} {d : env.Decl} (nameMap : NameMapFlatOK input.env) :
    BodySuccess own (Twin.Body.Kernel.inductive.check_recursor_rules input checks d) okResult (fun _ => True) := by
  rw [Twin.Body.Kernel.inductive.check_recursor_rules.eq_body]
  iterate 2 refine BodySuccess.lift_bind fun _ _ => ?_
  refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
  refine BodySuccess.quiet_bind (by reads_within) fun _ => ?_
  iterate 2 refine BodySuccess.lift_bind fun _ _ => ?_
  refine BodySuccess.bind (accept₁ := fun _ => True) (ready₁ := fun ck : check.Checker => ck.en.aborted = false)
    (fun q ck rest run legal _ => ⟨allFalsePolls_of_quiet (by reads_within) run, ?_⟩)
    (fun ck ready => ?_) fun _ h => absurd trivial h
  · obtain ⟨used, -, legalUsed, exact⟩ := eval_to_consumed _ legal run
    exact (checker_with_safety_sim (fun _ => nameMap) legalUsed exact).choose_spec.2.2.1.1
  refine BodySuccess.bind (inductive_recursor_rules_preserve_types_success ready) (fun _ _ => ?_) fun r bad => ?_
  · exact BodySuccess.lift fun _ _ _ => trivial
  · refine BodyRefuses.lift fun y hy => ?_
    rcases r with ⟨r, ck1⟩
    simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at hy
    cases Result.ok_injective hy
    exact bad

private theorem inductive_check_computation_rules_loop_success {own : Option InputId}
    {iter : core.slice.iter.Iter env.Decl} {input : parse.Input} {checks : nbe.Store} {q rest : Cursor pureSignature}
    {w : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store}
    (nameMap : NameMapFlatOK input.env)
    (run : (Twin.Body.Kernel.inductive.check_computation_rules_loop iter input checks).eval
      (Twin.Body.Kernel.inductive.check_computation_rules_loop iter input checks).entry q = .ok (w, rest)) :
    SuccessPolls own okResult (fun _ => True) q w rest := by
  rw [Twin.Body.Kernel.inductive.check_computation_rules_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter env.Decl × parse.Input × nbe.Store) (start : Cursor pureSignature)
      (out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store)
      (finish : Cursor pureSignature) : Prop :=
    (∃ u, start = u ++ finish) ∧
      (NameMapFlatOK p.2.1.env → SuccessPolls own okResult (fun _ => True) start out finish)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (iter, input, checks) q w rest run).2 nameMap
  intro _ ⟨it, inp, chk⟩ callCore hcalls start value finish run
  have hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid := fun _ _ _ _ _ h => h.1
  refine ⟨member_prefix (fun j x q w mid h => (hcalls j x q w mid h).1) _ _ run, fun nameMapC => ?_⟩
  refine (?_ : MBodySpec spec (SuccessPolls own okResult (fun _ => True)) _) callCore hcalls start value finish run
  refine SuccessPolls.lift_bind fun x hx => ?_
  rcases x with ⟨_ | d, it1⟩
  · exact SuccessPolls.lift fun _ _ _ => trivial
  · refine SuccessPolls.bind (accept₁ := okResult) (ready₁ := fun a => a.2.1.env = inp.env) hpre
      (SuccessPolls.ofBody fun q a rest run legal accepted => ?_) (fun r env1 => ?_) fun r bad => ?_
    · exact ⟨(inductive_check_recursor_rules_success nameMapC q a rest run legal accepted).1,
        inductive_check_recursor_rules_env run⟩
    · rcases r with ⟨_ | e, inp1, chk1⟩
      · exact SuccessPolls.call fun q w mid hspec => hspec.2 (env1 ▸ nameMapC)
      · refine SuccessPolls.lift fun y hy accepted => ?_
        cases Result.ok_injective hy
        obtain ⟨_, h⟩ := accepted
        cases h
    · rcases r with ⟨v | e, inp1, chk1⟩
      · exact absurd ⟨v, rfl⟩ bad
      · refine refuses_lift fun y hy => ?_
        cases Result.ok_injective hy
        exact bad

theorem inductive_check_computation_rules_success {own : Option InputId}
    {input : parse.Input} {checks : nbe.Store} {recs : Slice env.Decl} (nameMap : NameMapFlatOK input.env) :
    BodySuccess own (Twin.Body.Kernel.inductive.check_computation_rules input checks recs) okResult
      (fun _ => True) := by
  rw [Twin.Body.Kernel.inductive.check_computation_rules.eq_body]
  refine BodySuccess.lift_bind fun _ _ => ?_
  exact fun q w rest run => inductive_check_computation_rules_loop_success nameMap run

end Layered.Stateful.EvalPollSim
