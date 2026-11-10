import Proof.Spec.ExecutionSupport
import Proof.Spec.ExecutionContracts
import Proof.Nbe.Evaluation

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint ConLeche

namespace Kernel.Proof.ModelConstruction
open Nbe

universe v
variable {V : Type v} {R : Reading V} {allowed : Name → Prop}

/-- A successful closure allocation returns a slot with exactly the pushed
syntax and captured environment. -/
private theorem pushed_slot {names self self' value handle}
    (call : nbe.Engine.push self value = ok (handle, self')) :
    (Rd.ofEngine names self').slotVal handle = some value := by
  obtain ⟨atEnd, values, appended, rfl⟩ := push_structure call
  change (values.val[handle.val]?).map nbe.Slot.val = some value
  rw [appended, atEnd, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- The generated compound evaluator's lambda and Pi branches deliver
support and a scoped derivation for the actual allocated closure. The frame
premise is checked at each replay frame, including independent-origin replay. -/
theorem eval_compound_closure_support {W names fs G Δ self env σ e out E}
    (ih : CoreSpec W names fs) (matching : ReadingMatches W R)
    (invariant : Inv W G Δ names self)
    (source : EnvRep (Rd.ofEngine names self) env σ)
    (below : σ.Below Δ.depth) (usable : G.UsableEnv Δ env)
    (termScope : TermScoped W Δ.termLocals.length e)
    (reading : Spec.ExprReads R.t R.env R.locals e E)
    (capture : Supported R allowed (.capture σ))
    (sourceSupport : Supported R allowed (.term e))
    (closure : (∃ d b, W.node e = some (.Lam d b)) ∨
      (∃ d b, W.node e = some (.Pi d b)))
    (call : Proof.Core.eval_compound (Proof.Core.body fs) self env e = ok out) :
    EnginePost W names G Δ self out (fun _ _ Rd handle =>
      ∃ value, ReadsVal Rd handle value ∧ Supported R allowed (.value value) ∧
        ∀ frame, Supported R allowed (.frame frame) →
          ScopedDerives W R allowed frame (.eval σ e value)) := by
  obtain ⟨G', Δ', ghosts, frames, valid, growth, post⟩ :=
    eval_compound_semantics W names fs ih self env e out call G Δ σ
      invariant source below usable termScope
  refine ⟨G', Δ', ghosts, frames, valid, growth, fun handle success => ?_⟩
  obtain ⟨value, represented, _, _, _⟩ := post handle success
  have expanded := call
  dsimp only [Proof.Core.eval_compound, Proof.Core.body] at expanded
  obtain ⟨view, viewed, expanded⟩ := bind_eq_ok expanded
  obtain ⟨node, indexed, expanded⟩ := bind_eq_ok expanded
  have actual := invariant.world.terms view e node viewed indexed
  rcases closure with ⟨d, b, lambda⟩ | ⟨d, b, pi⟩
  · rw [lambda] at actual
    cases actual
    obtain ⟨⟨fresh, engine⟩, pushed, expanded⟩ := bind_eq_ok expanded
    cases Result.ok_injective expanded
    cases success
    have same := Reads.functional represented
      (Reads.lam (pushed_slot pushed) (source.mono growth))
    cases same
    have derivation : ∀ frame, Supported R allowed (.frame frame) →
        ScopedDerives W R allowed frame (.eval σ e (.lam d σ b)) :=
      fun frame supported => scoped_lam_of_restriction matching lambda reading supported
        capture sourceSupport ⟨rfl, fun _ _ cell => cell⟩ (Agree.refl _ _ _)
    refine ⟨_, represented, ?_, derivation⟩
    obtain ⟨domain, body⟩ := supported_lam_terms matching lambda reading sourceSupport
    apply supported_value
    intro child member
    simp only [subjectChildren, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> assumption
  · rw [pi] at actual
    cases actual
    obtain ⟨⟨fresh, engine⟩, pushed, expanded⟩ := bind_eq_ok expanded
    cases Result.ok_injective expanded
    cases success
    have same := Reads.functional represented
      (Reads.pi (pushed_slot pushed) (source.mono growth))
    cases same
    have derivation : ∀ frame, Supported R allowed (.frame frame) →
        ScopedDerives W R allowed frame (.eval σ e (.pi d σ b)) :=
      fun frame supported => scoped_pi_of_restriction matching pi reading supported
        capture sourceSupport ⟨rfl, fun _ _ cell => cell⟩ (Agree.refl _ _ _)
    refine ⟨_, represented, ?_, derivation⟩
    obtain ⟨domain, body⟩ := supported_pi_terms matching pi reading sourceSupport
    apply supported_value
    intro child member
    simp only [subjectChildren, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> assumption

/-- The generated lambda and Pi allocation branches preserve memo provenance
and retain root-independent replay for the exact allocated closure. Source
readability is representation evidence, separate from support. -/
theorem eval_compound_closure_dependency_body {history W names fs ghost frame self env capture term out expression}
    (ordinary : CoreSpec W names fs) (matching : ReadingMatches W R)
    (invariant : Inv W ghost frame names self)
    (cache : EvalSupportCache history W R ghost (Rd.ofEngine names self))
    (represented : EnvRep (Rd.ofEngine names self) env capture)
    (below : capture.Below frame.depth) (usable : ghost.UsableEnv frame env)
    (termScope : TermScoped W frame.termLocals.length term)
    (reading : Spec.ExprReads R.t R.env R.locals term expression)
    (closure : (∃ domain body, W.node term = some (.Lam domain body)) ∨
      (∃ domain body, W.node term = some (.Pi domain body)))
    (called : Proof.Core.eval_compound (Proof.Core.body fs) self env term = ok out) :
    DependencyEnginePost history W R names ghost frame self out
      (fun _ => DependencyEvalOut history W R capture term (ghost.termOrigin W frame env term)) := by
  obtain ⟨laterGhost, laterFrame, ghosts, frames, valid, storage, post⟩ :=
    eval_compound_semantics W names fs ordinary self env term out called ghost frame capture
      invariant represented below usable termScope
  have expanded := called
  dsimp only [Proof.Core.eval_compound, Proof.Core.body] at expanded
  obtain ⟨view, viewed, expanded⟩ := bind_eq_ok expanded
  obtain ⟨node, indexed, expanded⟩ := bind_eq_ok expanded
  have actual := invariant.world.terms view term node viewed indexed
  rcases closure with ⟨domain, body, lambda⟩ | ⟨domain, body, pi⟩
  · rw [lambda] at actual
    cases actual
    obtain ⟨⟨handle, engine⟩, pushed, expanded⟩ := bind_eq_ok expanded
    cases Result.ok_injective expanded
    have sameTables : engine.s.eval = self.s.eval ∧ engine.s.local_ids = self.s.local_ids := by
      obtain ⟨_, _, _, rfl⟩ := push_structure pushed
      exact ⟨rfl, rfl⟩
    have flow : DependencyFrameFlow history R frame laterFrame :=
      .of_zero_footprint invariant.frame valid.frame frames
        (fun _ _ _ _ _ => by rw [sameTables.2])
    refine ⟨laterGhost, laterFrame, ghosts, frames, valid, storage,
      cache.mono storage.toStoreExtends ghosts sameTables.1, flow, fun returned success => ?_⟩
    cases success
    obtain ⟨result, resultRead, resultBound, resultOrigin, resultOrdinary⟩ := post handle rfl
    cases Reads.functional resultRead (Reads.lam (pushed_slot pushed) (represented.mono storage))
    exact ⟨_, resultRead, resultBound, resultOrigin, resultOrdinary.evidence trivial,
      dependencyEvalEvidence_lambda matching reading lambda
        ⟨rfl, fun _ _ cell => cell⟩ (Agree.refl _ _ _)⟩
  · rw [pi] at actual
    cases actual
    obtain ⟨⟨handle, engine⟩, pushed, expanded⟩ := bind_eq_ok expanded
    cases Result.ok_injective expanded
    have sameTables : engine.s.eval = self.s.eval ∧ engine.s.local_ids = self.s.local_ids := by
      obtain ⟨_, _, _, rfl⟩ := push_structure pushed
      exact ⟨rfl, rfl⟩
    have flow : DependencyFrameFlow history R frame laterFrame :=
      .of_zero_footprint invariant.frame valid.frame frames
        (fun _ _ _ _ _ => by rw [sameTables.2])
    refine ⟨laterGhost, laterFrame, ghosts, frames, valid, storage,
      cache.mono storage.toStoreExtends ghosts sameTables.1, flow, fun returned success => ?_⟩
    cases success
    obtain ⟨result, resultRead, resultBound, resultOrigin, resultOrdinary⟩ := post handle rfl
    cases Reads.functional resultRead (Reads.pi (pushed_slot pushed) (represented.mono storage))
    exact ⟨_, resultRead, resultBound, resultOrigin, resultOrdinary.evidence trivial,
      dependencyEvalEvidence_pi matching reading pi
        ⟨rfl, fun _ _ cell => cell⟩ (Agree.refl _ _ _)⟩

end Kernel.Proof.ModelConstruction
