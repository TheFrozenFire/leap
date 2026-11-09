import Proof.Inductive.EvaluatorIssuance
import Proof.Inductive.CheckSequence

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

namespace Needs

/-- Full checker entry points retain operational issuance for the same output ghost as their inference and source-reading evidence. -/
def IssuedCheckCalls (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ {kind before after input}, CheckCall kind before input after →
    ∀ {W G frame captured context},
    Inv W G frame names before.en → W.Closed →
    ∀ (ambient : AmbientLocals context),
    Terms.TermsWF before.en.t before.en.env ambient.assignment →
    LocalContextReads before.en.t before.en.env before.en.locals.val context →
    EnvRep (Rd.ofEngine names before.en) nbe.ROOT captured → captured.Below frame.depth →
    TermScoping W frame input →
    IssuedCheckerPost W names G frame before.en (.Ok (), after.en) ambient.assignment
      (fun world target _ _ _ => CheckEvidence world target captured after.en.t after.en.env
        (localTypes context) (kind, input))

end Needs

/-- The evaluator entry contracts retain issuance and semantic evidence on the same output ghost. -/
theorem issuedCheckCalls_of_core {names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (gate : Needs.NativeTermsFrame) (readback : Needs.Readback names) :
    Needs.IssuedCheckCalls names := by
  intro kind before after input call W G frame captured context inv closed ambient hw telescope root below termScope
  intro result positive
  obtain ⟨world, growth, environment, locals, nodes, levels, carry, wf,
    target, next, ghost, frames, invariant, storage, checked⟩ :=
    call.refines core gate readback inv closed ambient hw telescope root below termScope result positive
  exact ⟨world, growth, environment, locals, nodes, levels, carry, wf,
    target, next, ghost, frames, invariant, storage, storage.issuance, checked⟩

/-- Ordered installer checks compose their actual semantic evidence and operational issuance for the same sequence of output ghosts. -/
theorem CheckSequence.refines_issued {names}
    (issuedCalls : Needs.IssuedCheckCalls names)
    {before after entries} (checks : CheckSequence before entries after)
    {W G Δ σ context}
    (inv : Inv W G Δ names before.en) (closed : W.Closed)
    (ambient : AmbientLocals context)
    (hw : Terms.TermsWF before.en.t before.en.env ambient.assignment)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT σ) (below : σ.Below Δ.depth)
    (scopeInput : ∀ entry ∈ entries, Needs.TermScoping W Δ entry.2) :
    Needs.IssuedCheckerPost W names G Δ before.en (.Ok (), after.en) ambient.assignment
      (fun world d _ _ _ => List.Forall
        (CheckEvidence world d σ after.en.t after.en.env (localTypes context)) entries) := by
  induction checks generalizing W G Δ with
  | nil =>
    intro _ _
    exact ⟨W, .refl _ _ _, rfl, rfl, List.prefix_refl _, List.prefix_refl _,
      Needs.StoreInvariantPreserved.of_storage rfl rfl, hw,
      G, Δ, .refl _ _, .refl _, inv, .refl _, Nbe.EvaluatorIssuance.refl G _, trivial⟩
  | @cons kind input start middle final rest call tail ih =>
    obtain ⟨W1, wx1, env1, locals1, nodes1, levels1, carry1, hw1,
      G1, Δ1, hg1, hf1, inv1, hx1, issued1, checked⟩ :=
      issuedCalls call inv closed ambient hw telescope root below
        (scopeInput (kind, input) (by simp)) () rfl
    dsimp only at wx1 env1 locals1 nodes1 levels1 hw1
    have head := checked
    have closed1 := wx1.closed closed hw1 inv1.world
    have below1 : σ.Below Δ1.depth := by rw [hf1.depth]; exact below
    have growth1 : ReadingExtends start.en.t middle.en.t start.en.env middle.en.env := by
      refine ⟨arenaExtends_of_prefix nodes1, arenaExtends_of_prefix levels1, ?_⟩
      rw [env1]
      exact .refl _
    have telescope1 : LocalContextReads middle.en.t middle.en.env middle.en.locals.val context := by
      rw [locals1]
      exact localContextReads_mono telescope growth1
    obtain ⟨W2, wx2, env2, locals2, nodes2, levels2, carry2, hw2,
      G2, Δ2, hg2, hf2, inv2, hx2, issued2, checkedTail⟩ :=
      ih inv1 closed1 hw1 telescope1 (root.mono hx1) below1
        (fun entry member => (scopeInput entry (by simp [member])).transport wx1.toWorldExtends closed hf1)
        () rfl
    dsimp only at wx2 env2 locals2 nodes2 levels2 hw2
    have growth2 : ReadingExtends middle.en.t final.en.t middle.en.env final.en.env := by
      refine ⟨arenaExtends_of_prefix nodes2, arenaExtends_of_prefix levels2, ?_⟩
      rw [env2]
      exact .refl _
    have wx2' : TermsWorldExtends W1 W2 middle.en.t final.en.t start.en.env := by
      simpa only [env1] using wx2
    have growth2' : ReadingExtends middle.en.t final.en.t start.en.env start.en.env :=
      ⟨growth2.nodes, growth2.levels, .refl _⟩
    intro result positive
    refine ⟨W2, wx1.trans wx2' nodes1 levels1 growth2', env2.trans env1,
      locals2.trans locals1, nodes1.trans nodes2, levels1.trans levels2, carry1.trans carry2 locals1, hw2,
      G2, Δ2, hg1.trans hg2 hx1, hf1.trans hf2, inv2, hx1.trans hx2, issued1.trans issued2, ?_⟩
    show List.Forall _ ((kind, input) :: rest)
    rw [List.forall_cons]
    exact ⟨head.transport wx2.toWorldExtends closed1 growth2 hf2, checkedTail⟩


/-- Ordered installer checks retain the bounds needed to initialize the following checker from their final store. -/
theorem CheckSequence.refines_bounded {names}
    (issuedCalls : Needs.IssuedCheckCalls names)
    {before after entries} (checks : CheckSequence before entries after)
    {W G Δ σ context}
    (inv : Inv W G Δ names before.en) (closed : W.Closed)
    (bounds : CheckerPhaseBounds G before.en.s)
    (ambient : AmbientLocals context)
    (hw : Terms.TermsWF before.en.t before.en.env ambient.assignment)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT σ) (below : σ.Below Δ.depth)
    (scopeInput : ∀ entry ∈ entries, Needs.TermScoping W Δ entry.2) :
    CheckerPost W names G Δ before.en (.Ok (), after.en) ambient.assignment
      (fun world d ghost reader _ => CheckerPhaseBounds ghost reader.s ∧ List.Forall
        (CheckEvidence world d σ after.en.t after.en.env (localTypes context)) entries) := by
  intro result positive
  obtain ⟨world, growth, environment, locals, nodes, levels, carry, wf,
    ghost, frame, ghostGrowth, frameGrowth, invariant, storage, issued, evidence⟩ :=
    checks.refines_issued issuedCalls inv closed ambient hw telescope root below scopeInput result positive
  exact ⟨world, growth, environment, locals, nodes, levels, carry, wf,
    ghost, frame, ghostGrowth, frameGrowth, invariant, storage, bounds.evaluator issued, evidence⟩


end Kernel.Proof.Inductive
