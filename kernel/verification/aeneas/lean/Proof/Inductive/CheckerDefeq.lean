import Proof.Inductive.CheckerTerms
import Proof.Inductive.WorldClosure

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

open Nbe

/-- A successful checker call preserves declaration lookup, appends term arenas, preserves `TermsWF` and the evaluator invariant, and establishes its mathematical result in the final world. A failing call renders its error, which ends the check, and establishes nothing. -/
def CheckerPost {α : Type} (W : World) (names : verified_arena.Arena env.NameKey)
    (G : Ghost) (Δ : Ctx) (before : nbe.Engine)
    (out : core.result.Result α error_ast.Error × nbe.Engine)
    (locals : U32 → Option ConLeche.Expr)
    (Q : World → Ctx → Ghost → Rd → α → Prop) : Prop :=
  ∀ v, out.1 = .Ok v → ∃ W', TermsWorldExtends W W' before.t out.2.t before.env ∧
    out.2.env = before.env ∧
    out.2.locals = before.locals ∧
    arenaData before.t.scope.nodes <+: arenaData out.2.t.scope.nodes ∧
    arenaData before.t.u.levels <+: arenaData out.2.t.u.levels ∧
    Needs.StoreInvariantPreserved before out.2 ∧
    Terms.TermsWF out.2.t out.2.env locals ∧
    ∃ G' Δ', GhostExtends G G' (Rd.ofEngine names before) ∧ FrameGrows Δ Δ' ∧
      Inv W' G' Δ' names out.2 ∧ EngineExtends G G' (Rd.ofEngine names before) (Rd.ofEngine names out.2) ∧
      Q W' Δ' G' (Rd.ofEngine names out.2) v

/-- Successful conversion compares evaluations of the two input terms in the final world and frame. Existing value handles and their usability survive the intervening calls. -/
theorem checker_defeq_terms_spec {W names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    {before : check.Checker} {a b out G Δ σ locals}
    (h : check.Checker.defeq before a b = ok out)
    (inv : Inv W G Δ names before.en) (closed : W.Closed)
    (hw : Terms.TermsWF before.en.t before.en.env locals)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT σ) (below : σ.Below Δ.depth)
    (scopeA : Needs.TermScoping W Δ a) (scopeB : Needs.TermScoping W Δ b) :
    CheckerPost W names G Δ before.en (out.1, out.2.en) locals
      (fun world d _ _ verdict => verdict = true → ∃ x y,
        EvalD world d σ a x ∧ EvalD world d σ b y ∧ (ConvD world d x y ∨ ConvD world d y x)) := by
  unfold check.Checker.defeq at h
  obtain ⟨⟨ra, en1⟩, ha, h⟩ := bind_eq_ok h
  have posta := checker_eval_term_terms (core W) ha inv hw root below scopeA.bound
  cases ra with
  | Err error =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases Result.ok_injective h
    intro _ success
    cases success
  | Ok va =>
    obtain ⟨W1, wx1, env1, locals1, nodes1, levels1, carry1, hw1, G1, Δ1, hg1, hf1, inv1, hx1, hqa⟩ :=
      posta va rfl
    dsimp only at env1
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨x, hrx, hbx, hux, hax⟩ := hqa
    have hua := hf1.usable (checker_term_origin inv a)
    have huv : G1.UsableVal Δ1 va := hux _ hua
    have evalA : EvalD W1 Δ1 σ a x :=
      wx1.toWorldExtends.derives closed (hax.here inv1.current hua)
    have closed1 := wx1.closed closed hw1 inv1.world
    obtain ⟨⟨rb, en2⟩, hb, h⟩ := bind_eq_ok h
    have below1 : σ.Below Δ1.depth := by rw [hf1.depth]; exact below
    have postb := checker_eval_term_terms (core W1) hb inv1 hw1 (root.mono hx1) below1
      (scopeB.transport wx1.toWorldExtends closed hf1).bound
    cases rb with
    | Err error =>
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      cases Result.ok_injective h
      intro _ success
      cases success
    | Ok vb =>
      obtain ⟨W2, wx2, env2, locals2, nodes2, levels2, carry2, hw2, G2, Δ2, hg2, hf2, inv2, hx2, hqb⟩ :=
        postb vb rfl
      dsimp only at env2
      have growth2 : ReadingExtends en1.t en2.t en1.env en1.env :=
        ⟨arenaExtends_of_prefix nodes2, arenaExtends_of_prefix levels2, .refl _⟩
      have wx2' : TermsWorldExtends W1 W2 en1.t en2.t before.en.env := by
        simpa only [env1] using wx2
      have growth2' : ReadingExtends en1.t en2.t before.en.env before.en.env :=
        ⟨growth2.nodes, growth2.levels, .refl _⟩
      have both := wx1.trans wx2' nodes1 levels1 growth2'
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      obtain ⟨y, hry, hby, huy, hbyEval⟩ := hqb
      have hub := hf2.usable (checker_term_origin inv1 b)
      have huv2 : G2.UsableVal Δ2 va := by
        obtain ⟨node, hn⟩ : ∃ node, (Rd.ofEngine names en1).slotVal va = some node := by
          cases hrx <;> exact ⟨_, by assumption⟩
        unfold Ghost.UsableVal
        rw [hg2.vals va node hn]
        exact hf2.usable huv
      have huvb : G2.UsableVal Δ2 vb := huy _ hub
      have evalA2 : EvalD W2 Δ2 σ a x :=
        wx2.toWorldExtends.derives closed1 (evalA.locals_mono hf2.extends_)
      have evalB : EvalD W2 Δ2 σ b y :=
        wx2.toWorldExtends.derives closed1 (hbyEval.here inv2.current hub)
      have closed2 := wx2.closed closed1 hw2 inv2.world
      obtain ⟨⟨verdict, en3⟩, hc, h⟩ := bind_eq_ok h
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      cases Result.ok_injective h
      have hbx2 : x.Below Δ2.depth := by rw [hf2.depth]; exact hbx _ below1
      have hby2 : y.Below Δ2.depth := hby _ (by rw [hf2.depth]; exact below1)
      unfold nbe.Engine.types_agree at hc
      obtain ⟨⟨rc, en3'⟩, hcc, hc⟩ := bind_eq_ok hc
      have converted := Needs.TermsEnginePost.of_verdict inv2 hw2
        (Needs.conv_types (core W2) en2 va vb _ hcc G2 Δ2 x y inv2
          (hrx.mono hx2) hry hbx2 hby2 huv2 huvb) hc
      intro value hv
      obtain ⟨W3, wx3, env3, locals3, nodes3, levels3, carry3, hw3, G3, Δ3, hg3, hf3, inv3, hx3, hqc⟩ :=
        converted value hv
      dsimp only at env3
      have wx3' : TermsWorldExtends W2 W3 en2.t en3.t before.en.env := by
        simpa only [env2, env1] using wx3
      have growth3 : ReadingExtends en2.t en3.t before.en.env before.en.env :=
        ⟨arenaExtends_of_prefix nodes3, arenaExtends_of_prefix levels3, .refl _⟩
      refine ⟨W3, both.trans wx3' (nodes1.trans nodes2) (levels1.trans levels2) growth3,
        env3.trans (env2.trans env1), locals3.trans (locals2.trans locals1), (nodes1.trans nodes2).trans nodes3,
        (levels1.trans levels2).trans levels3,
        (carry1.trans carry2 locals1).trans carry3 (locals2.trans locals1), hw3,
        G3, Δ3, (hg1.trans hg2 hx1).trans hg3 (hx1.trans hx2),
        (hf1.trans hf2).trans hf3, inv3, (hx1.trans hx2).trans hx3, ?_⟩
      intro positive
      refine ⟨x, y, ?_, ?_, ?_⟩
      · exact wx3.toWorldExtends.derives closed2 (evalA2.locals_mono hf3.extends_)
      · exact wx3.toWorldExtends.derives closed2 (evalB.locals_mono hf3.extends_)
      · exact ((hqc positive).here inv3.current
          (hf3.usable (LocalOrigin.join_allows huv2 huvb))).imp
            (wx3.toWorldExtends.derives closed2) (wx3.toWorldExtends.derives closed2)

end Kernel.Proof.Inductive
