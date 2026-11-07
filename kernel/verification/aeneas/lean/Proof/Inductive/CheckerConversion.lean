import Proof.Inductive.InputScoping
import Proof.Nbe.Reduction

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

open Nbe

/-- Term-level evaluation uses the root environment and the evaluator's ordinary evaluation contract. -/
theorem checker_eval_term {W names} (core : Needs.EvaluatorCore W names)
    {before : nbe.Engine} {e out G Δ σ}
    (h : nbe.Engine.eval_term before e = ok out)
    (inv : Inv W G Δ names before) (root : EnvRep (Rd.ofEngine names before) nbe.ROOT σ)
    (below : σ.Below Δ.depth) (scopeInput : TermScoped W Δ.termLocals.length e) :
    EnginePost W names G Δ before out
      (fun Δ' G' => ValOut σ.Below (G.termOrigin W Δ nbe.ROOT e)
        (fun d a => EvalD W d σ e a) Δ' G') := by
  exact (Needs.eval core).1 before nbe.ROOT e out h G Δ σ inv root below
    (inv.handles.root_usable G rfl Δ) scopeInput

/-- Inference at a term-level checker uses the root environment and the requested checking grade. -/
theorem checker_infer_term {W names} (core : Needs.EvaluatorCore W names)
    {before : nbe.Engine} {e check out G Δ σ}
    (h : nbe.Engine.infer_term before check e = ok out)
    (inv : Inv W G Δ names before) (root : EnvRep (Rd.ofEngine names before) nbe.ROOT σ)
    (below : σ.Below Δ.depth) (scopeInput : TermScoped W Δ.termLocals.length e) :
    EnginePost W names G Δ before out
      (fun Δ' G' => ValOut σ.Below (G.termOrigin W Δ nbe.ROOT e)
        (fun d a => InferD W d (if check then .full else .io) σ e a) Δ' G') := by
  exact Needs.infer core before check nbe.ROOT e out h G Δ σ inv root below
    (inv.handles.root_usable G rfl Δ) scopeInput

/-- The origin of a term-level evaluation is usable in its current frame. -/
theorem checker_term_origin {W names G Δ} {before : nbe.Engine}
    (inv : Inv W G Δ names before) (e : U32) :
    (G.termOrigin W Δ nbe.ROOT e).Allows Δ := by
  exact LocalOrigin.join_allows (inv.handles.root_usable G rfl Δ) (termOrigin_allows W Δ e)

/-- A successful positive `Checker.defeq` verdict has two actual evaluations and a code-level conversion derivation in the final frame. Both evaluations and their handle readings survive the intervening calls; errors and negative verdicts still preserve the evaluator invariant. -/
theorem checker_defeq_spec {W names} (core : Needs.EvaluatorCore W names)
    {before : check.Checker} {a b out G Δ σ}
    (h : check.Checker.defeq before a b = ok out)
    (inv : Inv W G Δ names before.en) (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT σ)
    (below : σ.Below Δ.depth)
    (scopeA : TermScoped W Δ.termLocals.length a) (scopeB : TermScoped W Δ.termLocals.length b) :
    EnginePost W names G Δ before.en (out.1, out.2.en)
      (fun d _ _ verdict => verdict = true → ∃ x y,
        EvalD W d σ a x ∧ EvalD W d σ b y ∧ ConvD W d x y) := by
  unfold check.Checker.defeq at h
  obtain ⟨⟨ra, en1⟩, ha, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, inv1, hx1, hqa⟩ := checker_eval_term core ha inv root below scopeA
  cases ra with
  | Err error =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, inv1, hx1, by simp⟩
  | Ok va =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨x, hrx, hbx, hux, hax⟩ := hqa va rfl
    have hua := hf1.usable (checker_term_origin inv a)
    have huv : G1.UsableVal Δ1 va := hux _ hua
    obtain ⟨⟨rb, en2⟩, hb, h⟩ := bind_eq_ok h
    have below1 : σ.Below Δ1.depth := by rw [hf1.depth]; exact below
    obtain ⟨G2, Δ2, hg2, hf2, inv2, hx2, hqb⟩ :=
      checker_eval_term core hb inv1 (root.mono hx1) below1 (by simpa only [hf1.termLocals] using scopeB)
    cases rb with
    | Err error =>
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      cases Result.ok_injective h
      exact ⟨G2, Δ2, hg1.trans hg2 hx1, hf1.trans hf2, inv2, hx1.trans hx2, by simp⟩
    | Ok vb =>
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      obtain ⟨y, hry, hby, huy, hbyEval⟩ := hqb vb rfl
      have hub := hf2.usable (checker_term_origin inv1 b)
      have huv2 : G2.UsableVal Δ2 va := by
        obtain ⟨node, hn⟩ : ∃ node, (Rd.ofEngine names en1).slotVal va = some node := by
          cases hrx <;> exact ⟨_, by assumption⟩
        unfold Ghost.UsableVal
        rw [hg2.vals va node hn]
        exact hf2.usable huv
      have huvb : G2.UsableVal Δ2 vb := huy _ hub
      obtain ⟨⟨verdict, en3⟩, hc, h⟩ := bind_eq_ok h
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      cases Result.ok_injective h
      have hbx2 : x.Below Δ2.depth := by rw [hf2.depth]; exact hbx _ below1
      have hby2 : y.Below Δ2.depth := hby _ (by rw [hf2.depth]; exact below1)
      obtain ⟨G3, Δ3, hg3, hf3, inv3, hx3, hqc⟩ :=
        Needs.conv_types core en2 va vb _ hc G2 Δ2 x y inv2 (hrx.mono hx2) hry hbx2 hby2 huv2 huvb
      refine ⟨G3, Δ3, (hg1.trans hg2 hx1).trans hg3 (hx1.trans hx2),
        (hf1.trans hf2).trans hf3, inv3, (hx1.trans hx2).trans hx3, ?_⟩
      intro value hv positive
      cases hv
      refine ⟨x, y, ?_, ?_, ?_⟩
      · exact (((hax.grow hg2.locals).grow hg3.locals).frameGrows (hf2.trans hf3)).here inv3.current
          ((hf2.trans hf3).usable hua)
      · exact ((hbyEval.grow hg3.locals).frameGrows hf3).here inv3.current (hf3.usable hub)
      · exact (hqc value rfl positive).here inv3.current
          (hf3.usable (LocalOrigin.join_allows huv2 huvb))

end Kernel.Proof.Inductive
