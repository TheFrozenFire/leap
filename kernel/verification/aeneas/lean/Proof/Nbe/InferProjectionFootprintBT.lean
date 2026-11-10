import Proof.Nbe.SpineElimFootprintBT
import Proof.Nbe.InferCompoundBT
import Proof.Nbe.BinderFootprintBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Projection inference retains the source prefix through subject inference, evaluation and telescope traversal. -/
theorem inferProj_footprint {W names fs} (ih : CoreSpec W names fs)
    (infer : InferFootprintContract W names (Proof.Core.infer fs))
    (projection : ProjectionTypeFootprintContract W names (Proof.Core.projection_type fs))
    {self check env e decl field s out G Δ σ n}
    (call : inferProjBT fs self check env e decl field s = ok out)
    (inv : Inv W G Δ names self) (node : W.node e = some (.Proj decl field s))
    (read : EnvRep (Rd.ofEngine names self) env σ) (below : σ.Below Δ.depth)
    (usable : G.UsableEnv Δ env) (terms : TermScoped W Δ.termLocals.length e)
    (prefixes : StorePrefixInv W (Rd.ofEngine names self))
    (term : TermScoped W n e) (within : σ.LocalPrefix W n) : PrefixPost W names n self out := by
  have subjectTerms : TermScoped W Δ.termLocals.length s := terms.sub node (by simp [nodeChildren])
  have subjectTerm : TermScoped W n s := term.sub node (by simp [nodeChildren])
  have originUsable := LocalOrigin.join_allows usable (termOrigin_allows W Δ s)
  unfold inferProjBT at call
  obtain ⟨⟨r1, en1⟩, inferred, call⟩ := bind_eq_ok call
  obtain ⟨foot1, prefixes1, result1⟩ := infer check self env s _ inferred G Δ σ inv read below usable
    subjectTerms n prefixes subjectTerm within
  cases r1 with
  | Err err => cases Result.ok_injective call; exact ⟨foot1, prefixes1, fun _ he => by cases he⟩
  | Ok st =>
    obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, typed1⟩ := ih.infer self check env s _ inferred G Δ σ
      inv read below usable subjectTerms
    obtain ⟨T, hT, scopeT, originT, _⟩ := typed1 st rfl
    obtain ⟨T', hT', withinT⟩ := result1 st rfl
    cases Reads.functional hT' hT
    have envUse : G1.UsableEnv Δ1 env := by
      change (G1.handles.env env).Allows Δ1
      rw [ghost1.envBT read]
      exact frame1.usable usable
    obtain ⟨⟨r2, en2⟩, evaluated, call⟩ := bind_eq_ok call
    obtain ⟨foot2, prefixes2, result2⟩ := ih.eval_footprint en1 env s _ evaluated G1 Δ1 σ inv1
      (read.mono growth1) (frame1.depth ▸ below) envUse (by rw [frame1.termLocals]; exact subjectTerms)
      n prefixes1 subjectTerm within
    cases r2 with
    | Err err => cases Result.ok_injective call; exact ⟨foot1.trans foot2, prefixes2, fun _ he => by cases he⟩
    | Ok sv =>
      obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, typed2⟩ := ih.eval en1 env s _ evaluated G1 Δ1 σ
        inv1 (read.mono growth1) (frame1.depth ▸ below) envUse (by rw [frame1.termLocals]; exact subjectTerms)
      obtain ⟨S, hS, scopeS, originS, _⟩ := typed2 sv rfl
      obtain ⟨S', hS', withinS⟩ := result2 sv rfl
      cases Reads.functional hS' hS
      have typeUse : G2.UsableVal Δ2 st := by
        change (G2.handles.val st).Allows Δ2
        rw [ghost2.valBT hT]
        exact originT _ ((frame1.trans frame2).usable originUsable)
      obtain ⟨foot3, prefixes3, result3⟩ := projection decl field check en2 sv st out call G2 Δ2 S T inv2 hS
        (hT.mono growth2) (scopeS _ ((frame1.trans frame2).depth ▸ below))
        (scopeT _ ((frame1.trans frame2).depth ▸ below))
        (originS _ (LocalOrigin.join_allows envUse (termOrigin_allows W Δ1 s) |> frame2.usable))
        typeUse n prefixes2 withinS withinT
      exact ⟨(foot1.trans foot2).trans foot3, prefixes3, result3⟩

end Kernel.Proof.Nbe
