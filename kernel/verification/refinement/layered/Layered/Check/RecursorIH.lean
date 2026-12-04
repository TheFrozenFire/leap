import Layered.Check.RecursorMinor
import Layered.Check.ShapePerm

/-!
# A Recursor's Induction Hypotheses

The positivity check records each recursive field's shape: a Π over the constructor's earlier locals and the field's
own argument locals, ending in the application of a block family. A minor premise reopens the shape at its own
parameter and field locals, opens fresh argument locals, and binds the induction hypothesis over them: the motive at
the family's indices applied to the field at the arguments. When the shape's closed reading is convertible to the Π of
the constructor's parameters and earlier fields over the field's telescope and family, the arguments read as that
telescope and the family as that family, for any length of the telescope.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalTele ExprDenotes liftFree arenaCell UnivDenotes)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- **A reopened shape in its own frame.** A closed shape whose reading is convertible to `Pq.pi (Xq.pi Fq)`,
peeled at the reopening locals `oqs` and walked over its argument locals `args`, reads over a frame entrywise
convertible to `Pq`: the arguments bind as a telescope convertible to `Xq` and the family as a type convertible to
`Fq`. -/
theorem shape_reopen_read {L : LogicalWorld} {gs : Option inductive.Gadgets}
    (hG : ∀ g, gs = some g → GadgetsSound L g.unary.val g.binary.val)
    {sh : U32} {rsh : RawTerm} (hsh : RawTermDenotes L.nodes sh rsh) (hmbS : rsh.maxBound = 0)
    {S : Expr L.ζ L.ps.length 0}
    (hSD : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) sh S)
    (hSP : ExprProjTeleOK L.E L.B L.nodes sh S)
    {oqs args : List (U32 × RawTerm)} {a : Nat}
    {Pq : Metalean.Ctx L.ζ L.ps.length 0 (0 + ((oqs.map (·.1)).reverse).length)}
    {Xq : Metalean.Ctx L.ζ L.ps.length (0 + ((oqs.map (·.1)).reverse).length)
      (0 + ((oqs.map (·.1)).reverse).length + a)}
    {Fq : Expr L.ζ L.ps.length (0 + ((oqs.map (·.1)).reverse).length + a)}
    (hSEq : L.E[.nil] ⊢ S ≡ Pq.pi (Xq.pi Fq) typ)
    {rbM rbF : RawTerm} (hpeel : PeelRaw rsh oqs.length rbM) (hfp : FieldPeel gs rbM oqs args rbF)
    (ha : args.length = a) (hpw : (oqs ++ args).Pairwise (fun a b => a.1.val < b.1.val))
    (hloc : ∀ q ∈ args, ∃ h, RawTermDenotes L.nodes h q.2) :
    ∃ (Δq : Metalean.Ctx L.ζ L.ps.length 0 (0 + ((oqs.map (·.1)).reverse).length))
      (ΔA : Metalean.Ctx L.ζ L.ps.length (0 + ((oqs.map (·.1)).reverse).length)
        (0 + (((oqs ++ args).map (·.1)).reverse).length))
      (tF : Expr L.ζ L.ps.length (0 + (((oqs ++ args).map (·.1)).reverse).length))
      (hA : 0 + ((oqs.map (·.1)).reverse).length + a = 0 + (((oqs ++ args).map (·.1)).reverse).length),
      CtxEquiv L.E Δq Pq ∧ L.E[Δq] ⊢ ok ∧
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none)
        ((oqs.map (·.1)).reverse) (varTele Δq) args (((oqs ++ args).map (·.1)).reverse) ΔA (varTele (Δq ++ ΔA)) ∧
      L.E[Δq ++ ΔA] ⊢ ok ∧ CtxEquiv L.E (Δq ++ ΔA) (Pq ++ teleRecast rfl hA Xq) ∧
      L.E[Δq ++ ΔA] ⊢ tF ≡ exprRecast rfl hA Fq typ ∧ (∀ q ∈ args, q.2.maxBound = 0) ∧
      ∃ cEnd, RawTermDenotes L.nodes cEnd rbF ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Δq ++ ΔA)) (fun _ => none) cEnd tF ∧
        ExprProjTeleOK L.E L.B L.nodes cEnd tF := by
  have hlenM : ((oqs.map (·.1)).reverse).length = oqs.length := by simp
  obtain ⟨hpp, hlit⟩ := hpeel.toRawPiPeel
  obtain ⟨Δ, c', R', t', hR', hc', hdT, hpT, hSeq⟩ :=
    exprDenotes_peel .nil sh rsh S hsh hSD hSP ((oqs.map (·.1)).reverse).length
      (fun j hj => hlit j (by omega))
  rw [hlenM, hpp] at hR'
  cases hR'
  rw [Tele.nil_append] at hSeq hdT
  have hSeq' : S = Δ.pi t' := hSeq
  subst hSeq'
  obtain ⟨l, hl⟩ := hSEq.left
  obtain ⟨hΔok, -⟩ := Ctx.pi_isType_inv (Γ := .nil) Δ .nil hl
  rw [Tele.nil_append] at hΔok
  obtain ⟨hΔP, ht'⟩ := ctx_pi_inj L.hE hΔok hSEq
  have hmbM : rbM.maxBound ≤ oqs.length := by have := hpeel.maxBound_le; omega
  obtain ⟨clos', ΔA, tF, hclos', hbind, hokA, hpiA, hmbq, cEnd, hcR, hcD, hcP⟩ :=
    fieldPeel_read (k := 0) (φ₀ := fun _ => none) hG hfp ((oqs.map (·.1)).reverse) Δ c' t' rfl hpw
      (fun _ _ => rfl) hloc hΔok ht'.left hc' hmbM (by rw [liftFreeN_none']; exact hdT) hpT
  subst hclos'
  have hA : 0 + ((oqs.map (·.1)).reverse).length + a = 0 + (((oqs ++ args).map (·.1)).reverse).length := by
    simp [ha]; omega
  -- the opened telescope against the field's telescope
  have hpi2 : L.E[.nil] ⊢ (Δ ++ ΔA).pi tF ≡ (Δ ++ teleRecast rfl hA Xq).pi (exprRecast rfl hA Fq) typ := by
    refine hpiA.trans ?_
    rw [ctx_pi_append', pi_teleRecast]
    exact ctxEquiv_pi_typeEq L.hE hΔok (CtxEquiv.refl hΔok) ht'
  obtain ⟨hctx, htF⟩ := ctx_pi_inj L.hE hokA hpi2
  refine ⟨Δ, ΔA, tF, hA, hΔP, hΔok, hbind, hokA, ?_, htF, hmbq, cEnd, hcR, ?_, hcP⟩
  · refine ctxEquiv_trans hctx (ctxEquiv_append_right (P := fun _ => True) hΔP ?_)
    exact teleWF_of_ok (ctxEquiv_wf_left (ctxEquiv_symm hctx) hokA)
  · rw [liftFreeN_none'] at hcD; exact hcD

#print axioms shape_reopen_read

end Layered.Check
