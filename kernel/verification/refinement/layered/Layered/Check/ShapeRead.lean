import Layered.Check.RecursorIH

/-!
# A Recorded Shape, Read Closed

The positivity check records a recursive field's shape as a Π over the locals opened before the field and the
field's own argument locals, ending in the field's family. Read with nothing open, the shape is a closed type; when
each local's type reads as the next entry of a target telescope, the shape reads as the Π of that telescope over the
family's reading.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalTele ExprDenotes liftFree arenaCell UnivDenotes)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- Locals whose types read, one after another, as the entries of a target telescope `X` over `P`: each local's type
reads over `P` extended by the entries before it (its stacked locals read as their stack variables) as a type
convertible to the next entry. -/
inductive LocalsRead (L : LogicalWorld) {k : Nat} (φ₀ : U32 → Option (Var k)) :
    (clos : List U32) → Metalean.Ctx L.ζ L.ps.length 0 (k + clos.length) → List (U32 × RawTerm) →
    {m : Nat} → Metalean.Ctx L.ζ L.ps.length (k + clos.length) m → Prop where
  | nil {clos : List U32} {P : Metalean.Ctx L.ζ L.ps.length 0 (k + clos.length)} : LocalsRead L φ₀ clos P List.nil .nil
  | cons {clos : List U32} {P : Metalean.Ctx L.ζ L.ps.length 0 (k + clos.length)} {q : U32 × RawTerm}
      {rest : List (U32 × RawTerm)} {A : Expr L.ζ L.ps.length (k + clos.length)} {m : Nat}
      {X' : Metalean.Ctx L.ζ L.ps.length (k + (q.1 :: clos).length) m}
      (hty : ∃ (h : U32) (A' : Expr L.ζ L.ps.length (k + clos.length)), RawTermDenotes L.nodes h q.2 ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele P) (extendFreeStack φ₀ clos) h A' ∧
        ExprProjTeleOK L.E L.B L.nodes h A' ∧ L.E[P] ⊢ A' ≡ A typ)
      (hfr : φ₀ q.1 = none) (hnot : q.1 ∉ clos)
      (hrest : LocalsRead L φ₀ (q.1 :: clos) (P.snoc A) rest X') :
      LocalsRead L φ₀ clos P (q :: rest) ((Tele.nil.snoc A) ++ X')

/-- **Locals read against a target.** Locals whose types read as the entries of `X` over `P` bind over any frame `Γ`
entrywise convertible to `P` as a telescope `Δ` with `Γ ++ Δ` entrywise convertible to `P ++ X`. -/
theorem LocalsRead.bind {L : LogicalWorld} {k : Nat} {φ₀ : U32 → Option (Var k)} :
    ∀ {clos : List U32} {P : Metalean.Ctx L.ζ L.ps.length 0 (k + clos.length)} {qs : List (U32 × RawTerm)}
      {m : Nat} {X : Metalean.Ctx L.ζ L.ps.length (k + clos.length) m},
      LocalsRead L φ₀ clos P qs X →
      ∀ (Γ : Metalean.Ctx L.ζ L.ps.length 0 (k + clos.length)), L.E[Γ] ⊢ ok → CtxEquiv L.E Γ P → L.E[P] ⊢ ok →
      ∃ (clos' : List U32) (hm : m = k + clos'.length)
        (Δ : Metalean.Ctx L.ζ L.ps.length (k + clos.length) (k + clos'.length)),
        clos' = (qs.map (·.1)).reverse ++ clos ∧
        BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φ₀ clos (varTele Γ) qs clos' Δ
          (varTele (Γ ++ Δ)) ∧
        L.E[Γ ++ Δ] ⊢ ok ∧ CtxEquiv L.E (Γ ++ Δ) (P ++ (hm ▸ X)) := by
  intro clos P qs m X h
  induction h with
  | @nil clos P =>
    intro Γ hΓ hΓP _
    exact ⟨clos, rfl, .nil, by simp, .nil, hΓ, hΓP⟩
  | @cons clos P q rest A m X' hty hfr hnot hrest ih =>
    intro Γ hΓ hΓP hP
    obtain ⟨h, A', hR, hD, hPj, hEq⟩ := hty
    obtain ⟨u, hAu⟩ := hEq.left
    have hD' := exprDenotes_ctxEquiv_toLeft (Ξ₁ := varTele Γ) hD (by rw [varTele_letSubst, varTele_letSubst])
      (by rw [varTele_toCtx, varTele_toCtx]; exact hΓP) (by rw [varTele_toCtx]; exact hP)
      ⟨_, by rw [varTele_toCtx, varTele_letSubst, Expr.subst_id]; exact hAu⟩
    have hAΓ : L.E[Γ] ⊢ A' : .sort u := ctxEquiv_toLeft hΓP hAu
    have hΓA : L.E[Γ.snoc A'] ⊢ ok := .snoc hΓ ⟨u, hAΓ⟩
    have hAeq : L.E[Γ] ⊢ A' ≡ A typ := typeEq_ctxEquiv_toLeft hΓP hEq
    have hPA : L.E[P.snoc A] ⊢ ok := by
      obtain ⟨v, hv⟩ := hEq.right
      exact .snoc hP ⟨v, hv⟩
    obtain ⟨clos', hm, Δr, hclos', hb, hok, hctx⟩ :=
      ih (Γ.snoc A') hΓA (.snoc hΓP hAeq) hPA
    subst hm
    refine ⟨clos', rfl, (Tele.nil.snoc A') ++ Δr, by rw [hclos']; simp, ?_, ?_, ?_⟩
    · have hassoc : Γ ++ ((Tele.nil.snoc A') ++ Δr) = (Γ.snoc A') ++ Δr := by
        rw [← Tele.append_assoc]; rfl
      rw [hassoc]
      exact .cons hfr hnot hR hD' hPj hb
    · have hassoc : Γ ++ ((Tele.nil.snoc A') ++ Δr) = (Γ.snoc A') ++ Δr := by
        rw [← Tele.append_assoc]; rfl
      rw [hassoc]; exact hok
    · have hassoc : Γ ++ ((Tele.nil.snoc A') ++ Δr) = (Γ.snoc A') ++ Δr := by
        rw [← Tele.append_assoc]; rfl
      have hassocP : P ++ ((Tele.nil.snoc A) ++ X') = (P.snoc A) ++ X' := by
        rw [← Tele.append_assoc]; rfl
      rw [hassoc]
      simpa [hassocP] using hctx

#print axioms LocalsRead.bind

/-- **A recorded shape, read closed.** A binder list over locals whose types read as the entries of `X`, closing a
body whose reading over `X` (the locals read as their stack variables) is `F`, reads with nothing open as a type
convertible to `X.pi F`. -/
theorem shape_closed_read {L : LogicalWorld} {qs : List (U32 × RawTerm)}
    {X : Metalean.Ctx L.ζ L.ps.length 0 (0 + ((qs.map (·.1)).reverse).length)}
    (hX : LocalsRead L (k := 0) (fun _ => none) List.nil Tele.nil qs X) (hokX : L.E[X] ⊢ ok)
    (hnd : ((qs.map (·.1)).reverse).Nodup)
    {hb : U32} {body : RawTerm} {F : Expr L.ζ L.ps.length (0 + ((qs.map (·.1)).reverse).length)}
    (hbR : RawTermDenotes L.nodes hb body)
    (hbD : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele X)
      (extendFreeStack (k := 0) (fun _ => none) ((qs.map (·.1)).reverse)) hb F)
    (hbP : ExprProjTeleOK L.E L.B L.nodes hb F) (hbT : L.E[X] ⊢ F typ)
    {a : U32} (ha : RawTermDenotes L.nodes a (bindRaw false qs body)) :
    ∃ S : Expr L.ζ L.ps.length 0,
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) a S ∧
      ExprProjTeleOK L.E L.B L.nodes a S ∧ L.E[.nil] ⊢ S ≡ X.pi F typ := by
  obtain ⟨clos', hm', Δ, hclos', hbind, hok, hctx⟩ := hX.bind Tele.nil .nil CtxEquiv.nil .nil
  have hc : clos' = (qs.map (·.1)).reverse := by rw [hclos', List.append_nil]
  subst hc
  cases hm'
  have hctx' : CtxEquiv L.E Δ X := by simpa using hctx
  rw [Tele.nil_append] at hok
  have hbD' := exprDenotes_ctxEquiv_toLeft (Ξ₁ := varTele (Tele.nil ++ Δ)) hbD
    (by rw [varTele_letSubst, varTele_letSubst]) (by rw [varTele_toCtx, varTele_toCtx, Tele.nil_append]; exact hctx')
    (by rw [varTele_toCtx]; exact hokX)
    (by obtain ⟨u, hu⟩ := hbT; exact ⟨_, by rw [varTele_toCtx, varTele_letSubst, Expr.subst_id]; exact hu⟩)
  have hread := bindRaw_read (Γ := Tele.nil) (φC := fun _ => none) hbind (fun _ _ => rfl) hnd hbR hbD' hbP ha
  refine ⟨_, hread.1, hread.2, ?_⟩
  have hFF : L.E[Δ] ⊢ F ≡ F typ := typeEq_ctxEquiv_toLeft hctx' (IsType.typeEq hbT)
  exact ctxEquiv_pi_typeEq L.hE hok hctx' hFF

#print axioms shape_closed_read

end Layered.Check
