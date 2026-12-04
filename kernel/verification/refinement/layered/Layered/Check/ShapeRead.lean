import Layered.Check.RecursorIH

/-!
# A Recorded Shape's Body

The positivity check records a recursive field's shape as a Π over the locals opened before the field and the
field's own argument locals, ending in the field's family. Past the locals opened before the field, the shape is a Π
over the argument locals; when each argument's type reads as the next entry of a target telescope, the argument
locals bind as a telescope convertible to it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalTele ExprDenotes liftFree arenaCell UnivDenotes)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- A local the stack map leaves unmapped is neither stacked nor mapped by the base. -/
theorem extendFreeStack_eq_none {k : Nat} {φ₀ : U32 → Option (Var k)} :
    ∀ {clos : List U32} {x : U32}, extendFreeStack φ₀ clos x = none → x ∉ clos ∧ φ₀ x = none
  | [], _, h => ⟨List.not_mem_nil, h⟩
  | y :: ys, x, h => by
    simp only [extendFreeStack, extendFree] at h
    split at h
    · cases h
    · rename_i hne
      have h' : extendFreeStack φ₀ ys x = none := by
        simp only [liftFree, Option.map_eq_none_iff] at h; exact h
      obtain ⟨h1, h2⟩ := extendFreeStack_eq_none h'
      exact ⟨fun hm => (List.mem_cons.mp hm).elim (fun he => hne he) h1, h2⟩

/-- **Locals read against a target.** Locals whose types read as the entries of `X` over `P` bind over any frame `Γ`
entrywise convertible to `P` as a telescope `Δ` with `Γ ++ Δ` entrywise convertible to `P ++ X`. -/
theorem LocalsRead.bind {L : LogicalWorld} {k : Nat} {φ₀ : U32 → Option (Var k)} :
    ∀ (qs : List (U32 × RawTerm)) {clos : List U32} {P : Metalean.Ctx L.ζ L.ps.length 0 (k + clos.length)}
      {m : Nat} {X : Metalean.Ctx L.ζ L.ps.length (k + clos.length) m},
      LocalsRead L (extendFreeStack φ₀ clos) P qs X →
      ∀ (Γ : Metalean.Ctx L.ζ L.ps.length 0 (k + clos.length)), L.E[Γ] ⊢ ok → CtxEquiv L.E Γ P → L.E[P] ⊢ ok →
      ∃ (clos' : List U32) (hm : m = k + clos'.length)
        (Δ : Metalean.Ctx L.ζ L.ps.length (k + clos.length) (k + clos'.length)),
        clos' = (qs.map (·.1)).reverse ++ clos ∧
        BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φ₀ clos (varTele Γ) qs clos' Δ
          (varTele (Γ ++ Δ)) ∧
        L.E[Γ ++ Δ] ⊢ ok ∧ CtxEquiv L.E (Γ ++ Δ) (P ++ (hm ▸ X))
  | [], clos, P, m, X, h => by
    intro Γ hΓ hΓP _
    cases h
    exact ⟨clos, rfl, .nil, by simp, .nil, hΓ, hΓP⟩
  | q :: rest, clos, P, m, X, h => by
    intro Γ hΓ hΓP hP
    cases h with
    | @cons _ _ _ _ _ A _ X' hty hfr hrest =>
    obtain ⟨hnot, hfr0⟩ := extendFreeStack_eq_none hfr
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
      LocalsRead.bind (φ₀ := φ₀) rest (clos := q.1 :: clos) hrest (Γ.snoc A') hΓA (.snoc hΓP hAeq) hPA
    subst hm
    have hassoc : Γ ++ ((Tele.nil.snoc A') ++ Δr) = (Γ.snoc A') ++ Δr := by
      rw [← Tele.append_assoc]; rfl
    have hassocP : P ++ ((Tele.nil.snoc A) ++ X') = (P.snoc A) ++ X' := by
      rw [← Tele.append_assoc]; rfl
    refine ⟨clos', rfl, (Tele.nil.snoc A') ++ Δr, by rw [hclos']; simp, ?_, ?_, ?_⟩
    · rw [hassoc]
      exact .cons hfr0 hnot hR hD' hPj hb
    · rw [hassoc]; exact hok
    · rw [hassoc]
      simpa [hassocP] using hctx

#print axioms LocalsRead.bind


end Layered.Check
