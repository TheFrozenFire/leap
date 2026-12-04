import Layered.Check.RecursorAssembly

/-!
# A Recursor Row's Binders Against the Public Recursor Telescope

The readings of a recursor row's binder lists live at binder counts `0 + c.length` of their stacks, the public
recursor telescope (`publicRecrTele`) at the signature's counts. The lemmas here relate the two group by group:
each is stated over free binder counts with an equation between them, so the casts vanish by substitution.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalTele ExprDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell UnivDenotes)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- A relative telescope moved to other binder counts. -/
def teleRecast {ζ : Sigs} {ℓ a a' b b' : Nat} (ha : a = a') (hb : b = b') (Δ : Metalean.Ctx ζ ℓ a b) :
    Metalean.Ctx ζ ℓ a' b' := ha ▸ hb ▸ Δ

theorem ctxRecast_append {ζ : Sigs} {ℓ n n' m m' : Nat} (h₁ : n = n') (h₂ : m = m')
    (Γ : Metalean.Ctx ζ ℓ 0 n) (Δ : Metalean.Ctx ζ ℓ n m) :
    ctxRecast rfl h₂ (Γ ++ Δ) = ctxRecast rfl h₁ Γ ++ teleRecast h₁ h₂ Δ := by
  subst h₁ h₂; rfl

theorem pi_ctxRecast {ζ : Sigs} {ℓ n n' : Nat} (h : n = n') (Γ : Metalean.Ctx ζ ℓ 0 n) (t : Expr ζ ℓ n) :
    (ctxRecast rfl h Γ).pi (exprRecast rfl h t) = Γ.pi t := by
  subst h; rfl

theorem pi_teleRecast {ζ : Sigs} {ℓ a a' b b' : Nat} (ha : a = a') (hb : b = b') (Δ : Metalean.Ctx ζ ℓ a b)
    (t : Expr ζ ℓ b) : (teleRecast ha hb Δ).pi (exprRecast rfl hb t) = exprRecast rfl ha (Δ.pi t) := by
  subst ha hb; rfl

theorem typeEq_recast {ζ : Sigs} {E : Env ζ} {ℓ n n' : Nat} (h : n = n') {Γ : Metalean.Ctx ζ ℓ 0 n}
    {A B : Expr ζ ℓ n} (hAB : E[Γ] ⊢ A ≡ B typ) :
    E[ctxRecast rfl h Γ] ⊢ exprRecast rfl h A ≡ exprRecast rfl h B typ := by
  subst h; exact hAB

/-- Π types over telescopes of the same length whose binder counts differ by an equation are convertible only binder
by binder. -/
theorem ctx_pi_inj_cast {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ m m' : Nat} (h : m = m')
    {Γ : Metalean.Ctx ζ ℓ 0 m} {P : Metalean.Ctx ζ ℓ 0 m'} {t : Expr ζ ℓ m} {B : Expr ζ ℓ m'}
    (hΓ : E[Γ] ⊢ ok) (hEq : E[.nil] ⊢ Γ.pi t ≡ P.pi B typ) :
    CtxEquiv E Γ (ctxRecast rfl h.symm P) ∧ E[Γ] ⊢ t ≡ exprRecast rfl h.symm B typ := by
  subst h; exact ctx_pi_inj hE hΓ hEq

/-- Relative form of `ctx_pi_inj_cast`: a Π over `Γ` extended by `Δ` convertible to a Π over `Γ` of a Π over `Δ'`
makes `Δ` and `Δ'` entrywise convertible over `Γ`. -/
theorem ctx_rel_pi_inj {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n m m' : Nat} (h : m = m')
    {Γ : Metalean.Ctx ζ ℓ 0 n} {Δ : Metalean.Ctx ζ ℓ n m} {Δ' : Metalean.Ctx ζ ℓ n m'}
    {t : Expr ζ ℓ m} {s : Expr ζ ℓ m'}
    (hok : E[Γ ++ Δ] ⊢ ok) (hEq : E[.nil] ⊢ (Γ ++ Δ).pi t ≡ Γ.pi (Δ'.pi s) typ) :
    CtxEquiv E (Γ ++ Δ) (Γ ++ teleRecast rfl h.symm Δ') ∧ E[Γ ++ Δ] ⊢ t ≡ exprRecast rfl h.symm s typ := by
  subst h
  rw [← ctx_pi_append] at hEq
  exact ctx_pi_inj hE hok hEq

/-- **A motive's type over the parameters.** Over parameters `Γ1` convertible to the public parameters `P`, a
motive read as the Π over index readings `ΔI` entrywise convertible to the public indices `Idx`, and a major
premise reading convertible to the public one, into the elimination sort, is convertible to the public motive
type. -/
theorem motive_base_typeEq {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n np a ni : Nat} (hn : n = np)
    (ha : np + ni = a) {Γ1 : Metalean.Ctx ζ ℓ 0 n} {P : Metalean.Ctx ζ ℓ 0 np}
    (hΓP : CtxEquiv E Γ1 (ctxRecast rfl hn.symm P)) {ΔI : Metalean.Ctx ζ ℓ n a}
    {Idx : Metalean.Ctx ζ ℓ np (np + ni)} (hok : E[Γ1 ++ ΔI] ⊢ ok)
    (hIdx : CtxEquiv E (Γ1 ++ ΔI) (ctxRecast rfl ha (P ++ Idx)))
    {Amaj : Expr ζ ℓ a} {C : Expr ζ ℓ (np + ni)} (hmaj : E[Γ1 ++ ΔI] ⊢ Amaj ≡ exprRecast rfl ha C typ)
    (l : Level ℓ) :
    E[Γ1] ⊢ (ΔI.snoc Amaj).pi (.sort l) ≡ exprRecast rfl hn.symm ((Idx.snoc C).pi (.sort l)) typ := by
  subst hn ha
  have hPI : E[P ++ Idx] ⊢ ok := ctxEquiv_wf_left (ctxEquiv_symm hIdx) hok
  have hswap : CtxEquiv E (P ++ Idx) (Γ1 ++ Idx) :=
    ctxEquiv_append_right (ctxEquiv_symm hΓP) (teleWF_of_ok hPI)
  have hrel : CtxEquiv E (Γ1 ++ ΔI.snoc Amaj) (Γ1 ++ Idx.snoc C) :=
    .snoc (ctxEquiv_trans hIdx hswap) hmaj
  have hokM : E[Γ1 ++ ΔI.snoc Amaj] ⊢ ok := ctxEquiv_wf_left hrel
    (.snoc (ctxEquiv_wf_left (ctxEquiv_symm (ctxEquiv_trans hIdx hswap)) hok)
      (by
        obtain ⟨u, hu⟩ := (typeEq_ctxEquiv_toRight (ctxEquiv_trans hIdx hswap) hmaj).right
        exact ⟨u, hu⟩))
  exact relPi_congr hE (ΔI.snoc Amaj) (Idx.snoc C) hrel hokM (TypeEq.ofDefEq .sortDF)

#print axioms motive_base_typeEq

/-- **A major premise's type.** The family's head applied to arguments listing the parameters and indices of a typed
family is convertible to the family at them. -/
theorem major_typeEq {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n} {T : Expr ζ ℓ n}
    (hind : E[Γ] ⊢ .ind η s ls ps is : T) (args : List (Expr ζ ℓ n)) (hlen : args.length = ι.nparams + ι.nindices s)
    (hget : ∀ i : Fin (ι.nparams + ι.nindices s), args[i.val]'(by omega) = Fin.append ps is i) :
    E[Γ] ⊢ args.foldl .app (indHeadSpec E η s ls).term.wkClosed ≡ .ind η s ls ps is typ := by
  have h := indHead_apps_typeEq hE hΓ hind
  have happ : args.foldl .app (indHeadSpec E η s ls).term.wkClosed =
      (indHeadSpec E η s ls).term.wkClosed.apps (Fin.append ps is) := by
    rw [show args.foldl .app (indHeadSpec E η s ls).term.wkClosed =
      applyArgs (indHeadSpec E η s ls).term.wkClosed args from rfl, applyArgs_eq_apps _ args hlen]
    congr 1
    funext i
    exact hget i
  rw [happ]
  exact h

#print axioms major_typeEq

theorem subst_emb_eq_wkN {ζ : Sigs} {ℓ n k : Nat} (B : Expr ζ ℓ n) :
    B.subst (fun v : Var n => (Expr.var ⟨v.val, by omega⟩ : Expr ζ ℓ (n + k))) = B.wkN k := by
  rw [Expr.wkN_eq_rename, ← Expr.subst_vars]
  rfl

/-- **Stacked binders against `Ctx.ofTypes`.** Binders read over `Γ` and stacked on it, each weakened past the ones
before (`EmbTele`), are entrywise convertible to the telescope of the types `Bs` over a context `P` convertible to
`Γ`, when each reading is convertible to its type over `Γ`. -/
theorem embTele_ctxEquiv {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ P : Metalean.Ctx ζ ℓ 0 n}
    (hΓP : CtxEquiv E Γ P) :
    ∀ {As : List (Expr ζ ℓ n)} {m : Nat} {Δ : Metalean.Ctx ζ ℓ n m}, EmbTele As Δ →
      ∀ {K : Nat} (Bs : Fin K → Expr ζ ℓ n) (hK : As.length = K) (hm : n + K = m),
        E[P ++ Metalean.Ctx.ofTypes Bs] ⊢ ok →
        (∀ t : Fin K, E[Γ] ⊢ As[t.val]'(by omega) ≡ Bs t typ) →
        CtxEquiv E (Γ ++ Δ) (ctxRecast rfl hm (P ++ Metalean.Ctx.ofTypes Bs))
  | _, _, _, .nil, K, Bs, hK, hm, _, _ => by
    subst hK
    exact hΓP
  | _, _, _, @EmbTele.snoc _ _ _ As m Δ A hemb, K, Bs, hK, hm, hok, hAB => by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by simp at hK; omega⟩
    have hK' : As.length = K' := by simp at hK; omega
    have hm' : n + K' = m := by omega
    subst hm'
    have hokP : E[P ++ Metalean.Ctx.ofTypes (fun i : Fin K' => Bs i.castSucc)] ⊢ ok := by
      cases hok with
      | snoc h _ => exact h
    have ih := embTele_ctxEquiv hΓP hemb (fun i : Fin K' => Bs i.castSucc) hK' rfl hokP
      (fun t => by
        have := hAB t.castSucc
        simp only [Fin.val_castSucc] at this
        rwa [List.getElem_append_left] at this)
    have hokΓΔ : E[Γ ++ Δ] ⊢ ok := ctxEquiv_wf_left ih hokP
    have hlast := hAB (Fin.last K')
    simp only [Fin.val_last] at hlast
    rw [List.getElem_append_right (by omega)] at hlast
    simp only [hK', Nat.sub_self, List.getElem_cons_zero] at hlast
    have hsub := TypeEq.substitution (substWF_append_weaken Γ Δ hokΓΔ) hlast
    rw [subst_emb_eq_rename (Tele.le Δ), subst_emb_eq_wkN] at hsub
    exact .snoc ih hsub

#print axioms embTele_ctxEquiv

end Layered.Check
