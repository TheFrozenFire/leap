import Layered.Check.SuppliedRows
import Layered.Check.RowClausesMapHead
import Layered.Check.NameScoping

/-!
# Dropping Names from a Binding Table

`verify_recs` removes the generated recursors the stream leaves out. The logical block still has them,
but the physical correspondence no longer resolves them: the binding table forgets their names, and the
fixed spellings that name them lose their support. Readings that never mention a dropped name, and
literal expansions whose support spellings are kept, read the same under the smaller table.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms Layered.Nbe Metalean Metalean.Checker.Value

namespace Layered.Check

open Classical in
/-- The binding table `B` with the names `D` unresolved and the spellings `S` unsupported. -/
noncomputable def _root_.Leap.EndStatement.BindingTable.drop {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) (D : U32 → Prop) (S : Lean.Name → Prop) : BindingTable E pre :=
  { B with
    resolve := fun n => if D n then none else B.resolve n
    support := fun sp => if S sp then none else B.support sp }

/-- The spellings literal expansions read their support from. -/
def litSpellings : List Lean.Name :=
  [`Nat.zero, `Nat.succ, `List.nil, `Char, `List.cons, `Char.ofNat, `String.ofList]

section
variable {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
  {D : U32 → Prop} {S : Lean.Name → Prop}

theorem drop_resolve {n : U32} (h : ¬ D n) : (B.drop D S).resolve n = B.resolve n := by
  simp [BindingTable.drop, h]

theorem litC_drop {ℓ : Nat} {k : Lean.Name} {us : List (Level ℓ)} (h : ¬ S k) :
    litC E (B.drop D S) k us = litC E B k us := by
  simp [litC, BindingTable.drop, h]
  rfl

theorem litN_drop (hS : ∀ sp ∈ litSpellings, ¬ S sp) {ℓ : Nat} :
    ∀ k, litN E (B.drop D S) (ℓ := ℓ) k = litN E B k
  | 0 => by simp only [litN]; exact litC_drop (hS _ (by simp [litSpellings]))
  | k + 1 => by
    simp only [litN]
    rw [litC_drop (hS _ (by simp [litSpellings])), litN_drop hS k]

theorem litL_drop (hS : ∀ sp ∈ litSpellings, ¬ S sp) {ℓ : Nat} :
    ∀ cs, litL E (B.drop D S) (ℓ := ℓ) cs = litL E B cs
  | [] => by
    simp only [litL]
    rw [litC_drop (hS _ (by simp [litSpellings])), litC_drop (hS _ (by simp [litSpellings]))]
  | c :: cs => by
    simp only [litL]
    rw [litC_drop (hS _ (by simp [litSpellings])), litC_drop (hS _ (by simp [litSpellings])),
      litC_drop (hS _ (by simp [litSpellings])), litN_drop hS, litL_drop hS cs]

theorem litS_drop (hS : ∀ sp ∈ litSpellings, ¬ S sp) {ℓ : Nat} (text : String) :
    litS E (B.drop D S) (ℓ := ℓ) text = litS E B text := by
  simp only [litS]
  rw [litC_drop (hS _ (by simp [litSpellings])), litL_drop hS]

theorem denoteCoord_drop {ℓ : Nat} (rc : RoleCoord (ζ := ζ)) (ls : List (Level ℓ)) :
    denoteCoord E (B.drop D S) rc ls = denoteCoord E B rc ls := rfl

end

/-- A reading whose raw term names no dropped constant reads the same under the smaller table. -/
theorem exprDenotes_drop {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {D : U32 → Prop} {S : Lean.Name → Prop} (hS : ∀ sp ∈ litSpellings, ¬ S sp)
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnd : ps.Nodup} {n m : Nat} {Ξ : LocalTele ζ ps.length n m}
    {φ : U32 → Option (Var n)} {e : U32} {e' : Expr ζ ps.length n}
    (hd : ExprDenotes E K B nodes levels ps hnd Ξ φ e e') :
    ∀ raw, RawTermDenotes nodes e raw → (∀ c, ConstIn c raw → ¬ D c) →
      ExprDenotes E K (B.drop D S) nodes levels ps hnd Ξ φ e e' := by
  induction hd with
  | bound hlt hc => exact fun _ _ _ => .bound hlt hc
  | free hc hφ => exact fun _ _ _ => .free hc hφ
  | sort hc hu => exact fun _ _ _ => .sort hc hu
  | const hc hres hco hls hdt =>
    intro raw hr hav
    have hraw := raw_inv hc hr
    simp only [RawOfNode] at hraw
    subst hraw
    exact .const hc (by rw [drop_resolve (hav _ rfl)]; exact hres) hco hls hdt
  | app hc _ _ ihf iha =>
    intro raw hr hav
    obtain ⟨rf, ra, rfl, hf, ha⟩ := raw_inv hc hr
    exact .app hc (ihf rf hf fun c h => hav c (.inl h)) (iha ra ha fun c h => hav c (.inr h))
  | lam hc _ _ iht ihb =>
    intro raw hr hav
    obtain ⟨rt, rb, rfl, ht, hb⟩ := raw_inv hc hr
    exact .lam hc (iht rt ht fun c h => hav c (.inl h)) (ihb rb hb fun c h => hav c (.inr h))
  | pi hc _ _ iht ihb =>
    intro raw hr hav
    obtain ⟨rt, rb, rfl, ht, hb⟩ := raw_inv hc hr
    exact .pi hc (iht rt ht fun c h => hav c (.inl h)) (ihb rb hb fun c h => hav c (.inr h))
  | letE hc _ _ _ iht ihv ihb =>
    intro raw hr hav
    obtain ⟨rt, rv, rb, rfl, ht, hv, hb⟩ := raw_inv hc hr
    exact .letE hc (iht rt ht fun c h => hav c (.inl h)) (ihv rv hv fun c h => hav c (.inr (.inl h)))
      (ihb rb hb fun c h => hav c (.inr (.inr h)))
  | natLit hc hlit => exact fun _ _ _ => .natLit hc (by rw [litN_drop hS]; exact hlit)
  | strLit hc hlit => exact fun _ _ _ => .strLit hc (by rw [litS_drop hS]; exact hlit)
  | proj hc hres hco hdec huniq hlt hfi _ hty hK hgp ihs =>
    intro raw hr hav
    obtain ⟨rs, rfl, hs⟩ := raw_inv hc hr
    exact .proj hc (by rw [drop_resolve (hav _ (.inl rfl))]; exact hres) hco hdec huniq hlt hfi
      (ihs rs hs fun c h => hav c (.inr h)) hty hK hgp



/-- `ExprProjTeleOK` of a term naming no dropped constant holds under the smaller table. -/
theorem exprProjTeleOK_drop {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {D : U32 → Prop} {S : Lean.Name → Prop}
    {nodes : Nat → Option expr_ast.Node} {ℓ n : Nat} {e : U32} {e' : Expr ζ ℓ n}
    (hpt : ExprProjTeleOK E B nodes e e') :
    ∀ raw, RawTermDenotes nodes e raw → (∀ c, ConstIn c raw → ¬ D c) →
      ExprProjTeleOK E (B.drop D S) nodes e e' := by
  induction hpt with
  | bound hc => exact fun _ _ _ => .bound hc
  | free hc => exact fun _ _ _ => .free hc
  | sort hc => exact fun _ _ _ => .sort hc
  | const hc => exact fun _ _ _ => .const hc
  | natLit hc => exact fun _ _ _ => .natLit hc
  | strLit hc => exact fun _ _ _ => .strLit hc
  | app hc _ _ ihf iha =>
    intro raw hr hav
    obtain ⟨rf, ra, rfl, hf, ha⟩ := raw_inv hc hr
    exact .app hc (ihf rf hf fun c h => hav c (.inl h)) (iha ra ha fun c h => hav c (.inr h))
  | lam hc _ _ iht ihb =>
    intro raw hr hav
    obtain ⟨rt, rb, rfl, ht, hb⟩ := raw_inv hc hr
    exact .lam hc (iht rt ht fun c h => hav c (.inl h)) (ihb rb hb fun c h => hav c (.inr h))
  | pi hc _ _ iht ihb =>
    intro raw hr hav
    obtain ⟨rt, rb, rfl, ht, hb⟩ := raw_inv hc hr
    exact .pi hc (iht rt ht fun c h => hav c (.inl h)) (ihb rb hb fun c h => hav c (.inr h))
  | letE hc _ _ _ iht ihv ihb =>
    intro raw hr hav
    obtain ⟨rt, rv, rb, rfl, ht, hv, hb⟩ := raw_inv hc hr
    exact .letE hc (iht rt ht fun c h => hav c (.inl h)) (ihv rv hv fun c h => hav c (.inr (.inl h)))
      (ihb rb hb fun c h => hav c (.inr (.inr h)))
  | proj hc hres hco hdec huniq hlt hfi _ hpt ihs =>
    intro raw hr hav
    obtain ⟨rs, rfl, hs⟩ := raw_inv hc hr
    exact .proj hc (by rw [drop_resolve (hav _ (.inl rfl))]; exact hres) hco hdec huniq hlt hfi
      (ihs rs hs fun c h => hav c (.inr h)) hpt


/-- The logical world `L` with the names `D` unresolved and the spellings `S` unsupported. -/
noncomputable def _root_.Layered.Nbe.LogicalWorld.drop (L : LogicalWorld) (D : U32 → Prop) (S : Lean.Name → Prop) : LogicalWorld :=
  { L with B := L.B.drop D S }

/-- A row reads the same once the binding table forgets names its terms and its kind never mention. -/
theorem rowReadsAsC_drop {L : LogicalWorld} {D : U32 → Prop} {S : Lean.Name → Prop}
    (hS : ∀ sp ∈ litSpellings, ¬ S sp) {d : DeclInfo} {occ : Occurrence} (h : RowReadsAsC L d occ)
    (hty : ∃ raw, RawTermDenotes L.nodes d.ty raw ∧ ∀ c, ConstIn c raw → ¬ D c)
    (hval : ∀ val hints, d.kind = .Definition val hints →
      ∃ raw, RawTermDenotes L.nodes val raw ∧ ∀ c, ConstIn c raw → ¬ D c)
    (hind : ∀ np ni ctors rec refl nst all res idx, d.kind = .Inductive np ni ctors rec refl nst all res idx →
      ∀ c ∈ ctors.val, ¬ D c)
    (hctor : ∀ ind np nf, d.kind = .Constructor ind np nf → ¬ D ind)
    (hrec : ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
      ¬ D ind ∧ ∀ r ∈ rules.val, ¬ D r.ctor ∧
        ∃ raw, RawTermDenotes L.nodes r.rhs raw ∧ ∀ c, ConstIn c raw → ¬ D c) :
    RowReadsAsC (L.drop D S) d occ := by
  obtain ⟨rc, hnd, ty₀, u, hco, hden, hpt, htyp, hcoord, hdef, hindC, hctorC, hrecC, hquot⟩ := h
  obtain ⟨rt, hrt, hav⟩ := hty
  refine ⟨rc, hnd, ty₀, u, hco, exprDenotes_drop hS hden rt hrt hav, exprProjTeleOK_drop hpt rt hrt hav, htyp,
    hcoord, fun val hints hk hsafe => ?_, fun np ni ctors rec refl nst all res idx hk => ?_,
    fun ind np nf hk => ?_, fun np ni nm nmin rules k ind hk => ?_, hquot⟩
  · obtain ⟨v₀, hv, hvp, hvt, hvc⟩ := hdef val hints hk hsafe
    obtain ⟨rv, hrv, havv⟩ := hval val hints hk
    exact ⟨v₀, exprDenotes_drop hS hv rv hrv havv, exprProjTeleOK_drop hvp rv hrv havv, hvt, hvc⟩
  · obtain ⟨ι, η, sSort, dec, h1, h2, h3, h4, h5, ⟨hct, hcs⟩, h7⟩ := hindC np ni ctors rec refl nst all res idx hk
    refine ⟨ι, η, sSort, dec, h1, h2, h3, h4, h5, ⟨hct, fun j hj => ?_⟩, h7⟩
    obtain ⟨occC, hr, hc⟩ := hcs j hj
    exact ⟨occC, (drop_resolve (B := L.B) (S := S) (hind _ _ _ _ _ _ _ _ _ hk _ (List.getElem_mem hj))).trans hr, hc⟩
  · obtain ⟨ι, η, sSort, c, occInd, h1, h2, h3, h4, h5, h6⟩ := hctorC ind np nf hk
    refine ⟨ι, η, sSort, c, occInd, h1, (drop_resolve (B := L.B) (S := S) (hctor _ _ _ hk)).trans h2, h3, h4, h5,
      fun hl hu hi dec hdec => ?_⟩
    obtain ⟨hEq, hw⟩ := h6 hl hu hi dec hdec
    exact ⟨hEq, writtenCtorTele_table _ hw⟩
  · obtain ⟨ι, η, sSort, dec, occInd, hpsLen, h1, h2, h3, h4, h5, h6, h7, h8, h9, hrs⟩ :=
      hrecC np ni nm nmin rules k ind hk
    obtain ⟨hindD, hrulesD⟩ := hrec np ni nm nmin rules k ind hk
    refine ⟨ι, η, sSort, dec, occInd, hpsLen, h1, h2, (drop_resolve (B := L.B) (S := S) hindD).trans h3, h4, h5, h6, h7, h8,
      h9, ?_⟩
    dsimp only at hrs ⊢
    intro r hr
    obtain ⟨c, occC, rhs₀, hnf, hres, hco', hdenR, hptR, htyR, hdefR⟩ := hrs r hr
    obtain ⟨hcD, rr, hrr, havr⟩ := hrulesD r hr
    exact ⟨c, occC, rhs₀, hnf, (drop_resolve (B := L.B) (S := S) hcD).trans hres, hco', exprDenotes_drop hS hdenR rr hrr havr,
      exprProjTeleOK_drop hptR rr hrr havr, htyR, hdefR⟩


/-- The fixed spellings `g` resolves to a dropped name. -/
def DroppedSpelling (g : GenContextC) (D : U32 → Prop) (sp : Lean.Name) : Prop := ∃ n, g.resolve sp = some n ∧ D n

/-- The spellings the builtin and literal clauses of `WorldAgreesC` read their support from. -/
def builtinSpellings : List Lean.Name :=
  litSpellings ++ [`Nat, `Bool, `Bool.true, `Bool.false, `String]

theorem cFootprint_sub {W W' : Layered.Nbe.World} {g : GenContextC} {K : U32 → Prop}
    (hedge : ∀ n m, CRowEdge W' n m → CRowEdge W n m) {n : U32} (h : CFootprint W' g K n) :
    CFootprint W g K n := by
  induction h with
  | ofKey hk => exact .ofKey hk
  | ofSpelling hs => exact .ofSpelling hs
  | step _ he ih => exact .step ih (hedge _ _ he)





end Layered.Check
