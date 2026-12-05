import Layered.Nbe.KnownTransport
import Layered.Nbe.LitModes
import Aesop

/-!
# Literal-free derivations under a different `known` table (probe)
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel

namespace Layered.Nbe

macro "lit_solve" : tactic => `(tactic| first
  | assumption
  | trivial
  | (simp only [LitInputs, LitOutputs, LitVal, LitHead, LitSpine, LitEnv] at *
     first
       | assumption
       | (aesop (config := { maxRuleApplications := 200, terminal := true })
           (add safe LitEnv.push, safe LitEnv.restricts, safe litEnv_empty))))

open Lean Elab Tactic Meta in
/-- Apply every induction hypothesis whose context and literal inputs `lit_solve` proves, in order, keeping
its outputs and derivation. -/
elab "lit_saturate" : tactic => do
  for _ in [0:3] do
    let g ← getMainGoal
    for decl in (← g.getDecl).lctx do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      let (_, _, body) ← forallMetaTelescopeReducing ty
      let some (_, rhs) := body.and? | continue
      unless rhs.isAppOf ``Derives do continue
      let stx ← Term.exprToSyntax decl.toExpr
      try
        evalTactic (← `(tactic| obtain ⟨_, _⟩ := $stx (by assumption) (by lit_solve)))
        evalTactic (← `(tactic| clear $(mkIdent decl.userName)))
      catch _ => pure ()

open Lean Elab Tactic Meta in
elab "log_open" : tactic => do
  for g' in ← getGoals do
    logInfo m!"OPEN {(← g'.getTag).eraseMacroScopes}"


section Helpers
variable {W : World} {g : LitGate}

theorem LitSpine.get {xs : List CVal} {i : Nat} {x : CVal} (h : LitSpine W g xs) (hx : xs[i]? = some x) :
    LitVal W g x :=
  litSpine_iff.mp h x (List.mem_of_getElem? hx)

theorem LitSpine.append {xs ys : List CVal} (h1 : LitSpine W g xs) (h2 : LitSpine W g ys) :
    LitSpine W g (xs ++ ys) :=
  litSpine_iff.mpr fun x hx => (List.mem_append.mp hx).elim (litSpine_iff.mp h1 x) (litSpine_iff.mp h2 x)

theorem LitSpine.take {xs : List CVal} (h : LitSpine W g xs) (n : Nat) : LitSpine W g (xs.take n) :=
  litSpine_iff.mpr fun x hx => litSpine_iff.mp h x (List.mem_of_mem_take hx)

theorem LitSpine.drop {xs : List CVal} (h : LitSpine W g xs) (n : Nat) : LitSpine W g (xs.drop n) :=
  litSpine_iff.mpr fun x hx => litSpine_iff.mp h x (List.mem_of_mem_drop hx)

theorem LitCtx.code {Δ : Ctx} (hΔ : LitCtx W g Δ) {lid : Nat} {l : LocalCode} (hl : Δ.locals lid = some l) :
    LitVal W g (l.code lid) :=
  ⟨⟨(hΔ lid l hl).1, (hΔ lid l hl).2⟩, trivial⟩

end Helpers

section Slots
variable {W : World} {k' : nbe.Known}

theorem ReservedSafe.known {k : Option Std.U32} {n : Std.U32} {k₂ : Option Std.U32} (he : k₂ = k)
    (h : W.ReservedSafe k n) : World.ReservedSafe { W with known := k' } k₂ n :=
  ⟨he.trans h.1, h.2⟩

theorem NatCtor.known (hz : k'.nat_zero = W.known.nat_zero) (hs : k'.nat_succ = W.known.nat_succ) {k : Nat}
    {c : CVal} (h : NatCtor W k c) : NatCtor { W with known := k' } k c := by
  cases k with
  | zero => obtain ⟨z, h1, h2⟩ := h; exact ⟨z, ReservedSafe.known hz h1, h2⟩
  | succ k => obtain ⟨s, h1, h2⟩ := h; exact ⟨s, ReservedSafe.known hs h1, h2⟩

theorem NatZeroV.known (hz : k'.nat_zero = W.known.nat_zero) {v : CVal} (h : NatZeroV W v) :
    NatZeroV { W with known := k' } v := by
  unfold NatZeroV at h ⊢
  split at h <;> simp_all

theorem NatPredV.known (hs : k'.nat_succ = W.known.nat_succ) {v r : CVal} (h : NatPredV W v r) :
    NatPredV { W with known := k' } v r := by
  unfold NatPredV at h ⊢
  split at h <;> simp_all

theorem NativeResult.known (ht : k'.bool_true = W.known.bool_true) (hf : k'.bool_false = W.known.bool_false)
    {op : native.Op} {x y : Nat} {r : CVal} (h : NativeResult W op x y r) :
    NativeResult { W with known := k' } op x y r := by
  cases op
  case Beq =>
    show if x == y then _ else _
    have h' : if x == y then _ else _ := h
    by_cases hc : x == y
    · rw [if_pos hc] at h' ⊢
      obtain ⟨b, h1, h2⟩ := h'; exact ⟨b, ReservedSafe.known ht h1, h2⟩
    · rw [if_neg hc] at h' ⊢
      obtain ⟨b, h1, h2⟩ := h'; exact ⟨b, ReservedSafe.known hf h1, h2⟩
  case Ble =>
    show if x ≤ y then _ else _
    have h' : if x ≤ y then _ else _ := h
    by_cases hc : x ≤ y
    · rw [if_pos hc] at h' ⊢
      obtain ⟨b, h1, h2⟩ := h'; exact ⟨b, ReservedSafe.known ht h1, h2⟩
    · rw [if_neg hc] at h' ⊢
      obtain ⟨b, h1, h2⟩ := h'; exact ⟨b, ReservedSafe.known hf h1, h2⟩
  all_goals exact h

end Slots

theorem Derives.lit_transport {W : World} {g : LitGate} {k' : nbe.Known} (hWorld : LitWorld W g)
    (hGate : g.nat = true → g.str = true)
    (hNat : g.nat = false → k'.nat = W.known.nat)
    (hStr : g.str = false → k'.string = W.known.string ∧ k'.string_of_list = W.known.string_of_list ∧
      k'.char_ = W.known.char_ ∧ k'.char_of_nat = W.known.char_of_nat ∧ k'.list = W.known.list ∧
      k'.list_nil = W.known.list_nil ∧ k'.list_cons = W.known.list_cons)
    (hZ : k'.nat_zero = W.known.nat_zero) (hS : k'.nat_succ = W.known.nat_succ)
    (hT : k'.bool_true = W.known.bool_true) (hF : k'.bool_false = W.known.bool_false)
    {Δ : Ctx} {f : Form} (h : Derives W Δ f) :
    LitCtx W g Δ → LitInputs W g f → LitOutputs W g f ∧ Derives { W with known := k' } Δ f := by
  induction h
  case bound h1 h2 => intro _ hin; exact ⟨hin.1.cell h2, .bound h1 h2⟩
  case free h1 h2 h3 => intro hΔ _; exact ⟨hΔ.code h2, .free h1 h2 h3⟩
  case sort h1 h2 h3 => intro _ _; subst h3; exact ⟨trivial, .sort h1 h2 rfl⟩
  case const h1 h2 h3 h4 => intro _ _; subst h4; exact ⟨⟨trivial, trivial⟩, .const h1 h2 h3 rfl⟩
  case nat h1 => intro _ hin; exact ⟨LitTerm.nat h1 hin.2, .nat h1⟩
  case str h1 => intro _ hin; exact ⟨LitTerm.str h1 hin.2, .str h1⟩
  case lam h1 h2 h3 =>
    intro _ hin
    obtain ⟨hd, hb⟩ := LitTerm.lam h1 hin.2
    exact ⟨⟨hd, hb, hin.1.restricts h3⟩, .lam h1 h2.known h3⟩
  case pi h1 h2 h3 =>
    intro _ hin
    obtain ⟨hd, hb⟩ := LitTerm.pi h1 hin.2
    exact ⟨⟨hd, hb, hin.1.restricts h3⟩, .pi h1 h2.known h3⟩
  case app h1 _ _ _ ih1 ih2 ih3 =>
    intro hΔ hin
    obtain ⟨ef, ea⟩ := LitTerm.app h1 hin.2
    obtain ⟨oF, dF⟩ := ih1 hΔ ⟨hin.1, ef⟩
    obtain ⟨oA, dA⟩ := ih2 hΔ ⟨hin.1, ea⟩
    obtain ⟨oR, dR⟩ := ih3 hΔ ⟨oF, oA⟩
    exact ⟨oR, .app h1 dF dA dR⟩
  case letE h1 _ _ ih1 ih2 =>
    intro hΔ hin
    obtain ⟨-, ev, eb⟩ := LitTerm.letE h1 hin.2
    obtain ⟨oX, dX⟩ := ih1 hΔ ⟨hin.1, ev⟩
    obtain ⟨oR, dR⟩ := ih2 hΔ ⟨hin.1.push oX, eb⟩
    exact ⟨oR, .letE h1 dX dR⟩
  case proj h1 _ _ ih1 ih2 =>
    intro hΔ hin
    obtain ⟨oS, dS⟩ := ih1 hΔ ⟨hin.1, LitTerm.proj h1 hin.2⟩
    obtain ⟨oR, dR⟩ := ih2 hΔ oS
    exact ⟨oR, .proj h1 dS dR⟩
  case beta _ ih =>
    intro hΔ hin
    obtain ⟨oR, dR⟩ := ih hΔ ⟨hin.1.2.2.push hin.2, hin.1.2.1⟩
    exact ⟨oR, .beta dR⟩
  case succLit h1 => intro _ hin; exact ⟨hin.2, .succLit (hS.trans h1)⟩
  case neutralApp h1 =>
    intro _ hin
    exact ⟨⟨hin.1.1, hin.1.2.append ⟨hin.2, trivial⟩⟩, .neutralApp (NeutralApplication.known (.inl hS) h1)⟩
  case applySpineNil => intro _ hin; exact ⟨hin.1, .applySpineNil⟩
  case applySpineCons _ _ ih1 ih2 =>
    intro hΔ hin
    obtain ⟨o1, d1⟩ := ih1 hΔ ⟨hin.1, hin.2.1⟩
    obtain ⟨o2, d2⟩ := ih2 hΔ ⟨o1, hin.2.2⟩
    exact ⟨o2, .applySpineCons d1 d2⟩
  case ctorProjNever h1 h2 h3 h4 h5 =>
    intro _ hin; exact ⟨hin.2.get h4, .ctorProjNever h1 h2 h3 h4 h5⟩
  case ctorProjChecked h1 h2 h3 h4 _ _ ih1 ih2 =>
    intro hΔ hin
    obtain ⟨oA, dA⟩ := ih1 hΔ hin
    obtain ⟨-, dT⟩ := ih2 hΔ ⟨hin, oA⟩
    exact ⟨hin.2.get h4, .ctorProjChecked h1 h2 h3 h4 dA dT⟩
  case neutralProj h1 => intro _ hin; exact ⟨⟨hin, trivial⟩, .neutralProj h1⟩
  case strProj _ _ _ ih1 ih2 ih3 =>
    intro hΔ hin
    obtain ⟨oC, dC⟩ := ih1 hΔ hin
    obtain ⟨oC', dC'⟩ := ih2 hΔ oC
    obtain ⟨oR, dR⟩ := ih3 hΔ oC'
    exact ⟨oR, .strProj dC dC' dR⟩
  all_goals sorry

end Layered.Nbe
