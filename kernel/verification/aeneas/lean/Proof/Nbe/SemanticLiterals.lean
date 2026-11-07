import Proof.Nbe.SemanticSpec

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Literals through their constructor forms

A numeral or string literal means its constructor form's denotation. The
constructor codes the kernel builds for literals use the known constants, whose
names the reading pins, so they mean the same. -/

universe v

variable {V : Type v} [SetTheory V]

theorem ValDenotes.const_inv {W : World} {R : Reading V} {Δ θ n us c x}
    (h : ValDenotes W R Δ θ (.neutral (.const n us c) []) x) : R.ConstDen n us θ.φ x := by
  generalize ha : (CVal.neutral (.const n us c) [] : CVal) = a at h
  cases h with
  | const hX => cases ha; exact hX
  | rigid | loc => cases ha
  | spineApp => simp at ha
  | spineProj => simp at ha
  | lam | pi | lamType | sort | nat | str => cases ha

theorem ValDenotes.nat_inv {W : World} {R : Reading V} {Δ θ k x}
    (h : ValDenotes W R Δ θ (.nat k) x) : R.NatDen θ.φ k x := by
  generalize ha : (CVal.nat k : CVal) = a at h
  cases h <;> cases ha
  assumption

/-- A neutral applied to one more argument denotes its function's denotation
applied to the argument's. -/
theorem ValDenotes.app_inv {W : World} {R : Reading V} {Δ θ h es a x}
    (hx : ValDenotes W R Δ θ (.neutral h (es ++ [.app a])) x) :
    ∃ F A, ValDenotes W R Δ θ (.neutral h es) F ∧ ValDenotes W R Δ θ a A ∧ x = app F A := by
  generalize hc : (CVal.neutral h (es ++ [.app a]) : CVal) = c at hx
  cases hx with
  | spineApp hF hA =>
    simp only [CVal.neutral.injEq] at hc
    obtain ⟨rfl, hes⟩ := hc
    obtain ⟨rfl, he⟩ := List.append_inj' hes rfl
    cases he
    exact ⟨_, _, hF, hA, rfl⟩
  | spineProj =>
    simp only [CVal.neutral.injEq] at hc
    have := congrArg List.getLast? hc.2
    simp at this
  | rigid | loc | const => simp at hc
  | lam | pi | lamType | sort | nat | str => cases hc

/-- The assignment of a constant used without universe arguments. -/
theorem substOf_nil (ps : List ConLeche.Name) (φ : Assign) :
    substOf ps [] φ = Level.substFn φ ps [] := substOf_eval ps [] φ

/-- A known constant read without universe arguments means its pinned name's
denotation at those arguments. -/
theorem constDen_known {W : World} {R : Reading V} (hR : ReadingMatches W R) {k : Option Std.U32}
    {nm : ConLeche.Name} (hk : (k, nm) ∈ knownNames W.known) {n φ x} (hn : k = some n)
    (hx : R.ConstDen n [] φ x) : Denotes R.cval R.image φ (fun _ => pt) (.const nm []) x := by
  obtain ⟨nm', ci, hr, hf, hl, rfl⟩ := hx
  obtain rfl := hr.functional (hR.known _ hk n hn)
  rw [substOf_nil]
  exact .const hf hl

/-- **The constructor codes of a numeral mean its constructor form.** -/
theorem natCtor_denotes {W : World} {R : Reading V} (hR : ReadingMatches W R) {Δ θ k c x}
    (hc : NatCtor W k c) (hx : ValDenotes W R Δ θ c x) : R.NatDen θ.φ k x := by
  cases k with
  | zero =>
    obtain ⟨z, ⟨hz, -⟩, cl, -, rfl⟩ := hc
    exact constDen_known hR (by simp [knownNames]) hz hx.const_inv
  | succ k =>
    obtain ⟨s, cl, ⟨hs, -⟩, -, rfl⟩ := hc
    obtain ⟨F, A, hF, hA, rfl⟩ := ValDenotes.app_inv (es := []) hx
    exact .app (constDen_known hR (by simp [knownNames]) hs hF.const_inv) (.natLit hA.nat_inv)

/-- A known constant read at universe arguments means its pinned name's
denotation at those arguments. -/
theorem constDen_known_levels {W : World} {R : Reading V} (hR : ReadingMatches W R)
    {k : Option Std.U32} {nm : ConLeche.Name} (hk : (k, nm) ∈ knownNames W.known) {n φ x}
    (hn : k = some n) (ls : List ConLeche.Level)
    (hx : R.ConstDen n (ls.map fun l ψ => Level.eval ψ l) φ x) :
    Denotes R.cval R.image φ (fun _ => pt) (.const nm ls) x := by
  obtain ⟨nm', ci, hr, hf, hl, rfl⟩ := hx
  obtain rfl := hr.functional (hR.known _ hk n hn)
  rw [substOf_eval]
  exact .const hf (by simpa using hl)

/-- Applying a neutral is β-free: it extends the spine, or computes a successor
literal. -/
theorem apply_neutral_inv {W : World} {Δ h es a r}
    (hr : Derives W Δ (.apply (.neutral h es) a r)) :
    r = .neutral h (es ++ [.app a]) ∨ SuccLit W h es a := by
  cases hr with
  | succLit hn => exact Or.inr ⟨_, _, _, hn, rfl, rfl, rfl⟩
  | neutralApp _ => exact Or.inl rfl

/-- Applying a known constant other than the successor extends its spine. -/
theorem apply_known {W : World} {R : Reading V} (hR : ReadingMatches W R)
    {k : Option Std.U32} {nm : ConLeche.Name} (hk : (k, nm) ∈ knownNames W.known) {n}
    (hn : k = some n) (hne : nm ≠ natSuccName) {Δ us c es a r}
    (hr : Derives W Δ (.apply (.neutral (.const n us c) es) a r)) :
    r = .neutral (.const n us c) (es ++ [.app a]) := by
  rcases apply_neutral_inv hr with h | ⟨s, us', k', hs, hh, -, -⟩
  · exact h
  · cases hh
    exact absurd ((hR.known _ hk n hn).functional
      (hR.known (W.known.nat_succ, natSuccName) (by simp [knownNames]) n hs)) hne

/-- The constructor form of a list of characters. -/
def charsForm (cs : List Char) : ConLeche.Expr :=
  cs.foldr (init := .app (.const listNilName [.zero]) (.const charName [])) fun c e =>
    .app (.app (.app (.const listConsName [.zero]) (.const charName []))
      (.app (.const charOfNatName []) (.lit (.natVal c.toNat)))) e

/-- The character list a string literal builds means its constructor form. -/
theorem strList_denotes {W : World} {R : Reading V} (hR : ReadingMatches W R) {Δ θ} :
    ∀ {check cs L x}, Derives W Δ (.strList check cs L) → ValDenotes W R Δ θ L x →
      Denotes R.cval R.image θ.φ (fun _ => pt) (charsForm cs) x := by
  intro check cs
  induction cs with
  | nil =>
    intro L x h hx
    cases h with
    | strNil hch hni _ _ _ hchC hniC ha _ =>
      obtain ⟨_, _, rfl⟩ := hchC
      obtain ⟨_, _, rfl⟩ := hniC
      rw [apply_known hR (nm := listNilName) (by simp [knownNames]) hni.1 (by decide) ha] at hx
      obtain ⟨N, C, hN, hC, rfl⟩ := ValDenotes.app_inv (es := []) hx
      exact .app (constDen_known_levels hR (by simp [knownNames]) hni.1 [.zero] hN.const_inv)
        (constDen_known hR (by simp [knownNames]) hch.1 hC.const_inv)
  | cons c cs ih =>
    intro L x h hx
    cases h with
    | strCons hL hch hco hcn hchC hcoC hcnC h1 h2 h3 h4 _ =>
      obtain ⟨_, _, rfl⟩ := hchC
      obtain ⟨_, _, rfl⟩ := hcoC
      obtain ⟨_, _, rfl⟩ := hcnC
      rw [apply_known hR (nm := listConsName) (by simp [knownNames]) hco.1 (by decide) h1] at h3
      rw [apply_known hR (nm := charOfNatName) (by simp [knownNames]) hcn.1 (by decide) h2] at h3
      rw [apply_known hR (nm := listConsName) (by simp [knownNames]) hco.1 (by decide) h3] at h4
      rw [apply_known hR (nm := listConsName) (by simp [knownNames]) hco.1 (by decide) h4] at hx
      obtain ⟨P, Ld, hP, hLd, rfl⟩ := ValDenotes.app_inv hx
      obtain ⟨C1, Chd, hC1, hChd, rfl⟩ := ValDenotes.app_inv hP
      obtain ⟨Co, Chr, hCo, hChr, rfl⟩ := ValDenotes.app_inv (es := []) hC1
      obtain ⟨Cn, Nd, hCn, hNd, rfl⟩ := ValDenotes.app_inv (es := []) hChd
      exact .app (.app (.app
        (constDen_known_levels hR (by simp [knownNames]) hco.1 [.zero] hCo.const_inv)
        (constDen_known hR (by simp [knownNames]) hch.1 hChr.const_inv))
        (.app (constDen_known hR (by simp [knownNames]) hcn.1 hCn.const_inv)
          (.natLit hNd.nat_inv))) (ih hL hLd)

/-- **The string constructor codes of a literal mean the literal's reading.** -/
theorem strCtor_denotes {W : World} {R : Reading V} (hR : ReadingMatches W R) {Δ θ e r x}
    (hd : Derives W Δ (.strCtor (.str e) r)) (hx : ValDenotes W R Δ θ r x) :
    TermDen R θ.φ (θ.free Δ) (fun _ => pt) e x := by
  cases hd with
  | strCtor hn hL hol holC ha =>
    obtain ⟨_, _, rfl⟩ := holC
    rw [apply_known hR (nm := stringOfListName) (by simp [knownNames]) hol.1 (by decide) ha] at hx
    obtain ⟨O, Ld, hO, hLd, rfl⟩ := ValDenotes.app_inv (es := []) hx
    rw [hR.nodes] at hn
    refine ⟨_, .str hn, .strLit (.of_denotes ?_)⟩
    exact .app (constDen_known hR (by simp [knownNames]) hol.1 hO.const_inv)
      (strList_denotes hR hL hLd)

end Kernel.Proof.Nbe
