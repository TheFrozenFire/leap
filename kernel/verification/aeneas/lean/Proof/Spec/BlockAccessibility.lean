import ConLeche.Model.Env.LfpAcc

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.SetTheory.Tower

universe v
variable {V : Type v} [SetTheory V]

/-- A recursive field's positive shape: Π binders whose domains read no position of `P`, ending in a hole at a position admitted by `Q`, applied to index readings that read no position of `P`. -/
inductive HolePi : (Nat → Prop) → (Nat → Nat → Prop) → Term → Prop
  | hole {P Q} {h : Nat} {es : List Term} : Q h es.length → (∀ e ∈ es, NoBVar P e) →
      HolePi P Q (Term.mkAppN (.bvar h) es)
  | pi {P Q} {D B : Term} : NoBVar P D → HolePi (shiftP P) (shiftQ Q) B → HolePi P Q (.pi D B)

/-- The hole admissibility below `l` binders. -/
def shiftQs : Nat → (Nat → Nat → Prop) → Nat → Nat → Prop
  | 0, Q => Q
  | l + 1, Q => shiftQ (shiftQs l Q)

theorem shiftQs_add (Q : Nat → Nat → Prop) : ∀ (i m n : Nat), shiftQs i Q (i + m) n ↔ Q m n
  | 0, m, n => by simp [shiftQs]
  | i + 1, m, n => by
    show shiftQ (shiftQs i Q) (i + 1 + m) n ↔ Q m n
    rw [show i + 1 + m = (i + m) + 1 by omega]
    exact shiftQs_add Q i m n

/-- The support bound of a positive field: the Π bounds over its domains of the hole's unit bound. -/
noncomputable def holeBound (w : Nat) : Term → (Nat → V) → V
  | .pi D B => piBound w D (holeBound w B)
  | _ => fun _ => unitSet

theorem holeBound_mkAppN (w h : Nat) :
    ∀ (es : List Term) (f : Term), (∀ D B, f ≠ .pi D B) →
      holeBound (V := V) w (Term.mkAppN f es) = fun _ => unitSet
  | [], f, hf => by
    cases f <;> first | rfl | exact absurd rfl (hf _ _)
  | e :: es, f, _ => holeBound_mkAppN w h es (.app f e) (fun _ _ h => nomatch h)

theorem holeBound_hole (w h : Nat) (es : List Term) :
    holeBound (V := V) w (Term.mkAppN (.bvar h) es) = fun _ => unitSet :=
  holeBound_mkAppN w h es _ (fun _ _ h => nomatch h)

theorem shiftP_mono {P P' : Nat → Prop} (h : ∀ i, P i → P' i) : ∀ i, shiftP P i → shiftP P' i
  | 0, hp => hp
  | i + 1, hp => h i hp

omit [SetTheory V] in
theorem FrameRel.AgreesOff.mono {R : FrameRel V} {P P' : Nat → Prop} (hR : R.AgreesOff P)
    (h : ∀ i, P i → P' i) : R.AgreesOff P' :=
  fun ρ ρ' hr i hi => hR ρ ρ' hr i (fun hp => hi (h i hp))

/-- A positive field is accessible along a relation agreeing off the positions it must not read, with its support bound; the bound is a set of the level, and at a `Type`-valued block the field carries the point along the relation. The fibres' types come from the field being well denoted at both related frames. -/
theorem HolePi.acc {w : Nat} {P : Nat → Prop} {Q : Nat → Nat → Prop} {F : Term}
    (hF : HolePi P Q F) :
    ∀ {R : FrameRel V} {P' : Nat → Prop}, R.AgreesOff P' → (∀ i, P' i → P i) →
      (∀ ρ ρ', R ρ ρ' → WellDenoted V ρ F ∧ WellDenoted V ρ' F) →
      (w ≠ 0 → PtFreeOn Q R) →
      AccOn w Q R (holeBound w F) F ∧ SizeOn w R (holeBound w F) ∧ (w ≠ 0 → PtOn R F) := by
  induction hF with
  | @hole P Q h es hQ hes =>
    intro R P' hR hP _ hfree
    have hc : ∀ e ∈ es, ConstOn R e := fun e he => ConstOn.of_noBVar hR ((hes e he).mono hP)
    rw [holeBound_hole]
    exact ⟨AccOn.holeApp hQ hc, SizeOn.const (unitSet_mem_tg w), fun hw => PtOn.holeApp (hfree hw) hQ⟩
  | @pi P Q D B hD _ ih =>
    intro R P' hR hP hwd hfree
    have hc : ConstOn R D := ConstOn.of_noBVar hR (hD.mono hP)
    have hT : FibTyOn R D B := fun ρ ρ' hr => by
      obtain ⟨h1, h2⟩ := hwd ρ ρ' hr
      rw [WellDenoted_pi] at h1 h2
      exact ⟨h1.2.2.2, h2.2.2.2⟩
    have hwd' : ∀ ρ ρ', (R.underBoth D) ρ ρ' → WellDenoted V ρ B ∧ WellDenoted V ρ' B := by
      rintro _ _ ⟨x, ρ, ρ', rfl, rfl, hr, hx, hx'⟩
      obtain ⟨h1, h2⟩ := hwd ρ ρ' hr
      rw [WellDenoted_pi] at h1 h2
      exact ⟨h1.2.2.1 x hx, h2.2.2.1 x hx'⟩
    obtain ⟨hacc, hsize, hpt⟩ := ih (hR.underBoth D) (shiftP_mono hP) hwd'
      (fun hw => (hfree hw).underBoth D)
    exact ⟨AccOn.pi hc hacc hT hpt, SizeOn.pi hc hsize, fun hw => PtOn.pi hc hT (hpt hw)⟩

/-- A positive field's support bound reads no position of `P`. -/
theorem HolePi.bound_agree {w : Nat} {P : Nat → Prop} {Q : Nat → Nat → Prop} {F : Term}
    (hF : HolePi P Q F) : ∀ {τ τ' : Nat → V}, AgreeOff P τ τ' → holeBound w F τ = holeBound w F τ' := by
  induction hF with
  | hole => intros; rw [holeBound_hole]
  | @pi P Q D B hD _ ih =>
    intro τ τ' hag
    have hDeq : interp V τ D = interp V τ' D := interp_congr_noBVar D hD hag
    show piBound w D (holeBound w B) τ = piBound w D (holeBound w B) τ'
    unfold piBound
    rw [hDeq]
    split
    · congr 1
      funext d
      exact ih (agreeOff_cons hag d)
    · rfl

/-- The positions a field at telescope position `l` must not read: the `k` holes below the earlier fields, and every earlier recursive field. -/
def unreadAt (k : Nat) (ks : List Bool) (l : Nat) : Nat → Prop :=
  fun i => (l ≤ i ∧ i < l + k) ∨ (i < l ∧ ks.getD (l - 1 - i) false = true)

/-- A field at telescope position `l` is positive: a recursive field (`ks` true) has the positive hole shape with the hole admissibility shifted below the earlier fields; any other field reads no hole. Neither reads an earlier recursive field. -/
def FieldShape (k : Nat) (Q0 : Nat → Nat → Prop) (ks : List Bool) (l : Nat) (F : Term) : Prop :=
  match ks.getD l false with
  | true => HolePi (unreadAt k ks l) (shiftQs l Q0) F
  | false => NoBVar (unreadAt k ks l) F

/-- A field's own support bound in a telescope classified by `ks`. -/
noncomputable def fieldBound (w : Nat) (ks : List Bool) (Fs : List Term) (l : Nat) : (Nat → V) → V :=
  match Fs[l]?, ks.getD l false with
  | some F, true => holeBound w F
  | _, _ => fun _ => empty

theorem holes_shift {k l : Nat} :
    ∀ i, shiftP (fun i => l ≤ i ∧ i < l + k) i → (l + 1 ≤ i ∧ i < l + 1 + k)
  | 0, h => h.elim
  | i + 1, ⟨h1, h2⟩ => ⟨by omega, by omega⟩

/-- **A positive field telescope is accessible** along a relation agreeing off the holes, at frames where the remaining fields are graded and, at a `Type`-valued block, the holes never hold the point. -/
theorem teleAccP_of_shape {w k : Nat} {ks : List Bool} {Q0 : Nat → Nat → Prop} (All : List Term) :
    ∀ (Fs : List Term) (l : Nat) (R : FrameRel V), All.drop l = Fs →
      (∀ i F, All[i]? = some F → l ≤ i → FieldShape k Q0 ks i F) →
      R.AgreesOff (fun i => l ≤ i ∧ i < l + k) →
      (∀ ρ ρ', R ρ ρ' → FieldsOkB w ρ Fs ∧ FieldsOkB w ρ' Fs) →
      (w ≠ 0 → PtFreeOn (shiftQs l Q0) R) →
      TeleAccP w (fieldBound w ks All) l (shiftQs l Q0) R Fs := by
  intro Fs
  induction Fs with
  | nil => intros; trivial
  | cons F Fs ih =>
    intro l R hFs hshape hR hok hfree
    have hget : All[l]? = some F := by
      have h0 : (All.drop l)[0]? = some F := by rw [hFs]; rfl
      rw [List.getElem?_drop, Nat.add_zero] at h0
      exact h0
    have hdrop : All.drop (l + 1) = Fs := by
      rw [← List.drop_drop, hFs]; rfl
    have hsh := hshape l F hget (Nat.le_refl _)
    have hP' : ∀ i, (l ≤ i ∧ i < l + k) → unreadAt k ks l i := fun i h => Or.inl h
    have hwd : ∀ ρ ρ', R ρ ρ' → WellDenoted V ρ F ∧ WellDenoted V ρ' F := fun ρ ρ' hr =>
      ⟨(hok ρ ρ' hr).1.1, (hok ρ ρ' hr).2.1⟩
    have hhead : AccOn w (shiftQs l Q0) R (fieldBound w ks All l) F ∧
        SizeOn w R (fieldBound w ks All l) := by
      unfold FieldShape at hsh
      unfold fieldBound
      rw [hget]
      split at hsh
      · rename_i hk
        rw [hk]
        obtain ⟨hacc, hsize, -⟩ := hsh.acc hR hP' hwd hfree
        exact ⟨hacc, hsize⟩
      · rename_i hk
        rw [hk]
        exact ⟨ConstOn.accOn (ConstOn.of_noBVar hR (hsh.mono hP')), SizeOn.const (empty_mem_tg w)⟩
    refine ⟨hhead.1, hhead.2, fun ρ ρ₀ hr hw => mem_tg_of_mem_univ ((hok ρ ρ₀ hr).1.2.2.1 hw), ?_⟩
    refine ih (l + 1) (R.underBoth F) hdrop (fun i G hG hi => hshape i G hG (by omega))
      (FrameRel.AgreesOff.mono (hR.underBoth F) holes_shift) ?_
      (fun hw => (hfree hw).underBoth F)
    rintro _ _ ⟨x, ρ, ρ', rfl, rfl, hr, hx, hx'⟩
    exact ⟨(hok ρ ρ' hr).1.2.2.2 x hx, (hok ρ ρ' hr).2.2.2.2 x hx'⟩

end Kernel.Proof.ModelConstruction
