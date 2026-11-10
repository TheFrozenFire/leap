import Proof.Nbe.PrefixCodeBE
import Proof.Nbe.OriginPreservation

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- Term-local bounds indexed by the kind of represented store data. -/
def CodeLocalPrefix (W : World) (n : Nat) : (k : RKind) → k.Code → Prop
  | .val => CVal.LocalPrefix W n
  | .head => CHead.LocalPrefix W n
  | .elim => fun e => match e with
    | .app a => a.LocalPrefix W n
    | .proj .. => True
  | .spine => CElim.LocalPrefixAll W n
  | .env => CEnv.LocalPrefix W n

/-- An independent reading has no context-dependent head or captured component. -/
def IndependentReading (H : Handles) : (k : RKind) → k.Handle → Prop
  | .val => fun v => H.val v = .independent
  | .head => fun h => match h with
    | .Var _ ty => H.val ty = .independent
    | .Local _ => False
    | .Const .. => True
  | .elim => fun e => match e with
    | .App a => H.val a = .independent
    | .Proj .. => True
  | .spine => fun sp => H.spine sp = .independent
  | .env => fun env => H.env env = .independent

private theorem prefix_snoc {W n es e} (hs : CElim.LocalPrefixAll W n es)
    (he : CodeLocalPrefix W n .elim e) : CElim.LocalPrefixAll W n (es ++ [e]) := by
  induction es with
  | nil => cases e <;> first | exact ⟨he, trivial⟩ | trivial
  | cons x xs ih => cases x <;> first | exact ⟨hs.1, ih hs.2⟩ | exact ih hs

private theorem prefix_cells {W n cells}
    (h : ∀ (i : Nat) a, cells[i]? = some (some a) → CVal.LocalPrefix W n a) :
    CEnv.LocalPrefixCells W n cells := by
  induction cells with
  | nil => trivial
  | cons x xs ih =>
    cases x with
    | none => exact ih (fun i a hi => h (i + 1) a hi)
    | some a => exact ⟨h 0 a rfl, ih (fun i a hi => h (i + 1) a hi)⟩

/-- Independent handles contain no term-level locals, including in unused captures and binder syntax. -/
theorem Reads.independentPrefix {W H R k handle code} (read : Reads R k handle code)
    (handles : HandlesOK W H R) (independent : IndependentReading H k handle) (n : Nat) :
    CodeLocalPrefix W n k code := by
  have slot : ∀ v x, R.slotVal v = some x → SlotOrigins W H R v x := by
    intro v x stored
    obtain ⟨entry, envStored, same⟩ := Option.map_eq_some_iff.mp stored
    exact same ▸ handles.slots v entry envStored
  induction read with
  | @neutral v head sp ch es stored rh rs ihh ihs =>
    have parts := slot v _ stored
    have spineIndependent : H.spine sp = .independent := by
      have refines := parts.2.1
      rw [independent] at refines
      exact refines.eq_independent
    have headIndependent : IndependentReading H .head head := by
      cases head with
      | Var level ty =>
        have refines := parts.2.2.2
        rw [independent] at refines
        exact refines.eq_independent
      | Local lid => exact (handles.localHeads v lid sp stored independent).elim
      | Const _ _ _ => trivial
    exact ⟨ihh headIndependent, ihs spineIndependent⟩
  | @lam v d env b σ stored re ih | @pi v d env b σ stored re ih =>
    have parts := slot v _ stored
    have envIndependent : H.env env = .independent := by
      have refines := parts.2.1
      rw [independent] at refines
      exact refines.eq_independent
    exact ⟨.of_no_free (fun free => parts.2.2 (.inl free) independent), ih envIndependent,
      .of_no_free (fun free => parts.2.2 (.inr free) independent)⟩
  | @lamType v d env b D σ stored rd re ihd ihe =>
    have parts := slot v _ stored
    have domIndependent : H.val d = .independent := by
      have refines := parts.2.1
      rw [independent] at refines
      exact refines.eq_independent
    have envIndependent : H.env env = .independent := by
      have refines := parts.2.2.2.1
      rw [independent] at refines
      exact refines.eq_independent
    exact ⟨ihd domIndependent, ihe envIndependent,
      .of_no_free (fun free => parts.2.2.2.2 free independent)⟩
  | sort => trivial
  | nat => trivial
  | str => trivial
  | unused => trivial
  | rigid read ih => exact ih independent
  | loc => exact independent.elim
  | const => trivial
  | app read ih => exact ih independent
  | proj => trivial
  | nil => trivial
  | root => trivial
  | @snoc sp node es e nz stored rs re ihs ihe =>
    have parts := handles.spines sp node nz stored
    have prevIndependent : H.spine node.prev = .independent := by
      have refines := parts.2.1
      rw [independent] at refines
      exact refines.eq_independent
    apply prefix_snoc (ihs prevIndependent)
    apply ihe
    cases raw : node.elim with
    | Proj _ _ => trivial
    | App a =>
      have refines := (parts.2.2 a raw).2
      rw [independent] at refines
      exact refines.eq_independent
  | @cons env node f g a cells stored frame len subst rv re ihv ihe =>
    obtain ⟨entry, raw, same⟩ := Option.map_eq_some_iff.mp stored
    cases same
    have nonempty : entry.len ≠ 0#u32 := by
      intro eq
      simp only [eq, UScalar.ofNatCore_val_eq] at len
      omega
    have parts := (handles.envs env entry raw).1 frame nonempty
    have prevIndependent : H.env entry.parent = .independent := by
      have refines := parts.2.2.1
      rw [independent] at refines
      exact refines.eq_independent
    have valIndependent : H.val entry.value = .independent := by
      have refines := parts.2.2.2
      rw [independent] at refines
      exact refines.eq_independent
    exact ⟨ihv valIndependent, ihe prevIndependent⟩
  | @frame env node fr f cells stored framed raw mask subst len holes available readings ih =>
    obtain ⟨entry, envStored, same⟩ := Option.map_eq_some_iff.mp stored
    cases same
    apply prefix_cells
    intro i a hit
    obtain ⟨v, value⟩ := Option.isSome_iff_exists.mp (available i a hit)
    have valid : i < cells.length := (List.getElem?_eq_some_iff.mp hit).1
    have bit : fr.mask.val.testBit i := by
      cases eq : fr.mask.val.testBit i with
      | true => rfl
      | false =>
        have empty := (holes i valid).2 eq
        rw [hit] at empty
        cases empty
    have refines := ((handles.envs env entry envStored).2 framed fr raw i v bit value).2
    rw [independent] at refines
    exact ih i a hit v value refines.eq_independent

end Kernel.Proof.Nbe
