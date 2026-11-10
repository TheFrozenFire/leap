import Proof.Nbe.NeedsBT
import Proof.Nbe.TermMaskBC

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxHeartbeats 2000000

/-- The syntax determines its conservative mask uniquely. -/
theorem variableMask_functional {W e m n} (h : VariableMask W e m) (h' : VariableMask W e n) : m = n := by
  induction h generalizing n <;> cases h' <;> simp_all
  all_goals grind

/-- Conservative use certifies occurrence whenever the syntax mask is nonsaturated. -/
theorem maskUse_exact {W body m}
    (h : ∃ n, VariableMask W body n ∧ (n = -1 ∨ Mentions W body 0))
    (hm : VariableMask W body m) (hs : m ≠ -1) : Mentions W body 0 := by
  obtain ⟨n, hn, ha | ho⟩ := h
  · exact False.elim (hs ((variableMask_functional hn hm).symm.trans ha))
  · exact ho

/-- Source readings compute the same conservative mask as the syntax judgment. -/
theorem Inv.variableMask {W G Δ names en locals e x} (hi : Inv W G Δ names en)
    (read : Spec.ExprReads en.t en.env locals e x) : VariableMask W e (Terms.storedMask x) := by
  induction read <;> first
    | exact .bound (hi.worldNode ‹_›)
    | exact .free (hi.worldNode ‹_›)
    | exact .sort (hi.worldNode ‹_›)
    | exact .const (hi.worldNode ‹_›)
    | exact .nat (hi.worldNode ‹_›)
    | exact .str (hi.worldNode ‹_›)
    | exact .app (hi.worldNode ‹_›) ‹_› ‹_›
    | exact .lam (hi.worldNode ‹_›) ‹_› ‹_›
    | exact .pi (hi.worldNode ‹_›) ‹_› ‹_›
    | exact .letE (hi.worldNode ‹_›) ‹_› ‹_› ‹_›
    | exact .proj (hi.worldNode ‹_›) ‹_›

private theorem joinMask_positive {a b : BitVec 64} {i : Nat}
    (hs : Terms.joinMask a b ≠ -1) (hb : (Terms.joinMask a b).getLsbD i = true) :
    a ≠ -1 ∧ b ≠ -1 ∧ (a.getLsbD i = true ∨ b.getLsbD i = true) := by
  have ha : a ≠ -1 := by intro he; simp [Terms.joinMask, he] at hs
  have hc : b ≠ -1 := by intro he; simp [Terms.joinMask, he] at hs
  simp only [Terms.joinMask, ite_eq_right (not_or_intro ha hc), BitVec.getLsbD_or,
    Bool.or_eq_true] at hb
  exact ⟨ha, hc, hb⟩

private theorem underMask_positive {a : BitVec 64} {i : Nat}
    (hs : Terms.underMask a ≠ -1) (hb : (Terms.underMask a).getLsbD i = true) :
    a ≠ -1 ∧ a.getLsbD (i + 1) = true := by
  have ha : a ≠ -1 := by intro he; simp [Terms.underMask, he] at hs
  simp only [Terms.underMask, ite_eq_right ha, BitVec.getLsbD_ushiftRight, Nat.add_comm 1] at hb
  exact ⟨ha, hb⟩

/-- A set bit of a nonsaturated source mask certifies an actual occurrence. -/
theorem Inv.mentions_of_mask {W G Δ names en locals e x} (hi : Inv W G Δ names en)
    (read : Spec.ExprReads en.t en.env locals e x) :
    ∀ i, Terms.storedMask x ≠ -1 → (Terms.storedMask x).getLsbD i = true → Mentions W e i := by
  induction read with
  | @bound e j hn =>
    intro i hs hb
    have hj : j.val < 64 := by
      by_contra h
      simp [Terms.storedMask, h] at hs
    simp [Terms.storedMask, hj, BitVec.getLsbD_shiftLeft] at hb
    have he : j.val = i := by omega
    simpa only [he] using Mentions.bound (hi.worldNode hn)
  | free hn _ | sort hn _ | const hn _ _ | nat hn _ | str hn =>
    intro i hs hb
    simp [Terms.storedMask] at hb
  | app hn hf ha ihf iha =>
    intro i hs hb
    obtain ⟨hf, ha, hb | hb⟩ := joinMask_positive hs hb
    · exact .appF (hi.worldNode hn) (ihf i hf hb)
    · exact .appA (hi.worldNode hn) (iha i ha hb)
  | lam hn hd hb ihd ihb =>
    intro i hs hbit
    obtain ⟨hd, hb, hbit | hbit⟩ := joinMask_positive hs hbit
    · exact .lamD (hi.worldNode hn) (ihd i hd hbit)
    · obtain ⟨hb, hbit⟩ := underMask_positive hb hbit
      exact .lamB (hi.worldNode hn) (ihb (i + 1) hb hbit)
  | pi hn hd hb ihd ihb =>
    intro i hs hbit
    obtain ⟨hd, hb, hbit | hbit⟩ := joinMask_positive hs hbit
    · exact .piD (hi.worldNode hn) (ihd i hd hbit)
    · obtain ⟨hb, hbit⟩ := underMask_positive hb hbit
      exact .piB (hi.worldNode hn) (ihb (i + 1) hb hbit)
  | letE hn ht hv hb iht ihv ihb =>
    intro i hs hbit
    obtain ⟨htv, hb, hbit | hbit⟩ := joinMask_positive hs hbit
    · obtain ⟨ht, hv, hbit | hbit⟩ := joinMask_positive htv hbit
      · exact .letT (hi.worldNode hn) (iht i ht hbit)
      · exact .letV (hi.worldNode hn) (ihv i hv hbit)
    · obtain ⟨hb, hbit⟩ := underMask_positive hb hbit
      exact .letB (hi.worldNode hn) (ihb (i + 1) hb hbit)
  | proj hn _ ha iha =>
    exact fun i hs hb => .proj (hi.worldNode hn) (iha i hs hb)

/-- A returning mask query reads the conservative mask of an occupied source node. -/
theorem Inv.maskReading {W G Δ names self view e mask} (hi : Inv W G Δ names self)
    (hv : nbe.Engine.view self = ok view) (hc : nbe.View.mask view e = ok mask) :
    ∃ locals x, Spec.ExprReads self.t self.env locals e x ∧ mask.bv = Terms.storedMask x := by
  cases Result.ok_injective hv
  unfold nbe.View.mask at hc
  obtain ⟨m, hm, hc⟩ := bind_eq_ok hc
  cases Result.ok_injective hc
  obtain ⟨locals, wf, nodes, metas, source, _⟩ := hi.termStore
  have hm := view_meta_stored wf.metas metas hm
  have he : e.val < (Spec.arenaData self.t.scope.nodes).length := by
    rw [wf.lengths]
    exact (List.getElem?_eq_some_iff.mp hm).1
  obtain ⟨x, hx⟩ := wf.reads e _ (List.getElem?_eq_getElem he)
  exact ⟨locals, x, hx, (wf.metadata e x m hx hm).mask⟩

/-- Testing the low mask bit is exactly the machine binder test. -/
theorem mask_low_zero (mask : U64) :
    (mask &&& 1#u64 = 0#u64) ↔ mask.bv.getLsbD 0 = false := by
  change (UScalar.mk (ty := .U64) (mask.bv &&& 1#64) = UScalar.mk (ty := .U64) 0#64) ↔ _
  rw [UScalar.mk.injEq, BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases mask.bv.getLsbD 0 <;> simp

/-- Binder inspection may conservatively select a used path, and certifies avoidance on the unused path. -/
theorem Inv.maskBinder {W G Δ names self view body mask} (hi : Inv W G Δ names self)
    (hv : nbe.Engine.view self = ok view) (hc : nbe.View.mask view body = ok mask) :
    ((mask &&& 1#u64 ≠ 0#u64) →
      ∃ m, VariableMask W body m ∧ (m = -1 ∨ Mentions W body 0)) ∧
    ((mask &&& 1#u64 = 0#u64) → Avoids W body 0) := by
  obtain ⟨locals, x, hx, hm⟩ := hi.maskReading hv hc
  constructor
  · intro hbit
    refine ⟨_, hi.variableMask hx, ?_⟩
    by_cases hs : Terms.storedMask x = -1
    · exact .inl hs
    · apply Or.inr
      apply hi.mentions_of_mask hx 0 hs
      have hb : mask.bv.getLsbD 0 = true := by
        have hn : mask.bv.getLsbD 0 ≠ false := fun h => hbit ((mask_low_zero mask).mpr h)
        cases h : mask.bv.getLsbD 0 <;> simp_all
      rwa [← hm]
  · intro hz
    have hb := (mask_low_zero mask).mp hz
    rw [hm] at hb
    apply hi.avoids_of_mask hx 0 _ hb
    intro hs
    simp [hs] at hb

/-- The unused-binder query returns definite absence, and its complement is conservative use. -/
theorem bindsUnused_of_invBT {W names self p answer en G Δ P}
    (hc : nbe.Engine.binds_unused self p = ok (answer, en)) (hi : Inv W G Δ names self)
    (hr : ReadsVal (Rd.ofEngine names self) p P) (hp : IsPi P) :
    en = self ∧ (answer = false → PiUses W P) ∧ (answer = true → PiAvoids W P) := by
  unfold nbe.Engine.binds_unused at hc
  obtain ⟨view, hv, hc⟩ := bind_eq_ok hc
  obtain ⟨slot, hs, hc⟩ := bind_eq_ok hc
  cases hr with
  | pi hslotVal henv =>
    obtain ⟨view', hv', hs'⟩ := engine_view_val hslotVal
    have he := Result.ok_injective (hv.symm.trans hv')
    subst view
    have he := Result.ok_injective (hs.symm.trans hs')
    subst slot
    obtain ⟨mask, hm, hc⟩ := bind_eq_ok hc
    simp only [lift, bind_ok] at hc
    cases Result.ok_injective hc
    obtain ⟨hyes, hno⟩ := hi.maskBinder hv' hm
    exact ⟨rfl, fun h => hyes (by simpa using h), fun h => hno (by simpa using h)⟩
  | lamType hslotVal hdom henv =>
    obtain ⟨view', hv', hs'⟩ := engine_view_val hslotVal
    have he := Result.ok_injective (hv.symm.trans hv')
    subst view
    have he := Result.ok_injective (hs.symm.trans hs')
    subst slot
    obtain ⟨mask, hm, hc⟩ := bind_eq_ok hc
    simp only [lift, bind_ok] at hc
    cases Result.ok_injective hc
    obtain ⟨hyes, hno⟩ := hi.maskBinder hv' hm
    exact ⟨rfl, fun h => hyes (by simpa using h), fun h => hno (by simpa using h)⟩
  | neutral hv hh he | lam hv he | sort hv hl | nat hv hn | str hv | unused hv =>
    simp [IsPi] at hp

/-- The generated Π binder test preserves the engine and gives conservative use or definite avoidance. -/
theorem piUsesBinder_of_invBT (W : World) (names : verified_arena.Arena env.NameKey) :
    PiUsesBinderBT W names := by
  intro self p answer en G Δ P hc hi hr
  cases hr with
  | term henv =>
    unfold nbe.Engine.pi_uses_binder at hc
    obtain ⟨view, hv, hc⟩ := bind_eq_ok hc
    obtain ⟨mask, hm, hc⟩ := bind_eq_ok hc
    simp only [lift, bind_ok] at hc
    cases Result.ok_injective hc
    obtain ⟨hyes, hno⟩ := hi.maskBinder hv hm
    exact ⟨rfl, fun h => hyes (by simpa using h), fun h => hno (by simpa using h)⟩
  | closure hslot henv =>
    unfold nbe.Engine.pi_uses_binder at hc
    obtain ⟨view, hv, hc⟩ := bind_eq_ok hc
    obtain ⟨mask, hm, hc⟩ := bind_eq_ok hc
    simp only [lift, bind_ok] at hc
    cases Result.ok_injective hc
    obtain ⟨hyes, hno⟩ := hi.maskBinder hv hm
    exact ⟨rfl, fun h => hyes (by simpa using h), fun h => hno (by simpa using h)⟩
  | value hval hp =>
    unfold nbe.Engine.pi_uses_binder at hc
    obtain ⟨⟨unused, en'⟩, hu, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hc
    obtain ⟨rfl, hyes, hno⟩ := bindsUnused_of_invBT hu hi hval hp
    exact ⟨rfl, fun h => hyes (by simpa using h), fun h => hno (by simpa using h)⟩

end Kernel.Proof.Nbe
