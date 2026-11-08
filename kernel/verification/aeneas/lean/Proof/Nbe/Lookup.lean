import Proof.Nbe.Extend
import Proof.Nbe.Use

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-! ## Counting the variables a pruned frame keeps -/

theorem countOnes_eq (w n : Nat) :
    StdModel.countOnes w n = ((List.range w).filter (n.testBit ·)).length := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    rw [StdModel.countOnes, ih, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    have hs : ((List.range w).filter ((n.testBit ·) ∘ Nat.succ)) =
        (List.range w).filter ((n / 2).testBit ·) := by
      apply List.filter_congr
      intro j _
      simp [Function.comp, Nat.testBit_succ]
    rw [hs]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · simp [h, Nat.testBit_zero]
    · simp [h, Nat.testBit_zero]; omega

/-- The bits of `m` below `i`, counted among the low `w` bits of `m` masked below `i`. -/
theorem filter_masked (m i w : Nat) (hi : i ≤ w) :
    ((List.range w).filter ((m &&& (2 ^ i - 1)).testBit ·)).length = bitsBelow m i := by
  induction w, hi using Nat.le_induction with
  | base =>
    unfold bitsBelow
    congr 1
    apply List.filter_congr
    intro j hj
    simp only [List.mem_range] at hj
    simp [hj]
  | succ w hw ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    simp [show ¬ w < i by omega]

/-- The number of set bits of `m` below `i < 64`. -/
theorem countOnes_masked (m i : Nat) (hi : i < 64) :
    StdModel.countOnes 64 (m &&& (2 ^ i - 1)) = bitsBelow m i := by
  rw [countOnes_eq, filter_masked m i 64 (by omega)]

/-! ## Variable lookup -/

theorem lookup_loop_spec (names : verified_arena.Arena env.NameKey) (t : term.Terms)
    (s : nbe.Store) (e : env.Environment) (k : nbe.Known) (v : nbe.V) {W : World} {H : Handles}
    (hH : HandlesOK W H ⟨names, s, e⟩) :
    ∀ env i, nbe.View.lookup_loop t s e k env i = ok (.Ok v) →
      ∀ σ, EnvRep ⟨names, s, e⟩ env σ → i.val < σ.cells.length →
        (∃ a, σ.cell i.val = some a ∧ ReadsVal ⟨names, s, e⟩ v a) ∧ (H.val v).Refines (H.env env) := by
  partial_induct nbe.View.lookup_loop
  intro loop ih env i h σ hσ hi
  obtain ⟨j, hj, h⟩ := bind_eq_ok h
  simp only [lift] at hj
  cases Result.ok_injective hj
  obtain ⟨node, hnode, h⟩ := bind_eq_ok h
  have hnode' := vec_index hnode
  rw [U32.cast_Usize_val_eq] at hnode'
  have henv : Rd.envAt ⟨names, s, e⟩ env =
      some ⟨node.parent, node.value, node.len, node.subst, node.frame⟩ := by
    simp [Rd.envAt, hnode']
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases hσ with
  | root => simp [CEnv.cells] at hi
  | cons he hf hl hs ha hp =>
    rw [henv] at he
    cases he
    simp only at hf
    have hlen : node.len ≠ 0#u32 := by
      intro h0
      simp only [h0] at hl
      simp at hl
    simp only [hf, bne_self_eq_false, Bool.false_eq_true, ite_false] at hs1
    split at hs1
    · rename_i hi0
      cases Result.ok_injective hs1
      cases Result.ok_injective h
      subst hi0
      exact ⟨⟨_, rfl, ha⟩, ((hH.envs env node hnode').1 hf hlen).2.2.2⟩
    · rename_i hi0
      obtain ⟨i2, hi2, hs1⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs1
      have hi2' : i.val = i2.val + 1 := by
        have := UScalar.sub_equiv i 1#u32
        rw [hi2] at this
        simpa using this.2.1
      have hi0' : i.val ≠ 0 := fun h0 => hi0 (UScalar.eq_of_val_eq (by simpa using h0))
      simp only [CEnv.cells, List.length_cons] at hi
      obtain ⟨⟨a, hc, hr⟩, ho⟩ := ih _ _ h _ hp (by simp only [CEnv.cells]; omega)
      refine ⟨⟨a, ?_, hr⟩, ho.trans ((hH.envs env node hnode').1 hf hlen).2.2.1⟩
      rw [show i.val = i2.val + 1 by omega]
      exact hc
  | @frame _ nd fr f cells he hf hfr hm hs hl hn hsome hv =>
    rw [henv] at he
    cases he
    simp only at hf hfr hm hl
    simp only [show (node.frame != nbe.NONE) = true from bne_iff_ne.mpr hf, ite_true] at hs1
    obtain ⟨j2, hj2, hs1⟩ := bind_eq_ok hs1
    simp only [lift] at hj2
    cases Result.ok_injective hj2
    obtain ⟨fr', hfr', hs1⟩ := bind_eq_ok hs1
    have hfr'' := vec_index hfr'
    rw [U32.cast_Usize_val_eq, hfr] at hfr''
    cases hfr''
    obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
    obtain ⟨r, hr, hs1⟩ := bind_eq_ok hs1
    cases Result.ok_injective hs1
    simp only at h
    cases Result.ok_injective h
    have herr : ∀ u, s2 = Sum.inl u → False := by
      rintro u rfl
      simp only at hr
      obtain ⟨e1, -, hr⟩ := bind_eq_ok hr
      cases Result.ok_injective hr
    split at hs2
    · exact (herr () (Result.ok_injective hs2).symm).elim
    rename_i hi64
    have hi64 : i.val < 64 := by simp only [ge_iff_le, UScalar.le_equiv] at hi64; simpa using hi64
    obtain ⟨i3, hi3, hs2⟩ := bind_eq_ok hs2
    have hi3' : i3.val = 2 ^ i.val := by
      have := U64.ShiftLeft_spec 1#u64 i hi64
      rw [hi3, WP.spec_ok] at this
      rw [this.1, show (1#u64 : U64).val = 1 from rfl, Nat.one_shiftLeft,
        show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hi64)]
    obtain ⟨i4, hi4, hs2⟩ := bind_eq_ok hs2
    simp only [lift] at hi4
    cases Result.ok_injective hi4
    split at hs2
    · exact (herr () (Result.ok_injective hs2).symm).elim
    rename_i hz
    have hbit : fr.mask.val.testBit i.val = true := by
      by_contra hb
      apply hz
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and, hi3']
      apply Nat.eq_of_testBit_eq
      intro j
      simp only [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hj : i.val = j
      · subst hj; simpa using hb
      · simp [hj]
    obtain ⟨i5, hi5, hs2⟩ := bind_eq_ok hs2
    have hi5' : i5.val = 2 ^ i.val - 1 := by
      have := UScalar.sub_equiv i3 1#u64
      rw [hi5] at this
      have h1 := this.2.1
      have h1' : (1#u64 : U64).val = 1 := rfl
      omega
    obtain ⟨below, hb, hs2⟩ := bind_eq_ok hs2
    simp only [lift] at hb
    cases Result.ok_injective hb
    obtain ⟨i6, hi6, hs2⟩ := bind_eq_ok hs2
    have hi6' : i6.val = bitsBelow fr.mask.val i.val := by
      unfold core.num.U64.count_ones at hi6
      dsimp only at hi6
      split at hi6
      · cases Result.ok_injective hi6
        simp only [U32.ofNatCore_val_eq]
        rw [UScalar.val_and, hi5', countOnes_masked _ _ hi64]
      · simp at hi6
    obtain ⟨i7, hi7, hs2⟩ := bind_eq_ok hs2
    have hi7' : i7.val = fr.start.val + i6.val := by
      have := UScalar.add_equiv fr.start i6
      rw [hi7] at this
      exact this.2.1
    obtain ⟨i8, hi8, hs2⟩ := bind_eq_ok hs2
    simp only [lift] at hi8
    cases Result.ok_injective hi8
    obtain ⟨w, hw, hs2⟩ := bind_eq_ok hs2
    have hw' := vec_index hw
    rw [U32.cast_Usize_val_eq, hi7', hi6'] at hw'
    cases Result.ok_injective hs2
    simp only at hr
    cases Result.ok_injective hr
    have hfv : frameValue s fr i.val = some v := hw'
    have hlt : i.val < cells.length := hi
    have hsome' : ∃ a, cells[i.val]? = some (some a) := by
      obtain ⟨c, hc⟩ : ∃ c, cells[i.val]? = some c := ⟨_, List.getElem?_eq_getElem hlt⟩
      cases c with
      | none => rw [(hn i.val hlt).mp hc] at hbit; cases hbit
      | some a => exact ⟨a, hc⟩
    obtain ⟨a, hc⟩ := hsome'
    exact ⟨⟨a, by simp [CEnv.cell, CEnv.cells, hc], hv i.val a hc v hfv⟩,
      ((hH.envs env node hnode').2 hf fr hfr i.val v hbit hfv).2⟩

/-- A successful lookup of a variable in an environment reading as `σ` returns
a value reading as the variable's cell, usable wherever the environment is. -/
theorem lookup_spec {names : verified_arena.Arena env.NameKey} {view : nbe.View} {env : nbe.EnvId}
    {i : Std.U32} {v : nbe.V} {σ : CEnv} {W : World} {H : Handles}
    (hH : HandlesOK W H ⟨names, view.s, view.env⟩) (h : nbe.View.lookup view env i = ok (.Ok v))
    (hσ : EnvRep ⟨names, view.s, view.env⟩ env σ) :
    (∃ a, σ.cell i.val = some a ∧ ReadsVal ⟨names, view.s, view.env⟩ v a) ∧ (H.val v).Refines (H.env env) := by
  unfold nbe.View.lookup at h
  obtain ⟨j, hj, h⟩ := bind_eq_ok h
  simp only [lift] at hj
  cases Result.ok_injective hj
  obtain ⟨en, hen, h⟩ := bind_eq_ok h
  have hen' := vec_index hen
  rw [U32.cast_Usize_val_eq] at hen'
  split at h
  · obtain ⟨e1, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  · rename_i hlt
    obtain ⟨n, hn, -, hlen⟩ := hσ.node
    simp only [Rd.envAt, hen', Option.map_some, Option.some.injEq] at hn
    subst hn
    simp only [ge_iff_le, UScalar.le_equiv, not_le] at hlt
    exact lookup_loop_spec names _ _ _ _ v hH env i h σ hσ (by rw [← hlen]; exact hlt)

end Kernel.Proof.Nbe
