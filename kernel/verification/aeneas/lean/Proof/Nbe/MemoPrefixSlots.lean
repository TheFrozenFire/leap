import Proof.Nbe.MemoPrefixDefs
import Proof.Nbe.MemoStoreReads

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Nbe

/-- Replacing memo fields preserves every immutable value reading. -/
theorem StoreExtends.setSlot {R : Rd} {i : Usize} {old replacement : nbe.Slot}
    (slot : R.s.vals.val[i.val]? = some old) (same : replacement.val = old.val) :
    StoreExtends R ⟨R.names, { R.s with vals := R.s.vals.set i replacement }, R.environment⟩ := by
  refine ⟨.refl _, .refl _, ?_, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, .refl _⟩
  intro v x hv
  simp only [Rd.slotVal, alloc.vec.Vec.set_val_eq] at hv ⊢
  by_cases index : v.val = i.val
  · have valid := (List.getElem?_eq_some_iff.mp slot).1
    rw [index, slot] at hv
    rw [index, List.getElem?_set_self valid]
    simpa only [Option.map_some, same] using hv
  · rw [List.getElem?_set_ne (Ne.symm index)]
    exact hv

/-- A slot memo write carries its new certificates and preserves every other memo. -/
theorem MemoPrefixes.setSlot {W R v} {i : Usize} {old replacement : nbe.Slot}
    (h : MemoPrefixes W R) (index : i.val = v.val)
    (slot : R.s.vals.val[i.val]? = some old) (same : replacement.val = old.val)
    (domain : replacement.dom ≠ nbe.NONE → MemoValuePrefix W R v replacement.dom)
    (whnf : ∀ r, Memo replacement.whnf = some r → MemoValuePrefix W R v r)
    (red : ∀ r, Memo replacement.red = some r → r.val ≠ U32.max - 1 → MemoValuePrefix W R v r) :
    MemoPrefixes W ⟨R.names, { R.s with vals := R.s.vals.set i replacement }, R.environment⟩ := by
  have growth := StoreExtends.setSlot slot same
  have back : ∀ (w : nbe.V) s, (R.s.vals.set i replacement).val[w.val]? = some s →
      (w = v ∧ s = replacement) ∨ (w ≠ v ∧ R.s.vals.val[w.val]? = some s) := by
    intro w s hs
    simp only [alloc.vec.Vec.set_val_eq] at hs
    by_cases eqIndex : w.val = i.val
    · have valid := (List.getElem?_eq_some_iff.mp slot).1
      rw [eqIndex, List.getElem?_set_self valid] at hs
      exact .inl ⟨UScalar.eq_of_val_eq (eqIndex.trans index), (Option.some.inj hs).symm⟩
    · rw [List.getElem?_set_ne (Ne.symm eqIndex)] at hs
      exact .inr ⟨fun eq => eqIndex (eq ▸ index.symm), hs⟩
  refine ⟨fun w t ht => (h.types w t ht).mono growth,
    fun key t scope ht => (h.infer key t scope ht).mono growth, ?_, ?_, ?_, ?_⟩
  · intro w s hs hn
    rcases back w s hs with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact (domain hn).mono growth
    · exact (h.domains w s hs hn).mono growth
  · intro w s r hs hm
    rcases back w s hs with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact (whnf r hm).mono growth
    · exact (h.whnf w s r hs hm).mono growth
  · intro w s r hs hm hn
    rcases back w s hs with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact (red r hm hn).mono growth
    · exact (h.red w s r hs hm hn).mono growth
  · intro key t ht
    obtain ⟨w, scope, hk, bounded⟩ := h.checked key t ht
    exact ⟨w, scope, hk, bounded.mono growth⟩

/-- Recording a weak-head memo stores its bound for every prefix of the key. -/
theorem MemoPrefixes.setWhnf {W R v} {i : Usize} {slot : nbe.Slot} {whnf : U32}
    (h : MemoPrefixes W R) (index : i.val = v.val)
    (stored : R.s.vals.val[i.val]? = some slot) (bound : MemoValuePrefix W R v whnf) :
    MemoPrefixes W ⟨R.names, { R.s with vals := R.s.vals.set i { slot with whnf } }, R.environment⟩ := by
  apply h.setSlot (replacement := { slot with whnf }) index stored rfl
  · exact fun hn => h.domains v slot (index ▸ stored) hn
  · intro r hm
    have eq : whnf = r := (show whnf ≠ nbe.NONE ∧ whnf = r by simpa [Memo] using hm).2
    exact eq ▸ bound
  · exact fun r hm hn => h.red v slot r (index ▸ stored) hm hn

/-- Recording a domain memo stores its bound for every prefix of the closure. -/
theorem MemoPrefixes.setDom {W R v} {i : Usize} {slot : nbe.Slot} {dom : U32}
    (h : MemoPrefixes W R) (index : i.val = v.val)
    (stored : R.s.vals.val[i.val]? = some slot) (bound : MemoValuePrefix W R v dom) :
    MemoPrefixes W ⟨R.names, { R.s with vals := R.s.vals.set i { slot with dom } }, R.environment⟩ := by
  apply h.setSlot (replacement := { slot with dom }) index stored rfl
  · exact fun _ => bound
  · exact fun r hm => h.whnf v slot r (index ▸ stored) hm
  · exact fun r hm hn => h.red v slot r (index ▸ stored) hm hn

/-- A reduction memo needs a certificate only for a replayable reduct, excluding the stuck marker. -/
theorem MemoPrefixes.setRed {W R v} {i : Usize} {slot : nbe.Slot} {red : U32}
    (h : MemoPrefixes W R) (index : i.val = v.val)
    (stored : R.s.vals.val[i.val]? = some slot)
    (bound : ∀ r, Memo red = some r → r.val ≠ U32.max - 1 → MemoValuePrefix W R v r) :
    MemoPrefixes W ⟨R.names, { R.s with vals := R.s.vals.set i { slot with red } }, R.environment⟩ := by
  apply h.setSlot (replacement := { slot with red }) index stored rfl
  · exact fun hn => h.domains v slot (index ▸ stored) hn
  · exact fun r hm => h.whnf v slot r (index ▸ stored) hm
  · exact bound

/-- Appending slots with unset memos preserves every prefix certificate. -/
theorem MemoPrefixes.appendVals {W R} (h : MemoPrefixes W R)
    (vals : alloc.vec.Vec nbe.Slot)
    (old : ∀ (i : Nat) (slot : nbe.Slot), R.s.vals.val[i]? = some slot → vals.val[i]? = some slot)
    (fresh : ∀ (i : Nat) (slot : nbe.Slot), vals.val[i]? = some slot → R.s.vals.val[i]? = none →
      slot.dom = nbe.NONE ∧ slot.whnf = nbe.NONE ∧ slot.red = nbe.NONE) :
    MemoPrefixes W ⟨R.names, { R.s with vals }, R.environment⟩ := by
  apply h.transfer (StoreExtends.appendVals R vals old)
  refine ⟨fun _ _ hit => hit, fun _ _ hit => hit, fun _ _ hit => hit, ?_, ?_, ?_⟩
  · intro v slot hit set
    cases previous : R.s.vals.val[v.val]? with
    | none => exact (set (fresh v.val slot hit previous).1).elim
    | some entry =>
      have eq := old v.val entry previous
      rw [hit] at eq
      cases eq
      exact ⟨slot, rfl, rfl⟩
  · intro v slot r hit set
    cases previous : R.s.vals.val[v.val]? with
    | none => simp [Memo, (fresh v.val slot hit previous).2.1] at set
    | some entry =>
      have eq := old v.val entry previous
      rw [hit] at eq
      cases eq
      exact ⟨slot, rfl, set⟩
  · intro v slot r hit set _
    cases previous : R.s.vals.val[v.val]? with
    | none => simp [Memo, (fresh v.val slot hit previous).2.2] at set
    | some entry =>
      have eq := old v.val entry previous
      rw [hit] at eq
      cases eq
      exact ⟨slot, rfl, set⟩

end Kernel.Proof.Nbe
