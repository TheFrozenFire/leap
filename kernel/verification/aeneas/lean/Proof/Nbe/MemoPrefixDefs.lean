import Proof.Nbe.PrefixCodeBE

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Nbe

/-- A value memo stays inside every local declaration prefix containing its key. -/
def MemoValuePrefix (W : World) (R : Rd) (v t : nbe.V) : Prop :=
  ∃ a b, ReadsVal R v a ∧ ReadsVal R t b ∧
    ∀ n, a.LocalPrefix W n → b.LocalPrefix W n

/-- A term memo stays inside every prefix containing its source syntax and captures. -/
def MemoTermPrefix (W : World) (R : Rd) (key : U64) (t : nbe.V) : Prop :=
  ∃ (env e : U32) (σ : CEnv) (b : CVal), key.val = env.val * 2^32 + e.val ∧
    EnvRep R env σ ∧ ReadsVal R t b ∧
    ∀ n, TermScoped W n e → σ.LocalPrefix W n → b.LocalPrefix W n

/-- Prefix bounds for memos whose semantic judgments may retain unused captures. -/
structure MemoPrefixes (W : World) (R : Rd) : Prop where
  types : ∀ v t, Model.FiniteMap.lookup R.s.types.contents v = some t → MemoValuePrefix W R v t
  infer : ∀ key t scope, TableHas R.s.infer key (t, scope) → MemoTermPrefix W R key t
  domains : ∀ (v : nbe.V) (slot : nbe.Slot), R.s.vals.val[v.val]? = some slot → slot.dom ≠ nbe.NONE →
    MemoValuePrefix W R v slot.dom
  whnf : ∀ (v : nbe.V) (slot : nbe.Slot) (r : nbe.V), R.s.vals.val[v.val]? = some slot → Memo slot.whnf = some r →
    MemoValuePrefix W R v r
  red : ∀ (v : nbe.V) (slot : nbe.Slot) (r : nbe.V), R.s.vals.val[v.val]? = some slot → Memo slot.red = some r →
    r.val ≠ U32.max - 1 → MemoValuePrefix W R v r
  checked : ∀ key t, TableHas R.s.checked key t →
    ∃ (v scope : U32), key.val = v.val * 2^32 + scope.val ∧ MemoValuePrefix W R v t

/-- Prefix evidence survives store growth because its represented codes are immutable. -/
theorem MemoValuePrefix.mono {W R R' v t} (bound : MemoValuePrefix W R v t)
    (growth : StoreExtends R R') : MemoValuePrefix W R' v t := by
  obtain ⟨a, b, ha, hb, bounded⟩ := bound
  exact ⟨a, b, ha.mono growth, hb.mono growth, bounded⟩

/-- Prefix evidence for a term memo survives store growth. -/
theorem MemoTermPrefix.mono {W R R' key t} (bound : MemoTermPrefix W R key t)
    (growth : StoreExtends R R') : MemoTermPrefix W R' key t := by
  obtain ⟨env, e, σ, b, hk, hσ, hb, bounded⟩ := bound
  exact ⟨env, e, σ, b, hk, hσ.mono growth, hb.mono growth, bounded⟩

/-- Memo replay uses the prefix of the current immutable key reading. -/
theorem MemoValuePrefix.replay {W R v t a n} (bound : MemoValuePrefix W R v t)
    (read : ReadsVal R v a) (within : a.LocalPrefix W n) : PrefixValReads W n R t := by
  obtain ⟨a', b, ha, hb, bounded⟩ := bound
  cases Reads.functional read ha
  exact ⟨b, hb, bounded n within⟩

/-- Inference memo replay uses the source term and environment represented by its packed key. -/
theorem MemoTermPrefix.replay {W R key t env e σ n} (bound : MemoTermPrefix W R key t)
    (packed : key.val = env.val * 2^32 + e.val) (read : EnvRep R env σ)
    (term : TermScoped W n e) (within : σ.LocalPrefix W n) : PrefixValReads W n R t := by
  obtain ⟨env', e', σ', b, hk, hσ, hb, bounded⟩ := bound
  have envEq : env' = env := by
    apply UScalar.eq_of_val_eq
    have he := env.hBounds
    have he' := env'.hBounds
    have ht := e.hBounds
    have ht' := e'.hBounds
    simp only [UScalarTy.numBits] at he he' ht ht'
    omega
  have termEq : e' = e := by
    apply UScalar.eq_of_val_eq
    have he := env.hBounds
    have he' := env'.hBounds
    have ht := e.hBounds
    have ht' := e'.hBounds
    simp only [UScalarTy.numBits] at he he' ht ht'
    omega
  subst env'; subst e'
  cases Reads.functional read hσ
  exact ⟨b, hb, bounded n term within⟩

/-- Every memo a reader can replay in the target was already present in the source. -/
structure MemoReplayBack (R R' : Rd) : Prop where
  types : ∀ v t, Model.FiniteMap.lookup R'.s.types.contents v = some t →
    Model.FiniteMap.lookup R.s.types.contents v = some t
  infer : ∀ key entry, TableHas R'.s.infer key entry → TableHas R.s.infer key entry
  checked : ∀ key t, TableHas R'.s.checked key t → TableHas R.s.checked key t
  domains : ∀ (v : nbe.V) (slot : nbe.Slot), R'.s.vals.val[v.val]? = some slot → slot.dom ≠ nbe.NONE →
    ∃ old : nbe.Slot, R.s.vals.val[v.val]? = some old ∧ old.dom = slot.dom
  whnf : ∀ (v : nbe.V) (slot : nbe.Slot) (r : nbe.V), R'.s.vals.val[v.val]? = some slot → Memo slot.whnf = some r →
    ∃ old : nbe.Slot, R.s.vals.val[v.val]? = some old ∧ Memo old.whnf = some r
  red : ∀ (v : nbe.V) (slot : nbe.Slot) (r : nbe.V), R'.s.vals.val[v.val]? = some slot → Memo slot.red = some r →
    r.val ≠ U32.max - 1 →
    ∃ old : nbe.Slot, R.s.vals.val[v.val]? = some old ∧ Memo old.red = some r

/-- A store mutation with no new replayable memo preserves its prefix certificates. -/
theorem MemoPrefixes.transfer {W R R'} (h : MemoPrefixes W R)
    (growth : StoreExtends R R') (back : MemoReplayBack R R') : MemoPrefixes W R' where
  types := fun v t ht => (h.types v t (back.types v t ht)).mono growth
  infer := fun key t scope ht => (h.infer key t scope (back.infer key (t, scope) ht)).mono growth
  checked := fun key t ht => by
    obtain ⟨v, scope, hk, bound⟩ := h.checked key t (back.checked key t ht)
    exact ⟨v, scope, hk, bound.mono growth⟩
  domains := fun v slot hs hn => by
    obtain ⟨old, ho, he⟩ := back.domains v slot hs hn
    have bound := h.domains v old ho (he ▸ hn)
    exact he ▸ bound.mono growth
  whnf := fun v slot r hs hm => by
    obtain ⟨old, ho, hm⟩ := back.whnf v slot r hs hm
    exact (h.whnf v old r ho hm).mono growth
  red := fun v slot r hs hm hn => by
    obtain ⟨old, ho, hm⟩ := back.red v slot r hs hm hn
    exact (h.red v old r ho hm hn).mono growth

/-- Unchanged memo containers have no new replayable entries. -/
theorem MemoReplayBack.of_eq {R R' : Rd}
    (types : R'.s.types = R.s.types) (infer : R'.s.infer = R.s.infer)
    (checked : R'.s.checked = R.s.checked) (vals : R'.s.vals = R.s.vals) : MemoReplayBack R R' where
  types := fun v t ht => by rw [types] at ht; exact ht
  infer := fun key entry ht => by rw [infer] at ht; exact ht
  checked := fun key t ht => by rw [checked] at ht; exact ht
  domains := fun v slot hs _ => by rw [vals] at hs; exact ⟨slot, hs, rfl⟩
  whnf := fun v slot r hs hm => by rw [vals] at hs; exact ⟨slot, hs, hm⟩
  red := fun v slot r hs hm _ => by rw [vals] at hs; exact ⟨slot, hs, hm⟩

/-- Unchanged memo containers preserve every prefix certificate through representation growth. -/
theorem MemoPrefixes.of_eq {W R R'} (h : MemoPrefixes W R) (growth : StoreExtends R R')
    (slots : R'.s.vals = R.s.vals) (types : R'.s.types = R.s.types)
    (infer : R'.s.infer = R.s.infer) (checked : R'.s.checked = R.s.checked) : MemoPrefixes W R' :=
  h.transfer growth (.of_eq types infer checked slots)

end Kernel.Proof.Nbe
