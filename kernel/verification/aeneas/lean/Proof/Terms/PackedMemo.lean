import Proof.Terms.Memo

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- The injective 96-bit encoding used by the three-handle caches. -/
def scopeKey (key : U32 × U32 × U32) : U128 :=
  ⟨((key.1.bv.setWidth 128) <<< 64) |||
    ((key.2.1.bv.setWidth 128) <<< 32) ||| key.2.2.bv.setWidth 128⟩

theorem scopeKey_injective : Function.Injective scopeKey := by
  intro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  have he : (((a.bv.setWidth 128) <<< 64) |||
      ((b.bv.setWidth 128) <<< 32) ||| c.bv.setWidth 128) =
    (((a'.bv.setWidth 128) <<< 64) |||
      ((b'.bv.setWidth 128) <<< 32) ||| c'.bv.setWidth 128) := congrArg UScalar.bv h
  have ha : a.bv = a'.bv := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change i < 32 at hi
    have hb := congrArg (fun v : BitVec 128 => v.getLsbD (i + 64)) he
    simpa (disch := omega) [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge,
      show i < 32 from hi, show i < 64 by omega, show i + 32 < 64 by omega] using hb
  have hb : b.bv = b'.bv := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change i < 32 at hi
    have hb := congrArg (fun v : BitVec 128 => v.getLsbD (i + 32)) he
    simpa (disch := omega) [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge,
      show i < 32 from hi, show i < 64 by omega, show i + 32 < 64 by omega] using hb
  have hc : c.bv = c'.bv := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change i < 32 at hi
    have hb := congrArg (fun v : BitVec 128 => v.getLsbD (i + 0)) he
    simpa (disch := omega) [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge,
      show i < 32 from hi, show i < 64 by omega, show i + 32 < 64 by omega] using hb
  cases UScalar.eq_of_val_eq (congrArg BitVec.toNat ha)
  cases UScalar.eq_of_val_eq (congrArg BitVec.toNat hb)
  cases UScalar.eq_of_val_eq (congrArg BitVec.toNat hc)
  rfl

/-- Generated key packing implements the cache-key encoding exactly. -/
theorem scope_pack_spec (a b c : U32) : verified_cache.pack a b c = ok (scopeKey (a, b, c)) := by
  simp only [verified_cache.pack, scopeKey, lift, bind_ok, HShiftLeft.hShiftLeft,
    UScalar.shiftLeft_IScalar, UScalar.shiftLeft,
    show (64#i32 : I32).val = 64 from rfl,
    show (32#i32 : I32).val = 32 from rfl,
    show (64#i32 : I32).toNat = 64 from rfl,
    show (32#i32 : I32).toNat = 32 from rfl,
    show (64 : Int) ≥ 0 by decide, show (32 : Int) ≥ 0 by decide,
    UScalarTy.numBits, show 64 < 128 by decide, show 32 < 128 by decide, ite_true, bind_ok]
  rfl

/-- Every packed cache binding has a source key satisfying its semantic relation. -/
def PackedMemoWF (P : (U32 × U32 × U32) → U32 → Prop) (memo : verified_cache.Cache) : Prop :=
  MemoWF (fun packed value => ∃ key, packed = scopeKey key ∧ P key value) memo.data

theorem u128_eq_spec : Model.EqSpec core.cmp.EqU128 := by
  intro a b
  simp [core.cmp.EqU128, core.cmp.PartialEqU128, UScalar.eq_equiv]

/-- Successful lookup in a sound packed cache justifies its semantic relation. -/
theorem PackedMemoWF.get {P memo key value} (hw : PackedMemoWF P memo)
    (h : verified_cache.Cache.get memo key = ok (some value)) : P key value := by
  rcases key with ⟨a, b, c⟩
  simp only [verified_cache.Cache.get, scope_pack_spec, bind_ok] at h
  obtain ⟨found, hf, h⟩ := bind_eq_ok h
  cases found with
  | none => simp at h
  | some r =>
    cases Option.some.inj (Result.ok_injective h)
    obtain ⟨key, hk, hp⟩ := hw _ _ (map_get_entry u128_eq_spec hf)
    cases scopeKey_injective hk
    exact hp

/-- Insertion of a justified cache entry preserves soundness. -/
theorem PackedMemoWF.insert {P memo key value memo'} (hw : PackedMemoWF P memo)
    (hp : P key value) (h : verified_cache.Cache.insert memo key value = ok memo') :
    PackedMemoWF P memo' := by
  rcases key with ⟨a, b, c⟩
  simp only [verified_cache.Cache.insert, scope_pack_spec, bind_ok] at h
  obtain ⟨⟨old, next⟩, hi, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact MemoWF.insert u128_eq_spec hw ⟨(a, b, c), rfl, hp⟩ hi

/-- Clearing a packed cache establishes every semantic relation. -/
theorem packed_memo_clear {P memo memo'} (h : verified_cache.Cache.clear memo = ok memo') :
    PackedMemoWF P memo' := by
  unfold verified_cache.Cache.clear at h
  obtain ⟨next, hn, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact memo_clear_wf hn

/-- A monotone semantic relation remains valid for every stored packed binding. -/
theorem PackedMemoWF.imp {P Q memo} (hw : PackedMemoWF P memo)
    (hpq : ∀ key value, P key value → Q key value) : PackedMemoWF Q memo := by
  intro packed value hv
  obtain ⟨key, hk, hp⟩ := hw packed value hv
  exact ⟨key, hk, hpq key value hp⟩

/-- A newly inserted cache binding is returned by the same request. -/
theorem packed_memo_insert_get {memo key value memo'}
    (h : verified_cache.Cache.insert memo key value = ok memo') :
    verified_cache.Cache.get memo' key = ok (some value) := by
  rcases key with ⟨a, b, c⟩
  simp only [verified_cache.Cache.insert, scope_pack_spec, bind_ok] at h
  obtain ⟨⟨old, next⟩, hi, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hc := map_insert_contents u128_eq_spec hi
  have hget : std.collections.hash.map.HashMap.get core.cmp.EqU128
      U128.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U128) U128.Insts.CoreHashHash core.cmp.EqU128 next
      (scopeKey (a, b, c)) = ok (some value) := by
    unfold std.collections.hash.map.HashMap.get
    rw [show core.borrow.Borrow.Blanket U128 = ⟨fun k => ok k⟩ from rfl,
      Model.search_identity _ u128_eq_spec, hc]
    simp [Model.FiniteMap.put]
  simp [verified_cache.Cache.get, scope_pack_spec, hget]

/-- Insertion retains every different packed request. -/
theorem packed_memo_insert_other {memo key value memo' query}
    (hne : query ≠ key) (h : verified_cache.Cache.insert memo key value = ok memo') :
    verified_cache.Cache.get memo' query = verified_cache.Cache.get memo query := by
  rcases key with ⟨a, b, c⟩
  rcases query with ⟨x, y, z⟩
  simp only [verified_cache.Cache.insert, scope_pack_spec, bind_ok] at h
  obtain ⟨⟨old, next⟩, hi, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hc := map_insert_contents u128_eq_spec hi
  have hk : scopeKey (x, y, z) ≠ scopeKey (a, b, c) := fun he => hne (scopeKey_injective he)
  simp [verified_cache.Cache.get, scope_pack_spec, map_get_lookup u128_eq_spec, hc,
    Model.FiniteMap.lookup_put_other _ _ _ _ hk]

end Kernel.Proof.Terms
