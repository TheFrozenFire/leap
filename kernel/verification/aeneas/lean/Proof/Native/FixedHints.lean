import Proof.Native.FixedSnapshots

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native.FixedEval

def hintKeyEq (a b : U64) : Bool := decide (a = b)

theorem hintKeyEq_lawful (a b : U64) : hintKeyEq a b = true ↔ a = b := by simp [hintKeyEq]

theorem hint_key_eq_spec : Model.EqSpec core.cmp.EqU64 := by
  intro a b
  simp [UScalar.eq_equiv]

@[cbv_eval] theorem hint_default_eq :
    verified_interner.Interner.Insts.CoreDefaultDefault.default U64 verified_interner.HintBucket =
      ok (exposeInterner (emptySnapshot U64 verified_interner.HintBucket hintKeyEq)) :=
  interner_default_eq _ _ _

@[cbv_eval] theorem hint_get_eq (s : InternerSnapshot U64 verified_interner.HintBucket hintKeyEq)
    (key : U64) :
    verified_interner.Interner.get U64.Insts.CoreHashHash core.cmp.EqU64 U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 (exposeInterner s) key =
      ok (historyLookup hintKeyEq s.entries key) := snapshot_get_eq hint_key_eq_spec _ _

/-- A missing logical hint has no binding in either ownership segment. -/
theorem missing_hint_segments (s : InternerSnapshot U64 verified_interner.HintBucket hintKeyEq)
    (key : U64) (h : historyLookup hintKeyEq s.entries key = none) :
    s.state.tail.contents.lookup key = none ∧ s.state.base.local.contents.lookup key = none := by
  have hm := (s.reads key).trans h
  unfold internerLookup at hm
  cases ht : s.state.tail.contents.lookup key <;>
    cases hb : s.state.base.local.contents.lookup key <;> simp_all [Option.or]

@[cbv_eval] theorem hint_local_fresh (s : InternerSnapshot U64 verified_interner.HintBucket hintKeyEq)
    (key : U64) :
    verified_interner.Interner.get_local U64.Insts.CoreHashHash core.cmp.EqU64 U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 (exposeInterner s) key =
      if _h : historyLookup hintKeyEq s.entries key = none then ok none
      else verified_interner.Interner.get_local U64.Insts.CoreHashHash core.cmp.EqU64 U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 (exposeInterner s) key := by
  split
  · rename_i h
    rw [verified_interner.Interner.get_local, Terms.map_get_lookup hint_key_eq_spec]
    exact congrArg Result.ok (missing_hint_segments s key h).1
  · rfl

@[cbv_eval] theorem hint_base_fresh (s : InternerSnapshot U64 verified_interner.HintBucket hintKeyEq)
    (key : U64) :
    verified_interner.Interner.get_base U64.Insts.CoreHashHash core.cmp.EqU64 U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 (exposeInterner s) key =
      if _h : historyLookup hintKeyEq s.entries key = none then ok none
      else verified_interner.Interner.get_base U64.Insts.CoreHashHash core.cmp.EqU64 U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 (exposeInterner s) key := by
  split
  · rename_i h
    simp only [verified_interner.Interner.get_base, lift, bind_ok, alloc.sync.Arc.deref,
      exposeInterner]
    rw [Terms.overlay_get_eq U64.Insts.CoreHashHash core.cmp.EqU64
      U64.Insts.Leap_kernelStorageStableHash hint_key_eq_spec]
    simp only [(missing_hint_segments s key h).2, s.size.1, Option.isNone, Bool.true_or, ↓reduceIte]
  · rfl

@[cbv_eval] theorem hint_for_insert_fresh (s : InternerSnapshot U64 verified_interner.HintBucket hintKeyEq)
    (key : U64) :
    verified_interner.Interner.get_for_insert U64.Insts.CoreHashHash core.cmp.EqU64 U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 (exposeInterner s) key =
      if _h : historyLookup hintKeyEq s.entries key = none then ok none
      else verified_interner.Interner.get_for_insert U64.Insts.CoreHashHash core.cmp.EqU64 U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 (exposeInterner s) key := by
  split
  · rename_i h
    rw [verified_interner.Interner.get_for_insert]
    split
    · rw [Terms.map_get_lookup hint_key_eq_spec]
      exact congrArg Result.ok (missing_hint_segments s key h).1
    · rw [snapshot_get_eq hint_key_eq_spec, h]
  · rfl

noncomputable section

@[cbv_eval] theorem hint_insert_eq (s : InternerSnapshot U64 verified_interner.HintBucket hintKeyEq)
    (key : U64) (value : verified_interner.HintBucket) :
    verified_interner.Interner.insert U64.Insts.CoreHashHash core.cmp.EqU64 U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 (exposeInterner s) key value =
      if h : s.entries.length + 1 ≤ 4294967295 then
        ok (exposeInterner (insertSnapshot s key value hintKeyEq_lawful (portable_bound h)))
      else verified_interner.Interner.insert U64.Insts.CoreHashHash core.cmp.EqU64 U64.Insts.Leap_kernelStorageStableHash core.clone.CloneU64 (exposeInterner s) key value := by
  split
  · exact snapshot_insert_eq hint_key_eq_spec hintKeyEq_lawful _ _ _ _
  · rfl

end

end Kernel.Proof.Native.FixedEval
