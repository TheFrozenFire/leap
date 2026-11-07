import Proof.Native.FixedMaps

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native.FixedEval

noncomputable section
open Classical

set_option maxHeartbeats 1000000

abbrev InternerMap (K V : Type) :=
  std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global

/-- The common size bound covers either ownership branch of an interner
insertion. It makes no assumption about the Arc's strong or weak counts. -/
def InternerBound (m : verified_interner.Interner K V) (n : Nat) : Prop :=
  m.base.contents.entries.length + m.tail.contents.entries.length ≤ n

private theorem base_bound {m : verified_interner.Interner K V} {n : Nat}
    (h : InternerBound m n) (hn : n + 1 ≤ Usize.max) :
    m.base.contents.entries.length + 1 ≤ Usize.max := by
  unfold InternerBound at h
  omega

private theorem tail_bound {m : verified_interner.Interner K V} {n : Nat}
    (h : InternerBound m n) (hn : n + 1 ≤ Usize.max) :
    m.tail.contents.entries.length + 1 ≤ Usize.max := by
  unfold InternerBound at h
  omega

/-- The generated interner's exact insertion result. The allocation and Arc
ownership choices remain those of the collection model. -/
@[cbv_opaque] def insertInterner (m : verified_interner.Interner K V) (key : K) (value : V)
    (n : Nat) (hb : InternerBound m n) (hn : n + 1 ≤ Usize.max) :
    verified_interner.Interner K V :=
  if m.private then {m with tail := putMap m.tail key value (tail_bound hb hn)}
  else if m.tail.contents.entries.isEmpty then
    if (Model.arcGetMut alloc.alloc.Global m.base).val.1.isSome then
      {m with base := putMap m.base key value (base_bound hb hn)}
    else {m with tail := putMap m.tail key value (tail_bound hb hn)}
  else {m with tail := putMap m.tail key value (tail_bound hb hn)}

/-- Checked insertion succeeds under the finite bound for every admitted Arc
ownership outcome, without choosing a canonical representation. -/
theorem interner_insert_eq {K V : Type} {eqK : core.cmp.Eq K} {hashK : core.hash.Hash K}
    (heq : Model.EqSpec eqK) (m : verified_interner.Interner K V) (key : K) (value : V)
    (n : Nat) (hb : InternerBound m n) (hn : n + 1 ≤ Usize.max) :
    verified_interner.Interner.insert hashK eqK m key value =
      ok (insertInterner m key value n hb hn) := by
  unfold verified_interner.Interner.insert insertInterner
  split
  · rw [map_insert_eq heq _ _ _ (tail_bound hb hn)]
    simp only [bind_ok]
    rfl
  · simp only [std.collections.hash.map.HashMap.is_empty, bind_ok]
    split
    · simp only [alloc.sync.Arc.get_mut, bind_ok]
      dsimp! only
      have hs := (Model.arcGetMut alloc.alloc.Global m.base).property
      rcases hs with ⟨hback, hnone | ⟨hsome, hreplace⟩⟩
      · simp only [hnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rw [map_insert_eq heq _ _ _ (tail_bound hb hn)]
        simp only [bind_ok, hback]
        rfl
      · simp only [hsome, Option.isSome_some, ↓reduceIte]
        rw [map_insert_eq heq _ _ _ (base_bound hb hn)]
        simp only [bind_ok, hreplace]
        dsimp! only
    · rw [map_insert_eq heq _ _ _ (tail_bound hb hn)]
      simp only [bind_ok]
      rfl

theorem insertInterner_bound {K V : Type} (m : verified_interner.Interner K V)
    (key : K) (value : V) (n : Nat) (hb : InternerBound m n) (hn : n + 1 ≤ Usize.max) :
    InternerBound (insertInterner m key value n hb hn) (n + 1) := by
  unfold insertInterner
  unfold InternerBound at hb
  split
  · have h := Model.FiniteMap.put_length_le m.tail.contents key value
    dsimp only [InternerBound, putMap, updated]
    omega
  · split
    · split
      · have h := Model.FiniteMap.put_length_le m.base.contents key value
        dsimp only [InternerBound, putMap, updated]
        omega
      · have h := Model.FiniteMap.put_length_le m.tail.contents key value
        dsimp only [InternerBound, putMap, updated]
        omega
    · have h := Model.FiniteMap.put_length_le m.tail.contents key value
      dsimp only [InternerBound, putMap, updated]
      omega

/-- Logical lookup combines the two ownership segments, with the tail taking
precedence. This view is independent of the Arc mutability result. -/
def internerLookup (m : verified_interner.Interner K V) (key : K) : Option V :=
  (m.tail.contents.lookup key).or (m.base.contents.lookup key)

theorem interner_get_eq {K V : Type} {eqK : core.cmp.Eq K} {hashK : core.hash.Hash K}
    (heq : Model.EqSpec eqK) (m : verified_interner.Interner K V) (key : K) :
    verified_interner.Interner.get hashK eqK m key = ok (internerLookup m key) := by
  unfold verified_interner.Interner.get internerLookup
  rw [Terms.map_get_lookup heq]
  simp only [bind_ok]
  cases h : m.tail.contents.lookup key with
  | none =>
    simp only [h, lift, bind_ok]
    exact Terms.map_get_lookup heq m.base key
  | some value => simp only [h, Option.or]

theorem insertInterner_lookup {K V : Type} (m : verified_interner.Interner K V)
    (key : K) (value : V) (n : Nat) (hb : InternerBound m n) (hn : n + 1 ≤ Usize.max)
    (query : K) :
    internerLookup (insertInterner m key value n hb hn) query =
      if query = key then some value else internerLookup m query := by
  classical
  unfold insertInterner
  split
  · by_cases hq : query = key <;>
      simp [internerLookup, putMap, updated, hq, Model.FiniteMap.lookup_put_other]
  · split
    · rename_i hempty
      have he : m.tail.contents.entries = [] := List.isEmpty_iff.mp hempty
      have hl : m.tail.contents.lookup query = none := by
        simp [Model.FiniteMap.lookup, he]
      have hlkey : m.tail.contents.lookup key = none := by
        simp [Model.FiniteMap.lookup, he]
      split <;> by_cases hq : query = key <;>
        simp [internerLookup, putMap, updated, hq, hl, hlkey, Model.FiniteMap.lookup_put_other]
    · by_cases hq : query = key <;>
        simp [internerLookup, putMap, updated, hq, Model.FiniteMap.lookup_put_other]

end

end Kernel.Proof.Native.FixedEval
