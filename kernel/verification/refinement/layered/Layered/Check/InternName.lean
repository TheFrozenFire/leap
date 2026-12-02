import Layered.Check.FreshEngine

/-!
# Interning Names

`Environment::intern_name` (`env.rs:450-493`) finds a structural key in the interning table or gives
it a fresh name: the key is appended to the key arena, its display text to the name arena, and the
text to the name map.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

deriving instance DecidableEq for env.NameKey

theorem nameKey_clone (k : env.NameKey) : env.NameKey.Insts.CoreCloneClone.clone k = ok k := by
  cases k <;> simp [env.NameKey.Insts.CoreCloneClone.clone, lift, alloc.sync.Arc.clone,
    core.clone.impls.CloneU32.clone]

theorem lawfulEq_nameKey : LawfulEq env.NameKey.Insts.CoreCmpEq := by
  intro a b
  cases a <;> cases b <;>
    simp [env.NameKey.Insts.CoreCmpPartialEqNameKey.eq, env.NameKey.read_discriminant, lift, alloc.sync.Arc.eq,
      core.cmp.impls.PartialEqU32.eq, Str.Insts.CoreCmpPartialEqStr.eq, num_bigint.biguint.BigUint.ext_iff] <;>
    split_ifs <;> simp_all

/-- The interned name of a structural key. -/
noncomputable def internGet (ev : env.Environment) (k : env.NameKey) : Result (Option U32) :=
  storage.Map.get env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
    env.NameKey.Insts.Leap_kernelStorageStableHash env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
    env.NameKey.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket env.NameKey) ev.name_intern k

/-- The display text of a name with prefix `pre` and last component text `a`, as
`Environment::intern_name` (`env.rs:450-493`) builds it. -/
noncomputable def joinDisplay (ev : env.Environment) (pre : U32) (a : alloc.sync.Arc Str) :
    Result (alloc.sync.Arc Str) :=
  if pre = 0#u32 then ok (alloc.sync.Arc.clone a)
  else do
    let i1 ← lift (UScalar.cast .Usize pre)
    let «prefix» ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev.names i1
    let s1 ← lift (alloc.sync.Arc.deref «prefix»)
    let i2 ← core.str.Str.len s1
    let i3 ← i2 + 1#usize
    let s2 ← lift (alloc.sync.Arc.deref a)
    let i4 ← core.str.Str.len s2
    let i5 ← i3 + i4
    let text ← alloc.string.String.with_capacity i5
    let s3 ← lift (alloc.sync.Arc.deref «prefix»)
    let text1 ← alloc.string.String.push_str text s3
    let text2 ← alloc.string.String.push text1 '.'
    let s4 ← lift (alloc.sync.Arc.deref a)
    let text3 ← alloc.string.String.push_str text2 s4
    core.convert.IntoFrom.into alloc.sync.ArcStr.Insts.CoreConvertFromString text3

/-- The display text `Environment::intern_name` gives a non-root structural key. -/
noncomputable def keyDisplay (ev : env.Environment) : env.NameKey → Result (Option (alloc.sync.Arc Str))
  | .Root => ok none
  | .Str pre part => do
    let s1 ← lift (alloc.sync.Arc.deref part)
    let b ← env.needs_escape s1
    let a ←
      if b then do
        let text ← alloc.string.String.new
        let text1 ← alloc.string.String.push_str text (toStr "«")
        let s2 ← lift (alloc.sync.Arc.deref part)
        let text2 ← alloc.string.String.push_str text1 s2
        let text3 ← alloc.string.String.push_str text2 (toStr "»")
        alloc.sync.ArcStr.Insts.CoreConvertFromString.from text3
      else ok (alloc.sync.Arc.clone part)
    let d ← joinDisplay ev pre a
    ok (some d)
  | .Num pre i1 => do
    let text ← alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "#")
    let text1 ← env.push_big_decimal text i1
    let a ← alloc.sync.ArcStr.Insts.CoreConvertFromString.from text1
    let d ← joinDisplay ev pre a
    ok (some d)

/-- The name tables of an environment, as `Environment::new` and `Environment::intern_name`
(`env.rs:308-315, 450-493`) keep them: the name and key arenas are well formed and parallel with the
root at `0`; every name the name map answers for a text has that text; the interning table and the key
arena are inverse; and each non-root name's text is its key's display text. -/
def NameTablesOK (ev : env.Environment) : Prop :=
  InMemoryArenaWF ev.names ∧ InMemoryArenaWF ev.name_keys ∧ arenaLen ev.names = arenaLen ev.name_keys ∧
    arenaCell ev.name_keys 0 = some .Root ∧ arenaCell ev.names 0 = some (toStr "") ∧
    (∀ q n, nameGet ev q = ok (some n) → arenaCell ev.names n.val = some q) ∧
    (∀ k n, internGet ev k = ok (some n) → arenaCell ev.name_keys n.val = some k) ∧
    (∀ (i : Nat) k, arenaCell ev.name_keys i = some k → ∃ n : U32, n.val = i ∧ internGet ev k = ok (some n)) ∧
    (∀ (i : Nat) k, 0 < i → arenaCell ev.name_keys i = some k →
      ∃ d, keyDisplay ev k = ok (some d) ∧ arenaCell ev.names i = some d)

theorem joinDisplay_congr {ev ev' : env.Environment} (hn : ev'.names = ev.names) (pre : U32)
    (a : alloc.sync.Arc Str) : joinDisplay ev' pre a = joinDisplay ev pre a := by
  unfold joinDisplay; rw [hn]

theorem keyDisplay_congr {ev ev' : env.Environment} (hn : ev'.names = ev.names) (k : env.NameKey) :
    keyDisplay ev' k = keyDisplay ev k := by
  cases k <;> simp only [keyDisplay, joinDisplay_congr hn]

/-- Name tables are read off the names, the name map, the name keys and the interning table. -/
theorem NameTablesOK.congr_get {ev ev' : env.Environment} (h : NameTablesOK ev) (hn : ev'.names = ev.names)
    (hm : ev'.name_map = ev.name_map) (hk : ev'.name_keys = ev.name_keys)
    (hig : ∀ k, internGet ev' k = internGet ev k) : NameTablesOK ev' := by
  have hg : ∀ q, nameGet ev' q = nameGet ev q := fun q => by unfold nameGet; rw [hm]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨by rw [hn]; exact h1, by rw [hk]; exact h2, by rw [hn, hk]; exact h3, by rw [hk]; exact h4,
    by rw [hn]; exact h5, fun q n hq => ?_, fun k n hq => ?_, fun i k hc => ?_, fun i k hi0 hc => ?_⟩
  · rw [hn]; exact h6 q n (hg q ▸ hq)
  · rw [hk]; exact h7 k n (hig k ▸ hq)
  · rw [hk] at hc; obtain ⟨n, hnv, hq⟩ := h8 i k hc; exact ⟨n, hnv, by rw [hig]; exact hq⟩
  · rw [hk] at hc; obtain ⟨d, hd, hcd⟩ := h9 i k hi0 hc
    exact ⟨d, by rw [keyDisplay_congr hn]; exact hd, by rw [hn]; exact hcd⟩

theorem NameTablesOK.congr {ev ev' : env.Environment} (h : NameTablesOK ev) (hn : ev'.names = ev.names)
    (hm : ev'.name_map = ev.name_map) (hk : ev'.name_keys = ev.name_keys)
    (hi : ev'.name_intern = ev.name_intern) : NameTablesOK ev' :=
  h.congr_get hn hm hk fun k => by unfold internGet; rw [hi]

end Layered.Check
