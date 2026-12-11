import Layered.Terms.MetaCell

/-!
# Term Hint-Chain Invariant (`scope_backend::TermHints`)

Defines `HintMapsOK` and `HintChainsOK` for the mutable hint interners (`heads`, `previous`) of
`scope_backend::Storage`. `HintChainsOK` records:
- both interners' base maps are unflat (`flat = none`) and unjournaled (`undo = none`);
- `heads` and `previous` form disjoint strictly descending chains of in-bounds node handles
  (`< termLen s`) whose tags match `Storage::fingerprint_packed`, every `previous` key is reachable
  from a head or another `previous` entry, and every handle is in `[min_id, U32.max)`;
- on forked stores (`base_len > 0`), both interners and `TermHints` are `private` and their base
  maps satisfy the same chain invariant below `base_len` (for `Storage::rewind`'s `clear_local`
  fast path).

Proves preservation across `TermHints::default`, `TermHints::insert`, `TermHints::clear_all_if_above`,
`TermHints::pop`, `Storage::rewind_loop`, `Interner::{freeze, fork_leased, retire, clear_local}`,
and `Interner::entries` (`headsListed`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Models

namespace Layered.Terms

/-! ### 1. Pure `HashMap` and `Interner U32 U32` lookup/update lemmas -/

/-- A hint-chain read: `Interner::get` on one of the term hints' interners. -/
noncomputable abbrev hintGet (m : verified_interner.Interner U32 U32) (k : U32) :
    Result (Option U32) :=
  verified_interner.Interner.get U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
    PairU32U32.Insts.Leap_kernelStoragePageRecord m k

/-- Pure lookup in a `flat = none` `verified_interner.Interner U32 U32`. -/
def internerLookup (m : verified_interner.Interner U32 U32) (k : U32) : Option U32 :=
  match m.tail.contents.lookup k with
  | some v => some v
  | none => m.base.local.contents.lookup k

private theorem eqSpec_u32 :
    ∀ x y : U32, core.cmp.EqU32.PartialEqInst.eq x y = Result.ok (decide (x = y)) := by
  intro x y; simp [core.cmp.EqU32, core.cmp.PartialEqU32]

private theorem hm_get_u32
    {m : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (k : U32) :
    std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 m k =
      ok (m.contents.lookup k) := by
  unfold std.collections.hash.map.HashMap.get
  rw [KernelModel.search_spec _ _ id ⟨fun _ => rfl, eqSpec_u32⟩]
  simp only [bind_ok, KernelModel.FiniteMap.lookup, id]
  cases m.contents.entries.find? (fun p => decide (p.1 = k)) <;> rfl

private theorem hm_contains_u32
    {m : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (k : U32) :
    std.collections.hash.map.HashMap.contains_key core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 m k =
      ok (m.contents.lookup k).isSome := by
  unfold std.collections.hash.map.HashMap.contains_key
  rw [KernelModel.search_spec _ _ id ⟨fun _ => rfl, eqSpec_u32⟩]
  simp only [bind_ok, KernelModel.FiniteMap.lookup, id]
  cases m.contents.entries.find? (fun p => decide (p.1 = k)) <;> rfl

private theorem hm_insert_u32
    {m m' : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k v : U32} {old : Option U32}
    (h : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k v = ok (old, m')) :
    m'.contents = m.contents.put k v := by
  unfold std.collections.hash.map.HashMap.insert at h
  rw [KernelModel.search_identity _ eqSpec_u32] at h
  simp only [bind_ok] at h
  obtain ⟨m2, hm2, h⟩ := bind_eq_ok h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold KernelModel.withContents at hm2
  split at hm2
  · split at hm2
    · cases Result.ok_injective hm2; rfl
    · simp at hm2
  · rename_i p hp
    have hpk : p.1 = k := by simpa using List.find?_some hp
    split at hm2
    · cases Result.ok_injective hm2; simp only [hpk]
    · simp at hm2

private theorem hm_remove_u32
    {m m' : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : U32} {old : Option U32}
    (h : std.collections.hash.map.HashMap.remove core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 m k = ok (old, m')) :
    (∀ x, m'.contents.lookup x = if x = k then none else m.contents.lookup x) ∧
    old = m.contents.lookup k := by
  unfold std.collections.hash.map.HashMap.remove at h
  rw [KernelModel.search_spec _ _ id ⟨fun _ => rfl, eqSpec_u32⟩] at h
  simp only [bind_ok, id] at h
  split at h
  · rename_i hnone
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨fun x => ?_, by simp [KernelModel.FiniteMap.lookup, hnone]⟩
    by_cases hxk : x = k
    · subst hxk; simp [KernelModel.FiniteMap.lookup, hnone]
    · simp [hxk]
  · rename_i k' v' hfound
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hk' : k' = k := by simpa using List.find?_some hfound
    subst hk'
    refine ⟨fun x => ?_, by simp [KernelModel.FiniteMap.lookup, hfound]⟩
    by_cases hxk : x = k
    · subst hxk
      exact KernelModel.FiniteMap.lookup_erase_same m.contents x
    · simp only [hxk, ↓reduceIte]
      exact KernelModel.FiniteMap.lookup_erase_ne m.contents hxk

private theorem arc_exclusive_mut_spec {T : Type} {a : alloc.sync.Arc T} {v : T}
    {back : T → alloc.sync.Arc T}
    (h : verified_exclusive.arc_exclusive_mut a = ok (v, back)) :
    v = a ∧ ∀ x, back x = x := by
  unfold verified_exclusive.arc_exclusive_mut at h
  obtain ⟨⟨o, gmBack⟩, hgm, h⟩ := bind_eq_ok h
  rcases alloc.sync.Arc.get_mut.law _ a o gmBack hgm with ⟨rfl, _⟩ | ⟨rfl, hback⟩
  · obtain ⟨_, hexp, _⟩ := bind_eq_ok h
    simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
  · obtain ⟨⟨t0, expBack⟩, hexp, h⟩ := bind_eq_ok h
    simp only [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hexp)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, fun x => hback x⟩

private theorem map_get_unflat {m : storage.Map U32 U32} (hflat : m.flat = none) (k : U32) :
    storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket U32) PairU32U32.Insts.Leap_kernelStoragePageRecord m k =
      ok (m.local.contents.lookup k) := by
  unfold storage.Map.get
  rw [hm_get_u32 k, bind_ok]
  cases m.local.contents.lookup k with
  | none => simp [hflat, core.option.Option.is_none]
  | some v => rfl

private theorem map_insert_unflat {m m' : storage.Map U32 U32} {k v : U32}
    (hflat : m.flat = none) (hundo : m.undo = none)
    (h : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      core.clone.CloneU32 PairU32U32.Insts.Leap_kernelStoragePageRecord m k v = ok m') :
    m'.flat = none ∧ m'.undo = none ∧
    ∀ x, m'.local.contents.lookup x = if x = k then some v else m.local.contents.lookup x := by
  unfold storage.Map.insert at h
  simp only [hflat, hundo, core.option.Option.is_none, ↓reduceIte] at h
  obtain ⟨⟨old, hm⟩, hins, h⟩ := bind_eq_ok h
  simp only [bind_ok] at h
  cases Result.ok_injective h
  have hc := hm_insert_u32 hins
  refine ⟨hflat, hundo, fun x => ?_⟩
  rw [hc]
  by_cases hxk : x = k
  · subst hxk; simp [KernelModel.FiniteMap.lookup_put_same]
  · simp [hxk, KernelModel.FiniteMap.lookup_put_ne _ hxk]

private theorem map_remove_unflat {m m' : storage.Map U32 U32} {k : U32} {b : Bool}
    (hflat : m.flat = none) (hundo : m.undo = none)
    (h : storage.Map.remove U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      core.clone.CloneU32 PairU32U32.Insts.Leap_kernelStoragePageRecord m k = ok (b, m')) :
    m'.flat = none ∧ m'.undo = none ∧
    ∀ x, m'.local.contents.lookup x = if x = k then none else m.local.contents.lookup x := by
  unfold storage.Map.remove at h
  simp only [hflat, hundo, core.option.Option.is_none, ↓reduceIte] at h
  obtain ⟨⟨old, hm⟩, hrem, h⟩ := bind_eq_ok h
  simp only [bind_ok] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨hflat, hundo, (hm_remove_u32 hrem).1⟩

theorem interner_default_spec {m : verified_interner.Interner U32 U32}
    (h : verified_interner.Interner.Insts.CoreDefaultDefault.default U32 U32 = ok m) :
    m.base.flat = none ∧ m.base.undo = none ∧ m.private = false ∧
    m.base.local.contents.entries = [] ∧ m.tail.contents.entries = [] ∧
    ∀ k, internerLookup m k = none := by
  unfold verified_interner.Interner.Insts.CoreDefaultDefault.default at h
  obtain ⟨base, hbase, h⟩ := bind_eq_ok h
  obtain ⟨tail, htail, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold storage.Map.Insts.CoreDefaultDefault.default at hbase
  obtain ⟨loc, hloc, hbase⟩ := bind_eq_ok hbase
  obtain ⟨_, -, hbase⟩ := bind_eq_ok hbase
  cases Result.ok_injective hbase
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hloc htail
  obtain ⟨_, -, hloc⟩ := bind_eq_ok hloc
  cases Result.ok_injective hloc
  obtain ⟨_, -, htail⟩ := bind_eq_ok htail
  cases Result.ok_injective htail
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun k => ?_⟩
  simp [internerLookup, alloc.sync.Arc.new, KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.empty]

theorem interner_get_eq {m : verified_interner.Interner U32 U32} (hflat : m.base.flat = none) (k : U32) :
    hintGet m k = ok (internerLookup m k) := by
  unfold hintGet verified_interner.Interner.get internerLookup
  rw [hm_get_u32 k, bind_ok]
  cases m.tail.contents.lookup k with
  | none => simp only [lift, alloc.sync.Arc.deref, bind_ok]; exact map_get_unflat hflat k
  | some v => rfl

theorem interner_insert_spec {m m' : verified_interner.Interner U32 U32} {k v : U32}
    (hflat : m.base.flat = none) (hundo : m.base.undo = none)
    (h : verified_interner.Interner.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord m k v = ok m') :
    m'.base.flat = none ∧ m'.base.undo = none ∧ m'.private = m.private ∧
    (∀ x, internerLookup m' x = if x = k then some v else internerLookup m x) ∧
    (m.private = true → m'.base = m.base) := by
  unfold verified_interner.Interner.insert at h
  by_cases hpriv : m.private = true
  · simp only [hpriv, ↓reduceIte] at h
    obtain ⟨⟨_, hm⟩, hins, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hc := hm_insert_u32 hins
    refine ⟨hflat, hundo, rfl, fun x => ?_, fun _ => rfl⟩
    unfold internerLookup; simp only [hc]
    by_cases hxk : x = k
    · subst hxk; simp [KernelModel.FiniteMap.lookup_put_same]
    · simp [hxk, KernelModel.FiniteMap.lookup_put_ne _ hxk]
  · have hpf : m.private = false := Bool.eq_false_iff.mpr hpriv
    simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    unfold std.collections.hash.map.HashMap.is_empty at hb
    cases Result.ok_injective hb
    by_cases hemp : m.tail.contents.entries.isEmpty = true
    · simp only [hemp, ↓reduceIte] at h
      have hnil : m.tail.contents.entries = [] := List.isEmpty_iff.mp hemp
      by_cases hle : m.leases > 0#usize
      · simp only [hle, ↓reduceIte] at h
        obtain ⟨⟨_, hm⟩, hins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have hc := hm_insert_u32 hins
        refine ⟨hflat, hundo, rfl, fun x => ?_, fun hp => by simp [hpf] at hp⟩
        unfold internerLookup; simp only [hc]
        by_cases hxk : x = k
        · subst hxk; simp [KernelModel.FiniteMap.lookup_put_same]
        · simp [hxk, KernelModel.FiniteMap.lookup_put_ne _ hxk]
      · simp only [hle, ↓reduceIte] at h
        obtain ⟨⟨b0, back⟩, hex, h⟩ := bind_eq_ok h
        obtain ⟨rfl, hback⟩ := arc_exclusive_mut_spec hex
        obtain ⟨b1, hins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨hf1, hu1, hlu1⟩ := map_insert_unflat hflat hundo hins
        refine ⟨by rw [hback]; exact hf1, by rw [hback]; exact hu1, rfl, fun x => ?_,
          fun hp => by simp [hpf] at hp⟩
        unfold internerLookup
        simp only [hback, KernelModel.FiniteMap.lookup, hnil, List.find?_nil, Option.map_none]
        exact hlu1 x
    · simp only [hemp, ↓reduceIte] at h
      obtain ⟨⟨_, hm⟩, hins, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hc := hm_insert_u32 hins
      refine ⟨hflat, hundo, rfl, fun x => ?_, fun hp => by simp [hpf] at hp⟩
      unfold internerLookup; simp only [hc]
      by_cases hxk : x = k
      · subst hxk; simp [KernelModel.FiniteMap.lookup_put_same]
      · simp [hxk, KernelModel.FiniteMap.lookup_put_ne _ hxk]

theorem interner_remove_exact_spec {m m' : verified_interner.Interner U32 U32} {k : U32}
    (hflat : m.base.flat = none) (hundo : m.base.undo = none)
    (h : verified_interner.Interner.remove_exact U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord m k = ok (true, m')) :
    m'.base.flat = none ∧ m'.base.undo = none ∧ m'.private = m.private ∧
    (∀ x, internerLookup m' x = if x = k then none else internerLookup m x) ∧
    (m.private = true → m'.base = m.base) := by
  unfold verified_interner.Interner.remove_exact at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  by_cases hown : m.private = false ∧ m.leases = 0#usize
  · obtain ⟨hpf, hl0⟩ := hown
    simp only [hpf, Bool.false_eq_true, ↓reduceIte, hl0] at hs
    obtain ⟨⟨_, hm⟩, hrem, hs⟩ := bind_eq_ok hs
    obtain ⟨⟨b0, back⟩, hex, hs⟩ := bind_eq_ok hs
    obtain ⟨rfl, hback⟩ := arc_exclusive_mut_spec hex
    obtain ⟨⟨_, b1⟩, hmb, hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hf1, hu1, hluB⟩ := map_remove_unflat hflat hundo hmb
    have hluT := (hm_remove_u32 hrem).1
    refine ⟨by rw [hback]; exact hf1, by rw [hback]; exact hu1, rfl, fun x => ?_,
      fun hp => by simp [hpf] at hp⟩
    unfold internerLookup
    simp only [hback, hluT x, hluB x]
    by_cases hxk : x = k
    · subst hxk; simp
    · simp [hxk]
  · have hsl : s = Sum.inl () := by
      by_cases hp : m.private = true
      · simp only [hp, ↓reduceIte] at hs; exact (Result.ok_injective hs).symm
      · have hpf : m.private = false := Bool.eq_false_iff.mpr hp
        have hlne : ¬ m.leases = 0#usize := fun h0 => hown ⟨hpf, h0⟩
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, hlne] at hs
        exact (Result.ok_injective hs).symm
    subst hsl
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
    rw [map_get_unflat hflat k, bind_ok] at h
    cases hbk : m.base.local.contents.lookup k with
    | some v =>
      simp only [hbk, core.option.Option.is_some, ↓reduceIte] at h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | none =>
      simp only [hbk, core.option.Option.is_some, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨old, hm⟩, hrem, h⟩ := bind_eq_ok h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hluT := (hm_remove_u32 hrem).1
      refine ⟨hflat, hundo, rfl, fun x => ?_, fun _ => rfl⟩
      unfold internerLookup
      simp only [hluT x]
      by_cases hxk : x = k
      · subst hxk; simp [hbk]
      · simp [hxk]

theorem interner_clear_local_spec {m m' : verified_interner.Interner U32 U32}
    (h : verified_interner.Interner.clear_local U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 m = ok m') :
    m'.base = m.base ∧ m'.private = m.private ∧ m'.tail.contents.entries = [] ∧
    ∀ x, internerLookup m' x = m.base.local.contents.lookup x := by
  unfold verified_interner.Interner.clear_local at h
  obtain ⟨cap, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨hm, hcl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold std.collections.hash.map.HashMap.clear at hcl
    cases Result.ok_injective hcl
    refine ⟨rfl, rfl, rfl, fun x => ?_⟩
    simp [internerLookup, KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.empty]
  · obtain ⟨hm, hdef, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hdef
    obtain ⟨_, _, hdef⟩ := bind_eq_ok hdef
    cases Result.ok_injective hdef
    refine ⟨rfl, rfl, rfl, fun x => ?_⟩
    simp [internerLookup, KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.empty]

private theorem freeze_loop_spec
    (hm : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (b : Bool) (i : Usize) :
    ∀ (base : storage.Map U32 U32) (remaining : Usize) (entries : std.collections.hash.map.Iter U32 U32)
      (base' : storage.Map U32 U32),
      base.flat = none → base.undo = none →
      remaining.val = entries.remaining.length →
      (entries.remaining.map Prod.fst).Nodup →
      verified_interner.Interner.freeze_loop U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash core.marker.CopyU32 core.clone.CloneU32
        PairU32U32.Insts.Leap_kernelStoragePageRecord hm b i base remaining entries = ok base' →
      base'.flat = none ∧ base'.undo = none ∧
      ∀ x, base'.local.contents.lookup x =
        match entries.remaining.find? (fun p => decide (p.1 = x)) with
        | some p => some p.2
        | none => base.local.contents.lookup x := by
  partial_induct verified_interner.Interner.freeze_loop
  intro loop ih base remaining entries base' hflat hundo hrem hnd h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  by_cases hpos : remaining > 0#usize
  · simp only [hpos, ↓reduceIte] at hs
    obtain ⟨⟨o, entries1⟩, hnext, hs⟩ := bind_eq_ok hs
    unfold std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next at hnext
    cases hlist : entries.remaining with
    | nil =>
      have : remaining.val = 0 := by rw [hrem, hlist]; rfl
      have : remaining.val > 0 := hpos
      omega
    | cons p rest =>
      rw [hlist] at hnext
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
      obtain ⟨k, v⟩ := p
      simp only [core.clone.CloneU32, bind_ok] at hs
      obtain ⟨base1, hins, hs⟩ := bind_eq_ok hs
      obtain ⟨rem1, hsub, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      obtain ⟨hf1, hu1, hlu1⟩ := map_insert_unflat hflat hundo hins
      have hrem1 : rem1.val = rest.length := by
        have hgt : remaining.val > 0 := hpos
        have hsubv : rem1.val = remaining.val - 1 := by
          have := Result.ok_injective hsub
          subst this
          exact Leap.Refinement.Models.uscalar_wrapping_sub_val remaining 1#usize (by omega)
        rw [hlist] at hrem; simp at hrem; omega
      have hndCons : k ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by
        rw [hlist] at hnd; exact List.nodup_cons.mp hnd
      obtain ⟨hf', hu', hlu'⟩ := ih base1 rem1 ⟨rest⟩ base' hf1 hu1 hrem1 hndCons.2 h
      refine ⟨hf', hu', fun x => ?_⟩
      rw [hlu' x, hlu1 x]
      simp only [List.find?_cons]
      by_cases hkx : k = x
      · subst hkx
        have hnone : rest.find? (fun p => decide (p.1 = k)) = none := by
          cases hf : rest.find? (fun p => decide (p.1 = k)) with
          | none => rfl
          | some q =>
            have hqmem := List.mem_of_find?_eq_some hf
            have hqk : q.1 = k := by simpa using List.find?_some hf
            exact absurd (hqk ▸ List.mem_map_of_mem hqmem) hndCons.1
        simp [hnone]
      · have hne : (decide (k = x)) = false := by simp [hkx]
        have hne' : x ≠ k := Ne.symm hkx
        simp [hne, hne']
  · simp only [hpos, ↓reduceIte] at hs
    cases Result.ok_injective hs
    cases Result.ok_injective h
    have hnil : entries.remaining = [] := by
      have : remaining.val = 0 := by
        have hle : ¬ 0 < remaining.val := hpos
        omega
      exact List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨hflat, hundo, fun x => by simp [hnil]⟩

theorem interner_freeze_spec {m m' : verified_interner.Interner U32 U32}
    (hflat : m.base.flat = none) (hundo : m.base.undo = none)
    (h : verified_interner.Interner.freeze U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.marker.CopyU32 core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord m = ok (true, m')) :
    m'.base.flat = none ∧ m'.base.undo = none ∧ m'.private = m.private ∧
    m'.tail.contents.entries = [] ∧
    (∀ x, internerLookup m' x = internerLookup m x) ∧
    (m.private = true → m' = m) := by
  unfold verified_interner.Interner.freeze at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  unfold std.collections.hash.map.HashMap.is_empty at hb
  cases Result.ok_injective hb
  by_cases hemp : m.tail.contents.entries.isEmpty = true
  · simp only [hemp, ↓reduceIte] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hflat, hundo, rfl, List.isEmpty_iff.mp hemp, fun _ => rfl, fun _ => rfl⟩
  · simp only [hemp, ↓reduceIte] at h
    by_cases hpriv : m.private = true
    · simp only [hpriv, ↓reduceIte] at h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    · have hpf : m.private = false := Bool.eq_false_iff.mpr hpriv
      simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hle : m.leases > 0#usize
      · simp only [hle, ↓reduceIte] at h
        cases (Prod.mk.inj (Result.ok_injective h)).1
      · simp only [hle, ↓reduceIte] at h
        obtain ⟨⟨b0, back⟩, hex, h⟩ := bind_eq_ok h
        obtain ⟨rfl, hback⟩ := arc_exclusive_mut_spec hex
        obtain ⟨rem, hrem, h⟩ := bind_eq_ok h
        obtain ⟨entries, hent, h⟩ := bind_eq_ok h
        obtain ⟨base1, hloop, h⟩ := bind_eq_ok h
        obtain ⟨hm, hdef, h⟩ := bind_eq_ok h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        unfold std.collections.hash.map.HashMap.len at hrem
        have hremv : rem.val = m.tail.contents.entries.length := by
          split at hrem
          · cases Result.ok_injective hrem; simp [UScalar.ofNat]
            have : m.tail.contents.entries.length ≤ Usize.max := by assumption
            exact Nat.mod_eq_of_lt (by omega)
          · simp at hrem
        unfold std.collections.hash.map.HashMap.iter at hent
        cases Result.ok_injective hent
        have hperm := KernelModel.mapOrder_perm m.tail
        have hremLen : rem.val = (KernelModel.mapOrder m.tail).length := by
          rw [hremv, hperm.length_eq]
        have hnd : ((KernelModel.mapOrder m.tail).map Prod.fst).Nodup :=
          (hperm.map Prod.fst).nodup_iff.mpr m.tail.contents.unique
        obtain ⟨hf1, hu1, hlu1⟩ := freeze_loop_spec m.tail false m.leases m.base rem ⟨KernelModel.mapOrder m.tail⟩
          base1 hflat hundo hremLen hnd hloop
        unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hdef
        obtain ⟨_, _, hdef⟩ := bind_eq_ok hdef
        cases Result.ok_injective hdef
        refine ⟨by rw [hback]; exact hf1, by rw [hback]; exact hu1, rfl, rfl, fun x => ?_,
          fun hp => by simp [hpf] at hp⟩
        unfold internerLookup
        simp only [hback, KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.empty, List.find?_nil, Option.map_none]
        rw [hlu1 x]
        cases hf1' : (KernelModel.mapOrder m.tail).find? (fun p => decide (p.1 = x)) with
        | none =>
          have hnone2 : m.tail.contents.entries.find? (fun p => decide (p.1 = x)) = none := by
            cases hf2 : m.tail.contents.entries.find? (fun p => decide (p.1 = x)) with
            | none => rfl
            | some q =>
              have hqmem : q ∈ KernelModel.mapOrder m.tail := hperm.symm.subset (List.mem_of_find?_eq_some hf2)
              have hqx : decide (q.1 = x) = true := List.find?_some hf2
              have := List.find?_eq_none.mp hf1' q hqmem
              simp [hqx] at this
          simp [hnone2]
        | some p =>
          have hpmem : p ∈ m.tail.contents.entries := hperm.subset (List.mem_of_find?_eq_some hf1')
          have hpx : p.1 = x := by simpa using List.find?_some hf1'
          have hfound2 : m.tail.contents.entries.find? (fun q => decide (q.1 = x)) = some p := by
            cases hf2 : m.tail.contents.entries.find? (fun q => decide (q.1 = x)) with
            | none =>
              have := List.find?_eq_none.mp hf2 p hpmem
              simp [hpx] at this
            | some q =>
              have hqmem := List.mem_of_find?_eq_some hf2
              have hqx : q.1 = x := by simpa using List.find?_some hf2
              have hqp : q = p := KernelModel.FiniteMap.entries_key_unique m.tail.contents hqmem hpmem (by rw [hqx, hpx])
              rw [hqp]
          simp [hfound2]

private theorem entries_cloned_loop1_val :
    ∀ (iter : std.collections.hash.map.Iter U32 U32) (acc out : alloc.vec.Vec (U32 × U32)),
      storage.producer.Map.entries_cloned_loop1 core.clone.CloneU32 core.clone.CloneU32 iter acc = ok out →
      out.val = acc.val ++ iter.remaining := by
  partial_induct storage.producer.Map.entries_cloned_loop1
  intro loop ih iter acc out h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next at hnext
  cases hrem : iter.remaining with
  | nil =>
    rw [hrem] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    simp
  | cons p rest =>
    rw [hrem] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    simp only [core.clone.CloneU32, bind_ok] at h
    obtain ⟨acc1, hpush, h⟩ := bind_eq_ok h
    have hacc1 : acc1.val = acc.val ++ [p] := by
      unfold alloc.vec.Vec.push at hpush
      split at hpush
      · cases Result.ok_injective hpush; rfl
      · simp at hpush
    rw [ih ⟨rest⟩ acc1 out h, hacc1, List.append_assoc]
    rfl

private theorem interner_entries_loop0_val (m : verified_interner.Interner U32 U32) :
    ∀ (iter : alloc.vec.into_iter.IntoIter (U32 × U32)) (acc out : alloc.vec.Vec (U32 × U32)),
      verified_interner.Interner.entries_loop0 U32.Insts.CoreHashHash core.cmp.EqU32 iter m acc = ok out →
      out.val = acc.val ++ iter.remaining.filter (fun p => !(m.tail.contents.lookup p.1).isSome) := by
  partial_induct verified_interner.Interner.entries_loop0
  intro loop ih iter acc out h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold alloc.vec.into_iter.IteratorIntoIter.next at hnext
  cases hrem : iter.remaining with
  | nil =>
    rw [hrem] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    simp
  | cons p rest =>
    rw [hrem] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    rw [hm_contains_u32 p.1, bind_ok] at h
    obtain ⟨acc1, hstep, h⟩ := bind_eq_ok h
    rw [ih ⟨rest⟩ acc1 out h]
    cases hlk : (m.tail.contents.lookup p.1).isSome with
    | true =>
      simp only [hlk, ↓reduceIte] at hstep
      cases Result.ok_injective hstep
      simp [hlk]
    | false =>
      simp only [hlk, Bool.false_eq_true, ↓reduceIte] at hstep
      have hacc1 : acc1.val = acc.val ++ [p] := by
        unfold alloc.vec.Vec.push at hstep
        split at hstep
        · cases Result.ok_injective hstep; rfl
        · simp at hstep
      rw [hacc1]
      simp [hlk, List.append_assoc]

private theorem interner_entries_loop1_val :
    ∀ (iter : std.collections.hash.map.Iter U32 U32) (acc out : alloc.vec.Vec (U32 × U32)),
      verified_interner.Interner.entries_loop1 core.clone.CloneU32 core.clone.CloneU32 iter acc = ok out →
      out.val = acc.val ++ iter.remaining := by
  partial_induct verified_interner.Interner.entries_loop1
  intro loop ih iter acc out h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next at hnext
  cases hrem : iter.remaining with
  | nil =>
    rw [hrem] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    simp
  | cons p rest =>
    rw [hrem] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    simp only [core.clone.CloneU32, bind_ok] at h
    obtain ⟨acc1, hpush, h⟩ := bind_eq_ok h
    have hacc1 : acc1.val = acc.val ++ [p] := by
      unfold alloc.vec.Vec.push at hpush
      split at hpush
      · cases Result.ok_injective hpush; rfl
      · simp at hpush
    rw [ih ⟨rest⟩ acc1 out h, hacc1, List.append_assoc]
    rfl

private theorem lookup_of_mem_entries {m : KernelModel.FiniteMap U32 U32} {p : U32 × U32}
    (hp : p ∈ m.entries) : m.lookup p.1 = some p.2 := by
  unfold KernelModel.FiniteMap.lookup
  cases hf : m.entries.find? (fun q => decide (q.1 = p.1)) with
  | none =>
    have := List.find?_eq_none.mp hf p hp
    simp at this
  | some q =>
    have hqmem := List.mem_of_find?_eq_some hf
    have hqk : q.1 = p.1 := by simpa using List.find?_some hf
    have hqp : q = p := KernelModel.FiniteMap.entries_key_unique m hqmem hp hqk
    simp [hqp]

theorem interner_entries_spec {m : verified_interner.Interner U32 U32}
    (hflat : m.base.flat = none) {v : alloc.vec.Vec (U32 × U32)}
    (h : verified_interner.Interner.entries U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord m = ok v) :
    (v.val.map Prod.fst).Nodup ∧ ∀ e ∈ v.val, hintGet m e.1 = ok (some e.2) := by
  unfold verified_interner.Interner.entries at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨v0, hv0, h⟩ := bind_eq_ok h
  obtain ⟨it0, hit0, h⟩ := bind_eq_ok h
  obtain ⟨e0, he0, h⟩ := bind_eq_ok h
  obtain ⟨it1, hit1, h⟩ := bind_eq_ok h
  have hv0val : v0.val = KernelModel.mapOrder m.base.local := by
    unfold storage.producer.Map.entries_cloned at hv0
    obtain ⟨_, -, hv0⟩ := bind_eq_ok hv0
    rw [hflat] at hv0
    simp only [bind_ok] at hv0
    obtain ⟨itB, hitB, hv0⟩ := bind_eq_ok hv0
    unfold SharedAHashMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter
      std.collections.hash.map.HashMap.iter at hitB
    cases Result.ok_injective hitB
    have hl := entries_cloned_loop1_val _ _ _ hv0
    simpa [alloc.vec.Vec.with_capacity] using hl
  unfold alloc.vec.IntoIteratorVec.into_iter at hit0
  cases Result.ok_injective hit0
  unfold SharedAHashMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter
    std.collections.hash.map.HashMap.iter at hit1
  cases Result.ok_injective hit1
  have he0val : e0.val = (KernelModel.mapOrder m.base.local).filter
      (fun p => !(m.tail.contents.lookup p.1).isSome) := by
    have hl := interner_entries_loop0_val m _ _ _ he0
    simpa [hv0val, alloc.vec.Vec.new] using hl
  have hvval : v.val = (KernelModel.mapOrder m.base.local).filter
      (fun p => !(m.tail.contents.lookup p.1).isSome) ++ KernelModel.mapOrder m.tail := by
    have hl := interner_entries_loop1_val _ _ _ h
    simpa [he0val] using hl
  have hpermB := KernelModel.mapOrder_perm m.base.local
  have hpermT := KernelModel.mapOrder_perm m.tail
  have hndB : ((KernelModel.mapOrder m.base.local).map Prod.fst).Nodup :=
    (hpermB.map Prod.fst).nodup_iff.mpr m.base.local.contents.unique
  have hndT : ((KernelModel.mapOrder m.tail).map Prod.fst).Nodup :=
    (hpermT.map Prod.fst).nodup_iff.mpr m.tail.contents.unique
  refine ⟨?_, ?_⟩
  · rw [hvval, List.map_append, List.nodup_append]
    refine ⟨?_, hndT, ?_⟩
    · have hsub := List.filter_sublist (l := KernelModel.mapOrder m.base.local)
        (p := fun p => !(m.tail.contents.lookup p.1).isSome)
      exact hndB.sublist (hsub.map Prod.fst)
    · intro k hk1 hk2
      obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp hk1
      obtain ⟨p2, hp2, hk2eq⟩ := List.mem_map.mp hk2
      rw [List.mem_filter] at hp1
      have hp2mem : p2 ∈ m.tail.contents.entries := hpermT.subset hp2
      have hlu2 := lookup_of_mem_entries hp2mem
      rw [hk2eq] at hlu2
      simp [hlu2] at hp1
  · intro e he
    rw [interner_get_eq hflat e.1]
    rw [hvval, List.mem_append] at he
    rcases he with heB | heT
    · rw [List.mem_filter] at heB
      have hnone : m.tail.contents.lookup e.1 = none := by
        cases hl : m.tail.contents.lookup e.1 with
        | none => rfl
        | some _ => simp [hl] at heB
      have heBmem : e ∈ m.base.local.contents.entries := hpermB.subset heB.1
      simp [internerLookup, hnone, lookup_of_mem_entries heBmem]
    · have heTmem : e ∈ m.tail.contents.entries := hpermT.subset heT
      simp [internerLookup, lookup_of_mem_entries heTmem]

theorem interner_fork_leased_spec {m mFork mOwn : verified_interner.Interner U32 U32}
    {lease : verified_interner.InternerLease}
    (h : verified_interner.Interner.fork_leased U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 m = ok ((mFork, lease), mOwn)) :
    m.tail.contents.entries = [] ∧ m.private = false ∧
    mFork.base = m.base ∧ mFork.tail.contents.entries = [] ∧ mFork.private = true ∧
    mOwn.base = m.base ∧ mOwn.tail = m.tail ∧ mOwn.private = m.private := by
  unfold verified_interner.Interner.fork_leased at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  unfold std.collections.hash.map.HashMap.is_empty at hb
  cases Result.ok_injective hb
  have h1 : m.tail.contents.entries.isEmpty = true ∧ m.private = false := by
    by_cases hemp : m.tail.contents.entries.isEmpty = true
    · simp only [hemp, ↓reduceIte] at h
      obtain ⟨_, hm, h⟩ := bind_eq_ok h
      have hmp : ¬ m.private = true := by
        have := massert_ok hm
        simpa using this
      exact ⟨hemp, Bool.eq_false_iff.mpr hmp⟩
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, hm, _⟩ := bind_eq_ok h
      exact absurd (massert_ok hm) (by decide)
  obtain ⟨hemp, hpf⟩ := h1
  simp only [hemp, ↓reduceIte, hpf, Bool.not_false, massert_true, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨hm, hdef, h⟩ := bind_eq_ok h
  obtain ⟨hpair, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨rfl, -⟩ := Prod.mk.inj hpair
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hdef
  obtain ⟨_, _, hdef⟩ := bind_eq_ok hdef
  cases Result.ok_injective hdef
  exact ⟨List.isEmpty_iff.mp hemp, hpf, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem interner_retire_spec {m m' : verified_interner.Interner U32 U32}
    {lease : verified_interner.InternerLease}
    (h : verified_interner.Interner.retire U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 m lease = ok m') :
    m'.base = m.base ∧ m'.tail = m.tail ∧ m'.private = m.private := by
  unfold verified_interner.Interner.retire at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl⟩

/-! ### 2. `Storage::fingerprint_packed` monotonicity, equality, and node agreement -/

private theorem cast_u64_eq_from (x : U32) :
    UScalar.cast .U64 x = core.convert.num.FromU64U32.from x := by
  apply UScalar.eq_of_val_eq
  simp [core.convert.num.FromU64U32.from]; scalar_tac

private theorem cast_u64_u8_eq_from (x : U8) :
    UScalar.cast .U64 x = core.convert.num.FromU64U8.from x := by
  apply UScalar.eq_of_val_eq
  simp [core.convert.num.FromU64U8.from]; scalar_tac

private theorem cast_usize_u32_val (x : U32) :
    (UScalar.cast .Usize x).val = x.val := by
  scalar_tac

private theorem fingerprint_packed_loop0_extends {s s' : scope_backend.Storage}
    (hLA : ArenaExtends s.level_args s'.level_args) (hwLA : ArenaWF s'.level_args) :
    ∀ (hash : U64) (off len i : Usize) (res : U64),
      scope_backend.Storage.fingerprint_packed_loop0 s hash off len i = ok res →
      scope_backend.Storage.fingerprint_packed_loop0 s' hash off len i = ok res := by
  partial_induct scope_backend.Storage.fingerprint_packed_loop0
  intro loop ih hash off len i res h
  rw [scope_backend.Storage.fingerprint_packed_loop0]
  dsimp only at h ⊢
  split at h
  · rename_i hlt
    simp only [hlt, ↓reduceIte, lift, bind_ok] at h ⊢
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    have hv' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        U32.Insts.Leap_kernelStoragePageRecord s'.level_args
        ((off.wrapping_add 1#usize).wrapping_add i) = ok v :=
      arena_index_of_cell hwLA (hLA _ _ (arenaCell_of_index hv))
    rw [hv', bind_ok]
    obtain ⟨hash1, hh1, h⟩ := bind_eq_ok h
    rw [hh1, bind_ok]
    exact ih hash1 off len (i.wrapping_add 1#usize) res h
  · rename_i hge
    simp only [hge, ↓reduceIte] at h ⊢
    exact h

theorem fingerprint_packed_mono {s s' : scope_backend.Storage}
    (hx : TermArenasExtend s s') (hw : TermStoreWF s') {id : U32} {w : U64}
    (h : scope_backend.Storage.fingerprint_packed s id = ok w) :
    scope_backend.Storage.fingerprint_packed s' id = ok w := by
  unfold scope_backend.Storage.fingerprint_packed at h ⊢
  simp only [lift, bind_ok] at h ⊢
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  have hp' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s'.packed (UScalar.cast .Usize id) = ok p :=
    arena_index_of_cell hw.packed (hx.packed _ _ (arenaCell_of_index hp))
  rw [hp', bind_ok]
  cases hk : p.kind <;> simp only [hk] at h ⊢
  · exact h
  · exact h
  · exact h
  · obtain ⟨hash, hh, h⟩ := bind_eq_ok h
    rw [hh, bind_ok]
    obtain ⟨clt, hclt, h⟩ := bind_eq_ok h
    rw [hclt, bind_ok]
    cases clt with
    | Empty => exact h
    | Single l => exact h
    | Pooled off =>
      obtain ⟨len32, hlen32, h⟩ := bind_eq_ok h
      have hlen32' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          U32.Insts.Leap_kernelStoragePageRecord s'.level_args off = ok len32 :=
        arena_index_of_cell hw.level_args (hx.level_args _ _ (arenaCell_of_index hlen32))
      rw [hlen32', bind_ok]
      exact fingerprint_packed_loop0_extends hx.level_args hw.level_args _ _ _ _ _ h
  · exact h
  · exact h
  · exact h
  · obtain ⟨a, ha, h⟩ := bind_eq_ok h
    have ha' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        ArrayU322.Insts.Leap_kernelStoragePageRecord s'.extra (UScalar.cast .Usize p.b) = ok a :=
      arena_index_of_cell hw.extra (hx.extra _ _ (arenaCell_of_index ha))
    rw [ha', bind_ok]; exact h
  · obtain ⟨a, ha, h⟩ := bind_eq_ok h
    have ha' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        ArrayU322.Insts.Leap_kernelStoragePageRecord s'.extra (UScalar.cast .Usize p.b) = ok a :=
      arena_index_of_cell hw.extra (hx.extra _ _ (arenaCell_of_index ha))
    rw [ha', bind_ok]; exact h
  · obtain ⟨a, ha, h⟩ := bind_eq_ok h
    have ha' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord s'.nats (UScalar.cast .Usize p.a) = ok a :=
      arena_index_of_cell hw.nats (hx.nats _ _ (arenaCell_of_index ha))
    rw [ha', bind_ok]; exact h
  · obtain ⟨a, ha, h⟩ := bind_eq_ok h
    have ha' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord s'.strs (UScalar.cast .Usize p.a) = ok a :=
      arena_index_of_cell hw.strs (hx.strs _ _ (arenaCell_of_index ha))
    rw [ha', bind_ok]; exact h

private theorem fp_loop0_eq_node {s : scope_backend.Storage} {off : Usize} {ls : List U32} {sl : Slice U32}
    (hwLA : ArenaWF s.level_args)
    (hsl : sl.val = ls)
    (hoff : off.val + 1 + ls.length ≤ arenaLen s.level_args)
    (hbound : arenaLen s.level_args < 2 ^ 31)
    (hcells : ∀ j, j < ls.length → arenaCell s.level_args (off.val + 1 + j) = ls[j]?) :
    ∀ (i : Usize) (hash res : U64),
      i.val ≤ ls.length →
      verified_node_eq.fingerprint_loop0 sl hash i = ok res →
      scope_backend.Storage.fingerprint_packed_loop0 s hash off ⟨BitVec.ofNat _ ls.length⟩ i = ok res := by
  partial_induct verified_node_eq.fingerprint_loop0
  intro loop ih i hash res hi h
  rw [scope_backend.Storage.fingerprint_packed_loop0]
  have hlenv : (⟨BitVec.ofNat System.Platform.numBits ls.length⟩ : Usize).val = ls.length := by
    have hlt : ls.length < 2 ^ System.Platform.numBits := by
      have := Usize.cMax_le_size
      have h32 : 2 ^ 31 ≤ 2 ^ System.Platform.numBits := by
        cases System.Platform.numBits_eq <;> simp_all
      omega
    simpa [UScalar.val] using Nat.mod_eq_of_lt hlt
  have hlenSl : (Slice.len sl).val = ls.length := by rw [Slice.len_val, hsl]
  by_cases hlt : i.val < ls.length
  · have hlt1 : i < Slice.len sl := by rw [UScalar.lt_equiv, hlenSl]; exact hlt
    have hlt2 : i < (⟨BitVec.ofNat System.Platform.numBits ls.length⟩ : Usize) := by
      rw [UScalar.lt_equiv, hlenv]; exact hlt
    simp only [hlt1, ↓reduceIte, lift, bind_ok] at h
    simp only [hlt2, ↓reduceIte, lift, bind_ok]
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    have hv' : ls[i.val]? = some v := by
      unfold Slice.index_usize at hv
      have hget : sl[i.val]? = some v := by
        cases hg : sl[i.val]? with
        | none => simp [hg] at hv
        | some w => simp [hg] at hv; subst hv; rfl
      simpa [hsl] using hget
    have hcell : arenaCell s.level_args ((off.wrapping_add 1#usize).wrapping_add i).val = some v := by
      have h32 : 2 ^ 31 ≤ 2 ^ System.Platform.numBits := by
        cases System.Platform.numBits_eq <;> simp_all
      have h1 : (off.wrapping_add 1#usize).val = off.val + 1 :=
        Leap.Refinement.Models.uscalar_wrapping_add_val off 1#usize (by
          have := Usize.cMax_le_size; omega)
      have h2 : ((off.wrapping_add 1#usize).wrapping_add i).val = off.val + 1 + i.val := by
        rw [Leap.Refinement.Models.uscalar_wrapping_add_val _ i (by
          rw [h1]; have := Usize.cMax_le_size; omega), h1]
      rw [h2, hcells i.val hlt, hv']
    rw [arena_index_of_cell hwLA hcell, bind_ok]
    rw [← cast_u64_eq_from v]
    obtain ⟨hash1, hh1, h⟩ := bind_eq_ok h
    rw [hh1, bind_ok]
    have hi1 : (i.wrapping_add 1#usize).val = i.val + 1 := by
      have h32 : 2 ^ 31 ≤ 2 ^ System.Platform.numBits := by
        cases System.Platform.numBits_eq <;> simp_all
      exact Leap.Refinement.Models.uscalar_wrapping_add_val i 1#usize (by
        have := Usize.cMax_le_size; omega)
    exact ih (i.wrapping_add 1#usize) hash1 res (by omega) h
  · have hlt1 : ¬ i < Slice.len sl := by rw [UScalar.lt_equiv, hlenSl]; exact hlt
    have hlt2 : ¬ i < (⟨BitVec.ofNat System.Platform.numBits ls.length⟩ : Usize) := by
      rw [UScalar.lt_equiv, hlenv]; exact hlt
    simp only [hlt1, ↓reduceIte] at h
    simp only [hlt2, ↓reduceIte]
    exact h

private theorem fp_loop1_eq_node :
    ∀ (digits : alloc.vec.Vec U32) (hash : U64) (i : Usize) (res : U64),
      verified_node_eq.fingerprint_loop1 digits hash i = ok res →
      scope_backend.Storage.fingerprint_packed_loop1 digits hash i = ok res := by
  partial_induct verified_node_eq.fingerprint_loop1
  intro loop ih digits hash i res h
  rw [scope_backend.Storage.fingerprint_packed_loop1]
  dsimp only at h ⊢
  split at h
  · rename_i hlt
    simp only [hlt, ↓reduceIte, lift, bind_ok] at h ⊢
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    rw [hv, bind_ok, ← cast_u64_eq_from v]
    obtain ⟨hash1, hh1, h⟩ := bind_eq_ok h
    rw [hh1, bind_ok]
    exact ih digits hash1 (i.wrapping_add 1#usize) res h
  · rename_i hge
    simp only [hge, ↓reduceIte] at h ⊢
    exact h

private theorem fp_loop2_eq_node :
    ∀ (bytes : Slice U8) (hash : U64) (i : Usize) (res : U64),
      verified_node_eq.fingerprint_loop2 bytes hash i = ok res →
      scope_backend.Storage.fingerprint_packed_loop2 bytes hash i = ok res := by
  partial_induct verified_node_eq.fingerprint_loop2
  intro loop ih bytes hash i res h
  rw [scope_backend.Storage.fingerprint_packed_loop2]
  dsimp only at h ⊢
  split at h
  · rename_i hlt
    simp only [hlt, ↓reduceIte, lift, bind_ok] at h ⊢
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    rw [hv, bind_ok, ← cast_u64_u8_eq_from v]
    obtain ⟨hash1, hh1, h⟩ := bind_eq_ok h
    rw [hh1, bind_ok]
    exact ih bytes hash1 (i.wrapping_add 1#usize) res h
  · rename_i hge
    simp only [hge, ↓reduceIte] at h ⊢
    exact h

private theorem readSlice_len_and_cells {s : scope_backend.Storage} {off len : Nat} {ls : List U32}
    (hwLA : ArenaWF s.level_args)
    (h : readSlice (arenaCell s.level_args) off len = some ls) :
    ls.length = len ∧ (0 < len → off + len ≤ arenaLen s.level_args) ∧
    ∀ j, j < len → arenaCell s.level_args (off + j) = ls[j]? := by
  induction len generalizing off ls with
  | zero =>
    simp [readSlice] at h; subst h
    exact ⟨rfl, fun h0 => by omega, fun _ hj => by omega⟩
  | succ k ih =>
    simp only [readSlice] at h
    cases hc : arenaCell s.level_args off with
    | none => simp [hc] at h
    | some x =>
      simp only [hc, Option.bind_some] at h
      cases hr : readSlice (arenaCell s.level_args) (off + 1) k with
      | none => simp [hr] at h
      | some rest =>
        simp only [hr, Option.bind_some, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hbound, hcells⟩ := ih hr
        have hlt := hwLA.some_lt hc
        refine ⟨by simp [hlen], fun _ => ?_, fun j hj => ?_⟩
        · cases k with
          | zero => omega
          | succ _ => have := hbound (by omega); omega
        · cases j with
          | zero => simpa using hc
          | succ j' =>
            have := hcells j' (by omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 j'] using this

/-- If cell `id` in a well-formed store reads `old` with `NodeSame old node`, then
`Storage.fingerprint_packed s id` agrees with `verified_node_eq.fingerprint node`. -/
theorem fingerprint_packed_eq_node {s : scope_backend.Storage} {id : U32}
    {old node : expr_ast.Node} {w : U64}
    (hw : TermStoreWF s) (hcell : termCell s id.val = some old) (hsame : NodeSame old node)
    (hfp : verified_node_eq.fingerprint node = ok w) :
    scope_backend.Storage.fingerprint_packed s id = ok w := by
  unfold termCell at hcell
  cases hp : arenaCell s.packed id.val with
  | none => rw [hp] at hcell; cases hcell
  | some p =>
    rw [hp] at hcell
    unfold scope_backend.Storage.fingerprint_packed
    simp only [lift, bind_ok]
    rw [arena_index_of_cell hw.packed (by rw [cast_usize_u32_val]; exact hp), bind_ok]
    cases hk : p.kind <;> simp only [hk] at hcell ⊢
    · cases hcell; cases node <;> simp [NodeSame] at hsame
      subst hsame; simpa [verified_node_eq.fingerprint, cast_u64_eq_from] using hfp
    · cases hcell; cases node <;> simp [NodeSame] at hsame
      subst hsame; simpa [verified_node_eq.fingerprint, cast_u64_eq_from] using hfp
    · cases hcell; cases node <;> simp [NodeSame] at hsame
      subst hsame; simpa [verified_node_eq.fingerprint, cast_u64_eq_from] using hfp
    · cases hcl : constLevels s p with
      | none => rw [hcl] at hcell; cases hcell
      | some ls =>
        rw [hcl] at hcell; cases hcell
        cases node <;> simp [NodeSame] at hsame
        rename_i nm' us'
        obtain ⟨rfl, hus⟩ := hsame
        unfold verified_node_eq.fingerprint at hfp
        obtain ⟨sl, hsl, hfp⟩ := bind_eq_ok hfp
        simp only [lift, bind_ok] at hfp
        obtain ⟨hash, hh, hfp⟩ := bind_eq_ok hfp
        rw [← cast_u64_eq_from p.a, hh, bind_ok]
        have hslVal : sl.val = ls := by
          have : sl.val = universeArgsList us' := by
            cases us' with
            | Empty => simp [expr_ast.universe_args.UniverseArgs.as_slice, universeArgsList] at hsl ⊢
                       cases Result.ok_injective hsl; rfl
            | Single l => simp [expr_ast.universe_args.UniverseArgs.as_slice, universeArgsList] at hsl ⊢
                          cases Result.ok_injective hsl; rfl
            | Many v => simp [expr_ast.universe_args.UniverseArgs.as_slice, universeArgsList] at hsl ⊢
                        cases Result.ok_injective hsl; rfl
          rw [this, ← hus]
        unfold constLevels at hcl
        unfold scope_backend.PackedNode.decode_const_levels
        by_cases h1 : (p.flags &&& scope_backend.CONST_LEVELS_MASK) = scope_backend.CONST_LEVELS_EMPTY
        · simp only [h1, ↓reduceIte, Option.some.injEq] at hcl
          subst hcl
          simp only [h1, ↓reduceIte, bind_ok]
          rw [verified_node_eq.fingerprint_loop0] at hfp
          have hlen0 : (Slice.len sl).val = 0 := by rw [Slice.len_val, hslVal]; rfl
          have hnot : ¬ (0#usize < Slice.len sl) := by rw [UScalar.lt_equiv, hlen0]; omega
          simpa [hnot] using hfp
        · simp only [h1, ↓reduceIte] at hcl ⊢
          by_cases h2 : (p.flags &&& scope_backend.CONST_LEVELS_MASK) = scope_backend.CONST_LEVELS_SINGLE
          · simp only [h2, ↓reduceIte, Option.some.injEq] at hcl
            subst hcl
            simp only [h2, ↓reduceIte, bind_ok]
            rw [verified_node_eq.fingerprint_loop0] at hfp
            have hlen1 : (Slice.len sl).val = 1 := by rw [Slice.len_val, hslVal]; rfl
            have h0lt : 0#usize < Slice.len sl := by rw [UScalar.lt_equiv, hlen1]; omega
            simp only [h0lt, ↓reduceIte, lift, bind_ok] at hfp
            have hget0 : Slice.index_usize sl 0#usize = ok p.b := by
              unfold Slice.index_usize
              have : sl[0]? = some p.b := by change sl.val[0]? = some p.b; simp [hslVal]
              simp [this]
            rw [hget0, bind_ok] at hfp
            obtain ⟨h1', hh1', hfp⟩ := bind_eq_ok hfp
            rw [verified_node_eq.fingerprint_loop0] at hfp
            have h1val : ((0#usize).wrapping_add 1#usize).val = 1 := by decide
            have h1not : ¬ ((0#usize).wrapping_add 1#usize < Slice.len sl) := by
              rw [UScalar.lt_equiv, h1val, hlen1]; omega
            simp only [h1not, ↓reduceIte] at hfp
            cases Result.ok_injective hfp
            rw [← cast_u64_eq_from p.b]; exact hh1'
          · simp only [h2, ↓reduceIte] at hcl ⊢
            simp only [lift, bind_ok]
            cases hlenC : arenaCell s.level_args p.b.val with
            | none => rw [hlenC] at hcl; cases hcl
            | some len32 =>
              rw [hlenC] at hcl
              simp only [Option.bind_some] at hcl
              obtain ⟨hlenEq, hbound', hcells⟩ := readSlice_len_and_cells hw.level_args hcl
              have hlenLt := hw.level_args.some_lt hlenC
              have hoff1 : (UScalar.cast .Usize p.b).val + 1 + ls.length ≤ arenaLen s.level_args := by
                rw [cast_usize_u32_val]
                cases hl0 : len32.val with
                | zero => omega
                | succ _ => have := hbound' (by omega); omega
              rw [arena_index_of_cell hw.level_args (by rw [cast_usize_u32_val]; exact hlenC), bind_ok]
              have hcast : UScalar.cast .Usize len32 = ⟨BitVec.ofNat System.Platform.numBits ls.length⟩ := by
                apply UScalar.eq_of_val_eq
                have h32 : 2 ^ 31 ≤ 2 ^ System.Platform.numBits := by
                  cases System.Platform.numBits_eq <;> simp_all
                have hlt : ls.length < 2 ^ System.Platform.numBits := by
                  have := hw.levelArgsBound; omega
                rw [cast_usize_u32_val, ← hlenEq]
                exact (Nat.mod_eq_of_lt (by omega)).symm
              rw [hcast]
              exact fp_loop0_eq_node hw.level_args hslVal hoff1 hw.levelArgsBound
                (fun j hj => by rw [cast_usize_u32_val]; exact hcells j (by omega))
                0#usize hash w (Nat.zero_le _) hfp
    · cases hcell; cases node <;> simp [NodeSame] at hsame
      obtain ⟨rfl, rfl⟩ := hsame
      simpa [verified_node_eq.fingerprint, cast_u64_eq_from] using hfp
    · cases hcell; cases node <;> simp [NodeSame] at hsame
      obtain ⟨rfl, rfl⟩ := hsame
      simpa [verified_node_eq.fingerprint, cast_u64_eq_from] using hfp
    · cases hcell; cases node <;> simp [NodeSame] at hsame
      obtain ⟨rfl, rfl⟩ := hsame
      simpa [verified_node_eq.fingerprint, cast_u64_eq_from] using hfp
    · cases he : arenaCell s.extra p.b.val with
      | none => rw [he] at hcell; cases hcell
      | some pair =>
        rw [he] at hcell; cases hcell
        cases node <;> simp [NodeSame] at hsame
        obtain ⟨rfl, rfl, rfl⟩ := hsame
        rw [arena_index_of_cell hw.extra (by rw [cast_usize_u32_val]; exact he), bind_ok]
        have hi0 : Array.index_usize pair 0#usize = ok (pair.val.getD 0 0#u32) := by
          unfold Array.index_usize
          have hl : pair.val.length = 2 := pair.property
          have h0 : pair[0]? = some (pair.val[0]'(by omega)) := by
            show pair.val[0]? = _; exact List.getElem?_eq_getElem (by omega)
          simp [h0, List.getD, List.getElem?_eq_getElem (show 0 < pair.val.length by omega)]
        have hi1 : Array.index_usize pair 1#usize = ok (pair.val.getD 1 0#u32) := by
          unfold Array.index_usize
          have hl : pair.val.length = 2 := pair.property
          have h1 : pair[1]? = some (pair.val[1]'(by omega)) := by
            show pair.val[1]? = _; exact List.getElem?_eq_getElem (by omega)
          simp [h1, List.getD, List.getElem?_eq_getElem (show 1 < pair.val.length by omega)]
        rw [hi0, bind_ok, hi1, bind_ok]
        simpa [verified_node_eq.fingerprint, cast_u64_eq_from] using hfp
    · cases he : arenaCell s.extra p.b.val with
      | none => rw [he] at hcell; cases hcell
      | some pair =>
        rw [he] at hcell; cases hcell
        cases node <;> simp [NodeSame] at hsame
        obtain ⟨rfl, rfl, rfl⟩ := hsame
        rw [arena_index_of_cell hw.extra (by rw [cast_usize_u32_val]; exact he), bind_ok]
        have hi0 : Array.index_usize pair 0#usize = ok (pair.val.getD 0 0#u32) := by
          unfold Array.index_usize
          have hl : pair.val.length = 2 := pair.property
          have h0 : pair[0]? = some (pair.val[0]'(by omega)) := by
            show pair.val[0]? = _; exact List.getElem?_eq_getElem (by omega)
          simp [h0, List.getD, List.getElem?_eq_getElem (show 0 < pair.val.length by omega)]
        have hi1 : Array.index_usize pair 1#usize = ok (pair.val.getD 1 0#u32) := by
          unfold Array.index_usize
          have hl : pair.val.length = 2 := pair.property
          have h1 : pair[1]? = some (pair.val[1]'(by omega)) := by
            show pair.val[1]? = _; exact List.getElem?_eq_getElem (by omega)
          simp [h1, List.getD, List.getElem?_eq_getElem (show 1 < pair.val.length by omega)]
        rw [hi0, bind_ok, hi1, bind_ok]
        simpa [verified_node_eq.fingerprint, cast_u64_eq_from] using hfp
    · cases hn : arenaCell s.nats p.a.val with
      | none => rw [hn] at hcell; cases hcell
      | some bu =>
        rw [hn] at hcell; cases hcell
        cases node <;> simp [NodeSame] at hsame
        rename_i bu'
        have hbeq : bu = bu' := by cases bu; cases bu'; simp at hsame; subst hsame; rfl
        subst hbeq
        rw [arena_index_of_cell hw.nats (by rw [cast_usize_u32_val]; exact hn), bind_ok]
        unfold verified_node_eq.fingerprint at hfp
        obtain ⟨digits, hdig, hfp⟩ := bind_eq_ok hfp
        simp only [alloc.sync.Arc.deref, bind_ok]
        rw [hdig, bind_ok]
        exact fp_loop1_eq_node digits 10#u64 0#usize w hfp
    · cases hs : arenaCell s.strs p.a.val with
      | none => rw [hs] at hcell; cases hcell
      | some st =>
        rw [hs] at hcell; cases hcell
        cases node <;> simp [NodeSame] at hsame
        rename_i st'
        have hseq : st = st' := hsame
        subst hseq
        rw [arena_index_of_cell hw.strs (by rw [cast_usize_u32_val]; exact hs), bind_ok]
        unfold verified_node_eq.fingerprint at hfp
        simp only [alloc.string.String.as_str, alloc.sync.Arc.deref, bind_ok] at hfp ⊢
        obtain ⟨bs, hbs, hfp⟩ := bind_eq_ok hfp
        have hbs' : alloc.string.String.as_bytes st = ok bs := by
          simpa [core.str.Str.as_bytes, alloc.string.String.as_bytes] using hbs
        rw [hbs', bind_ok]
        exact fp_loop2_eq_node bs 11#u64 0#usize w hfp

/-- Backwards transfer of `fingerprint_packed` to an earlier prefix `s₀` for any cell that already
decoded in `s₀` (used by `Storage::rewind`). -/
theorem fingerprint_packed_back_of_prefix {s₀ s : scope_backend.Storage} {id : U32} {nd : expr_ast.Node} {w : U64}
    (hw₀ : TermStoreWF s₀) (hx : TermArenasExtend s₀ s)
    (hcell₀ : termCell s₀ id.val = some nd)
    (hfp : scope_backend.Storage.fingerprint_packed s id = ok w) :
    scope_backend.Storage.fingerprint_packed s₀ id = ok w := by
  unfold termCell at hcell₀
  cases hp₀ : arenaCell s₀.packed id.val with
  | none => rw [hp₀] at hcell₀; cases hcell₀
  | some p =>
    rw [hp₀] at hcell₀
    unfold scope_backend.Storage.fingerprint_packed at hfp ⊢
    simp only [lift, bind_ok] at hfp ⊢
    obtain ⟨p', hp', hfp⟩ := bind_eq_ok hfp
    have hpEq : p' = p := by
      have h1 := arenaCell_of_index hp'
      have h2 := hx.packed _ _ hp₀
      rw [cast_usize_u32_val] at h1
      rw [h2] at h1
      exact Option.some.inj h1
    subst hpEq
    rw [arena_index_of_cell hw₀.packed (by rw [cast_usize_u32_val]; exact hp₀), bind_ok]
    cases hk : p.kind <;> simp only [hk] at hcell₀ hfp ⊢
    · exact hfp
    · exact hfp
    · exact hfp
    · cases hcl : constLevels s₀ p with
      | none => rw [hcl] at hcell₀; cases hcell₀
      | some ls =>
        obtain ⟨hash, hh, hfp⟩ := bind_eq_ok hfp
        rw [hh, bind_ok]
        obtain ⟨clt, hclt, hfp⟩ := bind_eq_ok hfp
        rw [hclt, bind_ok]
        cases clt with
        | Empty => exact hfp
        | Single l => exact hfp
        | Pooled off =>
          unfold scope_backend.PackedNode.decode_const_levels at hclt
          unfold constLevels at hcl
          by_cases h1 : (p.flags &&& scope_backend.CONST_LEVELS_MASK) = scope_backend.CONST_LEVELS_EMPTY
          · simp [h1] at hclt
          · by_cases h2 : (p.flags &&& scope_backend.CONST_LEVELS_MASK) = scope_backend.CONST_LEVELS_SINGLE
            · simp [h1, h2] at hclt
            · simp only [h1, h2, ↓reduceIte, lift, bind_ok, Result.ok.injEq,
                scope_backend.ConstLevelsTag.Pooled.injEq] at hclt
              subst hclt
              simp only [h1, h2, ↓reduceIte] at hcl
              cases hlenC : arenaCell s₀.level_args p.b.val with
              | none => rw [hlenC] at hcl; cases hcl
              | some len32 =>
                rw [hlenC, Option.bind_some] at hcl
                obtain ⟨hlenEq, hbound', hcells⟩ := readSlice_len_and_cells hw₀.level_args hcl
                obtain ⟨len32', hlen32', hfp⟩ := bind_eq_ok hfp
                have hlenEq' : len32' = len32 := by
                  have := arenaCell_of_index hlen32'
                  rw [cast_usize_u32_val, hx.level_args _ _ hlenC] at this
                  exact Option.some.inj this
                subst hlenEq'
                rw [arena_index_of_cell hw₀.level_args (by rw [cast_usize_u32_val]; exact hlenC), bind_ok]
                have hloopBack :
                    ∀ (hash : U64) (i : Usize) (res : U64),
                      scope_backend.Storage.fingerprint_packed_loop0 s hash (UScalar.cast .Usize p.b)
                        (UScalar.cast .Usize len32) i = ok res →
                      scope_backend.Storage.fingerprint_packed_loop0 s₀ hash (UScalar.cast .Usize p.b)
                        (UScalar.cast .Usize len32) i = ok res := by
                  partial_induct scope_backend.Storage.fingerprint_packed_loop0
                  intro loop ih hash i res h
                  rw [scope_backend.Storage.fingerprint_packed_loop0]
                  dsimp only at h ⊢
                  split at h
                  · rename_i hlt
                    simp only [hlt, ↓reduceIte, lift, bind_ok] at h ⊢
                    obtain ⟨v, hv, h⟩ := bind_eq_ok h
                    have hiLt : i.val < len32.val := by
                      have : i.val < (UScalar.cast .Usize len32).val := hlt
                      rwa [cast_usize_u32_val] at this
                    have h32 : 2 ^ 31 ≤ 2 ^ System.Platform.numBits := by
                      cases System.Platform.numBits_eq <;> simp_all
                    have hlenLt := hw₀.level_args.some_lt hlenC
                    have hbound0 : p.b.val + 1 + len32.val ≤ arenaLen s₀.level_args := by
                      have := hbound' (by omega); omega
                    have h1' : ((UScalar.cast .Usize p.b).wrapping_add 1#usize).val = p.b.val + 1 := by
                      rw [Leap.Refinement.Models.uscalar_wrapping_add_val _ 1#usize (by
                        rw [cast_usize_u32_val]; have := Usize.cMax_le_size; have := hw₀.levelArgsBound; omega),
                        cast_usize_u32_val]
                    have h2' : (((UScalar.cast .Usize p.b).wrapping_add 1#usize).wrapping_add i).val =
                        p.b.val + 1 + i.val := by
                      rw [Leap.Refinement.Models.uscalar_wrapping_add_val _ i (by
                        rw [h1']; have := Usize.cMax_le_size; have := hw₀.levelArgsBound; omega), h1']
                    have hcell0 : arenaCell s₀.level_args
                        (((UScalar.cast .Usize p.b).wrapping_add 1#usize).wrapping_add i).val = some v := by
                      rw [h2']
                      have hc0 := hcells i.val hiLt
                      cases hls : ls[i.val]? with
                      | none =>
                        have : i.val < ls.length := by omega
                        exact absurd hls (by simp [List.getElem?_eq_getElem this])
                      | some v0 =>
                        rw [hls] at hc0
                        have hv' := arenaCell_of_index hv
                        rw [h2', hx.level_args _ _ hc0] at hv'
                        cases Option.some.inj hv'
                        exact hc0
                    rw [arena_index_of_cell hw₀.level_args hcell0, bind_ok]
                    obtain ⟨hash1, hh1, h⟩ := bind_eq_ok h
                    rw [hh1, bind_ok]
                    exact ih hash1 (i.wrapping_add 1#usize) res h
                  · rename_i hge
                    simp only [hge, ↓reduceIte] at h ⊢
                    exact h
                exact hloopBack hash 0#usize w hfp
    · exact hfp
    · exact hfp
    · exact hfp
    · cases he : arenaCell s₀.extra p.b.val with
      | none => rw [he] at hcell₀; cases hcell₀
      | some pair =>
        obtain ⟨pair', hp', hfp⟩ := bind_eq_ok hfp
        have hpeq : pair' = pair := by
          have := arenaCell_of_index hp'
          rw [cast_usize_u32_val, hx.extra _ _ he] at this
          exact Option.some.inj this
        subst hpeq
        rw [arena_index_of_cell hw₀.extra (by rw [cast_usize_u32_val]; exact he), bind_ok]
        exact hfp
    · cases he : arenaCell s₀.extra p.b.val with
      | none => rw [he] at hcell₀; cases hcell₀
      | some pair =>
        obtain ⟨pair', hp', hfp⟩ := bind_eq_ok hfp
        have hpeq : pair' = pair := by
          have := arenaCell_of_index hp'
          rw [cast_usize_u32_val, hx.extra _ _ he] at this
          exact Option.some.inj this
        subst hpeq
        rw [arena_index_of_cell hw₀.extra (by rw [cast_usize_u32_val]; exact he), bind_ok]
        exact hfp
    · cases hn : arenaCell s₀.nats p.a.val with
      | none => rw [hn] at hcell₀; cases hcell₀
      | some bu =>
        obtain ⟨bu', hb', hfp⟩ := bind_eq_ok hfp
        have hbeq : bu' = bu := by
          have := arenaCell_of_index hb'
          rw [cast_usize_u32_val, hx.nats _ _ hn] at this
          exact Option.some.inj this
        subst hbeq
        rw [arena_index_of_cell hw₀.nats (by rw [cast_usize_u32_val]; exact hn), bind_ok]
        exact hfp
    · cases hs : arenaCell s₀.strs p.a.val with
      | none => rw [hs] at hcell₀; cases hcell₀
      | some st =>
        obtain ⟨st', hs', hfp⟩ := bind_eq_ok hfp
        have hseq : st' = st := by
          have := arenaCell_of_index hs'
          rw [cast_usize_u32_val, hx.strs _ _ hs] at this
          exact Option.some.inj this
        subst hseq
        rw [arena_index_of_cell hw₀.strs (by rw [cast_usize_u32_val]; exact hs), bind_ok]
        exact hfp

/-! ### 3. `HintMapsOK` and `HintChainsOK` -/

/-- Core disjointness, ordering, tag soundness, reachability, and lower-bound invariant for a pair
of hint maps `(heads, prev)` over a term store of length `bound` with packed fingerprint relation `fp`. -/
structure HintMapsOK (bound : Nat) (fp : U32 → U64 → Prop) (minId : U32)
    (heads prev : U32 → Option U32) : Prop where
  headsIn : ∀ k n, heads k = some n → n.val < bound
  prevDown : ∀ n p, prev n = some p → p.val < n.val
  prevKeysIn : ∀ n p, prev n = some p → n.val < bound
  prevInj : ∀ n n' p, prev n = some p → prev n' = some p → n = n'
  headNotPrev : ∀ k h n, heads k = some h → prev n ≠ some h
  headsInj : ∀ k k' h, heads k = some h → heads k' = some h → k = k'
  headsTag : ∀ k h, heads k = some h → ∃ hash, fp h hash ∧ UScalar.cast .U32 hash = k
  prevTag : ∀ n p, prev n = some p → ∃ wn wp, fp n wn ∧ fp p wp ∧ UScalar.cast .U32 wn = UScalar.cast .U32 wp
  prevParent : ∀ n p, prev n = some p → (∃ k, heads k = some n) ∨ (∃ n', prev n' = some n)
  headsMin : ∀ k n, heads k = some n → minId.val ≤ n.val ∧ n.val < U32.max
  prevMin : ∀ n p, prev n = some p → minId.val ≤ n.val ∧ n.val < U32.max
  prevValMin : ∀ n p, prev n = some p → minId.val ≤ p.val ∧ p.val < U32.max

theorem HintMapsOK.empty (bound : Nat) (fp : U32 → U64 → Prop) (minId : U32) :
    HintMapsOK bound fp minId (fun _ => none) (fun _ => none) where
  headsIn _ _ h := by cases h
  prevDown _ _ h := by cases h
  prevKeysIn _ _ h := by cases h
  prevInj _ _ _ h := by cases h
  headNotPrev _ _ _ h := by cases h
  headsInj _ _ _ h := by cases h
  headsTag _ _ h := by cases h
  prevTag _ _ h := by cases h
  prevParent _ _ h := by cases h
  headsMin _ _ h := by cases h
  prevMin _ _ h := by cases h
  prevValMin _ _ h := by cases h

theorem HintMapsOK.congr {bound bound' : Nat} {fp fp' : U32 → U64 → Prop} {minId minId' : U32}
    {heads heads' prev prev' : U32 → Option U32} (h : HintMapsOK bound fp minId heads prev)
    (hb : bound = bound') (hfp : ∀ id hash, id.val < bound → fp id hash → fp' id hash)
    (hmin : minId'.val ≤ minId.val)
    (hh : ∀ k, heads' k = heads k) (hp : ∀ n, prev' n = prev n) :
    HintMapsOK bound' fp' minId' heads' prev' where
  headsIn k n hn := hb ▸ h.headsIn k n (hh k ▸ hn)
  prevDown n p hnp := h.prevDown n p (hp n ▸ hnp)
  prevKeysIn n p hnp := hb ▸ h.prevKeysIn n p (hp n ▸ hnp)
  prevInj n n' p h1 h2 := h.prevInj n n' p (hp n ▸ h1) (hp n' ▸ h2)
  headNotPrev k id n hk hnp := h.headNotPrev k id n (hh k ▸ hk) (hp n ▸ hnp)
  headsInj k k' id h1 h2 := h.headsInj k k' id (hh k ▸ h1) (hh k' ▸ h2)
  headsTag k id hk := by
    obtain ⟨w, hw, ht⟩ := h.headsTag k id (hh k ▸ hk)
    exact ⟨w, hfp id w (h.headsIn k id (hh k ▸ hk)) hw, ht⟩
  prevTag n p hnp := by
    obtain ⟨wn, wp, hfn, hfp', heq⟩ := h.prevTag n p (hp n ▸ hnp)
    have hltN := h.prevKeysIn n p (hp n ▸ hnp)
    have hltP := Nat.lt_trans (h.prevDown n p (hp n ▸ hnp)) hltN
    exact ⟨wn, wp, hfp n wn hltN hfn, hfp p wp hltP hfp', heq⟩
  prevParent n p hnp := by
    rcases h.prevParent n p (hp n ▸ hnp) with ⟨k, hk⟩ | ⟨n', hn'⟩
    · left; exact ⟨k, by rw [hh k]; exact hk⟩
    · right; exact ⟨n', by rw [hp n']; exact hn'⟩
  headsMin k n hn := ⟨Nat.le_trans hmin (h.headsMin k n (hh k ▸ hn)).1, (h.headsMin k n (hh k ▸ hn)).2⟩
  prevMin n p hnp := ⟨Nat.le_trans hmin (h.prevMin n p (hp n ▸ hnp)).1, (h.prevMin n p (hp n ▸ hnp)).2⟩
  prevValMin n p hnp := ⟨Nat.le_trans hmin (h.prevValMin n p (hp n ▸ hnp)).1, (h.prevValMin n p (hp n ▸ hnp)).2⟩

theorem HintMapsOK.mono {bound bound' : Nat} {fp fp' : U32 → U64 → Prop} {minId minId' : U32}
    {heads prev : U32 → Option U32} (h : HintMapsOK bound fp minId heads prev)
    (hb : bound ≤ bound') (hfp : ∀ id hash, id.val < bound → fp id hash → fp' id hash)
    (hmin : minId'.val ≤ minId.val) :
    HintMapsOK bound' fp' minId' heads prev where
  headsIn k n hn := Nat.lt_of_lt_of_le (h.headsIn k n hn) hb
  prevDown := h.prevDown
  prevKeysIn n p hp := Nat.lt_of_lt_of_le (h.prevKeysIn n p hp) hb
  prevInj := h.prevInj
  headNotPrev := h.headNotPrev
  headsInj := h.headsInj
  headsTag k id hid := by
    obtain ⟨hash, hf, hk⟩ := h.headsTag k id hid
    exact ⟨hash, hfp id hash (h.headsIn k id hid) hf, hk⟩
  prevTag n p hp := by
    obtain ⟨wn, wp, hfn, hfp', heq⟩ := h.prevTag n p hp
    have hltN := h.prevKeysIn n p hp
    have hltP := Nat.lt_trans (h.prevDown n p hp) hltN
    exact ⟨wn, wp, hfp n wn hltN hfn, hfp p wp hltP hfp', heq⟩
  prevParent := h.prevParent
  headsMin k n hn := ⟨Nat.le_trans hmin (h.headsMin k n hn).1, (h.headsMin k n hn).2⟩
  prevMin n p hp := ⟨Nat.le_trans hmin (h.prevMin n p hp).1, (h.prevMin n p hp).2⟩
  prevValMin n p hp := ⟨Nat.le_trans hmin (h.prevValMin n p hp).1, (h.prevValMin n p hp).2⟩

theorem HintMapsOK.insert {bound bound' : Nat} {fp fp' : U32 → U64 → Prop} {minId minId' : U32}
    {heads prev : U32 → Option U32} {tag id : U32} {hash : U64}
    (h : HintMapsOK bound fp minId heads prev)
    (hge : bound ≤ id.val) (hlt : id.val < bound') (hmax : id.val < U32.max)
    (hfp : ∀ x w, x.val < bound → fp x w → fp' x w)
    (hfpNew : fp' id hash) (htag : UScalar.cast .U32 hash = tag)
    (hmin1 : minId'.val ≤ minId.val) (hmin2 : minId'.val ≤ id.val) :
    let heads' := fun k => if k = tag then some id else heads k
    let prev' := match heads tag with
      | some older => fun n => if n = id then some older else prev n
      | none => prev
    HintMapsOK bound' fp' minId' heads' prev' := by
  intro heads' prev'
  have hidNotHead : ∀ k, heads k ≠ some id := fun k hk => by
    have := h.headsIn k id hk; omega
  have hidNotPrevKey : prev id = none := by
    cases hp : prev id with
    | none => rfl
    | some p => have := h.prevKeysIn id p hp; omega
  have hidNotPrevVal : ∀ n, prev n ≠ some id := fun n hn => by
    have h1 := h.prevDown n id hn
    have h2 := h.prevKeysIn n id hn
    omega
  cases hOld : heads tag with
  | none =>
    have hprev' : prev' = prev := by simp [prev', hOld]
    rw [hprev']
    refine ⟨?_, h.prevDown, ?_, h.prevInj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k n hn
      simp only [heads'] at hn
      split at hn
      · cases hn; exact hlt
      · exact Nat.lt_of_lt_of_le (h.headsIn k n hn) (by omega)
    · intro n p hp
      exact Nat.lt_of_lt_of_le (h.prevKeysIn n p hp) (by omega)
    · intro k x n hx hp
      simp only [heads'] at hx
      split at hx
      · cases hx; exact hidNotPrevVal n hp
      · exact h.headNotPrev k x n hx hp
    · intro k k' x hx hx'
      simp only [heads'] at hx hx'
      split at hx <;> split at hx'
      · subst_vars; rfl
      · cases hx; exact absurd hx' (hidNotHead k')
      · cases hx'; exact absurd hx (hidNotHead k)
      · exact h.headsInj k k' x hx hx'
    · intro k x hx
      simp only [heads'] at hx
      split at hx
      · subst_vars; cases hx; exact ⟨hash, hfpNew, htag⟩
      · obtain ⟨w, hfw, hkw⟩ := h.headsTag k x hx
        exact ⟨w, hfp x w (h.headsIn k x hx) hfw, hkw⟩
    · intro n p hp
      obtain ⟨wn, wp, hfn, hfp', heq⟩ := h.prevTag n p hp
      have hltN := h.prevKeysIn n p hp
      have hltP := Nat.lt_trans (h.prevDown n p hp) hltN
      exact ⟨wn, wp, hfp n wn hltN hfn, hfp p wp hltP hfp', heq⟩
    · intro n p hp
      rcases h.prevParent n p hp with ⟨k, hk⟩ | ⟨n', hn'⟩
      · left
        have hkne : k ≠ tag := fun heq => by subst heq; rw [hOld] at hk; cases hk
        exact ⟨k, by simp [heads', hkne, hk]⟩
      · right; exact ⟨n', hn'⟩
    · intro k n hn
      simp only [heads'] at hn
      split at hn
      · cases hn; exact ⟨hmin2, hmax⟩
      · exact ⟨Nat.le_trans hmin1 (h.headsMin k n hn).1, (h.headsMin k n hn).2⟩
    · intro n p hp
      exact ⟨Nat.le_trans hmin1 (h.prevMin n p hp).1, (h.prevMin n p hp).2⟩
    · intro n p hp
      exact ⟨Nat.le_trans hmin1 (h.prevValMin n p hp).1, (h.prevValMin n p hp).2⟩
  | some older =>
    have hprev' : prev' = fun n => if n = id then some older else prev n := by simp [prev', hOld]
    rw [hprev']
    have holderLt : older.val < bound := h.headsIn tag older hOld
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k n hn
      simp only [heads'] at hn
      split at hn
      · cases hn; exact hlt
      · exact Nat.lt_of_lt_of_le (h.headsIn k n hn) (by omega)
    · intro n p hp
      dsimp only at hp
      split at hp
      · subst_vars; cases hp; omega
      · exact h.prevDown n p hp
    · intro n p hp
      dsimp only at hp
      split at hp
      · subst_vars; exact hlt
      · exact Nat.lt_of_lt_of_le (h.prevKeysIn n p hp) (by omega)
    · intro n n' p hp hp'
      dsimp only at hp hp'
      split at hp <;> split at hp'
      · subst_vars; rfl
      · subst_vars; cases hp; exact absurd hp' (h.headNotPrev tag older n' hOld)
      · subst_vars; cases hp'; exact absurd hp (h.headNotPrev tag older n hOld)
      · exact h.prevInj n n' p hp hp'
    · intro k x n hx hp
      simp only [heads'] at hx
      dsimp only at hp
      split at hx
      · cases hx
        split at hp
        · cases hp; omega
        · exact hidNotPrevVal n hp
      · rename_i hkne
        split at hp
        · cases hp
          exact hkne (h.headsInj k tag older hx hOld)
        · exact h.headNotPrev k x n hx hp
    · intro k k' x hx hx'
      simp only [heads'] at hx hx'
      split at hx <;> split at hx'
      · subst_vars; rfl
      · cases hx; exact absurd hx' (hidNotHead k')
      · cases hx'; exact absurd hx (hidNotHead k)
      · exact h.headsInj k k' x hx hx'
    · intro k x hx
      simp only [heads'] at hx
      split at hx
      · subst_vars; cases hx; exact ⟨hash, hfpNew, htag⟩
      · obtain ⟨w, hfw, hkw⟩ := h.headsTag k x hx
        exact ⟨w, hfp x w (h.headsIn k x hx) hfw, hkw⟩
    · intro n p hp
      dsimp only at hp
      split at hp
      · subst_vars; cases hp
        obtain ⟨wo, hfwo, hkwo⟩ := h.headsTag tag older hOld
        exact ⟨hash, wo, hfpNew, hfp older wo holderLt hfwo, by rw [htag, hkwo]⟩
      · obtain ⟨wn, wp, hfn, hfp', heq⟩ := h.prevTag n p hp
        have hltN := h.prevKeysIn n p hp
        have hltP := Nat.lt_trans (h.prevDown n p hp) hltN
        exact ⟨wn, wp, hfp n wn hltN hfn, hfp p wp hltP hfp', heq⟩
    · intro n p hp
      dsimp only at hp
      split at hp
      · subst_vars; left; exact ⟨tag, by simp [heads']⟩
      · rcases h.prevParent n p hp with ⟨k, hk⟩ | ⟨n', hn'⟩
        · by_cases hkt : k = tag
          · subst hkt
            rw [hOld] at hk; cases hk
            right; exact ⟨id, by simp⟩
          · left; exact ⟨k, by simp [heads', hkt, hk]⟩
        · right
          have hn'ne : n' ≠ id := fun heq => by subst heq; rw [hidNotPrevKey] at hn'; cases hn'
          exact ⟨n', by simp [hn'ne, hn']⟩
    · intro k n hn
      simp only [heads'] at hn
      split at hn
      · cases hn; exact ⟨hmin2, hmax⟩
      · exact ⟨Nat.le_trans hmin1 (h.headsMin k n hn).1, (h.headsMin k n hn).2⟩
    · intro n p hp
      dsimp only at hp
      split at hp
      · subst_vars; exact ⟨hmin2, hmax⟩
      · exact ⟨Nat.le_trans hmin1 (h.prevMin n p hp).1, (h.prevMin n p hp).2⟩
    · intro n p hp
      dsimp only at hp
      split at hp
      · subst_vars; cases hp
        exact ⟨Nat.le_trans hmin1 (h.headsMin tag older hOld).1, (h.headsMin tag older hOld).2⟩
      · exact ⟨Nat.le_trans hmin1 (h.prevValMin n p hp).1, (h.prevValMin n p hp).2⟩

theorem HintMapsOK.pop {fp : U32 → U64 → Prop} {minId : U32}
    {heads prev : U32 → Option U32} {tag id : U32} {hash : U64}
    (h : HintMapsOK (id.val + 1) fp minId heads prev)
    (hfpDet : ∀ x w1 w2, fp x w1 → fp x w2 → w1 = w2)
    (hfp : fp id hash) (htag : UScalar.cast .U32 hash = tag) :
    let (heads', prev') :=
      if heads tag = some id then
        match prev id with
        | some older =>
          (fun k => if k = tag then some older else heads k,
           fun n => if n = id then none else prev n)
        | none =>
          (fun k => if k = tag then none else heads k, prev)
      else (heads, prev)
    HintMapsOK id.val fp minId heads' prev' := by
  have hnoParentOfId : ∀ n', prev n' ≠ some id := fun n' hn' => by
    have h1 := h.prevDown n' id hn'
    have h2 := h.prevKeysIn n' id hn'
    omega
  have hheadTagId : ∀ k, heads k = some id → k = tag := fun k hk => by
    obtain ⟨w, hfw, hkw⟩ := h.headsTag k id hk
    have hw := hfpDet id w hash hfw hfp
    rw [← hkw, hw, htag]
  by_cases hHit : heads tag = some id
  · cases hPrev : prev id with
    | none =>
      simp only [hHit, ↓reduceIte, hPrev]
      refine ⟨?_, h.prevDown, ?_, h.prevInj, ?_, ?_, ?_, h.prevTag, ?_, ?_, h.prevMin, h.prevValMin⟩
      · intro k n hn
        split at hn
        · cases hn
        · rename_i hkne
          have hlt := h.headsIn k n hn
          have hne : n ≠ id := fun heq => by subst heq; exact hkne (hheadTagId k hn)
          have hval : n.val ≠ id.val := fun hv => hne (UScalar.eq_of_val_eq hv)
          omega
      · intro n p hp
        have hlt := h.prevKeysIn n p hp
        have hne : n ≠ id := fun heq => by subst heq; rw [hPrev] at hp; cases hp
        have hval : n.val ≠ id.val := fun hv => hne (UScalar.eq_of_val_eq hv)
        omega
      · intro k x n hx hp
        split at hx
        · cases hx
        · exact h.headNotPrev k x n hx hp
      · intro k k' x hx hx'
        split at hx <;> split at hx'
        · cases hx
        · cases hx
        · cases hx'
        · exact h.headsInj k k' x hx hx'
      · intro k x hx
        split at hx
        · cases hx
        · exact h.headsTag k x hx
      · intro n p hp
        rcases h.prevParent n p hp with ⟨k, hk⟩ | ⟨n', hn'⟩
        · left
          have hkne : k ≠ tag := fun heq => by
            subst heq; rw [hHit] at hk; cases hk; rw [hPrev] at hp; cases hp
          exact ⟨k, by simp [hkne, hk]⟩
        · right; exact ⟨n', hn'⟩
      · intro k n hn
        split at hn
        · cases hn
        · exact h.headsMin k n hn
    | some older =>
      simp only [hHit, ↓reduceIte, hPrev]
      have holderLt : older.val < id.val := h.prevDown id older hPrev
      have htagOlder : ∃ w, fp older w ∧ UScalar.cast .U32 w = tag := by
        obtain ⟨wn, wp, hfn, hfp', heq⟩ := h.prevTag id older hPrev
        have hw := hfpDet id wn hash hfn hfp
        exact ⟨wp, hfp', by rw [← heq, hw, htag]⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k n hn
        split at hn
        · cases hn; exact holderLt
        · rename_i hkne
          have hlt := h.headsIn k n hn
          have hne : n ≠ id := fun heq => by subst heq; exact hkne (hheadTagId k hn)
          have hval : n.val ≠ id.val := fun hv => hne (UScalar.eq_of_val_eq hv)
          omega
      · intro n p hp
        split at hp
        · cases hp
        · exact h.prevDown n p hp
      · intro n p hp
        split at hp
        · cases hp
        · rename_i hne
          have hlt := h.prevKeysIn n p hp
          have hval : n.val ≠ id.val := fun hv => hne (UScalar.eq_of_val_eq hv)
          omega
      · intro n n' p hp hp'
        split at hp <;> split at hp'
        · cases hp
        · cases hp
        · cases hp'
        · exact h.prevInj n n' p hp hp'
      · intro k x n hx hp
        split at hx
        · cases hx
          split at hp
          · cases hp
          · rename_i hne
            exact hne (h.prevInj n id older hp hPrev)
        · split at hp
          · cases hp
          · exact h.headNotPrev k x n hx hp
      · intro k k' x hx hx'
        split at hx <;> split at hx'
        · subst_vars; rfl
        · cases hx; exact absurd hPrev (h.headNotPrev k' older id hx')
        · cases hx'; exact absurd hPrev (h.headNotPrev k older id hx)
        · exact h.headsInj k k' x hx hx'
      · intro k x hx
        split at hx
        · subst_vars; cases hx; exact htagOlder
        · exact h.headsTag k x hx
      · intro n p hp
        split at hp
        · cases hp
        · exact h.prevTag n p hp
      · intro n p hp
        split at hp
        · cases hp
        · rename_i hne
          rcases h.prevParent n p hp with ⟨k, hk⟩ | ⟨n', hn'⟩
          · left
            have hkne : k ≠ tag := fun heq => by subst heq; rw [hHit] at hk; cases hk; exact hne rfl
            exact ⟨k, by simp [hkne, hk]⟩
          · by_cases hn'id : n' = id
            · subst hn'id
              rw [hPrev] at hn'; cases hn'
              left; exact ⟨tag, by simp⟩
            · right; exact ⟨n', by simp [hn'id, hn']⟩
      · intro k n hn
        split at hn
        · cases hn; exact h.prevValMin id older hPrev
        · exact h.headsMin k n hn
      · intro n p hp
        split at hp
        · cases hp
        · exact h.prevMin n p hp
      · intro n p hp
        split at hp
        · cases hp
        · exact h.prevValMin n p hp
  · simp only [hHit, ↓reduceIte]
    refine ⟨?_, h.prevDown, ?_, h.prevInj, h.headNotPrev, h.headsInj, h.headsTag, h.prevTag,
      h.prevParent, h.headsMin, h.prevMin, h.prevValMin⟩
    · intro k n hn
      have hlt := h.headsIn k n hn
      have hne : n ≠ id := fun heq => by subst heq; exact hHit (hheadTagId k hn ▸ hn)
      have hval : n.val ≠ id.val := fun hv => hne (UScalar.eq_of_val_eq hv)
      omega
    · intro n p hp
      have hlt := h.prevKeysIn n p hp
      have hne : n ≠ id := fun heq => by
        subst heq
        rcases h.prevParent id p hp with ⟨k, hk⟩ | ⟨n', hn'⟩
        · exact hHit (hheadTagId k hk ▸ hk)
        · exact hnoParentOfId n' hn'
      have hval : n.val ≠ id.val := fun hv => hne (UScalar.eq_of_val_eq hv)
      omega

/-- The term hints' chains (`heads` from a key to its newest node, `previous` from a node to the
next older node of its key) are disjoint and run down through nodes of the store, with unflat/unjournaled
base maps, tag soundness, reachability, `min_id` lower bound, and frozen base chains on forks. -/
structure HintChainsOK (s : scope_backend.Storage) : Prop where
  headsFlat : s.hints.heads.base.flat = none
  headsUndo : s.hints.heads.base.undo = none
  prevFlat : s.hints.previous.base.flat = none
  prevUndo : s.hints.previous.base.undo = none
  maps : HintMapsOK (termLen s) (fun h hash => scope_backend.Storage.fingerprint_packed s h = ok hash)
    s.hints.min_id (internerLookup s.hints.heads) (internerLookup s.hints.previous)
  baseChains : s.base_len.val > 0 →
    s.hints.private = true ∧ s.hints.heads.private = true ∧ s.hints.previous.private = true ∧
    HintMapsOK s.base_len.val (fun h hash => scope_backend.Storage.fingerprint_packed s h = ok hash)
      s.hints.min_id
      (fun k => s.hints.heads.base.local.contents.lookup k)
      (fun n => s.hints.previous.base.local.contents.lookup n)

/-! ### 4. Projections matching the writer's `HintChainsOK` interface -/

theorem HintChainsOK.headsIn {s : scope_backend.Storage} (h : HintChainsOK s) :
    ∀ k n, hintGet s.hints.heads k = ok (some n) → n.val < termLen s := fun k n hk => by
  rw [interner_get_eq h.headsFlat] at hk
  exact h.maps.headsIn k n (Result.ok_injective hk)

theorem HintChainsOK.prevDown {s : scope_backend.Storage} (h : HintChainsOK s) :
    ∀ n p, hintGet s.hints.previous n = ok (some p) → p.val < n.val := fun n p hp => by
  rw [interner_get_eq h.prevFlat] at hp
  exact h.maps.prevDown n p (Result.ok_injective hp)

theorem HintChainsOK.prevKeysIn {s : scope_backend.Storage} (h : HintChainsOK s) :
    ∀ n p, hintGet s.hints.previous n = ok (some p) → n.val < termLen s := fun n p hp => by
  rw [interner_get_eq h.prevFlat] at hp
  exact h.maps.prevKeysIn n p (Result.ok_injective hp)

theorem HintChainsOK.prevInj {s : scope_backend.Storage} (h : HintChainsOK s) :
    ∀ n n' p, hintGet s.hints.previous n = ok (some p) →
      hintGet s.hints.previous n' = ok (some p) → n = n' := fun n n' p h1 h2 => by
  rw [interner_get_eq h.prevFlat] at h1 h2
  exact h.maps.prevInj n n' p (Result.ok_injective h1) (Result.ok_injective h2)

theorem HintChainsOK.headNotPrev {s : scope_backend.Storage} (h : HintChainsOK s) :
    ∀ k x n, hintGet s.hints.heads k = ok (some x) →
      hintGet s.hints.previous n ≠ ok (some x) := fun k x n hk hp => by
  rw [interner_get_eq h.headsFlat] at hk
  rw [interner_get_eq h.prevFlat] at hp
  exact h.maps.headNotPrev k x n (Result.ok_injective hk) (Result.ok_injective hp)

theorem HintChainsOK.headsInj {s : scope_backend.Storage} (h : HintChainsOK s) :
    ∀ k k' x, hintGet s.hints.heads k = ok (some x) →
      hintGet s.hints.heads k' = ok (some x) → k = k' := fun k k' x h1 h2 => by
  rw [interner_get_eq h.headsFlat] at h1 h2
  exact h.maps.headsInj k k' x (Result.ok_injective h1) (Result.ok_injective h2)

theorem HintChainsOK.headsListed {s : scope_backend.Storage} (h : HintChainsOK s) :
    ∀ v, verified_interner.Interner.entries U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 core.clone.CloneU32
        PairU32U32.Insts.Leap_kernelStoragePageRecord s.hints.heads = ok v →
      (v.val.map Prod.fst).Nodup ∧ ∀ e ∈ v.val, hintGet s.hints.heads e.1 = ok (some e.2) :=
  fun _ hv => interner_entries_spec h.headsFlat hv

/-! ### 5. Establishment and preservation across every `Storage` operation -/

theorem HintChainsOK.of_default {s : scope_backend.Storage}
    (hbl : s.base_len = 0#usize)
    (hdef : scope_backend.TermHints.Insts.CoreDefaultDefault.default =
      ok { s.hints with packed := none }) : HintChainsOK s := by
  unfold scope_backend.TermHints.Insts.CoreDefaultDefault.default at hdef
  obtain ⟨h0, hh0, hdef⟩ := bind_eq_ok hdef
  obtain ⟨p0, hp0, hdef⟩ := bind_eq_ok hdef
  have eq := Result.ok_injective hdef
  have hhe : h0 = s.hints.heads := congrArg scope_backend.TermHints.heads eq
  have hpe : p0 = s.hints.previous := congrArg scope_backend.TermHints.previous eq
  subst hhe hpe
  obtain ⟨hf1, hu1, -, -, -, hlu1⟩ := interner_default_spec hh0
  obtain ⟨hf2, hu2, -, -, -, hlu2⟩ := interner_default_spec hp0
  exact {
    headsFlat := hf1
    headsUndo := hu1
    prevFlat := hf2
    prevUndo := hu2
    maps := (HintMapsOK.empty (termLen s) _ s.hints.min_id).congr rfl (fun _ _ _ h => h) le_rfl hlu1 hlu2
    baseChains := fun hpos => by simp [hbl] at hpos
  }

theorem HintChainsOK.of_arenas_extend {s s' : scope_backend.Storage}
    (hc : HintChainsOK s) (hw : TermStoreWF s') (hx : TermArenasExtend s s')
    (hh : s'.hints = s.hints) (hbl : s'.base_len = s.base_len) :
    HintChainsOK s' := by
  have hlenLe : termLen s ≤ termLen s' := hx.packedLen
  have hfp : ∀ id w, id.val < termLen s →
      scope_backend.Storage.fingerprint_packed s id = ok w →
      scope_backend.Storage.fingerprint_packed s' id = ok w :=
    fun _ _ _ hf => fingerprint_packed_mono hx hw hf
  exact {
    headsFlat := hh ▸ hc.headsFlat
    headsUndo := hh ▸ hc.headsUndo
    prevFlat := hh ▸ hc.prevFlat
    prevUndo := hh ▸ hc.prevUndo
    maps := hh ▸ hc.maps.mono hlenLe hfp le_rfl
    baseChains := fun hpos => by
      rw [hh, hbl] at hpos ⊢
      obtain ⟨p1, p2, p3, hm⟩ := hc.baseChains hpos
      exact ⟨p1, p2, p3, hm.mono le_rfl (fun _ _ _ hf => fingerprint_packed_mono hx hw hf) le_rfl⟩
  }

theorem HintChainsOK.of_insert {s s1 s' : scope_backend.Storage} {tag id : U32} {hash : U64}
    {th : scope_backend.TermHints}
    (hc : HintChainsOK s) (hw1 : TermStoreWF s1) (hx : TermArenasExtend s s1)
    (hge : termLen s ≤ id.val) (hlt : id.val < termLen s1)
    (hh1 : s1.hints = s.hints) (hbl1 : s1.base_len = s.base_len)
    (hfpNew : scope_backend.Storage.fingerprint_packed s1 id = ok hash)
    (htag : UScalar.cast .U32 hash = tag)
    (hins : scope_backend.TermHints.insert s1.hints tag id = ok th)
    (hs' : s' = { s1 with hints := th }) :
    HintChainsOK s' := by
  subst hs'
  have hfpEq : ∀ x w, scope_backend.Storage.fingerprint_packed { s1 with hints := th } x = ok w ↔
      scope_backend.Storage.fingerprint_packed s1 x = ok w := fun _ _ => Iff.rfl
  unfold scope_backend.TermHints.insert at hins
  rw [hh1] at hins
  obtain ⟨minId', hmin, hins⟩ := bind_eq_ok hins
  have hminLe : minId'.val ≤ s.hints.min_id.val ∧ minId'.val ≤ id.val := by
    split at hmin
    · cases Result.ok_injective hmin
      have : id.val < s.hints.min_id.val := by assumption
      exact ⟨by omega, le_rfl⟩
    · cases Result.ok_injective hmin
      have : ¬ id.val < s.hints.min_id.val := by assumption
      exact ⟨le_rfl, by omega⟩
  rw [interner_get_eq hc.headsFlat tag, bind_ok] at hins
  have hmax : id.val < U32.max := by
    have := hw1.packedBound
    simp only [termLen] at hlt
    omega
  have hfpMono : ∀ x w, x.val < termLen s →
      scope_backend.Storage.fingerprint_packed s x = ok w →
      scope_backend.Storage.fingerprint_packed { s1 with hints := th } x = ok w :=
    fun _ _ _ hf => fingerprint_packed_mono hx hw1 hf
  cases hOld : internerLookup s.hints.heads tag with
  | none =>
    rw [hOld] at hins
    obtain ⟨h1, hh1', hins⟩ := bind_eq_ok hins
    cases Result.ok_injective hins
    obtain ⟨hf1, hu1, hpr1, hlu1, hbase1⟩ := interner_insert_spec hc.headsFlat hc.headsUndo hh1'
    have hmaps := hc.maps.insert hge hlt hmax hfpMono hfpNew htag hminLe.1 hminLe.2
    simp only [hOld] at hmaps
    exact {
      headsFlat := hf1
      headsUndo := hu1
      prevFlat := hc.prevFlat
      prevUndo := hc.prevUndo
      maps := hmaps.congr rfl (fun _ _ _ hf => hf) le_rfl hlu1 (fun _ => rfl)
      baseChains := fun hpos => by
        rw [hbl1] at hpos ⊢
        obtain ⟨p1, p2, p3, hm⟩ := hc.baseChains hpos
        refine ⟨p1, by rw [hpr1]; exact p2, p3, ?_⟩
        rw [hbase1 p2]
        exact hm.mono le_rfl (fun _ _ _ hf => fingerprint_packed_mono hx hw1 hf) hminLe.1
    }
  | some older =>
    rw [hOld] at hins
    obtain ⟨p1, hp1', hins⟩ := bind_eq_ok hins
    obtain ⟨h1, hh1', hins⟩ := bind_eq_ok hins
    cases Result.ok_injective hins
    obtain ⟨hfp1, hup1, hprp1, hlup1, hbasep1⟩ := interner_insert_spec hc.prevFlat hc.prevUndo hp1'
    obtain ⟨hfh1, huh1, hprh1, hluh1, hbaseh1⟩ := interner_insert_spec hc.headsFlat hc.headsUndo hh1'
    have hmaps := hc.maps.insert hge hlt hmax hfpMono hfpNew htag hminLe.1 hminLe.2
    simp only [hOld] at hmaps
    exact {
      headsFlat := hfh1
      headsUndo := huh1
      prevFlat := hfp1
      prevUndo := hup1
      maps := hmaps.congr rfl (fun _ _ _ hf => hf) le_rfl hluh1 hlup1
      baseChains := fun hpos => by
        rw [hbl1] at hpos ⊢
        obtain ⟨q1, q2, q3, hm⟩ := hc.baseChains hpos
        refine ⟨q1, by rw [hprh1]; exact q2, by rw [hprp1]; exact q3, ?_⟩
        rw [hbaseh1 q2, hbasep1 q3]
        exact hm.mono le_rfl (fun _ _ _ hf => fingerprint_packed_mono hx hw1 hf) hminLe.1
    }

theorem HintChainsOK.of_freeze {s s' : scope_backend.Storage}
    (hc : HintChainsOK s) (hw' : TermStoreWF s')
    (hx : TermArenasExtend s s') (hlen : termLen s' = termLen s)
    (hbl : s'.base_len = s.base_len) (hmin : s'.hints.min_id = s.hints.min_id)
    (hpriv : s'.hints.private = s.hints.private)
    (hfH : verified_interner.Interner.freeze U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.marker.CopyU32 core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord s.hints.heads = ok (true, s'.hints.heads))
    (hfP : verified_interner.Interner.freeze U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.marker.CopyU32 core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord s.hints.previous = ok (true, s'.hints.previous)) :
    HintChainsOK s' := by
  obtain ⟨hf1, hu1, hpr1, -, hlu1, hEq1⟩ := interner_freeze_spec hc.headsFlat hc.headsUndo hfH
  obtain ⟨hf2, hu2, hpr2, -, hlu2, hEq2⟩ := interner_freeze_spec hc.prevFlat hc.prevUndo hfP
  exact {
    headsFlat := hf1
    headsUndo := hu1
    prevFlat := hf2
    prevUndo := hu2
    maps := hc.maps.congr hlen.symm (fun _ _ _ hf => fingerprint_packed_mono hx hw' hf)
      (by rw [hmin]) hlu1 hlu2
    baseChains := fun hpos => by
      rw [hbl] at hpos ⊢
      obtain ⟨p1, p2, p3, hm⟩ := hc.baseChains hpos
      rw [hEq1 p2, hEq2 p3, hpriv, hmin]
      exact ⟨p1, p2, p3, hm.mono le_rfl (fun _ _ _ hf => fingerprint_packed_mono hx hw' hf) le_rfl⟩
  }

theorem HintChainsOK.of_fork_leased {s fork owner : scope_backend.Storage}
    {lease : scope_backend.HintsLease}
    (hc : HintChainsOK s)
    (hwF : TermStoreWF fork) (hxF : TermArenasExtend s fork) (hlenF : termLen fork = termLen s)
    (hblF : fork.base_len.val = termLen s)
    (hwO : TermStoreWF owner) (hxO : TermArenasExtend s owner) (hlenO : termLen owner = termLen s)
    (hblO : owner.base_len = s.base_len)
    (hfork : scope_backend.TermHints.fork_leased s.hints = ok ((fork.hints, lease), owner.hints)) :
    HintChainsOK fork ∧ HintChainsOK owner := by
  unfold scope_backend.TermHints.fork_leased at hfork
  obtain ⟨⟨⟨hF, _⟩, hO⟩, hh, hfork⟩ := bind_eq_ok hfork
  obtain ⟨⟨⟨pF, _⟩, pO⟩, hp, hfork⟩ := bind_eq_ok hfork
  obtain ⟨hpair, hOwnEq⟩ := Prod.mk.inj (Result.ok_injective hfork)
  obtain ⟨hForkEq, -⟩ := Prod.mk.inj hpair
  obtain ⟨htNilH, hprH, hFbH, hFtH, hFprH, hObH, hOtH, hOprH⟩ := interner_fork_leased_spec hh
  obtain ⟨htNilP, hprP, hFbP, hFtP, hFprP, hObP, hOtP, hOprP⟩ := interner_fork_leased_spec hp
  have hFH : fork.hints.heads = hF := by rw [← hForkEq]
  have hFP : fork.hints.previous = pF := by rw [← hForkEq]
  have hFmin : fork.hints.min_id = s.hints.min_id := by rw [← hForkEq]
  have hFpriv : fork.hints.private = true := by rw [← hForkEq]
  have hOH : owner.hints.heads = hO := by rw [← hOwnEq]
  have hOP : owner.hints.previous = pO := by rw [← hOwnEq]
  have hOmin : owner.hints.min_id = s.hints.min_id := by rw [← hOwnEq]
  have hOpriv : owner.hints.private = s.hints.private := by rw [← hOwnEq]
  have hluF_H : ∀ k, internerLookup fork.hints.heads k = internerLookup s.hints.heads k := fun k => by
    rw [hFH]
    simp [internerLookup, hFbH, hFtH, htNilH, KernelModel.FiniteMap.lookup]
  have hluF_P : ∀ n, internerLookup fork.hints.previous n = internerLookup s.hints.previous n := fun n => by
    rw [hFP]
    simp [internerLookup, hFbP, hFtP, htNilP, KernelModel.FiniteMap.lookup]
  have hluB_H : ∀ k, fork.hints.heads.base.local.contents.lookup k = internerLookup s.hints.heads k := fun k => by
    rw [hFH, hFbH]
    simp [internerLookup, htNilH, KernelModel.FiniteMap.lookup]
  have hluB_P : ∀ n, fork.hints.previous.base.local.contents.lookup n = internerLookup s.hints.previous n := fun n => by
    rw [hFP, hFbP]
    simp [internerLookup, htNilP, KernelModel.FiniteMap.lookup]
  have hluO_H : ∀ k, internerLookup owner.hints.heads k = internerLookup s.hints.heads k := fun k => by
    rw [hOH]; simp [internerLookup, hObH, hOtH]
  have hluO_P : ∀ n, internerLookup owner.hints.previous n = internerLookup s.hints.previous n := fun n => by
    rw [hOP]; simp [internerLookup, hObP, hOtP]
  refine ⟨?_, ?_⟩
  · exact {
      headsFlat := by rw [hFH, hFbH]; exact hc.headsFlat
      headsUndo := by rw [hFH, hFbH]; exact hc.headsUndo
      prevFlat := by rw [hFP, hFbP]; exact hc.prevFlat
      prevUndo := by rw [hFP, hFbP]; exact hc.prevUndo
      maps := hc.maps.congr hlenF.symm (fun _ _ _ hf => fingerprint_packed_mono hxF hwF hf)
        (by rw [hFmin]) hluF_H hluF_P
      baseChains := fun _ => ⟨hFpriv, by rw [hFH]; exact hFprH, by rw [hFP]; exact hFprP,
        hc.maps.congr hblF.symm (fun _ _ _ hf => fingerprint_packed_mono hxF hwF hf)
          (by rw [hFmin]) hluB_H hluB_P⟩
    }
  · exact {
      headsFlat := by rw [hOH, hObH]; exact hc.headsFlat
      headsUndo := by rw [hOH, hObH]; exact hc.headsUndo
      prevFlat := by rw [hOP, hObP]; exact hc.prevFlat
      prevUndo := by rw [hOP, hObP]; exact hc.prevUndo
      maps := hc.maps.congr hlenO.symm (fun _ _ _ hf => fingerprint_packed_mono hxO hwO hf)
        (by rw [hOmin]) hluO_H hluO_P
      baseChains := fun hpos => by
        rw [hblO] at hpos ⊢
        obtain ⟨p1, p2, p3, hm⟩ := hc.baseChains hpos
        refine ⟨hOpriv ▸ p1, by rw [hOH, hOprH]; exact p2, by rw [hOP, hOprP]; exact p3, ?_⟩
        rw [hOH, hObH, hOP, hObP, hOmin]
        exact hm.mono le_rfl (fun _ _ _ hf => fingerprint_packed_mono hxO hwO hf) le_rfl
    }

theorem HintChainsOK.of_retire {s s' : scope_backend.Storage} {lease : scope_backend.HintsLease}
    (hc : HintChainsOK s) (hw' : TermStoreWF s')
    (hx : TermArenasExtend s s') (hlen : termLen s' = termLen s)
    (hbl : s'.base_len = s.base_len)
    (hret : scope_backend.TermHints.retire s.hints lease = ok s'.hints) :
    HintChainsOK s' := by
  unfold scope_backend.TermHints.retire at hret
  obtain ⟨h1, hh, hret⟩ := bind_eq_ok hret
  obtain ⟨p1, hp, hret⟩ := bind_eq_ok hret
  have hEq := Result.ok_injective hret
  obtain ⟨hbH, htH, hprH⟩ := interner_retire_spec hh
  obtain ⟨hbP, htP, hprP⟩ := interner_retire_spec hp
  have hH : s'.hints.heads = h1 := by rw [← hEq]
  have hP : s'.hints.previous = p1 := by rw [← hEq]
  have hmin : s'.hints.min_id = s.hints.min_id := by rw [← hEq]
  have hpriv : s'.hints.private = s.hints.private := by rw [← hEq]
  exact {
    headsFlat := by rw [hH, hbH]; exact hc.headsFlat
    headsUndo := by rw [hH, hbH]; exact hc.headsUndo
    prevFlat := by rw [hP, hbP]; exact hc.prevFlat
    prevUndo := by rw [hP, hbP]; exact hc.prevUndo
    maps := hc.maps.congr hlen.symm (fun _ _ _ hf => fingerprint_packed_mono hx hw' hf)
      (by rw [hmin]) (fun k => by rw [hH]; simp [internerLookup, hbH, htH])
      (fun n => by rw [hP]; simp [internerLookup, hbP, htP])
    baseChains := fun hpos => by
      rw [hbl] at hpos ⊢
      obtain ⟨q1, q2, q3, hm⟩ := hc.baseChains hpos
      refine ⟨hpriv ▸ q1, by rw [hH, hprH]; exact q2, by rw [hP, hprP]; exact q3, ?_⟩
      rw [hH, hbH, hP, hbP, hmin]
      exact hm.mono le_rfl (fun _ _ _ hf => fingerprint_packed_mono hx hw' hf) le_rfl
  }

/-! ### 6. Rewind helpers (`clear_all_if_above`, `pop`, `rewind_loop`) -/

theorem clear_all_if_above_spec {s : scope_backend.Storage} {cp : Usize} {th : scope_backend.TermHints}
    (hc : HintChainsOK s)
    (h : scope_backend.TermHints.clear_all_if_above s.hints cp = ok (true, th)) :
    th.heads.base.flat = none ∧ th.heads.base.undo = none ∧
    th.previous.base.flat = none ∧ th.previous.base.undo = none ∧
    th.private = false ∧ s.base_len.val = 0 ∧
    ∀ k, internerLookup th.heads k = none ∧ internerLookup th.previous k = none := by
  unfold scope_backend.TermHints.clear_all_if_above at h
  by_cases hp : s.hints.private = true
  · simp only [hp, ↓reduceIte] at h; cases (Prod.mk.inj (Result.ok_injective h)).1
  · have hpf : s.hints.private = false := Bool.eq_false_iff.mpr hp
    have hbl0 : s.base_len.val = 0 := by
      by_contra hne
      have hpos : s.base_len.val > 0 := Nat.pos_of_ne_zero hne
      exact absurd (hc.baseChains hpos).1 (by simp [hpf])
    simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b1, -, h⟩ := bind_eq_ok h
    cases b1 with
    | true => cases (Prod.mk.inj (Result.ok_injective h)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b2, -, h⟩ := bind_eq_ok h
      cases b2 with
      | true => cases (Prod.mk.inj (Result.ok_injective h)).1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
        by_cases hlt : UScalar.cast .Usize s.hints.min_id < cp
        · simp only [hlt, ↓reduceIte] at h; cases (Prod.mk.inj (Result.ok_injective h)).1
        · simp only [hlt, ↓reduceIte] at h
          by_cases hne : (s.hints.min_id != core.num.U32.MAX) = true
          · simp only [hne, ↓reduceIte] at h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            obtain ⟨hf1, hu1, -, -, -, hlu1⟩ := interner_default_spec hi1
            obtain ⟨hf2, hu2, -, -, -, hlu2⟩ := interner_default_spec hi2
            exact ⟨hf1, hu1, hf2, hu2, hpf, hbl0, fun k => ⟨hlu1 k, hlu2 k⟩⟩
          · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            have hmax : s.hints.min_id.val = U32.max := by
              have hEq : s.hints.min_id = core.num.U32.MAX := by simpa [bne] using hne
              rw [hEq]; rfl
            refine ⟨hc.headsFlat, hc.headsUndo, hc.prevFlat, hc.prevUndo, hpf, hbl0, fun k => ⟨?_, ?_⟩⟩
            · cases hk : internerLookup s.hints.heads k with
              | none => rfl
              | some n => have := hc.maps.headsMin k n hk; omega
            · cases hk : internerLookup s.hints.previous k with
              | none => rfl
              | some p => have := hc.maps.prevMin k p hk; omega

theorem termHints_pop_spec {s : scope_backend.Storage} {tag id : U32} {hash : U64}
    {th : scope_backend.TermHints}
    (hflatH : s.hints.heads.base.flat = none) (hundoH : s.hints.heads.base.undo = none)
    (hflatP : s.hints.previous.base.flat = none) (hundoP : s.hints.previous.base.undo = none)
    (hmaps : HintMapsOK (id.val + 1)
      (fun h w => scope_backend.Storage.fingerprint_packed s h = ok w)
      s.hints.min_id (internerLookup s.hints.heads) (internerLookup s.hints.previous))
    (hfp : scope_backend.Storage.fingerprint_packed s id = ok hash)
    (htag : UScalar.cast .U32 hash = tag)
    (hpop : scope_backend.TermHints.pop s.hints tag id = ok (true, th)) :
    th.heads.base.flat = none ∧ th.heads.base.undo = none ∧
    th.previous.base.flat = none ∧ th.previous.base.undo = none ∧
    th.min_id = s.hints.min_id ∧ th.private = s.hints.private ∧
    th.heads.private = s.hints.heads.private ∧ th.previous.private = s.hints.previous.private ∧
    (s.hints.heads.private = true → th.heads.base = s.hints.heads.base) ∧
    (s.hints.previous.private = true → th.previous.base = s.hints.previous.base) ∧
    HintMapsOK id.val (fun h w => scope_backend.Storage.fingerprint_packed s h = ok w)
      th.min_id (internerLookup th.heads) (internerLookup th.previous) := by
  have hDet : ∀ x w1 w2, scope_backend.Storage.fingerprint_packed s x = ok w1 →
      scope_backend.Storage.fingerprint_packed s x = ok w2 → w1 = w2 := fun _ _ _ h1 h2 =>
    Result.ok_injective (h1.symm.trans h2)
  have hpopMaps := hmaps.pop hDet hfp htag
  unfold scope_backend.TermHints.pop at hpop
  rw [interner_get_eq hflatH tag, bind_ok] at hpop
  obtain ⟨b, hb, hpop⟩ := bind_eq_ok hpop
  have hbEq : b = decide (internerLookup s.hints.heads tag ≠ some id) := by
    unfold core.cmp.PartialEq.ne.trait_default
      core.option.Option.Insts.CoreCmpPartialEqOption
      core.cmp.PartialEqShared core.cmp.PartialEqU32 at hb
    cases internerLookup s.hints.heads tag with
    | none => simp at hb; cases Result.ok_injective hb; rfl
    | some v => simp at hb; cases Result.ok_injective hb; simp
  subst hbEq
  by_cases hHit : internerLookup s.hints.heads tag = some id
  · have hneF : decide (internerLookup s.hints.heads tag ≠ some id) = false := by simp [hHit]
    simp only [hneF, Bool.false_eq_true, ↓reduceIte] at hpop
    rw [interner_get_eq hflatP id, bind_ok] at hpop
    cases hPrev : internerLookup s.hints.previous id with
    | none =>
      rw [hPrev] at hpop
      obtain ⟨⟨b1, h1⟩, hrem, hpop⟩ := bind_eq_ok hpop
      obtain ⟨hb1, rfl⟩ := Prod.mk.inj (Result.ok_injective hpop)
      subst hb1
      obtain ⟨hf1, hu1, hpr1, hlu1, hbase1⟩ := interner_remove_exact_spec hflatH hundoH hrem
      simp only [hHit, ↓reduceIte, hPrev] at hpopMaps
      exact ⟨hf1, hu1, hflatP, hundoP, rfl, rfl, hpr1, rfl, hbase1, fun _ => rfl,
        hpopMaps.congr rfl (fun _ _ _ hf => hf) le_rfl hlu1 (fun _ => rfl)⟩
    | some older =>
      rw [hPrev] at hpop
      obtain ⟨h1, hins, hpop⟩ := bind_eq_ok hpop
      obtain ⟨⟨b1, p1⟩, hrem, hpop⟩ := bind_eq_ok hpop
      obtain ⟨hb1, rfl⟩ := Prod.mk.inj (Result.ok_injective hpop)
      subst hb1
      obtain ⟨hfH, huH, hprH, hluH, hbaseH⟩ := interner_insert_spec hflatH hundoH hins
      obtain ⟨hfP, huP, hprP, hluP, hbaseP⟩ := interner_remove_exact_spec hflatP hundoP hrem
      simp only [hHit, ↓reduceIte, hPrev] at hpopMaps
      exact ⟨hfH, huH, hfP, huP, rfl, rfl, hprH, hprP, hbaseH, hbaseP,
        hpopMaps.congr rfl (fun _ _ _ hf => hf) le_rfl hluH hluP⟩
  · have hneT : decide (internerLookup s.hints.heads tag ≠ some id) = true := by simp [hHit]
    simp only [hneT, ↓reduceIte] at hpop
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hpop)
    simp only [hHit, ↓reduceIte] at hpopMaps
    exact ⟨hflatH, hundoH, hflatP, hundoP, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, hpopMaps⟩

theorem rewind_loop_hints_spec (sc : scope_backend.StorageCheckpoint) (keep : Usize) :
    ∀ (s s' : scope_backend.Storage) (id : Usize),
      id.val ≤ termLen s → termLen s ≤ U32.max →
      s.hints.heads.base.flat = none → s.hints.heads.base.undo = none →
      s.hints.previous.base.flat = none → s.hints.previous.base.undo = none →
      HintMapsOK id.val (fun h w => scope_backend.Storage.fingerprint_packed s h = ok w)
        s.hints.min_id (internerLookup s.hints.heads) (internerLookup s.hints.previous) →
      scope_backend.Storage.rewind_loop s sc keep id = ok (Sum.inr s') →
      s'.hints.heads.base.flat = none ∧ s'.hints.heads.base.undo = none ∧
      s'.hints.previous.base.flat = none ∧ s'.hints.previous.base.undo = none ∧
      s'.hints.min_id = s.hints.min_id ∧ s'.hints.private = s.hints.private ∧
      s'.hints.heads.private = s.hints.heads.private ∧ s'.hints.previous.private = s.hints.previous.private ∧
      (s.hints.heads.private = true → s'.hints.heads.base = s.hints.heads.base) ∧
      (s.hints.previous.private = true → s'.hints.previous.base = s.hints.previous.base) ∧
      HintMapsOK (min id.val sc.packed.val)
        (fun h w => scope_backend.Storage.fingerprint_packed s h = ok w)
        s'.hints.min_id (internerLookup s'.hints.heads) (internerLookup s'.hints.previous) := by
  partial_induct scope_backend.Storage.rewind_loop
  intro loop ih s s' id hidLe hbound hfh huh hfp hup hmaps h
  by_cases hgt : id > sc.packed
  · simp only [hgt, ↓reduceIte, lift, bind_ok] at h
    have hgtv : sc.packed.val < id.val := hgt
    have hid1v : (id.wrapping_sub 1#usize).val = id.val - 1 :=
      Leap.Refinement.Models.uscalar_wrapping_sub_val id 1#usize (by omega)
    have hcastv : (UScalar.cast .U32 (id.wrapping_sub 1#usize)).val = id.val - 1 := by
      have : (id.wrapping_sub 1#usize).val < 2 ^ 32 := by omega
      have hval : (UScalar.cast .U32 (id.wrapping_sub 1#usize)).val = (id.wrapping_sub 1#usize).val % 2 ^ 32 := by
        scalar_tac
      rw [hval, Nat.mod_eq_of_lt this, hid1v]
    obtain ⟨hash, hhash, h⟩ := bind_eq_ok h
    obtain ⟨⟨b, th⟩, hpop, h⟩ := bind_eq_ok h
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases Result.ok_injective h
    | true =>
      simp only [↓reduceIte] at h
      have hmapsSucc : HintMapsOK ((UScalar.cast .U32 (id.wrapping_sub 1#usize)).val + 1)
          (fun h w => scope_backend.Storage.fingerprint_packed s h = ok w)
          s.hints.min_id (internerLookup s.hints.heads) (internerLookup s.hints.previous) := by
        rw [hcastv, Nat.sub_add_cancel (by omega)]
        exact hmaps
      obtain ⟨hfH1, huH1, hfP1, huP1, hmin1, hpr1, hprH1, hprP1, hbaseH1, hbaseP1, hmaps1⟩ :=
        termHints_pop_spec hfh huh hfp hup hmapsSucc hhash rfl hpop
      have hmaps1' : HintMapsOK (id.wrapping_sub 1#usize).val
          (fun h w => scope_backend.Storage.fingerprint_packed { s with hints := th } h = ok w)
          th.min_id (internerLookup th.heads) (internerLookup th.previous) := by
        rw [hid1v, ← hcastv]; exact hmaps1
      obtain ⟨hfH2, huH2, hfP2, huP2, hmin2, hpr2, hprH2, hprP2, hbaseH2, hbaseP2, hmaps2⟩ :=
        ih { s with hints := th } s' (id.wrapping_sub 1#usize) (by show (id.wrapping_sub 1#usize).val ≤ termLen s; omega)
          hbound hfH1 huH1 hfP1 huP1 hmaps1' h
      have hminEq : min (id.wrapping_sub 1#usize).val sc.packed.val = min id.val sc.packed.val := by omega
      refine ⟨hfH2, huH2, hfP2, huP2, hmin2.trans hmin1, hpr2.trans hpr1, hprH2.trans hprH1,
        hprP2.trans hprP1, fun hp => (hbaseH2 (hprH1 ▸ hp)).trans (hbaseH1 hp),
        fun hp => (hbaseP2 (hprP1 ▸ hp)).trans (hbaseP1 hp), ?_⟩
      rw [← hminEq]
      exact hmaps2
  · simp only [hgt, ↓reduceIte] at h
    cases Result.ok_injective h
    have hle : id.val ≤ sc.packed.val := by
      have : ¬ sc.packed.val < id.val := hgt
      omega
    have hminEq : min id.val sc.packed.val = id.val := Nat.min_eq_left hle
    exact ⟨hfh, huh, hfp, hup, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, hminEq.symm ▸ hmaps⟩

end Layered.Terms
