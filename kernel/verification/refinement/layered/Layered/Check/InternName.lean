import Layered.Check.FreshEngine
import Layered.Check.InputShape

/-!
# Interning Names

`Environment::intern_name` (`env.rs:450-493`) finds a structural key in the interning table or gives
it a fresh name: the key is appended to the key arena, its display text to the name arena, and any previously unseen
display text to the name map.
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
  if pre = 0#u32 then ok a
  else do
    let i1 ← lift (UScalar.cast .Usize pre)
    let «prefix» ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev.names i1
    let s1 ← lift (alloc.sync.Arc.deref «prefix»)
    let i2 ← core.str.Str.len s1
    let i3 ← lift (i2.wrapping_add 1#usize)
    let s2 ← lift (alloc.sync.Arc.deref a)
    let i4 ← core.str.Str.len s2
    let i5 ← lift (i3.wrapping_add i4)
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

/-- The name tables a flush keeps once the ingest tables are released: `NameTablesOK` without the interning
table, which a flush never reads. -/
def FlushNameTablesOK (ev : env.Environment) : Prop :=
  InMemoryArenaWF ev.names ∧ InMemoryArenaWF ev.name_keys ∧ arenaLen ev.names = arenaLen ev.name_keys ∧
    arenaCell ev.name_keys 0 = some .Root ∧ arenaCell ev.names 0 = some (toStr "") ∧
    (∀ q n, nameGet ev q = ok (some n) → arenaCell ev.names n.val = some q) ∧
    (∀ (i : Nat) k, 0 < i → arenaCell ev.name_keys i = some k →
      ∃ d, keyDisplay ev k = ok (some d) ∧ arenaCell ev.names i = some d)

theorem NameTablesOK.flush {ev : env.Environment} (h : NameTablesOK ev) : FlushNameTablesOK ev :=
  let ⟨h1, h2, h3, h4, h5, h6, _, _, h9⟩ := h
  ⟨h1, h2, h3, h4, h5, h6, h9⟩

/-- The name tables of an environment whose flush tables hold, with the interning table and the name keys of an
environment whose name tables hold. -/
theorem NameTablesOK.of_flush {ev ev' : env.Environment} (h' : FlushNameTablesOK ev') (h : NameTablesOK ev)
    (hi : ev'.name_intern = ev.name_intern) (hk : ∀ k, arenaCell ev'.name_keys k = arenaCell ev.name_keys k) :
    NameTablesOK ev' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h9⟩ := h'
  obtain ⟨-, -, -, -, -, -, h7, h8, -⟩ := h
  have hig : ∀ k, internGet ev' k = internGet ev k := fun k => by unfold internGet; rw [hi]
  exact ⟨h1, h2, h3, h4, h5, h6, fun k n hq => by rw [hk]; exact h7 k n (hig k ▸ hq),
    fun i k hc => by rw [hk] at hc; obtain ⟨n, hn, hq⟩ := h8 i k hc; exact ⟨n, hn, (hig k).trans hq⟩, h9⟩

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


theorem name_map_mut_eq {ev : env.Environment} {m : storage.Map (alloc.sync.Arc Str) U32}
    {back : storage.Map (alloc.sync.Arc Str) U32 → env.Environment}
    (h : env.Environment.name_map_mut ev = ok (m, back)) :
    m = alloc.sync.Arc.deref ev.name_map ∧ ∀ m', (back m').name_map = m' ∧ (back m').names = ev.names ∧
      (back m').name_keys = ev.name_keys ∧ (back m').name_intern = ev.name_intern := by
  unfold env.Environment.name_map_mut at h
  obtain ⟨⟨i, i1⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨m0, mb⟩, hmm, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold alloc.sync.Arc.make_mut at hmm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmm)
  exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

theorem joinDisplay_ext_fun {ev ev' : env.Environment} (hw : InMemoryArenaWF ev.names)
    (hw' : InMemoryArenaWF ev'.names) (hx : ArenaExtends ev.names ev'.names) {pre : U32}
    {a d : alloc.sync.Arc Str} (h : joinDisplay ev pre a = ok d) : joinDisplay ev' pre = joinDisplay ev pre := by
  funext a'
  unfold joinDisplay at h ⊢
  split at h
  · rename_i h0
    simp only [h0, ↓reduceIte]
  · rename_i h0
    simp only [h0, ↓reduceIte]
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨p, hp, -⟩ := bind_eq_ok h
    simp only [hi1, bind_ok]
    rw [arena_index_of_cell hw' (hx _ _ (arena_index_cell hw hp)), hp]

theorem keyDisplay_extend {ev ev' : env.Environment} (hw : InMemoryArenaWF ev.names)
    (hw' : InMemoryArenaWF ev'.names) (hx : ArenaExtends ev.names ev'.names) {k : env.NameKey}
    {d : alloc.sync.Arc Str} (h : keyDisplay ev k = ok (some d)) : keyDisplay ev' k = ok (some d) := by
  cases k with
  | Root => simp [keyDisplay] at h
  | Str pre part =>
    simp only [keyDisplay] at h ⊢
    obtain ⟨s1, hs1, h1⟩ := bind_eq_ok h
    obtain ⟨b, hb, h1⟩ := bind_eq_ok h1
    obtain ⟨a, ha, h1⟩ := bind_eq_ok h1
    obtain ⟨d', hd, -⟩ := bind_eq_ok h1
    rw [joinDisplay_ext_fun hw hw' hx hd]
    exact h
  | Num pre i1 =>
    simp only [keyDisplay] at h ⊢
    obtain ⟨t, ht, h1⟩ := bind_eq_ok h
    obtain ⟨t1, ht1, h1⟩ := bind_eq_ok h1
    obtain ⟨a, ha, h1⟩ := bind_eq_ok h1
    obtain ⟨d', hd, -⟩ := bind_eq_ok h1
    rw [joinDisplay_ext_fun hw hw' hx hd]
    exact h

/-- Interning a key the table lacks under the next name, appending the key and its display text to the
arenas and the text to the name map, keeps the name tables consistent; only the display text's
lookup changes. -/
theorem intern_fresh_tables {ev ev' : env.Environment} (hnt : NameTablesOK ev) {key : env.NameKey} {n : U32}
    {display : alloc.sync.Arc Str} {a : verified_arena.Arena env.NameKey}
    {a2 : verified_arena.Arena (alloc.sync.Arc Str)}
    (hfresh : n.val = arenaLen ev.names) (hb : arenaLen ev.names < Usize.max)
    (hkd : keyDisplay ev key = ok (some display)) (hnone : internGet ev key = ok none)
    (ha : verified_arena.Arena.push ev.name_keys key = ok a)
    (ha2 : verified_arena.Arena.push ev.names display = ok a2)
    (hn' : ev'.names = a2) (hk' : ev'.name_keys = a)
    (hig : ∀ k, internGet ev' k = if k = key then ok (some n) else internGet ev k)
    (hng : ∀ q, nameGet ev' q = nameGet ev q ∨ q = display ∧ nameGet ev' q = ok (some n)) :
    NameTablesOK ev' ∧ (∀ q, nameGet ev' q = nameGet ev q ∨ ∃ d, keyDisplay ev key = ok (some d) ∧ q = d ∧ nameGet ev' q = ok (some n)) ∧
      arenaCell ev'.name_keys n.val = some key ∧ ArenaExtends ev.name_keys ev'.name_keys := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hnt
  obtain ⟨wN, xN, lN, cN, oN⟩ := arena_push_spec h1 hb ha2
  obtain ⟨wK, xK, lK, cK, oK⟩ := arena_push_spec h2 (by rw [← h3]; exact hb) ha
  refine ⟨⟨by rw [hn']; exact wN, by rw [hk']; exact wK, by rw [hn', hk', lN, lK, h3],
    by rw [hk']; exact xK _ _ h4, by rw [hn']; exact xN _ _ h5, fun q m hq => ?_, fun k m hq => ?_,
    fun i k hc => ?_, fun i k hi0 hc => ?_⟩, fun q => ?_, by rw [hk', hfresh, h3, cK], by rw [hk']; exact xK⟩
  · rw [hn']
    rcases hng q with same | ⟨rfl, fresh⟩
    · exact xN _ _ (h6 q m (same.symm.trans hq))
    · rw [fresh] at hq
      cases Option.some.inj (Result.ok_injective hq)
      rw [hfresh, cN]
  · rw [hig] at hq
    rw [hk']
    split_ifs at hq with hkk
    · cases Result.ok_injective hq
      rw [hfresh, h3, cK, hkk]
    · exact xK _ _ (h7 k m hq)
  · rw [hk'] at hc
    by_cases hi : i = arenaLen ev.name_keys
    · subst hi
      rw [cK] at hc
      cases hc
      exact ⟨n, by rw [hfresh, h3], by rw [hig, ite_eq_left_of_eq_true _ _ (eq_self _)]⟩
    · rw [oK i hi] at hc
      obtain ⟨m, hmv, hm⟩ := h8 i k hc
      have hne : k ≠ key := fun he => by rw [he, hnone] at hm; simp at hm
      exact ⟨m, hmv, by rw [hig, ite_eq_right_of_eq_false _ _ (eq_false hne)]; exact hm⟩
  · rw [hk'] at hc
    by_cases hi : i = arenaLen ev.name_keys
    · subst hi
      rw [cK] at hc
      cases hc
      refine ⟨display, keyDisplay_extend h1 (by rw [hn']; exact wN) (by rw [hn']; exact xN) hkd, ?_⟩
      rw [hn', ← h3, cN]
    · rw [oK i hi] at hc
      obtain ⟨d, hd, hcd⟩ := h9 i k hi0 hc
      exact ⟨d, keyDisplay_extend h1 (by rw [hn']; exact wN) (by rw [hn']; exact xN) hd,
        by rw [hn']; exact xN _ _ hcd⟩
  · exact (hng q).imp_right fun ⟨eq, hm⟩ => ⟨display, hkd, eq, hm⟩

#print axioms intern_fresh_tables


/-- `Environment::intern_name` (`env.rs:450-493`) on consistent name tables keeps them consistent; a
text's lookup changes only for the key's display text. -/
private theorem intern_name_spec {ev ev' : env.Environment} {key : env.NameKey} {n : U32} (hnt : NameTablesOK ev)
    (h : env.Environment.intern_name ev key = ok (n, ev')) :
    (NameTablesOK ev' ∧ (∀ q, nameGet ev' q = nameGet ev q ∨ ∃ d, keyDisplay ev key = ok (some d) ∧ q = d ∧ nameGet ev' q = ok (some n)) ∧
      arenaCell ev'.name_keys n.val = some key ∧ ArenaExtends ev.name_keys ev'.name_keys) ∧
      (arenaCell ev.name_keys n.val = some key ∨ ∃ d, keyDisplay ev key = ok (some d)) := by
  unfold env.Environment.intern_name at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨n0, hn0, h⟩ := bind_eq_ok h
  have hilen : i.val = arenaLen ev.names := arena_len_spec hnt.1 hi
  have hfresh : n0.val = arenaLen ev.names := (name_index_val hr hn0).trans hilen
  obtain ⟨⟨e, back⟩, hent, h⟩ := bind_eq_ok h
  cases e with
  | Occupied found =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have oldCell := hnt.2.2.2.2.2.2.1 key found
      (map_get_entry_occupied_val _ _ _ _ _ (fun _ => rfl) lawfulEq_nameKey hent)
    refine ⟨⟨hnt.congr_get rfl rfl rfl fun k => ?_, fun _ => .inl rfl, oldCell,
      ArenaExtends.refl _⟩, .inl oldCell⟩
    unfold internGet
    exact map_get_entry_occupied _ _ _ _ _ _ _ _ lawfulEq_nameKey (f := id) (fun _ => rfl) lawfulEq_nameKey
      hent _ k
  | Vacant entry =>
    obtain ⟨⟨⟨key1, entry1⟩, wkb⟩, hwk, hV⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok hV
    have hkk : key1 = key := map_entry_with_key _ _ _ _ _ nameKey_clone hent hwk
    subst hkk
    have hnone : internGet ev key1 = ok none := map_get_entry_vacant_none _ _ _ _ _ lawfulEq_nameKey hent
    cases s with
    | inr p =>
      cases key1 with
      | Root =>
        obtain ⟨m, -, hm⟩ := hnt.2.2.2.2.2.2.2.1 0 _ hnt.2.2.2.1
        rw [hnone] at hm
        simp at hm
      | Str pre part =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
      | Num pre i1 =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
    | inl t =>
      obtain ⟨key2, pre, part⟩ := t
      have hkd : ∀ d, joinDisplay ev pre part = ok d → keyDisplay ev key1 = ok (some d) ∧ key2 = key1 := by
        intro d hd
        cases key1 with
        | Root => cases Result.ok_injective hs
        | Str pre0 part0 =>
          obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
          obtain ⟨b, hb', hs⟩ := bind_eq_ok hs
          obtain ⟨a, ha, hs⟩ := bind_eq_ok hs
          have heq := Result.ok_injective hs
          simp only [Sum.inl.injEq, Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl, rfl⟩ := heq
          refine ⟨?_, rfl⟩
          rw [hs1] at ha
          simp only [keyDisplay]
          rw [hs1, bind_ok, hb', bind_ok, ha, bind_ok, hd, bind_ok]
        | Num pre0 i0 =>
          obtain ⟨t0, ht0, hs⟩ := bind_eq_ok hs
          obtain ⟨t1, ht1, hs⟩ := bind_eq_ok hs
          obtain ⟨a, ha, hs⟩ := bind_eq_ok hs
          have heq := Result.ok_injective hs
          simp only [Sum.inl.injEq, Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl, rfl⟩ := heq
          refine ⟨?_, rfl⟩
          simp only [keyDisplay]
          rw [ht0, bind_ok, ht1, bind_ok, ha, bind_ok, hd, bind_ok]
      obtain ⟨display, hjd, htail⟩ := bind_eq_ok h
      change joinDisplay ev pre part = ok display at hjd
      obtain ⟨hkd1, hkey⟩ := hkd display hjd
      subst key2
      simp only [lift, bind_ok] at htail
      obtain ⟨_, hguard, hinsert⟩ := bind_eq_ok htail
      have hb : arenaLen ev.names < Usize.max := hfresh ▸ name_index_room (Layered.Terms.massert_ok hguard)
      obtain ⟨entry2, hins, h⟩ := bind_eq_ok hinsert
      obtain ⟨a, ha, h⟩ := bind_eq_ok h
      simp only [alloc.sync.Arc.clone] at h
      obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
      obtain ⟨b, _, h⟩ := bind_eq_ok h
      obtain ⟨-, hgi⟩ := map_get_entry_vacant _ _ _ _ _ _ _ _ nameKey_clone lawfulEq_nameKey
        (B := core.borrow.Borrow.Blanket env.NameKey) (f := id) (fun _ => rfl) lawfulEq_nameKey hent hwk hins
      split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨intern_fresh_tables hnt hfresh hb hkd1 hnone ha ha2 rfl rfl hgi (fun _ => .inl rfl),
          .inr ⟨_, hkd1⟩⟩
      · obtain ⟨⟨m1, nmb⟩, hnm, h⟩ := bind_eq_ok h
        obtain ⟨m2, hmins, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨hm1, hb2⟩ := name_map_mut_eq hnm
        obtain ⟨hmap, hnames, hkeys, hint⟩ := hb2 m2
        refine ⟨intern_fresh_tables hnt hfresh hb hkd1 hnone ha ha2 hnames hkeys (fun k => ?_) (fun q => ?_),
          .inr ⟨_, hkd1⟩⟩
        · unfold internGet
          rw [hint]
          exact hgi k
        · have hmap' : alloc.sync.Arc.deref (nmb m2).name_map = m2 := by rw [hmap]; rfl
          unfold nameGet
          rw [hmap', map_get_insert _ _ _ _ _ _ (core.clone.CloneArc Str) lawfulEq_arcStr
            (B := core.borrow.BorrowArc Str) (f := fun x => x) (fun _ => rfl) lawfulEq_str hmins q, hm1]
          split_ifs with hq
          · exact .inr ⟨hq, rfl⟩
          · exact .inl rfl

theorem intern_name_tables {ev ev' : env.Environment} {key : env.NameKey} {n : U32} (hnt : NameTablesOK ev)
    (h : env.Environment.intern_name ev key = ok (n, ev')) :
    NameTablesOK ev' ∧ (∀ q, nameGet ev' q = nameGet ev q ∨ ∃ d, keyDisplay ev key = ok (some d) ∧ q = d ∧ nameGet ev' q = ok (some n)) ∧
      arenaCell ev'.name_keys n.val = some key ∧ ArenaExtends ev.name_keys ev'.name_keys :=
  (intern_name_spec hnt h).1


/-- Interning either reads an existing key or builds a display in the
predecessor arena. In the latter case the display reads its actual prefix. -/
theorem intern_name_old_or_display {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    (tables : NameTablesOK ev) (run : env.Environment.intern_name ev key = ok (n, ev')) :
    arenaCell ev.name_keys n.val = some key ∨ ∃ display, keyDisplay ev key = ok (some display) :=
  (intern_name_spec tables run).2

#print axioms intern_name_tables

/-- After `Environment::intern_name` each key cell is an old cell or, on a fresh key, the interned key at the
old length, which is the returned name, and whose text the name map answers for; the interning and name maps
keep their flat tables. -/
theorem intern_name_shape {ev ev' : env.Environment} {key : env.NameKey} {n : U32} (hnt : NameTablesOK ev)
    (h : env.Environment.intern_name ev key = ok (n, ev')) :
    (∀ i k, arenaCell ev'.name_keys i = some k →
      arenaCell ev.name_keys i = some k ∨ (i = arenaLen ev.name_keys ∧ n.val = i ∧ k = key ∧
        ∃ d m, arenaCell ev'.names i = some d ∧ nameGet ev' d = ok (some m))) ∧
    ev'.name_intern.flat = ev.name_intern.flat ∧ ev'.name_map.flat = ev.name_map.flat := by
  unfold env.Environment.intern_name at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨n0, hn0, h⟩ := bind_eq_ok h
  have hilen : i.val = arenaLen ev.names := arena_len_spec hnt.1 hi
  have hfresh : n0.val = arenaLen ev.names := (name_index_val hr hn0).trans hilen
  obtain ⟨⟨e, back⟩, hent, h⟩ := bind_eq_ok h
  cases e with
  | Occupied found =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨fun _ _ hk => .inl hk, map_entry_occupied_flat hent, rfl⟩
  | Vacant entry =>
    obtain ⟨⟨⟨key1, entry1⟩, wkb⟩, hwk, hV⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok hV
    have hkk : key1 = key := map_entry_with_key _ _ _ _ _ nameKey_clone hent hwk
    subst hkk
    have hnone : internGet ev key1 = ok none := map_get_entry_vacant_none _ _ _ _ _ lawfulEq_nameKey hent
    cases s with
    | inr p =>
      cases key1 with
      | Root =>
        obtain ⟨m, -, hm⟩ := hnt.2.2.2.2.2.2.2.1 0 _ hnt.2.2.2.1
        rw [hnone] at hm
        simp at hm
      | Str pre part =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
      | Num pre i1 =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
    | inl t =>
      obtain ⟨key2, pre, part⟩ := t
      have hkey : key2 = key1 := by
        cases key1 with
        | Root => cases Result.ok_injective hs
        | Str pre0 part0 =>
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          have heq := Result.ok_injective hs
          simp only [Sum.inl.injEq, Prod.mk.injEq] at heq
          exact heq.1.symm
        | Num pre0 i0 =>
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          have heq := Result.ok_injective hs
          simp only [Sum.inl.injEq, Prod.mk.injEq] at heq
          exact heq.1.symm
      subst key2
      obtain ⟨display, _, htail⟩ := bind_eq_ok h
      simp only [lift, bind_ok] at htail
      obtain ⟨_, hguard, hinsert⟩ := bind_eq_ok htail
      have hb : arenaLen ev.names < Usize.max := hfresh ▸ name_index_room (Layered.Terms.massert_ok hguard)
      obtain ⟨entry2, hins, h⟩ := bind_eq_ok hinsert
      obtain ⟨a, ha, h⟩ := bind_eq_ok h
      simp only [alloc.sync.Arc.clone] at h
      obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
      obtain ⟨bk, hbk, h⟩ := bind_eq_ok h
      have hlenK : arenaLen ev.name_keys = arenaLen ev.names := hnt.2.2.1.symm
      obtain ⟨_, _, _, hpush, hpushOld⟩ := arena_push_spec hnt.2.1 (by rw [hlenK]; exact hb) ha
      obtain ⟨_, _, _, hpushN, _⟩ := arena_push_spec hnt.1 hb ha2
      have hflat := map_entry_vacant_flat hent hwk hins
      have hcells : ∀ (ev'' : env.Environment), ev''.name_keys = a → ev''.names = a2 →
          (∃ m, nameGet ev'' display = ok (some m)) → ∀ i k, arenaCell ev''.name_keys i = some k →
          arenaCell ev.name_keys i = some k ∨ (i = arenaLen ev.name_keys ∧ n0.val = i ∧ k = key1 ∧
            ∃ d m, arenaCell ev''.names i = some d ∧ nameGet ev'' d = ok (some m)) := by
        intro ev'' hk'' hn'' hd'' j k hk
        rw [hk''] at hk
        by_cases hj : j = arenaLen ev.name_keys
        · subst hj
          rw [hpush] at hk
          refine .inr ⟨rfl, by rw [hfresh, hlenK], (Option.some.inj hk).symm, display, ?_⟩
          obtain ⟨m, hm⟩ := hd''
          rw [hn'', hlenK, hpushN]
          exact ⟨m, rfl, hm⟩
        · rw [hpushOld j hj] at hk
          exact .inl hk
      split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        refine ⟨hcells _ rfl rfl ?_, hflat, rfl⟩
        unfold storage.Map.contains_key at hbk
        obtain ⟨o, ho, hbk⟩ := bind_eq_ok hbk
        have hstable : alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash =
            Str.Insts.Leap_kernelStorageStableHash := by
          unfold alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash Str.Insts.Leap_kernelStorageStableHash
          congr 1
          funext text
          simp only [alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash.stable_hash, alloc.sync.Arc.deref, lift, bind_ok]
        rw [hstable] at ho
        cases o with
        | none => cases Result.ok_injective hbk; contradiction
        | some m =>
          refine ⟨m, ?_⟩
          unfold nameGet
          rw [hstable]
          exact ho
      · obtain ⟨⟨m1, nmb⟩, hnm, h⟩ := bind_eq_ok h
        obtain ⟨m2, hmins, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨hm1, hb2⟩ := name_map_mut_eq hnm
        obtain ⟨hmap, hnames, hkeys, hint⟩ := hb2 m2
        refine ⟨hcells _ hkeys hnames ⟨n0, ?_⟩, by rw [hint]; exact hflat, ?_⟩
        · have hmap' : alloc.sync.Arc.deref (nmb m2).name_map = m2 := by rw [hmap]; rfl
          unfold nameGet
          rw [hmap', map_get_insert _ _ _ _ _ _ (core.clone.CloneArc Str) lawfulEq_arcStr
            (B := core.borrow.BorrowArc Str) (f := fun x => x) (fun _ => rfl) lawfulEq_str hmins display]
          simp
        · rw [hmap, map_insert_flat hmins, hm1]
          rfl

/-- The name `Environment::intern_name` returns is the key's interned name; the names grow and the rows
are kept. -/
theorem intern_name_facts {ev ev' : env.Environment} {key : env.NameKey} {n : U32} (hnt : NameTablesOK ev)
    (h : env.Environment.intern_name ev key = ok (n, ev')) :
    internGet ev' key = ok (some n) ∧ ArenaExtends ev.names ev'.names ∧ DeclsKept ev ev' := by
  obtain ⟨hnt', -, hcell, -⟩ := intern_name_tables hnt h
  obtain ⟨m, hmv, hm⟩ := hnt'.2.2.2.2.2.2.2.1 n.val key hcell
  have hmn : m = n := UScalar.eq_of_val_eq hmv
  rw [hmn] at hm
  exact ⟨hm, (intern_name_keep h hnt.1).2, intern_name_kept h⟩

#print axioms intern_name_facts
#print axioms nameKey_clone
#print axioms lawfulEq_nameKey
#print axioms keyDisplay_extend


/-! ### Display texts and the known constants -/

theorem strOfString_toStr {b : String} (hb : b.toByteArray.size ≤ U32.max) : StdModel.strOfString b = ok (toStr b) := by
  obtain ⟨x, hx⟩ : ∃ x, StdModel.strOfString b = ok x := by
    unfold StdModel.strOfString
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · rename_i hh
      have hp := Slice.property (toStr b)
      rw [toStr_eq b hb] at hp
      simp only [toStrOfLe, Slice.from_val, List.length_map] at hp hh
      exact absurd hp hh
  rw [hx, (strOfString_eq_toStr hx hb).mpr rfl]

/-- Text decoding of a literal returns the literal. -/
theorem stringOfStr_toStr {b R : String} (hb : b.toByteArray.size ≤ U32.max)
    (h : StdModel.stringOfStr (toStr b) = ok R) : R = b :=
  (strOfString_eq_toStr (strOfString_stringOfStr h) hb).mp rfl

/-- Two texts encoding to the same small bytes are equal. -/
theorem strOfString_inj {R S : String} {x : Str} (hS : S.toByteArray.size ≤ U32.max)
    (hR : StdModel.strOfString R = ok x) (hS' : StdModel.strOfString S = ok x) : R = S :=
  (strOfString_eq_toStr hR hS).mp ((strOfString_eq_toStr hS' hS).mpr rfl)

theorem known_call_eq {ev ev' : env.Environment} {t : Str} (h : nameGet ev' t = nameGet ev t) :
    synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev' t =
      synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev t := by
  unfold synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call env.Environment.impl.name_map
  unfold nameGet at h
  simp only [bind_ok]
  rw [h]

/-- The known constants of an environment depend only on the lookups of the known texts. -/
theorem known_new_of_texts {ev ev' : env.Environment} (h : ∀ K ∈ knownTexts, nameGet ev' (toStr K) = nameGet ev (toStr K))
    (ctx : synthetic.Context) : nbe.Known.new ev' ctx = nbe.Known.new ev ctx := by
  have k := fun K (hK : K ∈ knownTexts) => known_call_eq (h K hK)
  unfold nbe.Known.new synthetic.known nbe.Known.resolved
  simp only [nbe.EAGER_REDUCE_NAME, k "eagerReduce" (by simp [knownTexts]), k "Nat" (by simp [knownTexts]), k "Nat.zero" (by simp [knownTexts]), k "Nat.succ" (by simp [knownTexts]),
    k "String" (by simp [knownTexts]), k "String.ofList" (by simp [knownTexts]), k "Char" (by simp [knownTexts]),
    k "Char.ofNat" (by simp [knownTexts]), k "List" (by simp [knownTexts]), k "List.nil" (by simp [knownTexts]),
    k "List.cons" (by simp [knownTexts]), k "Bool.true" (by simp [knownTexts]), k "Bool.false" (by simp [knownTexts]),
    k "And" (by simp [knownTexts])]

theorem guillemet_open_size : ("«" : String).toByteArray.size ≤ 4 := by
  rw [String.size_toByteArray, show ("«" : String) = "".push '«' from rfl]
  simp only [String.utf8ByteSize_push, String.utf8ByteSize_empty]
  have := Char.utf8Size_le_four '«'
  omega

theorem guillemet_close_size : ("»" : String).toByteArray.size ≤ 4 := by
  rw [String.size_toByteArray, show ("»" : String) = "".push '»' from rfl]
  simp only [String.utf8ByteSize_push, String.utf8ByteSize_empty]
  have := Char.utf8Size_le_four '»'
  omega

/-- The display text `Environment::intern_name` gives the structural key `pre.p` for a literal component
`p`: the component, possibly escaped, alone under the root, or after the prefix's text and a dot. -/
theorem keyDisplay_lit {ev : env.Environment} {pre : U32} {p : String} {d : alloc.sync.Arc Str}
    (hp : p.toByteArray.size + 8 ≤ U32.max) (h : keyDisplay ev (.Str pre (toStr p)) = ok (some d)) :
    ∃ S : String, (S = p ∨ S = "«" ++ p ++ "»") ∧
      (StdModel.strOfString S = ok d ∨ ∃ P : String, StdModel.strOfString (P.push '.' ++ S) = ok d) := by
  have hp0 : p.toByteArray.size ≤ U32.max := by omega
  simp only [keyDisplay] at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨d', hd, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have haS : ∃ S : String, (S = p ∨ S = "«" ++ p ++ "»") ∧ StdModel.strOfString S = ok a ∧
      S.toByteArray.size ≤ U32.max := by
    split at ha
    · obtain ⟨t0, ht0, ha⟩ := bind_eq_ok ha
      obtain ⟨t1, ht1, ha⟩ := bind_eq_ok ha
      obtain ⟨s2, hs2, ha⟩ := bind_eq_ok ha
      obtain ⟨t2, ht2, ha⟩ := bind_eq_ok ha
      obtain ⟨t3, ht3, ha⟩ := bind_eq_ok ha
      simp only [alloc.string.String.new] at ht0
      cases Result.ok_injective ht0
      simp only [lift, alloc.sync.Arc.deref] at hs2
      cases Result.ok_injective hs2
      unfold alloc.string.String.push_str at ht1 ht2 ht3
      obtain ⟨r1, hr1, ht1⟩ := bind_eq_ok ht1
      obtain ⟨r2, hr2, ht2⟩ := bind_eq_ok ht2
      obtain ⟨r3, hr3, ht3⟩ := bind_eq_ok ht3
      cases Result.ok_injective ht1
      cases Result.ok_injective ht2
      cases Result.ok_injective ht3
      have g1 := guillemet_open_size
      have g2 := guillemet_close_size
      rw [stringOfStr_toStr (by omega) hr1, stringOfStr_toStr hp0 hr2, stringOfStr_toStr (by omega) hr3] at ha
      simp only [alloc.sync.ArcStr.Insts.CoreConvertFromString.from, String.empty_append] at ha
      refine ⟨"«" ++ p ++ "»", .inr rfl, ha, ?_⟩
      simp only [String.toByteArray_append, ByteArray.size_append]
      omega
    · simp only [lift, alloc.sync.Arc.deref] at hs1
      cases Result.ok_injective hs1
      cases Result.ok_injective ha
      exact ⟨p, .inl rfl, by rw [alloc.sync.Arc.clone]; exact strOfString_toStr hp0, hp0⟩
  obtain ⟨S, hS, hSa, hSb⟩ := haS
  refine ⟨S, hS, ?_⟩
  unfold joinDisplay at hd
  split at hd
  · cases Result.ok_injective hd
    exact .inl hSa
  · obtain ⟨x1, -, hd⟩ := bind_eq_ok hd
    obtain ⟨x2, -, hd⟩ := bind_eq_ok hd
    obtain ⟨x3, -, hd⟩ := bind_eq_ok hd
    obtain ⟨x4, -, hd⟩ := bind_eq_ok hd
    obtain ⟨x5, -, hd⟩ := bind_eq_ok hd
    obtain ⟨x6, -, hd⟩ := bind_eq_ok hd
    obtain ⟨x7, -, hd⟩ := bind_eq_ok hd
    obtain ⟨x8, -, hd⟩ := bind_eq_ok hd
    obtain ⟨x9, e9, hd⟩ := bind_eq_ok hd
    obtain ⟨x10, -, hd⟩ := bind_eq_ok hd
    obtain ⟨x11, e11, hd⟩ := bind_eq_ok hd
    obtain ⟨x12, e12, hd⟩ := bind_eq_ok hd
    obtain ⟨x13, e13, hd⟩ := bind_eq_ok hd
    obtain ⟨x14, e14, hd⟩ := bind_eq_ok hd
    simp only [alloc.string.String.push] at e12
    cases Result.ok_injective e12
    simp only [lift, alloc.sync.Arc.deref] at e13
    cases Result.ok_injective e13
    unfold alloc.string.String.push_str at e11 e14
    obtain ⟨P, -, e11⟩ := bind_eq_ok e11
    obtain ⟨R, hR, e14⟩ := bind_eq_ok e14
    cases Result.ok_injective e11
    cases Result.ok_injective e14
    have hRS : R = S := strOfString_inj hSb (strOfString_stringOfStr hR) hSa
    subst hRS
    exact .inr ⟨x9 ++ P, hd⟩

#print axioms keyDisplay_lit
#print axioms known_new_of_texts


theorem string_size_le (l : List Char) : (String.ofList l).toByteArray.size ≤ 4 * l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [String.ofList_nil]
  | append_singleton l c ih =>
    rw [String.ofList_append, ← String.singleton_eq_ofList, ← String.push_eq_append, String.size_toByteArray,
      String.utf8ByteSize_push, ← String.size_toByteArray]
    have := Char.utf8Size_le_four c
    simp only [List.length_append, List.length_singleton]
    omega

theorem u32_max_val : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]

theorem lit_size (s : String) : s.toByteArray.size ≤ 4 * s.length := by
  have := string_size_le s.toList
  rwa [String.ofList_toList, String.length_toList] at this

theorem lit_fits (s : String) (h : s.length ≤ 1000) : s.toByteArray.size ≤ U32.max := by
  have := lit_size s
  rw [u32_max_val]
  omega

/-- A recursor name's display text, `pre.rec` with the component possibly escaped, is none of the texts `K`
that are short, differ from the bare component and do not end with it after a dot. -/
theorem recDisplay_ne {ev : env.Environment} {pre : U32} {d : alloc.sync.Arc Str}
    (h : keyDisplay ev (.Str pre (toStr "rec")) = ok (some d)) {K : String} (hKl : K.length ≤ 1000)
    (h1 : K ≠ "rec") (h2 : K ≠ "«rec»") (h3 : ¬ ('.' :: "rec".toList) <:+ K.toList)
    (h4 : ¬ ('.' :: "«rec»".toList) <:+ K.toList) : d ≠ toStr K := by
  intro hdK
  have hK := lit_fits K hKl
  obtain ⟨S, hS, hd⟩ := keyDisplay_lit (p := "rec") (by
    have := lit_size "rec"
    have : ("rec" : String).length = 3 := by decide
    rw [u32_max_val]
    omega) h
  have hS' : S = "rec" ∨ S = "«rec»" := by
    rcases hS with rfl | rfl
    · exact .inl rfl
    · exact .inr (by decide)
  rcases hd with hd | ⟨P, hd⟩
  · have := (strOfString_eq_toStr hd hK).mp hdK
    rcases hS' with rfl | rfl
    · exact h1 this.symm
    · exact h2 this.symm
  · have hP := (strOfString_eq_toStr hd hK).mp hdK
    have hsuf : ('.' :: S.toList) <:+ K.toList :=
      ⟨P.toList, by rw [← hP]; simp [String.toList_append, String.toList_push]⟩
    rcases hS' with rfl | rfl
    · exact h3 hsuf
    · exact h4 hsuf

/-- The reserved texts as strings. -/
def reservedStrings : List String := ["Nat", "Nat.zero", "Nat.succ", "Bool.true", "Bool.false"]

theorem reservedTexts_eq : reservedTexts = reservedStrings.map toStr := rfl

theorem rec_safe : ∀ K ∈ knownTexts ++ reservedStrings, K.length ≤ 1000 ∧ K ≠ "rec" ∧ K ≠ "«rec»" ∧
    ¬ ('.' :: "rec".toList) <:+ K.toList ∧ ¬ ('.' :: "«rec»".toList) <:+ K.toList := by
  decide

theorem recDisplay_safe {ev : env.Environment} {pre : U32} {d : alloc.sync.Arc Str}
    (h : keyDisplay ev (.Str pre (toStr "rec")) = ok (some d)) {K : String} (hK : K ∈ knownTexts ++ reservedStrings) :
    d ≠ toStr K := by
  obtain ⟨a, b, c, e, f⟩ := rec_safe K hK
  exact recDisplay_ne h a b c e f

/-- `Environment::str_name` (`env.rs:441-448`) interns the structural key of a prefix and a component. -/
theorem str_name_tables {ev ev' : env.Environment} {pre n : U32} {part : Str} (hnt : NameTablesOK ev)
    (h : env.Environment.str_name ev pre part = ok (n, ev')) :
    NameTablesOK ev' ∧ (∀ q, nameGet ev' q = nameGet ev q ∨
      ∃ d, keyDisplay ev (.Str pre part) = ok (some d) ∧ q = d ∧ nameGet ev' q = ok (some n)) ∧
      arenaCell ev'.name_keys n.val = some (.Str pre part) ∧ ArenaExtends ev.name_keys ev'.name_keys := by
  unfold env.Environment.str_name at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  simp only [core.convert.IntoFrom.into, alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from] at ha
  cases Result.ok_injective ha
  exact intern_name_tables hnt h

/-- A name interned under a recursor key has a display text that is not reserved. -/
theorem rec_name_unreserved {ev : env.Environment} {pre n : U32} (hnt : NameTablesOK ev)
    (hk : arenaCell ev.name_keys n.val = some (.Str pre (toStr "rec"))) :
    n.val < arenaLen ev.names ∧ ∀ text, arenaCell ev.names n.val = some text → text ∉ reservedTexts := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hnt
  have hlt : n.val < arenaLen ev.names := by rw [h3]; exact arenaCell_some_lt h2 hk
  refine ⟨hlt, fun text hc hr => ?_⟩
  have hpos : 0 < n.val := by
    rcases Nat.eq_zero_or_pos n.val with h0 | h0
    · rw [h0, h4] at hk; cases hk
    · exact h0
  obtain ⟨d, hd, hcd⟩ := h9 n.val _ hpos hk
  rw [hc] at hcd
  cases hcd
  rw [reservedTexts_eq, List.mem_map] at hr
  obtain ⟨K, hK, hKe⟩ := hr
  exact recDisplay_safe hd (List.mem_append_right _ hK) hKe.symm

#print axioms rec_name_unreserved

end Layered.Check
