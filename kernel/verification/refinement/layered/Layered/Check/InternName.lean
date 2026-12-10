import Layered.Check.FreshEngine
import Layered.Check.NameTables
import Layered.Check.InputShape

/-!
# Interning Names

`Environment::intern_name_in` (`env.rs:450-493`) finds a structural key in the interning table or gives
it a fresh name: the key is appended to the key arena, its display text to the name arena, and any previously unseen
display text to the name map.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem lawfulEq_nameKey : LawfulEq env.NameKey.Insts.CoreCmpEq := by
  intro a b
  cases a <;> cases b <;>
    simp [env.NameKey.Insts.CoreCmpPartialEqNameKey.eq, env.NameKey.read_discriminant, lift, alloc.sync.Arc.eq,
      core.cmp.impls.PartialEqU32.eq, Str.Insts.CoreCmpPartialEqStr.eq, num_bigint.biguint.BigUint.ext_iff] <;>
    split_ifs <;> simp_all

theorem name_map_mut_eq {ev : env.Environment} {m : storage.Map (alloc.sync.Arc Str) U32}
    {back : storage.Map (alloc.sync.Arc Str) U32 → env.Environment}
    (h : env.Environment.name_map_mut ev = Result.ok (m, back)) :
    m = alloc.sync.Arc.deref ev.name_map ∧ ∀ m', (back m').name_map = m' ∧ (back m').names = ev.names ∧
      (back m').name_keys = ev.name_keys ∧ (back m').name_intern = ev.name_intern := by
  unfold env.Environment.name_map_mut at h
  obtain ⟨⟨i, i1⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨m0, mb⟩, hmm, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold alloc.sync.Arc.make_mut at hmm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmm)
  exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

theorem keyDisplay_extend {ev ev' : env.Environment} (hw : ArenaWF ev.names)
    (hw' : ArenaWF ev'.names) (hx : ArenaExtends ev.names ev'.names) {k : env.NameKey}
    {d : alloc.sync.Arc Str} (h : keyDisplay ev k = Result.ok (some d)) : keyDisplay ev' k = Result.ok (some d) := by
  sorry

/-- Interning a key the table lacks under the next name, appending the key and its display text to the
arenas and the text to the name map, keeps the name tables consistent; only the display text's
lookup changes. -/
theorem intern_fresh_tables {ev ev' : env.Environment} (hnt : NameTablesOK ev) {key : env.NameKey} {n : U32}
    {display : alloc.sync.Arc Str} {a : verified_arena.Arena env.NameKey}
    {a2 : verified_arena.Arena (alloc.sync.Arc Str)}
    (hfresh : n.val = arenaLen ev.names) (hb : arenaLen ev.names < Usize.max)
    (hkd : keyDisplay ev key = Result.ok (some display)) (hnone : internGet ev key = Result.ok none)
    (ha : verified_arena.Arena.push ev.name_keys key = Result.ok a)
    (ha2 : verified_arena.Arena.push ev.names display = Result.ok a2)
    (hn' : ev'.names = a2) (hk' : ev'.name_keys = a)
    (hig : ∀ k, internGet ev' k = if k = key then Result.ok (some n) else internGet ev k)
    (hng : ∀ q, nameGet ev' q = nameGet ev q ∨ q = display ∧ nameGet ev' q = Result.ok (some n)) :
    NameTablesOK ev' ∧ (∀ q, nameGet ev' q = nameGet ev q ∨ ∃ d, keyDisplay ev key = Result.ok (some d) ∧ q = d ∧ nameGet ev' q = Result.ok (some n)) ∧
      arenaCell ev'.name_keys n.val = some key ∧ ArenaExtends ev.name_keys ev'.name_keys := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hnt
  obtain ⟨wN, xN, lN, cN, oN⟩ := arena_push_wf h1 hb ha2
  obtain ⟨wK, xK, lK, cK, oK⟩ := arena_push_wf h2 (by rw [← h3]; exact hb) ha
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


/-- `Environment::intern_name_in` (`env.rs:450-493`) on consistent name tables keeps them consistent; a
text's lookup changes only for the key's display text. -/
private theorem intern_name_spec {ev ev' : env.Environment} {key : env.NameKey} {n : U32} (hnt : NameTablesOK ev)
    {buf buf' : String} {track : Bool}
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) :
    (NameTablesOK ev' ∧ (∀ q, nameGet ev' q = nameGet ev q ∨ ∃ d, keyDisplay ev key = Result.ok (some d) ∧ q = d ∧ nameGet ev' q = Result.ok (some n)) ∧
      arenaCell ev'.name_keys n.val = some key ∧ ArenaExtends ev.name_keys ev'.name_keys) ∧
      (arenaCell ev.name_keys n.val = some key ∨ ∃ d, keyDisplay ev key = Result.ok (some d)) := by
  sorry

theorem intern_name_tables {ev ev' : env.Environment} {key : env.NameKey} {n : U32} (hnt : NameTablesOK ev)
    {buf buf' : String} {track : Bool}
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) :
    NameTablesOK ev' ∧ (∀ q, nameGet ev' q = nameGet ev q ∨ ∃ d, keyDisplay ev key = Result.ok (some d) ∧ q = d ∧ nameGet ev' q = Result.ok (some n)) ∧
      arenaCell ev'.name_keys n.val = some key ∧ ArenaExtends ev.name_keys ev'.name_keys :=
  (intern_name_spec hnt h).1

/-- Interning either reads an existing key or builds a display in the
predecessor arena. In the latter case the display reads its actual prefix. -/
theorem intern_name_old_or_display {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    (tables : NameTablesOK ev) {buf buf' : String} {track : Bool}
    (run : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) :
    arenaCell ev.name_keys n.val = some key ∨ ∃ display, keyDisplay ev key = Result.ok (some display) :=
  (intern_name_spec tables run).2

#print axioms intern_name_tables

/-- After `Environment::intern_name_in` each key cell is an old cell or, on a fresh key, the interned key at the
old length, which is the returned name, and whose text the name map answers for; the interning and name maps
keep their flat tables. -/
theorem intern_name_shape {ev ev' : env.Environment} {key : env.NameKey} {n : U32} (hnt : NameTablesOK ev)
    {buf buf' : String} {track : Bool}
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) :
    (∀ i k, arenaCell ev'.name_keys i = some k →
      arenaCell ev.name_keys i = some k ∨ (i = arenaLen ev.name_keys ∧ n.val = i ∧ k = key ∧
        ∃ d m, arenaCell ev'.names i = some d ∧ nameGet ev' d = Result.ok (some m))) ∧
    ev'.name_intern.flat = ev.name_intern.flat ∧ ev'.name_map.flat = ev.name_map.flat := by
  sorry

/-- The name `Environment::intern_name_in` returns is the key's interned name; the names grow and the rows
are kept. -/
theorem intern_name_facts {ev ev' : env.Environment} {key : env.NameKey} {n : U32} (hnt : NameTablesOK ev)
    {buf buf' : String} {track : Bool}
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) :
    internGet ev' key = Result.ok (some n) ∧ ArenaExtends ev.names ev'.names ∧ DeclsKept ev ev' := by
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

theorem strOfString_toStr {b : String} (hb : b.toByteArray.size ≤ U32.max) : StdModel.strOfString b = Result.ok (toStr b) := by
  obtain ⟨x, hx⟩ : ∃ x, StdModel.strOfString b = Result.ok x := by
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
    (h : StdModel.stringOfStr (toStr b) = Result.ok R) : R = b :=
  (strOfString_eq_toStr (strOfString_stringOfStr h) hb).mp rfl

/-- Two texts encoding to the same small bytes are equal. -/
theorem strOfString_inj {R S : String} {x : Str} (hS : S.toByteArray.size ≤ U32.max)
    (hR : StdModel.strOfString R = Result.ok x) (hS' : StdModel.strOfString S = Result.ok x) : R = S :=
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

/-- The display text `Environment::intern_name_in` gives the structural key `pre.p` for a literal component
`p`: the component, possibly escaped, alone under the root, or after the prefix's text and a dot. -/
theorem keyDisplay_lit {ev : env.Environment} {pre : U32} {p : String} {d : alloc.sync.Arc Str}
    (hp : p.toByteArray.size + 8 ≤ U32.max) (h : keyDisplay ev (.Str pre (toStr p)) = Result.ok (some d)) :
    ∃ S : String, (S = p ∨ S = "«" ++ p ++ "»") ∧
      (StdModel.strOfString S = Result.ok d ∨ ∃ P : String, StdModel.strOfString (P.push '.' ++ S) = Result.ok d) := by
  sorry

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
    (h : keyDisplay ev (.Str pre (toStr "rec")) = Result.ok (some d)) {K : String} (hKl : K.length ≤ 1000)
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
    (h : keyDisplay ev (.Str pre (toStr "rec")) = Result.ok (some d)) {K : String} (hK : K ∈ knownTexts ++ reservedStrings) :
    d ≠ toStr K := by
  obtain ⟨a, b, c, e, f⟩ := rec_safe K hK
  exact recDisplay_ne h a b c e f

/-- `Environment::str_name` (`env.rs:441-448`) interns the structural key of a prefix and a component. Without a compact interning table: with one, `str_name` probes only that table and can append a key `name_intern` already holds. -/
theorem str_name_tables {ev ev' : env.Environment} {pre n : U32} {part : Str} (hnt : NameTablesOK ev)
    (hc : ev.compact_name_intern = none)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    NameTablesOK ev' ∧ (∀ q, nameGet ev' q = nameGet ev q ∨
      ∃ d, keyDisplay ev (.Str pre part) = Result.ok (some d) ∧ q = d ∧ nameGet ev' q = Result.ok (some n)) ∧
      arenaCell ev'.name_keys n.val = some (.Str pre part) ∧ ArenaExtends ev.name_keys ev'.name_keys := by
  sorry

private theorem insertIfAbsentFlat {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K}
    {S : storage.StableHash K} {C : core.clone.Clone K} {P : storage.PageRecord (K × V)}
    {m m' : storage.Map K V} {key : K} {v : V} {inserted : Bool}
    (h : storage.Map.insert_if_absent H E S C P m key v = Result.ok (inserted, m')) :
    m'.flat = m.flat := by
  unfold storage.Map.insert_if_absent at h
  unwind h
  all_goals
    cases Result.ok_injective h
    first | rfl | exact map_insert_flat (by assumption)

private theorem nameMapMutCompact {ev : env.Environment} {m : storage.Map (alloc.sync.Arc Str) U32}
    {back : storage.Map (alloc.sync.Arc Str) U32 → env.Environment}
    (h : env.Environment.name_map_mut ev = Result.ok (m, back)) (m' : storage.Map (alloc.sync.Arc Str) U32) :
    (back m').compact_name_intern = ev.compact_name_intern := by
  unfold env.Environment.name_map_mut at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

private theorem recordNewNameTables {ev ev' : env.Environment} {n n' : U32}
    {key : env.NameKey} {display : alloc.sync.Arc Str} {track : Bool}
    (h : env.Environment.record_new_name ev n key display track = Result.ok (n', ev')) :
    ev'.name_intern = ev.name_intern ∧ ev'.name_map.flat = ev.name_map.flat ∧
      ev'.compact_name_intern = ev.compact_name_intern := by
  have insertFields {H : core.hash.Hash (alloc.sync.Arc Str)} {E : core.cmp.Eq (alloc.sync.Arc Str)}
      {S : storage.StableHash (alloc.sync.Arc Str)} {e : env.Environment} {m m' : storage.Map (alloc.sync.Arc Str) U32}
      {back : storage.Map (alloc.sync.Arc Str) U32 → env.Environment}
      (hm : env.Environment.name_map_mut e = Result.ok (m, back))
      (hs : storage.Map.insert H E S (core.clone.CloneArc Str)
        PairArcStrU32.Insts.Leap_kernelStoragePageRecord m display n = Result.ok m') :
      (back m').name_intern = e.name_intern ∧ (back m').name_map.flat = e.name_map.flat ∧
        (back m').compact_name_intern = e.compact_name_intern := by
    obtain ⟨hm', hb⟩ := name_map_mut_eq hm
    exact ⟨(hb _).2.2.2, by rw [(hb _).1, map_insert_flat hs, hm']; rfl, nameMapMutCompact hm _⟩
  unfold env.Environment.record_new_name at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr p =>
    cases track
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs
      obtain ⟨tracked, -, hs⟩ := bind_eq_ok hs
      cases tracked
      · obtain ⟨_, -, hs⟩ := bind_eq_ok hs
        cases Sum.inr.inj (Result.ok_injective hs)
        cases Result.ok_injective h
        exact ⟨rfl, rfl, rfl⟩
      · cases Result.ok_injective hs
    · cases Result.ok_injective hs
  | inl _ =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨held, -, h⟩ := bind_eq_ok h
    cases held
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨o, back⟩, hArc, h⟩ := bind_eq_ok h
      cases o with
      | none =>
        obtain ⟨_, hb⟩ | ⟨hn, _⟩ := arcGetMutLaw _ _ _ hArc
        · obtain ⟨found, -, h⟩ := bind_eq_ok h
          cases found
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨⟨_, _⟩, hm, h⟩ := bind_eq_ok h
            obtain ⟨_, hs, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            have fields := insertFields hm hs
            refine ⟨fields.1, fields.2.1.trans ?_, fields.2.2⟩
            exact congrArg storage.Map.flat hb
          · cases Result.ok_injective h
            exact ⟨rfl, congrArg storage.Map.flat hb, rfl⟩
        · cases hn
      | some map =>
        obtain ⟨hn, _⟩ | ⟨he, hb⟩ := arcGetMutLaw _ _ _ hArc
        · cases hn
        · cases he
          obtain ⟨⟨inserted, m⟩, hs, h⟩ := bind_eq_ok h
          have hflat := insertIfAbsentFlat hs
          cases inserted
          · cases Result.ok_injective h
            exact ⟨rfl, by dsimp only; rw [hb, hflat], rfl⟩
          · obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            exact ⟨rfl, by dsimp only; rw [hb, hflat], rfl⟩
    · simp only [↓reduceIte] at h
      obtain ⟨found, -, h⟩ := bind_eq_ok h
      cases found
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨⟨_, _⟩, hm, h⟩ := bind_eq_ok h
        obtain ⟨_, hs, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have fields := insertFields hm hs
        exact fields
      · cases Result.ok_injective h
        exact ⟨rfl, rfl, rfl⟩

private theorem ordinaryNameTables {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    {buf buf' : String} {track : Bool} (nonroot : key ≠ .Root)
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) :
    (ev'.name_intern.flat = ev.name_intern.flat ∧ ev'.name_map.flat = ev.name_map.flat) ∧
      ev'.compact_name_intern = ev.compact_name_intern := by
  unfold env.Environment.intern_name_in at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨entry, back⟩, hentry, h⟩ := bind_eq_ok h
  cases entry with
  | Occupied _ =>
    cases Result.ok_injective h
    exact ⟨⟨map_entry_occupied_flat hentry, rfl⟩, rfl⟩
  | Vacant _ =>
    obtain ⟨⟨⟨partKey, entry⟩, withKey⟩, hkey, h⟩ := bind_eq_ok h
    cases map_entry_with_key (hC := nameKey_clone) (he := hentry) (hwk := hkey)
    cases key
    case Root => exact (nonroot rfl).elim
    all_goals
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      simp only [lift, bind_ok] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, hinsert, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, hrecord, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨hIntern, hMap, hCompact⟩ := recordNewNameTables hrecord
      exact ⟨⟨(congrArg storage.Map.flat hIntern).trans
        (map_entry_vacant_flat hentry hkey hinsert), hMap⟩, hCompact⟩

private theorem compactStrNameLoopTables (part : Str)
    (back : Option env.CompactNameIntern → Option env.CompactNameIntern) :
    ∀ decls names nameMap keys nameIntern cache declsLedger namesLedger label undo written
      pre buf track compact hash mask idx tail (out : U32 × env.Environment × String),
      env.Environment.str_name_in_loop part back decls names nameMap keys nameIntern cache
        declsLedger namesLedger label undo written pre buf track compact hash mask idx tail = Result.ok out →
      out.2.1.name_intern.flat = nameIntern.flat ∧ out.2.1.name_map.flat = nameMap.flat := by
  partial_induct env.Environment.str_name_in_loop
  intro loop ih decls names nameMap keys nameIntern cache declsLedger namesLedger label undo written
    pre buf track compact hash mask idx tail out h
  unwind h
  all_goals
    first
    | (cases Result.ok_injective h; exact ⟨rfl, rfl⟩)
    | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    | (cases Result.ok_injective h
       obtain ⟨hIntern, hMap, _⟩ := recordNewNameTables (by assumption)
       exact ⟨congrArg storage.Map.flat hIntern, hMap⟩)

private theorem strNameFlat {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    ev'.name_intern.flat = ev.name_intern.flat ∧ ev'.name_map.flat = ev.name_map.flat := by
  unfold env.Environment.str_name at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, run, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.str_name_in core.option.Option.as_mut at run
  cases hc : ev.compact_name_intern with
  | none =>
    simp only [hc, bind_ok] at run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    exact (ordinaryNameTables (by intro h; cases h) run).1
  | some compact =>
    simp only [hc, lift, bind_ok] at run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    exact compactStrNameLoopTables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run

/-- Looking up or interning a dotted name keeps the mapped name table. -/
theorem env_name_flat_unconditional {ev ev' : env.Environment} {s : Str} {n : U32}
    (h : env.Environment.name ev s = Result.ok (n, ev')) : ev'.name_map.flat = ev.name_map.flat := by
  have nameLoop (bytes : Slice U8) :
      ∀ (e : env.Environment) (key : U32) (start i : Usize) (res : U32 × env.Environment),
      env.Environment.name_loop s e bytes key start i = Result.ok res → res.2.name_map.flat = e.name_map.flat := by
    partial_induct env.Environment.name_loop
    intro loop ih e key start i res call
    unwind call
    all_goals first
      | (cases Result.ok_injective call; rfl)
      | exact ih _ _ _ _ _ call
      | exact (ih _ _ _ _ _ call).trans (strNameFlat ‹_›).2
  unfold env.Environment.name at h
  unwind h
  · exact nameLoop _ ev 0#u32 0#usize 0#usize (n, ev') h
  · cases Result.ok_injective h
    rfl

/-- Interning a string name preserves both flat tables in either interning mode. -/
theorem str_name_flat {ev ev' : env.Environment} {pre n : U32} {part : Str} (hnt : NameTablesOK ev)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    ev'.name_intern.flat = ev.name_intern.flat ∧ ev'.name_map.flat = ev.name_map.flat := by
  clear hnt
  exact strNameFlat h

/-- Interning a string name in the legacy table keeps the compact table disabled. -/
theorem str_name_compact {ev ev' : env.Environment} {pre n : U32} {part : Str} (hc : ev.compact_name_intern = none)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) : ev'.compact_name_intern = none := by
  unfold env.Environment.str_name at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, run, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.str_name_in core.option.Option.as_mut at run
  simp only [hc, bind_ok] at run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  exact (ordinaryNameTables (by intro h; cases h) run).2

private theorem reservedRecursorNamesLoopFlat :
    ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (recnames : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop iter inp recnames = Result.ok out →
      out.2.env.name_map.flat = inp.env.name_map.flat := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih iter inp names out h
  obtain ⟨⟨next, iter'⟩, -, h⟩ := bind_eq_ok h
  cases next with
  | none => cases Result.ok_injective h; rfl
  | some n =>
    obtain ⟨⟨_, ev⟩, hname, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    exact (ih _ _ _ _ h).trans (strNameFlat hname).2

/-- The recursor-name loop keeps the name map's flat table, on consistent name tables. -/
theorem reserved_recursor_names_loop_fixed :
    ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (recnames : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop iter inp recnames = Result.ok out → NameTablesOK inp.env →
      out.2.env.name_map.flat = inp.env.name_map.flat := by
  intro iter inp names out h _
  exact reservedRecursorNamesLoopFlat iter inp names out h

/-- `Environment::num_name` without a compact interning table leaves none. Route: as `str_name_compact`, through
`num_name_in`'s `none` arm. -/
theorem num_name_compact {ev ev' : env.Environment} {pre n : U32} {num : num_bigint.biguint.BigUint}
    (hc : ev.compact_name_intern = none)
    (h : env.Environment.num_name ev pre num = Result.ok (n, ev')) : ev'.compact_name_intern = none := by
  unfold env.Environment.num_name at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, run, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.num_name_in core.option.Option.as_mut at run
  simp only [hc, bind_ok] at run
  exact (ordinaryNameTables (by intro h; cases h) run).2

/-- A name interned under a recursor key has a display text that is not reserved. -/
theorem rec_name_unreserved {ev : env.Environment} {pre n : U32} (hnt : NameTablesOK ev)
    (hk : arenaCell ev.name_keys n.val = some (.Str pre (toStr "rec"))) :
    n.val < arenaLen ev.names ∧ ∀ text, arenaCell ev.names n.val = some text → text ∉ reservedTexts := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hnt
  have hlt : n.val < arenaLen ev.names := by rw [h3]; exact h2.some_lt hk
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

#print axioms str_name_flat
#print axioms str_name_compact
#print axioms num_name_compact
#print axioms reserved_recursor_names_loop_fixed
#print axioms rec_name_unreserved

end Layered.Check
