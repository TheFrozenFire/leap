import Layered.Check.EnvInsert

/-!
# Interning Names Adds Only Fresh Names

`Environment::name` maps each text it interns to the next index of the name arena. Every name-map
lookup in the resulting bounded arena is the earlier lookup, or a name past the earlier arena.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms

namespace Layered.Check

/-- `ev'` has at least `ev`'s names, and while its length fits in `usize`, each lookup is the old answer or a fresh name. -/
def NamesGrow (ev ev' : env.Environment) : Prop :=
  arenaLen ev.names ≤ arenaLen ev'.names ∧
  (arenaLen ev'.names ≤ Usize.max → ∀ q, nameGet ev' q = nameGet ev q ∨
    ∃ n : U32, nameGet ev' q = Result.ok (some n) ∧ arenaLen ev.names ≤ n.val)

theorem NamesGrow.refl (ev : env.Environment) : NamesGrow ev ev := ⟨le_rfl, fun _ _ => .inl rfl⟩

theorem NamesGrow.trans {a b c : env.Environment} (h1 : NamesGrow a b) (h2 : NamesGrow b c) :
    NamesGrow a c := by
  refine ⟨h1.1.trans h2.1, fun hb q => ?_⟩
  rcases h2.2 hb q with e2 | ⟨n, e2, hn⟩
  · rw [e2]; exact h1.2 (h2.1.trans hb) q
  · exact .inr ⟨n, e2, h1.1.trans hn⟩

instance : DecidableEq (alloc.sync.Arc Str) := inferInstanceAs (DecidableEq Str)

theorem lawfulEq_str : LawfulEq Str.Insts.CoreCmpEq := by
  intro a b
  rw [Leap.Refinement.Models.eqSpec_str a b]
  congr

theorem lawfulEq_arcStr : LawfulEq (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq) := by
  intro a b
  exact lawfulEq_str a b

private theorem arena_push_len {α : Type} {a a' : verified_arena.Arena α} {x : α}
    (h : verified_arena.Arena.push a x = Result.ok a') : arenaLen a' = arenaLen a + 1 := by
  unfold verified_arena.Arena.push at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have := Leap.Refinement.Models.vec_push_val hv
  simp [arenaLen, this]
  omega

private theorem name_map_mut_spec {ev : env.Environment} {m : storage.Map (alloc.sync.Arc Str) U32}
    {back : storage.Map (alloc.sync.Arc Str) U32 → env.Environment}
    (h : env.Environment.name_map_mut ev = Result.ok (m, back)) (m' : storage.Map (alloc.sync.Arc Str) U32) :
    m = alloc.sync.Arc.deref ev.name_map ∧ (back m').name_map = m' ∧ (back m').names = ev.names := by
  unfold env.Environment.name_map_mut at h
  obtain ⟨⟨i, i1⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨m0, mb⟩, hmm, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold alloc.sync.Arc.make_mut at hmm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmm)
  exact ⟨rfl, rfl, rfl⟩

/-- Writing a fresh name into the name map. -/
private theorem insert_grow {ev ev' : env.Environment} {key : alloc.sync.Arc Str} {n : U32}
    {m2 : storage.Map (alloc.sync.Arc Str) U32}
    (hn : arenaLen ev.names ≤ Usize.max → arenaLen ev.names ≤ n.val) (hlen : arenaLen ev.names ≤ arenaLen ev'.names)
    (hins : storage.Map.insert (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
      PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref ev.name_map) key n = Result.ok m2)
    (hmap : alloc.sync.Arc.deref ev'.name_map = m2) : NamesGrow ev ev' := by
  sorry

/-- A name handle returned by the checked narrowing conversion has the input index's value. -/
theorem name_index_val {i : Usize} {r : core.result.Result U32 core.num.error.TryFromIntError}
    {n : U32} {msg : Str}
    (hr : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from i = Result.ok r)
    (hn0 : core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug r msg = Result.ok n) :
    n.val = i.val := by
  obtain ⟨r', hr', hP⟩ := Leap.Refinement.Models.spec_exists
    (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec i)
  rw [hr'] at hr
  cases Result.ok_injective hr
  by_cases hb : i.val ≤ U32.max
  · obtain ⟨x, rfl, hx⟩ := hP.1 hb
    unfold core.result.Result.expect at hn0
    cases Result.ok_injective hn0
    exact hx
  · rw [hP.2 (by omega)] at hn0
    unfold core.result.Result.expect at hn0
    simp at hn0

/-- The guarded name handle leaves space for one more arena cell on either pointer width. -/
theorem name_index_room {n : U32}
    (hne : (UScalar.cast .Usize n != core.num.Usize.MAX) = true) : n.val < Usize.max := by
  have ne : UScalar.cast .Usize n ≠ core.num.Usize.MAX := by simpa using hne
  have hb : (UScalar.cast .Usize n).val ≤ Usize.max := by scalar_tac
  rw [U32.cast_Usize_val_eq] at hb
  apply Nat.lt_of_le_of_ne hb
  intro eq
  apply ne
  exact UScalar.eq_of_val_eq (by simpa [U32.cast_Usize_val_eq, core.num.Usize.MAX] using eq)

/-- Interning keeps existing live bindings and extends the parallel name-key arena. -/
structure NameInternFrame (ev ev' : env.Environment) : Prop where
  grow : NamesGrow ev ev'
  bindings : ∀ q m, nameGet ev q = Result.ok (some m) → nameGet ev' q = Result.ok (some m)
  keys : InMemoryArenaWF ev.names → InMemoryArenaWF ev.name_keys → arenaLen ev.name_keys = arenaLen ev.names →
    InMemoryArenaWF ev'.names ∧ InMemoryArenaWF ev'.name_keys ∧ arenaLen ev'.name_keys = arenaLen ev'.names ∧
    ArenaExtends ev.name_keys ev'.name_keys

private theorem NameInternFrame.refl (ev : env.Environment) : NameInternFrame ev ev :=
  ⟨.refl _, fun _ _ h => h, fun hn hk he => ⟨hn, hk, he, .refl _⟩⟩

theorem NameInternFrame.trans {a b c : env.Environment} (ab : NameInternFrame a b) (bc : NameInternFrame b c) :
    NameInternFrame a c := by
  refine ⟨ab.grow.trans bc.grow, fun q m h => bc.bindings q m (ab.bindings q m h), ?_⟩
  intro hn hk he
  obtain ⟨hn1, hk1, he1, hx1⟩ := ab.keys hn hk he
  obtain ⟨hn2, hk2, he2, hx2⟩ := bc.keys hn1 hk1 he1
  exact ⟨hn2, hk2, he2, hx1.trans hx2⟩

theorem intern_name_frame {ev ev' : env.Environment} {key : env.NameKey} {n : U32} {buf buf' : String} {track : Bool}
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) : NameInternFrame ev ev' := by
  sorry

theorem name_loop_frame (s : Str) (bytes : Slice U8) :
    ∀ (ev : env.Environment) (n : U32) (start i : Usize) (res : U32 × env.Environment),
      env.Environment.name_loop s ev bytes n start i = Result.ok res → NameInternFrame ev res.2 := by
  sorry

theorem name_frame {ev ev' : env.Environment} {s : Str} {n : U32}
    (h : env.Environment.name ev s = Result.ok (n, ev')) : NameInternFrame ev ev' := by
  unfold env.Environment.name at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | some n0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact NameInternFrame.refl _
  | none =>
    obtain ⟨bytes, _, h⟩ := bind_eq_ok h
    exact name_loop_frame s bytes ev 0#u32 0#usize 0#usize (n, ev') h

theorem intern_name_grow {ev ev' : env.Environment} {key : env.NameKey} {n : U32} {buf buf' : String} {track : Bool}
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) : NamesGrow ev ev' := by
  sorry

theorem name_grow {ev ev' : env.Environment} {s : Str} {n : U32}
    (h : env.Environment.name ev s = Result.ok (n, ev')) : NamesGrow ev ev' :=
  (name_frame h).grow

/-- `ev'`'s name arena extends `ev`'s in-memory one. -/
def NamesKeep (ev ev' : env.Environment) : Prop :=
  InMemoryArenaWF ev.names → InMemoryArenaWF ev'.names ∧ ArenaExtends ev.names ev'.names

theorem NamesKeep.refl (ev : env.Environment) : NamesKeep ev ev := fun hw => ⟨hw, ArenaExtends.refl _⟩

theorem NamesKeep.trans {a b c : env.Environment} (h1 : NamesKeep a b) (h2 : NamesKeep b c) :
    NamesKeep a c := fun hw =>
  let ⟨hw1, hx1⟩ := h1 hw
  let ⟨hw2, hx2⟩ := h2 hw1
  ⟨hw2, hx1.trans hx2⟩

private theorem names_push_keep {ev ev' : env.Environment} {i : Usize} {x : alloc.sync.Arc Str}
    {a2 : verified_arena.Arena (alloc.sync.Arc Str)}
    (hi : verified_arena.Arena.len ev.names = Result.ok i) (hroom : i.val < Usize.max)
    (ha2 : verified_arena.Arena.push ev.names x = Result.ok a2)
    (hn : ev'.names = a2) : NamesKeep ev ev' := fun hw => by
  have hb : arenaLen ev.names < Usize.max := (arena_len_spec hw hi) ▸ hroom
  obtain ⟨hw', hx, -⟩ := arena_push_spec hw hb ha2
  rw [hn]
  exact ⟨hw', hx⟩

theorem intern_name_keep {ev ev' : env.Environment} {key : env.NameKey} {n : U32} {buf buf' : String} {track : Bool}
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) : NamesKeep ev ev' := by
  sorry

theorem name_loop_keep (s : Str) (bytes : Slice U8) :
    ∀ (ev : env.Environment) (n : U32) (start i : Usize) (res : U32 × env.Environment),
      env.Environment.name_loop s ev bytes n start i = Result.ok res → NamesKeep ev res.2 := by
  sorry

theorem name_keep {ev ev' : env.Environment} {s : Str} {n : U32}
    (h : env.Environment.name ev s = Result.ok (n, ev')) : NamesKeep ev ev' := by
  unfold env.Environment.name at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | some n0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact NamesKeep.refl _
  | none =>
    obtain ⟨bytes, _, h⟩ := bind_eq_ok h
    exact name_loop_keep s bytes ev 0#u32 0#usize 0#usize (n, ev') h

/-- Every name-map answer `ev'` changes from `ev` names a cell of `ev'` holding the queried text. -/
def NewCells (ev ev' : env.Environment) : Prop :=
  InMemoryArenaWF ev.names → ∀ (q : Str) (n : U32), nameGet ev' q = Result.ok (some n) →
    nameGet ev q ≠ Result.ok (some n) → arenaCell ev'.names n.val = some q

theorem NewCells.refl (ev : env.Environment) : NewCells ev ev := fun _ _ _ h h' => absurd h h'

theorem NewCells.trans {a b c : env.Environment} (k1 : NamesKeep a b) (h1 : NewCells a b)
    (h2 : NewCells b c) (k2 : NamesKeep b c) : NewCells a c := fun hw q n hc ha => by
  obtain ⟨hwb, _⟩ := k1 hw
  obtain ⟨_, hxc⟩ := k2 hwb
  by_cases hb : nameGet b q = Result.ok (some n)
  · exact hxc _ _ (h1 hw q n hb ha)
  · exact h2 hwb q n hc hb

private theorem insert_cells {ev ev' : env.Environment} {key : alloc.sync.Arc Str} {n : U32}
    {m2 : storage.Map (alloc.sync.Arc Str) U32}
    (hcell : InMemoryArenaWF ev.names → arenaCell ev'.names n.val = some key)
    (hins : storage.Map.insert (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
      PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref ev.name_map) key n = Result.ok m2)
    (hmap : alloc.sync.Arc.deref ev'.name_map = m2) : NewCells ev ev' := by
  sorry

theorem intern_name_cells {ev ev' : env.Environment} {key : env.NameKey} {n : U32} {buf buf' : String} {track : Bool}
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) : NewCells ev ev' := by
  sorry

theorem name_loop_cells (s : Str) (bytes : Slice U8) :
    ∀ (ev : env.Environment) (n : U32) (start i : Usize) (res : U32 × env.Environment),
      env.Environment.name_loop s ev bytes n start i = Result.ok res → NewCells ev res.2 ∧ NamesKeep ev res.2 := by
  sorry

theorem name_cells {ev ev' : env.Environment} {s : Str} {n : U32}
    (h : env.Environment.name ev s = Result.ok (n, ev')) : NewCells ev ev' := by
  unfold env.Environment.name at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | some n0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact NewCells.refl _
  | none =>
    obtain ⟨bytes, _, h⟩ := bind_eq_ok h
    exact (name_loop_cells s bytes ev 0#u32 0#usize 0#usize (n, ev') h).1

end Layered.Check
