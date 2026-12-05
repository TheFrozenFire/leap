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
    ∃ n : U32, nameGet ev' q = ok (some n) ∧ arenaLen ev.names ≤ n.val)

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
    (h : verified_arena.Arena.push a x = ok a') : arenaLen a' = arenaLen a + 1 := by
  unfold verified_arena.Arena.push at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have := Leap.Refinement.Models.vec_push_val hv
  simp [arenaLen, this]
  omega

private theorem name_map_mut_spec {ev : env.Environment} {m : storage.Map (alloc.sync.Arc Str) U32}
    {back : storage.Map (alloc.sync.Arc Str) U32 → env.Environment}
    (h : env.Environment.name_map_mut ev = ok (m, back)) (m' : storage.Map (alloc.sync.Arc Str) U32) :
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
      (alloc.sync.Arc.deref ev.name_map) key n = ok m2)
    (hmap : alloc.sync.Arc.deref ev'.name_map = m2) : NamesGrow ev ev' := by
  refine ⟨hlen, fun hb q => ?_⟩
  unfold nameGet
  rw [hmap, map_get_insert _ _ _ _ _ _ (core.clone.CloneArc Str) lawfulEq_arcStr (f := fun x => x)
    (fun _ => rfl) lawfulEq_str hins q]
  by_cases hq : q = key
  · exact .inr ⟨n, by simp [hq], hn (hlen.trans hb)⟩
  · simp only [hq, ↓reduceIte]
    exact .inl trivial

/-- A name handle returned by the checked narrowing conversion has the input index's value. -/
theorem name_index_val {i : Usize} {r : core.result.Result U32 core.num.error.TryFromIntError}
    {n : U32} {msg : Str}
    (hr : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from i = ok r)
    (hn0 : core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug r msg = ok n) :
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
  bindings : ∀ q m, nameGet ev q = ok (some m) → nameGet ev' q = ok (some m)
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

theorem intern_name_frame {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    (h : env.Environment.intern_name ev key = ok (n, ev')) : NameInternFrame ev ev' := by
  unfold env.Environment.intern_name at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨n0, hn0, h⟩ := bind_eq_ok h
  have hidx := name_index_val hr hn0
  obtain ⟨⟨e, back⟩, _, h⟩ := bind_eq_ok h
  cases e with
  | Occupied found =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨NamesGrow.refl _, fun _ _ h => h, fun hn hk he => ⟨hn, hk, he, .refl _⟩⟩
  | Vacant entry =>
    obtain ⟨⟨⟨key1, entry1⟩, wkb⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inr p =>
      cases Result.ok_injective h
      cases key1 with
      | Root =>
        obtain ⟨rfl⟩ := Result.ok_injective hs
        exact ⟨NamesGrow.refl _, fun _ _ h => h, fun hn hk he => ⟨hn, hk, he, .refl _⟩⟩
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
      simp only [lift, bind_ok, alloc.sync.Arc.clone] at h
      obtain ⟨display, _, h⟩ := bind_eq_ok h
      obtain ⟨_, hguard, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨a, ha, h⟩ := bind_eq_ok h
      obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      have keys : ∀ (hn : InMemoryArenaWF ev.names) (hk : InMemoryArenaWF ev.name_keys),
          arenaLen ev.name_keys = arenaLen ev.names → InMemoryArenaWF a2 ∧ InMemoryArenaWF a ∧
          arenaLen a = arenaLen a2 ∧ ArenaExtends ev.name_keys a := by
        intro hn hk hl
        have hroom : arenaLen ev.names < Usize.max := by
          rw [← arena_len_spec hn hi, ← hidx]
          exact name_index_room (Layered.Terms.massert_ok hguard)
        obtain ⟨hn', _, hln, _⟩ := arena_push_spec hn hroom ha2
        obtain ⟨hk', hx, hlk, _⟩ := arena_push_spec hk (hl ▸ hroom) ha
        exact ⟨hn', hk', by rw [hln, hlk, hl], hx⟩
      split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨⟨by change arenaLen ev.names ≤ arenaLen a2; rw [arena_push_len ha2]; omega,
          fun _ _ => .inl rfl⟩, fun _ _ h => h, keys⟩
      · obtain ⟨⟨m1, nmb⟩, hnm, h⟩ := bind_eq_ok h
        obtain ⟨m2, hins, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨hm1, hmap, hnames⟩ := name_map_mut_spec hnm m2
        subst hm1
        have hkeys : (nmb m2).name_keys = a := by
          unfold env.Environment.name_map_mut at hnm
          obtain ⟨⟨_, _⟩, _, hnm⟩ := bind_eq_ok hnm
          obtain ⟨⟨_, _⟩, hmm, hnm⟩ := bind_eq_ok hnm
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnm)
          unfold alloc.sync.Arc.make_mut at hmm
          cases Result.ok_injective hmm
          rfl
        refine ⟨insert_grow (fun hb => (hidx.trans (arena_len_of_bounded hb hi)).symm.le) (by rw [hnames, arena_push_len ha2]; omega) hins hmap, ?_, ?_⟩
        · intro q m hold
          unfold nameGet at hold ⊢
          simp only [hmap, alloc.sync.Arc.deref]
          rw [map_get_insert _ _ _ _ _ _ (core.clone.CloneArc Str) lawfulEq_arcStr
            (B := core.borrow.BorrowArc Str) (f := fun x => x) (fun _ => rfl) lawfulEq_str hins q]
          split
          · rename_i hq
            subst q
            unfold storage.Map.contains_key at hb
            obtain ⟨o, ho, hb⟩ := bind_eq_ok hb
            have hstable : alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash =
                Str.Insts.Leap_kernelStorageStableHash := by
              unfold alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash Str.Insts.Leap_kernelStorageStableHash
              congr 1
              funext text
              simp only [alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash.stable_hash, alloc.sync.Arc.deref, lift, bind_ok]
            rw [hstable] at ho hold
            have heq : o = some m := Result.ok_injective (ho.symm.trans hold)
            subst o
            cases Result.ok_injective hb
            contradiction
          · exact hold
        · change (∀ _ _ _, InMemoryArenaWF (nmb m2).names ∧ _)
          rw [hnames, hkeys]
          exact keys

theorem name_loop_frame (s : Str) (bytes : Slice U8) :
    ∀ (ev : env.Environment) (n : U32) (start i : Usize) (res : U32 × env.Environment),
      env.Environment.name_loop s ev bytes n start i = ok res → NameInternFrame ev res.2 := by
  partial_induct env.Environment.name_loop
  intro loop ih ev n start i res h
  dsimp only at h
  split at h
  · obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨⟨ev1, n1, start1⟩, hb, h⟩ := bind_eq_ok h
    obtain ⟨i3, _, h⟩ := bind_eq_ok h
    have hk1 : NameInternFrame ev ev1 := by
      cases s1 with
      | inr t =>
        cases Result.ok_injective hb
        split at hs1
        · cases Result.ok_injective hs1
        · obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · cases Result.ok_injective hs1
          · cases Result.ok_injective hs1
            exact NameInternFrame.refl _
      | inl _ =>
        obtain ⟨⟨ev2, n2⟩, hb2, hb⟩ := bind_eq_ok hb
        obtain ⟨start2, _, hb⟩ := bind_eq_ok hb
        cases Result.ok_injective hb
        split at hb2
        · obtain ⟨s2, _, hb2⟩ := bind_eq_ok hb2
          obtain ⟨⟨n3, ev3⟩, hsn, hb2⟩ := bind_eq_ok hb2
          cases Result.ok_injective hb2
          unfold env.Environment.str_name at hsn
          obtain ⟨_, _, hsn⟩ := bind_eq_ok hsn
          exact intern_name_frame hsn
        · cases Result.ok_injective hb2
          exact NameInternFrame.refl _
    exact hk1.trans (ih ev1 n1 start1 i3 res h)
  · cases Result.ok_injective h
    exact NameInternFrame.refl _

theorem name_frame {ev ev' : env.Environment} {s : Str} {n : U32}
    (h : env.Environment.name ev s = ok (n, ev')) : NameInternFrame ev ev' := by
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

theorem intern_name_grow {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    (h : env.Environment.intern_name ev key = ok (n, ev')) : NamesGrow ev ev' :=
  (intern_name_frame h).grow

theorem name_grow {ev ev' : env.Environment} {s : Str} {n : U32}
    (h : env.Environment.name ev s = ok (n, ev')) : NamesGrow ev ev' :=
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
    (hi : verified_arena.Arena.len ev.names = ok i) (hroom : i.val < Usize.max)
    (ha2 : verified_arena.Arena.push ev.names x = ok a2)
    (hn : ev'.names = a2) : NamesKeep ev ev' := fun hw => by
  have hb : arenaLen ev.names < Usize.max := (arena_len_spec hw hi) ▸ hroom
  obtain ⟨hw', hx, -⟩ := arena_push_spec hw hb ha2
  rw [hn]
  exact ⟨hw', hx⟩

theorem intern_name_keep {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    (h : env.Environment.intern_name ev key = ok (n, ev')) : NamesKeep ev ev' := by
  unfold env.Environment.intern_name at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨n0, hn0, h⟩ := bind_eq_ok h
  have hidx := name_index_val hr hn0
  obtain ⟨⟨e, back⟩, _, h⟩ := bind_eq_ok h
  cases e with
  | Occupied found =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact NamesKeep.refl _
  | Vacant entry =>
    obtain ⟨⟨⟨key1, entry1⟩, wkb⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inr p =>
      cases Result.ok_injective h
      cases key1 with
      | Root =>
        obtain ⟨rfl⟩ := Result.ok_injective hs
        exact NamesKeep.refl _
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
      simp only [lift, bind_ok, alloc.sync.Arc.clone] at h
      obtain ⟨display, _, h⟩ := bind_eq_ok h
      obtain ⟨_, hguard, h⟩ := bind_eq_ok h
      have hroom := name_index_room (Layered.Terms.massert_ok hguard)
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact names_push_keep hi (hidx ▸ hroom) ha2 rfl
      · obtain ⟨⟨m1, nmb⟩, hnm, h⟩ := bind_eq_ok h
        obtain ⟨m2, hins, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact names_push_keep hi (hidx ▸ hroom) ha2 (name_map_mut_spec hnm m2).2.2

theorem name_loop_keep (s : Str) (bytes : Slice U8) :
    ∀ (ev : env.Environment) (n : U32) (start i : Usize) (res : U32 × env.Environment),
      env.Environment.name_loop s ev bytes n start i = ok res → NamesKeep ev res.2 := by
  partial_induct env.Environment.name_loop
  intro loop ih ev n start i res h
  dsimp only at h
  split at h
  · obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨⟨ev1, n1, start1⟩, hb, h⟩ := bind_eq_ok h
    obtain ⟨i3, _, h⟩ := bind_eq_ok h
    have hk1 : NamesKeep ev ev1 := by
      cases s1 with
      | inr t =>
        cases Result.ok_injective hb
        split at hs1
        · cases Result.ok_injective hs1
        · obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · cases Result.ok_injective hs1
          · cases Result.ok_injective hs1
            exact NamesKeep.refl _
      | inl _ =>
        obtain ⟨⟨ev2, n2⟩, hb2, hb⟩ := bind_eq_ok hb
        obtain ⟨start2, _, hb⟩ := bind_eq_ok hb
        cases Result.ok_injective hb
        split at hb2
        · obtain ⟨s2, _, hb2⟩ := bind_eq_ok hb2
          obtain ⟨⟨n3, ev3⟩, hsn, hb2⟩ := bind_eq_ok hb2
          cases Result.ok_injective hb2
          unfold env.Environment.str_name at hsn
          obtain ⟨_, _, hsn⟩ := bind_eq_ok hsn
          exact intern_name_keep hsn
        · cases Result.ok_injective hb2
          exact NamesKeep.refl _
    exact hk1.trans (ih ev1 n1 start1 i3 res h)
  · cases Result.ok_injective h
    exact NamesKeep.refl _

theorem name_keep {ev ev' : env.Environment} {s : Str} {n : U32}
    (h : env.Environment.name ev s = ok (n, ev')) : NamesKeep ev ev' := by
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
  InMemoryArenaWF ev.names → ∀ (q : Str) (n : U32), nameGet ev' q = ok (some n) →
    nameGet ev q ≠ ok (some n) → arenaCell ev'.names n.val = some q

theorem NewCells.refl (ev : env.Environment) : NewCells ev ev := fun _ _ _ h h' => absurd h h'

theorem NewCells.trans {a b c : env.Environment} (k1 : NamesKeep a b) (h1 : NewCells a b)
    (h2 : NewCells b c) (k2 : NamesKeep b c) : NewCells a c := fun hw q n hc ha => by
  obtain ⟨hwb, _⟩ := k1 hw
  obtain ⟨_, hxc⟩ := k2 hwb
  by_cases hb : nameGet b q = ok (some n)
  · exact hxc _ _ (h1 hw q n hb ha)
  · exact h2 hwb q n hc hb

private theorem insert_cells {ev ev' : env.Environment} {key : alloc.sync.Arc Str} {n : U32}
    {m2 : storage.Map (alloc.sync.Arc Str) U32}
    (hcell : InMemoryArenaWF ev.names → arenaCell ev'.names n.val = some key)
    (hins : storage.Map.insert (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
      (alloc.sync.Arc.deref ev.name_map) key n = ok m2)
    (hmap : alloc.sync.Arc.deref ev'.name_map = m2) : NewCells ev ev' := fun hw q n' hq hne => by
  unfold nameGet at hq hne
  rw [hmap, map_get_insert _ _ _ _ _ _ (core.clone.CloneArc Str) lawfulEq_arcStr (f := fun x => x)
    (fun _ => rfl) lawfulEq_str hins q] at hq
  by_cases e : q = key
  · simp only [e, ↓reduceIte] at hq
    cases Result.ok_injective hq
    rw [e]; exact hcell hw
  · simp only [e, ↓reduceIte] at hq
    exact absurd hq hne

theorem intern_name_cells {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    (h : env.Environment.intern_name ev key = ok (n, ev')) : NewCells ev ev' := by
  unfold env.Environment.intern_name at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨n0, hn0, h⟩ := bind_eq_ok h
  have hidx := name_index_val hr hn0
  obtain ⟨⟨e, back⟩, _, h⟩ := bind_eq_ok h
  cases e with
  | Occupied found =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact NewCells.refl _
  | Vacant entry =>
    obtain ⟨⟨⟨key1, entry1⟩, wkb⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inr p =>
      cases Result.ok_injective h
      cases key1 with
      | Root =>
        obtain ⟨rfl⟩ := Result.ok_injective hs
        exact NewCells.refl _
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
      simp only [lift, bind_ok, alloc.sync.Arc.clone] at h
      obtain ⟨display, _, h⟩ := bind_eq_ok h
      obtain ⟨_, hguard, h⟩ := bind_eq_ok h
      have hroom := name_index_room (Layered.Terms.massert_ok hguard)
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact fun _ _ _ hsame hne => absurd hsame hne
      · obtain ⟨⟨m1, nmb⟩, hnm, h⟩ := bind_eq_ok h
        obtain ⟨m2, hins, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨hm1, hmap, hnames⟩ := name_map_mut_spec hnm m2
        subst hm1
        refine insert_cells (fun hw => ?_) hins hmap
        obtain ⟨-, -, -, hc, -⟩ := arena_push_spec hw ((hidx.trans (arena_len_spec hw hi)) ▸ hroom) ha2
        rw [hnames, hidx, arena_len_spec hw hi, hc]

theorem name_loop_cells (s : Str) (bytes : Slice U8) :
    ∀ (ev : env.Environment) (n : U32) (start i : Usize) (res : U32 × env.Environment),
      env.Environment.name_loop s ev bytes n start i = ok res → NewCells ev res.2 ∧ NamesKeep ev res.2 := by
  partial_induct env.Environment.name_loop
  intro loop ih ev n start i res h
  dsimp only at h
  split at h
  · obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨⟨ev1, n1, start1⟩, hb, h⟩ := bind_eq_ok h
    obtain ⟨i3, _, h⟩ := bind_eq_ok h
    have hk1 : NewCells ev ev1 ∧ NamesKeep ev ev1 := by
      cases s1 with
      | inr t =>
        cases Result.ok_injective hb
        split at hs1
        · cases Result.ok_injective hs1
        · obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · cases Result.ok_injective hs1
          · cases Result.ok_injective hs1
            exact ⟨NewCells.refl _, NamesKeep.refl _⟩
      | inl _ =>
        obtain ⟨⟨ev2, n2⟩, hb2, hb⟩ := bind_eq_ok hb
        obtain ⟨start2, _, hb⟩ := bind_eq_ok hb
        cases Result.ok_injective hb
        split at hb2
        · obtain ⟨s2, _, hb2⟩ := bind_eq_ok hb2
          obtain ⟨⟨n3, ev3⟩, hsn, hb2⟩ := bind_eq_ok hb2
          cases Result.ok_injective hb2
          unfold env.Environment.str_name at hsn
          obtain ⟨_, _, hsn⟩ := bind_eq_ok hsn
          exact ⟨intern_name_cells hsn, intern_name_keep hsn⟩
        · cases Result.ok_injective hb2
          exact ⟨NewCells.refl _, NamesKeep.refl _⟩
    obtain ⟨hc2, hk2⟩ := ih ev1 n1 start1 i3 res h
    exact ⟨NewCells.trans hk1.2 hk1.1 hc2 hk2, hk1.2.trans hk2⟩
  · cases Result.ok_injective h
    exact ⟨NewCells.refl _, NamesKeep.refl _⟩

theorem name_cells {ev ev' : env.Environment} {s : Str} {n : U32}
    (h : env.Environment.name ev s = ok (n, ev')) : NewCells ev ev' := by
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
