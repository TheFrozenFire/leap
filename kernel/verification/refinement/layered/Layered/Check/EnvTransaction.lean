import Layered.Check.MapJournal
import Layered.Check.EnvNames
import Layered.Check.InternName

/-!
# Environment Transactions (`env.rs:231-269`)

`Environment::begin_transaction` freezes the name arenas and opens a checkpoint on the declaration
map, the name map and the name interner; `commit_transaction` closes it, and `rollback_transaction`
rolls the three maps back and truncates the name arenas to the length `begin_transaction` returned.
`EnvJournaled ev snaps` records the environments at the open checkpoints, outermost first: each map
is `Journaled` with their states over its unchanged flat base, and their name arenas are prefixes of
each other and of the current ones. Rollback then gives an environment that `EnvAgrees` with the
innermost checkpoint's, and commit one that agrees with the current environment.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Check

/-! ### Exclusive `Arc` borrows and arena truncation -/

/-- The `Arc::get_mut` contract: the only holder gets the contents and writes back what it is given. -/
def ArcGetMutLaw : Prop :=
  ∀ {T : Type} (x : alloc.sync.Arc T) (o : Option T) (back : Option T → alloc.sync.Arc T),
    alloc.sync.Arc.get_mut alloc.alloc.Global x = ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y)

theorem arc_exclusive_mut_ok (hArc : ArcGetMutLaw) {T : Type} {a : alloc.sync.Arc T} {t : T}
    {back : T → alloc.sync.Arc T} (h : verified_exclusive.arc_exclusive_mut a = ok (t, back)) :
    t = a ∧ ∀ y, back y = y := by
  unfold verified_exclusive.arc_exclusive_mut at h
  obtain ⟨⟨o, gb⟩, hgm, h⟩ := bind_eq_ok h
  rcases hArc a o gb hgm with ⟨rfl, _⟩ | ⟨rfl, hback⟩
  · obtain ⟨_, hexp, _⟩ := bind_eq_ok h
    simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
  · obtain ⟨⟨t0, eb⟩, hexp, h⟩ := bind_eq_ok h
    simp only [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
    rcases Prod.mk.inj (Result.ok_injective hexp) with ⟨rfl, rfl⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, fun y => hback y⟩

/-- The cells of an in-memory arena, in order. -/
def arenaVals {α : Type} (a : verified_arena.Arena α) : List α := a.base.values.val ++ a.tail.val

theorem arenaVals_length {α : Type} {a : verified_arena.Arena α} (hwf : InMemoryArenaWF a) :
    (arenaVals a).length = arenaLen a := by
  simp [arenaVals, arenaLen, hwf.baseLen]

theorem arenaCell_eq_vals {α : Type} {a : verified_arena.Arena α} (hwf : InMemoryArenaWF a) (i : Nat) :
    arenaCell a i = (arenaVals a)[i]? :=
  arenaCell_eq_append hwf i

theorem arena_freeze_vals {α : Type} (hArc : ArcGetMutLaw) {a a' : verified_arena.Arena α}
    (hwf : InMemoryArenaWF a) (h : verified_arena.Arena.freeze a = ok (true, a')) :
    InMemoryArenaWF a' ∧ arenaVals a' = arenaVals a := by
  obtain ⟨hwf', -, -, hcell⟩ := arena_freeze_spec hwf (fun x o back hg => hArc x o back hg) h
  refine ⟨hwf', List.ext_getElem? fun i => ?_⟩
  rw [← arenaCell_eq_vals hwf', ← arenaCell_eq_vals hwf, hcell]

private theorem usize_sub_ok {x y z : Usize} (h : x - y = ok z) : y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have hs := UScalar.sub_equiv x y
  rw [h] at hs
  simp only [Result.match.ok] at hs
  exact ⟨hs.1, by omega⟩

/-- A successful `Arena::truncate` (`verified_arena.rs`) keeps the first `n` cells of an in-memory
arena. -/
theorem arena_truncate_vals {α : Type} (hArc : ArcGetMutLaw) {a a' : verified_arena.Arena α} {n : Usize}
    (hwf : InMemoryArenaWF a) (h : verified_arena.Arena.truncate a n = ok (true, a')) :
    InMemoryArenaWF a' ∧ arenaVals a' = (arenaVals a).take n.val := by
  have hb := hwf.baseLen
  have hbd := hwf.bounded
  unfold verified_arena.Arena.truncate at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok, storage.Base.impl.len] at h
  split at h
  · rename_i hge
    have hge' : a.base.len.val ≤ n.val := by simpa [GE.ge, UScalar.le_equiv] using hge
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    have hsub := usize_sub_ok hi2
    simp only [alloc.vec.Vec.truncate, bind_ok] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨⟨hwf.unpacked, hb, ?_⟩, ?_⟩
    · simp only [arenaLen, alloc.vec.Vec.from_val, List.length_take] at hbd ⊢
      omega
    · simp only [arenaVals, alloc.vec.Vec.from_val]
      rw [List.take_append, List.take_of_length_le (l := a.base.values.val) (i := n.val) (by omega), hsub.2, hb]
  · rename_i hlt
    have hlt' : n.val < a.base.len.val := by simpa [GE.ge, UScalar.le_equiv] using hlt
    split at h
    · cases Result.ok_injective h
    · obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      simp only [alloc.vec.Vec.is_empty] at hb1
      cases Result.ok_injective hb1
      split at h
      · rename_i hemp
        have htail : a.tail.val = [] := List.isEmpty_iff.mp hemp
        split at h
        · cases Result.ok_injective h
        · obtain ⟨⟨base, back⟩, hex, h⟩ := bind_eq_ok h
          obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hex
          obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
          simp only [storage.Base.can_rewind, hwf.unpacked] at hb2
          cases Result.ok_injective hb2
          simp only [↓reduceIte] at h
          obtain ⟨base1, ht, h⟩ := bind_eq_ok h
          simp only [storage.Base.truncate, hwf.unpacked, alloc.vec.Vec.truncate, bind_ok, lift,
            core.cmp.impls.OrdUsize.min] at ht
          cases Result.ok_injective ht
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          rw [hback]
          have hmin : (if n < a.base.len then n else a.base.len) = n := by
            simp only [show n < a.base.len from hlt', ↓reduceIte]
          refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩
          · simp only [alloc.vec.Vec.from_val, List.length_take]
            rw [hmin]
            omega
          · simp only [arenaLen, htail] at hbd ⊢
            rw [hmin]
            omega
          · simp only [arenaVals, alloc.vec.Vec.from_val, htail, List.append_nil]
      · cases Result.ok_injective h

/-! ### Keys -/

theorem lawfulKey_u32 : LawfulKey core.cmp.EqU32 core.clone.CloneU32 := ⟨lawfulEq_u32, fun _ => rfl⟩

theorem lawfulKey_arcStr :
    LawfulKey (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq) (core.clone.CloneArc Str) :=
  ⟨lawfulEq_arcStr, fun _ => rfl⟩

theorem lawfulKey_nameKey : LawfulKey env.NameKey.Insts.CoreCmpEq env.NameKey.Insts.CoreCloneClone :=
  ⟨lawfulEq_nameKey, fun k => by
    cases k <;> simp [env.NameKey.Insts.CoreCloneClone.clone, lift, alloc.sync.Arc.clone]⟩

/-! ### The environment's checkpoints -/

/-- Two environments with the same lookups: the same declaration map, name map and name interner
states over the same flat bases, and the same name arenas. -/
def EnvAgrees (ev e : env.Environment) : Prop :=
  mapSnap ev.decls = mapSnap e.decls ∧ ev.decls.flat = e.decls.flat ∧
    mapSnap ev.name_map = mapSnap e.name_map ∧ ev.name_map.flat = e.name_map.flat ∧
    mapSnap ev.name_intern = mapSnap e.name_intern ∧ ev.name_intern.flat = e.name_intern.flat ∧
    arenaVals ev.names = arenaVals e.names ∧ arenaVals ev.name_keys = arenaVals e.name_keys

/-- The name arenas of one environment are prefixes of another's. -/
def NamesPrefix (e e' : env.Environment) : Prop :=
  arenaVals e.names <+: arenaVals e'.names ∧ arenaVals e.name_keys <+: arenaVals e'.name_keys

/-- The environments at the open checkpoints of `ev`, outermost first: its maps are journaled with
their states over unchanged flat bases, and their name arenas extend one another up to `ev`'s. -/
def EnvJournaled (ev : env.Environment) (snaps : List env.Environment) : Prop :=
  Journaled ev.decls (snaps.map fun e => mapSnap e.decls) ∧ (∀ e ∈ snaps, e.decls.flat = ev.decls.flat) ∧
    Journaled ev.name_map (snaps.map fun e => mapSnap e.name_map) ∧
    (∀ e ∈ snaps, e.name_map.flat = ev.name_map.flat) ∧
    Journaled ev.name_intern (snaps.map fun e => mapSnap e.name_intern) ∧
    (∀ e ∈ snaps, e.name_intern.flat = ev.name_intern.flat) ∧
    (snaps ++ [ev]).Pairwise NamesPrefix

theorem namesPrefix_congr {e x y : env.Environment} (hx : NamesPrefix e x)
    (hN : arenaVals y.names = arenaVals x.names) (hK : arenaVals y.name_keys = arenaVals x.name_keys) :
    NamesPrefix e y := by
  unfold NamesPrefix at *
  rw [hN, hK]
  exact hx

theorem pairwise_snoc_replace {l : List env.Environment} {x y : env.Environment}
    (h : (l ++ [x]).Pairwise NamesPrefix)
    (hN : arenaVals y.names = arenaVals x.names) (hK : arenaVals y.name_keys = arenaVals x.name_keys) :
    (l ++ [y]).Pairwise NamesPrefix := by
  obtain ⟨hl, -, hlx⟩ := List.pairwise_append.mp h
  refine List.pairwise_append.mpr ⟨hl, List.pairwise_singleton _ _, fun z hz w hw => ?_⟩
  rw [List.mem_singleton] at hw
  subst hw
  exact namesPrefix_congr (hlx z hz x (List.mem_singleton_self x)) hN hK

/-- `Environment::begin_transaction` opens a checkpoint at the current environment and returns the
length of its name arena. -/
theorem env_begin_journaled (hArc : ArcGetMutLaw) {ev ev' : env.Environment} {n : Usize}
    {snaps : List env.Environment} (hj : EnvJournaled ev snaps) (hwfN : InMemoryArenaWF ev.names)
    (hwfK : InMemoryArenaWF ev.name_keys) (h : env.Environment.begin_transaction ev = ok (.Ok n, ev')) :
    EnvJournaled ev' (snaps ++ [ev]) ∧ EnvAgrees ev' ev ∧ n.val = arenaLen ev.names ∧
      InMemoryArenaWF ev'.names ∧ InMemoryArenaWF ev'.name_keys ∧ ev'.checking_cache = none := by
  obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
  unfold env.Environment.begin_transaction at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  obtain ⟨⟨b2, a⟩, hfr, h⟩ := bind_eq_ok h
  obtain ⟨_, hb2, h⟩ := bind_eq_ok h
  rw [Layered.Terms.massert_ok hb2] at hfr
  obtain ⟨⟨b3, a1⟩, hfr1, h⟩ := bind_eq_ok h
  obtain ⟨_, hb3, h⟩ := bind_eq_ok h
  rw [Layered.Terms.massert_ok hb3] at hfr1
  obtain ⟨⟨m, back⟩, hex, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hex
  obtain ⟨md, hmd, h⟩ := bind_eq_ok h
  obtain ⟨⟨m2, back1⟩, hex1, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback1⟩ := arc_exclusive_mut_ok hArc hex1
  obtain ⟨mn, hmn, h⟩ := bind_eq_ok h
  obtain ⟨mi, hmi, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨hn, hev⟩ := Prod.mk.inj (Result.ok_injective h)
  cases hn
  obtain ⟨hwfA, hvA⟩ := arena_freeze_vals hArc hwfN hfr
  obtain ⟨hwfA1, hvA1⟩ := arena_freeze_vals hArc hwfK hfr1
  have hD : ev'.decls = md := by rw [← hev, hback]
  have hM : ev'.name_map = mn := by rw [← hev, hback1]
  have hI : ev'.name_intern = mi := by rw [← hev]
  have hN : ev'.names = a := by rw [← hev]
  have hK : ev'.name_keys = a1 := by rw [← hev]
  have hC : ev'.checking_cache = none := by rw [← hev]
  obtain ⟨hjd', hsd, hfd'⟩ := journaled_begin _ _ _ hjd hmd
  obtain ⟨hjn', hsn, hfn'⟩ := journaled_begin _ _ _ hjn hmn
  obtain ⟨hji', hsi, hfi'⟩ := journaled_begin _ _ _ hji hmi
  have hlen : n.val = arenaLen ev.names := by
    rw [arena_len_spec hi, ← arenaVals_length hwfA, hvA, arenaVals_length hwfN]
  have hvN' : arenaVals ev'.names = arenaVals ev.names := by rw [hN, hvA]
  have hvK' : arenaVals ev'.name_keys = arenaVals ev.name_keys := by rw [hK, hvA1]
  unfold EnvJournaled EnvAgrees
  rw [hD, hM, hI, hN, hK]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨hsd, hfd', hsn, hfn', hsi, hfi', hvA, hvA1⟩, ?_, hwfA, hwfA1, hC⟩
  · simpa only [List.map_append, List.map_cons, List.map_nil] using hjd'
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rw [hfd e he, hfd']
    · rw [List.mem_singleton] at he; subst he; exact hfd'.symm
  · simpa only [List.map_append, List.map_cons, List.map_nil] using hjn'
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rw [hfn e he, hfn']
    · rw [List.mem_singleton] at he; subst he; exact hfn'.symm
  · simpa only [List.map_append, List.map_cons, List.map_nil] using hji'
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rw [hfi e he, hfi']
    · rw [List.mem_singleton] at he; subst he; exact hfi'.symm
  · refine List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _, fun z hz w hw => ?_⟩
    rw [List.mem_singleton] at hw
    rw [hw]
    rcases List.mem_append.mp hz with hz | hz
    · exact namesPrefix_congr ((List.pairwise_append.mp hpw).2.2 z hz ev (List.mem_singleton_self ev)) hvN' hvK'
    · rw [List.mem_singleton] at hz
      rw [hz]
      exact ⟨⟨[], by rw [hvN', List.append_nil]⟩, ⟨[], by rw [hvK', List.append_nil]⟩⟩
  · exact hlen

/-- `Environment::commit_transaction` closes the innermost checkpoint and keeps the environment's
lookups. -/
theorem env_commit_journaled (hArc : ArcGetMutLaw) {ev ev' e0 : env.Environment}
    {snaps : List env.Environment} (hj : EnvJournaled ev (snaps ++ [e0]))
    (h : env.Environment.commit_transaction ev = ok ev') :
    EnvJournaled ev' snaps ∧ EnvAgrees ev' ev ∧ ev'.names = ev.names ∧ ev'.name_keys = ev.name_keys ∧
      ev'.checking_cache = ev.checking_cache := by
  obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
  unfold env.Environment.commit_transaction at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨m, back⟩, hex, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hex
  obtain ⟨md, hmd, h⟩ := bind_eq_ok h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨m2, back1⟩, hex1, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback1⟩ := arc_exclusive_mut_ok hArc hex1
  obtain ⟨mn, hmn, h⟩ := bind_eq_ok h
  obtain ⟨mi, hmi, h⟩ := bind_eq_ok h
  have hev := Result.ok_injective h
  have hD : ev'.decls = md := by rw [← hev, hback]
  have hM : ev'.name_map = mn := by rw [← hev, hback1]
  have hI : ev'.name_intern = mi := by rw [← hev]
  have hN : ev'.names = ev.names := by rw [← hev]
  have hK : ev'.name_keys = ev.name_keys := by rw [← hev]
  have hC : ev'.checking_cache = ev.checking_cache := by rw [← hev]
  simp only [List.map_append, List.map_cons, List.map_nil] at hjd hjn hji
  obtain ⟨hjd', hsd, hfd'⟩ := journaled_commit _ _ _ hjd hmd
  obtain ⟨hjn', hsn, hfn'⟩ := journaled_commit _ _ _ hjn hmn
  obtain ⟨hji', hsi, hfi'⟩ := journaled_commit _ _ _ hji hmi
  unfold EnvJournaled EnvAgrees
  rw [hD, hM, hI, hN, hK]
  refine ⟨⟨hjd', fun e he => ?_, hjn', fun e he => ?_, hji', fun e he => ?_, ?_⟩,
    ⟨hsd, hfd', hsn, hfn', hsi, hfi', rfl, rfl⟩, rfl, rfl, hC⟩
  · rw [hfd', hfd e (List.mem_append_left _ he)]
  · rw [hfn', hfn e (List.mem_append_left _ he)]
  · rw [hfi', hfi e (List.mem_append_left _ he)]
  · have hsub : (snaps ++ [ev]).Sublist (snaps ++ [e0] ++ [ev]) :=
      List.Sublist.append_right (List.sublist_append_left _ _) _
    exact pairwise_snoc_replace (hpw.sublist hsub) (by rw [hN]) (by rw [hK])

/-- `Environment::rollback_transaction` to the name-arena length of the innermost checkpoint gives an
environment that agrees with that checkpoint's, and closes it. -/
theorem env_rollback_journaled (hArc : ArcGetMutLaw) {ev ev' e0 : env.Environment} {n : Usize}
    {snaps : List env.Environment} (hj : EnvJournaled ev (snaps ++ [e0])) (hwfN : InMemoryArenaWF ev.names)
    (hwfK : InMemoryArenaWF ev.name_keys) (hn : n.val = (arenaVals e0.names).length)
    (hnk : n.val = (arenaVals e0.name_keys).length)
    (h : env.Environment.rollback_transaction ev n = ok ev') :
    EnvJournaled ev' snaps ∧ EnvAgrees ev' e0 ∧ InMemoryArenaWF ev'.names ∧ InMemoryArenaWF ev'.name_keys ∧
      ev'.checking_cache = none := by
  obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
  unfold env.Environment.rollback_transaction at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨i, i1⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨m, back⟩, hex, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hex
  obtain ⟨md, hmd, h⟩ := bind_eq_ok h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨i2, i3⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨m2, back1⟩, hex1, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback1⟩ := arc_exclusive_mut_ok hArc hex1
  obtain ⟨mn, hmn, h⟩ := bind_eq_ok h
  obtain ⟨mi, hmi, h⟩ := bind_eq_ok h
  obtain ⟨⟨b2, a⟩, hfr, h⟩ := bind_eq_ok h
  obtain ⟨_, hb2, h⟩ := bind_eq_ok h
  rw [Layered.Terms.massert_ok hb2] at hfr
  obtain ⟨⟨b3, a1⟩, hfr1, h⟩ := bind_eq_ok h
  obtain ⟨_, hb3, h⟩ := bind_eq_ok h
  rw [Layered.Terms.massert_ok hb3] at hfr1
  obtain ⟨⟨b4, a2⟩, htr, h⟩ := bind_eq_ok h
  obtain ⟨_, hb4, h⟩ := bind_eq_ok h
  rw [Layered.Terms.massert_ok hb4] at htr
  obtain ⟨⟨b5, a3⟩, htr1, h⟩ := bind_eq_ok h
  obtain ⟨_, hb5, h⟩ := bind_eq_ok h
  rw [Layered.Terms.massert_ok hb5] at htr1
  have hev := Result.ok_injective h
  obtain ⟨hwfA, hvA⟩ := arena_freeze_vals hArc hwfN hfr
  obtain ⟨hwfA1, hvA1⟩ := arena_freeze_vals hArc hwfK hfr1
  obtain ⟨hwfA2, hvA2⟩ := arena_truncate_vals hArc hwfA htr
  obtain ⟨hwfA3, hvA3⟩ := arena_truncate_vals hArc hwfA1 htr1
  have hD : ev'.decls = md := by rw [← hev, hback]
  have hM : ev'.name_map = mn := by rw [← hev, hback1]
  have hI : ev'.name_intern = mi := by rw [← hev]
  have hN : ev'.names = a2 := by rw [← hev]
  have hK : ev'.name_keys = a3 := by rw [← hev]
  have hC : ev'.checking_cache = none := by rw [← hev]
  simp only [List.map_append, List.map_cons, List.map_nil] at hjd hjn hji
  obtain ⟨hjd', hsd, hfd'⟩ := journaled_rollback _ _ _ _ lawfulKey_u32 hjd hmd
  obtain ⟨hjn', hsn, hfn'⟩ := journaled_rollback _ _ _ _ lawfulKey_arcStr hjn hmn
  obtain ⟨hji', hsi, hfi'⟩ := journaled_rollback _ _ _ _ lawfulKey_nameKey hji hmi
  have hp0 : NamesPrefix e0 ev :=
    (List.pairwise_append.mp hpw).2.2 e0 (List.mem_append_right _ (List.mem_singleton_self e0)) ev
      (List.mem_singleton_self ev)
  have hvN : arenaVals a2 = arenaVals e0.names := by
    rw [hvA2, hvA, hn]
    exact (List.prefix_iff_eq_take.mp hp0.1).symm
  have hvK : arenaVals a3 = arenaVals e0.name_keys := by
    rw [hvA3, hvA1, hnk]
    exact (List.prefix_iff_eq_take.mp hp0.2).symm
  have hvN' : arenaVals ev'.names = arenaVals e0.names := by rw [hN, hvN]
  have hvK' : arenaVals ev'.name_keys = arenaVals e0.name_keys := by rw [hK, hvK]
  unfold EnvJournaled EnvAgrees
  rw [hD, hM, hI, hN, hK]
  refine ⟨⟨hjd', fun e he => ?_, hjn', fun e he => ?_, hji', fun e he => ?_, ?_⟩,
    ⟨hsd, ?_, hsn, ?_, hsi, ?_, hvN, hvK⟩, hwfA2, hwfA3, hC⟩
  · rw [hfd', hfd e (List.mem_append_left _ he)]
  · rw [hfn', hfn e (List.mem_append_left _ he)]
  · rw [hfi', hfi e (List.mem_append_left _ he)]
  · have hsub : (snaps ++ [e0]).Sublist (snaps ++ [e0] ++ [ev]) := List.sublist_append_left _ _
    exact pairwise_snoc_replace (hpw.sublist hsub) hvN' hvK'
  · rw [hfd', hfd e0 (List.mem_append_right _ (List.mem_singleton_self e0))]
  · rw [hfn', hfn e0 (List.mem_append_right _ (List.mem_singleton_self e0))]
  · rw [hfi', hfi e0 (List.mem_append_right _ (List.mem_singleton_self e0))]

#print axioms env_begin_journaled
#print axioms env_commit_journaled
#print axioms env_rollback_journaled

end Layered.Check
