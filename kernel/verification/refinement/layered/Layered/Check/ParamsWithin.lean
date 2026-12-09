import Layered.Check.HasOcc
import Layered.Check.Instantiate
import Layered.Check.Iter

/-!
# Universe Scope of a Term (`inductive.rs:85-117`)

`inductive::params_within` walks the polymorphic part of a term and checks every level it mentions with
`verified_level_scope::allowed`; a term it accepts mentions only levels that read over the given
parameters. Monomorphic subterms mention only closed levels, which read over any parameters.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms Layered.Nbe

namespace Layered.Check

/-- `verified_level_scope::allowed`: an allowed level reads over the parameters. -/
theorem level_scope_allowed_denotes {source : verified_arena.Arena level_ast.Univ} {params : Slice U32}
    (hnd : params.val.Nodup) (hw : InMemoryArenaWF source) :
    ∀ {idx : U32}, verified_level_scope.allowed source idx params = Result.ok true →
      ∃ r, RawUnivDenotes (arenaCell source) params.val hnd idx r := by
  partial_induct verified_level_scope.allowed
  intro loop ih idx h
  dsimp only at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hoEq : o = arenaCell source idx.val := by
    have h1 := arena_try_get ho hw
    rw [cast_usize_val] at h1
    exact h1
  subst hoEq
  cases hcell : arenaCell source idx.val with
  | none => rw [hcell] at h; cases Result.ok_injective h
  | some node =>
    rw [hcell] at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases node with
    | Zero => exact ⟨.zero, .zero hcell⟩
    | Param nm =>
      simp only at hs
      obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      have hbT : b = true := Result.ok_injective h
      subst hbT
      have hmem : nm ∈ params.val := by simpa using contains_val hb
      obtain ⟨i, hi, hp⟩ := List.getElem_of_mem hmem
      exact ⟨.param ⟨i, hi⟩, .param hcell hp⟩
    | Succ a =>
      simp only at hs
      split at hs
      · obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        have hbT : b = true := Result.ok_injective h
        subst hbT
        obtain ⟨r, hr⟩ := ih hb
        exact ⟨.succ r, .succ hcell hr⟩
      · cases Result.ok_injective hs
        cases Result.ok_injective h
    | Max a b =>
      cases Result.ok_injective hs
      change (if a < idx then if b < idx then (do let b1 ← loop a; if b1 = true then loop b else Result.ok false)
        else Result.ok false else Result.ok false) = Result.ok true at h
      by_cases ha : a < idx
      · by_cases hb : b < idx
        · simp only [ha, hb, ↓reduceIte] at h
          obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
          cases b1
          · simp at h
          · simp only [↓reduceIte] at h
            obtain ⟨ra, hra⟩ := ih hb1
            obtain ⟨rb, hrb⟩ := ih h
            exact ⟨.max ra rb, .max hcell hra hrb⟩
        · simp only [ha, hb, ↓reduceIte] at h
          cases Result.ok_injective h
      · simp only [ha, ↓reduceIte] at h
        cases Result.ok_injective h
    | IMax a b =>
      cases Result.ok_injective hs
      change (if a < idx then if b < idx then (do let b1 ← loop a; if b1 = true then loop b else Result.ok false)
        else Result.ok false else Result.ok false) = Result.ok true at h
      by_cases ha : a < idx
      · by_cases hb : b < idx
        · simp only [ha, hb, ↓reduceIte] at h
          obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
          cases b1
          · simp at h
          · simp only [↓reduceIte] at h
            obtain ⟨ra, hra⟩ := ih hb1
            obtain ⟨rb, hrb⟩ := ih h
            exact ⟨.imax ra rb, .imax hcell hra hrb⟩
        · simp only [ha, hb, ↓reduceIte] at h
          cases Result.ok_injective h
      · simp only [ha, ↓reduceIte] at h
        cases Result.ok_injective h

/-- A level without parameters reads over any parameters. -/
theorem levelClosedA_denotes {levels : Nat → Option level_ast.Univ} {ps : List U32} {hnd : ps.Nodup}
    {l : U32} (h : LevelClosedA levels l) : ∃ r, RawUnivDenotes levels ps hnd l r := by
  induction h with
  | zero hc => exact ⟨_, .zero hc⟩
  | succ hc _ ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨_, .succ hc hr⟩
  | max hc _ _ iha ihb =>
    obtain ⟨ra, hra⟩ := iha
    obtain ⟨rb, hrb⟩ := ihb
    exact ⟨_, .max hc hra hrb⟩
  | imax hc _ _ iha ihb =>
    obtain ⟨ra, hra⟩ := iha
    obtain ⟨rb, hrb⟩ := ihb
    exact ⟨_, .imax hc hra hrb⟩

/-- A level reads over the parameters `ps`. -/
def InScope (levels : Nat → Option level_ast.Univ) (ps : List U32) (hnd : ps.Nodup) (l : U32) : Prop :=
  ∃ u, UnivDenotes levels ps hnd l u

/-- The term at `x` is monomorphic: its packed cell's polymorphic flag is clear. -/
def NonPoly (t : term.Terms) (x : U32) : Prop :=
  ∃ p, arenaCell t.scope.packed x.val = some p ∧ (p.flags &&& 1#u8) = 0#u8

/-- The walk's invariant: every seen node's own levels satisfy `P`, and its children are seen, still to
visit, or monomorphic. -/
def PWalkOK (t : term.Terms) (P : U32 → Prop)
    (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (todo : List U32) : Prop :=
  ∀ x, SetMem seen x → ∃ n, termCell t.scope x.val = some n ∧ NodeLevelsOK P n ∧
    ∀ c ∈ nodeChildren n, SetMem seen c ∨ c ∈ todo ∨ NonPoly t c

/-- A set of nodes each monomorphic, or with its own levels satisfying `P` and its children in the set. -/
def ScopeClosed (t : term.Terms) (P : U32 → Prop) (F : U32 → Prop) : Prop :=
  ∀ x, F x → NonPoly t x ∨ ∃ n, termCell t.scope x.val = some n ∧ NodeLevelsOK P n ∧
    ∀ c ∈ nodeChildren n, F c

theorem scopeClosed_levelsOK {t : term.Terms} {P : U32 → Prop} {F : U32 → Prop}
    (hok : StoreOK t.u.levels t.scope) (hP : ∀ l, LevelClosedA (arenaCell t.u.levels) l → P l)
    (hF : ScopeClosed t P F) :
    ∀ {x : U32} {raw : RawTerm}, RawTermDenotes (termCell t.scope) x raw → F x → raw.LevelsOK P := by
  sorry

theorem allowed_inScope {t : term.Terms} {ps : Slice U32} (hnd : ps.val.Nodup) (hlw : LevelArenaWF t.u.levels)
    {l : U32} {b : Bool} (h : term.Universes.level_allowed t.u l ps = Result.ok b) (hb : b = true) :
    InScope (arenaCell t.u.levels) ps.val hnd l := by
  subst hb
  unfold term.Universes.level_allowed at h
  obtain ⟨r, hr⟩ := level_scope_allowed_denotes hnd hlw.mem h
  exact ⟨_, r, hr, rfl⟩

theorem const_allowed {t : term.Terms} {ps : Slice U32} (hnd : ps.val.Nodup) (hlw : LevelArenaWF t.u.levels)
    {us : expr_ast.universe_args.UniverseArgs} {s2 : Slice U32} {i2 i' : core.slice.iter.Iter U32}
    (hs2 : expr_ast.universe_args.UniverseArgs.as_slice us = Result.ok s2) (hi : core.slice.Slice.iter s2 = Result.ok i2)
    {b : Bool} (ha : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
      inductive.params_within.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool i2 (t, ps) = Result.ok (b, i'))
    (hb : ¬b = true) :
    ∀ l ∈ UniverseArgs.toList us, InScope (arenaCell t.u.levels) ps.val hnd l := by
  sorry

theorem params_within_loop_ok (ps : Slice U32) (hnd : ps.val.Nodup) :
    ∀ (todo : alloc.vec.Vec U32) (t : term.Terms)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) (r : Bool),
      inductive.params_within_loop ps todo t seen = Result.ok r → r = true →
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels →
      PWalkOK t (InScope (arenaCell t.u.levels) ps.val hnd) seen todo.val →
      ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧ (∀ x, NonPoly t x → F x) ∧
        ScopeClosed t (InScope (arenaCell t.u.levels) ps.val hnd) F := by
  sorry

/-- `inductive::params_within` (`inductive.rs:85-117`): every level of an accepted term reads over the
parameters. -/
theorem params_within_levelsOK {t : term.Terms} {e : U32} {ps : Slice U32} {raw : RawTerm}
    (hnd : ps.val.Nodup) (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels)
    (h : inductive.params_within t e ps = Result.ok true) (hr : RawTermDenotes (termCell t.scope) e raw) :
    raw.LevelsOK (fun l => ∃ u, UnivDenotes (arenaCell t.u.levels) ps.val hnd l u) := by
  unfold inductive.params_within at h
  obtain ⟨y, hy, h⟩ := bind_eq_ok h
  dsimp only at h
  obtain ⟨seen, hseen, h⟩ := bind_eq_ok h
  have hnone : ∀ k, ¬ SetMem seen k := by
    simp only [std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hseen
    unwind hseen
    all_goals (cases Result.ok_injective hseen; simp [SetMem, KernelModel.FiniteMap.empty])
  obtain ⟨F, -, hF2, -, hF4⟩ :=
    params_within_loop_ok ps hnd _ _ _ _ h rfl hok hlw (fun x hx => absurd hx (hnone x))
  refine scopeClosed_levelsOK hok (fun l hl => ?_) hF4 hr (hF2 e ?_)
  · obtain ⟨r, hr⟩ := levelClosedA_denotes (ps := ps.val) (hnd := hnd) hl
    exact ⟨_, r, hr, rfl⟩
  · simp only [lift] at hy
    cases Result.ok_injective hy
    simp [alloc.slice.Slice.into_vec, Std.Array.to_slice, Slice.from_val, alloc.vec.Vec.val]

#print axioms params_within_levelsOK

end Layered.Check
