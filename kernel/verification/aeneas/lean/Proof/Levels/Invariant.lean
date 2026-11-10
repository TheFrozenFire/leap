import Proof.Levels.Representation
import ConLeche.Verify.Level

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Levels

/-- Children of a universe node precede its arena position. Parameters reference the name arena. -/
def Earlier (node : level_ast.Univ) (i : Nat) : Prop :=
  match node with
  | .Succ a => a.val < i
  | .Max a b | .IMax a b => a.val < i ∧ b.val < i
  | _ => True

/-- Reading a constructor using the levels already stored in its arena. -/
inductive NodeReads (names : verified_arena.Arena env.NameKey)
    (a : verified_arena.Arena level_ast.Univ) : level_ast.Univ → ConLeche.Level → Prop
  | zero : NodeReads names a .Zero .zero
  | param {p n} : NameReads names p n →
      NodeReads names a (.Param p) (.param (ConLeche.Name.ofLeanName n))
  | succ {j u} : LevelReads names a j u → NodeReads names a (.Succ j) (.succ u)
  | max {j k u v} : LevelReads names a j u → LevelReads names a k v →
      NodeReads names a (.Max j k) (.max u v)
  | imax {j k u v} : LevelReads names a j u → LevelReads names a k v →
      NodeReads names a (.IMax j k) (.imax u v)

theorem NodeReads.mono {names a b node u} (h : NodeReads names a node u)
    (he : ArenaExtends a b) : NodeReads names b node u := by
  cases h with
  | zero => exact .zero
  | param hn => exact .param hn
  | succ hu => exact .succ (hu.mono (.refl _) he)
  | max hu hv => exact .max (hu.mono (.refl _) he) (hv.mono (.refl _) he)
  | imax hu hv => exact .imax (hu.mono (.refl _) he) (hv.mono (.refl _) he)

theorem NodeReads.at {names a node u i} (h : NodeReads names a node u)
    (hi : (arenaData a)[i.val]? = some node) : LevelReads names a i u := by
  cases h with
  | zero => exact .zero hi
  | param hn => exact .param hi hn
  | succ hu => exact .succ hi hu
  | max hu hv => exact .max hi hu hv
  | imax hu hv => exact .imax hi hu hv

/-- Universe arenas have a canonical zero, earlier children, and readings for every occupied handle. Interner hints may be stale: the generated interner validates them before use. -/
structure LevelArenaWF (names : verified_arena.Arena env.NameKey)
    (a : verified_arena.Arena level_ast.Univ) : Prop where
  zero : (arenaData a)[0]? = some .Zero
  earlier : ∀ i node, (arenaData a)[i]? = some node → Earlier node i
  reads : ∀ i node, (arenaData a)[i.val]? = some node → ∃ u, LevelReads names a i u
  storage : ArenaWF a

/-- The invariant of the universe store; the map is a checked hint rather than authoritative storage. -/
def UniversesWF (names : verified_arena.Arena env.NameKey) (u : term.Universes) : Prop :=
  LevelArenaWF names u.levels

theorem LevelArenaWF.zero_reads {names a} (h : LevelArenaWF names a) :
    LevelReads names a 0#u32 .zero := .zero h.zero

/-- Reading a handle determines the stored constructor. -/
theorem levelReads_node {names a i u} (h : LevelReads names a i u) :
    ∃ node, (arenaData a)[i.val]? = some node ∧ NodeReads names a node u := by
  cases h with
  | zero hi => exact ⟨_, hi, .zero⟩
  | param hi hn => exact ⟨_, hi, .param hn⟩
  | succ hi hu => exact ⟨_, hi, .succ hu⟩
  | max hi hu hv => exact ⟨_, hi, .max hu hv⟩
  | imax hi hu hv => exact ⟨_, hi, .imax hu hv⟩

/-- A successful constructor may simplify syntax; its contract preserves every natural valuation. -/
def EvalReads (names : verified_arena.Arena env.NameKey)
    (a : verified_arena.Arena level_ast.Univ) (i : U32) (u : ConLeche.Level) : Prop :=
  ∃ v, LevelReads names a i v ∧ ∀ φ, ConLeche.Level.eval φ v = ConLeche.Level.eval φ u

theorem EvalReads.of_reads {names a i u} (h : LevelReads names a i u) : EvalReads names a i u :=
  ⟨u, h, fun _ => rfl⟩

theorem EvalReads.mono {names a b i u} (h : EvalReads names a i u)
    (he : ArenaExtends a b) : EvalReads names b i u :=
  ⟨h.choose, h.choose_spec.1.mono (.refl _) he, h.choose_spec.2⟩

/-- True cache entries certify equality at every valuation. Any entry comparing two levels that vanish at the all-one valuation must be true. -/
def LevelEqCacheWF (names : verified_arena.Arena env.NameKey)
    (a : verified_arena.Arena level_ast.Univ)
    (cache : std.collections.hash.map.HashMap (U32 × U32) Bool
      rustc_hash.FxBuildHasher alloc.alloc.Global) : Prop :=
  ∀ key answer, (key, answer) ∈ cache.contents.entries →
    ∃ u v, LevelReads names a key.1 u ∧ LevelReads names a key.2 v ∧
      (answer = true → ∀ φ, ConLeche.Level.eval φ u = ConLeche.Level.eval φ v) ∧
      (ConLeche.Level.eval (fun _ => 1) u = 0 →
        ConLeche.Level.eval (fun _ => 1) v = 0 → answer = true)

/-- Cached equality and zero-completeness certificates remain valid as the universe arena grows. -/
theorem LevelEqCacheWF.mono {names a b cache} (h : LevelEqCacheWF names a cache)
    (he : ArenaExtends a b) : LevelEqCacheWF names b cache := by
  intro key answer hk
  obtain ⟨u, v, hu, hv, hφ, hz⟩ := h key answer hk
  exact ⟨u, v, hu.mono (.refl _) he, hv.mono (.refl _) he, hφ, hz⟩

/-- A true cached equality applies to any readings of its key handles. -/
theorem LevelEqCacheWF.sound {names a cache key u v}
    (h : LevelEqCacheWF names a cache) (hk : (key, true) ∈ cache.contents.entries)
    (hu : LevelReads names a key.1 u) (hv : LevelReads names a key.2 v) :
    ∀ φ, ConLeche.Level.eval φ u = ConLeche.Level.eval φ v := by
  obtain ⟨u', v', hu', hv', he, _⟩ := h key true hk
  rw [hu.functional hu', hv.functional hv']
  exact he rfl

/-- A cached answer comparing two universally zero levels cannot be false. -/
theorem LevelEqCacheWF.zero_complete {names a cache key answer u v}
    (h : LevelEqCacheWF names a cache) (hk : (key, answer) ∈ cache.contents.entries)
    (hu : LevelReads names a key.1 u) (hv : LevelReads names a key.2 v)
    (hzu : ConLeche.Level.eval (fun _ => 1) u = 0)
    (hzv : ConLeche.Level.eval (fun _ => 1) v = 0) : answer = true := by
  obtain ⟨u', v', hu', hv', _, hz⟩ := h key answer hk
  rw [hu.functional hu'] at hzu
  rw [hv.functional hv'] at hzv
  exact hz hzu hzv

end Kernel.Proof.Levels
