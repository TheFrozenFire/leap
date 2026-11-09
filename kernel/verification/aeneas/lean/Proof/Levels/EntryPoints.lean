import Proof.Levels.Normalization

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Levels

/-- Ordered natural readings under a normalization branch assignment. -/
def CompareValid (source : verified_arena.Arena level_ast.Univ) (a b : U32)
    (cs : List (U32 × Bool)) : Prop :=
  ∀ ρ n m, ValueReads source (assignment cs ρ) a n →
    ValueReads source (assignment cs ρ) b m → n ≤ m

private theorem compare_split {source a b cs p}
    (f : Slice (U32 × Bool) → Result Bool)
    (ih : ∀ cs, f cs = ok true → CompareValid source a b cs.val)
    (hp : decision cs.val p = none)
    (h : (do
      let z ← verified_universe.extend cs p false
      match z with
      | none => ok false
      | some zero => do
        let r ← f (alloc.vec.Vec.deref zero)
        if r then do
          let s ← verified_universe.extend cs p true
          match s with
          | none => ok false
          | some pos => f (alloc.vec.Vec.deref pos)
        else ok false) = ok true) : CompareValid source a b cs.val := by
  obtain ⟨zero, hz, h⟩ := bind_eq_ok h
  cases zero with
  | none => simp at h
  | some zero =>
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    cases r with
    | false => simp at h
    | true =>
      obtain ⟨pos, hp', h⟩ := bind_eq_ok h
      cases pos with
      | none => simp at h
      | some pos =>
        have hzero := ih _ hr
        have hpos := ih _ h
        have hz' := extend_spec hz
        have hp'' := extend_spec hp'
        simp only [alloc.vec.Vec.deref, Slice.from_val, hz', hp''] at hzero hpos
        intro ρ n m hn hm
        rcases assignment_cases hp ρ with ⟨ψ, he⟩ | ⟨ψ, he⟩
        · exact hzero ψ n m (he.symm ▸ hn) (he.symm ▸ hm)
        · exact hpos ψ n m (he.symm ▸ hn) (he.symm ▸ hm)

/-- Returning true from the generated comparison is sound for every natural branch valuation. -/
theorem compare_sound (source : verified_arena.Arena level_ast.Univ) (a b : U32) (hw : ArenaWF source) :
    ∀ cs, verified_universe.compare source a b cs = ok true →
      CompareValid source a b cs.val := by
  partial_induct verified_universe.compare
  intro f ih cs h
  dsimp only at h
  split at h
  · next he =>
    subst b
    intro ρ n m hn hm
    exact Nat.le_of_eq (hn.functional hm)
  · obtain ⟨left, hl, h⟩ := bind_eq_ok h
    have hl' := normalize_spec source cs hw a left hl
    cases left with
    | none => simp at h
    | some left =>
      obtain ⟨right, hr, h⟩ := bind_eq_ok h
      have hr' := normalize_spec source cs hw b right hr
      cases right with
      | none => simp at h
      | some right =>
        cases left with
        | Err p =>
          simp only [bind_ok] at h
          exact compare_split f ih hl' h
        | Ok lhs =>
          cases right with
          | Err p =>
            simp only [bind_ok] at h
            exact compare_split f ih hr' h
          | Ok rhs =>
            simp only [Aeneas.Std.bind_assoc, bind_ok] at h
            obtain ⟨answer, ha, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            intro ρ n m hn hm
            have hv := polynomial_le_sound ha ρ
            rw [hl'.2.2 ρ n hn, hr'.2.2 ρ m hm] at hv
            exact hv

/-- The generated public inequality test is sound at every natural structural-name valuation. -/
theorem less_or_equal_sound {names source a b u v}
    (hw : ArenaWF source) (hu : LevelReads names source a u) (hv : LevelReads names source b v)
    (h : verified_universe.less_or_equal source a b = ok true) :
    ∀ φ, ConLeche.Level.eval φ u ≤ ConLeche.Level.eval φ v := by
  have hc := compare_sound source a b hw _ h
  intro φ
  have hempty : assignment [] (nameValue names φ) = nameValue names φ := by funext p; rfl
  apply hc (nameValue names φ) _ _
  · simpa [alloc.vec.Vec.deref, hempty] using LevelReads.value hu φ
  · simpa [alloc.vec.Vec.deref, hempty] using LevelReads.value hv φ

/-- The generated public equality test is sound at every natural valuation, including zero parameters. -/
theorem equivalent_sound {names source a b u v}
    (hw : ArenaWF source) (hu : LevelReads names source a u) (hv : LevelReads names source b v)
    (h : verified_universe.equivalent source a b = ok true) :
    ∀ φ, ConLeche.Level.eval φ u = ConLeche.Level.eval φ v := by
  unfold verified_universe.equivalent at h
  obtain ⟨answer, ha, h⟩ := bind_eq_ok h
  cases answer with
  | false => simp at h
  | true =>
    intro φ
    exact Nat.le_antisymm (less_or_equal_sound hw hu hv ha φ) (less_or_equal_sound hw hv hu h φ)

/-- The universe-store inequality entry point preserves natural ordering. -/
theorem level_le_sound {names self a b u v}
    (hw : UniversesWF names self) (hu : LevelReads names self.levels a u) (hv : LevelReads names self.levels b v)
    (h : term.Universes.level_le self a b = ok true) :
    ∀ φ, ConLeche.Level.eval φ u ≤ ConLeche.Level.eval φ v := less_or_equal_sound hw.storage hu hv h

/-- The universe-store equality entry point preserves every natural valuation. -/
theorem level_eq_sound {names self a b u v}
    (hw : UniversesWF names self) (hu : LevelReads names self.levels a u) (hv : LevelReads names self.levels b v)
    (h : term.Universes.level_eq self a b = ok true) :
    ∀ φ, ConLeche.Level.eval φ u = ConLeche.Level.eval φ v := equivalent_sound hw.storage hu hv h

/-- The terms inequality wrapper uses the same readable universe arena. -/
theorem terms_level_le_sound {names self a b u v}
    (hw : UniversesWF names self.u) (hu : LevelReads names self.u.levels a u) (hv : LevelReads names self.u.levels b v)
    (h : universe.Terms.level_le self a b = ok true) :
    ∀ φ, ConLeche.Level.eval φ u ≤ ConLeche.Level.eval φ v := level_le_sound hw hu hv h

/-- The terms equality wrapper uses the same readable universe arena. -/
theorem terms_level_eq_sound {names self a b u v}
    (hw : UniversesWF names self.u) (hu : LevelReads names self.u.levels a u) (hv : LevelReads names self.u.levels b v)
    (h : universe.Terms.level_eq self a b = ok true) :
    ∀ φ, ConLeche.Level.eval φ u = ConLeche.Level.eval φ v := level_eq_sound hw hu hv h

end Kernel.Proof.Levels
