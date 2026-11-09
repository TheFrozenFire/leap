import Proof.Levels.Constructors

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Native

/-- A maximum whose source operands are distinct and nonzero retains its exact
constructor syntax in every successful generated universe-store result. -/
theorem make_max_exact {names source hints a b u v out}
    (hz : LevelReads names source 0#u32 .zero)
    (ha : LevelReads names source a u) (hb : LevelReads names source b v)
    (hu : u ≠ .zero) (hv : v ≠ .zero) (hne : u ≠ v)
    (h : verified_level_store.make_max source hints a b = ok out) :
    ArenaExtends source out.2.1 ∧
      ∀ i, out.1 = some i → LevelReads names out.2.1 i (.max u v) := by
  have hza : a ≠ 0#u32 := fun he => hu ((he ▸ ha).functional hz)
  have hzb : b ≠ 0#u32 := fun he => hv ((he ▸ hb).functional hz)
  have hab : a ≠ b := fun he => hne ((he ▸ ha).functional hb)
  simp only [verified_level_store.make_max, hza, hzb, hab, ↓reduceIte] at h
  have hi := Levels.intern_spec (.max ha hb) h
  exact ⟨hi.1, hi.2.1⟩

/-- An impredicative maximum whose right operand vanishes at the zero
valuation cannot take the positivity simplification. Together with distinct,
nonzero operands, this preserves the exact source constructor. -/
theorem make_imax_exact {names source hints a b u v out}
    (hz : LevelReads names source 0#u32 .zero)
    (ha : LevelReads names source a u) (hb : LevelReads names source b v)
    (hu : u ≠ .zero) (hv : v ≠ .zero) (hne : u ≠ v)
    (hzero : v.eval (fun _ => 0) = 0)
    (h : verified_level_store.make_imax source hints a b = ok out) :
    ArenaExtends source out.2.1 ∧
      ∀ i, out.1 = some i → LevelReads names out.2.1 i (.imax u v) := by
  have hza : a ≠ 0#u32 := fun he => hu ((he ▸ ha).functional hz)
  have hzb : b ≠ 0#u32 := fun he => hv ((he ▸ hb).functional hz)
  have hab : a ≠ b := fun he => hne ((he ▸ ha).functional hb)
  simp only [verified_level_store.make_imax, hza, hzb, hab, ↓reduceIte] at h
  obtain ⟨positive, hp, h⟩ := bind_eq_ok h
  cases positive with
  | false =>
    exact ⟨(Levels.intern_spec (.imax ha hb) h).1,
      (Levels.intern_spec (.imax ha hb) h).2.1⟩
  | true =>
    have bad := Levels.definitely_positive_sound hb hp (fun _ => 0)
    rw [hzero] at bad
    exact False.elim (Nat.not_lt_zero _ bad)

/-- A nonsimplifying maximum has the exact source reading at the public
universe-construction boundary; allocation and interner choices are retained. -/
theorem max_exact {names self a b u v i self'}
    (hz : LevelReads names self.levels 0#u32 .zero)
    (ha : LevelReads names self.levels a u) (hb : LevelReads names self.levels b v)
    (hu : u ≠ .zero) (hv : v ≠ .zero) (hne : u ≠ v)
    (h : term.Universes.max self a b = ok (i, self')) :
    ArenaExtends self.levels self'.levels ∧ LevelReads names self'.levels i (.max u v) := by
  unfold term.Universes.max at h
  obtain ⟨⟨o, source', hints'⟩, hs, h⟩ := bind_eq_ok h
  cases o with
  | none => simp [core.option.Option.expect] at h
  | some j =>
    change (do let x ← Result.ofOption (some j) Error.panic
               ok (x, { levels := source', map := hints' })) = ok (i, self') at h
    simp only [Result.ofOption, bind_ok] at h
    cases Result.ok_injective h
    have hp := make_max_exact hz ha hb hu hv hne hs
    exact ⟨hp.1, hp.2 _ rfl⟩

/-- A nonsimplifying impredicative maximum has the exact source reading at
the public universe-construction boundary on every successful run. -/
theorem imax_exact {names self a b u v i self'}
    (hz : LevelReads names self.levels 0#u32 .zero)
    (ha : LevelReads names self.levels a u) (hb : LevelReads names self.levels b v)
    (hu : u ≠ .zero) (hv : v ≠ .zero) (hne : u ≠ v)
    (hzero : v.eval (fun _ => 0) = 0)
    (h : term.Universes.imax self a b = ok (i, self')) :
    ArenaExtends self.levels self'.levels ∧ LevelReads names self'.levels i (.imax u v) := by
  unfold term.Universes.imax at h
  obtain ⟨⟨o, source', hints'⟩, hs, h⟩ := bind_eq_ok h
  cases o with
  | none => simp [core.option.Option.expect] at h
  | some j =>
    change (do let x ← Result.ofOption (some j) Error.panic
               ok (x, { levels := source', map := hints' })) = ok (i, self') at h
    simp only [Result.ofOption, bind_ok] at h
    cases Result.ok_injective h
    have hp := make_imax_exact hz ha hb hu hv hne hzero hs
    exact ⟨hp.1, hp.2 _ rfl⟩

end Kernel.Proof.Native
