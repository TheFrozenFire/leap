import Proof.Nbe.Judgments

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- Interpret a universe level after changing its parameter assignment. -/
def Lvl.specialize (universeMap : Assign → Assign) (level : Lvl) : Lvl :=
  fun assignment => level (universeMap assignment)

@[simp] theorem Lvl.specialize_zero (universeMap : Assign → Assign) :
    Lvl.zero.specialize universeMap = Lvl.zero := rfl

@[simp] theorem Lvl.specialize_succ (universeMap : Assign → Assign) (level : Lvl) :
    level.succ.specialize universeMap = (level.specialize universeMap).succ := rfl

@[simp] theorem Lvl.specialize_imax (universeMap : Assign → Assign) (domain body : Lvl) :
    (domain.imax body).specialize universeMap =
      (domain.specialize universeMap).imax (body.specialize universeMap) := rfl

/-- Specializing a declaration root commutes with replacing its universe arguments on the declaration's parameters. Parameters outside the declaration are unconstrained. -/
theorem substOf_specialize_parameter (parameters : List ConLeche.Name) (levels : List Lvl)
    (arity : parameters.length = levels.length) (universeMap : Assign → Assign)
    (assignment : Assign) (parameter : ConLeche.Name) (member : parameter ∈ parameters) :
    substOf parameters levels (universeMap assignment) parameter =
      substOf parameters (levels.map (Lvl.specialize universeMap)) assignment parameter := by
  induction parameters generalizing levels with
  | nil => cases member
  | cons first parameters ih =>
    cases levels with
    | nil => simp at arity
    | cons level levels =>
      by_cases same : first = parameter
      · simp [substOf, same, Lvl.specialize]
      · have remaining : parameter ∈ parameters := by simpa [List.mem_cons, Ne.symm same] using member
        simpa [substOf, same] using ih levels (by simpa using arity) remaining

/-- A level supported by a declaration's parameters can use the specialized argument root, without equating the two roots outside those parameters. -/
theorem Lvl.under_root_specialize {frame : Ctx} {level : Lvl}
    (supported : frame.Allows level) (levels : List Lvl)
    (arity : frame.params.length = levels.length) (universeMap : Assign → Assign) :
    (level.under (CEnv.root frame.params levels)).specialize universeMap =
      level.under (CEnv.root frame.params (levels.map (Lvl.specialize universeMap))) := by
  funext assignment
  apply supported
  intro parameter member
  exact substOf_specialize_parameter frame.params levels arity universeMap assignment parameter member

/-- A checked field-universe bound remains valid at every substituted assignment. -/
theorem Lvl.specialize_le {field result : Lvl} (bound : ∀ assignment, field assignment ≤ result assignment)
    (universeMap : Assign → Assign) :
    ∀ assignment, field.specialize universeMap assignment ≤ result.specialize universeMap assignment :=
  fun assignment => bound (universeMap assignment)

/-- A field bounded by a result universe that specializes to Prop also specializes to Prop. -/
theorem Lvl.specialize_eq_zero_of_le {field result : Lvl} {universeMap : Assign → Assign}
    (bound : ∀ assignment, field assignment ≤ result assignment)
    (resultZero : result.specialize universeMap = Lvl.zero) :
    field.specialize universeMap = Lvl.zero := by
  funext assignment
  have inequality := bound (universeMap assignment)
  have resultAt := congrFun resultZero assignment
  change result (universeMap assignment) = 0 at resultAt
  rw [resultAt] at inequality
  exact Nat.eq_zero_of_le_zero inequality

/-- A dependent function universe is zero only when its codomain universe is zero. -/
theorem Lvl.imax_right_eq_zero {domain body : Lvl} (zero : domain.imax body = Lvl.zero) :
    body = Lvl.zero := by
  funext assignment
  have equality := congrFun zero assignment
  simp only [Lvl.imax, Lvl.zero] at equality ⊢
  split at equality
  · assumption
  · omega

private def ZeroLevelClaim (W : World) (frame : Ctx) : Form → Prop
  | .level value level => level = Lvl.zero → Derives W frame (.isProp value true)
  | _ => True

private theorem zeroLevelClaim {W frame form} (derived : Derives W frame form) :
    ZeroLevelClaim W frame form := by
  induction derived
  all_goals dsimp only [ZeroLevelClaim] at *
  case levelSort =>
    intro zero
    have impossible := congrFun zero (fun _ => 0)
    simp only [Lvl.succ, Lvl.zero] at impossible
    omega
  case levelPi reduced pi domain domainLevel freshValue freshDomain instantiated bodyLevel
      ihReduced ihDomain ihDomainLevel ihInstantiated ihBodyLevel =>
    intro zero
    exact .propPi reduced pi domain freshValue freshDomain instantiated
      (ihBodyLevel (Lvl.imax_right_eq_zero zero))
  case levelNeutral reduced typed sorted ihReduced ihTyped ihSorted =>
    intro zero
    exact .propYes reduced typed sorted zero

/-- A type-level computation returning zero supplies the positive proposition judgment. -/
theorem Derives.prop_of_level_zero {W frame value}
    (level : Derives W frame (.level value Lvl.zero)) :
    Derives W frame (.isProp value true) :=
  zeroLevelClaim level rfl

/-- A zero type-level witness discharges a projection's proposition guard. -/
theorem Derives.propGuard_of_level_zero {W frame value}
    (level : Derives W frame (.level value Lvl.zero)) :
    Derives W frame (.propGuard true value) :=
  .guardProp level.prop_of_level_zero

/-- The constructor check's conditional field bound supplies a new proposition guard when a nonzero generic result specializes to zero. The type-level witness is the specialized field's witness, rather than a retained generic negative proposition verdict. -/
theorem Derives.specialized_field_guard {W frame value} {field result : Lvl} {universeMap : Assign → Assign}
    (genericData : result ≠ Lvl.zero)
    (fieldBound : result ≠ Lvl.zero → ∀ assignment, field assignment ≤ result assignment)
    (specializedResult : result.specialize universeMap = Lvl.zero)
    (fieldLevel : Derives W frame (.level value (field.specialize universeMap))) :
    Derives W frame (.propGuard true value) := by
  have fieldZero := Lvl.specialize_eq_zero_of_le (fieldBound genericData) specializedResult
  rw [fieldZero] at fieldLevel
  exact fieldLevel.propGuard_of_level_zero

end Kernel.Proof.Nbe
