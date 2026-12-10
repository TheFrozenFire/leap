import Layered.Check.Quotient
import Layered.Check.Instantiate

/-!
# The Quotient Package's `Eq` Check (`quotient.rs`: `check_eq`)

`check_eq` accepts only an `Eq` whose type is `{α : Sort u} → α → α → Prop` and whose constructor,
instantiated at `u`, has type `∀ {α : Sort u} (a : α), @Eq α a a`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `Eq.{u} : {α : Sort u} → α → α → Prop`. -/
def eqTypeRaw (eu : U32) : RawTerm := .pi (.sort eu) (.pi (.bound 0) (.pi (.bound 1) (.sort 0#u32)))

/-- `Eq.refl.{u} : ∀ {α : Sort u} (a : α), @Eq α a a`. -/
def eqReflRaw (eq eu : U32) : RawTerm :=
  .pi (.sort eu) (.pi (.bound 0) (.app (.app (.app (.const eq [eu]) (.bound 1)) (.bound 0)) (.bound 0)))

/-- `check_eq` (`quotient.rs:99-126`) on every verdict: the checker grows by scope writes, locals and, past
the type test, a level instantiation, keeping the term store's invariants. An accepted `Eq` has the canonical
type, and its constructor's type, with its universe parameters substituted by `eu`, is the canonical
`Eq.refl` type. -/
theorem check_eq_frame {ck ck' : check.Checker} {eq eu : U32} {eqi eqc : env.Decl} {TI TC : RawTerm}
    {ueq : Lvl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hok : StoreOK ck.en.t.u.levels ck.en.t.scope) (hw : LevelArenaWF ck.en.t.u.levels)
    (hinst : InstOK ck.en.t)
    (hti : RawTermDenotes (termCell ck.en.t.scope) eqi.ty TI)
    (htc : RawTermDenotes (termCell ck.en.t.scope) eqc.ty TC)
    (heu : LvlEval (arenaCell ck.en.t.u.levels) eu ueq)
    (h : quotient.check_eq ck eq eu eqi eqc = Result.ok (r, ck')) :
    Grown ck ck' ∧ TermArenasExtend ck.en.t.scope ck'.en.t.scope ∧
      ArenaExtends ck.en.t.u.levels ck'.en.t.u.levels ∧ StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧
      LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
      (ScopeOnly ck.en.t ck'.en.t ∨ ∃ t5 e ps us r', ScopeOnly ck.en.t t5 ∧
        term.Terms.instantiate_levels t5 e ps us = Result.ok (r', ck'.en.t)) ∧
      (r = .Ok () → TI = eqTypeRaw eu ∧
        RawLvlMap (LevelSubst (arenaCell ck'.en.t.u.levels) eqc.params.val [ueq]) TC (eqReflRaw eq eu)) := by
  sorry

/-- `check_eq` (`quotient.rs:99-126`): an accepted `Eq` has the canonical type, and its constructor's
type, with its universe parameters substituted by `eu`, is the canonical `Eq.refl` type. -/
theorem check_eq_sound {ck ck' : check.Checker} {eq eu : U32} {eqi eqc : env.Decl} {TI TC : RawTerm}
    {ueq : Lvl} (hok : StoreOK ck.en.t.u.levels ck.en.t.scope) (hw : LevelArenaWF ck.en.t.u.levels)
    (hinst : InstOK ck.en.t)
    (hti : RawTermDenotes (termCell ck.en.t.scope) eqi.ty TI)
    (htc : RawTermDenotes (termCell ck.en.t.scope) eqc.ty TC)
    (heu : LvlEval (arenaCell ck.en.t.u.levels) eu ueq)
    (h : quotient.check_eq ck eq eu eqi eqc = Result.ok (.Ok (), ck')) :
    TI = eqTypeRaw eu ∧
      RawLvlMap (LevelSubst (arenaCell ck'.en.t.u.levels) eqc.params.val [ueq]) TC (eqReflRaw eq eu) ∧
      Grown ck ck' ∧ TermArenasExtend ck.en.t.scope ck'.en.t.scope ∧
      ArenaExtends ck.en.t.u.levels ck'.en.t.u.levels ∧ StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧
      LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t := by
  obtain ⟨hg, hxN, hxL, hok', hw', hi', -, hsem⟩ := check_eq_frame hok hw hinst hti htc heu h
  obtain ⟨hTI, hmap⟩ := hsem rfl
  exact ⟨hTI, hmap, hg, hxN, hxL, hok', hw', hi'⟩

#print axioms check_eq_sound

end Layered.Check
