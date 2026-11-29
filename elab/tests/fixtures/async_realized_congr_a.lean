module
public import Mathlib.Logic.Equiv.Basic
public section

/-! A theorem's proof realizes the congruence theorem of a dependency's function
(`Function.Involutive.toPerm.congr_simp`); a later declaration elaborates after it. The theorem's argument kinds
(`congrKindsExt`) are in the module's export. -/

theorem asyncRealizedCongrA {α : Type} (f g : α → α) (h : Function.Involutive f) (e : f = g) :
    Function.Involutive.toPerm f h = Function.Involutive.toPerm g (e ▸ h) := by
  simp only [e]

theorem asyncRealizedCongrAfter : True := trivial
