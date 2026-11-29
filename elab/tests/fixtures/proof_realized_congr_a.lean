module
public import Mathlib.Logic.Equiv.Basic
public section

/-! A public definition whose congruence theorem a theorem's proof realizes (`simp` rewriting its argument): the
module's `congrKindsExt` export has its argument kinds, as `mkMapDeclarationExtension`'s export keeps the entries of
every realization. -/

def proofRealizedCongr (p : Nat) [NeZero p] (x : Nat) : Prop := x < p

theorem proofRealizedCongrUse (p : Nat) [NeZero p] (x y : Nat) (e : x = y) (h : proofRealizedCongr p x) :
    proofRealizedCongr p y := by
  simp only [e] at h
  exact h
