import Proof.Native.BuiltinPrefix
import Proof.Native.FixedParserReduction
import Proof.Native.FixedLiterals

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint ConLeche
namespace Kernel.Proof.Native

/-- Reserved signatures with a sort or a nullary constant as their type. -/
inductive AtomicSignature
  | falseType | trueType | natType | boolType | trueIntro | natZero | boolFalse | boolTrue

namespace AtomicSignature

def spelling : AtomicSignature → String
  | .falseType => "False" | .trueType => "True" | .natType => "Nat" | .boolType => "Bool"
  | .trueIntro => "True.intro" | .natZero => "Nat.zero"
  | .boolFalse => "Bool.false" | .boolTrue => "Bool.true"

def parent : AtomicSignature → Option String
  | .trueIntro => some "True" | .natZero => some "Nat"
  | .boolFalse | .boolTrue => some "Bool" | _ => none

def expression : AtomicSignature → Expr
  | .falseType | .trueType => .sort .zero
  | .natType | .boolType => .sort (.succ .zero)
  | .trueIntro => .const (.str .anonymous "True") []
  | .natZero => .const (.str .anonymous "Nat") []
  | .boolFalse | .boolTrue => .const (.str .anonymous "Bool") []

end AtomicSignature

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem atomic_cmp0 (a : AtomicSignature) :
    Str.Insts.CoreCmpPartialEqStr.eq (toStr a.spelling) (toStr "False") =
      ok (decide (a.spelling = "False")) := by cases a <;> cbv

private theorem atomic_cmp1 (a : AtomicSignature) :
    Str.Insts.CoreCmpPartialEqStr.eq (toStr a.spelling) (toStr "True") =
      ok (decide (a.spelling = "True")) := by cases a <;> cbv

private theorem atomic_cmp2 (a : AtomicSignature) :
    Str.Insts.CoreCmpPartialEqStr.eq (toStr a.spelling) (toStr "Nat") =
      ok (decide (a.spelling = "Nat")) := by cases a <;> cbv

private theorem atomic_cmp3 (a : AtomicSignature) :
    Str.Insts.CoreCmpPartialEqStr.eq (toStr a.spelling) (toStr "Bool") =
      ok (decide (a.spelling = "Bool")) := by cases a <;> cbv

private theorem atomic_cmp4 (a : AtomicSignature) :
    Str.Insts.CoreCmpPartialEqStr.eq (toStr a.spelling) (toStr "True.intro") =
      ok (decide (a.spelling = "True.intro")) := by cases a <;> cbv

private theorem atomic_cmp5 (a : AtomicSignature) :
    Str.Insts.CoreCmpPartialEqStr.eq (toStr a.spelling) (toStr "Nat.zero") =
      ok (decide (a.spelling = "Nat.zero")) := by cases a <;> cbv

private theorem atomic_cmp6 (a : AtomicSignature) :
    Str.Insts.CoreCmpPartialEqStr.eq (toStr a.spelling) (toStr "Nat.succ") =
      ok (decide (a.spelling = "Nat.succ")) := by cases a <;> cbv

private theorem atomic_cmp7 (a : AtomicSignature) :
    Str.Insts.CoreCmpPartialEqStr.eq (toStr a.spelling) (toStr "Bool.false") =
      ok (decide (a.spelling = "Bool.false")) := by cases a <;> cbv

private theorem atomic_cmp8 (a : AtomicSignature) :
    Str.Insts.CoreCmpPartialEqStr.eq (toStr a.spelling) (toStr "Bool.true") =
      ok (decide (a.spelling = "Bool.true")) := by cases a <;> cbv

/-- Every atomic reserved-signature representative has its exact source type.
Its dependencies are the structural names selected by the display-name map. -/
theorem builtin_expected_atomic {before after : check.Checker} {locals result}
    (atom : AtomicSignature)
    (invariant : Terms.StoreInvariant before.en.t before.en.env locals)
    (names : Levels.NamesInjective before.en.env.name_keys)
    (dependencies : ∀ target, atom.parent = some target → ∃ handle,
      before.en.env.name_map.contents.lookup (toStr target) = some handle ∧
        CNameReads before.en.env handle (.str .anonymous target))
    (run : builtins.expected_type before (toStr atom.spelling) 0#u32 = ok (.Ok result, after)) :
    ExprReads after.en.t before.en.env locals result atom.expression := by
  unfold builtins.expected_type at run
  obtain ⟨⟨one, t0⟩, successor, run⟩ := bind_eq_ok run
  obtain ⟨⟨prop, t1⟩, propBuilt, run⟩ := bind_eq_ok run
  obtain ⟨⟨type, t2⟩, typeBuilt, run⟩ := bind_eq_ok run
  obtain ⟨⟨sort, t3⟩, sortBuilt, run⟩ := bind_eq_ok run
  obtain ⟨hw0, g0, oneRead⟩ := builtin_successor_levels invariant invariant.terms.levels.zero_reads successor
  obtain ⟨hw1, g1, propRead⟩ := builtin_sort_reads hw0 names hw0.terms.levels.zero_reads propBuilt
  obtain ⟨hw2, g2, typeRead⟩ := builtin_sort_reads hw1 names
    (oneRead.mono (.refl _) g1.levels) typeBuilt
  obtain ⟨hw3, g3, _⟩ := builtin_sort_reads hw2 names hw2.terms.levels.zero_reads sortBuilt
  simp only [atomic_cmp0, atomic_cmp1, atomic_cmp2, atomic_cmp3, atomic_cmp4,
    atomic_cmp5, atomic_cmp6, atomic_cmp7, atomic_cmp8] at run
  cases atom <;> simp [AtomicSignature.spelling, bind_ok, lift] at run
  case falseType =>
    obtain ⟨rfl, rfl⟩ := run
    exact (propRead.mono g2).mono g3
  case trueType =>
    obtain ⟨rfl, rfl⟩ := run
    exact (propRead.mono g2).mono g3
  case natType =>
    obtain ⟨rfl, rfl⟩ := run
    exact typeRead.mono g3
  case boolType =>
    obtain ⟨rfl, rfl⟩ := run
    exact typeRead.mono g3
  all_goals
    obtain ⟨handle, lookup, named⟩ := dependencies _ rfl
    exact (builtin_named_constant_reads (before := ⟨{before.en with t := t3}⟩)
      hw3 names lookup named .nil run).2.2.2

/-- Atomic reserved-signature comparison certifies the installed type itself. -/
theorem builtin_checked_atomic {before after : check.Checker} {locals ty}
    (atom : AtomicSignature)
    (invariant : Terms.StoreInvariant before.en.t before.en.env locals)
    (names : Levels.NamesInjective before.en.env.name_keys)
    (dependencies : ∀ target, atom.parent = some target → ∃ handle,
      before.en.env.name_map.contents.lookup (toStr target) = some handle ∧
        CNameReads before.en.env handle (.str .anonymous target))
    (accepted : builtins.check_signature before (toStr atom.spelling) 0#u32 ty = ok (.Ok (), after)) :
    ExprReads after.en.t before.en.env locals ty atom.expression :=
  builtin_signature_reads accepted (fun _ generated =>
    builtin_expected_atomic atom invariant names dependencies generated)

end Kernel.Proof.Native
