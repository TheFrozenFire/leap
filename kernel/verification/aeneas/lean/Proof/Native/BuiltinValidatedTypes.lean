import Proof.Native.BuiltinInstallation
import Proof.Native.BuiltinAtomic
import Proof.Native.BuiltinNatSucc

open Aeneas Aeneas.Std Result Kernel.Proof.Spec ConLeche
namespace Kernel.Proof.Native

private inductive QuotientSpelling
  | type | mk | lift | ind

private def QuotientSpelling.spelling : QuotientSpelling → String
  | .type => "Quot" | .mk => "Quot.mk" | .lift => "Quot.lift" | .ind => "Quot.ind"

private theorem spelling_ne_of_compare {a b : Str}
    (comparison : Str.Insts.CoreCmpPartialEqStr.eq a b = ok false) : a ≠ b := by
  intro equal
  subst b
  simp [Str.Insts.CoreCmpPartialEqStr.eq] at comparison

private theorem atomic_not_quotient (atom : AtomicSignature) (q : QuotientSpelling) :
    toStr atom.spelling ≠ toStr q.spelling := by
  apply spelling_ne_of_compare
  cases atom <;> cases q <;> cbv

private theorem successor_not_quotient (q : QuotientSpelling) :
    toStr "Nat.succ" ≠ toStr q.spelling := by
  apply spelling_ne_of_compare
  cases q <;> cbv

private def AtomicSignature.shape : AtomicSignature → builtins.Shape
  | .falseType => .Inductive 0#usize 0#usize .None
  | .trueType => .Inductive 0#usize 0#usize .TrueIntro
  | .natType => .Inductive 0#usize 0#usize .Nat
  | .boolType => .Inductive 0#usize 0#usize .Bool
  | .trueIntro => .Constructor (toStr "True") 0#usize 0#usize
  | .natZero => .Constructor (toStr "Nat") 0#usize 0#usize
  | .boolFalse | .boolTrue => .Constructor (toStr "Bool") 0#usize 0#usize

private theorem atomic_reserved (atom : AtomicSignature) :
    builtins.reserved_shape (toStr atom.spelling) = ok (some (0#usize, atom.shape)) := by
  cases atom <;> cbv

private theorem successor_reserved : builtins.reserved_shape (toStr "Nat.succ") =
    ok (some (0#usize, .Constructor (toStr "Nat") 0#usize 1#usize)) := by cbv

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Successful validation certifies the installed atomic signature itself.
The nonaxiom gate excludes declarations that return before reserved checking.
The dependency names are the structural readings of the validator's display lookups. -/
theorem builtin_validated_atomic {before after : term.Terms} {environment declaration locals}
    (atom : AtomicSignature)
    (invariant : Terms.StoreInvariant before environment locals)
    (names : Levels.NamesInjective environment.name_keys)
    (display : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index environment.names
      (UScalar.cast .Usize declaration.name) = ok (toStr atom.spelling))
    (gate : declaration.kind ≠ .Axiom)
    (dependencies : ∀ target, atom.parent = some target → ∃ handle,
      Reader.displayLookup environment (toStr target) = ok (some handle) ∧
        CNameReads environment handle (.str .anonymous target))
    (accepted : builtins.validate before environment declaration = ok (.Ok (), after)) :
    ReadingExtends before after environment environment ∧
    ExprReads after environment locals declaration.ty atom.expression := by
  obtain ⟨first, last, checked, firstTerms, firstEnv, lastTerms⟩ :=
    builtin_validate_monomorphic_site display gate
      (atomic_not_quotient atom .type) (atomic_not_quotient atom .mk)
      (atomic_not_quotient atom .lift) (atomic_not_quotient atom .ind)
      (atomic_reserved atom) accepted
  have reading := builtin_checked_atomic (before := first) atom
    (by simpa only [firstTerms, firstEnv] using invariant)
    (by simpa only [firstEnv] using names)
    (by simpa only [firstEnv] using dependencies) checked
  simpa only [firstTerms, firstEnv, lastTerms] using reading

/-- When the installed successor is a constructor, successful validation
certifies its exact syntactic `Nat → Nat` type. Unchecked axiom declarations
do not satisfy the constructor gate used by successor-literal reduction. -/
theorem builtin_validated_nat_succ {before after : term.Terms}
    {environment declaration locals nat parent params fields}
    (invariant : Terms.StoreInvariant before environment locals)
    (names : Levels.NamesInjective environment.name_keys)
    (display : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index environment.names
      (UScalar.cast .Usize declaration.name) = ok (toStr "Nat.succ"))
    (constructor : declaration.kind = .Constructor parent params fields)
    (lookup : Reader.displayLookup environment (toStr "Nat") = ok (some nat))
    (named : CNameReads environment nat (.str .anonymous "Nat"))
    (accepted : builtins.validate before environment declaration = ok (.Ok (), after)) :
    ReadingExtends before after environment environment ∧
    ExprReads after environment (fun _ => some (.const (.str .anonymous "Nat") []))
      declaration.ty (.forallE (.const (.str .anonymous "Nat") [])
        (.const (.str .anonymous "Nat") [])) := by
  have gate : declaration.kind ≠ .Axiom := by rw [constructor]; intro h; cases h
  obtain ⟨first, last, checked, firstTerms, firstEnv, lastTerms⟩ :=
    builtin_validate_monomorphic_site display gate
      (successor_not_quotient .type) (successor_not_quotient .mk)
      (successor_not_quotient .lift) (successor_not_quotient .ind)
      successor_reserved accepted
  have reading := builtin_checked_nat_succ (before := first)
    (by simpa only [firstTerms, firstEnv] using invariant)
    (by simpa only [firstEnv] using names)
    (by simpa only [firstEnv] using lookup) (by simpa only [firstEnv] using named) checked
  simpa only [firstTerms, firstEnv, lastTerms] using reading

end Kernel.Proof.Native
