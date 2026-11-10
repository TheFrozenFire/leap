import Proof.Native.BuiltinPrefix
import Proof.Native.FixedComparisonReduction
import Proof.Native.FixedLiterals

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint ConLeche

namespace Kernel.Proof.Native

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem succ_cmp_false : Str.Insts.CoreCmpPartialEqStr.eq (toStr "Nat.succ") (toStr "False") = ok false := by cbv
private theorem succ_cmp_true : Str.Insts.CoreCmpPartialEqStr.eq (toStr "Nat.succ") (toStr "True") = ok false := by cbv
private theorem succ_cmp_nat : Str.Insts.CoreCmpPartialEqStr.eq (toStr "Nat.succ") (toStr "Nat") = ok false := by cbv
private theorem succ_cmp_bool : Str.Insts.CoreCmpPartialEqStr.eq (toStr "Nat.succ") (toStr "Bool") = ok false := by cbv
private theorem succ_cmp_intro : Str.Insts.CoreCmpPartialEqStr.eq (toStr "Nat.succ") (toStr "True.intro") = ok false := by cbv
private theorem succ_cmp_zero : Str.Insts.CoreCmpPartialEqStr.eq (toStr "Nat.succ") (toStr "Nat.zero") = ok false := by cbv
private theorem succ_cmp_self : Str.Insts.CoreCmpPartialEqStr.eq (toStr "Nat.succ") (toStr "Nat.succ") = ok true := by cbv

/-- The successor validator constructs exactly `Nat → Nat`. Its local binder
is interpreted under a total annotation assignment; the store's rebinding
lemma discharges that assignment independently of older checking telescopes. -/
theorem builtin_expected_nat_succ {before after : check.Checker} {locals nat result}
    (invariant : Terms.StoreInvariant before.en.t before.en.env locals)
    (names : Levels.NamesInjective before.en.env.name_keys)
    (lookup : Reader.displayLookup before.en.env (toStr "Nat") = ok (some nat))
    (named : CNameReads before.en.env nat (.str .anonymous "Nat"))
    (run : builtins.expected_type before (toStr "Nat.succ") 0#u32 = ok (.Ok result, after)) :
    ReadingExtends before.en.t after.en.t before.en.env before.en.env ∧
    ArenaWF after.en.t.scope.nodes ∧
    ExprReads after.en.t before.en.env (fun _ => some (.const (.str .anonymous "Nat") []))
      result (.forallE (.const (.str .anonymous "Nat") []) (.const (.str .anonymous "Nat") [])) := by
  let natExpr : Expr := .const (.str .anonymous "Nat") []
  let assigned : U32 → Option Expr := fun _ => some natExpr
  have hw := invariant.rebind (after := assigned) (fun _ => ⟨natExpr, rfl⟩)
  unfold builtins.expected_type at run
  obtain ⟨⟨one, t0⟩, successor, run⟩ := bind_eq_ok run
  obtain ⟨⟨prop, t1⟩, propBuilt, run⟩ := bind_eq_ok run
  obtain ⟨⟨type, t2⟩, typeBuilt, run⟩ := bind_eq_ok run
  obtain ⟨⟨sort, t3⟩, sortBuilt, run⟩ := bind_eq_ok run
  simp only [succ_cmp_false, succ_cmp_true, succ_cmp_nat, succ_cmp_bool,
    succ_cmp_intro, succ_cmp_zero, succ_cmp_self, bind_ok, lift] at run
  obtain ⟨⟨found, ck1⟩, constantBuilt, run⟩ := bind_eq_ok run
  cases found with
  | Err error => cases Result.ok_injective run
  | Ok constant =>
    obtain ⟨⟨localHandle, ck2⟩, localBuilt, run⟩ := bind_eq_ok run
    try simp only [lift, bind_ok] at run
    obtain ⟨⟨out, ck3⟩, bound, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    obtain ⟨hw0, g0, oneRead⟩ := builtin_successor_levels hw hw.terms.levels.zero_reads successor
    obtain ⟨hw1, g1, _⟩ := builtin_sort_reads hw0 names hw0.terms.levels.zero_reads propBuilt
    obtain ⟨hw2, g2, _⟩ := builtin_sort_reads hw1 names
      (oneRead.mono (.refl _) g1.levels) typeBuilt
    obtain ⟨hw3, g3, _⟩ := builtin_sort_reads hw2 names hw2.terms.levels.zero_reads sortBuilt
    obtain ⟨frame1, hw4, g4, natRead⟩ := builtin_named_constant_reads
      (before := ⟨{before.en with t := t3}⟩) hw3 names lookup named
      (by exact .nil) constantBuilt
    rcases ck1 with ⟨engine1⟩
    generalize t4Eq : engine1.t = t4 at *
    cases frame1
    obtain ⟨frame2, entries, hw5, g5, binderRead⟩ :=
      Inductive.checker_local_refines
        (before := ⟨{before.en with t := t4}⟩) names hw4 natRead (by intro index eq; rfl) localBuilt
    rcases ck2 with ⟨engine2⟩
    generalize t5Eq : engine2.t = t5 at *
    generalize localsEq : engine2.locals = localEntries at *
    cases frame2
    obtain ⟨frame3, hw6, g6, read⟩ := Inductive.checker_bind_spec
      (before := ⟨{before.en with t := t5, locals := localEntries}⟩)
      (vars := (Array.make 1#usize [localHandle]).to_slice)
      (fun _ => natExpr) names hw5 (natRead.mono g5)
      (by change (1 : Nat) ≤ U32.max; scalar_tac)
      (by exact .cons binderRead .nil)
      (by intro binder member; simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          subst binder; rfl) bound
    refine ⟨Terms.readingExtends_trans g0 (Terms.readingExtends_trans g1
      (Terms.readingExtends_trans g2 (Terms.readingExtends_trans g3
        (Terms.readingExtends_trans g4 (Terms.readingExtends_trans g5 g6))))), by simpa only [frame3] using hw6.terms.nodes, ?_⟩
    simpa only [Inductive.bindPi, List.foldr_cons, List.foldr_nil,
      Inductive.closeLocal, Bool.false_eq_true, ↓reduceIte, natExpr, assigned,
      Expr.abstract1] using read

/-- A successful successor signature check certifies the declared type itself
as the syntactic arrow from the structural Nat constant to itself. -/
theorem builtin_checked_nat_succ {before after : check.Checker} {locals nat ty}
    (invariant : Terms.StoreInvariant before.en.t before.en.env locals)
    (names : Levels.NamesInjective before.en.env.name_keys)
    (lookup : Reader.displayLookup before.en.env (toStr "Nat") = ok (some nat))
    (named : CNameReads before.en.env nat (.str .anonymous "Nat"))
    (accepted : builtins.check_signature before (toStr "Nat.succ") 0#u32 ty = ok (.Ok (), after)) :
    ReadingExtends before.en.t after.en.t before.en.env before.en.env ∧
    ExprReads after.en.t before.en.env (fun _ => some (.const (.str .anonymous "Nat") []))
      ty (.forallE (.const (.str .anonymous "Nat") []) (.const (.str .anonymous "Nat") [])) :=
by
  obtain ⟨expected, generated, compared⟩ := builtin_signature_compared accepted
  obtain ⟨growth, storage, reading⟩ := builtin_expected_nat_succ invariant names lookup named generated
  exact ⟨growth, Terms.same_structure_reads storage reading compared⟩

end Kernel.Proof.Native
