import Proof.Native.BuiltinValidation
import Proof.Inductive.CheckerBinding
import Proof.Inductive.CheckerLocal
import Proof.Terms.Rebinding
import Proof.Terms.UniverseCopy

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Native

/-- A display lookup in signature construction is the same map lookup used
by the engine's known-name table. -/
theorem builtin_display_get (environment : env.Environment) (spelling : Str) :
    std.collections.hash.map.HashMap.get (alloc.sync.Arc.Insts.CoreCmpEq
      alloc.alloc.Global Str.Insts.CoreCmpEq)
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.BorrowArc Str) Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
      environment.name_map spelling = ok (environment.name_map.contents.lookup spelling) := by
  simp only [std.collections.hash.map.HashMap.get]
  rw [Model.search_spec _ _ id ⟨by intro k; rfl, by
    intro a b
    simp [Str.Insts.CoreCmpEq, Str.Insts.CoreCmpPartialEqStr,
      Str.Insts.CoreCmpPartialEqStr.eq]⟩]
  simp [bind_ok, Model.FiniteMap.lookup]

/-- Canonical constant construction retains the exact structural name and
universe arguments, together with all persistent syntax invariants. -/
theorem builtin_constant_reads {before after : term.Terms} {environment locals}
    {handle nm args levels result}
    (invariant : Terms.StoreInvariant before environment locals)
    (names : Levels.NamesInjective environment.name_keys)
    (named : CNameReads environment handle nm)
    (universes : List.Forall₂ (LevelReads environment.name_keys before.u.levels) args.val levels)
    (run : term.Terms.constant before handle args = ok (result, after)) :
    Terms.StoreInvariant after environment locals ∧
      ReadingExtends before after environment environment ∧
      ExprReads after environment locals result (.const nm levels) := by
  unfold term.Terms.constant term.universe_args at run
  obtain ⟨encoded, encodedRun, run⟩ := bind_eq_ok run
  have encodedRead : List.Forall₂ (LevelReads environment.name_keys before.u.levels)
      (universeIds encoded) levels := by
    rw [Terms.universe_args_from_slice encodedRun]
    exact universes
  obtain ⟨rawName, structuralName, rfl⟩ := named
  have read : Terms.NodeReads before environment locals (.Const handle encoded) (.const (ConLeche.Name.ofLeanName rawName) levels) :=
    .const structuralName encodedRead
  obtain ⟨growth, stored⟩ := Terms.node_spec read run
  exact ⟨invariant.node names read run, growth, stored⟩

/-- The checker's named-constant primitive uses the same display lookup as
`Known::new` and constructs its exact constant expression. -/
theorem builtin_named_constant_reads {before after : check.Checker} {spelling : Str}
    {locals handle nm args levels result}
    (invariant : Terms.StoreInvariant before.en.t before.en.env locals)
    (names : Levels.NamesInjective before.en.env.name_keys)
    (lookup : before.en.env.name_map.contents.lookup spelling = some handle)
    (named : CNameReads before.en.env handle nm)
    (universes : List.Forall₂ (LevelReads before.en.env.name_keys before.en.t.u.levels) args.val levels)
    (run : check.Checker.named_const before spelling args = ok (.Ok result, after)) :
    after.en = {before.en with t := after.en.t} ∧
      Terms.StoreInvariant after.en.t before.en.env locals ∧
      ReadingExtends before.en.t after.en.t before.en.env before.en.env ∧
      ExprReads after.en.t before.en.env locals result (.const nm levels) := by
  unfold check.Checker.named_const at run
  simp only [lift, alloc.sync.Arc.deref, builtin_display_get, lookup, bind_ok,
    core.option.Option.ok_or_else] at run
  obtain ⟨decl, declared, run⟩ := bind_eq_ok run
  cases decl with
  | Err error => cases Result.ok_injective run
  | Ok declaration =>
    obtain ⟨⟨value, terms⟩, built, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact ⟨rfl, builtin_constant_reads invariant names named universes built⟩

end Kernel.Proof.Native
