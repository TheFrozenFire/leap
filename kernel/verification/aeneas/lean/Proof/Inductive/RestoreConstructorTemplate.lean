import Proof.Inductive.RestoreConstants
import Proof.Inductive.ArgumentSlices
import Proof.Inductive.SpineExpressions

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Constructor restoration uses the mapped family's universe instance and parameter spine with the original constructor head. -/
noncomputable def restoreConstructorTemplate (before : parse.Input) (original base : U32) :
    Result (U32 × term.Terms) := do
  let (head, args) ← term.Terms.spine before.t base
  let index ← lift (UScalar.cast .Usize head)
  let node ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index before.t.scope.nodes index
  let cloned ← expr_ast.Node.Insts.CoreCloneClone.clone node
  match cloned with
  | .Const _ us =>
    let levels ← expr_ast.universe_args.UniverseArgs.Insts.CoreOpsDerefDerefSliceU32.deref us
    let (constant, terms) ← term.Terms.constant before.t original levels
    let values ← small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref args
    term.Terms.apps terms constant values
  | _ => fail .panic

/-- The constructor template reads with the existing container's exact universe levels and parameter arguments, preserving the full term-store invariant. -/
theorem restore_constructor_template_refines {before original base result terms locals nm} {family : NestedFamily}
    (names : Levels.NamesInjective before.env.name_keys)
    (invariant : Terms.StoreInvariant before.t before.env locals)
    (nameRead : CNameReads before.env original nm)
    (baseRead : ExprReads before.t before.env locals base family.body)
    (h : restoreConstructorTemplate before original base = ok (result, terms)) :
    Terms.StoreInvariant terms before.env locals ∧
    ReadingExtends before.t terms before.env before.env ∧
    ExprReads terms before.env locals result (apps (.const nm family.levels) family.parameters) := by
  unfold restoreConstructorTemplate at h
  obtain ⟨⟨head, args⟩, spine, h⟩ := bind_eq_ok h
  obtain ⟨argsWF, headRead, argumentReads⟩ := Terms.spine_spec invariant.terms.nodes baseRead spine
  simp only [NestedFamily.body, apps_head, ConLeche.Expr.getAppFn,
    apps_arguments, ConLeche.Expr.getAppArgs, List.nil_append] at headRead argumentReads
  generalize headExpr : ConLeche.Expr.const family.original family.levels = exprHead at headRead
  simp only [lift, bind_ok, Terms.clone_node] at h
  obtain ⟨node, indexed, h⟩ := bind_eq_ok h
  have stored : (arenaData before.t.scope.nodes)[head.val]? = some node := by
    simpa using Terms.node_index indexed invariant.terms.nodes
  obtain ⟨actual, entry, shape⟩ := Terms.exprReads_node headRead
  have equal := Option.some.inj (entry.symm.trans stored)
  subst node
  cases shape with
  | const keyRead levelsRead =>
    have levelsEq := (ConLeche.Expr.const.inj headExpr).2
    rw [← levelsEq] at levelsRead
    simp only [bind_ok] at h
    obtain ⟨values, view, h⟩ := bind_eq_ok h
    obtain ⟨⟨constant, middle⟩, constantCall, h⟩ := bind_eq_ok h
    obtain ⟨invariant1, growth1, constantRead⟩ := constant_reading names invariant nameRead
      (by simpa only [Terms.universe_args_slice view] using levelsRead) constantCall
    obtain ⟨arguments, viewArgs, h⟩ := bind_eq_ok h
    have reads : List.Forall₂ (ExprReads middle before.env locals) arguments.val family.parameters := by
      simpa only [arguments_slice argsWF viewArgs] using argumentReads.imp (fun _ _ r => r.mono growth1)
    obtain ⟨growth2, output⟩ := Terms.apps_spec invariant1.terms constantRead reads h
    exact ⟨invariant1.apps names constantRead reads h, Terms.readingExtends_trans growth1 growth2,
      by simpa only [apps] using output⟩

  | _ => cases headExpr

end Kernel.Proof.Inductive
