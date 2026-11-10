import Proof.Nbe.Judgments

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- An explicit constant occurrence in stored syntax, including annotations and erased arguments. Literal expansions and package metadata have separate installer certificates. -/
inductive ConstOccurs (W : World) : U32 → U32 → Prop
  | const {e n us} : W.node e = some (.Const n us) → ConstOccurs W e n
  | appLeft {e f a n} : W.node e = some (.App f a) → ConstOccurs W f n → ConstOccurs W e n
  | appRight {e f a n} : W.node e = some (.App f a) → ConstOccurs W a n → ConstOccurs W e n
  | lamType {e a b n} : W.node e = some (.Lam a b) → ConstOccurs W a n → ConstOccurs W e n
  | lamBody {e a b n} : W.node e = some (.Lam a b) → ConstOccurs W b n → ConstOccurs W e n
  | piType {e a b n} : W.node e = some (.Pi a b) → ConstOccurs W a n → ConstOccurs W e n
  | piBody {e a b n} : W.node e = some (.Pi a b) → ConstOccurs W b n → ConstOccurs W e n
  | letType {e a v b n} : W.node e = some (.Let a v b) → ConstOccurs W a n → ConstOccurs W e n
  | letValue {e a v b n} : W.node e = some (.Let a v b) → ConstOccurs W v n → ConstOccurs W e n
  | letBody {e a v b n} : W.node e = some (.Let a v b) → ConstOccurs W b n → ConstOccurs W e n
  | projArg {e s i a n} : W.node e = some (.Proj s i a) → ConstOccurs W a n → ConstOccurs W e n

/-- Full inference checks the safety of every explicit constant occurrence. In particular, discarded arguments and annotations cannot hide unsafe or partial constants. -/
theorem infer_full_constants_safe {W e n} (occurrence : ConstOccurs W e n)
    {frame substitution result} (checked : Derives W frame (.infer .full substitution e result)) :
    ∃ declaration, W.decl n = some declaration ∧ declaration.Safe := by
  induction occurrence generalizing frame substitution result with
  | const stored =>
    cases checked <;> simp_all only [Option.some.injEq, reduceCtorEq, expr_ast.Node.Const.injEq,
      expr_ast.Node.App.injEq, expr_ast.Node.Lam.injEq, expr_ast.Node.Pi.injEq,
      expr_ast.Node.Let.injEq, expr_ast.Node.Proj.injEq]
    rename_i named
    cases named with
    | headConst lookup _ safe _ => exact ⟨_, lookup, (safe rfl).1⟩
  | appLeft stored occurrence ih =>
    cases checked <;> simp_all only [Option.some.injEq, reduceCtorEq, expr_ast.Node.Const.injEq,
      expr_ast.Node.App.injEq, expr_ast.Node.Lam.injEq, expr_ast.Node.Pi.injEq,
      expr_ast.Node.Let.injEq, expr_ast.Node.Proj.injEq]
    all_goals obtain ⟨rfl, rfl⟩ := stored; exact ih (by assumption)
  | appRight stored occurrence ih =>
    cases checked <;> simp_all only [Option.some.injEq, reduceCtorEq, expr_ast.Node.Const.injEq,
      expr_ast.Node.App.injEq, expr_ast.Node.Lam.injEq, expr_ast.Node.Pi.injEq,
      expr_ast.Node.Let.injEq, expr_ast.Node.Proj.injEq]
    all_goals obtain ⟨rfl, rfl⟩ := stored; exact ih (by assumption)
  | lamType stored occurrence ih =>
    cases checked <;> simp_all only [Option.some.injEq, reduceCtorEq, expr_ast.Node.Const.injEq,
      expr_ast.Node.App.injEq, expr_ast.Node.Lam.injEq, expr_ast.Node.Pi.injEq,
      expr_ast.Node.Let.injEq, expr_ast.Node.Proj.injEq]
    exact ih (by assumption)
  | lamBody stored occurrence ih =>
    cases checked <;> simp_all only [Option.some.injEq, reduceCtorEq, expr_ast.Node.Const.injEq,
      expr_ast.Node.App.injEq, expr_ast.Node.Lam.injEq, expr_ast.Node.Pi.injEq,
      expr_ast.Node.Let.injEq, expr_ast.Node.Proj.injEq]
    exact ih (by assumption)
  | piType stored occurrence ih =>
    cases checked <;> simp_all only [Option.some.injEq, reduceCtorEq, expr_ast.Node.Const.injEq,
      expr_ast.Node.App.injEq, expr_ast.Node.Lam.injEq, expr_ast.Node.Pi.injEq,
      expr_ast.Node.Let.injEq, expr_ast.Node.Proj.injEq]
    exact ih (by assumption)
  | piBody stored occurrence ih =>
    cases checked <;> simp_all only [Option.some.injEq, reduceCtorEq, expr_ast.Node.Const.injEq,
      expr_ast.Node.App.injEq, expr_ast.Node.Lam.injEq, expr_ast.Node.Pi.injEq,
      expr_ast.Node.Let.injEq, expr_ast.Node.Proj.injEq]
    exact ih (by assumption)
  | letType stored occurrence ih =>
    cases checked <;> simp_all only [Option.some.injEq, reduceCtorEq, expr_ast.Node.Const.injEq,
      expr_ast.Node.App.injEq, expr_ast.Node.Lam.injEq, expr_ast.Node.Pi.injEq,
      expr_ast.Node.Let.injEq, expr_ast.Node.Proj.injEq]
    exact ih (by assumption)
  | letValue stored occurrence ih =>
    cases checked <;> simp_all only [Option.some.injEq, reduceCtorEq, expr_ast.Node.Const.injEq,
      expr_ast.Node.App.injEq, expr_ast.Node.Lam.injEq, expr_ast.Node.Pi.injEq,
      expr_ast.Node.Let.injEq, expr_ast.Node.Proj.injEq]
    exact ih (by assumption)
  | letBody stored occurrence ih =>
    cases checked <;> simp_all only [Option.some.injEq, reduceCtorEq, expr_ast.Node.Const.injEq,
      expr_ast.Node.App.injEq, expr_ast.Node.Lam.injEq, expr_ast.Node.Pi.injEq,
      expr_ast.Node.Let.injEq, expr_ast.Node.Proj.injEq]
    exact ih (by assumption)
  | projArg stored occurrence ih =>
    cases checked <;> simp_all only [Option.some.injEq, reduceCtorEq, expr_ast.Node.Const.injEq,
      expr_ast.Node.App.injEq, expr_ast.Node.Lam.injEq, expr_ast.Node.Pi.injEq,
      expr_ast.Node.Let.injEq, expr_ast.Node.Proj.injEq]
    exact ih (by assumption)

end Kernel.Proof.Nbe
