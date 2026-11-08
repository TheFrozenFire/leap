import Proof.Inductive.LocalRenamingExpr

namespace Kernel.Proof.Inductive

open ConLeche (Expr)

/-- Every explicit local level in an expression, including its annotations, belongs to the supplied support. -/
def LocalSupport (allowed : List Nat) : Expr → Prop
  | .fvar index type => index ∈ allowed ∧ LocalSupport allowed type
  | .app a b | .lam a b | .forallE a b => LocalSupport allowed a ∧ LocalSupport allowed b
  | .letE a v b => LocalSupport allowed a ∧ LocalSupport allowed v ∧ LocalSupport allowed b
  | .proj _ _ a => LocalSupport allowed a
  | _ => True

/-- Fixing all supported levels fixes the entire expression, including dependent annotations. -/
theorem rename_supported {allowed : List Nat} {rename : Nat → Nat} {expr : Expr}
    (supported : LocalSupport allowed expr)
    (fixed : ∀ index ∈ allowed, rename index = index) :
    renameLocals rename expr = expr := by
  induction expr <;> simp_all [LocalSupport, renameLocals]

/-- A telescope whose dependent annotations use its own supported levels is fixed by any permutation fixing those levels. -/
theorem rename_supported_context {context : List Local} {rename : Nat → Nat}
    (supported : ∀ binder ∈ context, LocalSupport (context.map Local.id) binder.type)
    (fixed : ∀ index ∈ context.map Local.id, rename index = index) :
    context.map (Local.rename rename) = context := by
  apply List.ext_getElem
  · simp
  · intro i leftBound rightBound
    rw [List.getElem_map]
    have member := List.getElem_mem rightBound
    have idFixed := fixed _ (List.mem_map.mpr ⟨_, member, rfl⟩)
    have typeFixed := rename_supported (supported _ member) fixed
    cases binderEq : context[i] with
    | mk index type =>
      simp only [binderEq] at idFixed typeFixed
      simp only [Local.rename, idFixed, typeFixed]

end Kernel.Proof.Inductive
