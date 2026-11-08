import Proof.Inductive.LocalTelescopeRenaming
import Proof.Inductive.LocalRenamingConstructor

namespace Kernel.Proof.Inductive

open ConLeche (Expr)

/-- Application-spine arguments of an iterated application retain their original order. -/
theorem getAppArgs_apps (head : Expr) (args : List Expr) :
    (apps head args).getAppArgs = head.getAppArgs ++ args := by
  induction args generalizing head with
  | nil => simp only [apps, List.foldl_nil, List.append_nil]
  | cons arg args ih =>
    simpa only [apps, List.foldl_cons, Expr.getAppArgs, List.append_assoc, List.singleton_append] using
      ih (.app head arg)

/-- A family application's result indices are uniquely determined by its result and shared parameter prefix. -/
theorem FamilyApp.indices_unique {names arity levels params expr member left right}
    (first : FamilyApp names arity levels params expr member left)
    (second : FamilyApp names arity levels params expr member right) : left = right := by
  have equal := congrArg Expr.getAppArgs (first.2.2.1.symm.trans second.2.2.1)
  simp only [getAppArgs_apps, Expr.getAppArgs, List.nil_append] at equal
  exact List.append_cancel_left equal

/-- Complete constructor evidence is transported from the checking pass to generation's separately allocated fields. Fresh allocation and the common syntactic telescope determine a permutation, its dependent annotations, its result and its indices; the declarative constructor judgment retains its original shape. -/
theorem constructor_generation_transport
    {checker block params result ctor checkedView generatedView accumulated source}
    (checked : ConstructorChecked checker block params result ctor checkedView)
    (checkedOpening : LocalTelescope accumulated source checkedView.fields checkedView.result)
    (generatedOpening : LocalTelescope accumulated source generatedView.fields generatedView.result)
    (checkedFresh : (params.map Local.id ++ checkedView.fields.map Local.id).Nodup)
    (generatedFresh : (params.map Local.id ++ generatedView.fields.map Local.id).Nodup)
    (sourceSupported : LocalSupport (params.map Local.id) source)
    (accumulatedSupported : ∀ value ∈ accumulated, LocalSupport (params.map Local.id) value)
    (paramsSupported : ∀ binder ∈ params, LocalSupport (params.map Local.id) binder.type)
    (signatureClosed : ctor.signature.type.hasFvar = false)
    (generatedFamily : FamilyApp block.names block.indexCount block.levels (arguments params)
      generatedView.result ctor.parent generatedView.indices) :
    ∃ rename : Nat ≃ Nat, params.map (Local.rename rename) = params ∧
      checkedView.rename rename = generatedView ∧
      ∀ target, CheckingRenaming checker target rename →
        ConstructorChecked target block params result ctor generatedView := by
  obtain ⟨rename, fixedParams, fields, residual⟩ := checkedOpening.exists_transport generatedOpening
    checkedFresh generatedFresh sourceSupported accumulatedSupported paramsSupported
  have renamedFamily := checked.2.2.2.2.1.rename rename
  rw [rename_fixed_arguments fixedParams, residual] at renamedFamily
  have indices := renamedFamily.indices_unique generatedFamily
  have viewEqual : checkedView.rename rename = generatedView := by
    cases checkedView
    cases generatedView
    simp only [ConstructorView.rename] at fields residual indices ⊢
    cases fields
    cases residual
    cases indices
    rfl
  refine ⟨rename, fixedParams, viewEqual, ?_⟩
  intro target transport
  rw [← viewEqual]
  exact checked.rename transport fixedParams (rename_closed rename _ signatureClosed)

end Kernel.Proof.Inductive
