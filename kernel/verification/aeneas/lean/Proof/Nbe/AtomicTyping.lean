import Proof.Nbe.Judgments

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- A source node whose evaluation performs no application, projection or binder capture. -/
def AtomicNode : expr_ast.Node → Prop
  | .Bound .. | .Free .. | .Sort .. | .Const .. | .Nat .. | .Str .. => True
  | _ => False

/-- The type of an empty local head is the type stored with that head. -/
theorem LocalCode.value_type_eq {W frame grade index type} {declaration : LocalCode}
    (typed : VTypeD W frame grade (declaration.code index) type) : type = declaration.ty := by
  cases VTypeD.headNil_inv (fun _ hh => hh.loc_inv) typed
  rfl

/-- Empty local heads admit their stored type at every inference grade. -/
theorem LocalCode.value_type {W frame grade} (declaration : LocalCode) (index : Nat) :
    VTypeD W frame grade (declaration.code index) declaration.ty :=
  .vNeutral .headLoc .spineNil

/-- A local head's infer-only type is also its full value type. -/
theorem LocalCode.full_of_io {W frame index type} {declaration : LocalCode}
    (typed : VTypeD W frame .io (declaration.code index) type) :
    VTypeD W frame .full (declaration.code index) type := by
  rw [LocalCode.value_type_eq typed]
  exact LocalCode.value_type _ _

/-- Evaluation of a fully inferred atomic source preserves its exact inferred type, including when constant evaluation chooses a different fitting class. -/
theorem InferD.atomic_value_type {W frame captured term node type value}
    (stored : W.node term = some node) (atomic : AtomicNode node)
    (checked : InferD W frame .full captured term type)
    (evaluated : EvalD W frame captured term value) : VTypeD W frame .full value type := by
  cases node <;> simp only [AtomicNode] at atomic
  all_goals cases checked <;> simp_all
  all_goals cases evaluated <;> simp_all
  all_goals first
    | exact .vSortFull (by assumption)
    | exact .vNat (by assumption) (by assumption)
    | exact .vStr (by assumption)
    | exact LocalCode.full_of_io (by assumption)
    | (apply Derives.vNeutral (es := []) _ .spineNil
       cases ‹Derives W frame (.headTy .full _ _)›
       exact .headConst (by assumption) (by assumption) (by assumption) (by assumption))

/-- A fully typed value returned by an atomic evaluation supplies a full source inference at that exact type. This is the capture-replacement base case without a type-conversion or declaration-typing hypothesis. -/
theorem EvalD.atomic_infer_of_value_type {W frame captured term node type value}
    (stored : W.node term = some node) (atomic : AtomicNode node)
    (evaluated : EvalD W frame captured term value)
    (typed : VTypeD W frame .full value type) : InferD W frame .full captured term type := by
  cases node <;> simp only [AtomicNode] at atomic
  all_goals cases evaluated <;> simp_all
  all_goals try first
    | exact .inferBound (by assumption) (by assumption) typed
    | (rw [LocalCode.value_type_eq typed]
       exact .inferFree (by assumption) (by assumption) (LocalCode.value_type _ _))
  all_goals first
    | (obtain ⟨rfl, allowed⟩ := VTypeD.sort_inv typed
       exact .inferSort (by assumption) (by assumption) allowed rfl)
    | (obtain ⟨_, known, named⟩ := VTypeD.nat_inv typed
       exact .inferNat (by assumption) known named)
    | exact .inferStr (by assumption) (VTypeD.str_inv typed)
    | (obtain ⟨_, head⟩ := VTypeD.constNil_inv typed
       exact .inferConst (by assumption) (by assumption) head)

/-- Replacing the innermost capture by an atomic source term preserves the bound variable's exact inferred type. -/
theorem InferD.substitute_bound_atomic {W frame captured body argument node value type}
    (bound : W.node body = some (.Bound 0#u32))
    (stored : W.node argument = some node) (atomic : AtomicNode node)
    (evaluated : EvalD W frame captured argument value)
    (checked : InferD W frame .full (captured.push value) body type) :
    InferD W frame .full captured argument type := by
  have typed : VTypeD W frame .full value type := by
    cases checked <;> simp_all [CEnv.cell_push_zero]
  exact evaluated.atomic_infer_of_value_type stored atomic typed

/-- Removing an innermost capture shifts each retained outer index down by one and preserves its exact inferred type. -/
theorem InferD.substitute_outer_bound {W frame captured value body substituted sourceIndex targetIndex type}
    (source : W.node body = some (.Bound sourceIndex))
    (target : W.node substituted = some (.Bound targetIndex))
    (indices : sourceIndex.val = targetIndex.val + 1)
    (checked : InferD W frame .full (captured.push value) body type) :
    InferD W frame .full captured substituted type := by
  cases checked <;> simp_all [CEnv.cell_push_succ]
  exact .inferBound target (by assumption) (by assumption)

end Kernel.Proof.Nbe
