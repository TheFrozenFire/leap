import Proof.Inductive.PositiveIndependence
import Proof.Inductive.ConcreteConstructorTelescope

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-! # Field positivity along the constructor telescope

The executable constructor telescope opens each binder by substituting the
returned parameter and field handles, and checks each field's positivity
against the fields already classified recursive. Every field position of the
returned telescope carries an `IndependentPositive` derivation over the
parameters and the earlier fields, avoiding the earlier recursive fields, with
the actual recursive flag. -/

theorem LocalSupport.liftLooseBVars {allowed : List Nat} :
    ∀ (e : ConLeche.Expr) (amount cutoff : Nat), LocalSupport allowed e →
      LocalSupport allowed (e.liftLooseBVars amount cutoff) := by
  intro e
  induction e <;> intro amount cutoff support <;>
    simp_all [ConLeche.Expr.liftLooseBVars, LocalSupport]
  split <;> trivial

theorem LocalSupport.instantiateMany {allowed : List Nat} {values : List ConLeche.Expr}
    (supported : ∀ value ∈ values, LocalSupport allowed value) :
    ∀ (e : ConLeche.Expr) (depth : Nat), LocalSupport allowed e →
      LocalSupport allowed (Terms.instantiateMany values depth e) := by
  intro e
  induction e <;> intro depth support <;> simp_all [Terms.instantiateMany, LocalSupport]
  repeat' split
  all_goals first | trivial | exact LocalSupport.liftLooseBVars _ _ _ (supported _ (List.getElem_mem _))

/-- The fields classified recursive, in telescope order. -/
def recursiveFieldLocals (fields : List Local) (kinds : List Bool) : List Local :=
  (fields.zip kinds).filterMap fun (field, recursive) => if recursive then some field else none

theorem recursiveLocals_eq (fields : List Local) (kinds : List Bool) :
    recursiveLocals fields kinds = (recursiveFieldLocals fields kinds).map Local.id := by
  unfold recursiveLocals recursiveFieldLocals
  rw [List.map_filterMap]
  congr 1
  funext entry
  obtain ⟨field, recursive⟩ := entry
  cases recursive <;> rfl

theorem recursiveFieldLocals_snoc {fields : List Local} {kinds : List Bool} (lengths : fields.length = kinds.length)
    (field : Local) (recursive : Bool) :
    recursiveFieldLocals (fields ++ [field]) (kinds ++ [recursive]) =
      recursiveFieldLocals fields kinds ++ (if recursive then [field] else []) := by
  unfold recursiveFieldLocals
  rw [List.zip_append lengths, List.filterMap_append]
  cases recursive <;> simp

/-- Every field of the active telescope after the parameters is independently positive over the parameters and the earlier fields, avoiding the earlier recursive fields, with its recorded recursive flag. -/
def FieldsPositive (J : Checking) (names : List ConLeche.Name) (nindices : ConLeche.Name → Nat)
    (levels : List ConLeche.Level) (paramLocals : List Local) (np : Nat) (active : List Local)
    (kinds : List Bool) : Prop :=
  ∀ j field, (active.drop np)[j]? = some field →
    IndependentPositive J names nindices levels (arguments paramLocals)
      (recursiveLocals ((active.drop np).take j) kinds) (active.take (np + j)) field.type (kinds.getD j false)

/-- The returned handles of a constructor telescope read as its value-free active locals, each typed over the earlier ones, beginning with the supplied parameter locals. -/
structure ActiveTelescope {names checker} (state : ConstructorState names checker) (paramLocals : List Local)
    (np : Nat) (values : List U32) (active : List Local) : Prop where
  reads : List.Forall₂ (fun handle x => ExprReads checker.en.t checker.en.env (localTypes state.context) handle x.expr)
    values active
  entries : ∀ x ∈ active, state.context[x.id]? = some ⟨x.type, none⟩
  supported : ∀ k x, active[k]? = some x → LocalSupport ((active.take k).map Local.id) x.type
  parameters : ∀ k x, k < np → active[k]? = some x → paramLocals[k]? = some x

private theorem context_entry_prefix {context context' : List Spec.LocalDecl} (extension : context <+: context')
    {i : Nat} {d} (entry : context[i]? = some d) : context'[i]? = some d := by
  obtain ⟨suffix, rfl⟩ := extension
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp entry).1]
  exact entry

theorem ActiveTelescope.extend {names before after paramLocals np values active}
    {source : ConstructorState names before} {target : ConstructorState names after}
    (telescope : ActiveTelescope source paramLocals np values active)
    (extension : ConstructorStateExtension source target) :
    ActiveTelescope target paramLocals np values active :=
  ⟨telescope.reads.imp fun _ _ reading => extension.expr reading,
    fun x member => context_entry_prefix extension.context (telescope.entries x member),
    telescope.supported, telescope.parameters⟩

/-- Accepted constructor callbacks keep the parameter count, parameter handles, formers and levels, and a parameter position keeps the recursive fields. -/
theorem constructor_callback_closure {np params result inds levels recursiveFields sourceNames flag
    before count domain handle after closure back backFlag}
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut9CheckerUsizeU32ResultOptionU32Error.call_mut
      (np, params, result, inds, levels, recursiveFields, sourceNames, flag) (before, count, domain) =
        ok (.Ok (some handle), after, closure, back, backFlag)) :
    closure.1 = np ∧ closure.2.1 = params ∧ closure.2.2.2.1 = inds ∧ closure.2.2.2.2.1 = levels ∧
      (count.val < np.val → closure.2.2.2.2.2.1 = recursiveFields) := by
  by_cases parameter : count < np
  · unfold inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut9CheckerUsizeU32ResultOptionU32Error.call_mut
      at call
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
    rw [ite_eq_left parameter] at call
    repeat' dependency_step call
    all_goals cases Result.ok_injective call
    all_goals exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · unfold inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut9CheckerUsizeU32ResultOptionU32Error.call_mut
      at call
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
    rw [ite_eq_right parameter] at call
    repeat' dependency_step call
    all_goals cases Result.ok_injective call
    all_goals exact ⟨rfl, rfl, rfl, rfl, fun below => absurd below (by scalar_tac)⟩

/-- A callback at a parameter position returns the supplied parameter handle. -/
theorem constructor_callback_parameter {np params result inds levels recursiveFields sourceNames flag
    before count domain handle after closure back backFlag} (below : count.val < np.val)
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut9CheckerUsizeU32ResultOptionU32Error.call_mut
      (np, params, result, inds, levels, recursiveFields, sourceNames, flag) (before, count, domain) =
        ok (.Ok (some handle), after, closure, back, backFlag)) :
    params.val[count.val]? = some handle := by
  have parameter : count < np := by scalar_tac
  have selected : ∃ selected, Slice.index_usize params count = ok selected ∧ handle = selected := by
    unfold inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut9CheckerUsizeU32ResultOptionU32Error.call_mut
      at call
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
    rw [ite_eq_left parameter] at call
    repeat' dependency_step call
    all_goals cases Result.ok_injective call
    all_goals simp_all only
    all_goals exact ⟨_, by first | assumption | rfl, rfl⟩
  obtain ⟨_, selected, rfl⟩ := selected
  unfold Slice.index_usize at selected
  split at selected
  · simp at selected
  · rename_i found
    cases Result.ok_injective selected
    simpa using found

end Kernel.Proof.Inductive
