import Proof.Native.FixedSnapshots

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native.FixedEval

deriving instance DecidableEq for level_ast.Univ

/-- Computable structural equality for fixed universe-interner histories. -/
def univEq (a b : level_ast.Univ) : Bool := decide (a = b)

theorem univEq_lawful (a b : level_ast.Univ) : univEq a b = true ↔ a = b := by
  simp [univEq]

theorem univ_eq_spec : Model.EqSpec level_ast.Univ.Insts.CoreCmpEq := by
  intro a b
  cases a <;> cases b <;>
    simp [level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq,
      level_ast.Univ.read_discriminant, lift, core.cmp.impls.PartialEqU32.eq]
  all_goals split <;> simp_all

@[cbv_eval] theorem univ_default_eq :
    verified_interner.Interner.Insts.CoreDefaultDefault.default level_ast.Univ U32 =
      ok (exposeInterner (emptySnapshot level_ast.Univ U32 univEq)) :=
  interner_default_eq _ _ _

@[cbv_eval] theorem univ_get_eq (s : InternerSnapshot level_ast.Univ U32 univEq)
    (key : level_ast.Univ) :
    verified_interner.Interner.get level_ast.Univ.Insts.CoreHashHash
      level_ast.Univ.Insts.CoreCmpEq level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreCloneClone (exposeInterner s) key =
      ok (historyLookup univEq s.entries key) := snapshot_get_eq univ_eq_spec _ _

noncomputable section

@[cbv_eval] theorem univ_insert_eq (s : InternerSnapshot level_ast.Univ U32 univEq)
    (key : level_ast.Univ) (value : U32) :
    verified_interner.Interner.insert level_ast.Univ.Insts.CoreHashHash
      level_ast.Univ.Insts.CoreCmpEq level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreCloneClone (exposeInterner s) key value =
      if h : s.entries.length + 1 ≤ 4294967295 then
        ok (exposeInterner (insertSnapshot s key value univEq_lawful (portable_bound h)))
      else verified_interner.Interner.insert level_ast.Univ.Insts.CoreHashHash
        level_ast.Univ.Insts.CoreCmpEq level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreCloneClone (exposeInterner s) key value := by
  split
  · exact snapshot_insert_eq univ_eq_spec univEq_lawful _ _ _ _
  · rfl

end

end Kernel.Proof.Native.FixedEval
