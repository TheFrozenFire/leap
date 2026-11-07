import Proof.Nbe.InferConstSupportBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- The optional safety and universe-argument check for a constant. -/
noncomputable def inferConstGuardBT (self2 : nbe.Engine) (check1 : Bool) (n1 : Std.U32) (levels1 : nbe.List) :
    Result (Sum nbe.Engine (core.result.Result nbe.V error_ast.Error × nbe.Engine)) :=
      if check1
      then
        do
        let (r, self3) ← nbe.Engine.check_constant self2 n1 levels1
        match r with
        | core.result.Result.Ok _ => ok (Sum.inl self3)
        | core.result.Result.Err e1 =>
          ok (Sum.inr (core.result.Result.Err e1, self3))
      else ok (Sum.inl self2)

/-- The guarded insertion of a constant-inference cache entry for base terms. -/
noncomputable def inferConstFinishBT (self4 : nbe.Engine) (check1 : Bool) (e : Std.U32)
    (key : Std.U64) (val : nbe.V) (levels1 : nbe.List) (r : core.result.Result nbe.V error_ast.Error) :
    Result (core.result.Result nbe.V error_ast.Error × nbe.Engine) := do
        let i1 ← lift (UScalar.cast .Usize e)
        let s1 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref self4.t
        let i2 ← verified_arena.Arena.base_len s1.nodes
        if i1 < i2
        then
          if check1
          then
            let t ←
              table.Table.insert (BuiltinCopy (nbe.V × nbe.List × Std.U32))
                (TupleVUT.Insts.CoreDefaultDefault
                nbe.V.Insts.CoreDefaultDefault
                nbe.List.Insts.CoreDefaultDefault core.default.DefaultU32)
                self4.s.const_infer key (val, levels1, self4.scope)
            ok (r, { self4 with s := { self4.s with const_infer := t } })
          else
            let t ←
              table.Table.insert (BuiltinCopy (nbe.V × nbe.List × Std.U32))
                (TupleVUT.Insts.CoreDefaultDefault
                nbe.V.Insts.CoreDefaultDefault
                nbe.List.Insts.CoreDefaultDefault core.default.DefaultU32)
                self4.s.const_infer key (val, levels1, 0#u32)
            ok (r, { self4 with s := { self4.s with const_infer := t } })
        else ok (r, self4)

/-- The constant-inference cache-miss path. -/
noncomputable def inferConstMissBT (fs : Proof.Core.Functions) (self : nbe.Engine) (check1 : Bool)
    (env1 : nbe.EnvId) (e n1 : Std.U32) (key : Std.U64) :
    Result (core.result.Result nbe.V error_ast.Error × nbe.Engine) := do
    let (levels, self1) ← nbe.Engine.const_levels self e
    let (levels1, self2) ← nbe.Engine.subst_list self1 env1 levels
    let s : _root_.Sum _ ((core.result.Result nbe.V error_ast.Error) × _) ←
      inferConstGuardBT self2 check1 n1 levels1
    match s with
    | Sum.inl self3 =>
      let (r, self4) ← Proof.Core.const_type fs self3 n1 levels1
      match r with
      | core.result.Result.Ok val =>
        inferConstFinishBT self4 check1 e key val levels1 r
      | core.result.Result.Err _ => ok (r, self4)
    | Sum.inr p => ok p

/-- The constant-inference cache-hit path, including scope revalidation. -/
noncomputable def inferConstHitBT (self : nbe.Engine) (check1 : Bool) (n1 : Std.U32)
    (key : Std.U64) (t : nbe.V × nbe.List × Std.U32) :
    Result (core.result.Result nbe.V error_ast.Error × nbe.Engine) := do
    let (t1, levels, checked) := t
    if check1
    then
      if checked != self.scope
      then
        let (r, self1) ← nbe.Engine.check_constant self n1 levels
        match r with
        | core.result.Result.Ok _ =>
          let t2 ←
            table.Table.insert (BuiltinCopy (nbe.V × nbe.List × Std.U32))
              (TupleVUT.Insts.CoreDefaultDefault
              nbe.V.Insts.CoreDefaultDefault
              nbe.List.Insts.CoreDefaultDefault core.default.DefaultU32)
              self1.s.const_infer key (t1, levels, self1.scope)
          ok (core.result.Result.Ok t1,
            { self1 with s := { self1.s with const_infer := t2 } })
        | core.result.Result.Err e1 => ok (core.result.Result.Err e1, self1)
      else ok (core.result.Result.Ok t1, self)
    else ok (core.result.Result.Ok t1, self)

end Kernel.Proof.Nbe
