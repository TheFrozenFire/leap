import Proof.Nbe.InferStampBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The exact optional key-environment normalization phase. -/
noncomputable def inferKeyBT (self : nbe.Engine) (env1 : nbe.EnvId) (e : Std.U32) (b : Bool) :
    Result (Sum (nbe.Engine × nbe.EnvId) (core.result.Result nbe.V error_ast.Error × nbe.Engine)) :=
    if ¬ b
    then
      do
      let (r, self1) ← nbe.Engine.key_env self env1 e
      match r with
      | core.result.Result.Ok val => ok (Sum.inl (self1, val))
      | core.result.Result.Err e1 =>
        ok (Sum.inr (core.result.Result.Err e1, self1))
    else ok (Sum.inl (self, env1))

/-- The exact inference-cache probe and stamp comparison phase. -/
noncomputable def inferCacheGetBT (self1 : nbe.Engine) (check1 : Bool) (key : nbe.EnvId) (e scope : Std.U32) (b : Bool) :
    Result (Sum (nbe.Store × nbe.EnvId) (core.result.Result nbe.V error_ast.Error × nbe.Engine)) :=
      if ¬ b
      then
        do
        let i ← table.pack key e
        let o ←
          table.Table.get (BuiltinCopy (nbe.V × Std.U32))
            (Pair.Insts.CoreDefaultDefault nbe.V.Insts.CoreDefaultDefault
            core.default.DefaultU32) self1.s.infer i
        let s2 : _root_.Sum _ ((core.result.Result nbe.V error_ast.Error) ×
          _) ←
          match o with
          | none => ok (Sum.inl ())
          | some p1 =>
            let (t, s3) := p1
            if check1
            then
              if s3 = scope
              then ok (Sum.inr (core.result.Result.Ok t, self1))
              else ok (Sum.inl ())
            else ok (Sum.inr (core.result.Result.Ok t, self1))
        match s2 with
        | Sum.inl _ => ok (Sum.inl (self1.s, key))
        | Sum.inr p1 => ok (Sum.inr p1)
      else ok (Sum.inl (self1.s, key))

/-- The guarded compound-inference phase and its optional cache insertion. -/
noncomputable def inferCacheRunBT (fs : Proof.Core.Functions) (self1 : nbe.Engine)
    (check1 : Bool) (key : nbe.EnvId) (e scope : Std.U32) (b : Bool) :
    Result (core.result.Result nbe.V error_ast.Error × nbe.Engine) := do
      let (r, self2) ←
        nbe.Engine.guarded
          ({
            call_once :=
              Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVError.call_once fs
            } :
            core.ops.function.FnOnce
            nbe.Engine.infer.closure
            nbe.Engine
            ((core.result.Result
            nbe.V
            error_ast.Error)
            ×
            nbe.Engine)) self1 (check1, key, e)
      match r with
      | core.result.Result.Ok val =>
        if ¬ b
        then
          let i ← table.pack key e
          let t ←
            table.Table.insert (BuiltinCopy (nbe.V × Std.U32))
              (Pair.Insts.CoreDefaultDefault nbe.V.Insts.CoreDefaultDefault
              core.default.DefaultU32) self2.s.infer i (val, scope)
          ok (r, { self2 with s := { self2.s with infer := t } })
        else ok (r, self2)
      | core.result.Result.Err _ => ok (r, self2)

end Kernel.Proof.Nbe
