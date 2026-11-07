import Proof.Nbe.InferCacheBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- The generated Bound inference branch. -/
noncomputable def inferBoundBranchBT (fs : Proof.Core.Functions) (self : nbe.Engine) (check1 : Bool) (env1 : nbe.EnvId) (e : Std.U32) (v : nbe.View) (i : Std.U32) :
    Result (core.result.Result nbe.V error_ast.Error × nbe.Engine) := do
  let r ← nbe.View.lookup v env1 i
  match r with
  | core.result.Result.Ok val =>
    if check1
    then Proof.Core.checked_type fs self val
    else Proof.Core.value_type fs self val
  | core.result.Result.Err _ => ok (r, self)

/-- The generated Free inference branch. -/
noncomputable def inferFreeBranchBT (fs : Proof.Core.Functions) (self : nbe.Engine) (check1 : Bool) (env1 : nbe.EnvId) (e : Std.U32) (i : Std.U32) :
    Result (core.result.Result nbe.V error_ast.Error × nbe.Engine) := do
  let (r, self1) ← Proof.Core.«local» fs self i
  match r with
  | core.result.Result.Ok val => Proof.Core.value_type fs self1 val
  | core.result.Result.Err _ => ok (r, self1)

/-- The generated Sort inference branch. -/
noncomputable def inferSortBranchBT (fs : Proof.Core.Functions) (self : nbe.Engine) (check1 : Bool) (env1 : nbe.EnvId) (e : Std.U32) (l : Std.U32) :
    Result (core.result.Result nbe.V error_ast.Error × nbe.Engine) := do
  let (l1, self1) ← nbe.Engine.import_level self l
  let (l2, self2) ← nbe.Engine.subst_level self1 env1 l1
  if check1
  then
    let s := alloc.vec.Vec.deref self2.params
    let b ← term.Universes.level_allowed self2.s.u l2 s
    if b
    then
      let (l3, u) ← term.Universes.succ self2.s.u l2
      let (v1, self3) ←
        nbe.Engine.sort { self2 with s := { self2.s with u } } l3
      ok (core.result.Result.Ok v1, self3)
    else
      let e1 ←
        core.convert.IntoFrom.into
          error_ast.Error.Insts.CoreConvertFromShared0Str (toStr
          "undeclared universe parameter")
      ok (core.result.Result.Err e1, self2)
  else
    let (l3, u) ← term.Universes.succ self2.s.u l2
    let (v1, self3) ←
      nbe.Engine.sort { self2 with s := { self2.s with u } } l3
    ok (core.result.Result.Ok v1, self3)

/-- The generated Const inference branch. -/
noncomputable def inferConstBranchBT (fs : Proof.Core.Functions) (self : nbe.Engine) (check1 : Bool) (env1 : nbe.EnvId) (e : Std.U32) (n1 : Std.U32) :
    Result (core.result.Result nbe.V error_ast.Error × nbe.Engine) := do
  let i ← lift (UScalar.cast .Usize env1)
  let en ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.EnvNode)
      self.s.envs i
  let key ← table.pack en.subst e
  let o ←
    table.Table.get (BuiltinCopy (nbe.V × nbe.List × Std.U32))
      (TupleVUT.Insts.CoreDefaultDefault nbe.V.Insts.CoreDefaultDefault
      nbe.List.Insts.CoreDefaultDefault core.default.DefaultU32)
      self.s.const_infer key
  match o with
  | none =>
    let (levels, self1) ← nbe.Engine.const_levels self e
    let (levels1, self2) ← nbe.Engine.subst_list self1 env1 levels
    let s : _root_.Sum _ ((core.result.Result nbe.V error_ast.Error) × _) ←
      if check1
      then
        do
        let (r, self3) ← nbe.Engine.check_constant self2 n1 levels1
        match r with
        | core.result.Result.Ok _ => ok (Sum.inl self3)
        | core.result.Result.Err e1 =>
          ok (Sum.inr (core.result.Result.Err e1, self3))
      else ok (Sum.inl self2)
    match s with
    | Sum.inl self3 =>
      let (r, self4) ← Proof.Core.const_type fs self3 n1 levels1
      match r with
      | core.result.Result.Ok val =>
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
      | core.result.Result.Err _ => ok (r, self4)
    | Sum.inr p => ok p
  | some t =>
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

/-- The generated Nat inference branch. -/
noncomputable def inferNatBranchBT (fs : Proof.Core.Functions) (self : nbe.Engine) (check1 : Bool) (env1 : nbe.EnvId) (e : Std.U32) (v : nbe.View) :
    Result (core.result.Result nbe.V error_ast.Error × nbe.Engine) := do
  let r ← nbe.View.impl.known v self.known.nat (toStr "Nat")
  match r with
  | core.result.Result.Ok val =>
    let s ← lift (Array.to_slice (Std.Array.empty Std.U32))
    let (v1, self1) ← nbe.Engine.named self val s
    ok (core.result.Result.Ok v1, self1)
  | core.result.Result.Err e1 => ok (core.result.Result.Err e1, self)

/-- The generated Str inference branch. -/
noncomputable def inferStrBranchBT (fs : Proof.Core.Functions) (self : nbe.Engine) (check1 : Bool) (env1 : nbe.EnvId) (e : Std.U32) :
    Result (core.result.Result nbe.V error_ast.Error × nbe.Engine) := do
  let (s, self1) ← nbe.Engine.literal self e
  Proof.Core.string_type fs self1 s check1

/-- The generated compound inference branch. -/
noncomputable def inferCachedBranchBT (fs : Proof.Core.Functions) (self : nbe.Engine) (check1 : Bool) (env1 : nbe.EnvId) (e : Std.U32) (v : nbe.View) :
    Result (core.result.Result nbe.V error_ast.Error × nbe.Engine) := do
  let b ← nbe.View.has_free v e
  let s : _root_.Sum _ ((core.result.Result nbe.V error_ast.Error) × _) ←
    if ¬ b
    then
      do
      let (r, self1) ← nbe.Engine.key_env self env1 e
      match r with
      | core.result.Result.Ok val => ok (Sum.inl (self1, val))
      | core.result.Result.Err e1 =>
        ok (Sum.inr (core.result.Result.Err e1, self1))
    else ok (Sum.inl (self, env1))
  match s with
  | Sum.inl p =>
    let (self1, key) := p
    let scope ←
      if check1
      then
        do
        let v1 ← nbe.Engine.view self1
        let i ← nbe.View.loose v1 e
        if i = 0#u64
        then
          let b1 ← nbe.View.polymorphic v1 e
          if b1
          then ok self1.scope
          else ok nbe.ANY_SCOPE
        else ok self1.scope
      else ok 0#u32
    let s1 : _root_.Sum (_ × nbe.EnvId) _ ←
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
    match s1 with
    | Sum.inl p1 =>
      let (s2, key1) := p1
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
            nbe.Engine)) { self1 with s := s2 } (check1, key1, e)
      match r with
      | core.result.Result.Ok val =>
        if ¬ b
        then
          let i ← table.pack key1 e
          let t ←
            table.Table.insert (BuiltinCopy (nbe.V × Std.U32))
              (Pair.Insts.CoreDefaultDefault nbe.V.Insts.CoreDefaultDefault
              core.default.DefaultU32) self2.s.infer i (val, scope)
          ok (r, { self2 with s := { self2.s with infer := t } })
        else ok (r, self2)
      | core.result.Result.Err _ => ok (r, self2)
    | Sum.inr p1 => ok p1
  | Sum.inr p => ok p

end Kernel.Proof.Nbe
