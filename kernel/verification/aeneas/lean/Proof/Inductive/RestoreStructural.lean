import Proof.Inductive.RestoreTemplateRefinement
import Proof.Inductive.SpineExpressions

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- The structural continuation of nested restoration, used once the application head has no mapped template. -/
noncomputable def restoreStructural (nested : inductive.Nested) (before : parse.Input) (e : U32)
    (recmap : Slice (U32 × U32)) :
    Result (core.result.Result U32 error_ast.Error × parse.Input) := do
  let s2 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref before.t
  let i1 ← lift (UScalar.cast .Usize e)
  let n3 ←
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index s2.nodes i1
  match n3 with
  | expr_ast.Node.App a b =>
    let (r, input1) ← inductive.Nested.restore nested before a recmap
    match r with
    | core.result.Result.Ok val =>
      let (r1, input2) ← inductive.Nested.restore nested input1 b recmap
      match r1 with
      | core.result.Result.Ok val1 =>
        let (i2, t1) ← term.Terms.node input2.t (expr_ast.Node.App val val1)
        ok (core.result.Result.Ok i2, { input2 with t := t1 })
      | core.result.Result.Err _ => ok (r1, input2)
    | core.result.Result.Err _ => ok (r, input1)
  | expr_ast.Node.Lam a b =>
    let (r, input1) ← inductive.Nested.restore nested before a recmap
    match r with
    | core.result.Result.Ok val =>
      let (r1, input2) ← inductive.Nested.restore nested input1 b recmap
      match r1 with
      | core.result.Result.Ok val1 =>
        let (i2, t1) ← term.Terms.node input2.t (expr_ast.Node.Lam val val1)
        ok (core.result.Result.Ok i2, { input2 with t := t1 })
      | core.result.Result.Err _ => ok (r1, input2)
    | core.result.Result.Err _ => ok (r, input1)
  | expr_ast.Node.Pi a b =>
    let (r, input1) ← inductive.Nested.restore nested before a recmap
    match r with
    | core.result.Result.Ok val =>
      let (r1, input2) ← inductive.Nested.restore nested input1 b recmap
      match r1 with
      | core.result.Result.Ok val1 =>
        let (i2, t1) ← term.Terms.node input2.t (expr_ast.Node.Pi val val1)
        ok (core.result.Result.Ok i2, { input2 with t := t1 })
      | core.result.Result.Err _ => ok (r1, input2)
    | core.result.Result.Err _ => ok (r, input1)
  | expr_ast.Node.Let a b c =>
    let (r, input1) ← inductive.Nested.restore nested before a recmap
    match r with
    | core.result.Result.Ok val =>
      let (r1, input2) ← inductive.Nested.restore nested input1 b recmap
      match r1 with
      | core.result.Result.Ok val1 =>
        let (r2, input3) ← inductive.Nested.restore nested input2 c recmap
        match r2 with
        | core.result.Result.Ok val2 =>
          let (i2, t1) ←
            term.Terms.node input3.t (expr_ast.Node.Let val val1 val2)
          ok (core.result.Result.Ok i2, { input3 with t := t1 })
        | core.result.Result.Err _ => ok (r2, input3)
      | core.result.Result.Err _ => ok (r1, input2)
    | core.result.Result.Err _ => ok (r, input1)
  | expr_ast.Node.Proj n5 i2 a =>
    let (r, input1) ← inductive.Nested.restore nested before a recmap
    match r with
    | core.result.Result.Ok val =>
      let (i3, t1) ← term.Terms.node input1.t (expr_ast.Node.Proj n5 i2 val)
      ok (core.result.Result.Ok i3, { input1 with t := t1 })
    | core.result.Result.Err _ => ok (r, input1)
  | _ =>
    let (i2, t1) ← term.Terms.node before.t n3
    ok (core.result.Result.Ok i2, { before with t := t1 })

/-- Structural restoration composes recursive body refinements on strict syntactic subexpressions. -/
theorem restore_structural_refines {locals nested recmap m expr before after handle result}
    (children : ∀ child : ConLeche.Expr, sizeOf child < sizeOf expr →
      BodyRestorationAt nested recmap m locals child)
    (ordinary : m.Ordinary expr)
    (model : RestorationReading before.t before.env locals nested recmap m)
    (hw : Terms.StoreInvariant before.t before.env locals)
    (input : ExprReads before.t before.env locals handle expr)
    (h : restoreStructural nested before handle recmap = ok (.Ok result, after)) :
    after = {before with t := after.t, checks := after.checks} ∧
    Terms.StoreInvariant after.t before.env locals ∧
    ReadingExtends before.t after.t before.env before.env ∧
    ∃ restored, ExprReads after.t before.env locals result restored ∧ Restores m expr restored := by
  unfold restoreStructural at h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok, Terms.clone_node] at h
  obtain ⟨node, indexed, h⟩ := bind_eq_ok h
  have stored : (arenaData before.t.scope.nodes)[handle.val]? = some node := by
    simpa using Terms.node_index indexed hw.terms.nodes
  obtain ⟨actual, entry, shape⟩ := Terms.exprReads_node input
  have equal := Option.some.inj (entry.symm.trans stored)
  subst node
  cases shape with
  | @app f a F A first second =>
    simp only [bind_ok] at h
    obtain ⟨⟨verdict, middle⟩, firstCall, h⟩ := bind_eq_ok h
    cases verdict with
    | Err error => simp at h
    | Ok restoredFirst =>
      obtain ⟨frame1, inv1, growth1, first', read1, restored1⟩ :=
        children F (by simp only [ConLeche.Expr.app.sizeOf_spec]; omega) before middle _ _ model hw first firstCall
      have env1 : middle.env = before.env := by rw [frame1]
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      obtain ⟨⟨verdict2, last⟩, secondCall, h⟩ := bind_eq_ok h
      cases verdict2 with
      | Err error => simp at h
      | Ok restoredSecond =>
        obtain ⟨frame2, inv2, growth2, second', read2, restored2⟩ :=
          children A (by simp only [ConLeche.Expr.app.sizeOf_spec]; omega) middle last _ _
            (by simpa only [env1] using model.mono growth1)
            (by simpa only [env1] using inv1)
            (by simpa only [env1] using second.mono growth1) secondCall
        have env2 : last.env = before.env := by rw [frame2, env1]
        simp only [env1] at growth2 read2 inv2
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        obtain ⟨⟨result', terms⟩, construction, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have read1' : ExprReads last.t last.env locals restoredFirst first' := by
          simpa only [env1, env2] using read1.mono growth2
        have read2' : ExprReads last.t last.env locals restoredSecond second' := by
          simpa only [env1, env2] using read2
        obtain ⟨growth3, output⟩ := Terms.node_spec (env := last.env) (locals := locals) inv2.terms.nodes
          (.app read1' read2') construction
        refine ⟨?_, ?_, ?_, ConLeche.Expr.app first' second', ?_, .app ordinary restored1 restored2⟩
        · rw [frame2, frame1]
        · have inv2' : Terms.StoreInvariant last.t last.env locals := by simpa only [env1, env2] using inv2
          simpa only [env2] using inv2'.node
            (by simpa only [env2] using model.names)
            (.app read1' read2') construction
        · exact Terms.readingExtends_trans growth1 (Terms.readingExtends_trans
            (by simpa only [env1] using growth2) (by simpa only [env2] using growth3))
        · simpa only [env2] using output
  | @lam f a F A first second =>
    simp only [bind_ok] at h
    obtain ⟨⟨verdict, middle⟩, firstCall, h⟩ := bind_eq_ok h
    cases verdict with
    | Err error => simp at h
    | Ok restoredFirst =>
      obtain ⟨frame1, inv1, growth1, first', read1, restored1⟩ :=
        children F (by simp only [ConLeche.Expr.lam.sizeOf_spec]; omega) before middle _ _ model hw first firstCall
      have env1 : middle.env = before.env := by rw [frame1]
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      obtain ⟨⟨verdict2, last⟩, secondCall, h⟩ := bind_eq_ok h
      cases verdict2 with
      | Err error => simp at h
      | Ok restoredSecond =>
        obtain ⟨frame2, inv2, growth2, second', read2, restored2⟩ :=
          children A (by simp only [ConLeche.Expr.lam.sizeOf_spec]; omega) middle last _ _
            (by simpa only [env1] using model.mono growth1)
            (by simpa only [env1] using inv1)
            (by simpa only [env1] using second.mono growth1) secondCall
        have env2 : last.env = before.env := by rw [frame2, env1]
        simp only [env1] at growth2 read2 inv2
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        obtain ⟨⟨result', terms⟩, construction, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have read1' : ExprReads last.t last.env locals restoredFirst first' := by
          simpa only [env1, env2] using read1.mono growth2
        have read2' : ExprReads last.t last.env locals restoredSecond second' := by
          simpa only [env1, env2] using read2
        obtain ⟨growth3, output⟩ := Terms.node_spec (env := last.env) (locals := locals) inv2.terms.nodes
          (.lam read1' read2') construction
        refine ⟨?_, ?_, ?_, ConLeche.Expr.lam first' second', ?_, .lam restored1 restored2⟩
        · rw [frame2, frame1]
        · have inv2' : Terms.StoreInvariant last.t last.env locals := by simpa only [env1, env2] using inv2
          simpa only [env2] using inv2'.node
            (by simpa only [env2] using model.names)
            (.lam read1' read2') construction
        · exact Terms.readingExtends_trans growth1 (Terms.readingExtends_trans
            (by simpa only [env1] using growth2) (by simpa only [env2] using growth3))
        · simpa only [env2] using output
  | @pi f a F A first second =>
    simp only [bind_ok] at h
    obtain ⟨⟨verdict, middle⟩, firstCall, h⟩ := bind_eq_ok h
    cases verdict with
    | Err error => simp at h
    | Ok restoredFirst =>
      obtain ⟨frame1, inv1, growth1, first', read1, restored1⟩ :=
        children F (by simp only [ConLeche.Expr.forallE.sizeOf_spec]; omega) before middle _ _ model hw first firstCall
      have env1 : middle.env = before.env := by rw [frame1]
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      obtain ⟨⟨verdict2, last⟩, secondCall, h⟩ := bind_eq_ok h
      cases verdict2 with
      | Err error => simp at h
      | Ok restoredSecond =>
        obtain ⟨frame2, inv2, growth2, second', read2, restored2⟩ :=
          children A (by simp only [ConLeche.Expr.forallE.sizeOf_spec]; omega) middle last _ _
            (by simpa only [env1] using model.mono growth1)
            (by simpa only [env1] using inv1)
            (by simpa only [env1] using second.mono growth1) secondCall
        have env2 : last.env = before.env := by rw [frame2, env1]
        simp only [env1] at growth2 read2 inv2
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        obtain ⟨⟨result', terms⟩, construction, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have read1' : ExprReads last.t last.env locals restoredFirst first' := by
          simpa only [env1, env2] using read1.mono growth2
        have read2' : ExprReads last.t last.env locals restoredSecond second' := by
          simpa only [env1, env2] using read2
        obtain ⟨growth3, output⟩ := Terms.node_spec (env := last.env) (locals := locals) inv2.terms.nodes
          (.pi read1' read2') construction
        refine ⟨?_, ?_, ?_, ConLeche.Expr.forallE first' second', ?_, .pi restored1 restored2⟩
        · rw [frame2, frame1]
        · have inv2' : Terms.StoreInvariant last.t last.env locals := by simpa only [env1, env2] using inv2
          simpa only [env2] using inv2'.node
            (by simpa only [env2] using model.names)
            (.pi read1' read2') construction
        · exact Terms.readingExtends_trans growth1 (Terms.readingExtends_trans
            (by simpa only [env1] using growth2) (by simpa only [env2] using growth3))
        · simpa only [env2] using output
  | @letE a v b A V B first second third =>
    simp only [bind_ok] at h
    obtain ⟨⟨verdict1, one⟩, call1, h⟩ := bind_eq_ok h
    cases verdict1 with
    | Err error => simp at h
    | Ok r1 =>
      obtain ⟨frame1, inv1, growth1, A', read1, restored1⟩ :=
        children A (by simp only [ConLeche.Expr.letE.sizeOf_spec]; omega) before one _ _ model hw first call1
      have env1 : one.env = before.env := by rw [frame1]
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      obtain ⟨⟨verdict2, two⟩, call2, h⟩ := bind_eq_ok h
      cases verdict2 with
      | Err error => simp at h
      | Ok r2 =>
        obtain ⟨frame2, inv2, growth2, V', read2, restored2⟩ :=
          children V (by simp only [ConLeche.Expr.letE.sizeOf_spec]; omega) one two _ _
            (by simpa only [env1] using model.mono growth1)
            (by simpa only [env1] using inv1)
            (by simpa only [env1] using second.mono growth1) call2
        have env2 : two.env = before.env := by rw [frame2, env1]
        simp only [env1] at growth2 read2 inv2
        have growth12 := Terms.readingExtends_trans growth1 growth2
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        obtain ⟨⟨verdict3, three⟩, call3, h⟩ := bind_eq_ok h
        cases verdict3 with
        | Err error => simp at h
        | Ok r3 =>
          obtain ⟨frame3, inv3, growth3, B', read3, restored3⟩ :=
            children B (by simp only [ConLeche.Expr.letE.sizeOf_spec]; omega) two three _ _
              (by simpa only [env2] using model.mono growth12)
              (by simpa only [env2] using inv2)
              (by simpa only [env2] using third.mono growth12) call3
          have env3 : three.env = before.env := by rw [frame3, env2]
          simp only [env2] at growth3 read3 inv3
          dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
          obtain ⟨⟨result', terms⟩, construction, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          have outputNode : Terms.NodeReads three.t three.env locals (.Let r1 r2 r3) (.letE A' V' B') := by
            rw [env3]
            exact .letE (read1.mono (Terms.readingExtends_trans growth2 growth3)) (read2.mono growth3) read3
          have inv3' : Terms.StoreInvariant three.t three.env locals := by simpa only [env3] using inv3
          obtain ⟨growth4, output⟩ := Terms.node_spec inv3'.terms.nodes outputNode construction
          refine ⟨?_, ?_, ?_, _, ?_, .letE restored1 restored2 restored3⟩
          · rw [frame3, frame2, frame1]
          · simpa only [env3] using inv3'.node (by simpa only [env3] using model.names) outputNode construction
          · exact Terms.readingExtends_trans growth12 (Terms.readingExtends_trans growth3
              (by simpa only [env3] using growth4))
          · simpa only [env3] using output
  | @proj n i a nm A hn first =>
    simp only [bind_ok] at h
    obtain ⟨⟨verdict, middle⟩, call, h⟩ := bind_eq_ok h
    cases verdict with
    | Err error => simp at h
    | Ok r =>
      obtain ⟨frame, invariant, growth, A', read, restored⟩ :=
        children A (by simp only [ConLeche.Expr.proj.sizeOf_spec]; omega) before middle _ _ model hw first call
      have environment : middle.env = before.env := by rw [frame]
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      obtain ⟨⟨result', terms⟩, construction, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have outputNode : Terms.NodeReads middle.t middle.env locals (.Proj n i r)
          (.proj (ConLeche.Name.ofLeanName nm) i.val A') := by
        rw [environment]
        exact .proj (hn.mono growth.names) read
      have invariant' : Terms.StoreInvariant middle.t middle.env locals := by simpa only [environment] using invariant
      obtain ⟨growth', output⟩ := Terms.node_spec invariant'.terms.nodes outputNode construction
      refine ⟨?_, ?_, ?_, _, ?_, .proj restored⟩
      · rw [frame]
      · simpa only [environment] using invariant'.node
          (by simpa only [environment] using model.names) outputNode construction
      · exact Terms.readingExtends_trans growth (by simpa only [environment] using growth')
      · simpa only [environment] using output
  | bound | free | sort | const | nat | str =>
    simp only [bind_ok] at h
    obtain ⟨⟨result', terms⟩, construction, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have nodeReading := Terms.exprReads_node input
    obtain ⟨_, nodeEntry, nodeShape⟩ := nodeReading
    have nodeEqual := Option.some.inj (nodeEntry.symm.trans entry)
    cases nodeEqual
    have output := Terms.node_spec hw.terms.nodes nodeShape construction
    refine ⟨rfl, hw.node model.names nodeShape construction, output.1, _, output.2, ?_⟩
    first | exact .bvar | exact .fvar | exact .sort | exact .const ordinary | exact .lit

end Kernel.Proof.Inductive
