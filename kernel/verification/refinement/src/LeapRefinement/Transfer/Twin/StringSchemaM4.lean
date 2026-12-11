module

public import LeapRefinement.Transfer.Twin.NbeStringSchema
public import LeapRefinement.Transfer.Twin.ParseInstallM4
public import LeapRefinement.Terms.Store

/-! Source replay for the string schema checks and declaration literal dependencies. -/

@[expose] public section

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors

private abbrev SchemaTestSrc {α : Type} (o : Option InputId) (src : α → Result Bool)
    (test : α → Body pureSignature Bool) :=
  ∀ x {q rest : Cursor pureSignature} {out : Bool},
    AllReplies (LegalReply pureSessionProgram.closures o) q →
    (test x).eval (test x).entry q = ok (out, rest) →
    src x = ok out

private noncomputable def readSchemaNode (t : term.Terms) (e : U32)
    (test : scope_backend.NodeView → Body pureSignature Bool) : Body pureSignature Bool :=
  (Body.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref t)).bind fun store =>
    (Twin.Body.Kernel.scope_backend.Storage.view_node store e).bind test

private theorem read_schema_node_src {t : term.Terms} {e : U32}
    {src : scope_backend.NodeView → Result Bool} {test : scope_backend.NodeView → Body pureSignature Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (wf : TermStoreWF t.scope) (testSrc : SchemaTestSrc o src test)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (readSchemaNode t e test).eval (readSchemaNode t e test).entry q = ok (out, rest)) :
    (do let s ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref t
        let v ← s.view_node e
        src v) = ok out := by
  unfold readSchemaNode at run
  obtain ⟨store, derefRun, run⟩ := body_bind_lift_ok run
  have storeEq : store = t.scope := (Result.ok_injective derefRun).symm
  subst store
  obtain ⟨node, mid, inspect, run⟩ := body_bind_ok run
  rw [derefRun, bind_ok, scope_backend.Storage.view_node_src wf.packed wf.extra legal inspect, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ inspect
  exact testSrc node (allReplies_suffix (pre ▸ legal)) run

private noncomputable def schemaBoth (lhs rhs : Body pureSignature Bool) : Body pureSignature Bool :=
  lhs.bind fun checked =>
    if checked = true then
      rhs.bind fun checked => Body.lift (if checked = true then ok true else ok false)
    else Body.lift (ok false)

private theorem schema_both_src {lhs rhs : Body pureSignature Bool}
    {srcL srcR : Result Bool} {o : Option InputId}
    {q rest : Cursor pureSignature} {out : Bool}
    (left : ∀ {q rest : Cursor pureSignature} {out : Bool},
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      lhs.eval lhs.entry q = ok (out, rest) → srcL = ok out)
    (right : ∀ {q rest : Cursor pureSignature} {out : Bool},
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      rhs.eval rhs.entry q = ok (out, rest) → srcR = ok out)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (schemaBoth lhs rhs).eval (schemaBoth lhs rhs).entry q = ok (out, rest)) :
    (do let a ← srcL
        if a = true then
          let b ← srcR
          if b = true then ok true else ok false
        else ok false) = ok out := by
  unfold schemaBoth at run
  obtain ⟨checked, mid, first, run⟩ := body_bind_ok run
  rw [left legal first, bind_ok]
  by_cases yes : checked = true
  · rw [ite_eq_left yes]
    replace run := (body_dite_pos yes).symm.trans run
    obtain ⟨_, pre⟩ := body_prefix _ _ first
    obtain ⟨_, _, second, run⟩ := body_bind_ok run
    rw [right (allReplies_suffix (pre ▸ legal)) second, bind_ok]
    exact (body_lift_ok run).1
  · rw [ite_eq_right yes]
    exact (body_lift_ok ((body_dite_neg yes).symm.trans run)).1

private noncomputable def schemaPiBody (t : term.Terms) (e : U32)
    (domain body : U32 → Body pureSignature Bool) :=
  readSchemaNode t e fun
    | .Pi d b => schemaBoth (domain d) (body b)
    | _ => Body.lift (ok false)

private theorem schema_pi_src {T U : Type}
    {D : core.ops.function.FnOnce T U32 Bool} {B : core.ops.function.FnOnce U U32 Bool}
    {t : term.Terms} {e : U32} {d : T} {b : U}
    {domain body : U32 → Body pureSignature Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (wf : TermStoreWF t.scope)
    (domainSrc : SchemaTestSrc o (D.call_once d) domain)
    (bodySrc : SchemaTestSrc o (B.call_once b) body)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (schemaPiBody t e domain body).eval (schemaPiBody t e domain body).entry q = ok (out, rest)) :
    nbe.string_schema.Syntax.pi D B t e d b = ok out := by
  rw [nbe.string_schema.Syntax.pi.eq_def]
  apply read_schema_node_src wf _ legal run
  intro node q rest out legal run
  cases node <;> try exact (body_lift_ok run).1
  case Pi d b => exact schema_both_src (domainSrc d) (bodySrc b) legal run

private noncomputable def schemaAppBody (t : term.Terms) (e : U32)
    (head arg : U32 → Body pureSignature Bool) :=
  readSchemaNode t e fun
    | .App f a => schemaBoth (head f) (arg a)
    | _ => Body.lift (ok false)

private theorem schema_app_src {T U : Type}
    {F : core.ops.function.FnOnce T U32 Bool} {A : core.ops.function.FnOnce U U32 Bool}
    {t : term.Terms} {e : U32} {f : T} {a : U}
    {head arg : U32 → Body pureSignature Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (wf : TermStoreWF t.scope)
    (headSrc : SchemaTestSrc o (F.call_once f) head)
    (argSrc : SchemaTestSrc o (A.call_once a) arg)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (schemaAppBody t e head arg).eval (schemaAppBody t e head arg).entry q = ok (out, rest)) :
    nbe.string_schema.Syntax.app F A t e f a = ok out := by
  rw [nbe.string_schema.Syntax.app.eq_def]
  apply read_schema_node_src wf _ legal run
  intro node q rest out legal run
  cases node <;> try exact (body_lift_ok run).1
  case App f a => exact schema_both_src (headSrc f) (argSrc a) legal run

private noncomputable def schemaSortBody (t : term.Terms) (e : U32)
    (test : U32 → Body pureSignature Bool) :=
  readSchemaNode t e fun
    | .Sort level => (test level).bind fun checked =>
        Body.lift (if checked = true then ok true else ok false)
    | _ => Body.lift (ok false)

private theorem schema_sort_src {T : Type} {F : core.ops.function.FnOnce T U32 Bool}
    {t : term.Terms} {e : U32} {f : T} {test : U32 → Body pureSignature Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (wf : TermStoreWF t.scope) (testSrc : SchemaTestSrc o (F.call_once f) test)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (schemaSortBody t e test).eval (schemaSortBody t e test).entry q = ok (out, rest)) :
    nbe.string_schema.Syntax.sort F t e f = ok out := by
  rw [nbe.string_schema.Syntax.sort.eq_def]
  apply read_schema_node_src wf _ legal run
  intro node q rest out legal run
  cases node <;> try exact (body_lift_ok run).1
  case «Sort» level =>
    obtain ⟨_, _, testRun, run⟩ := body_bind_ok run
    dsimp only
    rw [testSrc level legal testRun, bind_ok]
    exact (body_lift_ok run).1


private noncomputable def readSchemaLevel (t : term.Terms) (l : U32)
    (test : level_ast.Univ → Body pureSignature Bool) : Body pureSignature Bool :=
  (Body.lift (lift (UScalar.cast .Usize l))).bind fun i =>
    (Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i432752367.LeapRefinement.Host.Twin.Bodies.L000_4
      t.u.levels i).bind test

private theorem read_schema_level_src {t : term.Terms} {l : U32}
    {src : level_ast.Univ → Result Bool} {test : level_ast.Univ → Body pureSignature Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (wf : ArenaWF t.u.levels) (testSrc : SchemaTestSrc o src test)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (readSchemaLevel t l test).eval (readSchemaLevel t l test).entry q = ok (out, rest)) :
    (do let i ← lift (UScalar.cast .Usize l)
        let node ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          level_ast.Univ.Insts.Leap_kernelStoragePageRecord t.u.levels i
        src node) = ok out := by
  unfold readSchemaLevel at run
  obtain ⟨i, castRun, run⟩ := body_bind_lift_ok run
  obtain ⟨node, mid, inspect, run⟩ := body_bind_ok run
  have inspectSource : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      level_ast.Univ.Insts.Leap_kernelStoragePageRecord t.u.levels i = ok node :=
    arena_index_transfer .Univ wf.base legal inspect
  rw [castRun, bind_ok, inspectSource, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ inspect
  exact testSrc node (allReplies_suffix (pre ▸ legal)) run

private noncomputable def schemaSuccBody (t : term.Terms) (e : U32)
    (test : U32 → Body pureSignature Bool) :=
  readSchemaLevel t e fun
    | .Succ level => (test level).bind fun checked =>
        Body.lift (if checked = true then ok true else ok false)
    | _ => Body.lift (ok false)

private theorem schema_succ_src {T : Type} {F : core.ops.function.FnOnce T U32 Bool}
    {t : term.Terms} {e : U32} {f : T} {test : U32 → Body pureSignature Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (wf : ArenaWF t.u.levels) (testSrc : SchemaTestSrc o (F.call_once f) test)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (schemaSuccBody t e test).eval (schemaSuccBody t e test).entry q = ok (out, rest)) :
    nbe.string_schema.Syntax.succ F t e f = ok out := by
  rw [nbe.string_schema.Syntax.succ.eq_def]
  apply read_schema_level_src wf _ legal run
  intro node q rest out legal run
  cases node <;> try exact (body_lift_ok run).1
  case Succ level =>
    obtain ⟨_, _, testRun, run⟩ := body_bind_ok run
    dsimp only
    rw [testSrc level legal testRun, bind_ok]
    exact (body_lift_ok run).1

private noncomputable def schemaConstantBody (t : term.Terms) (e expected : U32)
    (test : Slice U32 → Body pureSignature Bool) :=
  readSchemaNode t e fun
    | .Const n mono =>
        if mono = true then
          if n = expected then
            (Body.lift (lift (Aeneas.Std.Array.empty U32).to_slice)).bind test
          else Body.lift (ok false)
        else
          if n = expected then
            (Body.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref t)).bind fun store =>
              (Twin.Body.Kernel.scope_backend.Storage.const_universe_args store e).bind fun levels =>
                (Body.lift (smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref
                  (ArrayT4.Insts.SmallvecArray U32) levels)).bind test
          else Body.lift (ok false)
    | _ => Body.lift (ok false)

private theorem schema_constant_src {T : Type} {F : core.ops.function.FnOnce T (Slice U32) Bool}
    {t : term.Terms} {e expected : U32} {f : T} {test : Slice U32 → Body pureSignature Bool}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (wf : TermStoreWF t.scope) (testSrc : SchemaTestSrc o (F.call_once f) test)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (schemaConstantBody t e expected test).eval (schemaConstantBody t e expected test).entry q =
      ok (out, rest)) :
    nbe.string_schema.Syntax.constant F t e expected f = ok out := by
  rw [nbe.string_schema.Syntax.constant.eq_def]
  apply read_schema_node_src wf _ legal run
  intro node q rest out legal run
  cases node <;> try exact (body_lift_ok run).1
  case Const n mono =>
    dsimp only at run ⊢
    by_cases hmono : mono = true
    · rw [ite_eq_left hmono]
      replace run := (body_dite_pos hmono).symm.trans run
      by_cases named : n = expected
      · rw [ite_eq_left named]
        replace run := (body_dite_pos named).symm.trans run
        obtain ⟨levels, take, run⟩ := body_bind_lift_ok run
        rw [take, bind_ok]
        exact testSrc levels legal run
      · rw [ite_eq_right named]
        exact (body_lift_ok ((body_dite_neg named).symm.trans run)).1
    rw [ite_eq_right hmono]
    replace run := (body_dite_neg hmono).symm.trans run
    by_cases named : n = expected
    · rw [ite_eq_left named]
      replace run := (body_dite_pos named).symm.trans run
      obtain ⟨store, derefRun, run⟩ := body_bind_lift_ok run
      have storeEq : store = t.scope := (Result.ok_injective derefRun).symm
      subst store
      obtain ⟨levels, mid, argsRun, run⟩ := body_bind_ok run
      rw [derefRun, bind_ok, scope_backend.Storage.const_universe_args_src
        wf.packed wf.level_args legal argsRun, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ argsRun
      obtain ⟨levels, sliceRun, run⟩ := body_bind_lift_ok run
      rw [sliceRun, bind_ok]
      exact testSrc levels (allReplies_suffix (pre ▸ legal)) run
    · rw [ite_eq_right named]
      exact (body_lift_ok ((body_dite_neg named).symm.trans run)).1


private noncomputable def schemaConstantLiftBody (t : term.Terms) (e expected : U32)
    (test : Slice U32 → Result Bool) :=
  readSchemaNode t e fun
    | .Const n mono =>
        if mono = true then
          Body.lift (if n = expected then do
            let levels ← lift (Aeneas.Std.Array.empty U32).to_slice
            test levels
          else ok false)
        else
          if n = expected then
            (Body.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref t)).bind fun store =>
              (Twin.Body.Kernel.scope_backend.Storage.const_universe_args store e).bind fun levels =>
                Body.lift (do
                  let args ← smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref
                    (ArrayT4.Insts.SmallvecArray U32) levels
                  test args)
          else Body.lift (ok false)
    | _ => Body.lift (ok false)

private theorem schema_constant_lift_src {T : Type} {F : core.ops.function.FnOnce T (Slice U32) Bool}
    {t : term.Terms} {e expected : U32} {f : T}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (wf : TermStoreWF t.scope) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (schemaConstantLiftBody t e expected (F.call_once f)).eval
      (schemaConstantLiftBody t e expected (F.call_once f)).entry q = ok (out, rest)) :
    nbe.string_schema.Syntax.constant F t e expected f = ok out := by
  rw [nbe.string_schema.Syntax.constant.eq_def]
  apply read_schema_node_src wf _ legal run
  intro node q rest out legal run
  cases node <;> try exact (body_lift_ok run).1
  case Const n mono =>
    dsimp only at run ⊢
    by_cases hmono : mono = true
    · rw [ite_eq_left hmono]
      exact (body_lift_ok ((body_dite_pos hmono).symm.trans run)).1
    rw [ite_eq_right hmono]
    replace run := (body_dite_neg hmono).symm.trans run
    by_cases named : n = expected
    · rw [ite_eq_left named]
      replace run := (body_dite_pos named).symm.trans run
      obtain ⟨store, derefRun, run⟩ := body_bind_lift_ok run
      have storeEq : store = t.scope := (Result.ok_injective derefRun).symm
      subst store
      obtain ⟨levels, mid, argsRun, run⟩ := body_bind_ok run
      rw [derefRun, bind_ok, scope_backend.Storage.const_universe_args_src
        wf.packed wf.level_args legal argsRun, bind_ok]
      exact (body_lift_ok run).1
    · rw [ite_eq_right named]
      exact (body_lift_ok ((body_dite_neg named).symm.trans run)).1

private theorem schema_type_one_src {t : term.Terms} {d : env.Decl} {o : Option InputId}
    {q rest : Cursor pureSignature} {out : Bool}
    (terms : TermStoreWF t.scope) (levels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.Insts.CoreOpsFunctionFnTupleShared3DeclBool.call
      ((), t) d).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.Insts.CoreOpsFunctionFnTupleShared3DeclBool.call
        ((), t) d).entry q = ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_2.Insts.CoreOpsFunctionFnTupleShared3DeclBool.call ((), t) d =
      ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.Insts.CoreOpsFunctionFnTupleShared3DeclBool.call.eq_body] at run
  erw [nbe.string_schema.matches_schema.closure_2.Insts.CoreOpsFunctionFnTupleShared3DeclBool.call.eq_def]
  dsimp only at run ⊢
  obtain ⟨mono, monoRun, run⟩ := body_bind_lift_ok run
  change (do
    let mono ← nbe.string_schema.matches_schema.closure_1.Insts.CoreOpsFunctionFnTupleShared0DeclBool.call () d
    if mono = true then
      nbe.string_schema.Syntax.sort
        nbe.string_schema.matches_schema.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool t d.ty t
    else ok false) = ok out
  rw [monoRun, bind_ok]
  by_cases yes : mono = true
  · rw [ite_eq_left yes]
    replace run := (body_dite_pos yes).symm.trans run
    let test := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once t
    have bodyEq :
        Twin.Body.Kernel.nbe.string_schema.Syntax.sort.i1476685398.LeapRefinement.Host.Twin.Bodies.L003_4 t d.ty t =
          schemaSortBody t d.ty test := by
      rw [Twin.Body.Kernel.nbe.string_schema.Syntax.sort.i1476685398.LeapRefinement.Host.Twin.Bodies.L003_4.eq_body]
      unfold schemaSortBody readSchemaNode
      congr 1
      funext store
      congr 1
      funext node
      cases node <;> rfl
    rw [bodyEq] at run
    refine schema_sort_src terms ?_ legal run
    intro level q rest out legal run
    change nbe.string_schema.matches_schema.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      t level = ok out
    erw [nbe.string_schema.matches_schema.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
    dsimp only [test] at run
    erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
    let finalTest := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once t
    have bodyEq :
        Twin.Body.Kernel.nbe.string_schema.Syntax.succ.i563536511.LeapRefinement.Host.Twin.Bodies.L002_3 t level t =
          schemaSuccBody t level finalTest := by
      rw [Twin.Body.Kernel.nbe.string_schema.Syntax.succ.i563536511.LeapRefinement.Host.Twin.Bodies.L002_3.eq_body]
      unfold schemaSuccBody readSchemaLevel
      congr 1
      funext i
      congr 1
      funext node
      cases node <;> rfl
    erw [bodyEq] at run
    refine schema_succ_src levels ?_ legal run
    intro prev q rest out legal run
    change nbe.string_schema.matches_schema.closure_2.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      t prev = ok out
    erw [nbe.string_schema.matches_schema.closure_2.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
    dsimp only [finalTest] at run
    erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
    exact nbe.string_schema.Syntax.zero_src levels legal run
  · rw [ite_eq_right yes]
    exact (body_lift_ok ((body_dite_neg yes).symm.trans run)).1


set_option hygiene false in
local macro "schema_body " equation:ident lhs:term:max " to " rhs:term : tactic => `(tactic| (
  have bodyEq : $lhs = $rhs := by
    erw [($equation)]
    simp only [schemaSortBody, schemaSuccBody, schemaConstantBody, schemaConstantLiftBody, schemaAppBody, schemaPiBody,
      readSchemaNode, readSchemaLevel, schemaBoth]
    congr 1
    funext read
    congr 1
    funext cell
    cases cell <;> rfl
  erw [bodyEq] at run
))

private theorem schema_domain_src {t : term.Terms} {e u : U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (terms : TermStoreWF t.scope) (levels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_5.Insts.CoreOpsFunctionFnPairU32U32Bool.call
      (t, t) (e, u)).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_5.Insts.CoreOpsFunctionFnPairU32U32Bool.call
        (t, t) (e, u)).entry q = ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_5.Insts.CoreOpsFunctionFnPairU32U32Bool.call (t, t) (e, u) =
      ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_5.Insts.CoreOpsFunctionFnPairU32U32Bool.call.eq_body] at run
  erw [nbe.string_schema.matches_schema.closure_5.Insts.CoreOpsFunctionFnPairU32U32Bool.call.eq_def]
  let test := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_5.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, t, u)
  schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.sort.i679828954.LeapRefinement.Host.Twin.Bodies.L003_4.eq_body
    (Twin.Body.Kernel.nbe.string_schema.Syntax.sort.i679828954.LeapRefinement.Host.Twin.Bodies.L003_4 t e (t, t, u))
    to schemaSortBody t e test
  refine schema_sort_src terms ?_ legal run
  intro l q rest out legal run
  change nbe.string_schema.matches_schema.closure_5.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
    (t, t, u) l = ok out
  erw [nbe.string_schema.matches_schema.closure_5.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
  dsimp only [test] at run
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_5.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
  let finalTest := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, u)
  schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.succ.i1878900115.LeapRefinement.Host.Twin.Bodies.L001_3.eq_body
    (Twin.Body.Kernel.nbe.string_schema.Syntax.succ.i1878900115.LeapRefinement.Host.Twin.Bodies.L001_3 t l (t, u))
    to schemaSuccBody t l finalTest
  refine schema_succ_src levels ?_ legal run
  intro l q rest out legal run
  change nbe.string_schema.matches_schema.closure_5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
    (t, u) l = ok out
  erw [nbe.string_schema.matches_schema.closure_5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
  dsimp only [finalTest] at run
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
  let isParam := fun cell : level_ast.Univ => match cell with
    | .Param p => if p = u then ok true else ok false
    | _ => ok false
  change (readSchemaLevel t l (fun cell => Body.lift (isParam cell))).eval _ q = ok (out, rest) at run
  exact read_schema_level_src levels (fun _ _ _ _ _ check => (body_lift_ok check).1) legal run


private theorem schema_list_type_src {t : term.Terms} {listDecl : env.Decl} {e u i : U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (terms : TermStoreWF t.scope) (levels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.Insts.CoreOpsFunctionFnTupleU32U32U32Bool.call
      (t, listDecl, t) (e, u, i)).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.Insts.CoreOpsFunctionFnTupleU32U32U32Bool.call
        (t, listDecl, t) (e, u, i)).entry q = ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_3.Insts.CoreOpsFunctionFnTupleU32U32U32Bool.call
      (t, listDecl, t) (e, u, i) = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.Insts.CoreOpsFunctionFnTupleU32U32U32Bool.call.eq_body] at run
  erw [nbe.string_schema.matches_schema.closure_3.Insts.CoreOpsFunctionFnTupleU32U32U32Bool.call.eq_def]
  let headTest := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
    (t, listDecl, t, u)
  let argTest := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
    (t, i)
  schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.app.i3293640455.LeapRefinement.Host.Twin.Bodies.L005_2.eq_body
    (Twin.Body.Kernel.nbe.string_schema.Syntax.app.i3293640455.LeapRefinement.Host.Twin.Bodies.L005_2
      t e (t, listDecl, t, u) (t, i))
    to schemaAppBody t e headTest argTest
  refine schema_app_src terms ?_ ?_ legal run
  · intro f q rest out legal run
    change nbe.string_schema.matches_schema.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      (t, listDecl, t, u) f = ok out
    erw [nbe.string_schema.matches_schema.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
    dsimp only [headTest] at run
    erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
    let levelTest := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once
      (t, u)
    schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i642112657.LeapRefinement.Host.Twin.Bodies.L004_4.eq_body
      (Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i642112657.LeapRefinement.Host.Twin.Bodies.L004_4
        t f listDecl.name (t, u))
      to schemaConstantBody t f listDecl.name levelTest
    refine schema_constant_src terms ?_ legal run
    intro args q rest out legal run
    change nbe.string_schema.matches_schema.closure_3.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once
      (t, u) args = ok out
    erw [nbe.string_schema.matches_schema.closure_3.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once.eq_def]
    dsimp only [levelTest] at run
    erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once.eq_body] at run
    let isParam := fun cell : level_ast.Univ => match cell with
      | .Param p => if p = u then ok true else ok false
      | _ => ok false
    change (if args.len = 1#usize then do
          let level ← args.index_usize 0#usize
          let idx ← lift (UScalar.cast .Usize level)
          let cell ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
            level_ast.Univ.Insts.Leap_kernelStoragePageRecord t.u.levels idx
          isParam cell
        else ok false) = ok out
    by_cases single : args.len = 1#usize
    · rw [ite_eq_left single]
      replace run := (body_dite_pos single).symm.trans run
      obtain ⟨level, get, run⟩ := body_bind_lift_ok run
      rw [get, bind_ok]
      change (readSchemaLevel t level (fun cell => Body.lift (isParam cell))).eval _ q = ok (out, rest) at run
      exact read_schema_level_src levels (fun _ _ _ _ _ check => (body_lift_ok check).1) legal run
    · rw [ite_eq_right single]
      exact (body_lift_ok ((body_dite_neg single).symm.trans run)).1
  · intro a q rest out legal run
    change nbe.string_schema.matches_schema.closure_3.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      (t, i) a = ok out
    erw [nbe.string_schema.matches_schema.closure_3.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
    dsimp only [argTest] at run
    erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
    exact nbe.string_schema.Syntax.bound_src terms.packed terms.extra legal run

private theorem schema_list_src {t : term.Terms} {d : env.Decl} {u : U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (terms : TermStoreWF t.scope) (levels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, d, t, t) u).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, d, t, t) u).entry q = ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, d, t, t) u = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
  erw [nbe.string_schema.matches_schema.closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
  let domain := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((t, t), u)
  let body := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((t, t), u)
  schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i261694505.LeapRefinement.Host.Twin.Bodies.L005_2.eq_body
    (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i261694505.LeapRefinement.Host.Twin.Bodies.L005_2 t d.ty ((t, t), u) ((t, t), u))
    to schemaPiBody t d.ty domain body
  refine schema_pi_src terms ?_ ?_ legal run
  · intro e q rest out legal run
    dsimp only [domain] at run
    change nbe.string_schema.matches_schema.closure_10.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((t, t), u) e = ok out
    erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
    erw [nbe.string_schema.matches_schema.closure_10.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
    exact schema_domain_src terms levels legal run
  · intro e q rest out legal run
    dsimp only [body] at run
    change nbe.string_schema.matches_schema.closure_10.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((t, t), u) e = ok out
    erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
    erw [nbe.string_schema.matches_schema.closure_10.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
    exact schema_domain_src terms levels legal run

private theorem schema_nil_src {t : term.Terms} {d listDecl : env.Decl} {u : U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (terms : TermStoreWF t.scope) (levels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, d, (t, t), t, listDecl, t) u).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, d, (t, t), t, listDecl, t) u).entry q = ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, d, (t, t), t, listDecl, t) u = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
  erw [nbe.string_schema.matches_schema.closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
  let domain := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((t, t), u)
  let body := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((t, listDecl, t), u)
  schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1687637030.LeapRefinement.Host.Twin.Bodies.L007_1.eq_body
    (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1687637030.LeapRefinement.Host.Twin.Bodies.L007_1 t d.ty ((t, t), u) ((t, listDecl, t), u))
    to schemaPiBody t d.ty domain body
  refine schema_pi_src terms ?_ ?_ legal run
  · intro e q rest out legal run
    dsimp only [domain] at run
    change nbe.string_schema.matches_schema.closure_11.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((t, t), u) e = ok out
    erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
    erw [nbe.string_schema.matches_schema.closure_11.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
    exact schema_domain_src terms levels legal run
  · intro e q rest out legal run
    dsimp only [body] at run
    change nbe.string_schema.matches_schema.closure_11.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((t, listDecl, t), u) e = ok out
    erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
    erw [nbe.string_schema.matches_schema.closure_11.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
    exact schema_list_type_src terms levels legal run

private theorem schema_cons_src {t : term.Terms} {d listDecl : env.Decl} {u : U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (terms : TermStoreWF t.scope) (levels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, d, (t, t), t, listDecl, t) u).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, d, (t, t), t, listDecl, t) u).entry q = ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, d, (t, t), t, listDecl, t) u = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
  erw [nbe.string_schema.matches_schema.closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
  let domain := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((t, t), u)
  let body := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, (t, listDecl, t), u)
  schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i371800572.LeapRefinement.Host.Twin.Bodies.L009_0.eq_body
    (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i371800572.LeapRefinement.Host.Twin.Bodies.L009_0 t d.ty ((t, t), u) (t, (t, listDecl, t), u))
    to schemaPiBody t d.ty domain body
  refine schema_pi_src terms ?_ ?_ legal run
  · intro e q rest out legal run
    dsimp only [domain] at run
    change nbe.string_schema.matches_schema.closure_12.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((t, t), u) e = ok out
    erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
    erw [nbe.string_schema.matches_schema.closure_12.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
    exact schema_domain_src terms levels legal run
  · intro e q rest out legal run
    dsimp only [body] at run
    change nbe.string_schema.matches_schema.closure_12.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, (t, listDecl, t), u) e = ok out
    erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
    erw [nbe.string_schema.matches_schema.closure_12.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
    let domain := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once t
    let body := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, (t, listDecl, t), u)
    schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i67654926.LeapRefinement.Host.Twin.Bodies.L008_1.eq_body
      (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i67654926.LeapRefinement.Host.Twin.Bodies.L008_1 t e t (t, (t, listDecl, t), u))
      to schemaPiBody t e domain body
    refine schema_pi_src terms ?_ ?_ legal run
    · intro e q rest out legal run
      dsimp only [domain] at run
      change nbe.string_schema.matches_schema.closure_12.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once t e = ok out
      erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
      erw [nbe.string_schema.matches_schema.closure_12.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
      exact nbe.string_schema.Syntax.bound_src terms.packed terms.extra legal run
    · intro e q rest out legal run
      dsimp only [body] at run
      change nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, (t, listDecl, t), u) e = ok out
      erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
      erw [nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
      let domain := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((t, listDecl, t), u)
      let body := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((t, listDecl, t), u)
      schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1704754456.LeapRefinement.Host.Twin.Bodies.L007_2.eq_body
        (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1704754456.LeapRefinement.Host.Twin.Bodies.L007_2 t e ((t, listDecl, t), u) ((t, listDecl, t), u))
        to schemaPiBody t e domain body
      refine schema_pi_src terms ?_ ?_ legal run
      · intro e q rest out legal run
        dsimp only [domain] at run
        change nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((t, listDecl, t), u) e = ok out
        erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
        erw [nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
        exact schema_list_type_src terms levels legal run
      · intro e q rest out legal run
        dsimp only [body] at run
        change nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((t, listDecl, t), u) e = ok out
        erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
        erw [nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
        exact schema_list_type_src terms levels legal run

private theorem schema_of_nat_src {t : term.Terms} {d natDecl charDecl : env.Decl}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (terms : TermStoreWF t.scope)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1499751440.LeapRefinement.Host.Twin.Bodies.L010_0 t d.ty (t, natDecl) (t, charDecl)).eval
      (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1499751440.LeapRefinement.Host.Twin.Bodies.L010_0 t d.ty (t, natDecl) (t, charDecl)).entry q = ok (out, rest)) :
    nbe.string_schema.Syntax.pi
      nbe.string_schema.matches_schema.closure_8.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      nbe.string_schema.matches_schema.closure_9.Insts.CoreOpsFunctionFnOnceTupleU32Bool t d.ty (t, natDecl) (t, charDecl) = ok out := by
  let domain := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_8.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, natDecl)
  let body := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_9.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, charDecl)
  schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1499751440.LeapRefinement.Host.Twin.Bodies.L010_0.eq_body
    (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1499751440.LeapRefinement.Host.Twin.Bodies.L010_0 t d.ty (t, natDecl) (t, charDecl))
    to schemaPiBody t d.ty domain body
  refine schema_pi_src terms ?_ ?_ legal run
  · intro e q rest out legal run
    dsimp only [domain] at run
    change nbe.string_schema.matches_schema.closure_8.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, natDecl) e = ok out
    erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_8.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
    erw [nbe.string_schema.matches_schema.closure_8.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
    let levelTest := nbe.string_schema.matches_schema.closure_8.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU32Bool.call_once ()
    schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i1685335279.LeapRefinement.Host.Twin.Bodies.L004_4.eq_body
      (Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i1685335279.LeapRefinement.Host.Twin.Bodies.L004_4 t e natDecl.name ())
      to schemaConstantLiftBody t e natDecl.name levelTest
    exact schema_constant_lift_src terms legal run
  · intro e q rest out legal run
    dsimp only [body] at run
    change nbe.string_schema.matches_schema.closure_9.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, charDecl) e = ok out
    erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_9.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
    erw [nbe.string_schema.matches_schema.closure_9.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
    let levelTest := nbe.string_schema.matches_schema.closure_9.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU32Bool.call_once ()
    schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i1325717566.LeapRefinement.Host.Twin.Bodies.L004_4.eq_body
      (Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i1325717566.LeapRefinement.Host.Twin.Bodies.L004_4 t e charDecl.name ())
      to schemaConstantLiftBody t e charDecl.name levelTest
    exact schema_constant_lift_src terms legal run

private theorem schema_of_list_src {t : term.Terms} {d listDecl charDecl stringDecl : env.Decl}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (terms : TermStoreWF t.scope) (levels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1991755084.LeapRefinement.Host.Twin.Bodies.L010_0 t d.ty (t, listDecl, charDecl) (t, stringDecl)).eval
      (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1991755084.LeapRefinement.Host.Twin.Bodies.L010_0 t d.ty (t, listDecl, charDecl) (t, stringDecl)).entry q = ok (out, rest)) :
    nbe.string_schema.Syntax.pi
      nbe.string_schema.matches_schema.closure_6.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      nbe.string_schema.matches_schema.closure_7.Insts.CoreOpsFunctionFnOnceTupleU32Bool t d.ty (t, listDecl, charDecl) (t, stringDecl) = ok out := by
  let domain := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, listDecl, charDecl)
  let body := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_7.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, stringDecl)
  schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1991755084.LeapRefinement.Host.Twin.Bodies.L010_0.eq_body
    (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1991755084.LeapRefinement.Host.Twin.Bodies.L010_0 t d.ty (t, listDecl, charDecl) (t, stringDecl))
    to schemaPiBody t d.ty domain body
  refine schema_pi_src terms ?_ ?_ legal run
  · intro e q rest out legal run
    dsimp only [domain] at run
    change nbe.string_schema.matches_schema.closure_6.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, listDecl, charDecl) e = ok out
    erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
    erw [nbe.string_schema.matches_schema.closure_6.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
    let headTest := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, listDecl)
    let argTest := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, charDecl)
    schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.app.i2295505036.LeapRefinement.Host.Twin.Bodies.L005_2.eq_body
      (Twin.Body.Kernel.nbe.string_schema.Syntax.app.i2295505036.LeapRefinement.Host.Twin.Bodies.L005_2 t e (t, listDecl) (t, charDecl))
      to schemaAppBody t e headTest argTest
    refine schema_app_src terms ?_ ?_ legal run
    · intro e q rest out legal run
      dsimp only [headTest] at run
      change nbe.string_schema.matches_schema.closure_6.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, listDecl) e = ok out
      erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
      erw [nbe.string_schema.matches_schema.closure_6.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
      let levelTest := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once t
      schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i1421581570.LeapRefinement.Host.Twin.Bodies.L004_4.eq_body
        (Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i1421581570.LeapRefinement.Host.Twin.Bodies.L004_4 t e listDecl.name t)
        to schemaConstantBody t e listDecl.name levelTest
      refine schema_constant_src terms ?_ legal run
      intro args q rest out legal run
      dsimp only [levelTest] at run
      erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once.eq_body] at run
      change nbe.string_schema.matches_schema.closure_6.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once t args = ok out
      erw [nbe.string_schema.matches_schema.closure_6.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once.eq_def]
      by_cases single : args.len = 1#usize
      · rw [ite_eq_left single]
        replace run := (body_dite_pos single).symm.trans run
        obtain ⟨level, get, run⟩ := body_bind_lift_ok run
        rw [get, bind_ok]
        exact nbe.string_schema.Syntax.zero_src levels legal run
      · rw [ite_eq_right single]
        exact (body_lift_ok ((body_dite_neg single).symm.trans run)).1
    · intro e q rest out legal run
      dsimp only [argTest] at run
      change nbe.string_schema.matches_schema.closure_6.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, charDecl) e = ok out
      erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
      erw [nbe.string_schema.matches_schema.closure_6.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
      let levelTest := nbe.string_schema.matches_schema.closure_6.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU32Bool.call_once ()
      schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i1642201277.LeapRefinement.Host.Twin.Bodies.L004_4.eq_body
        (Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i1642201277.LeapRefinement.Host.Twin.Bodies.L004_4 t e charDecl.name ())
        to schemaConstantLiftBody t e charDecl.name levelTest
      exact schema_constant_lift_src terms legal run
  · intro e q rest out legal run
    dsimp only [body] at run
    change nbe.string_schema.matches_schema.closure_7.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, stringDecl) e = ok out
    erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_7.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
    erw [nbe.string_schema.matches_schema.closure_7.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
    let levelTest := nbe.string_schema.matches_schema.closure_7.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU32Bool.call_once ()
    schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i3588453733.LeapRefinement.Host.Twin.Bodies.L004_4.eq_body
      (Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i3588453733.LeapRefinement.Host.Twin.Bodies.L004_4 t e stringDecl.name ())
      to schemaConstantLiftBody t e stringDecl.name levelTest
    exact schema_constant_lift_src terms legal run


set_option hygiene false in
local macro "schema_check " source:term : tactic => `(tactic| (
  obtain ⟨_, mid, check, run⟩ := body_bind_ok run
  have sourceEq := $source legal check
  rw [sourceEq, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ check
  replace legal := allReplies_suffix (pre ▸ legal)
))

set_option hygiene false in
local macro "schema_poly " source:term:max instanceName:ident args:term : tactic => `(tactic| (
  obtain ⟨p, poly, run⟩ := body_bind_lift_ok run
  rw [poly, bind_ok]
  obtain ⟨matched, mid, check, run⟩ := body_bind_ok run
  have sourceEq : core.option.Option.is_some_and $instanceName p $args = ok matched := by
    cases p with
    | none => exact (body_lift_ok check).1
    | some u => exact $source legal check
  rw [sourceEq, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ check
  replace legal := allReplies_suffix (pre ▸ legal)
))

/-- Replay all declaration, universe and term-shape checks for the canonical string schema. -/
theorem nbe.string_schema.matches_schema_src {t : term.Terms}
    {bindings : Array (Option env.Decl) 10#usize} {o : Option InputId}
    {q rest : Cursor pureSignature} {out : Bool}
    (terms : TermStoreWF t.scope) (levels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema t bindings).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema t bindings).entry q = ok (out, rest)) :
    nbe.string_schema.matches_schema t bindings = ok out := by
  rw [Twin.Body.Kernel.nbe.string_schema.matches_schema.eq_body] at run
  rw [nbe.string_schema.matches_schema.eq_def]
  obtain ⟨stringDecl, h, run⟩ := body_bind_lift_ok run
  rw [h, bind_ok]
  obtain ⟨ofList, h, run⟩ := body_bind_lift_ok run
  rw [h, bind_ok]
  obtain ⟨charDecl, h, run⟩ := body_bind_lift_ok run
  rw [h, bind_ok]
  obtain ⟨ofNat, h, run⟩ := body_bind_lift_ok run
  rw [h, bind_ok]
  obtain ⟨listDecl, h, run⟩ := body_bind_lift_ok run
  rw [h, bind_ok]
  obtain ⟨nilDecl, h, run⟩ := body_bind_lift_ok run
  rw [h, bind_ok]
  obtain ⟨consDecl, h, run⟩ := body_bind_lift_ok run
  rw [h, bind_ok]
  obtain ⟨natDecl, h, run⟩ := body_bind_lift_ok run
  rw [h, bind_ok]
  obtain ⟨zeroDecl, h, run⟩ := body_bind_lift_ok run
  rw [h, bind_ok]
  obtain ⟨succDecl, h, run⟩ := body_bind_lift_ok run
  rw [h, bind_ok]
  rcases stringDecl with _ | stringDecl
  · exact (body_lift_ok run).1
  rcases ofList with _ | ofList
  · exact (body_lift_ok run).1
  rcases charDecl with _ | charDecl
  · exact (body_lift_ok run).1
  rcases ofNat with _ | ofNat
  · exact (body_lift_ok run).1
  rcases listDecl with _ | listDecl
  · exact (body_lift_ok run).1
  rcases nilDecl with _ | nilDecl
  · exact (body_lift_ok run).1
  rcases consDecl with _ | consDecl
  · exact (body_lift_ok run).1
  rcases natDecl with _ | natDecl
  · exact (body_lift_ok run).1
  rcases zeroDecl with _ | zeroDecl
  · exact (body_lift_ok run).1
  rcases succDecl with _ | succDecl
  · exact (body_lift_ok run).1
  change (Aeneas.Std.bind (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
    (Array.make 10#usize [stringDecl, ofList, charDecl, ofNat, listDecl,
      nilDecl, consDecl, natDecl, zeroDecl, succDecl] (by rfl))) _) = ok out
  obtain ⟨_, iter, run⟩ := body_bind_lift_ok run
  rw [iter, bind_ok]
  obtain ⟨⟨safe, _⟩, safety, run⟩ := body_bind_lift_ok run
  rw [safety, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  by_cases allSafe : safe = true
  · rw [ite_eq_left allSafe]
    replace run := (body_dite_pos allSafe).symm.trans run
    schema_check (schema_type_one_src terms levels)
    obtain ⟨monoList, mono, run⟩ := body_bind_lift_ok run
    rw [mono, bind_ok]
    let listTest := if monoList = true then
      Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1991755084.LeapRefinement.Host.Twin.Bodies.L010_0
        t ofList.ty (t, listDecl, charDecl) (t, stringDecl)
      else Body.lift (ok false)
    have listCheck : ∀ {q rest : Cursor pureSignature} {result : Bool},
        AllReplies (LegalReply pureSessionProgram.closures o) q →
        listTest.eval listTest.entry q = ok (result, rest) →
        (if monoList = true then
          nbe.string_schema.Syntax.pi
            nbe.string_schema.matches_schema.closure_6.Insts.CoreOpsFunctionFnOnceTupleU32Bool
            nbe.string_schema.matches_schema.closure_7.Insts.CoreOpsFunctionFnOnceTupleU32Bool
            t ofList.ty (t, listDecl, charDecl) (t, stringDecl)
          else ok false) = ok result := by
      intro q rest result legal run
      unfold listTest at run
      by_cases yes : monoList = true
      · rw [ite_eq_left yes]
        exact schema_of_list_src terms levels legal ((body_dite_pos yes).symm.trans run)
      · rw [ite_eq_right yes]
        exact (body_lift_ok ((body_dite_neg yes).symm.trans run)).1
    schema_check listCheck
    schema_check (schema_type_one_src terms levels)
    obtain ⟨monoNat, mono, run⟩ := body_bind_lift_ok run
    rw [mono, bind_ok]
    by_cases mono : monoNat = true
    all_goals
      first
      | rw [ite_eq_left mono]
        replace run := (body_dite_pos mono).symm.trans run
        schema_check (schema_of_nat_src terms)
      | rw [ite_eq_right mono]
        replace run := (body_dite_neg mono).symm.trans run
      schema_poly (schema_list_src terms levels)
        nbe.string_schema.matches_schema.closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool
        (t, listDecl, t, t)
      schema_poly (schema_nil_src terms levels)
        nbe.string_schema.matches_schema.closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool
        (t, nilDecl, (t, t), t, listDecl, t)
      schema_poly (schema_cons_src terms levels)
        nbe.string_schema.matches_schema.closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool
        (t, consDecl, (t, t), t, listDecl, t)
      exact (body_lift_ok run).1
  · rw [ite_eq_right allSafe]
    exact (body_lift_ok ((body_dite_neg allSafe).symm.trans run)).1

private theorem string_of_list_loop_src {t : term.Terms} {head out : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF t.scope) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.of_list_shape_loop t head).eval
      (Twin.Body.Kernel.nbe.string_schema.of_list_shape_loop t head).entry q = ok (out, rest)) :
    nbe.string_schema.of_list_shape_loop t head = ok out := by
  rw [Twin.Body.Kernel.nbe.string_schema.of_list_shape_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : term.Terms × U32) q (out : U32) (_ : Cursor pureSignature) =>
      TermStoreWF p.1.scope → AllReplies (LegalReply pureSessionProgram.closures o) q →
        nbe.string_schema.of_list_shape_loop p.1 p.2 = ok out)
    _ ?_ () (t, head) q out rest run wf legal
  intro _ ⟨t, head⟩ cc ih cursor out tail run wf legal
  rw [nbe.string_schema.of_list_shape_loop.eq_def]
  obtain ⟨store, derefRun, run⟩ := bind_lift_ok run
  have storeEq : store = t.scope := (Result.ok_injective derefRun).symm
  subst store
  rw [derefRun, bind_ok]
  obtain ⟨node, mid, view, run⟩ := bind_body_ok run
  rw [scope_backend.Storage.view_node_src wf.packed wf.extra legal view, bind_ok]
  cases node <;> (try dsimp only) <;> try exact (MBody.evalWith_lift_ok run).1
  case App f a =>
    obtain ⟨_, pre⟩ := body_prefix _ _ view
    exact ih () (t, f) _ _ _ (MBody.evalWith_call_ok run) wf (allReplies_suffix (pre ▸ legal))

private theorem string_closed_level_src {t : term.Terms} {level budget : U32}
    {out : Bool × U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : ArenaWF t.u.levels) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.closed_level t level budget).eval
      (Twin.Body.Kernel.nbe.string_schema.closed_level t level budget).entry q = ok (out, rest)) :
    nbe.string_schema.closed_level t level budget = ok out := by
  rw [Twin.Body.Kernel.nbe.string_schema.closed_level.eq_body] at run
  let spec (_ : Unit) (p : term.Terms × U32 × U32)
      (q : Cursor pureSignature) (out : Bool × U32) (rest : Cursor pureSignature) :=
    (∃ pre, q = pre ++ rest) ∧
      (ArenaWF p.1.u.levels → AllReplies (LegalReply pureSessionProgram.closures o) q →
        nbe.string_schema.closed_level p.1 p.2.1 p.2.2 = ok out)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (t, level, budget) q out rest run).2 wf legal
  intro _ ⟨t, level, budget⟩ cc ih cursor out tail run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro wf legal
  rw [nbe.string_schema.closed_level.eq_def]
  by_cases empty : budget = 0#u32
  · rw [ite_eq_left empty]
    exact (MBody.evalWith_lift_ok ((evalWith_dite_pos empty).symm.trans run)).1
  rw [ite_eq_right empty]
  replace run := (evalWith_dite_neg empty).symm.trans run
  obtain ⟨limit, budgetRun, run⟩ := bind_lift_ok run
  obtain ⟨idx, castRun, run⟩ := bind_lift_ok run
  obtain ⟨u, mid, read, run⟩ := bind_body_ok run
  have atLevel : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      level_ast.Univ.Insts.Leap_kernelStoragePageRecord t.u.levels idx = ok u :=
    arena_index_transfer .Univ wf.base legal read
  dsimp only at budgetRun castRun
  rw [budgetRun, bind_ok, castRun, bind_ok, atLevel, bind_ok]
  obtain ⟨_, preRead⟩ := body_prefix _ _ read
  have legalRead := allReplies_suffix (preRead ▸ legal)
  cases u <;> (try dsimp only) <;> try exact (MBody.evalWith_lift_ok run).1
  case Succ x =>
    exact (ih () (t, x, limit) mid out tail (MBody.evalWith_call_ok run)).2 wf legalRead
  case Max a b | IMax a b =>
    obtain ⟨⟨closed, rem⟩, mid, sub, run⟩ := bind_call_ok run
    obtain ⟨⟨_, pre⟩, source⟩ := ih () (t, a, limit) _ _ _ sub
    dsimp only at source
    rw [source wf legalRead, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    by_cases valid : closed = true
    · rw [ite_eq_left valid]
      replace run := (evalWith_dite_pos valid).symm.trans run
      exact (ih () (t, b, rem) _ _ _ (MBody.evalWith_call_ok run)).2
        wf (allReplies_suffix (pre ▸ legalRead))
    · rw [ite_eq_right valid]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_neg valid).symm.trans run)).1

private abbrev ScopeLevels := smallvec.SmallVec (Array U32 4#usize) U32

private theorem string_ground_loop_src {t : term.Terms} {budget : U32}
    {levels : ScopeLevels} {i : Usize} {out : Sum U32 U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : ArenaWF t.u.levels) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.ground_loop t budget levels i).eval
      (Twin.Body.Kernel.nbe.string_schema.ground_loop t budget levels i).entry q = ok (out, rest)) :
    nbe.string_schema.ground_loop t budget levels i = ok out := by
  rw [Twin.Body.Kernel.nbe.string_schema.ground_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : term.Terms × U32 × ScopeLevels × Usize)
      q (out : Sum U32 U32) (_ : Cursor pureSignature) =>
      ArenaWF p.1.u.levels → AllReplies (LegalReply pureSessionProgram.closures o) q →
        nbe.string_schema.ground_loop p.1 p.2.1 p.2.2.1 p.2.2.2 = ok out)
    _ ?_ () (t, budget, levels, i) q out rest run wf legal
  intro _ ⟨t, budget, levels, i⟩ cc ih cursor out tail run wf legal
  rw [nbe.string_schema.ground_loop.eq_def]
  obtain ⟨size, sizeRun, run⟩ := bind_lift_ok run
  dsimp only at sizeRun
  rw [sizeRun, bind_ok]
  by_cases more : i < size
  · rw [ite_eq_left more]
    replace run := (evalWith_dite_pos more).symm.trans run
    obtain ⟨_, levelRun, run⟩ := bind_lift_ok run
    dsimp only at levelRun
    rw [levelRun, bind_ok]
    obtain ⟨⟨closed, limit⟩, mid, sub, run⟩ := bind_body_ok run
    rw [string_closed_level_src wf legal sub, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    by_cases valid : closed = true
    · rw [ite_eq_left valid]
      replace run := (evalWith_dite_pos valid).symm.trans run
      obtain ⟨next, nextRun, run⟩ := bind_lift_ok run
      dsimp only at nextRun
      rw [nextRun, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ sub
      exact ih () (t, limit, levels, next) _ _ _ (MBody.evalWith_call_ok run)
        wf (allReplies_suffix (pre ▸ legal))
    · rw [ite_eq_right valid]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_neg valid).symm.trans run)).1
  · rw [ite_eq_right more]
    exact (MBody.evalWith_lift_ok ((evalWith_dite_neg more).symm.trans run)).1


private theorem string_ground_src {t : term.Terms} {termId budget : U32}
    {out : Bool × U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF t.scope) (levels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.ground t termId budget).eval
      (Twin.Body.Kernel.nbe.string_schema.ground t termId budget).entry q = ok (out, rest)) :
    nbe.string_schema.ground t termId budget = ok out := by
  rw [Twin.Body.Kernel.nbe.string_schema.ground.eq_body] at run
  let spec (_ : Unit) (p : term.Terms × U32 × U32)
      (q : Cursor pureSignature) (out : Bool × U32) (rest : Cursor pureSignature) :=
    (∃ pre, q = pre ++ rest) ∧
      (TermStoreWF p.1.scope → ArenaWF p.1.u.levels →
        AllReplies (LegalReply pureSessionProgram.closures o) q →
        nbe.string_schema.ground p.1 p.2.1 p.2.2 = ok out)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (t, termId, budget) q out rest run).2 wf levels legal
  intro _ ⟨t, termId, budget⟩ cc ih cursor out tail run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro wf levels legal
  rw [nbe.string_schema.ground.eq_def]
  by_cases empty : budget = 0#u32
  · rw [ite_eq_left empty]
    exact (MBody.evalWith_lift_ok ((evalWith_dite_pos empty).symm.trans run)).1
  rw [ite_eq_right empty]
  replace run := (evalWith_dite_neg empty).symm.trans run
  obtain ⟨limit, budgetRun, run⟩ := bind_lift_ok run
  obtain ⟨store, derefRun, run⟩ := bind_lift_ok run
  have storeEq : store = t.scope := (Result.ok_injective derefRun).symm
  subst store
  dsimp only at budgetRun derefRun
  rw [budgetRun, bind_ok, derefRun, bind_ok]
  obtain ⟨node, mid, view, run⟩ := bind_body_ok run
  rw [scope_backend.Storage.view_node_src wf.packed wf.extra legal view, bind_ok]
  obtain ⟨_, preView⟩ := body_prefix _ _ view
  have legalView := allReplies_suffix (preView ▸ legal)
  cases node <;> (try dsimp only) <;> try exact (MBody.evalWith_lift_ok run).1
  case Const n emptyArgs =>
    by_cases empty : emptyArgs = true
    · rw [ite_eq_left empty]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_pos empty).symm.trans run)).1
    rw [ite_eq_right empty]
    replace run := (evalWith_dite_neg empty).symm.trans run
    obtain ⟨store, derefRun, run⟩ := bind_lift_ok run
    have storeEq : store = t.scope := (Result.ok_injective derefRun).symm
    subst store
    rw [bind_ok]
    obtain ⟨args, midArgs, read, run⟩ := bind_body_ok run
    rw [scope_backend.Storage.const_universe_args_src wf.packed wf.level_args legalView read, bind_ok]
    obtain ⟨_, preArgs⟩ := body_prefix _ _ read
    have legalArgs := allReplies_suffix (preArgs ▸ legalView)
    obtain ⟨step, _, scan, run⟩ := bind_body_ok run
    rw [string_ground_loop_src levels legalArgs scan, bind_ok]
    cases step <;> exact (MBody.evalWith_lift_ok run).1
  case App f a =>
    obtain ⟨⟨closed, rem⟩, mid, sub, run⟩ := bind_call_ok run
    obtain ⟨⟨_, pre⟩, source⟩ := ih () (t, f, limit) _ _ _ sub
    dsimp only at source
    rw [source wf levels legalView, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    by_cases valid : closed = true
    · rw [ite_eq_left valid]
      replace run := (evalWith_dite_pos valid).symm.trans run
      exact (ih () (t, a, rem) _ _ _ (MBody.evalWith_call_ok run)).2
        wf levels (allReplies_suffix (pre ▸ legalView))
    · rw [ite_eq_right valid]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_neg valid).symm.trans run)).1

/-- Replay the syntactic check of the term stored as `String.ofList`. -/
theorem nbe.string_schema.of_list_shape_src {t : term.Terms} {ev : env.Environment}
    {d : env.Decl} {out : Bool} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF t.scope) (levels : ArenaWF t.u.levels) (unpacked : ev.decls.flat = none)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.of_list_shape t ev d).eval
      (Twin.Body.Kernel.nbe.string_schema.of_list_shape t ev d).entry q = ok (out, rest)) :
    nbe.string_schema.of_list_shape t ev d = ok out := by
  rw [Twin.Body.Kernel.nbe.string_schema.of_list_shape.eq_body] at run
  rw [nbe.string_schema.of_list_shape.eq_def]
  cases kind : d.kind
  all_goals rw [kind] at run
  all_goals try exact (body_lift_ok run).1
  case Definition value hints =>
    obtain ⟨store, derefRun, run⟩ := body_bind_lift_ok run
    have storeEq : store = t.scope := (Result.ok_injective derefRun).symm
    subst store
    dsimp only
    rw [derefRun, bind_ok]
    obtain ⟨node, mid, view, run⟩ := body_bind_ok run
    rw [scope_backend.Storage.view_node_src wf.packed wf.extra legal view, bind_ok]
    obtain ⟨_, preView⟩ := body_prefix _ _ view
    have legalView := allReplies_suffix (preView ▸ legal)
    cases node <;> (try dsimp only) <;> try exact (body_lift_ok run).1
    case Lam domain body =>
      obtain ⟨head, midHead, findHead, run⟩ := body_bind_ok run
      rw [string_of_list_loop_src wf legalView findHead, bind_ok]
      obtain ⟨_, preHead⟩ := body_prefix _ _ findHead
      have legalHead := allReplies_suffix (preHead ▸ legalView)
      obtain ⟨store, derefRun, run⟩ := body_bind_lift_ok run
      have storeEq : store = t.scope := (Result.ok_injective derefRun).symm
      subst store
      rw [bind_ok]
      obtain ⟨node, midHeadView, headView, run⟩ := body_bind_ok run
      rw [scope_backend.Storage.view_node_src wf.packed wf.extra legalHead headView, bind_ok]
      obtain ⟨_, preHeadView⟩ := body_prefix _ _ headView
      have legalHeadView := allReplies_suffix (preHeadView ▸ legalHead)
      cases node <;> (try dsimp only) <;> try exact (body_lift_ok run).1
      case Const nm empty =>
        obtain ⟨map, mapRun, run⟩ := body_bind_lift_ok run
        have mapEq : map = ev.decls.deref := (Result.ok_injective mapRun).symm
        subst map
        rw [mapRun, bind_ok]
        obtain ⟨declaration, midMap, lookup, run⟩ := body_bind_ok run
        rw [mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl
          (fun fm flat => by change ev.decls.flat = some fm at flat; rw [unpacked] at flat; cases flat)
          legalHeadView lookup, bind_ok]
        cases declaration with
        | none => exact (body_lift_ok run).1
        | some row =>
          dsimp only
          obtain ⟨_, unwrap, run⟩ := body_bind_lift_ok run
          rw [unwrap, bind_ok]
          obtain ⟨ctor, isCtor, run⟩ := body_bind_lift_ok run
          rw [isCtor, bind_ok]
          by_cases constructor : ctor = true
          · rw [ite_eq_left constructor]
            replace run := (body_dite_pos constructor).symm.trans run
            obtain ⟨⟨_, _⟩, _, ground, run⟩ := body_bind_ok run
            obtain ⟨_, preMap⟩ := body_prefix _ _ lookup
            rw [string_ground_src wf levels (allReplies_suffix (preMap ▸ legalHeadView)) ground, bind_ok]
            exact (body_lift_ok run).1
          · rw [ite_eq_right constructor]
            exact (body_lift_ok ((body_dite_neg constructor).symm.trans run)).1


private noncomputable abbrev stringBinding :=
  nbe.string_schema.supported.closure.Insts.CoreOpsFunctionFnMutTupleOptionU32OptionShared0ArcDecl.call_mut

private noncomputable abbrev twinStringBinding :=
  Twin.Body.Kernel.nbe.string_schema.supported.closure.Insts.CoreOpsFunctionFnMutTupleOptionU32OptionShared0ArcDecl.call_mut

private theorem string_binding_src {ev ev' : env.Environment} {key : Option U32}
    {out : Option (alloc.sync.Arc env.Decl)} {q rest : Cursor pureSignature} {o : Option InputId}
    (unpacked : ev.decls.flat = none) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (twinStringBinding ev key).eval (twinStringBinding ev key).entry q = ok ((out, ev'), rest)) :
    stringBinding ev key = ok (out, ev') ∧ ev' = ev := by
  dsimp only [twinStringBinding] at run
  rw [Twin.Body.Kernel.nbe.string_schema.supported.closure.Insts.CoreOpsFunctionFnMutTupleOptionU32OptionShared0ArcDecl.call_mut.eq_body] at run
  unfold stringBinding
  rw [nbe.string_schema.supported.closure.Insts.CoreOpsFunctionFnMutTupleOptionU32OptionShared0ArcDecl.call_mut.eq_def]
  obtain ⟨value, _, first, run⟩ := body_bind_ok run
  have firstSource : core.option.Option.and_then
      nbe.string_schema.supported.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionShared0ArcDecl
      key ev = ok value := by
    -- The optional lookup delegates to the declaration map only for an inhabited slot.
    unfold core.option.Option.and_then
    cases key with
    | none => exact (body_lift_ok first).1
    | some n =>
      dsimp only at first
      rw [Twin.Body.Kernel.nbe.string_schema.supported.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionShared0ArcDecl.call_once.eq_body] at first
      obtain ⟨map, mapRun, lookup⟩ := body_bind_lift_ok first
      have mapEq : map = ev.decls.deref := (Result.ok_injective mapRun).symm
      subst map
      dsimp only [nbe.string_schema.supported.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionShared0ArcDecl]
      rw [nbe.string_schema.supported.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionShared0ArcDecl.call_once.eq_def,
        mapRun, bind_ok]
      exact mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl
        (fun fm flat => by change ev.decls.flat = some fm at flat; rw [unpacked] at flat; cases flat)
        legal lookup
  rw [firstSource, bind_ok]
  have result := (body_lift_ok run).1
  exact ⟨result, (Prod.mk.inj (Result.ok_injective result)).2.symm⟩

private abbrev SlotBindings (keys : List (Option U32)) :=
  { rows : List (Option (alloc.sync.Arc env.Decl)) // rows.length = keys.length }

private noncomputable def stringBindingList : (keys : List (Option U32)) → env.Environment →
    Body pureSignature (SlotBindings keys)
  | [], _ => .lift (ok ⟨[], rfl⟩)
  | [key], ev => (twinStringBinding ev key).bind fun result =>
    .lift (let (row, _) := result
      do
        let tail ← ok (⟨[], rfl⟩ : SlotBindings [])
        ok ⟨row :: tail.val, by simp [tail.property]⟩)
  | key :: next :: keys, ev => (twinStringBinding ev key).bind fun result =>
    (stringBindingList (next :: keys) result.2).bind fun tail =>
      .lift (ok ⟨result.1 :: tail.val, by simp [tail.property]⟩)

private theorem string_binding_list_src {keys : List (Option U32)} {ev : env.Environment}
    {out : SlotBindings keys} {q rest : Cursor pureSignature} {o : Option InputId}
    (unpacked : ev.decls.flat = none) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (stringBindingList keys ev).eval (stringBindingList keys ev).entry q = ok (out, rest)) :
    StdModel.mapList
      nbe.string_schema.supported.closure.Insts.CoreOpsFunctionFnMutTupleOptionU32OptionShared0ArcDecl
      keys ev = ok out := by
  induction keys generalizing ev q rest with
  | nil =>
    rw [stringBindingList] at run
    exact (body_lift_ok run).1
  | cons key keys ih =>
    rw [StdModel.mapList]
    cases keys with
    | nil =>
      rw [stringBindingList] at run
      obtain ⟨⟨row, ev'⟩, mid, lookup, run⟩ := body_bind_ok run
      obtain ⟨source, _⟩ := string_binding_src unpacked legal lookup
      dsimp only [stringBinding] at source
      dsimp only [nbe.string_schema.supported.closure.Insts.CoreOpsFunctionFnMutTupleOptionU32OptionShared0ArcDecl]
      rw [source, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      rw [StdModel.mapList, bind_ok]
      simpa only [Aeneas.Std.uncurry_apply_pair, bind_ok] using (body_lift_ok run).1
    | cons next keys =>
      rw [stringBindingList] at run
      obtain ⟨⟨row, ev'⟩, mid, lookup, afterLookup⟩ := body_bind_ok run
      obtain ⟨source, kept⟩ := string_binding_src unpacked legal lookup
      have unpackedNext : ev'.decls.flat = none := kept.symm ▸ unpacked
      dsimp only [stringBinding] at source
      dsimp only [nbe.string_schema.supported.closure.Insts.CoreOpsFunctionFnMutTupleOptionU32OptionShared0ArcDecl]
      rw [source, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      obtain ⟨_, pre⟩ := body_prefix _ _ lookup
      obtain ⟨_, _, tailRun, finish⟩ := body_bind_ok afterLookup
      rw [ih unpackedNext (allReplies_suffix (pre ▸ legal)) tailRun, bind_ok]
      exact (body_lift_ok finish).1



private def stringKnownSlots (known : nbe.Known) : List (Option U32) :=
  [known.string, known.string_of_list, known.char_, known.char_of_nat, known.list, known.list_nil,
    known.list_cons, known.nat, known.nat_zero, known.nat_succ]

private theorem string_binding_array_src {ev : env.Environment} {known : nbe.Known}
    {out : Array (Option (alloc.sync.Arc env.Decl)) 10#usize}
    {q rest : Cursor pureSignature} {o : Option InputId}
    (unpacked : ev.decls.flat = none) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : ((stringBindingList (stringKnownSlots known) ev).bind fun rows =>
          Body.lift (ok (Array.from rows.val (by simpa [stringKnownSlots] using rows.property)))).eval
      ((stringBindingList (stringKnownSlots known) ev).bind fun rows =>
          Body.lift (ok (Array.from rows.val (by simpa [stringKnownSlots] using rows.property)))).entry
        q = ok (out, rest)) :
    core.array.Array.map
      nbe.string_schema.supported.closure.Insts.CoreOpsFunctionFnMutTupleOptionU32OptionShared0ArcDecl
      (Array.make 10#usize (stringKnownSlots known) (by rfl)) ev = ok out := by
  unfold core.array.Array.map
  obtain ⟨_, _, mapRun, run⟩ := body_bind_ok run
  change (do
    let rows ← StdModel.mapList
      nbe.string_schema.supported.closure.Insts.CoreOpsFunctionFnMutTupleOptionU32OptionShared0ArcDecl
      (stringKnownSlots known) ev
    ok (Array.from rows.val (by simpa [stringKnownSlots] using rows.property))) = ok out
  rw [string_binding_list_src unpacked legal mapRun, bind_ok]
  exact (body_lift_ok run).1


/-- Replay the canonical string check using the environment's unpacked declaration map. -/
theorem nbe.string_schema.supported_src {ev : env.Environment} {t : term.Terms}
    {known : nbe.Known} {out : Bool} {q rest : Cursor pureSignature} {o : Option InputId}
    (wf : TermStoreWF t.scope) (levels : ArenaWF t.u.levels) (unpacked : ev.decls.flat = none)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.supported t ev known).eval
      (Twin.Body.Kernel.nbe.string_schema.supported t ev known).entry q = ok (out, rest)) :
    nbe.string_schema.supported t ev known = ok out := by
  rw [Twin.Body.Kernel.nbe.string_schema.supported.eq_body] at run
  rw [nbe.string_schema.supported.eq_def]
  obtain ⟨bindings, midBindings, scan, run⟩ := body_bind_ok run
  have source := string_binding_array_src (known := known) unpacked legal scan
  dsimp only [stringKnownSlots] at source
  rw [source, bind_ok]
  obtain ⟨_, preScan⟩ := body_prefix _ _ scan
  have legalScan := allReplies_suffix (preScan ▸ legal)
  obtain ⟨rows, project, run⟩ := body_bind_lift_ok run
  rw [project, bind_ok]
  obtain ⟨matched, midSchema, schema, run⟩ := body_bind_ok run
  rw [nbe.string_schema.matches_schema_src wf levels legalScan schema, bind_ok]
  by_cases yes : matched = true
  · rw [ite_eq_left yes]
    replace run := (body_dite_pos yes).symm.trans run
    obtain ⟨_, preSchema⟩ := body_prefix _ _ schema
    have legalSchema := allReplies_suffix (preSchema ▸ legalScan)
    obtain ⟨listRow, rowRun, run⟩ := body_bind_lift_ok run
    rw [rowRun, bind_ok]
    cases listRow with
    | none => exact (body_lift_ok run).1
    | some row => exact nbe.string_schema.of_list_shape_src wf levels unpacked legalSchema run
  · rw [ite_eq_right yes]
    exact (body_lift_ok ((body_dite_neg yes).symm.trans run)).1

private noncomputable abbrev mapLen {V : Type} (m : storage.Map U32 V) :=
  storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash m

private theorem string_support_known_src {s : parse.Input}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : nbe.Known}
    (idle : s.views.current = none) (empty : mapLen s.views.«local» = ok 0#usize)
    (unpackedNames : s.env.name_map.flat = none) (unpackedDecls : s.env.decls.flat = none)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.Known.resolved.i881570441.LeapRefinement.Host.Twin.Bodies.L013_0 s).eval
      (Twin.Body.Kernel.nbe.Known.resolved.i881570441.LeapRefinement.Host.Twin.Bodies.L013_0 s).entry q =
        ok (out, rest)) :
    nbe.Known.resolved
      parse.Input.string_literal_support.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32 s =
        ok out := by
  rw [Twin.Body.Kernel.nbe.Known.resolved.i881570441.LeapRefinement.Host.Twin.Bodies.L013_0.eq_body] at run
  rw [nbe.Known.resolved.eq_def]
  simp only [parse.Input.string_literal_support.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call.eq_def]
  iterate 14
    obtain ⟨nm, mid, lookup, run⟩ := body_bind_ok run
    rw [Twin.Body.Kernel.parse.Input.string_literal_support.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call.eq_body] at lookup
    rw [parse.views.Input.spelling_idle_src idle empty unpackedNames unpackedDecls legal lookup, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ lookup
    replace legal := allReplies_suffix (pre ▸ legal)
  exact (body_lift_ok run).1


/-- Resume a declaration's literal support check with the same result and input state. -/
theorem parse.Input.string_literal_support_idle_src {s out : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (idle : s.views.current = none) (empty : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.«local» = ok 0#usize)
    (wf : TermStoreWF s.t.scope) (levels : ArenaWF s.t.u.levels) (names : ArenaWF s.env.names)
    (unpackedNames : s.env.name_map.flat = none) (unpackedDecls : s.env.decls.flat = none)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.string_literal_support s).eval
      (Twin.Body.Kernel.parse.Input.string_literal_support s).entry q = ok ((r, out), rest)) :
    s.string_literal_support = ok (r, out) := by
  rw [Twin.Body.Kernel.parse.Input.string_literal_support.eq_body] at run
  rw [parse.Input.string_literal_support.eq_def]
  by_cases cached : s.string_package = true
  · rw [ite_eq_left cached]
    exact (body_lift_ok ((body_dite_pos cached).symm.trans run)).1
  rw [ite_eq_right cached]
  replace run := (body_dite_neg cached).symm.trans run
  obtain ⟨_, spellings, run⟩ := body_bind_lift_ok run
  rw [spellings, bind_ok]
  obtain ⟨deps, mid, scan, run⟩ := body_bind_ok run
  rw [parse.Input.literal_dependencies_idle_src idle empty unpackedNames unpackedDecls names legal scan, bind_ok]
  cases deps with
  | Err err => exact (body_lift_ok run).1
  | Ok _ =>
    obtain ⟨_, pre⟩ := body_prefix _ _ scan
    have legalScan := allReplies_suffix (pre ▸ legal)
    obtain ⟨known, midKey, lookups, run⟩ := body_bind_ok run
    have knownEq := string_support_known_src idle empty unpackedNames unpackedDecls legalScan lookups
    dsimp only
    rw [knownEq, bind_ok]
    obtain ⟨_, preKey⟩ := body_prefix _ _ lookups
    have legalKey := allReplies_suffix (preKey ▸ legalScan)
    obtain ⟨_, _, validate, run⟩ := body_bind_ok run
    rw [Twin.Body.Kernel.nbe.canonical_string_package.eq_body] at validate
    rw [nbe.canonical_string_package.eq_def,
      nbe.string_schema.supported_src wf levels unpackedDecls legalKey validate, bind_ok]
    exact (body_lift_ok run).1

end Leap.Host.Transfer
