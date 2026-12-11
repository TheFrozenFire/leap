module

public import LeapRefinement.Transfer.Twin.NbeStringSchemaClosures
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
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra) (testSrc : SchemaTestSrc o src test)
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
  rw [derefRun, bind_ok, scope_backend.Storage.view_node_src packed extra legal inspect, bind_ok]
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
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (domainSrc : SchemaTestSrc o (D.call_once d) domain)
    (bodySrc : SchemaTestSrc o (B.call_once b) body)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (schemaPiBody t e domain body).eval (schemaPiBody t e domain body).entry q = ok (out, rest)) :
    nbe.string_schema.Syntax.pi D B t e d b = ok out := by
  rw [nbe.string_schema.Syntax.pi.eq_def]
  apply read_schema_node_src packed extra _ legal run
  intro node q rest out legal run
  cases node <;> try exact (body_lift_ok run).1
  case Pi d b => exact schema_both_src (domainSrc d) (bodySrc b) legal run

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
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (args : ArenaWF t.scope.level_args)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (schemaConstantLiftBody t e expected (F.call_once f)).eval
      (schemaConstantLiftBody t e expected (F.call_once f)).entry q = ok (out, rest)) :
    nbe.string_schema.Syntax.constant F t e expected f = ok out := by
  rw [nbe.string_schema.Syntax.constant.eq_def]
  apply read_schema_node_src packed extra _ legal run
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
        packed args legal argsRun, bind_ok]
      exact (body_lift_ok run).1
    · rw [ite_eq_right named]
      exact (body_lift_ok ((body_dite_neg named).symm.trans run)).1

set_option hygiene false in
local macro "schema_body " equation:ident lhs:term:max " to " rhs:term : tactic => `(tactic| (
  have bodyEq : $lhs = $rhs := by
    erw [($equation)]
    simp only [schemaConstantLiftBody, schemaPiBody, readSchemaNode, schemaBoth]
    congr 1
    funext read
    congr 1
    funext cell
    cases cell <;> rfl
  erw [bodyEq] at run
))

/-- Replay the monomorphic declaration check and its sort read. -/
theorem nbe.string_schema.matches_schema.closure_2.Insts.CoreOpsFunctionFnTupleShared3DeclBool.call_src
    {t : term.Terms} {decl : env.Decl}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (levels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.Insts.CoreOpsFunctionFnTupleShared3DeclBool.call
      ((), t) decl).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.Insts.CoreOpsFunctionFnTupleShared3DeclBool.call
        ((), t) decl).entry q = ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_2.Insts.CoreOpsFunctionFnTupleShared3DeclBool.call
      ((), t) decl = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.Insts.CoreOpsFunctionFnTupleShared3DeclBool.call.eq_body] at run
  erw [Kernel.nbe.string_schema.matches_schema.closure_2.Insts.CoreOpsFunctionFnTupleShared3DeclBool.call.eq_def]
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at run ⊢
  obtain ⟨mono, check, run⟩ := body_bind_lift_ok run
  rw [check, bind_ok]
  by_cases yes : mono = true
  · rw [ite_eq_left yes]
    exact nbe.string_schema.Syntax.sort.matches_schema_closure_2_closure_src packed extra levels legal
      ((body_dite_pos yes).symm.trans run)
  · rw [ite_eq_right yes]
    exact (body_lift_ok ((body_dite_neg yes).symm.trans run)).1

/-- Replay the list application test at the captured declaration and level store. -/
theorem nbe.string_schema.matches_schema.closure_3.Insts.CoreOpsFunctionFnTupleU32U32U32Bool.call_src
    {t levelsStore : term.Terms} {decl : env.Decl} {e u i : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (args : ArenaWF t.scope.level_args) (levels : ArenaWF levelsStore.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.Insts.CoreOpsFunctionFnTupleU32U32U32Bool.call
      (t, decl, levelsStore) (e, u, i)).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.Insts.CoreOpsFunctionFnTupleU32U32U32Bool.call
        (t, decl, levelsStore) (e, u, i)).entry q = ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_3.Insts.CoreOpsFunctionFnTupleU32U32U32Bool.call
      (t, decl, levelsStore) (e, u, i) = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.Insts.CoreOpsFunctionFnTupleU32U32U32Bool.call.eq_body] at run
  erw [Kernel.nbe.string_schema.matches_schema.closure_3.Insts.CoreOpsFunctionFnTupleU32U32U32Bool.call.eq_def]
  exact nbe.string_schema.Syntax.app.matches_schema_closure_3_closure_matches_schema_closure_3_closure_1_src
    packed extra packed extra args levels packed extra legal run

/-- Replay the universe-domain test at the syntax and level arguments it reads. -/
theorem nbe.string_schema.matches_schema.closure_5.Insts.CoreOpsFunctionFnPairU32U32Bool.call_src
    {t levelsStore : term.Terms} {e u : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (syntaxLevels : ArenaWF t.u.levels) (captureLevels : ArenaWF levelsStore.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_5.Insts.CoreOpsFunctionFnPairU32U32Bool.call
      (t, levelsStore) (e, u)).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_5.Insts.CoreOpsFunctionFnPairU32U32Bool.call
        (t, levelsStore) (e, u)).entry q = ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_5.Insts.CoreOpsFunctionFnPairU32U32Bool.call
      (t, levelsStore) (e, u) = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_5.Insts.CoreOpsFunctionFnPairU32U32Bool.call.eq_body] at run
  erw [Kernel.nbe.string_schema.matches_schema.closure_5.Insts.CoreOpsFunctionFnPairU32U32Bool.call.eq_def]
  exact nbe.string_schema.Syntax.sort.matches_schema_closure_5_closure_src
    packed extra syntaxLevels captureLevels legal run

/-- Replay the application test for the argument of String.ofList. -/
theorem nbe.string_schema.matches_schema.closure_6.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {t : term.Terms} {listDecl charDecl : env.Decl} {e : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (args : ArenaWF t.scope.level_args) (levels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      (t, listDecl, charDecl) e).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
        (t, listDecl, charDecl) e).entry q = ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_6.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      (t, listDecl, charDecl) e = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
  erw [Kernel.nbe.string_schema.matches_schema.closure_6.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
  exact nbe.string_schema.Syntax.app.matches_schema_closure_6_closure_matches_schema_closure_6_closure_1_src
    packed extra packed extra args levels packed extra args legal run

set_option linter.dupNamespace false in
/-- The string schema's declaration lookup reads the captured environment's declaration map. -/
theorem nbe.string_schema.supported.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionShared0ArcDecl.call_once_src
    {ev : env.Environment} {key : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Option (alloc.sync.Arc env.Decl)}
    (mapWF : ∀ fm, ev.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.supported.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionShared0ArcDecl.call_once
      ev key).eval
      (Twin.Body.Kernel.nbe.string_schema.supported.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionShared0ArcDecl.call_once
        ev key).entry q = ok (out, rest)) :
    nbe.string_schema.supported.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionShared0ArcDecl.call_once
      ev key = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.supported.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionShared0ArcDecl.call_once.eq_body] at run
  erw [Kernel.nbe.string_schema.supported.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionShared0ArcDecl.call_once.eq_def]
  obtain ⟨map, mapRun, run⟩ := body_bind_lift_ok run
  have mapEq : map = ev.decls.deref := (Result.ok_injective mapRun).symm
  subst map
  rw [mapRun, bind_ok]
  exact mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl mapWF legal run

/-- Replay the constant check with the site-free universe test used by matches_schema closure 7. -/
theorem nbe.string_schema.Syntax.constant.matches_schema_closure_7_closure_src
    {t : term.Terms} {e expected : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (args : ArenaWF t.scope.level_args)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i3588453733.LeapRefinement.Host.Twin.Bodies.L004_4
      t e expected ()).eval
      (Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i3588453733.LeapRefinement.Host.Twin.Bodies.L004_4
        t e expected ()).entry q = ok (out, rest)) :
    nbe.string_schema.Syntax.constant nbe.string_schema.matches_schema.closure_7.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU32Bool
      t e expected () = ok out := by
  let test := nbe.string_schema.matches_schema.closure_7.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU32Bool.call_once ()
  schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i3588453733.LeapRefinement.Host.Twin.Bodies.L004_4.eq_body
    (Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i3588453733.LeapRefinement.Host.Twin.Bodies.L004_4 t e expected ())
    to schemaConstantLiftBody t e expected test
  exact schema_constant_lift_src packed extra args legal run

/-- Replay the constant-headed type test for matches_schema closure 7. -/
theorem nbe.string_schema.matches_schema.closure_7.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {t : term.Terms} {decl : env.Decl} {e : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (args : ArenaWF t.scope.level_args)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_7.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, decl) e).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_7.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, decl) e).entry q =
        ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_7.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, decl) e = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_7.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
  erw [Kernel.nbe.string_schema.matches_schema.closure_7.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
  exact nbe.string_schema.Syntax.constant.matches_schema_closure_7_closure_src packed extra args legal run

/-- Replay the constant check with the site-free universe test used by matches_schema closure 8. -/
theorem nbe.string_schema.Syntax.constant.matches_schema_closure_8_closure_src
    {t : term.Terms} {e expected : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (args : ArenaWF t.scope.level_args)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i1685335279.LeapRefinement.Host.Twin.Bodies.L004_4
      t e expected ()).eval
      (Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i1685335279.LeapRefinement.Host.Twin.Bodies.L004_4
        t e expected ()).entry q = ok (out, rest)) :
    nbe.string_schema.Syntax.constant nbe.string_schema.matches_schema.closure_8.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU32Bool
      t e expected () = ok out := by
  let test := nbe.string_schema.matches_schema.closure_8.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU32Bool.call_once ()
  schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i1685335279.LeapRefinement.Host.Twin.Bodies.L004_4.eq_body
    (Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i1685335279.LeapRefinement.Host.Twin.Bodies.L004_4 t e expected ())
    to schemaConstantLiftBody t e expected test
  exact schema_constant_lift_src packed extra args legal run

/-- Replay the constant-headed type test for matches_schema closure 8. -/
theorem nbe.string_schema.matches_schema.closure_8.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {t : term.Terms} {decl : env.Decl} {e : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (args : ArenaWF t.scope.level_args)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_8.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, decl) e).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_8.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, decl) e).entry q =
        ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_8.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, decl) e = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_8.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
  erw [Kernel.nbe.string_schema.matches_schema.closure_8.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
  exact nbe.string_schema.Syntax.constant.matches_schema_closure_8_closure_src packed extra args legal run

/-- Replay the constant check with the site-free universe test used by matches_schema closure 9. -/
theorem nbe.string_schema.Syntax.constant.matches_schema_closure_9_closure_src
    {t : term.Terms} {e expected : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (args : ArenaWF t.scope.level_args)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i1325717566.LeapRefinement.Host.Twin.Bodies.L004_4
      t e expected ()).eval
      (Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i1325717566.LeapRefinement.Host.Twin.Bodies.L004_4
        t e expected ()).entry q = ok (out, rest)) :
    nbe.string_schema.Syntax.constant nbe.string_schema.matches_schema.closure_9.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU32Bool
      t e expected () = ok out := by
  let test := nbe.string_schema.matches_schema.closure_9.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU32Bool.call_once ()
  schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i1325717566.LeapRefinement.Host.Twin.Bodies.L004_4.eq_body
    (Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i1325717566.LeapRefinement.Host.Twin.Bodies.L004_4 t e expected ())
    to schemaConstantLiftBody t e expected test
  exact schema_constant_lift_src packed extra args legal run

/-- Replay the constant-headed type test for matches_schema closure 9. -/
theorem nbe.string_schema.matches_schema.closure_9.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {t : term.Terms} {decl : env.Decl} {e : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (args : ArenaWF t.scope.level_args)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_9.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, decl) e).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_9.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, decl) e).entry q =
        ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_9.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, decl) e = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_9.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
  erw [Kernel.nbe.string_schema.matches_schema.closure_9.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
  exact nbe.string_schema.Syntax.constant.matches_schema_closure_9_closure_src packed extra args legal run

/-- Read the captured universe and compare the domain sort. -/
theorem nbe.string_schema.matches_schema.closure_10.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {t levelsStore : term.Terms} {e u : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (syntaxLevels : ArenaWF t.u.levels) (captureLevels : ArenaWF levelsStore.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      ((t, levelsStore), u) e).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
        ((t, levelsStore), u) e).entry q = ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_10.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((t, levelsStore), u) e = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
  erw [Kernel.nbe.string_schema.matches_schema.closure_10.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
  exact nbe.string_schema.matches_schema.closure_5.Insts.CoreOpsFunctionFnPairU32U32Bool.call_src
    packed extra syntaxLevels captureLevels legal run

/-- Read the captured universe and compare the domain sort. -/
theorem nbe.string_schema.matches_schema.closure_10.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {t levelsStore : term.Terms} {e u : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (syntaxLevels : ArenaWF t.u.levels) (captureLevels : ArenaWF levelsStore.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      ((t, levelsStore), u) e).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
        ((t, levelsStore), u) e).entry q = ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_10.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((t, levelsStore), u) e = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
  erw [Kernel.nbe.string_schema.matches_schema.closure_10.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
  exact nbe.string_schema.matches_schema.closure_5.Insts.CoreOpsFunctionFnPairU32U32Bool.call_src
    packed extra syntaxLevels captureLevels legal run

/-- Read the captured universe and compare the domain sort. -/
theorem nbe.string_schema.matches_schema.closure_11.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {t levelsStore : term.Terms} {e u : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (syntaxLevels : ArenaWF t.u.levels) (captureLevels : ArenaWF levelsStore.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      ((t, levelsStore), u) e).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
        ((t, levelsStore), u) e).entry q = ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_11.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((t, levelsStore), u) e = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
  erw [Kernel.nbe.string_schema.matches_schema.closure_11.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
  exact nbe.string_schema.matches_schema.closure_5.Insts.CoreOpsFunctionFnPairU32U32Bool.call_src
    packed extra syntaxLevels captureLevels legal run

/-- Read the captured universe and compare the domain sort. -/
theorem nbe.string_schema.matches_schema.closure_12.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {t levelsStore : term.Terms} {e u : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (syntaxLevels : ArenaWF t.u.levels) (captureLevels : ArenaWF levelsStore.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      ((t, levelsStore), u) e).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
        ((t, levelsStore), u) e).entry q = ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_12.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((t, levelsStore), u) e = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
  erw [Kernel.nbe.string_schema.matches_schema.closure_12.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
  exact nbe.string_schema.matches_schema.closure_5.Insts.CoreOpsFunctionFnPairU32U32Bool.call_src
    packed extra syntaxLevels captureLevels legal run

/-- Check the list type with the corresponding bound index. -/
theorem nbe.string_schema.matches_schema.closure_11.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {t levelsStore : term.Terms} {listDecl : env.Decl} {e u : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (args : ArenaWF t.scope.level_args) (levels : ArenaWF levelsStore.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      ((t, listDecl, levelsStore), u) e).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
        ((t, listDecl, levelsStore), u) e).entry q = ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_11.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((t, listDecl, levelsStore), u) e = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
  erw [Kernel.nbe.string_schema.matches_schema.closure_11.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
  exact nbe.string_schema.matches_schema.closure_3.Insts.CoreOpsFunctionFnTupleU32U32U32Bool.call_src
    packed extra args levels legal run

set_option linter.dupNamespace false in
/-- Check the list type with the corresponding bound index. -/
theorem nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {t levelsStore : term.Terms} {listDecl : env.Decl} {e u : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (args : ArenaWF t.scope.level_args) (levels : ArenaWF levelsStore.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      ((t, listDecl, levelsStore), u) e).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
        ((t, listDecl, levelsStore), u) e).entry q = ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((t, listDecl, levelsStore), u) e = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
  erw [Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
  exact nbe.string_schema.matches_schema.closure_3.Insts.CoreOpsFunctionFnTupleU32U32U32Bool.call_src
    packed extra args levels legal run

set_option linter.dupNamespace false in
/-- Check the list type with the corresponding bound index. -/
theorem nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {t levelsStore : term.Terms} {listDecl : env.Decl} {e u : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (args : ArenaWF t.scope.level_args) (levels : ArenaWF levelsStore.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      ((t, listDecl, levelsStore), u) e).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
        ((t, listDecl, levelsStore), u) e).entry q = ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((t, listDecl, levelsStore), u) e = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
  erw [Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
  exact nbe.string_schema.matches_schema.closure_3.Insts.CoreOpsFunctionFnTupleU32U32U32Bool.call_src
    packed extra args levels legal run

set_option linter.dupNamespace false in
/-- Check the zero bound index in the first constructor argument. -/
theorem nbe.string_schema.matches_schema.closure_12.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {t : term.Terms} {e : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      t e).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
        t e).entry q = ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_12.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once t e = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
  erw [Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
  exact nbe.string_schema.Syntax.bound_src
    packed extra legal run

/-- Replay the two universe-domain checks of the list type constructor. -/
theorem nbe.string_schema.Syntax.pi.matches_schema_closure_10_closure_matches_schema_closure_10_closure_1_src
    {t : term.Terms} {e : U32}
    {ds dl bs bl : term.Terms} {du bu : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (dsPacked : ArenaWF ds.scope.packed) (dsExtra : ArenaWF ds.scope.extra)
    (dsLevels : ArenaWF ds.u.levels)
    (dlWF : ArenaWF dl.u.levels)
    (bsPacked : ArenaWF bs.scope.packed) (bsExtra : ArenaWF bs.scope.extra)
    (bsLevels : ArenaWF bs.u.levels)
    (blWF : ArenaWF bl.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i261694505.LeapRefinement.Host.Twin.Bodies.L005_2
      t e ((ds, dl), du) ((bs, bl), bu)).eval
      (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i261694505.LeapRefinement.Host.Twin.Bodies.L005_2
        t e ((ds, dl), du) ((bs, bl), bu)).entry q = ok (out, rest)) :
    nbe.string_schema.Syntax.pi
      nbe.string_schema.matches_schema.closure_10.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      nbe.string_schema.matches_schema.closure_10.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      t e ((ds, dl), du) ((bs, bl), bu) = ok out := by
  let domain := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((ds, dl), du)
  let codomain := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((bs, bl), bu)
  schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i261694505.LeapRefinement.Host.Twin.Bodies.L005_2.eq_body
    (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i261694505.LeapRefinement.Host.Twin.Bodies.L005_2 t e ((ds, dl), du) ((bs, bl), bu))
    to schemaPiBody t e domain codomain
  refine schema_pi_src packed extra ?_ ?_ legal run
  · intro domainExpr q rest out legal run
    dsimp only [domain] at run
    exact nbe.string_schema.matches_schema.closure_10.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
      dsPacked dsExtra dsLevels dlWF legal run
  · intro bodyExpr q rest out legal run
    dsimp only [codomain] at run
    exact nbe.string_schema.matches_schema.closure_10.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
      bsPacked bsExtra bsLevels blWF legal run

/-- Replay the list type constructor check. -/
theorem nbe.string_schema.matches_schema.closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {t ds dl : term.Terms} {decl : env.Decl} {u : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (dsPacked : ArenaWF ds.scope.packed) (dsExtra : ArenaWF ds.scope.extra)
    (dsLevels : ArenaWF ds.u.levels)
    (dlWF : ArenaWF dl.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      (t, decl, (ds, dl)) u).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
        (t, decl, (ds, dl)) u).entry q = ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, decl, (ds, dl)) u = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
  erw [Kernel.nbe.string_schema.matches_schema.closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
  exact nbe.string_schema.Syntax.pi.matches_schema_closure_10_closure_matches_schema_closure_10_closure_1_src
    packed extra dsPacked dsExtra dsLevels dlWF dsPacked dsExtra dsLevels dlWF legal run

/-- Replay the universe-domain and result-type checks of the nil constructor. -/
theorem nbe.string_schema.Syntax.pi.matches_schema_closure_11_closure_matches_schema_closure_11_closure_1_src
    {t : term.Terms} {e : U32}
    {ds dl bs bl : term.Terms} {listDecl : env.Decl} {du bu : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (dsPacked : ArenaWF ds.scope.packed) (dsExtra : ArenaWF ds.scope.extra)
    (dsLevels : ArenaWF ds.u.levels)
    (dlWF : ArenaWF dl.u.levels)
    (bsPacked : ArenaWF bs.scope.packed) (bsExtra : ArenaWF bs.scope.extra)
    (bsArgs : ArenaWF bs.scope.level_args)
    (blWF : ArenaWF bl.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1687637030.LeapRefinement.Host.Twin.Bodies.L007_1
      t e ((ds, dl), du) ((bs, listDecl, bl), bu)).eval
      (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1687637030.LeapRefinement.Host.Twin.Bodies.L007_1
        t e ((ds, dl), du) ((bs, listDecl, bl), bu)).entry q = ok (out, rest)) :
    nbe.string_schema.Syntax.pi
      nbe.string_schema.matches_schema.closure_11.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      nbe.string_schema.matches_schema.closure_11.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      t e ((ds, dl), du) ((bs, listDecl, bl), bu) = ok out := by
  let domain := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((ds, dl), du)
  let codomain := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((bs, listDecl, bl), bu)
  schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1687637030.LeapRefinement.Host.Twin.Bodies.L007_1.eq_body
    (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1687637030.LeapRefinement.Host.Twin.Bodies.L007_1 t e ((ds, dl), du) ((bs, listDecl, bl), bu))
    to schemaPiBody t e domain codomain
  refine schema_pi_src packed extra ?_ ?_ legal run
  · intro domainExpr q rest out legal run
    dsimp only [domain] at run
    exact nbe.string_schema.matches_schema.closure_11.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
      dsPacked dsExtra dsLevels dlWF legal run
  · intro bodyExpr q rest out legal run
    dsimp only [codomain] at run
    exact nbe.string_schema.matches_schema.closure_11.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
      bsPacked bsExtra bsArgs blWF legal run

/-- Replay the nil constructor type check. -/
theorem nbe.string_schema.matches_schema.closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {t ds dl bs bl : term.Terms} {decl listDecl : env.Decl} {u : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (dsPacked : ArenaWF ds.scope.packed) (dsExtra : ArenaWF ds.scope.extra)
    (dsLevels : ArenaWF ds.u.levels)
    (dlWF : ArenaWF dl.u.levels)
    (bsPacked : ArenaWF bs.scope.packed) (bsExtra : ArenaWF bs.scope.extra)
    (bsArgs : ArenaWF bs.scope.level_args)
    (blWF : ArenaWF bl.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      (t, decl, (ds, dl), (bs, listDecl, bl)) u).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
        (t, decl, (ds, dl), (bs, listDecl, bl)) u).entry q = ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, decl, (ds, dl), (bs, listDecl, bl)) u = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
  erw [Kernel.nbe.string_schema.matches_schema.closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
  exact nbe.string_schema.Syntax.pi.matches_schema_closure_11_closure_matches_schema_closure_11_closure_1_src
    packed extra dsPacked dsExtra dsLevels dlWF bsPacked bsExtra bsArgs blWF legal run

/-- Replay the tail and result-type checks of the cons constructor. -/
theorem nbe.string_schema.Syntax.pi.matches_schema_closure_12_closure_1_closure_1_closure_matches_schema_closure_12_closure_1_closure_1_closure_1_src
    {t : term.Terms} {e : U32}
    {ds dl bs bl : term.Terms} {domainDecl bodyDecl : env.Decl} {du bu : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (dsPacked : ArenaWF ds.scope.packed) (dsExtra : ArenaWF ds.scope.extra)
    (dsArgs : ArenaWF ds.scope.level_args)
    (dlWF : ArenaWF dl.u.levels)
    (bsPacked : ArenaWF bs.scope.packed) (bsExtra : ArenaWF bs.scope.extra)
    (bsArgs : ArenaWF bs.scope.level_args)
    (blWF : ArenaWF bl.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1704754456.LeapRefinement.Host.Twin.Bodies.L007_2
      t e ((ds, domainDecl, dl), du) ((bs, bodyDecl, bl), bu)).eval
      (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1704754456.LeapRefinement.Host.Twin.Bodies.L007_2
        t e ((ds, domainDecl, dl), du) ((bs, bodyDecl, bl), bu)).entry q = ok (out, rest)) :
    nbe.string_schema.Syntax.pi
      nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      t e ((ds, domainDecl, dl), du) ((bs, bodyDecl, bl), bu) = ok out := by
  let domain := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((ds, domainDecl, dl), du)
  let codomain := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((bs, bodyDecl, bl), bu)
  schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1704754456.LeapRefinement.Host.Twin.Bodies.L007_2.eq_body
    (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1704754456.LeapRefinement.Host.Twin.Bodies.L007_2 t e ((ds, domainDecl, dl), du) ((bs, bodyDecl, bl), bu))
    to schemaPiBody t e domain codomain
  refine schema_pi_src packed extra ?_ ?_ legal run
  · intro domainExpr q rest out legal run
    dsimp only [domain] at run
    exact nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
      dsPacked dsExtra dsArgs dlWF legal run
  · intro bodyExpr q rest out legal run
    dsimp only [codomain] at run
    exact nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
      bsPacked bsExtra bsArgs blWF legal run

set_option linter.dupNamespace false in
/-- Replay the last two cons constructor type checks. -/
theorem nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {t ls ll : term.Terms} {listDecl : env.Decl} {u e : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (lsPacked : ArenaWF ls.scope.packed) (lsExtra : ArenaWF ls.scope.extra)
    (lsArgs : ArenaWF ls.scope.level_args)
    (llWF : ArenaWF ll.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      (t, (ls, listDecl, ll), u) e).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
        (t, (ls, listDecl, ll), u) e).entry q = ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, (ls, listDecl, ll), u) e = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
  erw [Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
  exact nbe.string_schema.Syntax.pi.matches_schema_closure_12_closure_1_closure_1_closure_matches_schema_closure_12_closure_1_closure_1_closure_1_src
    packed extra lsPacked lsExtra lsArgs llWF lsPacked lsExtra lsArgs llWF legal run

/-- Replay the element and tail checks of the cons constructor. -/
theorem nbe.string_schema.Syntax.pi.matches_schema_closure_12_closure_1_closure_matches_schema_closure_12_closure_1_closure_1_src
    {t : term.Terms} {e : U32}
    {ds bs ls ll : term.Terms} {listDecl : env.Decl} {u : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (dsPacked : ArenaWF ds.scope.packed) (dsExtra : ArenaWF ds.scope.extra)
    (bsPacked : ArenaWF bs.scope.packed) (bsExtra : ArenaWF bs.scope.extra)
    (lsPacked : ArenaWF ls.scope.packed) (lsExtra : ArenaWF ls.scope.extra)
    (lsArgs : ArenaWF ls.scope.level_args)
    (llWF : ArenaWF ll.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i67654926.LeapRefinement.Host.Twin.Bodies.L008_1
      t e ds (bs, (ls, listDecl, ll), u)).eval
      (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i67654926.LeapRefinement.Host.Twin.Bodies.L008_1
        t e ds (bs, (ls, listDecl, ll), u)).entry q = ok (out, rest)) :
    nbe.string_schema.Syntax.pi
      nbe.string_schema.matches_schema.closure_12.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      t e ds (bs, (ls, listDecl, ll), u) = ok out := by
  let domain := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ds
  let codomain := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (bs, (ls, listDecl, ll), u)
  schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i67654926.LeapRefinement.Host.Twin.Bodies.L008_1.eq_body
    (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i67654926.LeapRefinement.Host.Twin.Bodies.L008_1 t e ds (bs, (ls, listDecl, ll), u))
    to schemaPiBody t e domain codomain
  refine schema_pi_src packed extra ?_ ?_ legal run
  · intro domainExpr q rest out legal run
    dsimp only [domain] at run
    exact nbe.string_schema.matches_schema.closure_12.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
      dsPacked dsExtra legal run
  · intro bodyExpr q rest out legal run
    dsimp only [codomain] at run
    exact nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
      bsPacked bsExtra lsPacked lsExtra lsArgs llWF legal run

/-- Replay the cons constructor checks after the universe domain. -/
theorem nbe.string_schema.matches_schema.closure_12.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {t ls ll : term.Terms} {listDecl : env.Decl} {u e : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (lsPacked : ArenaWF ls.scope.packed) (lsExtra : ArenaWF ls.scope.extra)
    (lsArgs : ArenaWF ls.scope.level_args)
    (llWF : ArenaWF ll.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      (t, (ls, listDecl, ll), u) e).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
        (t, (ls, listDecl, ll), u) e).entry q = ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_12.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, (ls, listDecl, ll), u) e = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
  erw [Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
  exact nbe.string_schema.Syntax.pi.matches_schema_closure_12_closure_1_closure_matches_schema_closure_12_closure_1_closure_1_src
    packed extra packed extra packed extra lsPacked lsExtra lsArgs llWF legal run

/-- Replay the universe domain and constructor-body checks of cons. -/
theorem nbe.string_schema.Syntax.pi.matches_schema_closure_12_closure_matches_schema_closure_12_closure_1_src
    {t : term.Terms} {e : U32}
    {ds dl bs ls ll : term.Terms} {listDecl : env.Decl} {du bu : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (dsPacked : ArenaWF ds.scope.packed) (dsExtra : ArenaWF ds.scope.extra)
    (dsLevels : ArenaWF ds.u.levels)
    (dlWF : ArenaWF dl.u.levels)
    (bsPacked : ArenaWF bs.scope.packed) (bsExtra : ArenaWF bs.scope.extra)
    (lsPacked : ArenaWF ls.scope.packed) (lsExtra : ArenaWF ls.scope.extra)
    (lsArgs : ArenaWF ls.scope.level_args)
    (llWF : ArenaWF ll.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i371800572.LeapRefinement.Host.Twin.Bodies.L009_0
      t e ((ds, dl), du) (bs, (ls, listDecl, ll), bu)).eval
      (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i371800572.LeapRefinement.Host.Twin.Bodies.L009_0
        t e ((ds, dl), du) (bs, (ls, listDecl, ll), bu)).entry q = ok (out, rest)) :
    nbe.string_schema.Syntax.pi
      nbe.string_schema.matches_schema.closure_12.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      nbe.string_schema.matches_schema.closure_12.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      t e ((ds, dl), du) (bs, (ls, listDecl, ll), bu) = ok out := by
  let domain := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once ((ds, dl), du)
  let codomain := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (bs, (ls, listDecl, ll), bu)
  schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i371800572.LeapRefinement.Host.Twin.Bodies.L009_0.eq_body
    (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i371800572.LeapRefinement.Host.Twin.Bodies.L009_0 t e ((ds, dl), du) (bs, (ls, listDecl, ll), bu))
    to schemaPiBody t e domain codomain
  refine schema_pi_src packed extra ?_ ?_ legal run
  · intro domainExpr q rest out legal run
    dsimp only [domain] at run
    exact nbe.string_schema.matches_schema.closure_12.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
      dsPacked dsExtra dsLevels dlWF legal run
  · intro bodyExpr q rest out legal run
    dsimp only [codomain] at run
    exact nbe.string_schema.matches_schema.closure_12.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
      bsPacked bsExtra lsPacked lsExtra lsArgs llWF legal run

/-- Replay the cons constructor type check. -/
theorem nbe.string_schema.matches_schema.closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {t ds dl ls ll : term.Terms} {decl listDecl : env.Decl} {u : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (dsPacked : ArenaWF ds.scope.packed) (dsExtra : ArenaWF ds.scope.extra)
    (dsLevels : ArenaWF ds.u.levels)
    (dlWF : ArenaWF dl.u.levels)
    (lsPacked : ArenaWF ls.scope.packed) (lsExtra : ArenaWF ls.scope.extra)
    (lsArgs : ArenaWF ls.scope.level_args)
    (llWF : ArenaWF ll.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      (t, decl, (ds, dl), (ls, listDecl, ll)) u).eval
      (Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
        (t, decl, (ds, dl), (ls, listDecl, ll)) u).entry q = ok (out, rest)) :
    nbe.string_schema.matches_schema.closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, decl, (ds, dl), (ls, listDecl, ll)) u = ok out := by
  erw [Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at run
  erw [Kernel.nbe.string_schema.matches_schema.closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_def]
  exact nbe.string_schema.Syntax.pi.matches_schema_closure_12_closure_matches_schema_closure_12_closure_1_src
    packed extra dsPacked dsExtra dsLevels dlWF packed extra lsPacked lsExtra lsArgs llWF legal run

/-- Replay the domain and codomain checks of String.ofNat. -/
theorem nbe.string_schema.Syntax.pi.matches_schema_closure_8_matches_schema_closure_9_src
    {t : term.Terms} {e : U32}
    {ds bs : term.Terms} {domainDecl bodyDecl : env.Decl}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (dsPacked : ArenaWF ds.scope.packed) (dsExtra : ArenaWF ds.scope.extra)
    (dsArgs : ArenaWF ds.scope.level_args)
    (bsPacked : ArenaWF bs.scope.packed) (bsExtra : ArenaWF bs.scope.extra)
    (bsArgs : ArenaWF bs.scope.level_args)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1499751440.LeapRefinement.Host.Twin.Bodies.L010_0
      t e (ds, domainDecl) (bs, bodyDecl)).eval
      (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1499751440.LeapRefinement.Host.Twin.Bodies.L010_0
        t e (ds, domainDecl) (bs, bodyDecl)).entry q = ok (out, rest)) :
    nbe.string_schema.Syntax.pi
      nbe.string_schema.matches_schema.closure_8.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      nbe.string_schema.matches_schema.closure_9.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      t e (ds, domainDecl) (bs, bodyDecl) = ok out := by
  let domain := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_8.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (ds, domainDecl)
  let codomain := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_9.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (bs, bodyDecl)
  schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1499751440.LeapRefinement.Host.Twin.Bodies.L010_0.eq_body
    (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1499751440.LeapRefinement.Host.Twin.Bodies.L010_0 t e (ds, domainDecl) (bs, bodyDecl))
    to schemaPiBody t e domain codomain
  refine schema_pi_src packed extra ?_ ?_ legal run
  · intro domainExpr q rest out legal run
    dsimp only [domain] at run
    exact nbe.string_schema.matches_schema.closure_8.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
      dsPacked dsExtra dsArgs legal run
  · intro bodyExpr q rest out legal run
    dsimp only [codomain] at run
    exact nbe.string_schema.matches_schema.closure_9.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
      bsPacked bsExtra bsArgs legal run

/-- Replay the domain and codomain checks of String.ofList. -/
theorem nbe.string_schema.Syntax.pi.matches_schema_closure_6_matches_schema_closure_7_src
    {t : term.Terms} {e : U32}
    {ds bs : term.Terms} {listDecl charDecl stringDecl : env.Decl}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra)
    (dsPacked : ArenaWF ds.scope.packed) (dsExtra : ArenaWF ds.scope.extra)
    (dsArgs : ArenaWF ds.scope.level_args)
    (dsLevels : ArenaWF ds.u.levels)
    (bsPacked : ArenaWF bs.scope.packed) (bsExtra : ArenaWF bs.scope.extra)
    (bsArgs : ArenaWF bs.scope.level_args)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1991755084.LeapRefinement.Host.Twin.Bodies.L010_0
      t e (ds, listDecl, charDecl) (bs, stringDecl)).eval
      (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1991755084.LeapRefinement.Host.Twin.Bodies.L010_0
        t e (ds, listDecl, charDecl) (bs, stringDecl)).entry q = ok (out, rest)) :
    nbe.string_schema.Syntax.pi
      nbe.string_schema.matches_schema.closure_6.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      nbe.string_schema.matches_schema.closure_7.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      t e (ds, listDecl, charDecl) (bs, stringDecl) = ok out := by
  let domain := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (ds, listDecl, charDecl)
  let codomain := Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_7.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (bs, stringDecl)
  schema_body Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1991755084.LeapRefinement.Host.Twin.Bodies.L010_0.eq_body
    (Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1991755084.LeapRefinement.Host.Twin.Bodies.L010_0 t e (ds, listDecl, charDecl) (bs, stringDecl))
    to schemaPiBody t e domain codomain
  refine schema_pi_src packed extra ?_ ?_ legal run
  · intro domainExpr q rest out legal run
    dsimp only [domain] at run
    exact nbe.string_schema.matches_schema.closure_6.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
      dsPacked dsExtra dsArgs dsLevels legal run
  · intro bodyExpr q rest out legal run
    dsimp only [codomain] at run
    exact nbe.string_schema.matches_schema.closure_7.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
      bsPacked bsExtra bsArgs legal run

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
    schema_check (nbe.string_schema.matches_schema.closure_2.Insts.CoreOpsFunctionFnTupleShared3DeclBool.call_src
      terms.packed terms.extra levels)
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
        exact nbe.string_schema.Syntax.pi.matches_schema_closure_6_matches_schema_closure_7_src
          terms.packed terms.extra terms.packed terms.extra terms.level_args levels
          terms.packed terms.extra terms.level_args legal ((body_dite_pos yes).symm.trans run)
      · rw [ite_eq_right yes]
        exact (body_lift_ok ((body_dite_neg yes).symm.trans run)).1
    schema_check listCheck
    schema_check (nbe.string_schema.matches_schema.closure_2.Insts.CoreOpsFunctionFnTupleShared3DeclBool.call_src
      terms.packed terms.extra levels)
    obtain ⟨monoNat, mono, run⟩ := body_bind_lift_ok run
    rw [mono, bind_ok]
    by_cases mono : monoNat = true
    all_goals
      first
      | rw [ite_eq_left mono]
        replace run := (body_dite_pos mono).symm.trans run
        schema_check (nbe.string_schema.Syntax.pi.matches_schema_closure_8_matches_schema_closure_9_src
          terms.packed terms.extra terms.packed terms.extra terms.level_args
          terms.packed terms.extra terms.level_args)
      | rw [ite_eq_right mono]
        replace run := (body_dite_neg mono).symm.trans run
      schema_poly (nbe.string_schema.matches_schema.closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
        terms.packed terms.extra terms.packed terms.extra levels levels)
        nbe.string_schema.matches_schema.closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool
        (t, listDecl, t, t)
      schema_poly (nbe.string_schema.matches_schema.closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
        terms.packed terms.extra terms.packed terms.extra levels levels
        terms.packed terms.extra terms.level_args levels)
        nbe.string_schema.matches_schema.closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool
        (t, nilDecl, (t, t), t, listDecl, t)
      schema_poly (nbe.string_schema.matches_schema.closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
        terms.packed terms.extra terms.packed terms.extra levels levels
        terms.packed terms.extra terms.level_args levels)
        nbe.string_schema.matches_schema.closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool
        (t, consDecl, (t, t), t, listDecl, t)
      exact (body_lift_ok run).1
  · rw [ite_eq_right allSafe]
    exact (body_lift_ok ((body_dite_neg allSafe).symm.trans run)).1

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
      exact nbe.string_schema.supported.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionShared0ArcDecl.call_once_src
        (fun fm flat => by rw [unpacked] at flat; cases flat) legal first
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
    | some _ =>
      exact nbe.string_schema.of_list_shape_src wf.packed wf.extra wf.level_args levels
        (fun _ flat => by
          change ev.decls.flat = _ at flat
          rw [unpacked] at flat
          cases flat) legalSchema run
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
