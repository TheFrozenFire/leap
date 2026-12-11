import LeapRefinement.Host.Twin.Program
import Layered.Stateful.EnginePhysFrame
import Layered.Stateful.DeclareNodeP
import Layered.Stateful.ErrorImport
import LeapRefinement.Transfer.Twin.Error

/-!
# Diagnostic import on a legal reply cursor

The expression importer copies terms into the caller’s store. Reading a node uses the
source store’s physical frame. Each write preserves the target’s physical invariants
and backing, so the diagnostic can be imported without losing the caller’s arena frame.
-/

set_option autoImplicit false

namespace Layered.Stateful

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim
open Leap.Host Leap.Host.PureRun Leap.Statement Leap.Refinement.Fixpoint
open Leap.Host.Occurrence (Body MBody)

private theorem importer_level_loop_backing :
    ∀ (todo : alloc.vec.Vec (U32 × Bool)) (i out : error.Importer),
      error.Importer.level_loop todo i = .ok out →
        out.source = i.source ∧ TermsBackingKept i.target out.target := by
  partial_induct error.Importer.level_loop
  intro recur ih todo importer out run
  obtain ⟨⟨entry, todoNext⟩, _, run⟩ := bind_eq_ok run
  cases entry with
  | none =>
    cases Result.ok_injective run
    exact ⟨rfl, by simp [TermsBackingKept]⟩
  | some entry =>
    rcases entry with ⟨level, ready⟩
    obtain ⟨seen, _, run⟩ := bind_eq_ok run
    split at run
    · exact ih todoNext importer out run
    · obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      split at run
      · obtain ⟨node, _, run⟩ := bind_eq_ok run
        obtain ⟨⟨outLevel, universes⟩, levelRun, run⟩ := bind_eq_ok run
        obtain ⟨⟨_, map⟩, _, run⟩ := bind_eq_ok run
        have call : term.Terms.level importer.target node = .ok (outLevel, { importer.target with u := universes }) := by
          unfold term.Terms.level
          rw [levelRun, bind_ok]
          rfl
        obtain ⟨source, backing⟩ := ih todoNext
          { importer with target := { importer.target with u := universes }, levels := map } out run
        exact ⟨source, (terms_level_backing call).2.trans backing⟩
      · obtain ⟨_, _, run⟩ := bind_eq_ok run
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        obtain ⟨todo, _, run⟩ := bind_eq_ok run
        exact ih todo importer out run

private theorem importer_level_backing {i out : error.Importer} {root level : U32}
    (run : error.Importer.level i root = .ok (level, out)) :
    out.source = i.source ∧ TermsBackingKept i.target out.target := by
  unfold error.Importer.level at run
  simp only [lift, bind_ok] at run
  obtain ⟨_, loop, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  exact importer_level_loop_backing _ i out loop


private def DiagnosticImportOK (names : verified_arena.Arena (alloc.sync.Arc Str))
    (src base : term.Terms) (i : error.Importer) : Prop :=
  ImporterOK names src base i ∧ TermsBackingKept base i.target

private theorem DiagnosticImportOK.packed
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {src base : term.Terms} {i : error.Importer}
    (hi : DiagnosticImportOK names src base i) (h : base.scope.hints.packed = none) :
    i.target.scope.hints.packed = none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, packed, _⟩ := hi.2
  exact packed.trans h

private theorem importLevel_frame
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {src base : term.Terms}
    {i i' : error.Importer} {root level : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (srcOK : TermsPhysOK src) (srcNames : TermNamesIn src names)
    (flat : base.u.map.base.flat = none) (hi : DiagnosticImportOK names src base i)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.Importer.level i root
      b.eval b.entry q = .ok ((level, i'), rest)) :
    DiagnosticImportOK names src base i' := by
  have sourceWF : ArenaWF i.source.u.levels := by rw [hi.1.source]; exact srcOK.levels.mem
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, mapFlat, _⟩ := hi.2
  have unpacked : i.target.u.map.base.flat = none :=
    Option.isNone_iff_eq_none.mp (by simpa only [flat, Option.isNone] using mapFlat)
  have call := Leap.Host.Transfer.error.Importer.level_src sourceWF hi.1.target.levels.mem
    (fun fm h => by change i.target.u.map.base.flat = some fm at h; rw [unpacked] at h; cases h) legal run
  exact ⟨importer_level_ok srcNames call hi.1, hi.2.trans (importer_level_backing call).2⟩

private abbrev ImportLevelsArgs := core.slice.iter.Iter U32 × error.Importer × U32 ×
  alloc.vec.Vec (U32 × Bool) × U32 × Bool × U32 × Bool × U32 × U32 ×
  expr_ast.universe_args.UniverseArgs × alloc.vec.Vec U32 × Slice U32 × term.Terms × term.Terms

private theorem importLevels_frame
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {src base : term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    {iter : core.slice.iter.Iter U32} {i : error.Importer}
    {root e e' n n' : U32} {todo : alloc.vec.Vec (U32 × Bool)} {ready ready' : Bool}
    {us : expr_ast.universe_args.UniverseArgs} {imported : alloc.vec.Vec U32} {s : Slice U32}
    {t t' : term.Terms} {out : error.Importer × alloc.vec.Vec U32}
    (srcOK : TermsPhysOK src) (srcNames : TermNamesIn src names)
    (flat : base.u.map.base.flat = none) (hi : DiagnosticImportOK names src base i)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.Importer.expr_loop0_loop0 iter i root todo e ready e' ready' n n' us imported s t t'
      b.eval b.entry q = .ok (out, rest)) :
    DiagnosticImportOK names src base out.1 := by
  dsimp only at run
  rw [Twin.Body.Kernel.error.Importer.expr_loop0_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (args : ImportLevelsArgs) qc result _ =>
      DiagnosticImportOK names src base args.2.1 →
      AllReplies (LegalReply pureSessionProgram.closures o) qc →
      DiagnosticImportOK names src base (result : error.Importer × alloc.vec.Vec U32).1)
    _ ?_ () _ q out rest run hi legal
  intro _ args calls ih start result tail run frame legal
  obtain ⟨it, imp, root, todo, e, ready, e', ready', n, n', us, imported, s, t, t'⟩ := args
  dsimp only at run frame
  obtain ⟨⟨entry, next⟩, _, run⟩ := bind_lift_ok run
  cases entry with
  | none =>
    have done := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective done
    exact frame
  | some l =>
    obtain ⟨⟨_, imp'⟩, mid, step, run⟩ := bind_body_ok run
    have frame' := importLevel_frame srcOK srcNames flat frame legal step
    obtain ⟨pref, cut⟩ := body_prefix _ _ step
    obtain ⟨nextLevels, _, run⟩ := bind_lift_ok run
    exact ih () (next, imp', root, todo, e, ready, e', ready', n, n', us, nextLevels, s, t, t')
      mid result tail (MBody.evalWith_call_ok run) frame' (allReplies_suffix (cut ▸ legal))

set_option maxHeartbeats 1500000 in
-- The importer loop unfolds the generated expression dispatch.
private theorem importExpressionLoop_frame
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {src base : term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {todo : alloc.vec.Vec (U32 × Bool)} {i out : error.Importer} {root : U32} {t : term.Terms}
    (srcOK : TermsPhysOK src) (srcNames : TermNamesIn src names)
    (flat : base.u.map.base.flat = none) (packed : base.scope.hints.packed = none)
    (hi : DiagnosticImportOK names src base i)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.Importer.expr_loop0 todo i root t
      b.eval b.entry q = .ok (out, rest)) :
    DiagnosticImportOK names src base out := by
  dsimp only at run
  rw [Twin.Body.Kernel.error.Importer.expr_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : alloc.vec.Vec (U32 × Bool) × error.Importer × U32 × term.Terms)
      qc (result : error.Importer) _ =>
      DiagnosticImportOK names src base p.2.1 →
      AllReplies (LegalReply pureSessionProgram.closures o) qc →
      DiagnosticImportOK names src base result)
    _ ?_ () _ q out rest run hi legal
  intro _ ⟨pending, imp, root, t⟩ calls ih start result tail run frame legal
  dsimp only at frame run
  obtain ⟨⟨entry, todo⟩, _, run⟩ := bind_lift_ok run
  cases entry with
  | none =>
    have done := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective done
    exact frame
  | some entry =>
    rcases entry with ⟨e, ready⟩
    obtain ⟨cached, _, run⟩ := bind_lift_ok run
    obtain ⟨next, mid, step, run⟩ := MBody.evalWith_bind_ok run
    have post : (match next with
      | .inl (imp, _) => DiagnosticImportOK names src base imp
      | .inr (imp, _, _, _) => DiagnosticImportOK names src base imp) ∧
        AllReplies (LegalReply pureSessionProgram.closures o) mid := by
      by_cases hit : cached = true
      · replace step := (evalWith_dite_pos hit).symm.trans step
        obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok step
        cases Result.ok_injective done
        exact ⟨frame, legal⟩
      · replace step := (evalWith_dite_neg hit).symm.trans step
        obtain ⟨scope, deref, step⟩ := bind_lift_ok step
        change Result.ok imp.source.scope = _ at deref
        cases Result.ok_injective deref
        have wf : TermStoreWF imp.source.scope := by rw [frame.1.source]; exact srcOK.store.terms.store
        obtain ⟨node, readTail, read, step⟩ := bind_body_ok step
        have readEq := Leap.Host.Transfer.scope_backend.Storage.unpack_src
          wf.packed wf.extra wf.level_args wf.nats wf.strs legal read
        have cell := unpack_cellNames srcOK.store (allCellNames_of_termNamesIn srcNames)
          (show scope_backend.Storage.unpack src.scope e = .ok node by simpa only [frame.1.source] using readEq)
        obtain ⟨pref, cut⟩ := body_prefix _ _ read
        have legal := allReplies_suffix (cut ▸ legal)
        obtain ⟨selected, after, select, finish⟩ := MBody.evalWith_bind_ok step
        obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok finish
        have same : selected = next := by
          cases selected <;> exact Result.ok_injective done
        subst next
        by_cases children : ready = true
        · replace select := (evalWith_dite_pos children).symm.trans select
          obtain ⟨nodeResult, nodeTail, rebuild, write⟩ := MBody.evalWith_bind_ok select
          have rebuilt : (match nodeResult with
            | .inl (i, _, nd) => DiagnosticImportOK names src base i ∧ NodeNamesIn (arenaLen names) nd
            | .inr (i, _) => DiagnosticImportOK names src base i) ∧
              AllReplies (LegalReply pureSessionProgram.closures o) nodeTail := by
            cases node <;> dsimp only at rebuild cell
            case «Sort» l =>
              obtain ⟨⟨l', i'⟩, mid, levelRun, done⟩ := bind_body_ok rebuild
              obtain ⟨out, rfl⟩ := MBody.evalWith_lift_ok done
              cases Result.ok_injective out
              obtain ⟨pref, cut⟩ := body_prefix _ _ levelRun
              exact ⟨⟨importLevel_frame srcOK srcNames flat frame legal levelRun, trivial⟩,
                allReplies_suffix (cut ▸ legal)⟩
            case Const nm us =>
              obtain ⟨s₁, _, rebuild⟩ := bind_lift_ok rebuild
              obtain ⟨s₂, _, rebuild⟩ := bind_lift_ok rebuild
              obtain ⟨iter, _, rebuild⟩ := bind_lift_ok rebuild
              obtain ⟨⟨i', args⟩, argsTail, levelsRun, rebuild⟩ := bind_body_ok rebuild
              have readyFrame := importLevels_frame srcOK srcNames flat frame legal levelsRun
              obtain ⟨pref, cut⟩ := body_prefix _ _ levelsRun
              have legalArgs := allReplies_suffix (cut ▸ legal)
              obtain ⟨⟨id, terms⟩, termTail, constRun, done⟩ := bind_body_ok rebuild
              have constEq := Leap.Host.Transfer.term.Terms.constant_unpacked_src
                readyFrame.1.target.store.terms.store readyFrame.1.target.levels.mem
                (readyFrame.packed packed) readyFrame.1.target.store.hints.hintBasesUnpacked legalArgs constRun
              obtain ⟨pref, cut⟩ := body_prefix _ _ constRun
              obtain ⟨out, rfl⟩ := MBody.evalWith_lift_ok done
              obtain ⟨⟨_, memo⟩, _, out⟩ := bind_eq_ok out
              cases Result.ok_injective out
              have kept : TermsBackingKept i'.target terms := by
                unfold term.Terms.constant at constEq
                obtain ⟨_, _, write⟩ := bind_eq_ok constEq
                exact (terms_node_backing write).2
              exact ⟨⟨importer_write_constant_ok readyFrame.1 cell constEq memo, readyFrame.2.trans kept⟩,
                allReplies_suffix (cut ▸ legalArgs)⟩
            all_goals
              obtain ⟨out, rfl⟩ := MBody.evalWith_lift_ok rebuild
              repeat
                first
                | (cases Result.ok_injective out; exact ⟨⟨frame, cell⟩, legal⟩)
                | obtain ⟨_, _, out⟩ := bind_eq_ok out
          cases nodeResult with
          | inl payload =>
            obtain ⟨i', todo', nd⟩ := payload
            have frame := rebuilt.1.1
            obtain ⟨⟨id, terms⟩, outTail, nodeRun, done⟩ := bind_body_ok write
            have nodeEq := Leap.Host.Transfer.term.Terms.node_unpacked_src
              frame.1.target.store.terms.store frame.1.target.levels.mem (frame.packed packed)
              frame.1.target.store.hints.hintBasesUnpacked rebuilt.2 nodeRun
            obtain ⟨pref, cut⟩ := body_prefix _ _ nodeRun
            obtain ⟨out, rfl⟩ := MBody.evalWith_lift_ok done
            obtain ⟨⟨_, memo⟩, _, out⟩ := bind_eq_ok out
            cases Result.ok_injective out
            exact ⟨⟨importer_write_node_ok frame.1 rebuilt.1.2 nodeEq memo,
                frame.2.trans (terms_node_backing nodeEq).2⟩,
              allReplies_suffix (cut ▸ rebuilt.2)⟩
          | inr payload =>
            obtain ⟨out, rfl⟩ := MBody.evalWith_lift_ok write
            cases Result.ok_injective out
            exact rebuilt
        · replace select := (evalWith_dite_neg children).symm.trans select
          obtain ⟨done, rfl⟩ := MBody.evalWith_lift_ok select
          obtain ⟨_, _, done⟩ := bind_eq_ok done
          obtain ⟨_, _, done⟩ := bind_eq_ok done
          obtain ⟨_, _, done⟩ := bind_eq_ok done
          cases Result.ok_injective done
          exact ⟨frame, legal⟩
    cases next with
    | inl next =>
      exact ih () (next.2, next.1, root, t) mid result tail
        (MBody.evalWith_call_ok run) post.1 post.2
    | inr next =>
      exact ih () (next.2.2.1, next.1, next.2.1, next.2.2.2) mid result tail
        (MBody.evalWith_call_ok run) post.1 post.2


private theorem importExpression_frame
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {src base : term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {i out : error.Importer} {root id : U32}
    (srcOK : TermsPhysOK src) (srcNames : TermNamesIn src names)
    (flat : base.u.map.base.flat = none) (packed : base.scope.hints.packed = none)
    (hi : DiagnosticImportOK names src base i)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.Importer.expr i root
      b.eval b.entry q = .ok ((id, out), rest)) :
    DiagnosticImportOK names src base out := by
  dsimp only at run
  rw [Twin.Body.Kernel.error.Importer.expr.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, loop, run⟩ := body_bind_ok run
  obtain ⟨ret, _⟩ := body_lift_ok run
  obtain ⟨_, _, ret⟩ := bind_eq_ok ret
  cases Result.ok_injective ret
  exact importExpressionLoop_frame srcOK srcNames flat packed hi legal loop

private theorem importLocal_frame
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {src base : term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {i out : error.Importer} {decl decl' : error.LocalDeclaration}
    (srcOK : TermsPhysOK src) (srcNames : TermNamesIn src names)
    (flat : base.u.map.base.flat = none) (packed : base.scope.hints.packed = none)
    (hi : DiagnosticImportOK names src base i)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.LocalDeclaration.import_exprs decl i
      b.eval b.entry q = .ok ((decl', out), rest)) :
    DiagnosticImportOK names src base out := by
  dsimp only at run
  rw [Twin.Body.Kernel.error.LocalDeclaration.import_exprs.eq_body] at run
  obtain ⟨⟨ty, typed⟩, mid, tyRun, run⟩ := body_bind_ok run
  have typedOK := importExpression_frame srcOK srcNames flat packed hi legal tyRun
  obtain ⟨pref, cut⟩ := body_prefix _ _ tyRun
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨⟨valued, value⟩, mid', valRun, run⟩ := body_bind_ok run
  have valueOK : DiagnosticImportOK names src base valued ∧
      AllReplies (LegalReply pureSessionProgram.closures o) mid' := by
    generalize h : decl.value = val at valRun
    cases val with
    | none =>
      dsimp only at valRun
      obtain ⟨done, rfl⟩ := body_lift_ok valRun
      cases Result.ok_injective done
      exact ⟨typedOK, legal⟩
    | some e =>
      dsimp only at valRun
      obtain ⟨⟨_, _⟩, _, expr, valRun⟩ := body_bind_ok valRun
      obtain ⟨done, rfl⟩ := body_lift_ok valRun
      cases Result.ok_injective done
      obtain ⟨pref, cut⟩ := body_prefix _ _ expr
      exact ⟨importExpression_frame srcOK srcNames flat packed typedOK legal expr,
        allReplies_suffix (cut ▸ legal)⟩
  generalize h : decl.binder = binder at run
  cases binder with
  | none =>
    dsimp only at run
    obtain ⟨done, _⟩ := body_lift_ok run
    cases Result.ok_injective done
    exact valueOK.1
  | some e =>
    dsimp only at run
    obtain ⟨⟨_, _⟩, _, expr, run⟩ := body_bind_ok run
    obtain ⟨done, _⟩ := body_lift_ok run
    cases Result.ok_injective done
    exact importExpression_frame srcOK srcNames flat packed valueOK.1 valueOK.2 expr

private theorem importLocals_frame
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {src base : term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {i out : error.Importer} {locals locals' : alloc.vec.Vec error.LocalDeclaration}
    {iter : alloc.vec.into_iter.IntoIter error.LocalDeclaration}
    (srcOK : TermsPhysOK src) (srcNames : TermNamesIn src names)
    (flat : base.u.map.base.flat = none) (packed : base.scope.hints.packed = none)
    (hi : DiagnosticImportOK names src base i)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.LocalContext.import_exprs_loop0 iter i locals
      b.eval b.entry q = .ok ((out, locals'), rest)) :
    DiagnosticImportOK names src base out := by
  dsimp only at run
  rw [Twin.Body.Kernel.error.LocalContext.import_exprs_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : alloc.vec.into_iter.IntoIter error.LocalDeclaration ×
      error.Importer × alloc.vec.Vec error.LocalDeclaration) qc
      (out : error.Importer × alloc.vec.Vec error.LocalDeclaration) _ =>
      DiagnosticImportOK names src base p.2.1 →
      AllReplies (LegalReply pureSessionProgram.closures o) qc →
      DiagnosticImportOK names src base out.1)
    _ ?_ () _ q (out, locals') rest run hi legal
  intro _ ⟨iter, imp, locals⟩ calls ih start result tail run frame legal
  dsimp only at run frame
  obtain ⟨⟨entry, iter⟩, _, run⟩ := bind_lift_ok run
  cases entry with
  | none =>
    obtain ⟨done, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective done
    exact frame
  | some decl =>
    obtain ⟨⟨_, imp'⟩, mid, localRun, run⟩ := bind_body_ok run
    have post := importLocal_frame srcOK srcNames flat packed frame legal localRun
    obtain ⟨pref, cut⟩ := body_prefix _ _ localRun
    obtain ⟨next, _, run⟩ := bind_lift_ok run
    exact ih () (iter, imp', next) mid result tail (MBody.evalWith_call_ok run)
      post (allReplies_suffix (cut ▸ legal))

private theorem importLocalContext_frame
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {src base : term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {i out : error.Importer} {ctx ctx' : error.LocalContext}
    (srcOK : TermsPhysOK src) (srcNames : TermNamesIn src names)
    (flat : base.u.map.base.flat = none) (packed : base.scope.hints.packed = none)
    (hi : DiagnosticImportOK names src base i)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.LocalContext.import_exprs ctx i
      b.eval b.entry q = .ok ((ctx', out), rest)) :
    DiagnosticImportOK names src base out := by
  dsimp only at run
  rw [Twin.Body.Kernel.error.LocalContext.import_exprs.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨_, _⟩, _, locals, run⟩ := body_bind_ok run
  have hi := importLocals_frame srcOK srcNames flat packed hi legal locals
  obtain ⟨pref, cut⟩ := body_prefix _ _ locals
  have legal := allReplies_suffix (cut ▸ legal)
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨_, _⟩, _, bound, run⟩ := body_bind_ok run
  obtain ⟨done, _⟩ := body_lift_ok run
  cases Result.ok_injective done
  exact importLocals_frame srcOK srcNames flat packed hi legal bound

set_option hygiene false in
local macro "import_diagnostic_child" transfer:term : tactic => `(tactic| (
  obtain ⟨⟨_, _⟩, _, subrun, run⟩ := body_bind_ok run
  have frame := $transfer srcOK srcNames flat packed frame legal subrun
  obtain ⟨pref, cut⟩ := body_prefix _ _ subrun
  have legal := allReplies_suffix (cut ▸ legal)))

private theorem importException_frame
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {src base : term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {i out : error.Importer} {err err' : error.KernelException}
    (srcOK : TermsPhysOK src) (srcNames : TermNamesIn src names)
    (flat : base.u.map.base.flat = none) (packed : base.scope.hints.packed = none)
    (frame : DiagnosticImportOK names src base i)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.KernelException.import_exprs err i
      b.eval b.entry q = .ok ((err', out), rest)) :
    DiagnosticImportOK names src base out := by
  dsimp only at run
  rw [Twin.Body.Kernel.error.KernelException.import_exprs.eq_body] at run
  cases err <;> dsimp only at run
  case' DeclTypeMismatch decl e =>
    cases decl <;> dsimp only at run
  all_goals
    try import_diagnostic_child importLocalContext_frame
    repeat import_diagnostic_child importExpression_frame
    obtain ⟨done, _⟩ := body_lift_ok run
    first | exact (vis_not_ok done).elim | (cases Result.ok_injective done; exact frame)

private theorem importProvisionals_frame
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {src base : term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {i out : error.Importer} {decls decls' : alloc.vec.Vec declaration.Signature} {idx : Usize}
    (srcOK : TermsPhysOK src) (srcNames : TermNamesIn src names)
    (flat : base.u.map.base.flat = none) (packed : base.scope.hints.packed = none)
    (hi : DiagnosticImportOK names src base i)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.ErrorDiagnostic.import_loop decls i idx
      b.eval b.entry q = .ok ((decls', out), rest)) :
    DiagnosticImportOK names src base out := by
  dsimp only at run
  rw [Twin.Body.Kernel.error.ErrorDiagnostic.import_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : alloc.vec.Vec declaration.Signature × error.Importer × Usize)
      qc (out : alloc.vec.Vec declaration.Signature × error.Importer) _ =>
      DiagnosticImportOK names src base p.2.1 →
      AllReplies (LegalReply pureSessionProgram.closures o) qc →
      DiagnosticImportOK names src base out.2)
    _ ?_ () _ q (decls', out) rest run hi legal
  intro _ ⟨decls, imp, idx⟩ calls ih start result tail run frame legal
  dsimp only at run frame
  by_cases inRange : idx < decls.len
  · replace run := (evalWith_dite_pos inRange).symm.trans run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨_, imp'⟩, mid, expr, run⟩ := bind_body_ok run
    have frame := importExpression_frame srcOK srcNames flat packed frame legal expr
    obtain ⟨pref, cut⟩ := body_prefix _ _ expr
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨_, _, run⟩ := bind_lift_ok run
    exact ih () _ mid result tail (MBody.evalWith_call_ok run) frame (allReplies_suffix (cut ▸ legal))
  · replace run := (evalWith_dite_neg inRange).symm.trans run
    obtain ⟨done, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective done
    exact frame

/-- Importing a diagnostic preserves the caller’s term-store frame and backing. -/
theorem error_import_phys_frameP
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {base out : term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {err err' : error_ast.Error error.Diagnostic}
    (baseOK : TermsPhysOK base) (baseNames : TermNamesIn base names)
    (flat : base.u.map.base.flat = none) (packed : base.scope.hints.packed = none)
    (errOK : ErrorPhysOK err names)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.error.ErrorDiagnostic.import err base
      b.eval b.entry q = .ok ((err', out), rest)) :
    TermsPhysOK out ∧ TermNamesIn out names ∧ TermsPrefix base out ∧ TermsBackingKept base out := by
  dsimp only at run
  rw [Twin.Body.Kernel.error.ErrorDiagnostic.import.eq_body] at run
  obtain ⟨⟨d, back⟩, dEq, run⟩ := body_bind_lift_ok run
  have storage : d.storage = errorStorage err := by
    cases err <;> simp only [error.ErrorDiagnostic.diagnostic_mut] at dEq <;>
      (cases Result.ok_injective dEq; rfl)
  generalize h : d.storage = st at run
  cases st with
  | none =>
    dsimp only at run
    obtain ⟨done, _⟩ := body_lift_ok run
    cases (Prod.mk.inj (Result.ok_injective done)).2
    exact ⟨baseOK, baseNames, Layered.Check.TermsPrefix.refl _, by simp [TermsBackingKept]⟩
  | some st =>
    dsimp only at run
    obtain ⟨srcOK, srcNames⟩ := errOK st (storage.symm.trans h)
    obtain ⟨⟨target, _⟩, mid, take, run⟩ := body_bind_ok run
    obtain ⟨_, _, default, takeRet⟩ := body_bind_ok take
    obtain ⟨takeEq, rfl⟩ := body_lift_ok takeRet
    cases (Prod.mk.inj (Result.ok_injective takeEq)).1
    obtain ⟨pref, cut⟩ := body_prefix _ _ default
    have legal := allReplies_suffix (cut ▸ legal)
    obtain ⟨exprs, _, run⟩ := body_bind_lift_ok run
    obtain ⟨levels, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨_, imp⟩, _, importErr, run⟩ := body_bind_ok run
    have frame : DiagnosticImportOK names st.terms base
        { source := st.terms, target := base, exprs := exprs, levels := levels } :=
      ⟨⟨rfl, baseOK, baseNames, Layered.Check.TermsPrefix.refl _⟩, by simp [TermsBackingKept]⟩
    have frame := importException_frame srcOK srcNames flat packed frame legal importErr
    obtain ⟨pref, cut⟩ := body_prefix _ _ importErr
    have legal := allReplies_suffix (cut ▸ legal)
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨_, imp'⟩, _, prov, run⟩ := body_bind_ok run
    have frame := importProvisionals_frame srcOK srcNames flat packed frame legal prov
    obtain ⟨done, _⟩ := body_lift_ok run
    cases (Prod.mk.inj (Result.ok_injective done)).2
    exact ⟨frame.1.target, frame.1.targetNames, frame.1.grows, frame.2⟩
end Layered.Stateful
