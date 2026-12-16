import Layered.Stateful.EvalPollSimBind
import Layered.Stateful.CallFrames
import Layered.Stateful.DeclareNodeP
import LeapRefinement.Transfer.Twin.TermLevels
import LeapRefinement.Transfer.Twin.ProjectionReplay

/-! Keep the term-store facts needed for source replay while building canonical signatures. -/

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors Layered.Stateful

/-- Physical term-store facts needed when replaying a checker write. -/
structure TermReplayOK (t : term.Terms) : Prop where
  phys : TermsPhysOK t
  universeMap : (alloc.sync.Arc.deref t.u.map.base).flat = none
  hints : HintBasesUnpacked t.scope.hints

theorem TermReplayOK.fromPhys {s : parse.Input} {rows : U32 → Option env.Decl} (h : RepPhysFailed s rows) :
    TermReplayOK s.t := by
  obtain ⟨-, -, -, -, -, -, -, -, map, -⟩ := h.unpacked
  exact ⟨h.terms, map, h.hintBasesUnpacked⟩

private theorem TermReplayOK.transport {t t' : term.Terms} (pre : TermReplayOK t)
    (phys : TermsPhysOK t') (backing : TermsBackingKept t t') : TermReplayOK t' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, map, keep⟩ := backing
  exact ⟨phys, Option.isNone_iff_eq_none.mp (map.trans (Option.isNone_iff_eq_none.mpr pre.universeMap)),
    keep pre.hints⟩

private theorem TermReplayOK.node {t t' : term.Terms} {node : expr_ast.Node} {out : U32}
    (pre : TermReplayOK t) (run : t.node node = Result.ok (out, t')) :
    TermReplayOK t' :=
  pre.transport (terms_node_terms_frame pre.phys run).1 (terms_node_backing run).2

private theorem TermReplayOK.level {t t' : term.Terms} {u : level_ast.Univ} {out : U32}
    (pre : TermReplayOK t) (run : t.level u = Result.ok (out, t')) :
    TermReplayOK t' :=
  pre.transport (terms_level_terms_frame pre.phys run).1 (terms_level_backing run).2

theorem TermReplayOK.node_src {t : term.Terms} {node : expr_ast.Node}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.node t node).eval
      (Twin.Body.Kernel.term.Terms.node t node).entry q = Result.ok (out, rest)) :
    t.node node = Result.ok out ∧ TermReplayOK out.2 := by
  have source := term.Terms.node_src pre.phys.store.terms.store pre.phys.levels.mem legal
    run
  exact ⟨source, pre.node source⟩

/-- Replay level interning during reserved-signature construction. -/
theorem TermReplayOK.level_src {t : term.Terms} {u : level_ast.Univ}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.level t u).eval
      (Twin.Body.Kernel.term.Terms.level t u).entry q = Result.ok (out, rest)) :
    t.level u = Result.ok out ∧ TermReplayOK out.2 := by
  have source := term.Terms.level_src pre.phys.levels.mem
    (fun _ flat => by rw [pre.universeMap] at flat; cases flat) legal run
  exact ⟨source, pre.level source⟩

/-- A returning pure run of `parse::Input::level` on a cursor of legal replies gives the source
equation, for both unpacked and packed inputs. -/
theorem parse.Input.level_src {self : parse.Input} {u : level_ast.Univ} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U32 × parse.Input}
    (hlv : ArenaWF self.t.u.levels)
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.t.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureSessionProgram.closures own) q)
    (run : (Twin.Body.Kernel.parse.Input.level self u).eval
      (Twin.Body.Kernel.parse.Input.level self u).entry q = Result.ok (r, rest)) :
    parse.Input.level self u = Result.ok r := by
  rw [Twin.Body.Kernel.parse.Input.level.eq_body] at run
  cases u with
  | Param nm =>
    obtain ⟨i0, castRun, run⟩ := body_bind_lift_ok run
    obtain ⟨cnt, countRun, run⟩ := body_bind_lift_ok run
    obtain ⟨_, assertRun, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨index, t'⟩, mid, levelRun, run⟩ := body_bind_ok run
    have source := term.Terms.level_src hlv hfm legal levelRun
    unfold parse.Input.level
    dsimp only
    rw [castRun, countRun]
    simp only [bind_ok]
    rw [assertRun, bind_ok, source, bind_ok]
    exact (body_lift_ok run).1
  | Zero | Succ _ | Max _ _ | IMax _ _ =>
    obtain ⟨⟨index, t'⟩, mid, levelRun, run⟩ := body_bind_ok run
    have source := term.Terms.level_src hlv hfm legal levelRun
    unfold parse.Input.level
    rw [source, bind_ok]
    exact (body_lift_ok run).1

/-- The public `node` entry on a legal run is its source equation, for both unpacked and packed
inputs. `Const` and `Proj` cast the name index, read the name count and replay its assertion before
interning the node through `term.Terms.node_src`; every other node interns directly. -/
theorem parse.Input.node_src {self : parse.Input} {node : expr_ast.Node} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U32 × parse.Input}
    (hts : TermStoreWF self.t.scope)
    (hlv : ArenaWF self.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures own) q)
    (run : (Twin.Body.Kernel.parse.Input.node self node).eval
      (Twin.Body.Kernel.parse.Input.node self node).entry q = Result.ok (r, rest)) :
    parse.Input.node self node = Result.ok r := by
  rw [Twin.Body.Kernel.parse.Input.node.eq_body] at run
  cases node
  case Const nm ls =>
    simp only at run
    obtain ⟨s, mid, sRun, run⟩ := body_bind_ok run
    obtain ⟨hs, hmid⟩ := body_lift_ok sRun
    cases Result.ok_injective hs
    cases hmid
    simp only at run
    obtain ⟨i0, castRun, run⟩ := body_bind_lift_ok run
    obtain ⟨cnt, countRun, run⟩ := body_bind_lift_ok run
    obtain ⟨_, assertRun, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨index, t'⟩, mid2, nodeRun, run⟩ := body_bind_ok run
    have source := term.Terms.node_src hts hlv legal nodeRun
    unfold parse.Input.node
    simp only [bind_ok]
    change (do
          let i ← lift (UScalar.cast .Usize nm)
          let i1 ← self.name_count
          massert (i < i1)
          let (i2, t) ← self.t.node (expr_ast.Node.Const nm ls)
          Result.ok (i2, { self with t }) : Result (U32 × parse.Input)) = _
    rw [castRun, countRun]
    simp only [bind_ok]
    rw [assertRun, bind_ok, source, bind_ok]
    exact (body_lift_ok run).1
  case Proj nm ix ex =>
    simp only at run
    obtain ⟨s, mid, sRun, run⟩ := body_bind_ok run
    obtain ⟨hs, hmid⟩ := body_lift_ok sRun
    cases Result.ok_injective hs
    cases hmid
    simp only at run
    obtain ⟨i0, castRun, run⟩ := body_bind_lift_ok run
    obtain ⟨cnt, countRun, run⟩ := body_bind_lift_ok run
    obtain ⟨_, assertRun, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨index, t'⟩, mid2, nodeRun, run⟩ := body_bind_ok run
    have source := term.Terms.node_src hts hlv legal nodeRun
    unfold parse.Input.node
    simp only [bind_ok]
    change (do
          let i ← lift (UScalar.cast .Usize nm)
          let i1 ← self.name_count
          massert (i < i1)
          let (i2, t) ← self.t.node (expr_ast.Node.Proj nm ix ex)
          Result.ok (i2, { self with t }) : Result (U32 × parse.Input)) = _
    rw [castRun, countRun]
    simp only [bind_ok]
    rw [assertRun, bind_ok, source, bind_ok]
    exact (body_lift_ok run).1
  all_goals
    simp only at run
    obtain ⟨s, mid, sRun, run⟩ := body_bind_ok run
    obtain ⟨⟨index, t'⟩, mid2, nodeRun, sRun⟩ := body_bind_ok sRun
    have source := term.Terms.node_src hts hlv legal nodeRun
    obtain ⟨hs, -⟩ := body_lift_ok sRun
    cases Result.ok_injective hs
    simp only at run
    have fin := (body_lift_ok run).1
    unfold parse.Input.node
    simp only [source, bind_ok]
    change (Aeneas.Std.bind (Aeneas.Std.Result.ok (Sum.inr (index, { self with t := t' }) : Sum (expr_ast.Node × U32) (U32 × parse.Input))) _) = _
    rw [bind_ok]
    exact fin

theorem TermReplayOK.succ_src {t : term.Terms} {u : U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.succ t u).eval
      (Twin.Body.Kernel.term.Terms.succ t u).entry q = Result.ok (out, rest)) :
    t.succ u = Result.ok out ∧ TermReplayOK out.2 := by
  have source : t.succ u = Result.ok out :=
    term.Terms.succ_src pre.phys.levels.mem
      (fun _ flat => by rw [pre.universeMap] at flat; cases flat) legal run
  exact ⟨source, pre.level (u := .Succ u) source⟩

/-- Replay `term.Terms.app` under direct term-store and level-arena invariants. -/
theorem term.Terms.app_src {t : term.Terms} {f a : U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF t.scope) (hlevels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.app t f a).eval
      (Twin.Body.Kernel.term.Terms.app t f a).entry q = Result.ok (out, rest)) :
    t.app f a = Result.ok out := by
  rw [Twin.Body.Kernel.term.Terms.app.eq_body] at run
  exact term.Terms.node_src hstore hlevels legal run

private theorem apps_loop_of_inv_src {Inv : term.Terms → Prop}
    (stepInv : ∀ {t : term.Terms} {f a : U32} {out : U32 × term.Terms}
        {o : Option InputId} {q rest : Cursor pureSignature},
      Inv t → AllReplies (LegalReply pureSessionProgram.closures o) q →
      (Twin.Body.Kernel.term.Terms.app t f a).eval
        (Twin.Body.Kernel.term.Terms.app t f a).entry q = Result.ok (out, rest) →
      t.app f a = Result.ok out ∧ Inv out.2)
    {t : term.Terms} {f : U32}
    {iter : core.slice.iter.Iter U32} {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : Inv t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.apps_loop iter t f).eval
      (Twin.Body.Kernel.term.Terms.apps_loop iter t f).entry q = Result.ok (out, rest)) :
    term.Terms.apps_loop iter t f = Result.ok out ∧ Inv out.2 := by
  rw [Twin.Body.Kernel.term.Terms.apps_loop.eq_body] at run
  let spec : (i : Unit) → (core.slice.iter.Iter U32 × term.Terms × U32) →
      Cursor pureSignature → U32 × term.Terms → Cursor pureSignature → Prop :=
    fun _ p q out _ => Inv p.2.1 → AllReplies (LegalReply pureSessionProgram.closures o) q →
      term.Terms.apps_loop p.1 p.2.1 p.2.2 = Result.ok out ∧ Inv out.2
  refine Body.mutual_spec (spec := spec) _ ?_ () (iter, t, f) q out rest run pre legal
  intro _ ⟨iter, t, f⟩ calls ih q out rest run pre legal
  dsimp only at run pre ⊢
  rw [term.Terms.apps_loop.eq_def]
  obtain ⟨⟨next, tail⟩, nextRun, run⟩ := bind_lift_ok run
  rw [nextRun, bind_ok]
  cases next with
  | none =>
    have source := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective source
    exact ⟨rfl, pre⟩
  | some arg =>
    obtain ⟨⟨f', t'⟩, mid, applyRun, run⟩ := bind_body_ok run
    have ⟨source, post⟩ := stepInv pre legal applyRun
    simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
    obtain ⟨_, preApply⟩ := body_prefix _ _ applyRun
    exact ih () (tail, t', f') _ _ _ (MBody.evalWith_call_ok run) post (allReplies_suffix (preApply ▸ legal))

/-- Replay `term.Terms.apps_loop` under direct term-store and level-arena invariants. -/
theorem term.Terms.apps_loop_src {t : term.Terms} {f : U32}
    {iter : core.slice.iter.Iter U32} {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF t.scope) (hlevels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.apps_loop iter t f).eval
      (Twin.Body.Kernel.term.Terms.apps_loop iter t f).entry q = Result.ok (out, rest)) :
    term.Terms.apps_loop iter t f = Result.ok out :=
  (apps_loop_of_inv_src (Inv := fun t => TermStoreWF t.scope ∧ ArenaWF t.u.levels)
    (fun pre legal applyRun => by
      have source := term.Terms.app_src pre.1 pre.2 legal applyRun
      obtain ⟨hu, post⟩ := Layered.Terms.terms_node_spec pre.1 source
      exact ⟨source, post.1, hu.symm ▸ pre.2⟩)
    ⟨hstore, hlevels⟩ legal run).1

/-- Replay `term.Terms.apps` under direct term-store and level-arena invariants. -/
theorem term.Terms.apps_src {t : term.Terms} {f : U32} {args : Slice U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF t.scope) (hlevels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.apps t f args).eval
      (Twin.Body.Kernel.term.Terms.apps t f args).entry q = Result.ok (out, rest)) :
    t.apps f args = Result.ok out := by
  rw [Twin.Body.Kernel.term.Terms.apps.eq_body] at run
  rw [term.Terms.apps.eq_def]
  obtain ⟨_, iter, run⟩ := body_bind_lift_ok run
  rw [iter, bind_ok]
  exact term.Terms.apps_loop_src hstore hlevels legal run

theorem TermReplayOK.app_src {t : term.Terms} {f a : U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.app t f a).eval
      (Twin.Body.Kernel.term.Terms.app t f a).entry q = Result.ok (out, rest)) :
    t.app f a = Result.ok out ∧ TermReplayOK out.2 := by
  rw [Twin.Body.Kernel.term.Terms.app.eq_body] at run
  exact pre.node_src legal run

private theorem TermReplayOK.apps_loop_src {t : term.Terms} {f : U32}
    {iter : core.slice.iter.Iter U32} {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.apps_loop iter t f).eval
      (Twin.Body.Kernel.term.Terms.apps_loop iter t f).entry q = Result.ok (out, rest)) :
    term.Terms.apps_loop iter t f = Result.ok out ∧ TermReplayOK out.2 :=
  apps_loop_of_inv_src (Inv := TermReplayOK) TermReplayOK.app_src pre legal run

theorem TermReplayOK.apps_src {t : term.Terms} {f : U32} {args : Slice U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.apps t f args).eval
      (Twin.Body.Kernel.term.Terms.apps t f args).entry q = Result.ok (out, rest)) :
    t.apps f args = Result.ok out ∧ TermReplayOK out.2 := by
  rw [Twin.Body.Kernel.term.Terms.apps.eq_body] at run
  rw [term.Terms.apps.eq_def]
  obtain ⟨_, iter, run⟩ := body_bind_lift_ok run
  rw [iter, bind_ok]
  exact pre.apps_loop_src legal run

private theorem push_local_fields {en en' : nbe.Engine} {ty i : U32} {value : Option U32}
    (push : en.push_local ty value = Result.ok (i, en')) : en'.t = en.t ∧ en'.env = en.env := by
  unfold nbe.Engine.push_local at push
  iterate 3 obtain ⟨_, _, push⟩ := bind_eq_ok push
  cases Result.ok_injective push
  exact ⟨rfl, rfl⟩

theorem TermReplayOK.local_src {ck : check.Checker} {ty : U32} {value binder : Option U32}
    {out : U32 × check.Checker} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK ck.en.t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.check.Checker.local ck ty value binder).eval
      (Twin.Body.Kernel.check.Checker.local ck ty value binder).entry q = Result.ok (out, rest)) :
    ck.local ty value binder = Result.ok out ∧ TermReplayOK out.2.en.t ∧ out.2.en.env = ck.en.env := by
  rw [Twin.Body.Kernel.check.Checker.local.eq_body] at run
  rw [check.Checker.local.eq_def]
  obtain ⟨⟨i, en⟩, push, run⟩ := body_bind_lift_ok run
  have ⟨terms, env⟩ := push_local_fields push
  have entry : TermReplayOK en.t := terms ▸ pre
  rw [push, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases binder <;> dsimp only at run ⊢
  case' some =>
    obtain ⟨_, append, run⟩ := body_bind_lift_ok run
    erw [append, bind_ok]
  all_goals
    obtain ⟨⟨_, t'⟩, _, node, run⟩ := body_bind_ok run
    have ⟨source, post⟩ := entry.node_src legal node
    rw [source, bind_ok]
    have finish := (body_lift_ok run).1
    cases Result.ok_injective finish
    exact ⟨rfl, post, env⟩

theorem TermReplayOK.free_src {ck : check.Checker} {e : U32}
    {out : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK ck.en.t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.check.Checker.free ck e).eval
      (Twin.Body.Kernel.check.Checker.free ck e).entry q = Result.ok (out, rest)) :
    ck.free e = Result.ok out := by
  rw [Twin.Body.Kernel.check.Checker.free.eq_body] at run
  rw [check.Checker.free.eq_def]
  obtain ⟨store, derefRun, run⟩ := body_bind_lift_ok run
  have storeEq : ck.en.t.scope = store := Result.ok_injective derefRun
  subst store
  rw [derefRun, bind_ok]
  obtain ⟨_, _, view, run⟩ := body_bind_ok run
  let wf := pre.phys.store.terms.store
  rw [scope_backend.Storage.view_node_src wf.packed wf.extra legal view, bind_ok]
  exact (body_lift_ok run).1

theorem TermReplayOK.consecutive_src {ck : check.Checker} {vars : Slice U32}
    {out : Bool} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK ck.en.t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.check.Checker.consecutive ck vars).eval
      (Twin.Body.Kernel.check.Checker.consecutive ck vars).entry q = Result.ok (out, rest)) :
    ck.consecutive vars = Result.ok out := by
  rw [Twin.Body.Kernel.check.Checker.consecutive.eq_body,
    Twin.Body.Kernel.check.Checker.consecutive_loop.eq_body] at run
  rw [check.Checker.consecutive.eq_def]
  let spec (_ : Unit) :
      check.Checker × Slice U32 × term.Terms × nbe.Store × alloc.vec.Vec U32 ×
        alloc.vec.Vec (U32 × Option U32) × alloc.vec.Vec (U32 × U32) × table.Table nbe.V ×
        table.Table nbe.V × alloc.vec.Vec (Option nbe.V) × U32 × Bool × nbe.Known ×
        Option Bool × Bool × nbe.Native × Option U32 × U32 × U32 × U32 × limits.Budget ×
        nbe.reduction.Admission × Bool × U32 × alloc.vec.Vec nbe.reduction.Evaluation ×
        Option U32 × Bool × Option nbe.Failure × Option inductive.Gadgets × Usize →
      Cursor pureSignature → Bool → Cursor pureSignature → Prop :=
    fun p cursor out _ =>
      let (self, vs, t, st, ps, locals, binders, infer, eval, values, scope, unsafeFlag, known, string,
        eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial,
        trials, probe, aborted, failure, gadgets, index) := p
      TermReplayOK t → AllReplies (LegalReply pureSessionProgram.closures o) cursor →
        check.Checker.consecutive_loop self vs t st ps locals binders infer eval values scope unsafeFlag
          known string eager native wanted diagnostic depth depthLimit budget admission whnf trial trials
          probe aborted failure gadgets index = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ ()
    (ck, vars, ck.en.t, ck.en.s, ck.en.params, ck.en.locals, ck.en.local_binders, ck.en.local_infer,
      ck.en.local_eval, ck.en.local_values, ck.en.scope, ck.en.unsafe_, ck.en.known,
      ck.en.string_expansion_supported, ck.en.eager, ck.en.native, ck.en.wanted, ck.en.d, ck.en.depth,
      ck.en.depth_limit, ck.en.budget, ck.en.admission, ck.en.in_whnf, ck.en.first_trial_env,
      ck.en.trial_evals, ck.en.probe, ck.en.aborted, ck.en.failure, ck.gadgets, 1#usize) q out rest run pre legal
  intro _ ⟨self, vs, t, st, ps, locals, binders, infer, eval, values, scope, unsafeFlag, known, string,
    eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial,
    trials, probe, aborted, failure, gadgets, index⟩ _ ih cursor out rest run pre legal
  dsimp only at run pre ⊢
  rw [check.Checker.consecutive_loop.eq_def]
  by_cases inRange : index < vs.len
  · rw [ite_eq_left inRange]
    replace run := (evalWith_dite_pos inRange).symm.trans run
    obtain ⟨_, latest, run⟩ := bind_lift_ok run
    rw [latest, bind_ok]
    obtain ⟨n, _, read, run⟩ := bind_body_ok run
    rw [TermReplayOK.free_src pre legal read, bind_ok]
    obtain ⟨_, preRead⟩ := body_prefix _ _ read
    replace legal := allReplies_suffix (preRead ▸ legal)
    obtain ⟨_, pred, run⟩ := bind_lift_ok run
    obtain ⟨_, previous, run⟩ := bind_lift_ok run
    rw [pred, bind_ok, previous, bind_ok]
    obtain ⟨_, _, read, run⟩ := bind_body_ok run
    rw [TermReplayOK.free_src pre legal read, bind_ok]
    obtain ⟨_, preRead⟩ := body_prefix _ _ read
    replace legal := allReplies_suffix (preRead ▸ legal)
    obtain ⟨n', successor, run⟩ := bind_lift_ok run
    rw [successor, bind_ok]
    by_cases different : (n != n') = true
    · rw [ite_eq_left different]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_pos different).symm.trans run)).1
    rw [ite_eq_right different]
    replace run := (evalWith_dite_neg different).symm.trans run
    obtain ⟨next, increment, run⟩ := bind_lift_ok run
    rw [increment, bind_ok]
    exact ih () (self, vs, t, st, ps, locals, binders, infer, eval, values, scope, unsafeFlag, known,
      string, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial,
      trials, probe, aborted, failure, gadgets, next) _ _ _ (MBody.evalWith_call_ok run) pre legal
  · rw [ite_eq_right inRange]
    exact (MBody.evalWith_lift_ok ((evalWith_dite_neg inRange).symm.trans run)).1

private theorem scope_backend.Storage.free_at_src {s : scope_backend.Storage}
    {e out : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.free_at s e).eval
      (Twin.Body.Kernel.scope_backend.Storage.free_at s e).entry q = Result.ok (out, rest)) :
    s.free_at e = Result.ok out := by
  rw [Twin.Body.Kernel.scope_backend.Storage.free_at.eq_body] at run
  rw [scope_backend.Storage.free_at.eq_def]
  obtain ⟨_, cast, run⟩ := body_bind_lift_ok run
  rw [cast, bind_ok]
  obtain ⟨_, _, read, run⟩ := body_bind_ok run
  erw [arena_index_transfer .PackedNode wf.packed.base legal read, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ read
  exact FixedInputReplay.scope_backend.Storage.free_from_packed_src wf.free_bounds.base (allReplies_suffix (pre ▸ legal)) run

private abbrev RangeMemo :=
  std.collections.hash.map.HashMap (U32 × U32) U32 rustc_hash.FxBuildHasher alloc.alloc.Global

/-- A returning recursive call inside `abstract_range.go`'s body: the call's source equation and its
term-store facts carry the run over to the continuation. -/
private theorem abstract_range_rec_step {Inv : term.Terms → Prop} {o : Option InputId}
    {calls : Unit → term.Terms × U32 × (U32 × U32) × U32 × RangeMemo →
      Core pureSignature (U32 × term.Terms × RangeMemo)}
    {t : term.Terms} {e : U32} {bounds : U32 × U32} {depth : U32} {cache : RangeMemo}
    {k : U32 × term.Terms × RangeMemo → MBody pureSignature Unit
      (fun _ => term.Terms × U32 × (U32 × U32) × U32 × RangeMemo) (fun _ => U32 × term.Terms × RangeMemo)
      (U32 × term.Terms × RangeMemo)}
    {g : U32 × term.Terms × RangeMemo → Result (U32 × term.Terms × RangeMemo)}
    {out : U32 × term.Terms × RangeMemo} {cursor tail : Cursor pureSignature}
    (ih : ∀ x : term.Terms × U32 × (U32 × U32) × U32 × RangeMemo,
      CoreSpec (fun cursor result tail =>
        (∃ pre, cursor = pre ++ tail) ∧
        (Inv x.1 → AllReplies (LegalReply pureSessionProgram.closures o) cursor →
          term.Terms.abstract_range.go x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 = Result.ok result ∧
            Inv result.2.1)) (calls () x))
    (pre : Inv t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) cursor)
    (run : ((MBody.call () (t, e, bounds, depth, cache)).bind k).evalWith calls
      ((MBody.call (In := fun _ => term.Terms × U32 × (U32 × U32) × U32 × RangeMemo)
        (Out := fun _ => U32 × term.Terms × RangeMemo) () (t, e, bounds, depth, cache)).bind k).entry cursor =
        Result.ok (out, tail))
    (next : ∀ i t' cache' mid, Inv t' → AllReplies (LegalReply pureSessionProgram.closures o) mid →
      (k (i, t', cache')).evalWith calls (k (i, t', cache')).entry mid = Result.ok (out, tail) →
        g (i, t', cache') = Result.ok out ∧ Inv out.2.1) :
    Aeneas.Std.bind (term.Terms.abstract_range.go t e bounds depth cache) g = Result.ok out ∧ Inv out.2.1 := by
  obtain ⟨⟨i, t', cache'⟩, mid, call, run⟩ := bind_call_ok run
  obtain ⟨⟨_, preCall⟩, transfer⟩ := ih _ _ _ _ call
  obtain ⟨source, post⟩ := transfer pre legal
  rw [source, bind_ok]
  exact next i t' cache' mid post (allReplies_suffix (preCall ▸ legal)) run

/-- The closing node write of `abstract_range.go`'s body: its source equation, and the term-store facts
of the returned store when the continuation keeps the written store. -/
private theorem abstract_range_node_step {Inv : term.Terms → Prop} {o : Option InputId}
    {calls : Unit → term.Terms × U32 × (U32 × U32) × U32 × RangeMemo →
      Core pureSignature (U32 × term.Terms × RangeMemo)}
    {t : term.Terms} {node : expr_ast.Node}
    {h : U32 × term.Terms → Result (U32 × term.Terms × RangeMemo)}
    {out : U32 × term.Terms × RangeMemo} {cursor tail : Cursor pureSignature}
    (nodeStep : ∀ {t : term.Terms} {node : expr_ast.Node} {out : U32 × term.Terms}
        {q rest : Cursor pureSignature},
      Inv t → AllReplies (LegalReply pureSessionProgram.closures o) q →
      (Twin.Body.Kernel.term.Terms.node t node).eval
        (Twin.Body.Kernel.term.Terms.node t node).entry q = Result.ok (out, rest) →
      t.node node = Result.ok out ∧ Inv out.2)
    (pre : Inv t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) cursor)
    (run : ((MBody.ofBody (I := Unit) (In := fun _ => term.Terms × U32 × (U32 × U32) × U32 × RangeMemo)
        (Out := fun _ => U32 × term.Terms × RangeMemo) (Twin.Body.Kernel.term.Terms.node t node)).bind
          fun a => MBody.lift (h a)).evalWith calls
      ((MBody.ofBody (I := Unit) (In := fun _ => term.Terms × U32 × (U32 × U32) × U32 × RangeMemo)
        (Out := fun _ => U32 × term.Terms × RangeMemo) (Twin.Body.Kernel.term.Terms.node t node)).bind
          fun a => MBody.lift (h a)).entry cursor = Result.ok (out, tail))
    (keep : ∀ a y, h a = Result.ok y → y.2.1 = a.2) :
    Aeneas.Std.bind (t.node node) h = Result.ok out ∧ Inv out.2.1 := by
  obtain ⟨_, _, node, run⟩ := bind_body_ok run
  have ⟨source, post⟩ := nodeStep pre legal node
  have finish := (MBody.evalWith_lift_ok run).1
  rw [source, bind_ok]
  refine ⟨finish, ?_⟩
  rw [keep _ _ finish]
  exact post

set_option hygiene false in
local macro "rangeRec" : tactic => `(tactic|
  (refine abstract_range_rec_step (ih ()) pre legal run fun _ _ _ _ pre legal run => ?_
   simp only [Aeneas.Std.uncurry_apply_pair]))

set_option hygiene false in
local macro "rangeNode" : tactic => `(tactic|
  exact abstract_range_node_step nodeStep pre legal run fun ⟨_, _⟩ _ insert => by
    obtain ⟨_, _, insert⟩ := bind_eq_ok insert
    cases Result.ok_injective insert
    rfl)

private theorem abstract_range_go_of_inv_src {Inv : term.Terms → Prop} {o : Option InputId}
    (invStore : ∀ t, Inv t → TermStoreWF t.scope)
    (nodeStep : ∀ {t : term.Terms} {node : expr_ast.Node} {out : U32 × term.Terms}
        {q rest : Cursor pureSignature},
      Inv t → AllReplies (LegalReply pureSessionProgram.closures o) q →
      (Twin.Body.Kernel.term.Terms.node t node).eval
        (Twin.Body.Kernel.term.Terms.node t node).entry q = Result.ok (out, rest) →
      t.node node = Result.ok out ∧ Inv out.2)
    {t : term.Terms} {e : U32}
    {bounds : U32 × U32} {depth : U32} {cache : RangeMemo} {out : U32 × term.Terms × RangeMemo}
    {q rest : Cursor pureSignature}
    (pre : Inv t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.abstract_range.go t e bounds depth cache).eval
      (Twin.Body.Kernel.term.Terms.abstract_range.go t e bounds depth cache).entry q = Result.ok (out, rest)) :
    term.Terms.abstract_range.go t e bounds depth cache = Result.ok out ∧ Inv out.2.1 := by
  rw [Twin.Body.Kernel.term.Terms.abstract_range.go.eq_body] at run
  let spec : (i : Unit) → (term.Terms × U32 × (U32 × U32) × U32 × RangeMemo) →
      Cursor pureSignature → U32 × term.Terms × RangeMemo → Cursor pureSignature → Prop :=
    fun _ args cursor result tail =>
      (∃ pre, cursor = pre ++ tail) ∧
      (Inv args.1 → AllReplies (LegalReply pureSessionProgram.closures o) cursor →
        term.Terms.abstract_range.go args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2 = Result.ok result ∧
          Inv result.2.1)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (t, e, bounds, depth, cache) q out rest run).2 pre legal
  intro _ ⟨t, e, ⟨lo, hi⟩, depth, cache⟩ calls ih cursor out tail run
  refine ⟨member_prefix (fun i a q v m call => (ih i a q v m call).1) _ _ run, ?_⟩
  intro pre legal
  dsimp only at run pre ⊢
  rw [term.Terms.abstract_range.go.eq_def]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨s, derefRun, run⟩ := bind_lift_ok run
  have same : t.scope = s := Result.ok_injective derefRun
  subst s
  rw [derefRun, bind_ok]
  let wf := invStore t pre
  obtain ⟨bound, _, free, run⟩ := bind_body_ok run
  rw [scope_backend.Storage.free_at_src wf legal free, bind_ok]
  obtain ⟨_, preFree⟩ := body_prefix _ _ free
  replace legal := allReplies_suffix (preFree ▸ legal)
  by_cases closed : bound ≤ lo
  · rw [ite_eq_left closed]
    have finish := (MBody.evalWith_lift_ok ((evalWith_dite_pos closed).symm.trans run)).1
    cases Result.ok_injective finish
    exact ⟨rfl, pre⟩
  rw [ite_eq_right closed]
  replace run := (evalWith_dite_neg closed).symm.trans run
  obtain ⟨hit, get, run⟩ := bind_lift_ok run
  rw [get, bind_ok]
  cases hit
  all_goals dsimp only at run ⊢
  case some _ =>
    have finish := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective finish
    exact ⟨rfl, pre⟩
  case none =>
    obtain ⟨s, derefRun, run⟩ := bind_lift_ok run
    have same : t.scope = s := Result.ok_injective derefRun
    subst s
    simp only [bind_ok]
    obtain ⟨node, _, view, run⟩ := bind_body_ok run
    erw [scope_backend.Storage.view_node_src wf.packed wf.extra legal view, bind_ok]
    obtain ⟨_, preView⟩ := body_prefix _ _ view
    replace legal := allReplies_suffix (preView ▸ legal)
    clear wf
    cases node <;> dsimp only at run ⊢
    all_goals try
      have finish := (MBody.evalWith_lift_ok run).1
      cases Result.ok_injective finish
      exact ⟨rfl, pre⟩
    case Free i =>
      by_cases eligible : i ≤ hi
      · rw [ite_eq_left eligible]
        replace run := (evalWith_dite_pos eligible).symm.trans run
        obtain ⟨_, offset, run⟩ := bind_lift_ok run
        obtain ⟨_, add, run⟩ := bind_lift_ok run
        obtain ⟨_, index, run⟩ := bind_lift_ok run
        rw [offset, bind_ok, add, bind_ok, index, bind_ok]
        rangeNode
      · rw [ite_eq_right eligible]
        have finish := (MBody.evalWith_lift_ok ((evalWith_dite_neg eligible).symm.trans run)).1
        cases Result.ok_injective finish
        exact ⟨rfl, pre⟩
    case App =>
      rangeRec
      rangeRec
      rangeNode
    case Lam | Pi =>
      rangeRec
      obtain ⟨_, add, run⟩ := bind_lift_ok run
      obtain ⟨_, index, run⟩ := bind_lift_ok run
      rw [add, bind_ok, index, bind_ok]
      rangeRec
      rangeNode
    case Let =>
      rangeRec
      rangeRec
      obtain ⟨_, add, run⟩ := bind_lift_ok run
      obtain ⟨_, index, run⟩ := bind_lift_ok run
      rw [add, bind_ok, index, bind_ok]
      rangeRec
      rangeNode
    case Proj =>
      rangeRec
      rangeNode

/-- Replay `term.Terms.abstract_range.go` under direct term-store and level-arena invariants. -/
theorem term.Terms.abstract_range.go_src {t : term.Terms} {e : U32}
    {bounds : U32 × U32} {depth : U32}
    {cache : std.collections.hash.map.HashMap (U32 × U32) U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {out : U32 × term.Terms × std.collections.hash.map.HashMap (U32 × U32) U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF t.scope) (hlevels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.abstract_range.go t e bounds depth cache).eval
      (Twin.Body.Kernel.term.Terms.abstract_range.go t e bounds depth cache).entry q = Result.ok (out, rest)) :
    term.Terms.abstract_range.go t e bounds depth cache = Result.ok out :=
  (abstract_range_go_of_inv_src (Inv := fun t => TermStoreWF t.scope ∧ ArenaWF t.u.levels)
    (fun _ h => h.1)
    (fun pre legal node => by
      have source := term.Terms.node_src pre.1 pre.2 legal node
      obtain ⟨hu, post⟩ := Layered.Terms.terms_node_spec pre.1 source
      exact ⟨source, post.1, hu.symm ▸ pre.2⟩)
    ⟨hstore, hlevels⟩ legal run).1

/-- Replay `term.Terms.abstract_range` under direct term-store and level-arena invariants. -/
theorem term.Terms.abstract_range_src {t : term.Terms} {e lo hi : U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF t.scope) (hlevels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.abstract_range t e lo hi).eval
      (Twin.Body.Kernel.term.Terms.abstract_range t e lo hi).entry q = Result.ok (out, rest)) :
    t.abstract_range e lo hi = Result.ok out := by
  rw [Twin.Body.Kernel.term.Terms.abstract_range.eq_body] at run
  rw [term.Terms.abstract_range.eq_def]
  obtain ⟨_, defaultRun, run⟩ := body_bind_lift_ok run
  rw [defaultRun, bind_ok]
  obtain ⟨⟨_, _, _⟩, _, go, run⟩ := body_bind_ok run
  rw [term.Terms.abstract_range.go_src hstore hlevels legal go, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  exact (body_lift_ok run).1

private theorem TermReplayOK.abstract_range_go_src {t : term.Terms} {e : U32}
    {bounds : U32 × U32} {depth : U32} {cache : RangeMemo} {out : U32 × term.Terms × RangeMemo}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.abstract_range.go t e bounds depth cache).eval
      (Twin.Body.Kernel.term.Terms.abstract_range.go t e bounds depth cache).entry q = Result.ok (out, rest)) :
    term.Terms.abstract_range.go t e bounds depth cache = Result.ok out ∧ TermReplayOK out.2.1 :=
  abstract_range_go_of_inv_src (Inv := TermReplayOK)
    (fun _ h => h.phys.store.terms.store) TermReplayOK.node_src pre legal run

theorem TermReplayOK.abstract_range_src {t : term.Terms} {e lo hi : U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.abstract_range t e lo hi).eval
      (Twin.Body.Kernel.term.Terms.abstract_range t e lo hi).entry q = Result.ok (out, rest)) :
    t.abstract_range e lo hi = Result.ok out ∧ TermReplayOK out.2 := by
  rw [Twin.Body.Kernel.term.Terms.abstract_range.eq_body] at run
  rw [term.Terms.abstract_range.eq_def]
  obtain ⟨_, defaultRun, run⟩ := body_bind_lift_ok run
  rw [defaultRun, bind_ok]
  obtain ⟨⟨_, _, _⟩, _, go, run⟩ := body_bind_ok run
  have ⟨source, post⟩ := pre.abstract_range_go_src legal go
  simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
  have finish := (body_lift_ok run).1
  cases Result.ok_injective finish
  exact ⟨rfl, post⟩

theorem TermReplayOK.named_const_src {ck : check.Checker} {nm : Str} {us : Slice U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF ck.en.env.names) (unpackedNames : ck.en.env.name_map.flat = none)
    (unpackedDecls : ck.en.env.decls.flat = none)
    (pre : TermReplayOK ck.en.t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.check.Checker.named_const ck nm us).eval
      (Twin.Body.Kernel.check.Checker.named_const ck nm us).entry q = Result.ok (out, rest)) :
    ck.named_const nm us = Result.ok out ∧ TermReplayOK out.2.en.t ∧ out.2.en.env = ck.en.env := by
  obtain ⟨source, _, _, _⟩ := check.Checker.named_const_flat_src names
    (fun fm flat => by change ck.en.env.name_map.flat = some fm at flat; rw [unpackedNames] at flat; cases flat)
    (fun fm flat => by change ck.en.env.decls.flat = some fm at flat; rw [unpackedDecls] at flat; cases flat)
    pre.phys.store.terms.store pre.phys.levels.mem legal run
  refine ⟨source, ?_⟩
  rw [check.Checker.named_const.eq_def] at source
  obtain ⟨resolved, _, source⟩ := bind_eq_ok source
  cases resolved with
  | Err err =>
    cases Result.ok_injective source
    exact ⟨pre, rfl⟩
  | Ok resolved =>
    obtain ⟨row, _, source⟩ := bind_eq_ok source
    cases row with
    | Err err =>
      cases Result.ok_injective source
      exact ⟨pre, rfl⟩
    | Ok row =>
      obtain ⟨⟨index, t⟩, constant, source⟩ := bind_eq_ok source
      cases Result.ok_injective source
      rw [term.Terms.constant.eq_def] at constant
      obtain ⟨_, _, node⟩ := bind_eq_ok constant
      exact ⟨pre.node node, rfl⟩

theorem TermReplayOK.bind_loop0_src {self : check.Checker} {iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)} {t : term.Terms} {ev :
    env.Environment} {ctx : synthetic.Context} {st : nbe.Store} {params : alloc.vec.Vec U32} {locals :
    alloc.vec.Vec (U32 × Option U32)} {binders : alloc.vec.Vec (U32 × U32)} {infer : table.Table nbe.V} {evCache
    : table.Table nbe.V} {values : alloc.vec.Vec (Option nbe.V)} {scope : U32} {unsafeFlag : Bool} {known :
    nbe.Known} {strings : Option Bool} {eager : Bool} {native : nbe.Native} {wanted : Option U32} {diagnostic :
    U32} {depth : U32} {depthLimit : U32} {budget : limits.Budget} {admission : nbe.reduction.Admission} {whnf :
    Bool} {trial : U32} {trials : alloc.vec.Vec nbe.reduction.Evaluation} {probe : Option U32} {aborted : Bool}
    {failure : Option nbe.Failure} {gadgets : Option inductive.Gadgets} {body : U32} {lam : Bool} {first : U32}
    {last : U32} {firstRaw : U32} {lastRaw : U32} {lo : U32}
    {out : term.Terms × U32} {owner : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK t) (legal : AllReplies (LegalReply pureSessionProgram.closures owner) q)
    (run : (Twin.Body.Kernel.check.Checker.bind_loop0 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials probe aborted failure
        gadgets body lam first last firstRaw lastRaw lo).eval
      (Twin.Body.Kernel.check.Checker.bind_loop0 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials probe aborted failure
        gadgets body lam first last firstRaw lastRaw lo).entry q = Result.ok (out, rest)) :
    check.Checker.bind_loop0 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials probe aborted failure
        gadgets body lam first last firstRaw lastRaw lo = Result.ok out ∧ TermReplayOK out.1 := by
  rw [Twin.Body.Kernel.check.Checker.bind_loop0.eq_body] at run
  let spec (_ : Unit) : (check.Checker × core.iter.adapters.rev.Rev (core.ops.range.Range U32) × term.Terms × env.Environment ×
      synthetic.Context × nbe.Store × alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Option U32) × alloc.vec.Vec (U32
      × U32) × table.Table nbe.V × table.Table nbe.V × alloc.vec.Vec (Option nbe.V) × U32 × Bool × nbe.Known ×
      Option Bool × Bool × nbe.Native × Option U32 × U32 × U32 × U32 × limits.Budget × nbe.reduction.Admission ×
      Bool × U32 × alloc.vec.Vec nbe.reduction.Evaluation × Option U32 × Bool × Option nbe.Failure × Option
      inductive.Gadgets × U32 × Bool × U32 × U32 × U32 × U32 × U32) →
      Cursor pureSignature → term.Terms × U32 → Cursor pureSignature → Prop :=
    fun p cursor out tail =>
      let (self, iter, t, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag, known,
      strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial, trials,
      probe, aborted, failure, gadgets, body, lam, first, last, firstRaw, lastRaw, lo) := p
      (∃ front, cursor = front ++ tail) ∧
        (TermReplayOK t → AllReplies (LegalReply pureSessionProgram.closures owner) cursor →
          check.Checker.bind_loop0 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials probe aborted failure
        gadgets body lam first last firstRaw lastRaw lo = Result.ok out ∧ TermReplayOK out.1)
  exact (Body.mutual_spec (spec := spec) _ (by
    intro _ ⟨self, iter, t, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag, known,
    strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial, trials,
    probe, aborted, failure, gadgets, body, lam, first, last, firstRaw, lastRaw, lo⟩ callCore ih cursor out rest run
    refine ⟨member_prefix (fun i a q v m call => (ih i a q v m call).1) _ _ run, ?_⟩
    intro pre legal
    dsimp only at run pre ⊢
    rw [check.Checker.bind_loop0.eq_def]
    obtain ⟨⟨next, iter'⟩, pop, run⟩ := bind_lift_ok run
    rw [pop, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases next with
    | none =>
      have finish := (MBody.evalWith_lift_ok run).1
      cases Result.ok_injective finish
      exact ⟨rfl, pre⟩
    | some i =>
      obtain ⟨_, localsRun, run⟩ := bind_lift_ok run
      obtain ⟨_, cast, run⟩ := bind_lift_ok run
      obtain ⟨⟨ty, _⟩, index, run⟩ := bind_lift_ok run
      simp only [localsRun, cast, index, bind_ok, Aeneas.Std.uncurry_apply_pair]
      obtain ⟨⟨domainTerms, domain⟩, mid, openDomain, run⟩ := MBody.evalWith_bind_ok run
      have ⟨domainSource, opened⟩ :
          (if i > lo then do
            let hi ← lift (U32.wrapping_sub i 1#u32)
            let (ty', t') ← t.abstract_range ty lo hi
            Result.ok (t', ty')
          else Result.ok (t, ty)) = Result.ok (domainTerms, domain) ∧ TermReplayOK domainTerms := by
        by_cases needsOpening : i > lo
        · rw [ite_eq_left needsOpening]
          replace openDomain := (evalWith_dite_pos needsOpening).symm.trans openDomain
          obtain ⟨_, upper, openDomain⟩ := bind_lift_ok openDomain
          rw [upper, bind_ok]
          obtain ⟨⟨_, _⟩, _, abstract, openDomain⟩ := bind_body_ok openDomain
          have ⟨source, post⟩ := pre.abstract_range_src legal abstract
          simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
          have finish := (MBody.evalWith_lift_ok openDomain).1
          cases Result.ok_injective finish
          exact ⟨rfl, post⟩
        · rw [ite_eq_right needsOpening]
          have finish := (MBody.evalWith_lift_ok ((evalWith_dite_neg needsOpening).symm.trans openDomain)).1
          cases Result.ok_injective finish
          exact ⟨rfl, pre⟩
      simp only [domainSource, bind_ok, Aeneas.Std.uncurry_apply_pair]
      obtain ⟨_, beforeDomain⟩ := member_prefix
        (fun i a q v m call => (ih i a q v m call).1) _ _ openDomain
      replace legal := allReplies_suffix (beforeDomain ▸ legal)
      obtain ⟨_, shape, run⟩ := bind_lift_ok run
      rw [shape, bind_ok]
      obtain ⟨⟨nextBody, nextTerms⟩, _, node, run⟩ := bind_body_ok run
      have ⟨source, post⟩ := opened.node_src legal node
      simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
      obtain ⟨_, beforeNode⟩ := body_prefix _ _ node
      exact (ih () (self, iter', nextTerms, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag,
      known, strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial,
      trials, probe, aborted, failure, gadgets, nextBody, lam, first, last, firstRaw, lastRaw, lo) _ _ _ (MBody.evalWith_call_ok run)).2 post
        (allReplies_suffix (beforeNode ▸ legal))) () (self, iter, t, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag, known,
      strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial, trials,
      probe, aborted, failure, gadgets, body, lam, first, last, firstRaw, lastRaw, lo) q out rest run).2 pre legal

theorem TermReplayOK.bind_loop1_of_abstract_src {self : check.Checker} {iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)} {t : term.Terms} {ev :
    env.Environment} {ctx : synthetic.Context} {st : nbe.Store} {params : alloc.vec.Vec U32} {locals :
    alloc.vec.Vec (U32 × Option U32)} {binders : alloc.vec.Vec (U32 × U32)} {infer : table.Table nbe.V} {evCache
    : table.Table nbe.V} {values : alloc.vec.Vec (Option nbe.V)} {scope : U32} {unsafeFlag : Bool} {known :
    nbe.Known} {strings : Option Bool} {eager : Bool} {native : nbe.Native} {wanted : Option U32} {diagnostic :
    U32} {depth : U32} {depthLimit : U32} {budget : limits.Budget} {admission : nbe.reduction.Admission} {whnf :
    Bool} {trial : U32} {trials : alloc.vec.Vec nbe.reduction.Evaluation} {probe : Option U32} {aborted : Bool}
    {failure : Option nbe.Failure} {body : U32} {lam : Bool}
    {out : term.Terms × U32} {owner : Option InputId} {q rest : Cursor pureSignature}
    (abstractSrc : ∀ {a : term.Terms} {body var depth : U32} {out : U32 × term.Terms}
        {q rest : Cursor pureSignature}, TermReplayOK a →
      AllReplies (LegalReply pureSessionProgram.closures owner) q →
      (Twin.Body.Kernel.term.Terms.abstract_free a body var depth).eval
        (Twin.Body.Kernel.term.Terms.abstract_free a body var depth).entry q = Result.ok (out, rest) →
      a.abstract_free body var depth = Result.ok out ∧ TermReplayOK out.2)
    (pre : TermReplayOK t) (legal : AllReplies (LegalReply pureSessionProgram.closures owner) q)
    (run : (Twin.Body.Kernel.check.Checker.bind_loop1 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials probe aborted failure
        body lam).eval
      (Twin.Body.Kernel.check.Checker.bind_loop1 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials probe aborted failure
        body lam).entry q = Result.ok (out, rest)) :
    check.Checker.bind_loop1 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials probe aborted failure
        body lam = Result.ok out ∧ TermReplayOK out.1 := by
  rw [Twin.Body.Kernel.check.Checker.bind_loop1.eq_body] at run
  let spec (_ : Unit) : (check.Checker × core.iter.adapters.rev.Rev (core.slice.iter.Iter U32) × term.Terms × env.Environment ×
      synthetic.Context × nbe.Store × alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Option U32) × alloc.vec.Vec (U32
      × U32) × table.Table nbe.V × table.Table nbe.V × alloc.vec.Vec (Option nbe.V) × U32 × Bool × nbe.Known ×
      Option Bool × Bool × nbe.Native × Option U32 × U32 × U32 × U32 × limits.Budget × nbe.reduction.Admission ×
      Bool × U32 × alloc.vec.Vec nbe.reduction.Evaluation × Option U32 × Bool × Option nbe.Failure × U32 × Bool) →
      Cursor pureSignature → term.Terms × U32 → Cursor pureSignature → Prop :=
    fun p cursor out tail =>
      let (self, iter, t, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag, known,
      strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial, trials,
      probe, aborted, failure, body, lam) := p
      (∃ front, cursor = front ++ tail) ∧
        (TermReplayOK t → AllReplies (LegalReply pureSessionProgram.closures owner) cursor →
          check.Checker.bind_loop1 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials probe aborted failure
        body lam = Result.ok out ∧ TermReplayOK out.1)
  exact (Body.mutual_spec (spec := spec) _ (by
    intro _ ⟨self, iter, t, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag, known,
    strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial, trials,
    probe, aborted, failure, body, lam⟩ callCore ih cursor out rest run
    refine ⟨member_prefix (fun i a q v m call => (ih i a q v m call).1) _ _ run, ?_⟩
    intro pre legal
    dsimp only at run pre ⊢
    rw [check.Checker.bind_loop1.eq_def]
    obtain ⟨⟨next, iter'⟩, pop, run⟩ := bind_lift_ok run
    rw [pop, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases next with
    | none =>
      have finish := (MBody.evalWith_lift_ok run).1
      cases Result.ok_injective finish
      exact ⟨rfl, pre⟩
    | some e =>
      dsimp only at run ⊢
      obtain ⟨store, derefRun, run⟩ := bind_lift_ok run
      have storeEq : store = t.scope := (Result.ok_injective derefRun).symm
      subst store
      rw [derefRun, bind_ok]
      obtain ⟨view, _, inspect, run⟩ := bind_body_ok run
      have wf := pre.phys.store.terms.store
      erw [scope_backend.Storage.view_node_src wf.packed wf.extra legal inspect, bind_ok]
      obtain ⟨_, preInspect⟩ := body_prefix _ _ inspect
      replace legal := allReplies_suffix (preInspect ▸ legal)
      cases view <;> dsimp only at run ⊢
      all_goals try (have failed := (MBody.evalWith_lift_ok run).1; simp [fail] at failed)
      obtain ⟨⟨openedBody, openedTerms⟩, _, abstract, run⟩ := bind_body_ok run
      have ⟨source, opened⟩ := abstractSrc pre legal abstract
      simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
      obtain ⟨_, preAbstract⟩ := body_prefix _ _ abstract
      replace legal := allReplies_suffix (preAbstract ▸ legal)
      obtain ⟨_, localsRun, run⟩ := bind_lift_ok run
      obtain ⟨_, cast, run⟩ := bind_lift_ok run
      obtain ⟨⟨ty, _⟩, index, run⟩ := bind_lift_ok run
      obtain ⟨_, shape, run⟩ := bind_lift_ok run
      simp only [localsRun, cast, index, shape, bind_ok, Aeneas.Std.uncurry_apply_pair]
      obtain ⟨⟨nextBody, nextTerms⟩, _, node, run⟩ := bind_body_ok run
      have ⟨source, post⟩ := opened.node_src legal node
      simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
      obtain ⟨_, beforeNode⟩ := body_prefix _ _ node
      exact (ih () (self, iter', nextTerms, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag,
      known, strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial,
      trials, probe, aborted, failure, nextBody, lam) _ _ _ (MBody.evalWith_call_ok run)).2 post
        (allReplies_suffix (beforeNode ▸ legal))) () (self, iter, t, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag, known,
      strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial, trials,
      probe, aborted, failure, body, lam) q out rest run).2 pre legal

private theorem sourceBindInv {A B : Type} {step : Result A} {next : A → Result B}
    {a : A} {b : B} {P : A → Prop} {Q : B → Prop}
    (hStep : step = Result.ok a ∧ P a) (hNext : P a → next a = Result.ok b ∧ Q b) :
    Aeneas.Std.bind step next = Result.ok b ∧ Q b := by
  rw [hStep.1, bind_ok]
  exact hNext hStep.2

private def BoundCheckerOK (start : check.Checker) (out : U32 × check.Checker) : Prop :=
  TermReplayOK out.2.en.t ∧ out.2.en.env = start.en.env

private def BoundChoiceOK (start : check.Checker) (out : Sum Unit (U32 × check.Checker)) : Prop :=
  match out with
  | .inl _ => True
  | .inr out => BoundCheckerOK start out

theorem TermReplayOK.bind_of_abstract_src {ck : check.Checker} {vars : Slice U32} {body : U32}
    {lam : Bool} {out : U32 × check.Checker} {owner : Option InputId} {q rest : Cursor pureSignature}
    (abstractSrc : ∀ {a : term.Terms} {body var depth : U32} {out : U32 × term.Terms}
        {q rest : Cursor pureSignature}, TermReplayOK a →
      AllReplies (LegalReply pureSessionProgram.closures owner) q →
      (Twin.Body.Kernel.term.Terms.abstract_free a body var depth).eval
        (Twin.Body.Kernel.term.Terms.abstract_free a body var depth).entry q = Result.ok (out, rest) →
      a.abstract_free body var depth = Result.ok out ∧ TermReplayOK out.2)
    (pre : TermReplayOK ck.en.t) (legal : AllReplies (LegalReply pureSessionProgram.closures owner) q)
    (run : (Twin.Body.Kernel.check.Checker.bind ck vars body lam).eval
      (Twin.Body.Kernel.check.Checker.bind ck vars body lam).entry q = Result.ok (out, rest)) :
    ck.bind vars body lam = Result.ok out ∧ BoundCheckerOK ck out := by
  rw [Twin.Body.Kernel.check.Checker.bind.eq_body] at run
  rw [check.Checker.bind.eq_def]
  obtain ⟨first, getFirst, run⟩ := body_bind_lift_ok run
  obtain ⟨last, getLast, run⟩ := body_bind_lift_ok run
  rw [getFirst, bind_ok, getLast, bind_ok]
  obtain ⟨choice, _, select, run⟩ := body_bind_ok run
  obtain ⟨_, preSelect⟩ := body_prefix _ _ select
  refine sourceBindInv (a := choice) (P := BoundChoiceOK ck) ?_ ?_
  · cases first with
    | none =>
      have finish := (body_lift_ok select).1
      cases Result.ok_injective finish
      exact ⟨rfl, trivial⟩
    | some first =>
      dsimp only at select ⊢
      obtain ⟨fast, _, build, wrap⟩ := body_bind_ok select
      refine sourceBindInv (a := fast) (P := BoundChoiceOK ck) ?_ ?_
      · cases last with
        | none =>
          have finish := (body_lift_ok build).1
          cases Result.ok_injective finish
          exact ⟨rfl, trivial⟩
        | some last =>
          dsimp only at build ⊢
          obtain ⟨yes, _, test, build⟩ := body_bind_ok build
          rw [pre.consecutive_src legal test, bind_ok]
          by_cases contiguous : yes = true
          · rw [ite_eq_left contiguous]
            replace build := (body_dite_pos contiguous).symm.trans build
            obtain ⟨_, before⟩ := body_prefix _ _ test
            replace legal := allReplies_suffix (before ▸ legal)
            obtain ⟨_, _, read, build⟩ := body_bind_ok build
            rw [pre.free_src legal read, bind_ok]
            obtain ⟨_, before⟩ := body_prefix _ _ read
            replace legal := allReplies_suffix (before ▸ legal)
            obtain ⟨_, _, read, build⟩ := body_bind_ok build
            rw [pre.free_src legal read, bind_ok]
            obtain ⟨_, before⟩ := body_prefix _ _ read
            replace legal := allReplies_suffix (before ▸ legal)
            obtain ⟨⟨_, _⟩, _, abstractRange, build⟩ := body_bind_ok build
            have ⟨source, opened⟩ := pre.abstract_range_src legal abstractRange
            simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
            obtain ⟨_, before⟩ := body_prefix _ _ abstractRange
            replace legal := allReplies_suffix (before ▸ legal)
            iterate 3
              obtain ⟨_, lifted, build⟩ := body_bind_lift_ok build
              rw [lifted, bind_ok]
            obtain ⟨⟨_, _⟩, _, runLoop, build⟩ := body_bind_ok build
            have ⟨source, post⟩ := opened.bind_loop0_src legal runLoop
            simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
            have finish := (body_lift_ok build).1
            cases Result.ok_injective finish
            exact ⟨rfl, post, rfl⟩
          · rw [ite_eq_right contiguous]
            have finish := (body_lift_ok ((body_dite_neg contiguous).symm.trans build)).1
            cases Result.ok_injective finish
            exact ⟨rfl, trivial⟩
      · intro buildOK
        cases fast <;> dsimp only at wrap ⊢
        all_goals
          have finish := (body_lift_ok wrap).1
          cases Result.ok_injective finish
          exact ⟨rfl, buildOK⟩
  · intro choiceOK
    cases choice with
    | inr ready =>
      have finish := (body_lift_ok run).1
      cases Result.ok_injective finish
      exact ⟨rfl, choiceOK⟩
    | inl empty =>
      dsimp only at run ⊢
      have legal := allReplies_suffix (preSelect ▸ legal)
      iterate 2
        obtain ⟨_, lifted, run⟩ := body_bind_lift_ok run
        rw [lifted, bind_ok]
      obtain ⟨⟨_, _⟩, _, runLoop, run⟩ := body_bind_ok run
      have ⟨source, post⟩ := TermReplayOK.bind_loop1_of_abstract_src abstractSrc pre legal runLoop
      simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
      have finish := (body_lift_ok run).1
      cases Result.ok_injective finish
      exact ⟨rfl, post, rfl⟩


theorem TermReplayOK.abstract_free_of_close_src {t : term.Terms} {e var depth : U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (closeSrc : ∀ {a : term.Terms} {target : U32} {x : Option U32 × scope_backend.Storage}
        {q rest : Cursor pureSignature}, TermReplayOK a →
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      (Twin.Body.Kernel.scope_backend.Storage.close a.scope e target depth).eval
        (Twin.Body.Kernel.scope_backend.Storage.close a.scope e target depth).entry q = Result.ok (x, rest) →
      a.scope.close e target depth = Result.ok x)
    (pre : TermReplayOK t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.abstract_free t e var depth).eval
      (Twin.Body.Kernel.term.Terms.abstract_free t e var depth).entry q = Result.ok (out, rest)) :
    t.abstract_free e var depth = Result.ok out ∧ TermReplayOK out.2 := by
  have source : t.abstract_free e var depth = Result.ok out := by
    rw [Twin.Body.Kernel.term.Terms.abstract_free.eq_body] at run
    rw [term.Terms.abstract_free.eq_def]
    obtain ⟨store, derefRun, run⟩ := body_bind_lift_ok run
    have storeEq : store = t.scope := (Result.ok_injective derefRun).symm
    subst store
    rw [derefRun, bind_ok]
    obtain ⟨bound, _, probe, run⟩ := body_bind_ok run
    rw [scope_backend.Storage.free_at_src pre.phys.store.terms.store legal probe, bind_ok]
    by_cases absent : bound ≤ var
    · rw [ite_eq_left absent]
      have finish := (body_lift_ok ((body_dite_pos absent).symm.trans run)).1
      cases Result.ok_injective finish
      rfl
    rw [ite_eq_right absent]
    replace run := (body_dite_neg absent).symm.trans run
    obtain ⟨_, before⟩ := body_prefix _ _ probe
    replace legal := allReplies_suffix (before ▸ legal)
    rw [Twin.Body.Kernel.term.scope_adapter.close.eq_body] at run
    rw [term.scope_adapter.close.eq_def]
    obtain ⟨⟨_, _⟩, _, node, run⟩ := body_bind_ok run
    have ⟨source, intermediate⟩ := pre.node_src legal node
    simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
    obtain ⟨_, before⟩ := body_prefix _ _ node
    replace legal := allReplies_suffix (before ▸ legal)
    obtain ⟨⟨_, _⟩, _, abstract, run⟩ := body_bind_ok run
    have source := closeSrc intermediate legal abstract
    simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
    exact (body_lift_ok run).1
  obtain ⟨store, arenas, levels, _⟩ := Layered.Terms.abstract_free_ok pre.phys.store source
  have scope := Layered.Check.abstract_free_scope source
  have phys : TermsPhysOK out.2 :=
    ⟨store, levels.symm ▸ pre.phys.levels, pre.phys.inst.scope_grow scope arenas⟩
  exact ⟨source, pre.transport phys (terms_abstract_free_backing source)⟩

/-- Replay `term.scope_adapter.close` under direct term-store and level-arena invariants. -/
theorem term.scope_adapter.close_src {t : term.Terms} {e var depth : U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF t.scope) (hlevels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.scope_adapter.close t e var depth).eval
      (Twin.Body.Kernel.term.scope_adapter.close t e var depth).entry q = Result.ok (out, rest)) :
    term.scope_adapter.close t e var depth = Result.ok out := by
  rw [Twin.Body.Kernel.term.scope_adapter.close.eq_body] at run
  rw [term.scope_adapter.close.eq_def]
  obtain ⟨⟨_, _⟩, _, node, run⟩ := body_bind_ok run
  have source := term.Terms.node_src hstore hlevels legal node
  obtain ⟨_, post⟩ := Layered.Terms.terms_node_spec hstore source
  simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, before⟩ := body_prefix _ _ node
  replace legal := allReplies_suffix (before ▸ legal)
  obtain ⟨⟨_, _⟩, _, abstract, run⟩ := body_bind_ok run
  have closeSrc := (close_unpacked_src post.1 legal abstract).1
  simp only [closeSrc, bind_ok, Aeneas.Std.uncurry_apply_pair]
  exact (body_lift_ok run).1

/-- Replay `term.Terms.abstract_free` under direct term-store and level-arena invariants. -/
theorem term.Terms.abstract_free_src {t : term.Terms} {e var depth : U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF t.scope) (hlevels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.abstract_free t e var depth).eval
      (Twin.Body.Kernel.term.Terms.abstract_free t e var depth).entry q = Result.ok (out, rest)) :
    t.abstract_free e var depth = Result.ok out := by
  rw [Twin.Body.Kernel.term.Terms.abstract_free.eq_body] at run
  rw [term.Terms.abstract_free.eq_def]
  obtain ⟨store, derefRun, run⟩ := body_bind_lift_ok run
  have storeEq : store = t.scope := (Result.ok_injective derefRun).symm
  subst store
  rw [derefRun, bind_ok]
  obtain ⟨bound, _, probe, run⟩ := body_bind_ok run
  rw [scope_backend.Storage.free_at_src hstore legal probe, bind_ok]
  by_cases absent : bound ≤ var
  · rw [ite_eq_left absent]
    have finish := (body_lift_ok ((body_dite_pos absent).symm.trans run)).1
    cases Result.ok_injective finish
    rfl
  rw [ite_eq_right absent]
  replace run := (body_dite_neg absent).symm.trans run
  obtain ⟨_, before⟩ := body_prefix _ _ probe
  exact term.scope_adapter.close_src hstore hlevels (allReplies_suffix (before ▸ legal)) run

/-- Replay free-variable abstraction and recover the physical store facts for the next builder. -/
theorem TermReplayOK.abstract_free_src {t : term.Terms} {e var depth : U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.abstract_free t e var depth).eval
      (Twin.Body.Kernel.term.Terms.abstract_free t e var depth).entry q = Result.ok (out, rest)) :
    t.abstract_free e var depth = Result.ok out ∧ TermReplayOK out.2 := by
  have source := term.Terms.abstract_free_src pre.phys.store.terms.store pre.phys.levels.mem legal run
  obtain ⟨store, arenas, levels, _⟩ := Layered.Terms.abstract_free_ok pre.phys.store source
  have scope := Layered.Check.abstract_free_scope source
  have phys : TermsPhysOK out.2 :=
    ⟨store, levels.symm ▸ pre.phys.levels, pre.phys.inst.scope_grow scope arenas⟩
  exact ⟨source, pre.transport phys (terms_abstract_free_backing source)⟩

end Leap.Host.Transfer
