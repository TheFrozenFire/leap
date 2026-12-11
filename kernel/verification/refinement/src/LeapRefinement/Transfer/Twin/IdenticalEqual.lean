module

public import LeapRefinement.Terms.Store
public import LeapRefinement.Transfer.Twin.ScopeBackendM4

/-! Source transfers for the structural equality used by the identical-declaration check. -/

@[expose] public section

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors

private noncomputable abbrev identicalLevelRead (t : term.Terms) (i : Usize) :=
  Twin.Body.Kernel.verified_arena.Arena.try_get.i3816227967.LeapRefinement.Host.Twin.Bodies.L000_0 t.u.levels i

private abbrev IdenticalLevelReadSpec (o : Option InputId) (t : term.Terms) :=
  ∀ {i q rest value}, AllReplies (LegalReply pureSessionProgram.closures o) q →
    (identicalLevelRead t i).eval (identicalLevelRead t i).entry q = ok (value, rest) →
    verified_arena.Arena.try_get level_ast.Univ.Insts.Leap_kernelStoragePageRecord t.u.levels i = ok value

set_option maxHeartbeats 1500000 in
-- The round reduces the generated universe comparison and its continuation.
private theorem identical_level_loop_src {o : Option InputId} {t : term.Terms}
    (read : IdenticalLevelReadSpec o t)
    {todo : alloc.vec.Vec (U32 × U32)} {eq : declaration.identical.Equal} {a b : U32}
    {q rest : Cursor pureSignature} {out : Sum declaration.identical.Equal declaration.identical.Equal}
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.declaration.identical.Equal.level_loop todo eq t a b).eval
      (Twin.Body.Kernel.declaration.identical.Equal.level_loop todo eq t a b).entry q = ok (out, rest)) :
    declaration.identical.Equal.level_loop todo eq t a b = ok out := by
  rw [Twin.Body.Kernel.declaration.identical.Equal.level_loop.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : alloc.vec.Vec (U32 × U32) × declaration.identical.Equal × term.Terms × U32 × U32)
      (q : Cursor pureSignature) (out : Sum declaration.identical.Equal declaration.identical.Equal)
      (_ : Cursor pureSignature) =>
        IdenticalLevelReadSpec o p.2.2.1 →
        AllReplies (LegalReply pureSessionProgram.closures o) q →
        declaration.identical.Equal.level_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = ok out)
    _ ?_ () (todo, eq, t, a, b) q out rest h read hq
  intro _ ⟨pending, equal, terms, l, r⟩ cc ih cursor out tail run read legal
  obtain ⟨⟨task, remaining⟩, popRun, run⟩ := bind_lift_ok run
  rw [declaration.identical.Equal.level_loop, popRun, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases task with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some pair =>
    rcases pair with ⟨lhs, rhs⟩
    simp only [Aeneas.Std.uncurry_apply_pair]
    by_cases same : lhs = rhs
    · replace run := (evalWith_dite_pos same).symm.trans run
      rw [ite_eq_left same]
      exact ih () (remaining, equal, terms, l, r) _ _ _ (MBody.evalWith_call_ok run) read legal
    · replace run := (evalWith_dite_neg same).symm.trans run
      obtain ⟨⟨fresh, seen⟩, insertRun, run⟩ := bind_lift_ok run
      rw [ite_eq_right same, insertRun, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      cases fresh with
      | false =>
        replace run := (evalWith_dite_neg Bool.false_ne_true).symm.trans run
        rw [ite_eq_right Bool.false_ne_true]
        exact ih () (remaining, { equal with levels := seen }, terms, l, r)
          _ _ _ (MBody.evalWith_call_ok run) read legal
      | true =>
        replace run := (evalWith_dite_pos (show (true : Bool) = true from rfl)).symm.trans run
        obtain ⟨i, castL, run⟩ := bind_lift_ok run
        obtain ⟨left, mid, readL, run⟩ := bind_body_ok run
        have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
          obtain ⟨_, rfl⟩ := body_prefix _ _ readL
          exact allReplies_suffix legal
        obtain ⟨j, castR, run⟩ := bind_lift_ok run
        obtain ⟨right, afterReads, readR, run⟩ := bind_body_ok run
        have legalAfter : AllReplies (LegalReply pureSessionProgram.closures o) afterReads := by
          obtain ⟨_, rfl⟩ := body_prefix _ _ readR
          exact allReplies_suffix legalMid
        obtain ⟨_, compareRun, run⟩ := bind_lift_ok run
        obtain ⟨next, nextRun, run⟩ := bind_lift_ok run
        have sourceL := read legal readL
        have sourceR := read legalMid readR
        simp only [↓reduceIte, castL, sourceL, castR, sourceR, compareRun, nextRun, bind_ok]
        cases next with
        | inl seen' =>
          exact (MBody.evalWith_lift_ok run).1
        | inr next =>
          rcases next with ⟨eq', terms', a', b', pending'⟩
          -- The comparison packages the original term arena into every recursive continuation.
          have hterms : terms' = terms := by
            clear * - compareRun nextRun
            cases left with
            | none =>
              rw [← Result.ok_injective compareRun] at nextRun
              cases Result.ok_injective nextRun
            | some u =>
              cases right with
              | none =>
                rw [← Result.ok_injective compareRun] at nextRun
                cases Result.ok_injective nextRun
              | some v =>
                cases u <;> cases v
                all_goals simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at compareRun
                all_goals try (rw [← Result.ok_injective compareRun] at nextRun
                               cases Result.ok_injective nextRun <;> rfl)
                case Param.Param =>
                  split at compareRun <;>
                    simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at compareRun <;>
                    rw [← Result.ok_injective compareRun] at nextRun <;>
                    (cases Result.ok_injective nextRun <;> rfl)
                case Succ.Succ =>
                  obtain ⟨_, stageRun, compareRun⟩ := bind_eq_ok compareRun
                  obtain ⟨_, _, stageRun⟩ := bind_eq_ok stageRun
                  cases Result.ok_injective stageRun
                  simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at compareRun
                  rw [← Result.ok_injective compareRun] at nextRun
                  cases Result.ok_injective nextRun
                  rfl
                case Max.Max | IMax.IMax =>
                  obtain ⟨_, stageRun, compareRun⟩ := bind_eq_ok compareRun
                  obtain ⟨_, _, stageRun⟩ := bind_eq_ok stageRun
                  obtain ⟨_, _, stageRun⟩ := bind_eq_ok stageRun
                  cases Result.ok_injective stageRun
                  simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at compareRun
                  rw [← Result.ok_injective compareRun] at nextRun
                  cases Result.ok_injective nextRun
                  rfl
          subst terms'
          exact ih () (pending', eq', terms, a', b') _ _ _
            (MBody.evalWith_call_ok run) read legalAfter

private theorem identical_level_src {o : Option InputId} {t : term.Terms}
    (read : IdenticalLevelReadSpec o t)
    {eq : declaration.identical.Equal} {a b : U32}
    {q rest : Cursor pureSignature} {out : Bool × declaration.identical.Equal}
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.declaration.identical.Equal.level eq t a b).eval
      (Twin.Body.Kernel.declaration.identical.Equal.level eq t a b).entry q = ok (out, rest)) :
    declaration.identical.Equal.level eq t a b = ok out := by
  rw [Twin.Body.Kernel.declaration.identical.Equal.level.eq_body] at h
  unfold declaration.identical.Equal.level
  by_cases same : a = b
  · replace h := (body_dite_pos same).symm.trans h
    simpa only [same, ↓reduceIte] using (body_lift_ok h).1
  · replace h := (body_dite_neg same).symm.trans h
    obtain ⟨slice, init, h⟩ := body_bind_lift_ok h
    obtain ⟨found, _, loop, h⟩ := body_bind_ok h
    have result := identical_level_loop_src read hq loop
    simp only [same, ↓reduceIte, init, result, bind_ok]
    exact (body_lift_ok h).1


private abbrev ExprUniverses := smallvec.SmallVec (Array U32 4#usize) U32

private abbrev ExprLevelTransfer (cl : PureClosures) (o : Option InputId) (t : term.Terms) :=
  ∀ {s a b q rest out}, AllReplies (LegalReply cl o) q →
    (Twin.Body.Kernel.declaration.identical.Equal.level s t a b).eval
      (Twin.Body.Kernel.declaration.identical.Equal.level s t a b).entry q = ok (out, rest) →
    declaration.identical.Equal.level s t a b = ok out

private abbrev ExprLevelsArg := declaration.identical.Equal × term.Terms × U32 × U32 ×
  alloc.vec.Vec (U32 × U32) × U32 × U32 × U32 × U32 × scope_backend.NodeView × scope_backend.NodeView ×
  U32 × Bool × U32 × Bool × U32 × Bool × U32 × Bool × ExprUniverses × ExprUniverses × Usize

set_option maxHeartbeats 600000 in
-- The generated loop carries both node views and nested tuple arguments.
private theorem identical_expr_levels_src_aux {cl : PureClosures} {o : Option InputId}
    {s : declaration.identical.Equal} {t : term.Terms}
    {a b : U32} {todo : alloc.vec.Vec (U32 × U32)} {a1 b1 a2 b2 : U32}
    {va vb : scope_backend.NodeView} {na : U32} {emptyA : Bool} {nb : U32} {emptyB : Bool}
    {na1 : U32} {emptyA1 : Bool} {nb1 : U32} {emptyB1 : Bool} {us vs : ExprUniverses} {i : Usize}
    {q rest : Cursor pureSignature} {out : Sum declaration.identical.Equal declaration.identical.Equal}
    (level : ExprLevelTransfer cl o t) (hq : AllReplies (LegalReply cl o) q)
    (h : (Twin.Body.Kernel.declaration.identical.Equal.expr_loop0_loop0
      s t a b todo a1 b1 a2 b2 va vb na emptyA nb emptyB na1 emptyA1 nb1 emptyB1 us vs i).eval
      (Twin.Body.Kernel.declaration.identical.Equal.expr_loop0_loop0
        s t a b todo a1 b1 a2 b2 va vb na emptyA nb emptyB na1 emptyA1 nb1 emptyB1 us vs i).entry q =
        ok (out, rest)) :
    declaration.identical.Equal.expr_loop0_loop0
      s t a b todo a1 b1 a2 b2 va vb na emptyA nb emptyB na1 emptyA1 nb1 emptyB1 us vs i = ok out := by
  rw [Twin.Body.Kernel.declaration.identical.Equal.expr_loop0_loop0.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : ExprLevelsArg) (q : Cursor pureSignature)
      (out : Sum declaration.identical.Equal declaration.identical.Equal) (_ : Cursor pureSignature) =>
        let (s, t, a, b, todo, a1, b1, a2, b2, va, vb, na, ea, nb, eb, na1, ea1, nb1, eb1, us, vs, i) := p
        ExprLevelTransfer cl o t → AllReplies (LegalReply cl o) q →
          declaration.identical.Equal.expr_loop0_loop0
            s t a b todo a1 b1 a2 b2 va vb na ea nb eb na1 ea1 nb1 eb1 us vs i = ok out)
    _ ?_ () (s, t, a, b, todo, a1, b1, a2, b2, va, vb, na, emptyA, nb, emptyB, na1, emptyA1, nb1, emptyB1, us, vs, i)
      q out rest h level hq
  intro _ ⟨eq, t, a, b, todo, a1, b1, a2, b2, va, vb, na, ea, nb, eb, na1, ea1, nb1, eb1, us, vs, i⟩
    cc ih cursor out tail run level legal
  obtain ⟨n, lengthRun, run⟩ := bind_lift_ok run
  rw [declaration.identical.Equal.expr_loop0_loop0, lengthRun, bind_ok]
  by_cases more : i < n
  · replace run := (evalWith_dite_pos more).symm.trans run
    obtain ⟨u, readU, run⟩ := bind_lift_ok run
    obtain ⟨v, readV, run⟩ := bind_lift_ok run
    obtain ⟨⟨same, eq'⟩, mid, levelRun, run⟩ := bind_body_ok run
    have readLevel := level legal levelRun
    have legalMid : AllReplies (LegalReply cl o) mid := by
      obtain ⟨_, rfl⟩ := body_prefix _ _ levelRun
      exact allReplies_suffix legal
    rw [ite_eq_left more, readU, bind_ok, readV, bind_ok, readLevel, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    by_cases sameLevel : same = true
    · replace run := (evalWith_dite_pos sameLevel).symm.trans run
      obtain ⟨next, nextRun, run⟩ := bind_lift_ok run
      rw [ite_eq_left sameLevel, nextRun, bind_ok]
      exact ih () (eq', t, a, b, todo, a1, b1, a2, b2, va, vb, na, ea, nb, eb,
        na1, ea1, nb1, eb1, us, vs, next) _ _ _ (MBody.evalWith_call_ok run) level legalMid
    · replace run := (evalWith_dite_neg sameLevel).symm.trans run
      rw [ite_eq_right sameLevel]
      exact (MBody.evalWith_lift_ok run).1
  · replace run := (evalWith_dite_neg more).symm.trans run
    rw [ite_eq_right more]
    exact (MBody.evalWith_lift_ok run).1

private theorem replay_bind {α β : Type} {m : Result α} {x : α} {f : α → Result β} {out : Result β}
    (hm : m = ok x) (next : f x = out) : (do let a ← m; f a) = out := by
  rw [hm, bind_ok]
  exact next

private theorem replay_bind_with_eq {α β : Type} {m : Result α} {x : α}
    {f : α → Result β} {out : Result β}
    (hm : m = ok x) (next : m = ok x → f x = out) : (do let a ← m; f a) = out :=
  replay_bind hm (next hm)

private abbrev ExprReadWF (t : term.Terms) := ArenaWF t.u.levels ∧ TermStoreWF t.scope

set_option maxHeartbeats 2400000 in
-- The generated dispatch compares eleven node variants and their continuations.
private theorem identical_expr_loop_src {o : Option InputId} {t : term.Terms}
    (wf : ExprReadWF t)
    {todo : alloc.vec.Vec (U32 × U32)} {eq : declaration.identical.Equal} {a b : U32}
    {q rest : Cursor pureSignature} {out : Sum declaration.identical.Equal declaration.identical.Equal}
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.declaration.identical.Equal.expr_loop0 todo eq t a b).eval
      (Twin.Body.Kernel.declaration.identical.Equal.expr_loop0 todo eq t a b).entry q = ok (out, rest)) :
    declaration.identical.Equal.expr_loop0 todo eq t a b = ok out := by
  rw [Twin.Body.Kernel.declaration.identical.Equal.expr_loop0.eq_body] at h
  suffices runSpec : (∃ front, q = front ++ rest) ∧
      (ExprReadWF t → AllReplies (LegalReply pureSessionProgram.closures o) q →
        declaration.identical.Equal.expr_loop0 todo eq t a b = ok out) from
    runSpec.2 wf hq
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : alloc.vec.Vec (U32 × U32) × declaration.identical.Equal × term.Terms × U32 × U32)
      (q : Cursor pureSignature) (out : Sum declaration.identical.Equal declaration.identical.Equal)
      (rest : Cursor pureSignature) =>
        (∃ front, q = front ++ rest) ∧
          (ExprReadWF p.2.2.1 → AllReplies (LegalReply pureSessionProgram.closures o) q →
            declaration.identical.Equal.expr_loop0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = ok out))
    _ ?_ () (todo, eq, t, a, b) q out rest h
  intro _ ⟨pending, self, terms, l, r⟩ cc ih cursor out tail run
  have prefixCall i p q w rest hr := (ih i p q w rest hr).1
  refine ⟨member_prefix prefixCall _ _ run, ?_⟩
  intro wf legal
  have level : ExprLevelTransfer pureSessionProgram.closures o terms :=
    identical_level_src (fun legal rd => arena_try_get_transfer .Univ wf.1.base legal rd)
  obtain ⟨⟨task, remaining⟩, popRun, run⟩ := bind_lift_ok run
  rw [declaration.identical.Equal.expr_loop0.eq_def, popRun, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases task with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some pair =>
    rcases pair with ⟨lhs, rhs⟩
    dsimp only at run
    simp only [Aeneas.Std.uncurry_apply_pair]
    by_cases same : lhs = rhs
    · rw [dite_eq_left same] at run
      rw [ite_eq_left same]
      exact (ih () (remaining, self, terms, l, r) _ _ _ (MBody.evalWith_call_ok run)).2 wf legal
    · rw [dite_eq_right same] at run
      obtain ⟨⟨fresh, seen⟩, insertRun, run⟩ := bind_lift_ok run
      rw [ite_eq_right same, insertRun, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      by_cases newPair : fresh = true
      · rw [dite_eq_left newPair] at run
        rw [ite_eq_left newPair]
        obtain ⟨scL, derefL, afterDerefL⟩ := bind_lift_ok run
        obtain ⟨leftView, afterLeft, viewL, afterViewL⟩ := bind_body_ok afterDerefL
        obtain ⟨scR, derefR, afterDerefR⟩ := bind_lift_ok afterViewL
        obtain ⟨rightView, afterRight, viewR, compare⟩ := bind_body_ok afterDerefR
        have legalLeft : AllReplies (LegalReply pureSessionProgram.closures o) afterLeft := by
          obtain ⟨_, rfl⟩ := body_prefix _ _ viewL
          exact allReplies_suffix legal
        have legalRight : AllReplies (LegalReply pureSessionProgram.closures o) afterRight := by
          obtain ⟨_, rfl⟩ := body_prefix _ _ viewR
          exact allReplies_suffix legalLeft
        have eqL : scL = terms.scope := (Result.ok_injective derefL).symm
        have eqR : scR = terms.scope := (Result.ok_injective derefR).symm
        subst scL
        subst scR
        simp only [derefL, bind_ok, scope_backend.Storage.try_view_node_src wf.2.packed wf.2.extra legal viewL,
          scope_backend.Storage.try_view_node_src wf.2.packed wf.2.extra legalLeft viewR]
        obtain ⟨stage, afterCompare, stageRun, dispatch⟩ := MBody.evalWith_bind_ok compare
        have legalCompare : AllReplies (LegalReply pureSessionProgram.closures o) afterCompare := by
          obtain ⟨_, rfl⟩ := member_prefix prefixCall _ _ stageRun
          exact allReplies_suffix legalRight
        refine replay_bind_with_eq (x := stage) ?_ ?_
        · cases leftView with
          | none => exact (MBody.evalWith_lift_ok stageRun).1
          | some left =>
            cases rightView with
            | none => exact (MBody.evalWith_lift_ok stageRun).1
            | some right =>
              obtain ⟨selected, _, selectRun, selectTail⟩ := MBody.evalWith_bind_ok stageRun
              refine replay_bind (x := selected) ?_ (MBody.evalWith_lift_ok selectTail).1
              cases left <;> cases right <;> (try dsimp only)
              all_goals try exact (MBody.evalWith_lift_ok selectRun).1
              case Sort.Sort =>
                obtain ⟨_, _, levels, finish⟩ := bind_body_ok selectRun
                rw [level legalRight levels, bind_ok]
                exact (MBody.evalWith_lift_ok finish).1
              case Nat.Nat | Str.Str =>
                obtain ⟨scL, dL, vL⟩ := bind_lift_ok selectRun
                obtain ⟨_, mid, valueL, next⟩ := bind_body_ok vL
                have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
                  obtain ⟨_, rfl⟩ := body_prefix _ _ valueL
                  exact allReplies_suffix legalRight
                obtain ⟨scR, dR, vR⟩ := bind_lift_ok next
                obtain ⟨_, _, valueR, finish⟩ := bind_body_ok vR
                have eqL : scL = terms.scope := (Result.ok_injective dL).symm
                have eqR : scR = terms.scope := (Result.ok_injective dR).symm
                subst scL
                subst scR
                first
                | rw [scope_backend.Storage.nat_literal_src wf.2.packed wf.2.nats legalRight valueL, bind_ok,
                    scope_backend.Storage.nat_literal_src wf.2.packed wf.2.nats legalMid valueR, bind_ok]
                | rw [scope_backend.Storage.str_literal_src wf.2.packed wf.2.strs legalRight valueL, bind_ok,
                    scope_backend.Storage.str_literal_src wf.2.packed wf.2.strs legalMid valueR, bind_ok]
                exact (MBody.evalWith_lift_ok finish).1
              case Const.Const na ea nb eb =>
                obtain ⟨step, _, select, done⟩ := MBody.evalWith_bind_ok selectRun
                refine replay_bind (x := step) ?_ (MBody.evalWith_lift_ok done).1
                by_cases diffName : (na != nb) = true
                · replace select := (evalWith_dite_pos diffName).symm.trans select
                  rw [ite_eq_left diffName]
                  exact (MBody.evalWith_lift_ok select).1
                · replace select := (evalWith_dite_neg diffName).symm.trans select
                  rw [ite_eq_right diffName]
                  by_cases diffEmpty : (ea != eb) = true
                  · replace select := (evalWith_dite_pos diffEmpty).symm.trans select
                    rw [ite_eq_left diffEmpty]
                    exact (MBody.evalWith_lift_ok select).1
                  · replace select := (evalWith_dite_neg diffEmpty).symm.trans select
                    rw [ite_eq_right diffEmpty]
                    obtain ⟨step, _, compareArgs, done⟩ := MBody.evalWith_bind_ok select
                    refine replay_bind (x := step) ?_ (MBody.evalWith_lift_ok done).1
                    by_cases empty : ea = true
                    · replace compareArgs := (evalWith_dite_pos empty).symm.trans compareArgs
                      rw [ite_eq_left empty]
                      exact (MBody.evalWith_lift_ok compareArgs).1
                    · replace compareArgs := (evalWith_dite_neg empty).symm.trans compareArgs
                      rw [ite_eq_right empty]
                      obtain ⟨scL, dL, vL⟩ := bind_lift_ok compareArgs
                      obtain ⟨_, mid, argsL, afterArgsL⟩ := bind_body_ok vL
                      obtain ⟨scR, dR, vR⟩ := bind_lift_ok afterArgsL
                      obtain ⟨_, afterReads, argsR, afterArgsR⟩ := bind_body_ok vR
                      have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
                        obtain ⟨_, rfl⟩ := body_prefix _ _ argsL
                        exact allReplies_suffix legalRight
                      have legalReads : AllReplies (LegalReply pureSessionProgram.closures o) afterReads := by
                        obtain ⟨_, rfl⟩ := body_prefix _ _ argsR
                        exact allReplies_suffix legalMid
                      have eqL : scL = terms.scope := (Result.ok_injective dL).symm
                      have eqR : scR = terms.scope := (Result.ok_injective dR).symm
                      subst scL
                      subst scR
                      obtain ⟨nl, lenL, afterLenL⟩ := bind_lift_ok afterArgsR
                      obtain ⟨nr, lenR, afterLenR⟩ := bind_lift_ok afterLenL
                      simp only [scope_backend.Storage.const_universe_args_src wf.2.packed wf.2.level_args legalRight argsL,
                        scope_backend.Storage.const_universe_args_src wf.2.packed wf.2.level_args legalMid argsR,
                        lenL, lenR, bind_ok]
                      obtain ⟨step, _, compareLen, done⟩ := MBody.evalWith_bind_ok afterLenR
                      refine replay_bind (x := step) ?_ (MBody.evalWith_lift_ok done).1
                      by_cases diffLen : (nl != nr) = true
                      · replace compareLen := (evalWith_dite_pos diffLen).symm.trans compareLen
                        rw [ite_eq_left diffLen]
                        exact (MBody.evalWith_lift_ok compareLen).1
                      · replace compareLen := (evalWith_dite_neg diffLen).symm.trans compareLen
                        rw [ite_eq_right diffLen]
                        obtain ⟨_, _, argLoop, finish⟩ := bind_body_ok compareLen
                        rw [identical_expr_levels_src_aux level legalReads argLoop, bind_ok]
                        exact (MBody.evalWith_lift_ok finish).1
        intro stageSource
        obtain ⟨next, nextRun, finish⟩ := bind_lift_ok dispatch
        rw [nextRun, bind_ok]
        cases next with
        | inl eq' =>
          exact (MBody.evalWith_lift_ok finish).1
        | inr next =>
          rcases next with ⟨eq', terms', a', b', pending'⟩
          have sameTerms : terms' = terms := by
            clear * - stageSource nextRun
            cases leftView with
            | none =>
              rw [← Result.ok_injective stageSource] at nextRun
              cases Result.ok_injective nextRun
            | some va =>
              cases rightView with
              | none =>
                rw [← Result.ok_injective stageSource] at nextRun
                cases Result.ok_injective nextRun
              | some vb =>
                obtain ⟨_, _, source⟩ := bind_eq_ok stageSource
                obtain ⟨choice, _, source⟩ := bind_eq_ok source
                obtain ⟨encoded, encode, source⟩ := bind_eq_ok source
                cases choice with
                | inl pair =>
                  rcases pair with ⟨new, todo⟩
                  cases Result.ok_injective encode
                  dsimp only at source
                  simp only [bind_ok] at source
                  rw [← Result.ok_injective source] at nextRun
                  cases Result.ok_injective nextRun
                  rfl
                | inr choice =>
                  cases choice <;> cases Result.ok_injective encode
                  all_goals
                    dsimp only at source
                    simp only [bind_ok] at source
                    rw [← Result.ok_injective source] at nextRun
                    cases Result.ok_injective nextRun
          subst terms'
          exact (ih () (pending', eq', terms, a', b') _ _ _ (MBody.evalWith_call_ok finish)).2 wf legalCompare
      · rw [dite_eq_right newPair] at run
        rw [ite_eq_right newPair]
        exact (ih () (remaining, { self with exprs := seen }, terms, l, r)
          _ _ _ (MBody.evalWith_call_ok run)).2 wf legal


/-- Replay structural expression equality, transferring each packed term and universe read. -/
theorem declaration.identical.Equal.expr_src {o : Option InputId} {self : declaration.identical.Equal}
    {t : term.Terms} {a b : U32} {q rest : Cursor pureSignature}
    {out : Bool × declaration.identical.Equal}
    (levels : ArenaWF t.u.levels) (scope : TermStoreWF t.scope)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.declaration.identical.Equal.expr self t a b).eval
      (Twin.Body.Kernel.declaration.identical.Equal.expr self t a b).entry q = ok (out, rest)) :
    self.expr t a b = ok out := by
  rw [Twin.Body.Kernel.declaration.identical.Equal.expr.eq_body] at h
  unfold declaration.identical.Equal.expr
  by_cases same : a = b
  · replace h := (body_dite_pos same).symm.trans h
    simpa only [same, ↓reduceIte] using (body_lift_ok h).1
  · replace h := (body_dite_neg same).symm.trans h
    obtain ⟨_, init, loop⟩ := body_bind_lift_ok h
    obtain ⟨_, _, runLoop, finish⟩ := body_bind_ok loop
    rw [ite_eq_right same, init, bind_ok]
    dsimp only
    rw [identical_expr_loop_src ⟨levels, scope⟩ hq runLoop, bind_ok]
    exact (body_lift_ok finish).1

/-- Replay signature equality after matching the name and parameter list. -/
theorem declaration.identical.Equal.signature_src {o : Option InputId} {self : declaration.identical.Equal}
    {s : parse.Input} {new : declaration.Signature} {old : env.Decl} {q rest : Cursor pureSignature}
    {out : Bool × declaration.identical.Equal}
    (levels : ArenaWF s.t.u.levels) (scope : TermStoreWF s.t.scope)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (h : (Twin.Body.Kernel.declaration.identical.Equal.signature self s new old).eval
      (Twin.Body.Kernel.declaration.identical.Equal.signature self s new old).entry q = ok (out, rest)) :
    self.signature s new old = ok out := by
  rw [Twin.Body.Kernel.declaration.identical.Equal.signature.eq_body] at h
  unfold declaration.identical.Equal.signature
  by_cases same : new.name = old.name
  · replace h := (body_dite_pos same).symm.trans h
    obtain ⟨sameParams, paramsRun, tail⟩ := body_bind_lift_ok h
    rw [ite_eq_left same, paramsRun, bind_ok]
    by_cases sameP : sameParams = true
    · replace tail := (body_dite_pos sameP).symm.trans tail
      rw [ite_eq_left sameP]
      exact declaration.identical.Equal.expr_src levels scope hq tail
    · replace tail := (body_dite_neg sameP).symm.trans tail
      rw [ite_eq_right sameP]
      exact (body_lift_ok tail).1
  · replace h := (body_dite_neg same).symm.trans h
    rw [ite_eq_right same]
    exact (body_lift_ok h).1

end Leap.Host.Transfer

end
