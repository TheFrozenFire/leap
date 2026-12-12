import Layered.Check.VerifierCalls

/-! Two-result decomposition and mutual induction for the generated native verifier loop. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Leap.Refinement.Fixpoint

namespace Layered.Check

private abbrev VerifierIn := Twin.Body.Kernel.native.authorized.In
private abbrev VerifierOut := Twin.Body.Kernel.native.authorized.Out
private abbrev VerifyLoopResult :=
  (term.Terms × NativeVerdicts) ⊕ (Bool × term.Terms × NativeVerdicts)

private abbrev CallRun {α : Type} (body : Body pureSignature α)
    (q : Cursor pureSignature) (out : α) (rest : Cursor pureSignature) : Prop :=
  body.eval body.entry q = .ok (out, rest)

private noncomputable abbrev verdictInsert (vs : NativeVerdicts) (n : U32) (yes : Bool) :
    Result (Option Bool × NativeVerdicts) :=
  std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher vs n yes

/-- After authorizing its dependencies, a returning verifier checks one operation (either verdict)
and rewinds its terms. -/
def VerifyTailAny (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context)
    (n : U32) (op : native.Op) (closure : native.Closure) (verdict : Option Unit)
    (out : term.Terms) (q rest : Cursor pureSignature) : Prop :=
  ∃ known nat zero succ mark blank hb en one built boolean checked rewindTerms
    afterKnown beforeEngine afterEngine afterOne afterBool afterOp,
    CallRun (Twin.Body.Kernel.nbe.Known.new ev ctx) q known afterKnown ∧
    known.nat = some nat ∧ known.nat_zero = some zero ∧ known.nat_succ = some succ ∧
    t.checkpoint = .ok mark ∧ native.HEARTBEATS = .ok hb ∧
    CallRun Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default
      afterKnown blank beforeEngine ∧
    CallRun (Twin.Body.Kernel.nbe.Engine.without_native t ev ctx hb native.DEPTH)
      beforeEngine en afterEngine ∧
    CallRun (Twin.Body.Kernel.term.Terms.succ en.t 0#u32) afterEngine (one, built) afterOne ∧
    CallRun (Twin.Body.Kernel.native.boolean ev known) afterOne boolean afterBool ∧
    CallRun (Twin.Body.Kernel.native.Verifier.op
      ⟨{en with t := built}, 0#u32, one, nat, zero, succ, boolean⟩ op n ev closure)
      afterBool (verdict, checked) afterOp ∧
    (let parts := checked.en.into_parts
     ∃ store, parts = .ok (rewindTerms, store)) ∧
    CallRun (Twin.Body.Kernel.term.Terms.rewind rewindTerms mark) afterOp out rest

private def loopOutPair : VerifyLoopResult → term.Terms × NativeVerdicts
  | .inl p => p
  | .inr (_, t, vs) => (t, vs)

private def loopRelSpec (ev : env.Environment) (ctx : synthetic.Context)
    (owner : Option InputId)
    (Pre : term.Terms → NativeVerdicts → Prop)
    (P : term.Terms → NativeVerdicts → term.Terms → NativeVerdicts → Prop) :
    ∀ i, VerifierIn i → Cursor pureSignature → VerifierOut i → Cursor pureSignature → Prop
  | ⟨0, _⟩, p, q, out, _ =>
    p.2.1 = ev → p.2.2.1 = ctx →
    AllReplies (LegalReply pureClosures owner) q → Pre p.1 p.2.2.2.1 →
    P p.1 p.2.2.2.1 out.2.1 out.2.2
  | ⟨1, _⟩, p, q, out, _ =>
    p.2.1 = ev → p.2.2.1 = ctx →
    AllReplies (LegalReply pureClosures owner) q → Pre p.1 p.2.2.2.1 →
    P p.1 p.2.2.2.1 out.2.1 out.2.2
  | ⟨2, _⟩, p, q, out, _ =>
    p.2.1 = ev → p.2.2.1 = ctx →
    AllReplies (LegalReply pureClosures owner) q → Pre p.1 p.2.2.2.1 →
    P p.1 p.2.2.2.1 (loopOutPair out).1 (loopOutPair out).2
  | ⟨_ + 3, h⟩, _, _, _, _ => absurd h (by omega)

set_option maxHeartbeats 2500000 in
-- Unfolding all three mutual members of `native.authorized` / `verify` / `verify_loop` across every branch.
/-- Mutual induction over `authorized`, `verify`, and `verify_loop` for both `true` and `false`
verdicts: early refusals keep `(t, vs)` unchanged, dependency authorizations chain via `trans`,
cache writes apply `insert`, and the terminal check runs `VerifyTailAny`. -/
theorem native_verify_mutual_indP {ev : env.Environment} {ctx : synthetic.Context}
    {owner : Option InputId}
    {Pre : term.Terms → NativeVerdicts → Prop}
    {P : term.Terms → NativeVerdicts → term.Terms → NativeVerdicts → Prop}
    (refl : ∀ {t vs}, Pre t vs → P t vs t vs)
    (preOf : ∀ {t vs out after}, Pre t vs → P t vs out after → Pre out after)
    (trans : ∀ {t₁ vs₁ t₂ vs₂ t₃ vs₃},
      Pre t₁ vs₁ → P t₁ vs₁ t₂ vs₂ → P t₂ vs₂ t₃ vs₃ → P t₁ vs₁ t₃ vs₃)
    (insert : ∀ {t vs out mid after previous n yes q rest},
      Pre t vs → AllReplies (LegalReply pureClosures owner) q →
      CallRun (Twin.Body.Kernel.native.verify t ev ctx vs n) q (yes, out, mid) rest →
      P t vs out mid → verdictInsert mid n yes = .ok (previous, after) →
      P t vs out after)
    (tail : ∀ {t vs n op closure verdict out q rest},
      Pre t vs → AllReplies (LegalReply pureClosures owner) q →
      VerifyTailAny t ev ctx n op closure verdict out q rest →
      P t vs out vs) :
    ∀ i x q out rest,
      (let body := Body.mutual Twin.Body.Kernel.native.authorized.members i x
       body.eval body.entry q = .ok (out, rest)) →
      loopRelSpec ev ctx owner Pre P i x q out rest := by
  refine Body.mutual_spec_of_runs (spec := loopRelSpec ev ctx owner Pre P) _ ?_
  rintro i x
  match i with
  | ⟨0, _⟩ =>
    change term.Terms × env.Environment × synthetic.Context × NativeVerdicts × U32 at x
    rcases x with ⟨t, ev', ctx', vs, n⟩
    intro calls ih q out rest run hev hctx legal pre
    dsimp only at hev hctx pre ⊢
    subst ev' ctx'
    change (Twin.Body.Kernel.native.authorized.member (t, ev, ctx, vs, n)).evalWith calls _ q =
      .ok (out, rest) at run
    unfold Twin.Body.Kernel.native.authorized.member at run
    dsimp only at run
    obtain ⟨cached, _, run⟩ := bind_lift_ok run
    cases cached with
    | some yes =>
      obtain ⟨returned, _⟩ := MBody.evalWith_lift_ok run
      cases Result.ok_injective returned
      exact refl pre
    | none =>
      dsimp only at run
      obtain ⟨⟨yes, t₁, vs₁⟩, mid, checked, ins⟩ := MBody.evalWith_bind_ok run
      have hCall := ih (1 : Fin 3) (t, ev, ctx, vs, n) q (yes, t₁, vs₁) mid
        (MBody.evalWith_call_ok checked)
      have hVerify : CallRun (Twin.Body.Kernel.native.verify t ev ctx vs n) q (yes, t₁, vs₁) mid := by
        unfold CallRun
        rw [Twin.Body.Kernel.native.verify.eq_body]
        exact hCall.1
      have hMid : P t vs t₁ vs₁ := hCall.2 rfl rfl legal pre
      obtain ⟨insRes, _⟩ := MBody.evalWith_lift_ok ins
      obtain ⟨⟨prev, after⟩, updated, done⟩ := bind_eq_ok insRes
      cases Result.ok_injective done
      exact insert pre legal hVerify hMid updated
  | ⟨1, _⟩ =>
    change term.Terms × env.Environment × synthetic.Context × NativeVerdicts × U32 at x
    rcases x with ⟨t, ev', ctx', vs, n⟩
    intro calls ih q out rest run hev hctx legal pre
    dsimp only at hev hctx pre ⊢
    subst ev' ctx'
    change (Twin.Body.Kernel.native.verify.member (t, ev, ctx, vs, n)).evalWith calls _ q =
      .ok (out, rest) at run
    unfold Twin.Body.Kernel.native.verify.member at run
    dsimp only at run
    have early {q₀ : Cursor pureSignature}
        (bad : (MBody.lift (Result.ok (false, t, vs))).evalWith calls
          (MBody.lift (Result.ok (false, t, vs))).entry q₀ = .ok (out, rest)) :
        P t vs out.2.1 out.2.2 := by
      obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok bad
      cases Result.ok_injective eq
      exact refl pre
    obtain ⟨spelling, afterName, nameRun, run⟩ := bind_body_ok run
    obtain ⟨_, cut⟩ := body_prefix _ _ nameRun
    have legal := allReplies_suffix (cut ▸ legal)
    obtain ⟨text, _, run⟩ := bind_lift_ok run
    obtain ⟨op, _, run⟩ := bind_lift_ok run
    cases op with
    | none => exact early run
    | some op =>
      obtain ⟨_, _, run⟩ := bind_lift_ok run
      obtain ⟨row, afterRow, read, run⟩ := bind_body_ok run
      obtain ⟨_, cut⟩ := body_prefix _ _ read
      have legal := allReplies_suffix (cut ▸ legal)
      cases row with
      | none => exact early run
      | some row =>
        obtain ⟨_, _, run⟩ := bind_lift_ok run
        obtain ⟨empty, _, run⟩ := bind_lift_ok run
        by_cases params : empty = true
        · replace run := (evalWith_dite_pos params).symm.trans run
          obtain ⟨d, _, run⟩ := bind_lift_ok run
          by_cases isUnsafe : d.unsafe_ = true
          · exact early ((evalWith_dite_pos isUnsafe).symm.trans run)
          · replace run := (evalWith_dite_neg isUnsafe).symm.trans run
            obtain ⟨d, _, run⟩ := bind_lift_ok run
            by_cases isPartial : d.partial = true
            · exact early ((evalWith_dite_pos isPartial).symm.trans run)
            · replace run := (evalWith_dite_neg isPartial).symm.trans run
              obtain ⟨_, _, run⟩ := bind_lift_ok run
              obtain ⟨isDefinition, _, run⟩ := bind_lift_ok run
              by_cases definition : isDefinition = true
              · replace run := (evalWith_dite_pos definition).symm.trans run
                obtain ⟨closure, beforeLoop, closed, run⟩ := bind_body_ok run
                obtain ⟨_, cut⟩ := body_prefix _ _ closed
                have legal := allReplies_suffix (cut ▸ legal)
                cases closure with
                | none => exact early run
                | some closure =>
                  obtain ⟨deps, _, run⟩ := bind_lift_ok run
                  obtain ⟨loop, mid, loopRun, finish⟩ := MBody.evalWith_bind_ok run
                  have hLoop := (ih (2 : Fin 3) (t, ev, ctx, vs, n, op, closure, deps, 0#usize)
                    beforeLoop loop mid (MBody.evalWith_call_ok loopRun)).2 rfl rfl legal pre
                  obtain ⟨done, _⟩ := MBody.evalWith_lift_ok finish
                  rcases loop with ⟨t₁, vs₁⟩ | ⟨b₁, t₁, vs₁⟩
                  · cases Result.ok_injective done
                    exact hLoop
                  · cases Result.ok_injective done
                    exact hLoop
              · exact early ((evalWith_dite_neg definition).symm.trans run)
        · exact early ((evalWith_dite_neg params).symm.trans run)
  | ⟨2, _⟩ =>
    change term.Terms × env.Environment × synthetic.Context × NativeVerdicts × U32 × native.Op ×
      native.Closure × Slice native.Op × Usize at x
    rcases x with ⟨t, ev', ctx', vs, n, op, closure, deps, i⟩
    intro calls ih q out rest run hev hctx legal pre
    dsimp only at hev hctx pre ⊢
    subst ev' ctx'
    change (Twin.Body.Kernel.native.verify_loop.member (t, ev, ctx, vs, n, op, closure, deps, i)).evalWith
      calls _ q = .ok (out, rest) at run
    unfold Twin.Body.Kernel.native.verify_loop.member at run
    dsimp only at run
    have early {t₀ : term.Terms} {vs₀ : NativeVerdicts} {q₀ : Cursor pureSignature}
        (hStep : P t vs t₀ vs₀)
        (bad : (MBody.lift (Result.ok (.inl (t₀, vs₀) : VerifyLoopResult))).evalWith calls
          (MBody.lift (Result.ok (.inl (t₀, vs₀) : VerifyLoopResult))).entry q₀ = .ok (out, rest)) :
        P t vs (loopOutPair out).1 (loopOutPair out).2 := by
      obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok bad
      cases Result.ok_injective eq
      exact hStep
    by_cases more : i < deps.len
    · replace run := (evalWith_dite_pos more).symm.trans run
      obtain ⟨dep, _, run⟩ := bind_lift_ok run
      obtain ⟨text, _, run⟩ := bind_lift_ok run
      obtain ⟨target, _, run⟩ := bind_lift_ok run
      cases target with
      | none => exact early (refl pre) run
      | some target =>
        obtain ⟨⟨b, t₁, vs₁⟩, q₁, launched, run⟩ := MBody.evalWith_bind_ok run
        have hAuth := ih (0 : Fin 3) (t, ev, ctx, vs, target) q (b, t₁, vs₁) q₁
          (MBody.evalWith_call_ok launched)
        have hP1 : P t vs t₁ vs₁ := hAuth.2 rfl rfl legal pre
        cases b with
        | false =>
          replace run := (evalWith_dite_neg (by decide : ¬ false = true)).symm.trans run
          exact early hP1 run
        | true =>
          replace run := (evalWith_dite_pos (rfl : true = true)).symm.trans run
          obtain ⟨_, cut⟩ := body_prefix _ _ hAuth.1
          have legal₁ := allReplies_suffix (cut ▸ legal)
          obtain ⟨next, _, again⟩ := bind_lift_ok run
          have hP2 := (ih (2 : Fin 3) (t₁, ev, ctx, vs₁, n, op, closure, deps, next) q₁ out rest
            (MBody.evalWith_call_ok again)).2 rfl rfl legal₁ (preOf pre hP1)
          exact trans pre hP1 hP2
    · replace run := (evalWith_dite_neg more).symm.trans run
      obtain ⟨known, afterKnown, knownRun, run⟩ := bind_body_ok run
      cases hn : known.nat with
      | none =>
        rw [hn] at run
        exact early (refl pre) run
      | some nat =>
        rw [hn] at run
        cases hz : known.nat_zero with
        | none =>
          rw [hz] at run
          exact early (refl pre) run
        | some zero =>
          rw [hz] at run
          cases hs : known.nat_succ with
          | none =>
            rw [hs] at run
            exact early (refl pre) run
          | some succ =>
            rw [hs] at run
            obtain ⟨mark, checkpoint, run⟩ := bind_lift_ok run
            obtain ⟨⟨input, _⟩, beforeEngine, init, run⟩ := MBody.evalWith_bind_ok run
            obtain ⟨blank, _, blankRun, init⟩ := bind_body_ok init
            obtain ⟨inputEq, sameBefore⟩ := MBody.evalWith_lift_ok init
            obtain ⟨inputSame, _⟩ := Prod.mk.inj (Result.ok_injective inputEq)
            subst input
            obtain ⟨hb, heartbeats, run⟩ := bind_lift_ok run
            obtain ⟨en, afterEngine, engineRun, run⟩ := bind_body_ok run
            obtain ⟨⟨one, built⟩, afterOne, oneRun, run⟩ := bind_body_ok run
            obtain ⟨boolean, afterBool, boolRun, run⟩ := bind_body_ok run
            obtain ⟨⟨verdict, checked⟩, afterOp, opRun, run⟩ := bind_body_ok run
            obtain ⟨⟨rewindTerms, store⟩, parts, run⟩ := bind_lift_ok run
            obtain ⟨rewound, _, rewindRun, finish⟩ := bind_body_ok run
            obtain ⟨done, sameCursor⟩ := MBody.evalWith_lift_ok finish
            subst rest
            cases Result.ok_injective done
            change P t vs rewound vs
            exact tail pre legal
              ⟨known, nat, zero, succ, mark, blank, hb, en, one, built, boolean, checked, rewindTerms,
                afterKnown, beforeEngine, afterEngine, afterOne, afterBool, afterOp,
                knownRun, hn, hz, hs, checkpoint, heartbeats, sameBefore.symm ▸ blankRun, engineRun,
                oneRun, boolRun, opRun, ⟨store, parts⟩, rewindRun⟩
  | ⟨_ + 3, h⟩ => exact absurd h (by omega)

/-- Specialization of `native_verify_mutual_indP` to `native.verify` for either verdict. -/
theorem native_verify_indP {t out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {vs after : NativeVerdicts} {n : U32} {accepted : Bool}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    {Pre : term.Terms → NativeVerdicts → Prop}
    {P : term.Terms → NativeVerdicts → term.Terms → NativeVerdicts → Prop}
    (refl : ∀ {t vs}, Pre t vs → P t vs t vs)
    (preOf : ∀ {t vs out after}, Pre t vs → P t vs out after → Pre out after)
    (trans : ∀ {t₁ vs₁ t₂ vs₂ t₃ vs₃},
      Pre t₁ vs₁ → P t₁ vs₁ t₂ vs₂ → P t₂ vs₂ t₃ vs₃ → P t₁ vs₁ t₃ vs₃)
    (insert : ∀ {t vs out mid after previous n yes q rest},
      Pre t vs → AllReplies (LegalReply pureClosures owner) q →
      CallRun (Twin.Body.Kernel.native.verify t ev ctx vs n) q (yes, out, mid) rest →
      P t vs out mid → verdictInsert mid n yes = .ok (previous, after) →
      P t vs out after)
    (tail : ∀ {t vs n op closure verdict out q rest},
      Pre t vs → AllReplies (LegalReply pureClosures owner) q →
      VerifyTailAny t ev ctx n op closure verdict out q rest →
      P t vs out vs)
    (pre : Pre t vs)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : CallRun (Twin.Body.Kernel.native.verify t ev ctx vs n) q (accepted, out, after) rest) :
    P t vs out after := by
  unfold CallRun at run
  rw [Twin.Body.Kernel.native.verify.eq_body] at run
  exact native_verify_mutual_indP refl preOf trans insert tail
    1 (t, ev, ctx, vs, n) q (accepted, out, after) rest run rfl rfl legal pre

/-- Specialization of `native_verify_mutual_indP` to `native.authorized` for either verdict. -/
theorem native_authorized_indP {t out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {vs after : NativeVerdicts} {n : U32} {accepted : Bool}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    {Pre : term.Terms → NativeVerdicts → Prop}
    {P : term.Terms → NativeVerdicts → term.Terms → NativeVerdicts → Prop}
    (refl : ∀ {t vs}, Pre t vs → P t vs t vs)
    (preOf : ∀ {t vs out after}, Pre t vs → P t vs out after → Pre out after)
    (trans : ∀ {t₁ vs₁ t₂ vs₂ t₃ vs₃},
      Pre t₁ vs₁ → P t₁ vs₁ t₂ vs₂ → P t₂ vs₂ t₃ vs₃ → P t₁ vs₁ t₃ vs₃)
    (insert : ∀ {t vs out mid after previous n yes q rest},
      Pre t vs → AllReplies (LegalReply pureClosures owner) q →
      CallRun (Twin.Body.Kernel.native.verify t ev ctx vs n) q (yes, out, mid) rest →
      P t vs out mid → verdictInsert mid n yes = .ok (previous, after) →
      P t vs out after)
    (tail : ∀ {t vs n op closure verdict out q rest},
      Pre t vs → AllReplies (LegalReply pureClosures owner) q →
      VerifyTailAny t ev ctx n op closure verdict out q rest →
      P t vs out vs)
    (pre : Pre t vs)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : CallRun (Twin.Body.Kernel.native.authorized t ev ctx vs n) q (accepted, out, after) rest) :
    P t vs out after := by
  unfold CallRun at run
  rw [Twin.Body.Kernel.native.authorized.eq_body] at run
  exact native_verify_mutual_indP refl preOf trans insert tail
    0 (t, ev, ctx, vs, n) q (accepted, out, after) rest run rfl rfl legal pre

end Layered.Check
