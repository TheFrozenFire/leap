import Layered.Stateful.TermsBackingP
import Mathlib.Tactic.FinCases

/-! # Evaluator and wrapper term-store backing preservation on Twin runs

Proves term-store backing and level-map flat preservation (`TermsFit`) across all 147 mutual
members of `nbe.reduction.Engine.scoped_whnf`, all 4 mutual members of `nbe.Engine.quote`, and
the six `nbe.Engine` entry wrappers (`eval_term`, `types_agree`, `infer_term`, `read_back`,
`check_decl_type`, `check_decl_value`). Because `TermsBackingInternal` is not opened here,
`nbe.Store.u` (`term.Universes`) carries no backing obligation and only `Engine.t` is tracked.
-/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Host Leap.Host.Accessors Leap.Statement Leap.Host.PureRun
open Leap.Host.Occurrence (Body MBody)
open Layered.Check Layered.Stateful Layered.Session Layered.Stateful.BackingKey
open Lean Elab Tactic Meta Command

set_option maxRecDepth 20000
set_option autoImplicit false

noncomputable section

namespace Layered.Stateful.BackingKey

derive_source_backing Kernel.nbe.Engine.extend_loop
derive_source_backing Kernel.nbe.Engine.eval_under_args_mut_loop
derive_source_backing Kernel.nbe.Engine.eval_lam_args_loop0_loop0
derive_source_backing Kernel.nbe.Engine.complete_env_loop0
derive_source_backing Kernel.nbe.Engine.complete_env_loop1
derive_source_backing Kernel.nbe.Engine.prune_sparse_loop0_loop0
derive_source_backing Kernel.nbe.Engine.prune_sparse_loop0_loop1
derive_source_backing Kernel.nbe.Engine.prune_sparse_loop0
derive_source_backing Kernel.nbe.Engine.sparse_key_loop1_loop0
derive_source_backing Kernel.nbe.Engine.sparse_key_loop1
derive_source_backing Kernel.nbe.Engine.closed_loop_loop
derive_source_backing Kernel.nbe.Engine.finish_increment_pending_loop
derive_source_backing Kernel.nbe.Engine.whnf_walk_loop1
derive_source_backing Kernel.nbe.reduction.Engine.scoped_whnf_loop
derive_source_backing Kernel.nbe.Engine.infer_compound_loop1_loop1_loop0
derive_source_backing Kernel.nbe.Engine.infer_compound_loop1_loop1_loop1
derive_source_backing Kernel.nbe.Engine.infer_compound_loop1_loop2_loop0
derive_source_backing Kernel.nbe.Engine.infer_compound_loop1_loop2_loop1
derive_source_backing Kernel.nbe.Engine.conv_loop1

/-! ### Mutual evaluator (`scoped_whnf` and `quote`) and `Engine` wrappers -/

abbrev EIn := Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
abbrev EOut := Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
abbrev eMembers := Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members

private partial def keyCarrierTree (input family : Ident) (count : TSyntax `num)
    (lo hi : Nat) : CommandElabM (TSyntax `term) := do
  if lo == hi then
    let numeral := Syntax.mkNumLit (toString lo)
    return ← `(term|
      if found : $input = ($numeral:num : Fin $count:num) then
        found.symm ▸ (by expose_backing_carrier; infer_instance : Fits ($family $numeral:num))
      else ⟨fun _ _ => False⟩)
  let mid := (lo + hi) / 2
  let cutoff := Syntax.mkNumLit (toString mid)
  let left ← keyCarrierTree input family count lo mid
  let right ← keyCarrierTree input family count (mid + 1) hi
  `(term| if ($input : Fin $count:num).val ≤ $cutoff:num then $left else $right)

elab "derive_backing_carrier " dest:ident family:ident count:num : command => do
  let input := mkIdent `i
  let tail ← keyCarrierTree input family count 0 (count.getNat - 1)
  elabCommand (← `(command|
    @[instance_reducible] def $dest ($input : Fin $count:num) : Fits ($family $input) := $tail))

derive_backing_carrier memberInput EIn 147
derive_backing_carrier memberOutput EOut 147

def MemberSpec (o : Option InputId) (i : Fin 147) (x : EIn i) (q : Cursor pureSignature)
    (out : EOut i) (rest : Cursor pureSignature) : Prop :=
  (∃ u, q = u ++ rest) ∧
  (AllReplies (LegalReply pureClosures o) q →
    ∀ k, @Fits.fits _ (memberInput i) k x → @Fits.fits _ (memberOutput i) k out)

private abbrev QIn := Twin.Body.Kernel.nbe.Engine.quote.In
private abbrev QOut := Twin.Body.Kernel.nbe.Engine.quote.Out
private abbrev qMembers := Twin.Body.Kernel.nbe.Engine.quote.members
derive_backing_carrier quoteInput QIn 4
derive_backing_carrier quoteOutput QOut 4

def QuoteSpec (o : Option InputId) (i : Fin 4) (x : QIn i) (q : Cursor pureSignature)
    (out : QOut i) (rest : Cursor pureSignature) : Prop :=
  (∃ u, q = u ++ rest) ∧
  (AllReplies (LegalReply pureClosures o) q →
    ∀ k, @Fits.fits _ (quoteInput i) k x → @Fits.fits _ (quoteOutput i) k out)

abbrev ScopeBacking (o : Option InputId) :=
  ∀ {i x q out rest},
    (Body.mutual eMembers i x).eval (Body.mutual eMembers i x).entry q = .ok (out, rest) →
    MemberSpec o i x q out rest

abbrev QuoteBacking (o : Option InputId) :=
  ∀ {i x q out rest},
    (Body.mutual qMembers i x).eval (Body.mutual qMembers i x).entry q = .ok (out, rest) →
    QuoteSpec o i x q out rest

private partial def keyMemberNames (e : Expr) : MetaM (Array Name) := do
  let e := e.consumeMData
  if e.isLambda then return ← keyMemberNames e.bindingBody!
  let some head := e.getAppFn.constName? | throwError "expected generated Fin cases"
  if head == ``Fin.elim0 then return #[]
  unless head == ``Fin.cases do throwError "expected Fin.cases, got {head}"
  let some member := (e.getArg! 2).getAppFn.constName?
    | throwError "expected named generated body"
  return #[member] ++ (← keyMemberNames (e.getArg! 3))

elab "derive_backing_members " membersName:ident specName:ident inputName:ident count:num lo:num hi:num : command => do
  let group ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo membersName)
  let names ← liftTermElabM do
    let some value := (← getConstInfo group).value? | throwError "missing group body"
    keyMemberNames value
  unless names.size == count.getNat do throwError "wrong number of members ({names.size})"
  for i in [lo.getNat:hi.getNat] do
    let idx := Syntax.mkNumLit (toString i)
    let step := mkIdent (membersName.getId ++ Name.mkSimple s!"backingMember{i}")
    let body := mkIdent names[i]!
    elabCommand (← `(command|
      private theorem $step (o : Option InputId) (x : $inputName $idx:num) :
          Leap.Host.Occurrence.MBodySpec ($specName o) ($specName o $idx:num x) ($membersName $idx:num x) := by
        intro cc ih q out rest run
        refine ⟨mbody_evalWith_prefix (fun i x q' o' r' h => (ih i x q' o' r' h).1) _ _ run,
          fun legal k held => ?_⟩
        change ($body x).evalWith cc ($body x).entry q = .ok (out, rest) at run
        unfold $body at run
        keep_backing_member run ih legal k))

set_option maxHeartbeats 12000000 in
-- Generating backing-key preservation for mutual members 0..29 of `scoped_whnf`.
derive_backing_members Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members MemberSpec EIn 147 0 30
set_option maxHeartbeats 12000000 in
-- Generating backing-key preservation for mutual members 30..59 of `scoped_whnf`.
derive_backing_members Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members MemberSpec EIn 147 30 60
set_option maxHeartbeats 12000000 in
-- Generating backing-key preservation for mutual members 60..89 of `scoped_whnf`.
derive_backing_members Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members MemberSpec EIn 147 60 90
set_option maxHeartbeats 12000000 in
-- Generating backing-key preservation for mutual members 90..119 of `scoped_whnf`.
derive_backing_members Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members MemberSpec EIn 147 90 120
set_option maxHeartbeats 12000000 in
-- Generating backing-key preservation for mutual members 120..146 of `scoped_whnf`.
derive_backing_members Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members MemberSpec EIn 147 120 147

elab "close_scoped_backing_members " group:ident : tactic => do
  let goals ← getGoals
  unless goals.length == 147 do throwError "expected one goal per evaluator member"
  for (goal, i) in goals.zipIdx do
    setGoals [goal]
    withMainContext do
      let memberId := mkIdent (group.getId ++ Name.mkSimple s!"backingMember{i}")
      let frameDecl ← realizeGlobalConstNoOverloadWithInfo memberId
      let proof ← mkAppM frameDecl #[← getFVarFromUserName `o]
      unless ← isDefEq (← goal.getType) (← inferType proof) do
        throwError "wrong backing-key lemma for member {i}"
      goal.assign proof
  setGoals []

set_option maxHeartbeats 8000000 in
-- Assembling all 147 mutual members of `scoped_whnf` into `ScopeBacking`.
theorem scopeBackingFrame (o : Option InputId) : ScopeBacking o := by
  intro i x q out rest run
  refine Body.mutual_spec (spec := MemberSpec o) eMembers ?_ i x q out rest run
  intro j
  fin_cases j
  close_scoped_backing_members Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members

set_option maxHeartbeats 2000000 in
-- Backing-key preservation for `quote.member`.
private theorem backingQuoteMember_0 (o : Option InputId) (x : QIn 0) :
    Leap.Host.Occurrence.MBodySpec (QuoteSpec o) (QuoteSpec o 0 x) (qMembers 0 x) := by
  intro cc ih q out rest run
  refine ⟨mbody_evalWith_prefix (fun i x q' o' r' h => (ih i x q' o' r' h).1) _ _ run,
    fun legal k held => ?_⟩
  change (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.member x).evalWith cc
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.member x).entry q = .ok (out, rest) at run
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.member at run
  keep_backing_member run ih legal k

set_option maxHeartbeats 2000000 in
-- Backing-key preservation for `quote.closure.call_once.member`.
private theorem backingQuoteMember_1 (o : Option InputId) (scopeBacking : ScopeBacking o) (x : QIn 1) :
    Leap.Host.Occurrence.MBodySpec (QuoteSpec o) (QuoteSpec o 1 x) (qMembers 1 x) := by
  intro cc ih q out rest run
  refine ⟨mbody_evalWith_prefix (fun i x q' o' r' h => (ih i x q' o' r' h).1) _ _ run,
    fun legal k held => ?_⟩
  change (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member x).evalWith cc
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member x).entry q = .ok (out, rest) at run
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member at run
  keep_backing_member run ih legal k

set_option maxHeartbeats 2000000 in
-- Backing-key preservation for `quote_body.member`.
private theorem backingQuoteMember_2 (o : Option InputId) (scopeBacking : ScopeBacking o) (x : QIn 2) :
    Leap.Host.Occurrence.MBodySpec (QuoteSpec o) (QuoteSpec o 2 x) (qMembers 2 x) := by
  intro cc ih q out rest run
  refine ⟨mbody_evalWith_prefix (fun i x q' o' r' h => (ih i x q' o' r' h).1) _ _ run,
    fun legal k held => ?_⟩
  change (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote_body.member x).evalWith cc
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote_body.member x).entry q = .ok (out, rest) at run
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.quote_body.member at run
  keep_backing_member run ih legal k

set_option maxHeartbeats 2000000 in
-- Backing-key preservation for `quote.closure.call_once_loop1.member`.
private theorem backingQuoteMember_3 (o : Option InputId) (x : QIn 3) :
    Leap.Host.Occurrence.MBodySpec (QuoteSpec o) (QuoteSpec o 3 x) (qMembers 3 x) := by
  intro cc ih q out rest run
  refine ⟨mbody_evalWith_prefix (fun i x q' o' r' h => (ih i x q' o' r' h).1) _ _ run,
    fun legal k held => ?_⟩
  change (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member x).evalWith cc
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member x).entry q = .ok (out, rest) at run
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member at run
  keep_backing_member run ih legal k

theorem quoteBackingFromScope (o : Option InputId) (scopeBacking : ScopeBacking o) : QuoteBacking o := by
  intro i x q out rest run
  refine Body.mutual_spec (spec := QuoteSpec o) qMembers ?_ i x q out rest run
  intro j
  fin_cases j
  · exact backingQuoteMember_0 o
  · exact backingQuoteMember_1 o scopeBacking
  · exact backingQuoteMember_2 o scopeBacking
  · exact backingQuoteMember_3 o

set_option maxHeartbeats 3800000 in
-- Unfolding `Engine.eval_term` with `scopeBacking` and `quoteBacking`.
theorem Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_term.backing_body_frame :
    body_backing_spec Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_term := by
  intro o key en v q rest out legal run held
  have scopeBacking : ScopeBacking o := scopeBackingFrame o
  have quoteBacking : QuoteBacking o := quoteBackingFromScope o scopeBacking
  keep_backing_body run legal

set_option maxHeartbeats 3800000 in
-- Unfolding `Engine.types_agree` with `scopeBacking` and `quoteBacking`.
theorem Leap.Host.Twin.Body.Kernel.nbe.Engine.types_agree.backing_body_frame :
    body_backing_spec Leap.Host.Twin.Body.Kernel.nbe.Engine.types_agree := by
  intro o key en a b q rest out legal run held
  have scopeBacking : ScopeBacking o := scopeBackingFrame o
  have quoteBacking : QuoteBacking o := quoteBackingFromScope o scopeBacking
  keep_backing_body run legal

set_option maxHeartbeats 3800000 in
-- Unfolding `Engine.infer_term` with `scopeBacking` and `quoteBacking`.
theorem Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_term.backing_body_frame :
    body_backing_spec Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_term := by
  intro o key en check v q rest out legal run held
  have scopeBacking : ScopeBacking o := scopeBackingFrame o
  have quoteBacking : QuoteBacking o := quoteBackingFromScope o scopeBacking
  keep_backing_body run legal

set_option maxHeartbeats 3800000 in
-- Unfolding `Engine.read_back` with `scopeBacking` and `quoteBacking`.
theorem Leap.Host.Twin.Body.Kernel.nbe.Engine.read_back.backing_body_frame :
    body_backing_spec Leap.Host.Twin.Body.Kernel.nbe.Engine.read_back := by
  intro o key en v q rest out legal run held
  have scopeBacking : ScopeBacking o := scopeBackingFrame o
  have quoteBacking : QuoteBacking o := quoteBackingFromScope o scopeBacking
  keep_backing_body run legal

set_option maxHeartbeats 3800000 in
-- Unfolding `Engine.check_decl_type` with `scopeBacking` and `quoteBacking`.
theorem Leap.Host.Twin.Body.Kernel.nbe.Engine.check_decl_type.backing_body_frame :
    body_backing_spec Leap.Host.Twin.Body.Kernel.nbe.Engine.check_decl_type := by
  intro o key en ty q rest out legal run held
  have scopeBacking : ScopeBacking o := scopeBackingFrame o
  have quoteBacking : QuoteBacking o := quoteBackingFromScope o scopeBacking
  keep_backing_body run legal

set_option maxHeartbeats 3800000 in
-- Unfolding `Engine.check_decl_value` with `scopeBacking` and `quoteBacking`.
theorem Leap.Host.Twin.Body.Kernel.nbe.Engine.check_decl_value.backing_body_frame :
    body_backing_spec Leap.Host.Twin.Body.Kernel.nbe.Engine.check_decl_value := by
  intro o key en v ty q rest out legal run held
  have scopeBacking : ScopeBacking o := scopeBackingFrame o
  have quoteBacking : QuoteBacking o := quoteBackingFromScope o scopeBacking
  keep_backing_body run legal

theorem Leap.Host.Twin.Body.Kernel.nbe.Engine.is_level_zero.backing_body_frame :
    body_backing_spec Leap.Host.Twin.Body.Kernel.nbe.Engine.is_level_zero := by
  intro o key en l q rest out legal run held
  rw [Twin.Body.Kernel.nbe.Engine.is_level_zero.eq_body] at run
  exact Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq.backing_body_frame
    o key en l 0#u32 q rest out legal run held

set_option maxHeartbeats 2000000 in
-- Unfolding `check.check_typed` across its type, theorem-level, value, and diagnostic branches.
theorem Leap.Host.Twin.Body.Kernel.check.check_typed.backing_body_frame :
    body_backing_spec Leap.Host.Twin.Body.Kernel.check.check_typed := by
  intro o key en d value isThm q rest out legal run held
  keep_backing_body run legal

end Layered.Stateful.BackingKey

namespace Layered.Stateful

/-- Any returning run of `check.check_typed` on a legal cursor preserves term-store backing and
exact level-map flat backing, unconditionally on the verdict. -/
theorem check_typed_backingP
    {o : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {d : env.Decl} {value : Option U32} {isThm : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let b := Twin.Body.Kernel.check.check_typed en d value isThm
      b.eval b.entry q = .ok ((r, en'), rest)) :
    Layered.Stateful.TermsBackingKept en.t en'.t ∧ Layered.Session.MapKeep en.t en'.t := by
  have fit := BackingKey.Leap.Host.Twin.Body.Kernel.check.check_typed.backing_body_frame
    o (BackingKey.termsBackingKey en.t) en d value isThm q rest (r, en') legal run
    (BackingKey.TermsFit.self en.t)
  exact BackingKey.TermsFit.to_kept_map fit.2

end Layered.Stateful
