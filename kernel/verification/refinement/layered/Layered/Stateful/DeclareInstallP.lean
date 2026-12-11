import LeapRefinement.Transfer.Twin.EnvInstallM4
import LeapRefinement.Transfer.Twin.ParseInstallM4
import Layered.Check.ModuleDeclareFacts
import Layered.Nbe.AllocationBE
import Layered.Stateful.DeclareP
import Layered.Stateful.IdenticalP
import LeapRefinement.Transfer.Twin.DeclarationM4

/-! Lower single constant declarations to the installation body on a legal reply cursor. -/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Layered.Sim Layered.Session Layered.Check

private abbrev DeclareResult := core.result.Result Unit (error_ast.Error error.Diagnostic)

private def IsSingleConstant : declaration.Declaration → Prop
  | .Axiom .. | .Definition .. | .Theorem .. | .Opaque .. => True
  | _ => False

private def LoweredConstant (s s' : parse.Input) (raw : declaration.Declaration)
    (q : Cursor pureSignature) (result : DeclareResult) : Prop :=
  (∃ err, result = .Err err ∧ s' = s) ∨
    ∃ (d : Model.Decl) (row : env.Decl) (val : Option U32) (isThm fp : Bool)
      (pre q₁ : Cursor pureSignature),
      DenotesDeclaration s raw d ∧ DenotesInstallInput s row val isThm d ∧
      (fp = true → isThm = true) ∧ (∀ np trees, d ≠ .inductive np trees) ∧
      (∀ sig qk, d ≠ .quotient sig qk) ∧ q = pre ++ q₁ ∧
      bodyAt (Twin.Body.Kernel.parse.Input.install s row val isThm fp) q₁ = .ok (result, s')

private theorem LoweredConstant.refused {s s' : parse.Input} {raw : declaration.Declaration}
    {q : Cursor pureSignature} {result : DeclareResult}
    {err : error_ast.Error error.Diagnostic} {rest tail : Cursor pureSignature}
    (run : (Body.lift (σ := pureSignature) (.ok ((.Err err : DeclareResult), s))).eval
      (Body.lift (.ok ((.Err err : DeclareResult), s))).entry rest = .ok ((result, s'), tail)) :
    LoweredConstant s s' raw q result := by
  obtain ⟨eq, _⟩ := body_lift_ok run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
  exact .inl ⟨err, rfl, rfl⟩

private theorem declare_constant_lowerP {s s' : parse.Input} {k : Model.K}
    {g : RepGhost} {ctr : Nat} {raw : declaration.Declaration}
    {o : Option InputId} {q : Cursor pureSignature} {result : DeclareResult}
    (hrep : Rep s k g ctr) (single : IsSingleConstant raw)
    (hid : declaration.identical.Input.identical_redeclaration s raw = .ok (.Ok false))
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s raw) q = .ok (result, s')) :
    LoweredConstant s s' raw q result := by
  obtain ⟨rest, run⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.declaration.Input.declare_inner.eq_body] at run
  obtain ⟨answer, mid, duplicate, run⟩ := body_bind_ok run
  have source := identical_redeclaration_src hrep hq duplicate
  have newRow : answer = .Ok false := Result.ok_injective (source.symm.trans hid)
  subst answer
  replace run := (body_dite_neg Bool.false_ne_true).symm.trans run
  have phys := hrep.2.2.1.core
  have wf := phys.terms.store.terms.store
  obtain ⟨pre, hPre⟩ := body_prefix _ _ duplicate
  have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := allReplies_suffix (hPre ▸ hq)
  cases raw with
  | Axiom sig flag =>
    obtain ⟨lowered, q₁, lower, afterLower⟩ := body_bind_ok run
    have sourceLower := declaration.Signature.into_decl_src phys.keys.tables.1 wf legalMid lower
    cases lowered with
    | Err _ => exact LoweredConstant.refused afterLower
    | Ok row =>
      obtain ⟨signature, rawSig, rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq⟩ :=
        into_decl_denotes phys sourceLower
      obtain ⟨front, hFront⟩ := body_prefix _ _ lower
      dsimp only at afterLower
      rw [Twin.Body.Kernel.parse.Input.declaration.eq_body] at afterLower
      exact .inr ⟨.axiom signature flag, row, none, false, false, pre ++ front, q₁, ⟨rawSig, rfl⟩,
        ⟨rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq, rfl, rfl⟩,
        by simp, by simp, by simp, by rw [hPre, hFront, List.append_assoc], bodyAt_of afterLower⟩
  | Definition sig value hints safety =>
    obtain ⟨checked, midValue, valid, run⟩ := body_bind_ok run
    have sourceValue := declaration.Input.valid_expr_src wf legalMid valid
    cases checked with
    | Err _ => exact LoweredConstant.refused run
    | Ok unit =>
      have ⟨body, bodyRead⟩ := valid_expr_denotes phys sourceValue
      obtain ⟨unsafeFlag, raised, run⟩ := body_bind_lift_ok run
      obtain ⟨partialFlag, partialRun, run⟩ := body_bind_lift_ok run
      have u : unsafeFlag = (safetyOfRaw safety == .unsafe) := by
        cases safety <;> exact (Result.ok_injective raised).symm
      have p : partialFlag = (safetyOfRaw safety == .partial) := by
        cases safety <;> exact (Result.ok_injective partialRun).symm
      subst unsafeFlag partialFlag
      obtain ⟨checkedPrefix, hChecked⟩ := body_prefix _ _ valid
      have legalValue := allReplies_suffix (hChecked ▸ legalMid)
      obtain ⟨lowered, q₁, lower, afterLower⟩ := body_bind_ok run
      have sourceLower := declaration.Signature.into_decl_src phys.keys.tables.1 wf legalValue lower
      cases lowered with
      | Err _ => exact LoweredConstant.refused afterLower
      | Ok row =>
        obtain ⟨signature, rawSig, rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq⟩ :=
          into_decl_denotes phys sourceLower
        obtain ⟨lowerPrefix, hLower⟩ := body_prefix _ _ lower
        dsimp only at afterLower
        rw [Twin.Body.Kernel.parse.Input.declaration.eq_body] at afterLower
        exact .inr ⟨.definition signature body (hintsOfRaw hints) (safetyOfRaw safety),
          row, some value, false, false, pre ++ checkedPrefix ++ lowerPrefix, q₁,
          ⟨rawSig, bodyRead, rfl, rfl⟩,
          ⟨value, hints, rowSig, nodup, bodyRead, rfl, kindEq, unsafeEq, partialEq, identityEq, rfl, rfl⟩,
          by simp, by simp, by simp, by rw [hPre, hChecked, hLower]; simp only [List.append_assoc],
          bodyAt_of afterLower⟩
  | Theorem sig value =>
    obtain ⟨checked, midValue, valid, run⟩ := body_bind_ok run
    have sourceValue := declaration.Input.valid_expr_src wf legalMid valid
    cases checked with
    | Err _ => exact LoweredConstant.refused run
    | Ok unit =>
      have ⟨body, bodyRead⟩ := valid_expr_denotes phys sourceValue
      obtain ⟨checkedPrefix, hChecked⟩ := body_prefix _ _ valid
      have legalValue := allReplies_suffix (hChecked ▸ legalMid)
      obtain ⟨lowered, q₁, lower, afterLower⟩ := body_bind_ok run
      have sourceLower := declaration.Signature.into_decl_src phys.keys.tables.1 wf legalValue lower
      cases lowered with
      | Err _ => exact LoweredConstant.refused afterLower
      | Ok row =>
        obtain ⟨signature, rawSig, rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq⟩ :=
          into_decl_denotes phys sourceLower
        obtain ⟨lowerPrefix, hLower⟩ := body_prefix _ _ lower
        dsimp only at afterLower
        rw [Twin.Body.Kernel.parse.Input.typed_theorem.eq_body] at afterLower
        exact .inr ⟨.theorem signature body, row, some value, true, true,
          pre ++ checkedPrefix ++ lowerPrefix, q₁, ⟨rawSig, bodyRead⟩,
          ⟨value, rowSig, nodup, bodyRead, kindEq, unsafeEq, partialEq, identityEq, rfl, rfl⟩,
          by simp, by simp, by simp, by rw [hPre, hChecked, hLower]; simp only [List.append_assoc],
          bodyAt_of afterLower⟩
  | Opaque sig value flag =>
    obtain ⟨checked, midValue, valid, run⟩ := body_bind_ok run
    have sourceValue := declaration.Input.valid_expr_src wf legalMid valid
    cases checked with
    | Err _ => exact LoweredConstant.refused run
    | Ok unit =>
      have ⟨body, bodyRead⟩ := valid_expr_denotes phys sourceValue
      obtain ⟨checkedPrefix, hChecked⟩ := body_prefix _ _ valid
      have legalValue := allReplies_suffix (hChecked ▸ legalMid)
      obtain ⟨lowered, q₁, lower, afterLower⟩ := body_bind_ok run
      have sourceLower := declaration.Signature.into_decl_src phys.keys.tables.1 wf legalValue lower
      cases lowered with
      | Err _ => exact LoweredConstant.refused afterLower
      | Ok row =>
        obtain ⟨signature, rawSig, rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq⟩ :=
          into_decl_denotes phys sourceLower
        obtain ⟨lowerPrefix, hLower⟩ := body_prefix _ _ lower
        dsimp only at afterLower
        rw [Twin.Body.Kernel.parse.Input.declaration.eq_body] at afterLower
        exact .inr ⟨.opaque signature body flag, row, some value, false, false,
          pre ++ checkedPrefix ++ lowerPrefix, q₁, ⟨rawSig, bodyRead, rfl⟩,
          ⟨value, rowSig, nodup, bodyRead, kindEq, unsafeEq, partialEq, identityEq, rfl, rfl⟩,
          by simp, by simp, by simp, by rw [hPre, hChecked, hLower]; simp only [List.append_assoc],
          bodyAt_of afterLower⟩
  | Inductive _ | Quotient _ _ | MutualDefinitions _ _ => exact single.elim

set_option maxHeartbeats 1000000 in
/-- A deferred install queues the job with the limits returned by the host. -/
theorem deferred_install_queueP {after s' : parse.Input}
    {row : alloc.sync.Arc env.Decl} {value : Option U32} {isThm : Bool}
    {ctx : alloc.sync.Arc synthetic.Context} {result : DeclareResult} {q : Cursor pureSignature}
    (run : bodyAt ((Body.read (σ := pureSignature) .limitsDeclaring ()).bind fun limits =>
      Body.lift (do
        let jobs ← alloc.vec.Vec.push after.jobs
          ({ decl := row, value, «theorem» := isThm, limits, context := ctx } : parse.Job)
        let count ← lift (Usize.wrapping_add after.count 1#usize)
        Result.ok ((.Ok () : DeclareResult), { after with jobs, count }))) q = Result.ok (result, s')) :
    result = .Ok () ∧
    ∃ limits,
      s'.jobs.val = after.jobs.val ++
        [⟨row, value, isThm, limits, ctx⟩] ∧ s' = { after with count := s'.count, jobs := s'.jobs } := by
  obtain ⟨_, run⟩ := of_bodyAt run
  obtain ⟨limits, _, _, run⟩ := body_bind_ok run
  have source := (body_lift_ok run).1
  obtain ⟨_, append, source⟩ := bind_eq_ok source
  obtain ⟨_, _, source⟩ := bind_eq_ok source
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective source).symm
  exact ⟨rfl, limits, Layered.Nbe.vec_push_eq append, rfl⟩

end Layered.Stateful

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors Layered.Check

private abbrev Verdict := core.result.Result Unit (error_ast.Error error.Diagnostic)

set_option maxHeartbeats 1500000 in
/-- Replay declaration insertion and its spelling-triggered context refresh in an idle view. -/
theorem parse.Input.insert_decl_arc_idle_of_frame_src
    {s out : parse.Input} {row : alloc.sync.Arc env.Decl} {result : Verdict}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF s.env.names) (unpackedNames : s.env.name_map.flat = none)
    (unpackedDecls : s.env.decls.flat = none) (idle : s.views.current = none)
    (empty : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.«local» = Result.ok 0#usize)
    (keepDecls : ∀ ev, s.env.insert_arc row = Result.ok (.Ok (), ev) → ev.decls.flat = none)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.insert_decl_arc s row).eval
      (Twin.Body.Kernel.parse.Input.insert_decl_arc s row).entry q = Result.ok ((result, out), rest)) :
    s.insert_decl_arc row = Result.ok (result, out) := by
  rw [Twin.Body.Kernel.parse.Input.insert_decl_arc.eq_body] at run
  rw [parse.Input.insert_decl_arc.eq_def]
  obtain ⟨_, getRow, run⟩ := body_bind_lift_ok run
  rw [getRow, bind_ok]
  obtain ⟨⟨verdict, ev⟩, _, insert, run⟩ := body_bind_ok run
  have source := env.Environment.insert_arc_unpacked_src unpackedDecls names legal insert
  simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
  cases verdict with
  | Err err => exact (body_lift_ok run).1
  | Ok u =>
    cases u
    dsimp only at run ⊢
    obtain ⟨_, pre⟩ := body_prefix _ _ insert
    replace legal := allReplies_suffix (pre ▸ legal)
    have ⟨namesEq, mapEq, _, _⟩ := env_insert_arc_name_tables source
    obtain ⟨flag, _, spelling, run⟩ := body_bind_ok run
    rw [synthetic.is_spelling_src (namesEq.symm ▸ names) legal spelling, bind_ok]
    by_cases refreshed : flag = true
    · rw [ite_eq_left refreshed]
      replace run := (body_dite_pos refreshed).symm.trans run
      obtain ⟨_, pre⟩ := body_prefix _ _ spelling
      obtain ⟨_, _, refresh, run⟩ := body_bind_ok run
      rw [parse.views.Input.refresh_context_idle_src (s := { s with env := ev }) idle empty (mapEq.symm ▸ unpackedNames)
        (keepDecls ev source) (allReplies_suffix (pre ▸ legal)) refresh, bind_ok]
      exact (body_lift_ok run).1
    · rw [ite_eq_right refreshed]
      exact (body_lift_ok ((body_dite_neg refreshed).symm.trans run)).1

end Leap.Host.Transfer
