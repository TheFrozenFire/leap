import Proof.Inductive.DefinitionValueCertificates
import Proof.Inductive.CheckerProposition
import Proof.Inductive.EvaluatorIssuance

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Exact value-checking calls retained by successful generated declaration checking. -/
inductive DeclarationValueCalls (before : nbe.Engine) (declaration : env.Decl) :
    Option U32 → nbe.Engine → Prop
  | none : DeclarationValueCalls before declaration none before
  | some {value inferred evaluated after valueType declaredCode} :
      nbe.Engine.infer_term before true value = ok (.Ok valueType, inferred) →
      nbe.Engine.eval_term inferred declaration.ty = ok (.Ok declaredCode, evaluated) →
      nbe.Engine.types_agree evaluated valueType declaredCode = ok (.Ok true, after) →
      DeclarationValueCalls before declaration (some value) after

/-- The optional proposition test actually performed before checking a declaration body. -/
inductive DeclarationPropositionCall (before : nbe.Engine) (type : nbe.V) : Bool → nbe.Engine → Prop
  | skip : DeclarationPropositionCall before type false before
  | check {after} : nbe.Engine.is_sort_zero before type = ok (.Ok true, after) →
      DeclarationPropositionCall before type true after

/-- Successful `check_typed` retains its actual type inference, sort exposure, optional proposition test, and optional typed body comparison. -/
theorem check_typed_calls {before after declaration value theorem_}
    (accepted : check.check_typed before declaration value theorem_ = ok (.Ok (), after)) :
    ∃ type inferred level sorted started,
      nbe.Engine.infer_term before true declaration.ty = ok (.Ok type, inferred) ∧
      nbe.Engine.level_of_sort inferred type = ok (.Ok level, sorted) ∧
      DeclarationPropositionCall sorted type theorem_ started ∧
      DeclarationValueCalls started declaration value after := by
  unfold check.check_typed at accepted
  obtain ⟨⟨typeResult, inferred⟩, inference, accepted⟩ := bind_eq_ok accepted
  cases typeResult with
  | Err error => simp at accepted
  | Ok type =>
    obtain ⟨⟨sortResult, sorted⟩, exposure, accepted⟩ := bind_eq_ok accepted
    cases sortResult with
    | Err error => simp at accepted
    | Ok level =>
      obtain ⟨branch, selected, accepted⟩ := bind_eq_ok accepted
      have selectedPrefix : ∃ started, branch = Sum.inl started ∧
          DeclarationPropositionCall sorted type theorem_ started := by
        cases theorem_ with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at selected
          cases Result.ok_injective selected
          exact ⟨sorted, rfl, .skip⟩
        | true =>
          simp only [↓reduceIte] at selected
          obtain ⟨⟨verdict, tested⟩, call, selected⟩ := bind_eq_ok selected
          cases verdict with
          | Err error => cases Result.ok_injective selected; simp at accepted
          | Ok answer =>
            cases answer with
            | false => obtain ⟨_, _, selected⟩ := bind_eq_ok selected; cases Result.ok_injective selected; simp at accepted
            | true => cases Result.ok_injective selected; exact ⟨tested, rfl, .check call⟩
      obtain ⟨started, rfl, proposition⟩ := selectedPrefix
      refine ⟨type, inferred, level, sorted, started, inference, exposure, proposition, ?_⟩
      cases value with
      | none => cases Result.ok_injective accepted; exact .none
      | some value =>
        obtain ⟨⟨valueResult, inferredValue⟩, inferenceValue, accepted⟩ := bind_eq_ok accepted
        cases valueResult with
        | Err error => simp at accepted
        | Ok valueType =>
          obtain ⟨⟨evalResult, evaluated⟩, evaluation, accepted⟩ := bind_eq_ok accepted
          cases evalResult with
          | Err error => simp at accepted
          | Ok declaredCode =>
            obtain ⟨⟨compareResult, compared⟩, comparison, accepted⟩ := bind_eq_ok accepted
            cases compareResult with
            | Err error => simp at accepted
            | Ok equal =>
              cases equal with
              | false => obtain ⟨_, _, accepted⟩ := bind_eq_ok accepted; simp at accepted
              | true => cases Result.ok_injective accepted; exact .some inferenceValue evaluation comparison

/-- Full checker posts retain the exact ghost/frame extension and issued storage as well as the readable state. -/
theorem constructorState_post_full {α names before after result Q}
    (state : ConstructorState names before)
    (post : @CheckerPost α state.world names state.ghost state.frame before.en
      (.Ok result, after.en) state.ambient.assignment Q) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      GhostExtends state.ghost target.ghost (Rd.ofEngine names before.en) ∧
      FrameGrows state.frame target.frame ∧
      EngineExtends state.ghost target.ghost (Rd.ofEngine names before.en) (Rd.ofEngine names after.en) ∧
      Q target.world target.frame target.ghost (Rd.ofEngine names after.en) result := by
  obtain ⟨world, extension, environment, locals, nodes, levels, carry, wf,
    ghost, frame, hg, hf, valid, storage, checked⟩ := post result rfl
  have telescope : LocalContextReads after.en.t after.en.env after.en.locals.val state.context := by
    rw [locals]
    exact localContextReads_mono state.telescope
      ⟨arenaExtends_of_prefix nodes, arenaExtends_of_prefix levels, by rw [environment]; exact .refl _⟩
  let target : ConstructorState names after :=
    ⟨world, ghost, frame, state.context, state.ambient, valid,
      carry _ (by intro index bound; rfl) state.store, telescope⟩
  exact ⟨target, ⟨environment, nodes, levels, extension, List.prefix_refl _, hf.extends_⟩,
    hg, hf, storage, checked⟩

/-- The arena readings of a checker phase agree with its source and target worlds. -/
theorem ConstructorStateExtension.worldReading {names before after source target}
    (extension : @ConstructorStateExtension names before after source target) :
    ReadingExtends source.world.terms target.world.terms source.world.environment target.world.environment := by
  rw [← source.invariant.world.storage, ← target.invariant.world.storage,
    ← source.invariant.world.environment, ← target.invariant.world.environment]
  exact extension.reading

/-- Complete declaration checks retain the type certificate and exact declared-type agreement for an original body. -/
def TypedDeclarationCertificates (world : World) (parameters : List ConLeche.Name)
    (declaration : env.Decl) (value : Option U32) : Prop :=
  Nonempty (CheckedBody world parameters declaration.ty) ∧
    ∀ body, value = some body → Nonempty (CheckedDefinitionValue world parameters body declaration.ty)

/-- Successful generated declaration checking preserves the full evaluator invariant and the next phase's issuance bounds, including theorem proposition testing and definition-value comparison. -/
theorem check_typed_state {names before after declaration value theorem_ parameters expression}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (state : ConstructorState names before)
    (bounds : CheckerPhaseBounds state.ghost before.en.s)
    (typeReading : ExprReads before.en.t before.en.env noLocals declaration.ty expression)
    (valueReading : ∀ body, value = some body → ∃ expression,
      ExprReads before.en.t before.en.env noLocals body expression)
    (params : state.frame.params = parameters)
    (accepted : check.check_typed before.en declaration value theorem_ = ok (.Ok (), after.en)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      CheckerPhaseBounds target.ghost after.en.s ∧ TypedDeclarationCertificates target.world parameters declaration value := by
  obtain ⟨type, inferred, level, sorted, started, inference, exposure, proposition, valueCalls⟩ := check_typed_calls accepted
  have scopeType : Needs.TermScoping state.world state.frame declaration.ty :=
    Needs.TermScoping.of_read (fun _ _ stored => state.invariant.worldNode stored)
      (by intro index ty impossible; cases impossible) typeReading
  obtain ⟨first, extension1, ghost1, frame1, storage1, output⟩ := constructorState_post_full
    (after := {en := inferred}) state
    (checker_infer_term_terms (core state.world) inference state.invariant state.store.terms
      state.invariant.store.rootEnv (by trivial) scopeType.bound)
  obtain ⟨code, codeRead, codeBelow, codeUsable, typing⟩ := output
  have origin := frame1.usable (checker_term_origin state.invariant declaration.ty)
  have usable : first.ghost.UsableVal first.frame type := codeUsable _ origin
  have typeCertificate : CheckedBody first.world parameters declaration.ty :=
    checkedBody_of_inv first.invariant (typeReading.mono extension1.reading)
      ⟨first.frame, code, frame1.extends_.params.trans params,
        extension1.world.toWorldExtends.derives (inv_closed state.invariant)
          (typing.here first.invariant.current origin)⟩
  unfold nbe.Engine.level_of_sort at exposure
  obtain ⟨⟨verdict, sortEngine⟩, sortCall, exposure⟩ := bind_eq_ok exposure
  obtain ⟨second, extension2, ghost2, frame2, storage2, _⟩ := constructorState_post_full
    (after := {en := sorted}) first
    (Needs.TermsEnginePost.of_verdict first.invariant first.store.terms
      (Needs.sort_level (core first.world) inferred type _ sortCall first.ghost first.frame code
        first.invariant codeRead (codeBelow _ (by trivial)) usable) exposure)
  have combined := extension1.trans extension2
  have bounds2 := (bounds.evaluator storage1.issuance).evaluator storage2.issuance
  have stage : ∃ current : ConstructorState names {en := started}, ConstructorStateExtension state current ∧
      CheckerPhaseBounds current.ghost started.s ∧ Nonempty (CheckedBody current.world parameters declaration.ty) := by
    cases proposition with
    | skip =>
      exact ⟨second, combined, bounds2, ⟨typeCertificate.mono extension2.worldReading⟩⟩
    | check call =>
      obtain ⟨third, extension3, _, _, storage3, _⟩ := constructorState_post_full
        (after := {en := started}) second
        (checker_is_sort_zero_spec core call second.invariant (inv_closed second.invariant)
          second.store.terms (codeRead.mono storage2.toStoreExtends)
          (by rw [frame2.depth]; exact codeBelow _ (by trivial))
          (ghost2.usableVal frame2 codeRead usable))
      exact ⟨third, combined.trans extension3, bounds2.evaluator storage3.issuance,
        ⟨typeCertificate.mono (extension2.trans extension3).worldReading⟩⟩
  obtain ⟨current, extension, currentBounds, typeCertificate⟩ := stage
  cases valueCalls with
  | none =>
    exact ⟨current, extension, currentBounds, typeCertificate, by intro body impossible; cases impossible⟩
  | @some body inferredValue evaluated afterValue valueType declaredCode inferValue evalType compare =>
    obtain ⟨bodyExpr, readBody⟩ := valueReading body rfl
    have scopedBody : Needs.TermScoping current.world current.frame body :=
      Needs.TermScoping.of_read (fun _ _ stored => current.invariant.worldNode stored)
        (by intro index ty impossible; cases impossible) (readBody.mono extension.reading)
    have scopedType : Needs.TermScoping current.world current.frame declaration.ty :=
      Needs.TermScoping.of_read (fun _ _ stored => current.invariant.worldNode stored)
        (by intro index ty impossible; cases impossible) (typeReading.mono extension.reading)
    obtain ⟨target, tail, _, _, storage, certificate⟩ := constructorState_post_full (after := after) current
      (definition_value_calls_certificate core inferValue evalType compare current.invariant
        (inv_closed current.invariant) current.store.terms (readBody.mono extension.reading)
        current.invariant.store.rootEnv scopedBody scopedType (extension.frame.params.trans params))
    obtain ⟨typeCertificate⟩ := typeCertificate
    refine ⟨target, extension.trans tail, currentBounds.evaluator storage.issuance,
      ⟨typeCertificate.mono tail.worldReading⟩, ?_⟩
    intro actual equal
    cases Option.some.inj equal
    exact certificate

end Kernel.Proof.Inductive
