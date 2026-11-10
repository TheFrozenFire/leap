import Proof.Spec.ExecutionContracts
import Proof.Spec.ExecutionKeyEnvironment
import Proof.Nbe.MemoBE

open Aeneas Aeneas.Std Result ConLeche Proof.Fixpoint

namespace Kernel.Proof.ModelConstruction
open Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

universe v
variable {V : Type v} {source : Reading V}

/-- The generated memo evaluator preserves root-independent provenance on
hits, misses, free-term bypasses and Rust errors. Miss registration uses the
actual recursive result and output ghost; its induction hypotheses are the
two evaluator callbacks and their ordinary execution/footprint contracts. -/
theorem eval_memo_dependency_body (history : Spec.DeclHistory) (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions)
    (ordinary : CoreSpec W names fs)
    (bypass : DependencyEvalSemantics history W source names (fun self env term =>
      Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once
        fs (env, term) self))
    (miss : DependencyEvalSemantics history W source names (fun self env term =>
      Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once
        fs (env, term) self)) :
    DependencyEvalSemantics history W source names (Proof.Core.eval_memo (Proof.Core.body fs)) := by
  intro self env term out called ghost frame capture invariant cache represented below usable termScope
  dsimp only [Proof.Core.eval_memo, Proof.Core.body] at called
  obtain ⟨view, viewed, called⟩ := bind_eq_ok called
  obtain ⟨free, freeRead, called⟩ := bind_eq_ok called
  have freeGate := has_free_scoped invariant viewed termScope freeRead
  split at called
  · exact guarded_dependency_eval_contract
      { call_once := Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs }
      (fun env term => (env, term)) bypass self env term out called ghost frame capture
        invariant cache represented below usable termScope
  · rename_i notFree
    have closed : ¬ HasFree W term := fun occurs => notFree (freeGate.mpr occurs)
    have origin : ghost.termOrigin W frame env term = ghost.handles.env env := by
      simp only [Ghost.termOrigin, termOrigin_closed closed]
      cases ghost.handles.env env <;> rfl
    obtain ⟨⟨keyResult, keyEngine⟩, normalized, called⟩ := bind_eq_ok called
    obtain ⟨keyGhost, keyFrame, keyGhosts, keyFrames, keyInvariant, keyStorage, keyPost⟩ :=
      keyEnv_execution_restricts invariant represented below usable normalized
    have keyCache := cache.mono keyStorage.toStoreExtends keyGhosts
      (congrArg Prod.fst (keyEnv_support_tables represented normalized))
    have keyIds : keyEngine.s.local_ids = self.s.local_ids :=
      congrArg Prod.snd (keyEnv_support_tables represented normalized)
    have keyFlow : DependencyFrameFlow history source frame keyFrame :=
      .of_zero_footprint invariant.frame keyInvariant.frame keyFrames
        (fun _ _ _ _ _ => by rw [keyIds])
    cases keyResult with
    | Err err =>
      cases Result.ok_injective called
      exact ⟨keyGhost, keyFrame, keyGhosts, keyFrames, keyInvariant, keyStorage,
        keyCache, keyFlow, fun _ success => by cases success⟩
    | Ok keyEnv =>
      obtain ⟨keyCapture, keyRead, restriction, keyOrigin, agreement⟩ := keyPost keyEnv rfl
      have keyBound : keyEnv.val < U32.max := by
        have := keyInvariant.store.bounds.env_lt keyRead
        omega
      have keyUsable : keyGhost.UsableEnv keyFrame keyEnv :=
        keyOrigin _ (keyFrames.allows usable)
      have keyTermOrigin : keyGhost.termOrigin W keyFrame keyEnv term = keyGhost.handles.env keyEnv := by
        simp only [Ghost.termOrigin, termOrigin_closed closed]
        cases keyGhost.handles.env keyEnv <;> rfl
      obtain ⟨key, packed, called⟩ := bind_eq_ok called
      obtain ⟨found, lookup, called⟩ := bind_eq_ok called
      cases found with
      | some handle =>
        cases Result.ok_injective called
        obtain ⟨actualEnv, actualTerm, actualCapture, result, actualKey, actualRead,
          resultRead, resultBound, resultOrigin, resultEvidence⟩ :=
          keyInvariant.cache.eval key handle (table_get_has (pack_ne_empty packed keyBound) lookup)
        obtain ⟨rfl, rfl⟩ := pack_inj ((pack_val packed).symm.trans actualKey)
        cases Reads.functional actualRead keyRead
        obtain ⟨sameResult, sameRead, supportEvidence⟩ :=
          keyCache.lookup lookup (pack_ne_empty packed keyBound) (pack_val packed) keyRead
        cases Reads.functional sameRead resultRead
        refine ⟨keyGhost, keyFrame, keyGhosts, keyFrames, keyInvariant, keyStorage,
          keyCache, keyFlow, fun value success => ?_⟩
        cases success
        refine ⟨result, resultRead, fun k bound => resultBound k (restriction.below bound), ?_, ?_, ?_⟩
        · rw [origin]
          exact resultOrigin.trans keyOrigin
        · intro replay current permitted
          rw [origin] at permitted
          exact EvalD.agree (resultEvidence replay current (keyOrigin replay permitted)) agreement
        · rw [origin]
          exact (supportEvidence.normalized agreement restriction).restrict keyOrigin
      | none =>
        obtain ⟨⟨result, engine⟩, recursive, called⟩ := bind_eq_ok called
        have keyBelow : keyCapture.Below keyFrame.depth := by
          rw [keyFrames.depth]
          exact restriction.below below
        have keyScope : TermScoped W keyFrame.termLocals.length term := by
          rw [keyFrames.termLocals]
          exact termScope
        obtain ⟨laterGhost, laterFrame, ghosts, frames, valid, storage, laterCache, flow, post⟩ :=
          guarded_dependency_eval_contract
            { call_once := Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs }
            (fun env term => (env, term)) miss keyEngine keyEnv term _ recursive
              keyGhost keyFrame keyCapture keyInvariant keyCache keyRead keyBelow keyUsable keyScope
        cases result with
        | Err err =>
          cases Result.ok_injective called
          exact ⟨laterGhost, laterFrame, keyGhosts.trans ghosts keyStorage, keyFrames.trans frames,
            valid, keyStorage.trans storage, laterCache, keyFlow.trans flow, fun _ success => by cases success⟩
        | Ok handle =>
          obtain ⟨value, valueRead, valueBound, valueOrigin, valueEvidence, supportEvidence⟩ := post handle rfl
          rw [keyTermOrigin] at valueOrigin valueEvidence supportEvidence
          obtain ⟨updated, inserted, called⟩ := bind_eq_ok called
          cases Result.ok_injective called
          have sameOrigin : laterGhost.handles.env keyEnv = keyGhost.handles.env keyEnv :=
            ghosts.envOrigin keyRead
          have validInserted := valid.setEval inserted (pack_val packed) (keyRead.mono storage) valueRead
            valueBound (by rw [sameOrigin]; exact valueOrigin)
            (by rw [sameOrigin]; exact valueEvidence) (by
              intro n scopedTerm capturePrefix
              have footprint := guarded_eval_footprint
                { call_once := Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs }
                (fun env term => (env, term)) ordinary.eval_memo_closure_1_call_once_footprint
                keyEngine keyEnv term _ recursive keyGhost keyFrame keyCapture
                  keyInvariant keyRead keyBelow keyUsable keyScope n keyInvariant.prefixes scopedTerm capturePrefix
              obtain ⟨actual, actualRead, actualPrefix⟩ := footprint.2.2 handle rfl
              exact Reads.functional actualRead valueRead ▸ actualPrefix)
          have registered := laterCache.setEval inserted (pack_val packed) (keyRead.mono storage)
            valueRead (by rw [sameOrigin]; exact supportEvidence)
          have written := StoreExtends.evalTable (Rd.ofEngine names engine) updated
          refine ⟨laterGhost, laterFrame, keyGhosts.trans ghosts keyStorage, keyFrames.trans frames,
            validInserted, keyStorage.trans (storage.trans written.issued), registered, keyFlow.trans flow,
            fun returned success => ?_⟩
          cases success
          refine ⟨value, valueRead.mono written,
            fun k bound => valueBound k (restriction.below bound), ?_, ?_, ?_⟩
          · rw [origin]
            exact valueOrigin.trans keyOrigin
          · intro replay current permitted
            rw [origin] at permitted
            exact EvalD.agree (valueEvidence replay current (keyOrigin replay permitted)) agreement
          · rw [origin]
            exact (supportEvidence.normalized agreement restriction).restrict keyOrigin

end Kernel.Proof.ModelConstruction
