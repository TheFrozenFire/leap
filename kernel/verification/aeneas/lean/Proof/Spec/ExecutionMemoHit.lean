import Proof.Spec.ExecutionMemo
import Proof.Nbe.MemoBE
import Proof.Spec.ExecutionKeyEnvironment

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.ModelConstruction
open Nbe

universe v
variable {V : Type v} {source : Reading V}

/-- The generated key-normalization and evaluation-table hit compose on the
same output ghost as the ordinary cache invariant. Cached provenance replays
for the current root, through the actual key restriction, at every supported
frame. Neither bounds nor ordinary origin evidence is replaced. -/
theorem normalized_eval_memo_hit {history W names ghost frame self env capture term
    after keyEnv key value root}
    (invariant : Inv W ghost frame names self)
    (cache : EvalSupportCache history W source ghost (Rd.ofEngine names self))
    (represented : EnvRep (Rd.ofEngine names self) env capture)
    (below : capture.Below frame.depth) (usable : ghost.UsableEnv frame env)
    (closed : ¬ HasFree W term)
    (captureSupport : Supported source
      (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.capture capture))
    (termSupport : Supported source
      (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.term term))
    (normalized : nbe.Engine.key_env self env term = ok (.Ok keyEnv, after))
    (packed : table.pack keyEnv term = ok key)
    (found : table.Table.get nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      after.s.eval key = ok (some value)) :
    EnginePost W names ghost frame self (.Ok value, after) (fun frame' ghost' =>
      ValOut capture.Below (ghost.termOrigin W frame env term)
        (fun replay result => EvalD W replay capture term result ∧
          (Supported source
            (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.frame replay) →
            DependencyDerives history root W source replay (.eval capture term result))) frame' ghost') := by
  obtain ⟨laterGhost, laterFrame, ghosts, frames, valid, storage, post⟩ :=
    keyEnv_execution_restricts invariant represented below usable normalized
  obtain ⟨keyCapture, keyReading, restriction, origin, agreement⟩ := post keyEnv rfl
  have keyBound : keyEnv.val < U32.max := by
    have := valid.store.bounds.env_lt keyReading
    omega
  have nonempty := pack_ne_empty packed keyBound
  have transported := cache.mono storage.toStoreExtends ghosts (congrArg Prod.fst (keyEnv_support_tables represented normalized))
  obtain ⟨actualEnv, actualTerm, actualCapture, result, actualKey, actualReading,
    resultReading, resultBound, resultOrigin, ordinary⟩ :=
    valid.cache.eval key value (table_get_has nonempty found)
  obtain ⟨rfl, rfl⟩ := pack_inj ((pack_val packed).symm.trans actualKey)
  cases Reads.functional actualReading keyReading
  obtain ⟨sameResult, sameReading, provenance⟩ :=
    transported.lookup found nonempty (pack_val packed) keyReading
  cases Reads.functional sameReading resultReading
  have replayEvidence := (provenance.normalized agreement restriction).restrict origin
  have originalOrigin : ghost.termOrigin W frame env term = ghost.handles.env env := by
    simp only [Ghost.termOrigin, termOrigin_closed closed]
    cases ghost.handles.env env <;> rfl
  refine ⟨laterGhost, laterFrame, ghosts, frames, valid, storage, fun handle success => ?_⟩
  cases success
  refine ⟨result, resultReading, fun bound captureBound => resultBound bound
    (restriction.below captureBound), ?_, ?_⟩
  · rw [originalOrigin]
    exact resultOrigin.trans origin
  · intro replay current permitted parameters scope
    rw [originalOrigin] at permitted
    exact ⟨EvalD.agree (ordinary replay current (origin replay permitted)) agreement,
      fun support => replayEvidence root replay current permitted support captureSupport termSupport⟩


/-- The hit branch of the generated memo evaluator returns the observed table
handle and retains dependency support on the same output ghost. The premises
are the executed prefix calls and the reusable companion cache invariant. -/
theorem eval_memo_hit_execution_support {history W names ghost frame self env capture term
    after keyEnv key value root view fs}
    (invariant : Inv W ghost frame names self)
    (cache : EvalSupportCache history W source ghost (Rd.ofEngine names self))
    (represented : EnvRep (Rd.ofEngine names self) env capture)
    (below : capture.Below frame.depth) (usable : ghost.UsableEnv frame env)
    (termScope : TermScoped W frame.termLocals.length term)
    (captureSupport : Supported source
      (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.capture capture))
    (termSupport : Supported source
      (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.term term))
    (viewed : nbe.Engine.view self = ok view)
    (free : nbe.View.has_free view term = ok false)
    (normalized : nbe.Engine.key_env self env term = ok (.Ok keyEnv, after))
    (packed : table.pack keyEnv term = ok key)
    (found : table.Table.get nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      after.s.eval key = ok (some value)) :
    Proof.Core.eval_memo (Proof.Core.body fs) self env term = ok (.Ok value, after) ∧
    EnginePost W names ghost frame self (.Ok value, after) (fun frame' ghost' =>
      ValOut capture.Below (ghost.termOrigin W frame env term)
        (fun replay result => EvalD W replay capture term result ∧
          (Supported source
            (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.frame replay) →
            DependencyDerives history root W source replay (.eval capture term result))) frame' ghost') := by
  have closed : ¬ HasFree W term := by
    intro occurs
    have contradiction := (has_free_scoped invariant viewed termScope free).mpr occurs
    cases contradiction
  refine ⟨?_, normalized_eval_memo_hit invariant cache represented below usable closed
    captureSupport termSupport normalized packed found⟩
  dsimp only [Proof.Core.eval_memo, Proof.Core.body]
  simp only [viewed, bind_ok, free, Bool.false_eq_true, ↓reduceIte,
    normalized]
  dsimp! only
  simp only [packed, bind_ok, found]


end Kernel.Proof.ModelConstruction
