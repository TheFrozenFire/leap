import Proof.Inductive.StoredSyntax
import Proof.Inductive.CheckingInterpretation
import Proof.Inductive.CheckSequence
import Proof.Inductive.CheckerWhnf

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

open Nbe

private theorem local_identity : Local.rename (Equiv.refl Nat) = id := by
  funext binder
  cases binder
  simp [Local.rename, renameLocals_id, show (Equiv.refl Nat : Nat → Nat) = id from rfl]

/-- Raw typing evidence enters the α-closed phase at its original names. -/
theorem Checking.interpretation_typing {environment parameters active checking expr type}
    (typed : (Checking.codeDerived environment parameters).hasType active checking expr type) :
    (Checking.interpretation environment parameters).hasType active checking expr type := by
  simpa only [show (Equiv.refl Nat : Nat → Nat) = id from rfl, renameLocals_id,
    show Local.rename id = id from local_identity, List.map_id] using
    (Checking.interpretation_include environment parameters).typing typed

/-- Raw weak-head evidence enters the α-closed phase at its original names. -/
theorem Checking.interpretation_whnf {environment parameters active expr result}
    (reduced : (Checking.codeDerived environment parameters).whnf active expr result) :
    (Checking.interpretation environment parameters).whnf active expr result := by
  simpa only [show (Equiv.refl Nat : Nat → Nat) = id from rfl, renameLocals_id,
    show Local.rename id = id from local_identity, List.map_id] using
    (Checking.interpretation_include environment parameters).whnf reduced

/-- Raw conversion evidence enters the α-closed phase at its original names. -/
theorem Checking.interpretation_defeq {environment parameters active left right}
    (converted : (Checking.codeDerived environment parameters).defeq active left right) :
    (Checking.interpretation environment parameters).defeq active left right := by
  simpa only [show (Equiv.refl Nat : Nat → Nat) = id from rfl, renameLocals_id,
    show Local.rename id = id from local_identity, List.map_id] using
    (Checking.interpretation_include environment parameters).defeq converted

/-- Raw proposition classification enters the α-closed phase with its actual verdict and original local names. -/
theorem Checking.interpretation_isProp {environment parameters active expr verdict}
    (classified : (Checking.codeDerived environment parameters).isProp active expr verdict) :
    (Checking.interpretation environment parameters).isProp active expr verdict := by
  simpa only [show (Equiv.refl Nat : Nat → Nat) = id from rfl, renameLocals_id,
    show Local.rename id = id from local_identity, List.map_id] using
    (Checking.interpretation_include environment parameters).isProp classified

/-- The evaluator invariant and a readable active embedding realize a checking phase; inactive retained locals need not occur in the mathematical telescope. -/
def CodeCheckingFrame.ofInv {world ghost frame names engine parameters active context}
    (invariant : Inv world ghost frame names engine)
    (depth : frame.depth = 0) (params : frame.params = parameters)
    (telescope : LocalContextReads engine.t engine.env engine.locals.val context)
    (activeTypes : ∀ binder ∈ active, context[binder.id]? = some ⟨binder.type, none⟩) :
    CodeCheckingFrame engine.env parameters active where
  engine := engine
  world := world
  frame := frame
  context := context
  environment_eq := rfl
  worldMatches := by simpa only [← invariant.world.nameKeys] using invariant.world
  frameMatches := by simpa only [← invariant.world.nameKeys] using invariant.frame
  syntaxStored := invariant.syntaxStored
  depth := depth
  params := params
  telescope := telescope
  activeTypes := activeTypes

/-- Inference with its exact type read-back establishes interpreted typing. The reflexive weak-head code derivation also covers inference whose type is already exposed. -/
theorem CodeCheckingFrame.infer {environment parameters active checking expr type input code}
    (realization : CodeCheckingFrame environment parameters active)
    (inputSupport : LocalSupport (active.map Local.id) expr)
    (typeSupport : LocalSupport (active.map Local.id) type)
    (inputRead : ExprReads realization.engine.t environment (localTypes realization.context) input expr)
    (typing : InferD realization.world realization.frame (if checking then .full else .io) (.mk id []) input code)
    (readback : CodeReadback realization.world realization.engine.t environment (localTypes realization.context)
      realization.frame code type) :
    (Checking.interpretation environment parameters).hasType active checking expr type := by
  apply Checking.interpretation_typing
  exact ⟨inputSupport, typeSupport, realization, input, code, code, inputRead, typing, .whnfRefl, readback⟩

/-- Sort inference uses its actual inferred code and weak-head sort witness, rather than a deterministic normalization function. -/
theorem CodeCheckingFrame.infer_sort {environment parameters active checking expr input code level}
    (realization : CodeCheckingFrame environment parameters active)
    (inputSupport : LocalSupport (active.map Local.id) expr)
    (inputRead : ExprReads realization.engine.t environment (localTypes realization.context) input expr)
    (typing : InferD realization.world realization.frame (if checking then .full else .io) (.mk id []) input code)
    (sort : WhnfD realization.world realization.frame code (.sort (fun φ => level.eval φ))) :
    (Checking.interpretation environment parameters).hasType active checking expr (.sort level) := by
  apply Checking.interpretation_typing
  exact ⟨inputSupport, trivial, realization, input, code, _, inputRead, typing, sort, .sort (by intros; rfl)⟩

/-- The term-level checker's identity weak-head path is interpreted at the original expression. -/
theorem CodeCheckingFrame.whnf_identity {environment parameters active expr input}
    (realization : CodeCheckingFrame environment parameters active)
    (support : LocalSupport (active.map Local.id) expr)
    (reading : ExprReads realization.engine.t environment (localTypes realization.context) input expr) :
    (Checking.interpretation environment parameters).whnf active expr expr := by
  exact Checking.interpretation_whnf ⟨support, support, realization, input, reading, .inl rfl⟩

/-- The evaluated weak-head path retains its evaluation, actual reduction and exact read-back. -/
theorem CodeCheckingFrame.whnf {environment parameters active expr result input value normal}
    (realization : CodeCheckingFrame environment parameters active)
    (inputSupport : LocalSupport (active.map Local.id) expr)
    (resultSupport : LocalSupport (active.map Local.id) result)
    (reading : ExprReads realization.engine.t environment (localTypes realization.context) input expr)
    (evaluation : EvalD realization.world realization.frame (.mk id []) input value)
    (reduction : WhnfD realization.world realization.frame value normal)
    (readback : CodeReadback realization.world realization.engine.t environment (localTypes realization.context)
      realization.frame normal result) :
    (Checking.interpretation environment parameters).whnf active expr result := by
  exact Checking.interpretation_whnf
    ⟨inputSupport, resultSupport, realization, input, reading, .inr ⟨value, normal, evaluation, reduction, readback⟩⟩

/-- Accepted code conversion and the two original term readings establish interpreted conversion. -/
theorem CodeCheckingFrame.defeq {environment parameters active left right a b x y}
    (realization : CodeCheckingFrame environment parameters active)
    (leftSupport : LocalSupport (active.map Local.id) left)
    (rightSupport : LocalSupport (active.map Local.id) right)
    (leftRead : ExprReads realization.engine.t environment (localTypes realization.context) a left)
    (rightRead : ExprReads realization.engine.t environment (localTypes realization.context) b right)
    (leftEval : EvalD realization.world realization.frame (.mk id []) a x)
    (rightEval : EvalD realization.world realization.frame (.mk id []) b y)
    (conversion : ConvD realization.world realization.frame x y) :
    (Checking.interpretation environment parameters).defeq active left right := by
  exact Checking.interpretation_defeq
    ⟨leftSupport, rightSupport, realization, a, b, x, y, leftRead, rightRead, leftEval, rightEval, conversion⟩

/-- Inference and the actual weak-head witness establish either proposition-test verdict directly. The witness is not quoted and a negative verdict permits non-sort codes. -/
theorem CodeCheckingFrame.isProp {environment parameters active expr input inferred normal verdict}
    (realization : CodeCheckingFrame environment parameters active)
    (support : LocalSupport (active.map Local.id) expr)
    (reading : ExprReads realization.engine.t environment (localTypes realization.context) input expr)
    (typing : InferD realization.world realization.frame .io (.mk id []) input inferred)
    (reduction : WhnfD realization.world realization.frame inferred normal)
    (test : SortZeroWitness normal verdict) :
    (Checking.interpretation environment parameters).isProp active expr verdict := by
  exact Checking.interpretation_isProp ⟨support, realization, input, inferred, normal, reading, typing, reduction, test⟩

/-- Full checking-sequence evidence yields an interpreted typing, for ordinary terms as well as terms required to inhabit a sort. -/
theorem CodeCheckingFrame.checkEvidence {environment parameters active kind input expr}
    (realization : CodeCheckingFrame environment parameters active)
    (supported : LocalSupport (active.map Local.id) expr)
    (reading : ExprReads realization.engine.t environment (localTypes realization.context) input expr)
    (evidence : CheckEvidence realization.world realization.frame (.mk id []) realization.engine.t
      environment (localTypes realization.context) (kind, input))
    (typeSupport : ∀ code type, InferD realization.world realization.frame .full (.mk id []) input code →
      CodeReadback realization.world realization.engine.t environment
      (localTypes realization.context) realization.frame code type → LocalSupport (active.map Local.id) type) :
    ∃ type, (Checking.interpretation environment parameters).hasType active true expr type := by
  cases kind with
  | term =>
    obtain ⟨code, handle, type, typing, _, reification⟩ := evidence
    exact ⟨type, realization.infer supported (typeSupport code type typing reification) reading typing reification⟩
  | sort =>
    obtain ⟨code, level, index, typing, reduction, _⟩ := evidence
    exact ⟨.sort level, realization.infer_sort supported reading typing reduction⟩

end Kernel.Proof.Inductive
