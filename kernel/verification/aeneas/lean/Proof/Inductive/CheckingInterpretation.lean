import Proof.Inductive.CheckingAlphaClosure
import Proof.Nbe.Contracts
import Proof.Inductive.LocalRenamingSupport
import Proof.Inductive.StoredSyntax

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

open Nbe

/-- A realization of a mathematical checking telescope in an NbE phase. The environment fixes declaration lookup and the parameters fix the universe scope. The readable engine telescope may contain other retained locals; every active local has its exact declared type and no let value. Each witness has its own term storage and matching world, so term allocation is permitted. -/
structure CodeCheckingFrame (environment : env.Environment) (parameters : List ConLeche.Name)
    (active : List Local) where
  engine : nbe.Engine
  world : World
  frame : Ctx
  context : List Spec.LocalDecl
  environment_eq : engine.env = environment
  worldMatches : StructuralWorldMatches world environment.name_keys engine
  frameMatches : FrameMatches world environment.name_keys frame engine
  syntaxStored : world.SyntaxStored
  depth : frame.depth = 0
  params : frame.params = parameters
  telescope : LocalContextReads engine.t environment engine.locals.val context
  activeTypes : ∀ binder ∈ active, context[binder.id]? = some ⟨binder.type, none⟩

/-- The actual weak-head witness passes the sort-zero test exactly when it is `Sort 0`. A negative verdict includes every non-sort code and every sort at another universe. The test asserts nothing about other weak-head derivations. -/
def SortZeroWitness (normal : CVal) (verdict : Bool) : Prop :=
  match normal with
  | .sort level => (verdict = true ↔ level = Lvl.zero)
  | _ => verdict = false

/-- Raw phase judgments are code-derived NbE judgments with exact expression readings. Typing permits the actual inferred code to weak-head reduce before read-back, covering both ordinary inference and sort inference. Reduction has an identity fast path and an evaluated weak-head witness. Conversion compares evaluations in the same world and frame. Proposition classification uses the actual inference and weak-head code witness directly, without requiring a quoted normal form. All expressions, including local annotations, use only the active telescope. -/
def Checking.codeDerived (environment : env.Environment) (parameters : List ConLeche.Name) : Checking where
  hasType active checking expr type :=
    LocalSupport (active.map Local.id) expr ∧ LocalSupport (active.map Local.id) type ∧
    ∃ realization : CodeCheckingFrame environment parameters active, ∃ input inferred normal,
      ExprReads realization.engine.t environment (localTypes realization.context) input expr ∧
      InferD realization.world realization.frame (if checking then .full else .io) (.mk id []) input inferred ∧
      WhnfD realization.world realization.frame inferred normal ∧
      CodeReadback realization.world realization.engine.t environment (localTypes realization.context)
        realization.frame normal type
  whnf active expr result :=
    LocalSupport (active.map Local.id) expr ∧ LocalSupport (active.map Local.id) result ∧
    ∃ realization : CodeCheckingFrame environment parameters active, ∃ input,
      ExprReads realization.engine.t environment (localTypes realization.context) input expr ∧
      (result = expr ∨ ∃ value normal,
        EvalD realization.world realization.frame (.mk id []) input value ∧
        WhnfD realization.world realization.frame value normal ∧
        CodeReadback realization.world realization.engine.t environment (localTypes realization.context)
          realization.frame normal result)
  defeq active left right :=
    LocalSupport (active.map Local.id) left ∧ LocalSupport (active.map Local.id) right ∧
    ∃ realization : CodeCheckingFrame environment parameters active, ∃ a b x y,
      ExprReads realization.engine.t environment (localTypes realization.context) a left ∧
      ExprReads realization.engine.t environment (localTypes realization.context) b right ∧
      EvalD realization.world realization.frame (.mk id []) a x ∧
      EvalD realization.world realization.frame (.mk id []) b y ∧
      ConvD realization.world realization.frame x y
  isProp active expr verdict :=
    LocalSupport (active.map Local.id) expr ∧
    ∃ realization : CodeCheckingFrame environment parameters active, ∃ input inferred normal,
      ExprReads realization.engine.t environment (localTypes realization.context) input expr ∧
      InferD realization.world realization.frame .io (.mk id []) input inferred ∧
      WhnfD realization.world realization.frame inferred normal ∧ SortZeroWitness normal verdict

/-- The mathematical interpretation of a checking phase is the α-closure of its code-derived NbE judgments (`Derives`). Negative and classifying inductive tests quantify over the actual run's weak-head witness and test that witness syntactically. They do not assume normalization determinism: `whnfRefl` permits derivations to stop early. The semantic inductive package uses reduction soundness, expressing source ≡ witness, to transfer the meaning of each syntactic test. -/
def Checking.interpretation (environment : env.Environment) (parameters : List ConLeche.Name) : Checking :=
  (Checking.codeDerived environment parameters).alphaClosure

/-- Code-derived phase judgments enter the mathematical interpretation without changing their local names. -/
theorem Checking.interpretation_include (environment : env.Environment) (parameters : List ConLeche.Name) :
    CheckingRenaming (Checking.codeDerived environment parameters)
      (Checking.interpretation environment parameters) (Equiv.refl Nat) :=
  Checking.alphaClosure_include _

/-- The interpreted phase is equivariant under every permutation of explicit local names. -/
theorem Checking.interpretation_transport (environment : env.Environment) (parameters : List ConLeche.Name)
    (rename : Nat ≃ Nat) :
    CheckingRenaming (Checking.interpretation environment parameters)
      (Checking.interpretation environment parameters) rename :=
  Checking.alphaClosure_transport _ rename

end Kernel.Proof.Inductive
