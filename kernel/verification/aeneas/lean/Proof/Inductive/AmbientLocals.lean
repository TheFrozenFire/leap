import Proof.Spec.Read

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- A total assignment types retained arena locals and agrees with the current checking telescope wherever that telescope assigns a type. -/
structure AmbientLocals (context : List Spec.LocalDecl) where
  types : U32 → ConLeche.Expr
  agrees : ∀ i ty, localTypes context i = some ty → types i = ty

/-- The total optional assignment consumed by the term-store invariant. -/
def AmbientLocals.assignment {context} (ambient : AmbientLocals context) :
    U32 → Option ConLeche.Expr := fun i => some (ambient.types i)

/-- Forgetting the active telescope retains every ambient type for a fresh checking phase. -/
def AmbientLocals.empty {context} (ambient : AmbientLocals context) : AmbientLocals [] :=
  ⟨ambient.types, by simp [localTypes]⟩

/-- Active local assignments retain their exact types in the ambient assignment. -/
theorem AmbientLocals.active {context} (ambient : AmbientLocals context) {i ty}
    (assigned : localTypes context i = some ty) : ambient.assignment i = some ty := by
  simp only [assignment, ambient.agrees i ty assigned]

/-- Extending a local assignment preserves each reading whose free locals were already assigned. -/
theorem exprReads_assignment_mono {terms environment before after handle expr}
    (reading : ExprReads terms environment before handle expr)
    (extension : ∀ i ty, before i = some ty → after i = some ty) :
    ExprReads terms environment after handle expr := by
  induction reading with
  | bound h => exact .bound h
  | free h assigned => exact .free h (extension _ _ assigned)
  | sort h level => exact .sort h level
  | const h hn levels => exact .const h hn levels
  | app h _ _ ih ih' => exact .app h ih ih'
  | lam h _ _ ih ih' => exact .lam h ih ih'
  | pi h _ _ ih ih' => exact .pi h ih ih'
  | letE h _ _ _ ih ih' ih'' => exact .letE h ih ih' ih''
  | proj h hn _ ih => exact .proj h hn ih
  | nat h value => exact .nat h value
  | str h => exact .str h

/-- An active expression has the same mathematical reading in the total ambient assignment. -/
theorem AmbientLocals.reads {context} (ambient : AmbientLocals context)
    {terms environment handle expr}
    (reading : ExprReads terms environment (localTypes context) handle expr) :
    ExprReads terms environment ambient.assignment handle expr :=
  exprReads_assignment_mono reading (fun _ _ h => ambient.active h)

/-- A reading of a scoped active input under the total assignment restricts to the active telescope without changing the expression. -/
theorem AmbientLocals.active_reads {context} (ambient : AmbientLocals context)
    {terms environment handle expr}
    (reading : ExprReads terms environment ambient.assignment handle expr)
    (scopeInput : LocallyScoped context.length expr) :
    ExprReads terms environment (localTypes context) handle expr := by
  induction reading with
  | bound h => exact .bound h
  | @free i j ty h assigned =>
    have boundIndex : j.val < context.length := scopeInput.1
    have activeAssignment : localTypes context j = some context[j.val].type := by
      simp [localTypes, List.getElem?_eq_getElem boundIndex]
    have equal : ty = context[j.val].type :=
      Option.some.inj (assigned.symm.trans (ambient.active activeAssignment))
    exact .free h (equal ▸ activeAssignment)
  | sort h level => exact .sort h level
  | const h hn levels => exact .const h hn levels
  | app h _ _ ih ih' => exact .app h (ih scopeInput.1) (ih' scopeInput.2)
  | lam h _ _ ih ih' => exact .lam h (ih scopeInput.1) (ih' scopeInput.2)
  | pi h _ _ ih ih' => exact .pi h (ih scopeInput.1) (ih' scopeInput.2)
  | letE h _ _ _ ih ih' ih'' => exact .letE h (ih scopeInput.1) (ih' scopeInput.2.1) (ih'' scopeInput.2.2)
  | proj h hn _ ih => exact .proj h hn (ih scopeInput)
  | nat h value => exact .nat h value
  | str h => exact .str h

end Kernel.Proof.Inductive
