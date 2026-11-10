import Proof.Inductive.CheckerWhnf
import Proof.Inductive.InstallerTermScope
import Proof.Inductive.CheckerLocalContext
import Proof.Inductive.AppendLocalInvariant
import Proof.Inductive.CheckerAmbientReset

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- Increasing the explicit local prefix preserves scoping, including local type annotations. -/
theorem locallyScoped_mono {expression : ConLeche.Expr} {before after : Nat}
    (scopeBound : LocallyScoped before expression) (bound : before ≤ after) :
    LocallyScoped after expression := by
  induction expression <;> simp_all [LocallyScoped]
  omega

/-- Every active source reading is scoped together with its annotations because the readable telescope orders each declaration's type before its own index. -/
theorem exprReads_locallyScoped {terms environment raw context handle expression}
    (telescope : LocalContextReads terms environment raw context)
    (reading : ExprReads terms environment (localTypes context) handle expression) :
    LocallyScoped context.length expression := by
  induction reading with
  | bound | sort | const | nat | str => trivial
  | @free handle index type stored assigned =>
    obtain ⟨declaration, entry, equal⟩ := Option.map_eq_some_iff.mp assigned
    have bound := (List.getElem?_eq_some_iff.mp entry).1
    have rawBound : index.val < raw.length := by rw [telescope.1]; exact bound
    have annotation := (telescope.2 index.val raw[index.val] declaration
      (List.getElem?_eq_getElem rawBound) entry).2.1
    exact ⟨bound, equal ▸ locallyScoped_mono annotation (Nat.le_of_lt bound)⟩
  | app | lam | pi => exact ⟨by assumption, by assumption⟩
  | letE => exact ⟨by assumption, by assumption, by assumption⟩
  | proj => assumption

/-- Successful weak-head exposure retains an active source reading and its local bound in the actual final world. Both the unchanged-input path and read-back path satisfy the same scope certificate. -/
theorem checker_whnf_scoped {W names}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    {before after : check.Checker} {term result expression G Δ σ context}
    (call : check.Checker.whnf before term = ok (.Ok result, after))
    (invariant : Inv W G Δ names before.en)
    (ambient : AmbientLocals context)
    (wellformed : Terms.TermsWF before.en.t before.en.env ambient.assignment)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (input : ExprReads before.en.t before.en.env (localTypes context) term expression)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT σ) (below : σ.Below Δ.depth) :
    CheckerPost W names G Δ before.en (.Ok result, after.en) ambient.assignment
      (fun world frame _ _ handle => ∃ expr,
        ExprReads after.en.t after.en.env (localTypes context) handle expr ∧
        LocallyScoped context.length expr ∧ Needs.TermScoping world frame handle) := by
  intro handle success
  obtain ⟨world, extension, environment, locals, nodes, levels, carry, wf,
    ghost, frame, hg, hf, valid, storage, exposed⟩ :=
    checker_whnf_spec core readback call invariant (inv_closed invariant) ambient wellformed telescope root below
      (checker_input_scoping_of_inv invariant telescope input) handle success
  have growth : ReadingExtends before.en.t after.en.t before.en.env after.en.env :=
    ⟨arenaExtends_of_prefix nodes, arenaExtends_of_prefix levels, by rw [environment]; exact .refl _⟩
  have targetTelescope : LocalContextReads after.en.t after.en.env after.en.locals.val context := by
    rw [locals]
    exact localContextReads_mono telescope growth
  have reading : ∃ expr, ExprReads after.en.t after.en.env (localTypes context) handle expr := by
    rcases exposed with same | ⟨value, normal, expr, evaluation, reduction, reading, reification⟩
    · exact ⟨expression, same ▸ input.mono growth⟩
    · exact ⟨expr, reading⟩
  obtain ⟨expr, reading⟩ := reading
  exact ⟨world, extension, environment, locals, nodes, levels, carry, wf,
    ghost, frame, hg, hf, valid, storage, expr, reading,
    exprReads_locallyScoped targetTelescope reading,
    checker_input_scoping_of_inv valid targetTelescope reading⟩

/-- Appending an explicit declaration selects its type at the new index while retaining the ambient assignment at every preceding index. -/
def AmbientLocals.append {context} (ambient : AmbientLocals context) (declaration : Spec.LocalDecl) :
    AmbientLocals (context ++ [declaration]) where
  types := fun index => if index.val = context.length then declaration.type else ambient.types index
  agrees := by
    intro index type assigned
    obtain ⟨entry, present, equal⟩ := Option.map_eq_some_iff.mp assigned
    by_cases last : index.val = context.length
    · have same : entry = declaration := by simpa [last] using present.symm
      simp only [last, ↓reduceIte, same] at equal ⊢
      exact equal
    · have bound := (List.getElem?_eq_some_iff.mp present).1
      have earlier : index.val < context.length := by
        simp only [List.length_append, List.length_singleton] at bound
        omega
      simp only [List.getElem?_append_left earlier] at present
      simp only [last, ↓reduceIte]
      exact ambient.agrees index type (Option.map_eq_some_iff.mpr ⟨entry, present, equal⟩)

/-- Actual field-local allocation establishes the full evaluator invariant, a readable extended telescope and the complete term-store invariant under the extended active assignment. Scoping of the allocated declaration follows from its source reading. -/
theorem checker_field_local_inv {W G Δ names before after type handle context expression}
    (gate : Needs.NativeTermsFrame) (invariant : Inv W G Δ names before.en)
    (ambient : AmbientLocals context)
    (store : Terms.StoreInvariant before.en.t before.en.env ambient.assignment)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (reading : ExprReads before.en.t before.en.env (localTypes context) type expression)
    (call : check.Checker.local before type none = ok (handle, after)) :
    ∃ world, TermsWorldExtends W world before.en.t after.en.t before.en.env ∧
      Inv world G {Δ with termLocals := after.en.locals.val} names after.en ∧
      Terms.StoreInvariant after.en.t before.en.env
        (ambient.append ⟨expression, none⟩).assignment ∧
      LocalContextReads after.en.t after.en.env after.en.locals.val (context ++ [⟨expression, none⟩]) ∧
      ExprReads after.en.t after.en.env (localTypes (context ++ [⟨expression, none⟩]))
        handle (.fvar context.length expression) := by
  have scope := checker_input_scoping_of_inv invariant telescope reading
  have scopeBound : TermScoped W before.en.locals.val.length type := by
    simpa only [invariant.frame.termLocals] using scope.bound
  have total : ∀ index, ∃ annotation, ambient.assignment index = some annotation :=
    fun index => ⟨ambient.types index, rfl⟩
  obtain ⟨world, extension, valid, preserved⟩ := checker_local_inv gate invariant store total scope.present scopeBound
    (by intro term impossible; cases impossible) (by intro term impossible; cases impossible) call
  obtain ⟨index, length, entries, interned, shape⟩ := checker_local_shape call
  have growth := (Terms.node_spec (env := before.en.env) (locals := ambient.assignment) store.terms.nodes
    (Terms.NodeReads.free (show ambient.assignment index = some (ambient.types index) from rfl)) interned).1
  have indexLength : index.val = context.length := length.trans telescope.1
  have assigned : localTypes (context ++ [⟨expression, none⟩]) index = some expression := by
    simp [localTypes, indexLength]
  have result := (Terms.node_spec (env := before.en.env) store.terms.nodes (Terms.NodeReads.free assigned) interned).2
  have environment : after.en.env = before.en.env := by rw [shape]
  exact ⟨world, extension, valid, ambient_store_rebind ambient (ambient.append ⟨expression, none⟩) preserved,
    checker_local_context telescope reading (exprReads_locallyScoped telescope reading) trivial growth call,
    by simpa only [environment, indexLength] using result⟩

end Kernel.Proof.Inductive
