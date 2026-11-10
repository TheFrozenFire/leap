import Proof.Inductive.CheckerLocal
import Proof.Nbe.StoredSyntax

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Every term-level local annotation has a reading without loose bound variables. The ambient assignment supplies free-local annotations, which do not affect the loose-index bound. -/
def FrameAnnotationsClosed (terms : term.Terms) (environment : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (entries : List (U32 × Option U32)) : Prop :=
  ∀ (i : Nat) ty value, entries[i]? = some (ty, value) →
    ∃ expression, ExprReads terms environment locals ty expression ∧ expression.bvarBound = 0

/-- The empty checking frame establishes annotation closedness. -/
theorem FrameAnnotationsClosed.empty {terms environment locals} :
    FrameAnnotationsClosed terms environment locals [] := by
  intro i ty value entry
  simp at entry

/-- Syntax and universe extension retain every stored annotation's closure certificate. -/
theorem FrameAnnotationsClosed.mono {terms terms' environment locals entries}
    (closed : FrameAnnotationsClosed terms environment locals entries)
    (growth : ReadingExtends terms terms' environment environment) :
    FrameAnnotationsClosed terms' environment locals entries := by
  intro i ty value entry
  obtain ⟨expression, reading, bounded⟩ := closed i ty value entry
  exact ⟨expression, reading.mono growth, bounded⟩

/-- Local allocation preserves closed annotations when its supplied domain is closed. No annotation of a free local is substituted or inspected. -/
theorem checker_local_annotations_closed {before after ty value handle environment locals expression}
    (closed : FrameAnnotationsClosed before.en.t environment locals before.en.locals.val)
    (reading : ExprReads before.en.t environment locals ty expression)
    (bounded : expression.bvarBound = 0)
    (growth : ReadingExtends before.en.t after.en.t environment environment)
    (call : check.Checker.local before ty value = ok (handle, after)) :
    FrameAnnotationsClosed after.en.t environment locals after.en.locals.val := by
  obtain ⟨index, length, entries, interned, shape⟩ := checker_local_shape call
  rw [entries]
  intro i annotation definition entry
  by_cases earlier : i < before.en.locals.val.length
  · have old : before.en.locals.val[i]? = some (annotation, definition) := by
      simpa only [List.getElem?_append_left earlier] using entry
    exact (closed.mono growth) i annotation definition old
  · have bound := (List.getElem?_eq_some_iff.mp entry).1
    have last : i = before.en.locals.val.length := by
      simp only [List.length_append, List.length_singleton] at bound
      omega
    subst i
    have equal : (annotation, definition) = (ty, value) := by simpa using entry.symm
    cases equal
    exact ⟨expression, reading.mono growth, bounded⟩

/-- Closed syntax readings at frame construction discharge the raw annotation premise used by semantic frame completeness. -/
theorem FrameAnnotationsClosed.termClosed {W : Nbe.World} {environment locals entries}
    (nodes : W.SyntaxStored)
    (closed : FrameAnnotationsClosed W.terms environment locals entries) :
    ∀ (i : Nat) ty value, entries[i]? = some (ty, value) → Nbe.TermClosed W ty := by
  intro i ty value entry
  obtain ⟨expression, reading, bounded⟩ := closed i ty value entry
  exact (reading.closed_iff nodes).mpr bounded

end Kernel.Proof.Inductive
