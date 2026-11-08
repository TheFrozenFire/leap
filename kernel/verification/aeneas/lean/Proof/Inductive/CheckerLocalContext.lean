import Proof.Inductive.CheckerLocal

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Existing telescope readings survive appended term and universe arenas. Prefix scoping facts do not depend on the store. -/
theorem local_context_reads_mono {terms terms' environment raw context}
    (reading : LocalContextReads terms environment raw context)
    (growth : ReadingExtends terms terms' environment environment) :
    LocalContextReads terms' environment raw context := by
  refine ⟨reading.1, ?_⟩
  intro i entry declaration rawEntry mathEntry
  obtain ⟨typeRead, scopeBound, valueRead⟩ := reading.2 i entry declaration rawEntry mathEntry
  refine ⟨typeRead.mono growth, scopeBound, ?_⟩
  cases rawValue : entry.2 <;> cases mathValue : declaration.value <;>
    simp only [rawValue, mathValue] at valueRead ⊢
  all_goals first | exact valueRead | exact ⟨valueRead.1.mono growth, valueRead.2⟩

/-- An explicit telescope extends by a type and optional definition read through exactly its preceding prefix. Older declarations retain their original prefix readings. -/
theorem local_context_reads_append {terms environment raw context ty value declaration}
    (reading : LocalContextReads terms environment raw context)
    (typeRead : ExprReads terms environment (localTypes context) ty declaration.type)
    (scopeBound : LocallyScoped context.length declaration.type)
    (valueRead : match value, declaration.value with
      | none, none => True
      | some handle, some expr =>
        ExprReads terms environment (localTypes context) handle expr ∧ LocallyScoped context.length expr
      | _, _ => False) :
    LocalContextReads terms environment (raw ++ [(ty, value)]) (context ++ [declaration]) := by
  refine ⟨by simp only [List.length_append, List.length_singleton, reading.1], ?_⟩
  intro i entry decl rawEntry mathEntry
  by_cases earlier : i < context.length
  · have earlierRaw : i < raw.length := by rw [reading.1]; exact earlier
    have rawOld : raw[i]? = some entry := by simpa only [List.getElem?_append_left earlierRaw] using rawEntry
    have mathOld : context[i]? = some decl := by simpa only [List.getElem?_append_left earlier] using mathEntry
    have previous := reading.2 i entry decl rawOld mathOld
    simpa only [List.take_append_of_le_length (Nat.le_of_lt earlier)] using previous
  · have bound : i < (context ++ [declaration]).length := (List.getElem?_eq_some_iff.mp mathEntry).1
    have last : i = context.length := by simp only [List.length_append, List.length_singleton] at bound; omega
    subst i
    have rawLength := reading.1
    have rawEq : entry = (ty, value) := by simpa [← rawLength] using rawEntry.symm
    have mathEq : decl = declaration := by simpa using mathEntry.symm
    subst entry
    subst decl
    rw [List.take_left]
    exact ⟨typeRead, scopeBound, valueRead⟩

/-- Allocating a checker local appends a well-scoped explicit declaration to its readable active telescope. The new declaration's type and definition use the old active assignment, independently of stale arena free nodes. -/
theorem checker_local_context {before after ty value handle context declaration}
    (reading : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (typeRead : ExprReads before.en.t before.en.env (localTypes context) ty declaration.type)
    (scopeBound : LocallyScoped context.length declaration.type)
    (valueRead : match value, declaration.value with
      | none, none => True
      | some raw, some expr =>
        ExprReads before.en.t before.en.env (localTypes context) raw expr ∧ LocallyScoped context.length expr
      | _, _ => False)
    (growth : ReadingExtends before.en.t after.en.t before.en.env before.en.env)
    (h : check.Checker.local before ty value = ok (handle, after)) :
    LocalContextReads after.en.t after.en.env after.en.locals.val (context ++ [declaration]) := by
  obtain ⟨index, length, entries, interned, frame⟩ := checker_local_shape h
  have environment : after.en.env = before.en.env := by rw [frame]
  rw [environment, entries]
  exact local_context_reads_mono (local_context_reads_append reading typeRead scopeBound valueRead) growth

end Kernel.Proof.Inductive
