import Proof.Spec.History

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Spec

noncomputable section

/-- Constructor-expanded dependencies of an original declaration must occur in the complete installed history. -/
theorem HistoryInstalled.original_dependency {history : DeclHistory} {finalState : parse.Input} {idx : Nat}
    {entry : HistoryEntry} {source : SourceDecl} {nm : ConLeche.Name}
    (installed : HistoryInstalled history finalState) (entryAt : history[idx]? = some entry)
    (original : source ∈ entry.source.event.declarations)
    (used : ExprUses source.type nm ∨
      (∃ value, source.value = some value ∧ ExprUses value nm) ∨ SourceKindUses source.kind nm) :
    Installed history nm := by
  rcases installed.dependencyOrder idx entry entryAt source original nm used with
    ⟨declaration, member, named⟩ | ⟨types, ctors, recs, _, declaration, member, named⟩
  · obtain ⟨prefixEntry, inPrefix, inEntry⟩ := List.mem_flatMap.mp member
    exact ⟨declaration, List.mem_flatMap.mpr
      ⟨prefixEntry, List.mem_of_mem_take inPrefix, inEntry⟩, named⟩
  · obtain ⟨packageEntry, inPackage, inEntry⟩ := List.mem_flatMap.mp member
    have same : packageEntry = entry := List.mem_singleton.mp inPackage
    subst packageEntry
    exact ⟨declaration, List.mem_flatMap.mpr
      ⟨entry, List.mem_of_getElem? entryAt, inEntry⟩, named⟩

/-- A one-character string's constructor expansion mentions the natural successor constructor. -/
theorem string_literal_a_uses_natSucc : ExprUses (.lit (.strVal "a")) ConLeche.natSuccName :=
  .str (.appRight (.appLeft (.appRight (.appRight (.nat (.appLeft .const))))))

/-- The history specification requires a stored `Nat.succ` declaration for every original body equal to the string literal `"a"`. -/
theorem HistoryInstalled.string_literal_a_natSucc {history : DeclHistory} {finalState : parse.Input} {idx : Nat}
    {entry : HistoryEntry} {source : SourceDecl}
    (installed : HistoryInstalled history finalState) (entryAt : history[idx]? = some entry)
    (original : source ∈ entry.source.event.declarations)
    (body : source.value = some (.lit (.strVal "a"))) :
    ∃ id raw, lookupDecl finalState.env id = ok (some raw) ∧
      CNameReads finalState.env raw.name ConLeche.natSuccName := by
  obtain ⟨declaration, member, named⟩ := installed.original_dependency entryAt original
    (.inr (.inl ⟨_, body, string_literal_a_uses_natSucc⟩))
  obtain ⟨id, raw, lookup, _, reading⟩ := installed.reading declaration member
  exact ⟨id, raw, lookup, named ▸ reading.2.1⟩

end
end Kernel.Proof.Spec
