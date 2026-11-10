import Proof.Spec.History
import Proof.Reader.DeclarationCapture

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
    ⟨declaration, member, named⟩ | ⟨types, ctors, recs, _, declaration, member, named⟩ |
      ⟨_, _, _, declaration, member, named⟩
  · obtain ⟨prefixEntry, inPrefix, inEntry⟩ := List.mem_flatMap.mp member
    exact ⟨declaration, List.mem_flatMap.mpr
      ⟨prefixEntry, List.mem_of_mem_take inPrefix, inEntry⟩, named⟩
  all_goals obtain ⟨packageEntry, inPackage, inEntry⟩ := List.mem_flatMap.mp member
  all_goals
    have same : packageEntry = entry := List.mem_singleton.mp inPackage
    subst packageEntry
    exact ⟨declaration, List.mem_flatMap.mpr
      ⟨entry, List.mem_of_getElem? entryAt, inEntry⟩, named⟩

/-- A one-character string's constructor expansion mentions the natural successor constructor. -/
theorem string_literal_a_uses_natSucc : ExprUses (.lit (.strVal "a")) ConLeche.natSuccName :=
  .str (.appRight (.appLeft (.appRight (.appRight (.nat (.appLeft .const))))))

/-- Every constructor-expanded natural literal dependency is a natural constructor. -/
theorem nat_literal_dependency {value : Nat} {nm : ConLeche.Name}
    (used : ExprUses (.lit (.natVal value)) nm) :
    nm = ConLeche.natZeroName ∨ nm = ConLeche.natSuccName := by
  induction value with
  | zero =>
    cases used with
    | nat used => cases used; exact .inl rfl
  | succ value ih =>
    cases used with
    | nat used =>
      cases used with
      | appLeft used => cases used; exact .inr rfl
      | appRight used => exact ih used

/-- Structural names needed by the complete constructor expansion of a string literal. -/
def stringLiteralSupport : List ConLeche.Name :=
  [ConLeche.stringOfListName, ConLeche.listNilName, ConLeche.listConsName,
    ConLeche.charName, ConLeche.charOfNatName, ConLeche.natZeroName, ConLeche.natSuccName]

private theorem string_list_dependency (characters : List Char) {nm : ConLeche.Name}
    (used : ExprUses (characters.foldr
      (fun c tail => .app (.app (.app (.const ConLeche.listConsName [.zero])
        (.const ConLeche.charName []))
        (.app (.const ConLeche.charOfNatName []) (.lit (.natVal c.toNat)))) tail)
      (.app (.const ConLeche.listNilName [.zero]) (.const ConLeche.charName []))) nm) :
    nm ∈ stringLiteralSupport := by
  induction characters with
  | nil =>
    cases used with
    | appLeft used => cases used; simp [stringLiteralSupport]
    | appRight used => cases used; simp [stringLiteralSupport]
  | cons character characters ih =>
    cases used with
    | appLeft used =>
      cases used with
      | appLeft used =>
        cases used with
        | appLeft used => cases used; simp [stringLiteralSupport]
        | appRight used => cases used; simp [stringLiteralSupport]
      | appRight used =>
        cases used with
        | appLeft used => cases used; simp [stringLiteralSupport]
        | appRight used =>
          rcases nat_literal_dependency used with rfl | rfl <;> simp [stringLiteralSupport]
    | appRight used => exact ih used

/-- The string support list contains every dependency, including the recursively expanded character numerals. -/
theorem string_literal_dependency {text : String} {nm : ConLeche.Name}
    (used : ExprUses (.lit (.strVal text)) nm) : nm ∈ stringLiteralSupport := by
  cases used with
  | str used =>
    cases used with
    | appLeft used => cases used; simp [stringLiteralSupport]
    | appRight used => exact string_list_dependency text.toList used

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

namespace Kernel.Proof.Reader

open Spec Proof.Fixpoint

noncomputable section

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- The exact support displays checked by the generated string-node branch, including its character-code numerals. -/
def stringDependencyNames : Slice Str :=
  Slice.from [toStr "String", toStr "String.ofList", toStr "Char", toStr "Char.ofNat",
    toStr "List.nil", toStr "List.cons", toStr "Nat", toStr "Nat.zero", toStr "Nat.succ"]
    (by simp; scalar_tac)

/-- Visiting a string node in a successful dependency traversal checks its complete generated support list. -/
theorem string_literal_dependency_check {before after : parse.Input} {todo rest handle text}
    (storage : ArenaWF before.t.scope.nodes)
    (popped : alloc.vec.Vec.pop alloc.alloc.Global todo = ok (some handle, rest))
    (stored : (arenaData before.t.scope.nodes)[handle.val]? = some (.Str text))
    (called : parse.Input.check_dependencies_loop todo before = ok (.inl after)) :
    parse.Input.literal_dependencies before stringDependencyNames = ok (.Ok ()) := by
  rw [parse.Input.check_dependencies_loop] at called
  rw [popped, bind_ok] at called
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at called
  obtain ⟨node, looked, called⟩ := bind_eq_ok called
  have found := Levels.arena_get looked storage
  simp only [U32.cast_Usize_val_eq] at found
  rw [stored] at found
  cases Option.some.inj found
  repeat' first
  | (guard_cursor_call called parse.Input.literal_dependencies
     obtain ⟨result, checked, called⟩ := bind_eq_ok called
     change parse.Input.literal_dependencies before stringDependencyNames = ok result at checked
     cases result with
     | Ok success => cases success; exact checked
     | Err error =>
       repeat' dependency_step called
       all_goals cases Result.ok_injective called)
  | dependency_step called
