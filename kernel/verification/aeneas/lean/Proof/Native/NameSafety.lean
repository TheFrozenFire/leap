import Proof.Reader.NameRendering

open ConLeche
namespace Kernel.Proof.Native

/-- The Lean structural name with exactly the same string and numeric components. -/
def leanName : Name → Lean.Name
  | .anonymous => .anonymous
  | .str parent text => .str (leanName parent) text
  | .num parent value => .num (leanName parent) value

/-- Converting a Lean name through con-leche retains every structural component. -/
theorem leanName_ofLeanName (name_ : Lean.Name) : leanName (Name.ofLeanName name_) = name_ := by
  induction name_ <;> simp_all [leanName, Name.ofLeanName]

/-- This structural name's Rust display contains no quotation delimiter, so
its display identifies its structural owner by the reader's rendering theorem. -/
def NameEscapeFree (name_ : Name) : Prop := '«' ∉ Reader.renderName (leanName name_)

/-- Extending an escape-free name by an escape-free string component retains
the rendering property, without recomputing its parent's display. -/
theorem nameEscapeFree_str {parent : Name} (safe : NameEscapeFree parent) (text : String)
    (component : '«' ∉ Reader.renderComponent (.inl text)) :
    NameEscapeFree (.str parent text) := by
  change '«' ∉ ['.'].intercalate
    ((Reader.nameComponents (leanName parent) ++ [(Sum.inl text : String ⊕ Nat)]).map Reader.renderComponent)
  rw [Reader.renderName_child]
  split
  · exact component
  · simpa only [NameEscapeFree, List.mem_append, List.mem_cons, List.not_mem_nil,
      Char.reduceEq, or_false, not_or, and_true] using And.intro safe component

/-- Decimal numeric components contain only digits after their `#` marker,
so adjoining one preserves escape-free rendering for every natural number. -/
theorem nameEscapeFree_num {parent : Name} (safe : NameEscapeFree parent) (value : Nat) :
    NameEscapeFree (.num parent value) := by
  have component : '«' ∉ Reader.renderComponent (.inr value) := by
    simp only [Reader.renderComponent, List.mem_cons, Char.reduceEq, false_or, Nat.toList_repr]
    intro member
    have digit := Nat.isDigit_of_mem_toDigits (by decide : 0 < 10) (by decide : 10 ≤ 10) member
    simp at digit
  change '«' ∉ ['.'].intercalate
    ((Reader.nameComponents (leanName parent) ++ [(Sum.inr value : String ⊕ Nat)]).map Reader.renderComponent)
  rw [Reader.renderName_child]
  split
  · exact component
  · simpa only [NameEscapeFree, List.mem_append, List.mem_cons, List.not_mem_nil,
      Char.reduceEq, or_false, not_or, and_true] using And.intro safe component

/-- A checked list of declaration-head certificates supplies safety for every
member of the complete fixed image. -/
theorem nameSafety_of_forall {constants : List ConstantInfo}
    (h : List.Forall (fun ci => NameEscapeFree ci.name) constants) :
    ∀ ci ∈ constants, NameEscapeFree ci.name :=
  List.forall_iff_forall_mem.mp h

end Kernel.Proof.Native
