import Layered.Check.NdjsonBuilders

/-!
# Install-Time Dependency Checks (`parse.rs:1631-1825`)

While reading a stream, `install` checks that every constant a declaration's type and value mention is
declared and visible: `check_dependencies_for` walks the term, marks each node it has checked in
`dep_graph.owner`, and stops at nodes already marked. A marked node's constants, and those of every
node below it, are declared. This is the footprint property the stream's assembly needs: each row
mentions only rows installed before it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms

namespace Layered.Check

/-- The constants a node names directly. -/
def nodeConsts : expr_ast.Node → List U32
  | .Const n _ => [n]
  | .Proj n _ _ => [n]
  | _ => []

/-- The children of a node. -/
def nodeChildren : expr_ast.Node → List U32
  | .App a b | .Lam a b | .Pi a b => [a, b]
  | .Let a b c => [a, b, c]
  | .Proj _ _ a => [a]
  | _ => []

/-- The constant `n` is named at or below the node `u`. -/
inductive ConstReach (nodes : Nat → Option expr_ast.Node) : U32 → U32 → Prop
  | here {u n : U32} {x : expr_ast.Node} : nodes u.val = some x → n ∈ nodeConsts x → ConstReach nodes u n
  | child {u c n : U32} {x : expr_ast.Node} :
      nodes u.val = some x → c ∈ nodeChildren x → ConstReach nodes c n → ConstReach nodes u n

/-- A constant the input declares and its views make visible, as `get_dependency` checks. -/
def Declared (inp : parse.Input) (n : U32) : Prop :=
  ∃ d, parse.views.Input.get_dependency inp n = ok (.Ok d)

/-- A node the dependency walk has checked. -/
def Marked (owner : alloc.vec.Vec U32) (u : U32) : Prop :=
  ∃ o, owner.val[u.val]? = some o ∧ o ≠ core.num.U32.MAX

/-- Every checked node names only declared constants, and each of its children is checked, pending in
the worklist `todo`, or names no constant at or below it. -/
def LocalClosed (inp : parse.Input) (nodes : Nat → Option expr_ast.Node) (owner : alloc.vec.Vec U32)
    (todo : List U32) : Prop :=
  ∀ u x, Marked owner u → nodes u.val = some x →
    (∀ n ∈ nodeConsts x, Declared inp n) ∧
    ∀ c ∈ nodeChildren x, Marked owner c ∨ c ∈ todo ∨ ∀ n, ¬ ConstReach nodes c n

/-- With nothing pending, a checked node names only declared constants at and below it. -/
theorem LocalClosed.reach {inp : parse.Input} {nodes : Nat → Option expr_ast.Node} {owner : alloc.vec.Vec U32}
    (h : LocalClosed inp nodes owner []) {u n : U32} (hr : ConstReach nodes u n) :
    Marked owner u → Declared inp n := by
  induction hr with
  | here hx hn => exact fun hm => (h _ _ hm hx).1 _ hn
  | child hx hc _ ih =>
    intro hm
    rcases (h _ _ hm hx).2 _ hc with hm' | hm' | hm'
    · exact ih hm'
    · cases hm'
    · exact absurd ‹ConstReach _ _ _› (hm' _)

#print axioms LocalClosed.reach

end Layered.Check
