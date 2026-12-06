module

public import LeapRefinement.Host.ActivationReplay

/-! Public handle transitions on the same labels that advance the lane's stack and
resource cells. The ABI specialization supplies its handle table operations. -/

@[expose] public section

namespace Leap.Host.Occurrence

/-- An operation can refuse an invalid boundary by returning none. The prefix is
the chronological process log before this label, including the matching entry
of a returning invocation. -/
structure PublicOps (A : ABI) (p : Nat) where
  enter : List (Label A p) → Activation p → ScopedLimits p → (c : A.Call) →
    A.Args c → A.State → Option A.State
  leave : List (Label A p) → Activation p → (c : A.Call) → (args : A.Args c) →
    (ret : A.Return c) → A.Writeback c args ret → A.State → Option A.State
  drop : List (Label A p) → Activation p → A.Drop → A.State → Option A.State

/-- A caller enters under the scoped limits of its own lane. All other resource
events preserve the public handle table unless they carry an explicit drop or return. -/
def PublicStep {A p} {code : CodeTable A} (ops : PublicOps A p)
    (history : List (Label A p)) (s : Resources code p) (l : Label A p)
    (t : Resources code p) : Prop :=
  match l.observation with
  | .enterABI c a => ∃ limits, s.cells.heap.declaring l.activation.lane = some limits ∧
      ops.enter history l.activation limits c a s.public = some t.public
  | .leaveABI c a r out => ops.leave history l.activation c a r out s.public = some t.public
  | .dropPublic what => ops.drop history l.activation what s.public = some t.public
  | _ => t.public = s.public

/-- These projections have the same source, destination, label and log offset. -/
structure BoundaryStep {A p} {code : CodeTable A} (ops : PublicOps A p)
    (atom : AtomicExecution p) (history : List (Label A p))
    (s : Resources code p) (l : Label A p) (t : Resources code p) : Prop where
  publicEffect : PublicStep ops history s l t
  cells : CellStep atom history.length s.cells l t.cells
  stack : ActivationStep s.activations l t.activations

end Leap.Host.Occurrence
