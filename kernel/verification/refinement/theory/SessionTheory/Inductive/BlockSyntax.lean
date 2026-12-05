module

public import SessionTheory.Inductive.IHWitness

@[expose] public section

/-!
# The syntax of a checked inductive block

`BlockSyntax` collects the syntactic data a successful, safe block check supplies: the shared universe
vectors and elimination choice, the prior container catalogue and the enriched FIFO run of nested
discovery with its private names, the expanded member dimensions, the located former types and
constructor roots with their opened fields and walks, the generator input and output, and the
restored package with its installed rows.
-/

namespace Leap.SessionTheory

open Leap.EndStatement

set_option autoImplicit false

variable {H : Type} (index : H → Nat)

/-- A located tree: a handle and its open tree in the cells. -/
def Located (C : Cells H) := Σ e : H, {t : BlockRaw H // TreeAt index C e t}

/-- The level handles read as the parameters named by `names`. -/
def LevelsRead (C : Cells H) (levels names : List H) : Prop :=
  List.Forall₂ (fun l u => C.level (index l) = some (.param u)) levels names

/-- The number of members of an expanded block. -/
abbrev memberCount {H : Type} (types : List (SubmittedFormer H)) (registry : List DiscoverAuxEntry) : Nat :=
  types.length + registry.length

/-- The syntax of the universes, nested discovery and member dimensions of a block. -/
structure BlockSyntaxCore (h : Cut H) (q : RecordView H) (np : Nat) (types : List (SubmittedFormer H)) where
  /-- The common ordered universe parameters of every signature. -/
  universes : List H
  universes_eq : ∀ t ∈ types, t.sig.params = universes
  /-- The block levels read as those parameters in the return cells. -/
  blockLevels : List H
  blockLevels_read : LevelsRead index q.after blockLevels universes
  /-- The recursor universes: the block's, with the fresh elimination parameter prefixed exactly for
  unrestricted elimination, and their levels. -/
  onlyProp : Bool
  recUniverses : List H
  recLevels : List H
  elim : H
  recUniverses_eq : if onlyProp then recUniverses = universes else ∃ u, recUniverses = u :: universes
  recLevels_read : LevelsRead index q.after recLevels recUniverses
  elim_read : if onlyProp then q.after.level (index elim) = some .zero
    else ∃ u, recUniverses.head? = some u ∧ q.after.level (index elim) = some (.param u)
  kFlag : Bool
  /-- The decoded primary names, block universe trees and submitted constructor bodies below the
  parameters. -/
  primaryNames : List Lean.Name
  primaryNames_dec : List.Forall₂ (NameDenotes index q.before.key) (types.map (·.sig.name)) primaryNames
  lsB : List RawUniv
  lsB_dec : ∃ names : List Lean.Name, List.Forall₂ (NameDenotes index q.before.key) universes names ∧
    lsB = names.map .param
  seeds : List DiscoverWorkItem
  seeds_dec : List.Forall₂ (fun (t : SubmittedFormer H) (item : DiscoverWorkItem) =>
    List.Forall₂ (fun (c : SubmittedCtor H) body => ∃ r, RawExprTreeDenotes index q.before c.sig.ty r ∧
      peelRawPis np r = some body) t.constructors item) types seeds
  /-- The prior containers, the registry, the private names and the expanded constructor bodies of
  every popped work item. -/
  containers : Lean.Name → Option PriorContainerSpec
  registry : List DiscoverAuxEntry
  priv : Nat → Lean.Name
  priv_inj : ∀ a b, a < registry.length → b < registry.length → priv a = priv b → a = b
  priv_fresh : ∀ a, a < registry.length → priv a ∉ primaryNames ∧ containers (priv a) = none
  outss : List (List RawExpr)
  queueRun : ReplaceQueueRun containers primaryNames np priv lsB List.nil seeds outss registry
  members : outss.length = memberCount types registry

namespace BlockSyntaxCore

variable {index} {h : Cut H} {q : RecordView H} {np : Nat} {types : List (SubmittedFormer H)}
  (S : BlockSyntaxCore index h q np types)

/-- The constructor count of an expanded member. -/
def nctors (j : Fin (memberCount types S.registry)) : Nat :=
  (S.outss[j.val]'(by rw [S.members]; exact j.isLt)).length

end BlockSyntaxCore


/-! ### Opened constructors and their field walks -/

/-- An occurrence test on open trees: a constant or projection owner whose name is active, or a
literal whose supporting names include an active one. -/
def blockMentions (decode : H → Option Lean.Name) (active natSupport strSupport : List Lean.Name) :
    BlockRaw H → Bool
  | .const n _ => match decode n with
    | some nm => active.contains nm
    | none => false
  | .proj o _ x => (match decode o with
    | some nm => active.contains nm
    | none => false) || blockMentions decode active natSupport strSupport x
  | .natLit _ => natSupport.any active.contains
  | .strLit _ => strSupport.any active.contains
  | .app f a => blockMentions decode active natSupport strSupport f ||
      blockMentions decode active natSupport strSupport a
  | .lam A b | .pi A b => blockMentions decode active natSupport strSupport A ||
      blockMentions decode active natSupport strSupport b
  | .letE A v b => blockMentions decode active natSupport strSupport A ||
      blockMentions decode active natSupport strSupport v || blockMentions decode active natSupport strSupport b
  | _ => false

/-- The free local `x` occurs in the tree. -/
def freeIn [DecidableEq H] (x : H) : BlockRaw H → Bool
  | .free y => decide (y = x)
  | .app f a => freeIn x f || freeIn x a
  | .lam A b | .pi A b => freeIn x A || freeIn x b
  | .letE A v b => freeIn x A || freeIn x v || freeIn x b
  | .proj _ _ b => freeIn x b
  | _ => false

/-- The exit a walk reaches: an ordinary tail, or the active member at the shared levels applied to the
parameter locals and its full index arity. -/
def ExitAt [DecidableEq H] (decode : H → Option Lean.Name) (memberName : Nat → Lean.Name) (levels : List H)
    (P : List (OpenBinder H)) (arity : Nat → Nat) (Clean : BlockRaw H → Prop) {p : Nat}
    {r : List DiscoverAuxEntry} : FieldExit H p r → BlockRaw H → Prop
  | .ordinary, z => Clean z
  | .recursive t indices, z =>
    let tn := match t with
      | .inl s => s.val
      | .inr a => p + a.val
    ∃ n, decode n = some (memberName tn) ∧ spine z = (.const n levels, vars P ++ indices) ∧
      indices.length = arity tn ∧ ∀ i ∈ indices, Clean i


end Leap.SessionTheory
