module

public import ModuleTheory.Placement
public import SessionTheory.Block

/-! # The binder and application paths of a relocated recursor rule -/

@[expose] public section

namespace Leap.ModuleTheory

open Leap.SessionTheory

theorem peelLams_placed {a b : Cells Nat} {ρ : Reloc} {root : Nat} (placed : TreePlaced a b ρ root)
    {e n : Nat} {domains : List Nat} {body : Nat}
    (below : Below a.node NodeView.children root e)
    (read : peelRawLamsWithDoms id a.node n e = some (domains, body)) :
    peelRawLamsWithDoms id b.node n (ρ.node e) = some (domains.map ρ.node, ρ.node body) ∧
      Below a.node NodeView.children root body ∧
      ∀ d ∈ domains, Below a.node NodeView.children root d := by
  induction n generalizing e body domains with
  | zero =>
    simp only [peelRawLamsWithDoms, Option.some.injEq, Prod.mk.injEq] at read
    obtain ⟨rfl, rfl⟩ := read
    exact ⟨rfl, below, by simp⟩
  | succ n ih =>
    simp only [peelRawLamsWithDoms, id_eq] at read
    split at read
    · rename_i d sub hCell
      obtain ⟨⟨tail, last⟩, hTail, pair⟩ := Option.map_eq_some_iff.mp read
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
      have subBelow : Below a.node NodeView.children root sub :=
        .child below hCell (by simp [NodeView.children])
      obtain ⟨next, lastBelow, tailBelow⟩ := ih subBelow hTail
      refine ⟨?_, lastBelow, ?_⟩
      · have placedCell := placed.node below hCell
        simp only [NodeView.reloc] at placedCell
        simp only [peelRawLamsWithDoms, id_eq, placedCell, next, Option.map_some, List.map_cons]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact .child below hCell (by simp [NodeView.children])
        · exact tailBelow x hx
    · cases read

/-- A maximal application spine ending at a concrete non-application cell. -/
inductive AppSpineAt (nodes : Nat → Option (NodeView Nat)) : Nat → Nat → List Nat → Prop where
  | head {e : Nat} {cell : NodeView Nat} : nodes e = some cell →
      (∀ f a, cell ≠ .app f a) → AppSpineAt nodes e e List.nil
  | app {e f a head : Nat} {args : List Nat} : nodes e = some (.app f a) →
      AppSpineAt nodes f head args → AppSpineAt nodes e head (args ++ [a])

theorem AppSpineAt.placed {a b : Cells Nat} {ρ : Reloc} {root : Nat} (placement : TreePlaced a b ρ root)
    {e head : Nat} {args : List Nat} (source : AppSpineAt a.node e head args)
    (below : Below a.node NodeView.children root e) :
    AppSpineAt b.node (ρ.node e) (ρ.node head) (args.map ρ.node) ∧
      Below a.node NodeView.children root head ∧
      ∀ arg ∈ args, Below a.node NodeView.children root arg := by
  induction source with
  | @head _ cell atCell notApp =>
    refine ⟨.head (placement.node below atCell) ?_, below, by simp⟩
    intro f a equal
    cases cell <;> simp_all [NodeView.reloc]
  | app atCell _ ih =>
    obtain ⟨target, headBelow, argsBelow⟩ := ih (.child below atCell (by simp [NodeView.children]))
    rw [List.map_append]
    refine ⟨.app (placement.node below atCell) target, headBelow, ?_⟩
    intro arg takes
    rcases List.mem_append.mp takes with earlier | last
    · exact argsBelow arg earlier
    · obtain rfl := List.mem_singleton.mp last
      exact .child below atCell (by simp [NodeView.children])

theorem AppSpineAt.rawAppSpine {nodes : Nat → Option (NodeView Nat)}
    {e head : Nat} {args : List Nat} (spine : AppSpineAt nodes e head args)
    (fuel : Nat) (enough : args.length < fuel) :
    rawAppSpine id nodes fuel e = (head, args) := by
  induction spine generalizing fuel with
  | head atCell notApp =>
    cases fuel with
    | zero => rfl
    | succ fuel =>
      simp only [Leap.SessionTheory.rawAppSpine, id_eq, atCell]
      split
      · rename_i f a h
        exact (notApp f a (Option.some.inj h)).elim
      · rfl
  | app atCell _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have prior := ih fuel (by simp only [List.length_append, List.length_singleton] at enough; omega)
      simp [Leap.SessionTheory.rawAppSpine, atCell, prior]

end Leap.ModuleTheory
