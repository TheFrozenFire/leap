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


theorem declared_congr {inp inp' : parse.Input} (hv : inp'.views = inp.views) (he : inp'.env = inp.env)
    {n : U32} : Declared inp' n ↔ Declared inp n := by
  unfold Declared parse.views.Input.get_dependency parse.views.Input.check_dependency_visibility
  rw [hv, he]

theorem record_edge_owner {g g' : parse.DepGraph} {dep user : U32}
    (h : parse.DepGraph.record_edge g dep user = ok g') : g'.owner = g.owner := by
  unfold parse.DepGraph.record_edge at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      rfl
    · cases Result.ok_injective h; rfl
  · cases Result.ok_injective h; rfl

theorem string_literal_support_package {self self1 : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = ok (r, self1)) :
    ∃ b, self1 = { self with string_package := b } := by
  unfold parse.Input.string_literal_support at h
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).2; exact ⟨self.string_package, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨r1, -, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).2; exact ⟨self.string_package, rfl⟩
    | Ok _ =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · cases (Prod.mk.inj (Result.ok_injective h)).2; exact ⟨true, rfl⟩
      · obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).2; exact ⟨self.string_package, rfl⟩

theorem marked_set {owner owner' : alloc.vec.Vec U32} {e : U32} {v : U32} (hv : v ≠ core.num.U32.MAX)
    (hlen : e.val < owner.val.length) (h : owner'.val = owner.val.set e.val v) {u : U32} :
    Marked owner' u ↔ u = e ∨ Marked owner u := by
  unfold Marked
  rw [h]
  by_cases hu : u = e
  · subst hu
    simp only [List.getElem?_set_self hlen, Option.some.injEq, true_or, iff_true]
    exact ⟨v, rfl, hv⟩
  · have hne : u.val ≠ e.val := fun he => hu (UScalar.eq_of_val_eq he)
    rw [List.getElem?_set_ne (Ne.symm hne)]
    simp [hu]

/-- One step of the walk keeps `LocalClosed`: the popped node either keeps its mark (or names no
constant), or gets marked with its constants declared and its children pushed. -/
theorem localClosed_step {inp inp' : parse.Input} {nodes : Nat → Option expr_ast.Node}
    {owner owner' : alloc.vec.Vec U32} {todo1 todo' : List U32} {e : U32} {G : List U32}
    (hdecl : ∀ n, Declared inp' n ↔ Declared inp n)
    (hlc : LocalClosed inp nodes owner (todo1 ++ [e]))
    (hG : ∀ g ∈ G, Marked owner g ∨ g ∈ todo1 ++ [e] ∨ ∀ n, ¬ ConstReach nodes g n)
    (hstep : (owner' = owner ∧ todo' = todo1 ∧ (Marked owner e ∨ ∀ n, ¬ ConstReach nodes e n)) ∨
      (∃ v, v ≠ core.num.U32.MAX ∧ e.val < owner.val.length ∧ owner'.val = owner.val.set e.val v ∧
        ∃ x, nodes e.val = some x ∧ (Marked owner e ∨ ∀ n ∈ nodeConsts x, Declared inp n) ∧
          todo' = todo1 ++ nodeChildren x)) :
    LocalClosed inp' nodes owner' todo' ∧
      ∀ g ∈ G, Marked owner' g ∨ g ∈ todo' ∨ ∀ n, ¬ ConstReach nodes g n := by
  rcases hstep with ⟨rfl, rfl, he⟩ | ⟨v, hv, hlen, hset, x, hx, hcon, rfl⟩
  · refine ⟨fun u y hm hy => ?_, fun g hg => ?_⟩
    · obtain ⟨h1, h2⟩ := hlc u y hm hy
      refine ⟨fun n hn => (hdecl n).mpr (h1 n hn), fun c hc => ?_⟩
      rcases h2 c hc with h | h | h
      · exact .inl h
      · rcases List.mem_append.mp h with h | h
        · exact .inr (.inl h)
        · simp only [List.mem_singleton] at h; subst h
          rcases he with he | he
          · exact .inl he
          · exact .inr (.inr he)
      · exact .inr (.inr h)
    · rcases hG g hg with h | h | h
      · exact .inl h
      · rcases List.mem_append.mp h with h | h
        · exact .inr (.inl h)
        · simp only [List.mem_singleton] at h; subst h
          rcases he with he | he
          · exact .inl he
          · exact .inr (.inr he)
      · exact .inr (.inr h)
  · have hmk := fun u => marked_set (owner := owner) (owner' := owner') hv hlen hset (u := u)
    refine ⟨fun u y hm hy => ?_, fun g hg => ?_⟩
    · rcases (hmk u).mp hm with rfl | hm0
      · rw [hx] at hy; cases hy
        refine ⟨fun n hn => (hdecl n).mpr ?_, fun c hc => .inr (.inl (List.mem_append_right _ hc))⟩
        rcases hcon with hcon | hcon
        · exact (hlc _ _ hcon hx).1 n hn
        · exact hcon n hn
      · obtain ⟨h1, h2⟩ := hlc u y hm0 hy
        refine ⟨fun n hn => (hdecl n).mpr (h1 n hn), fun c hc => ?_⟩
        rcases h2 c hc with h | h | h
        · exact .inl ((hmk c).mpr (.inr h))
        · rcases List.mem_append.mp h with h | h
          · exact .inr (.inl (List.mem_append_left _ h))
          · simp only [List.mem_singleton] at h; subst h
            exact .inl ((hmk _).mpr (.inl rfl))
        · exact .inr (.inr h)
    · rcases hG g hg with h | h | h
      · exact .inl ((hmk g).mpr (.inr h))
      · rcases List.mem_append.mp h with h | h
        · exact .inr (.inl (List.mem_append_left _ h))
        · simp only [List.mem_singleton] at h; subst h
          exact .inl ((hmk _).mpr (.inl rfl))
      · exact .inr (.inr h)

#print axioms localClosed_step


private theorem owner_index {v : alloc.vec.Vec U32} {i : Usize} {x : U32}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i = ok x) : v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  cases hg : v.val[i.val]? with
  | none => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; exact absurd h (by simp)
  | some y => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; cases Result.ok_injective h; rfl

private theorem owner_set {v : alloc.vec.Vec U32} {i : Usize} {x : U32} {back : U32 → alloc.vec.Vec U32}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) v i = ok (x, back)) :
    ∀ y, (back y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x0, hx0, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact fun z => alloc.vec.Vec.set_val_eq v i z

theorem non_job_owner_ne {v : U32} (h : parse.NON_JOB_OWNER = ok v) : v ≠ core.num.U32.MAX := by
  intro he
  subst he
  unfold parse.NON_JOB_OWNER at h
  have := UScalar.sub_equiv core.num.U32.MAX 1#u32
  rw [h] at this
  simp at this

theorem checked_unowned_ne {v : U32} (h : parse.CHECKED_UNOWNED = ok v) : v ≠ core.num.U32.MAX := by
  intro he
  subst he
  unfold parse.CHECKED_UNOWNED at h
  have := UScalar.sub_equiv core.num.U32.MAX 2#u32
  rw [h] at this
  simp at this

#print axioms owner_set

end Layered.Check
