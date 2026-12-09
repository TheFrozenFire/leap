import Layered.Check.MapJournal
import Layered.Check.HasOcc
import Layered.Check.Unwind
import Layered.Check.NodeMemo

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
open Leap.EndStatement Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- A constant the input declares and its views make visible, as `get_dependency` checks. -/
def Declared (inp : parse.Input) (n : U32) : Prop :=
  ∃ d, parse.views.Input.get_dependency inp n = ok (.Ok d)

/-- A walk from the worklist `todo` that turns the marks `M` into `M'` marks only nodes inside every set
that contains the worklist and is closed under children. -/
def MarksBound (nodes : Nat → Option expr_ast.Node) (M M' : U32 → Prop) (todo : List U32) : Prop :=
  ∀ P : U32 → Prop, (∀ u x, P u → nodes u.val = some x → ∀ c ∈ nodeChildren x, P c) → (∀ u ∈ todo, P u) →
    ∀ u, M' u → M u ∨ P u

/-- A node the dependency walk has checked. -/
def Marked (owner : alloc.vec.Vec U32) (u : U32) : Prop :=
  ∃ o, owner.val[u.val]? = some o ∧ o ≠ core.num.U32.MAX

/-- Every checked node is a node of the arena, names only declared constants, and each of its children is
checked, pending in the worklist `todo`, or names no constant at or below it. -/
def LocalClosed (inp : parse.Input) (nodes : Nat → Option expr_ast.Node) (owner : alloc.vec.Vec U32)
    (todo : List U32) : Prop :=
  (∀ u x, Marked owner u → nodes u.val = some x →
    (∀ n ∈ nodeConsts x, Declared inp n) ∧
    ∀ c ∈ nodeChildren x, Marked owner c ∨ c ∈ todo ∨ ∀ n, ¬ ConstReach nodes c n) ∧
  ∀ u, Marked owner u → ∃ x, nodes u.val = some x

/-- With nothing pending, a checked node names only declared constants at and below it. -/
theorem LocalClosed.reach {inp : parse.Input} {nodes : Nat → Option expr_ast.Node} {owner : alloc.vec.Vec U32}
    (h : LocalClosed inp nodes owner []) {u n : U32} (hr : ConstReach nodes u n) :
    Marked owner u → Declared inp n := by
  induction hr with
  | here hx hn => exact fun hm => (h.1 _ _ hm hx).1 _ hn
  | child hx hc _ ih =>
    intro hm
    rcases (h.1 _ _ hm hx).2 _ hc with hm' | hm' | hm'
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
  sorry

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
  · refine ⟨⟨fun u y hm hy => ?_, hlc.2⟩, fun g hg => ?_⟩
    · obtain ⟨h1, h2⟩ := hlc.1 u y hm hy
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
    refine ⟨⟨fun u y hm hy => ?_, fun u hm => ?_⟩, fun g hg => ?_⟩
    · rcases (hmk u).mp hm with rfl | hm0
      · rw [hx] at hy; cases hy
        refine ⟨fun n hn => (hdecl n).mpr ?_, fun c hc => .inr (.inl (List.mem_append_right _ hc))⟩
        rcases hcon with hcon | hcon
        · exact (hlc.1 _ _ hcon hx).1 n hn
        · exact hcon n hn
      · obtain ⟨h1, h2⟩ := hlc.1 u y hm0 hy
        refine ⟨fun n hn => (hdecl n).mpr (h1 n hn), fun c hc => ?_⟩
        rcases h2 c hc with h | h | h
        · exact .inl ((hmk c).mpr (.inr h))
        · rcases List.mem_append.mp h with h | h
          · exact .inr (.inl (List.mem_append_left _ h))
          · simp only [List.mem_singleton] at h; subst h
            exact .inl ((hmk _).mpr (.inl rfl))
        · exact .inr (.inr h)
    · rcases (hmk u).mp hm with rfl | hm0
      · exact ⟨x, hx⟩
      · exact hlc.2 u hm0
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
  sorry

theorem checked_unowned_ne {v : U32} (h : parse.CHECKED_UNOWNED = ok v) : v ≠ core.num.U32.MAX := by
  intro he
  subst he
  unfold parse.CHECKED_UNOWNED at h
  have := UScalar.sub_equiv core.num.U32.MAX 2#u32
  rw [h] at this
  simp at this

/-- The queued index is below the reserved owner markers. -/
theorem next_job_index_not_max {inp : parse.Input} {job : U32}
    (h : parse.Input.next_job_index inp = ok job) : job ≠ core.num.U32.MAX := by
  sorry

#print axioms owner_set


private theorem push_val {v v' : alloc.vec.Vec U32} {x : U32}
    (h : alloc.vec.Vec.push v x = ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

/-- The goal of the dependency walk over the worklist `todo` from `self`. -/
abbrev DepWalkPost (self out : parse.Input) (G : List U32) : Prop :=
  out.t = self.t ∧ out.env = self.env ∧ out.views = self.views ∧ out.recording_deps = self.recording_deps ∧
    LocalClosed out (termCell self.t.scope) out.dep_graph.owner [] ∧
    ∀ g ∈ G, Marked out.dep_graph.owner g ∨ ∀ n, ¬ ConstReach (termCell self.t.scope) g n

private theorem noConst_leaf {nodes : Nat → Option expr_ast.Node} {e : U32} {x : expr_ast.Node}
    (hx : nodes e.val = some x) (hc : nodeConsts x = []) (hch : nodeChildren x = []) :
    ∀ n, ¬ ConstReach nodes e n := by
  intro n hr
  cases hr with
  | here hx' hn => rw [hx] at hx'; cases hx'; rw [hc] at hn; cases hn
  | child hx' hc' _ => rw [hx] at hx'; cases hx'; rw [hch] at hc'; cases hc'

/-- `check_dependencies_for`'s worklist loop (`parse.rs:1723-1825`): when it succeeds, every node it
checked names only declared constants at and below it, and so does every node it started from. -/
theorem dep_for_loop_ok (owner_id : U32) (is_job : Bool) (hid : owner_id ≠ core.num.U32.MAX) :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) out,
      parse.Input.check_dependencies_for_loop_loop todo self owner_id is_job = ok out → out.1 = .Ok () →
      TermStoreWF self.t.scope →
      ∀ G : List U32, LocalClosed self (termCell self.t.scope) self.dep_graph.owner todo.val →
      (∀ g ∈ G, Marked self.dep_graph.owner g ∨ g ∈ todo.val ∨
        ∀ n, ¬ ConstReach (termCell self.t.scope) g n) →
      DepWalkPost self out.2.1 G ∧
        MarksBound (termCell self.t.scope) (Marked self.dep_graph.owner) (Marked out.2.1.dep_graph.owner)
          todo.val := by
  sorry

#print axioms dep_for_loop_ok


/-- Growing the owner table with unchecked entries keeps which nodes are checked. -/
theorem marked_resize {v v' : alloc.vec.Vec U32} {n : Usize} (hn : v.val.length ≤ n.val)
    (h : alloc.vec.Vec.resize core.clone.CloneU32 v n core.num.U32.MAX = ok v') (u : U32) :
    Marked v' u ↔ Marked v u := by
  have hsp := alloc.vec.Vec.resize_spec core.clone.CloneU32 v n core.num.U32.MAX rfl
  rw [h, WP.spec_ok] at hsp
  unfold Marked
  rw [hsp]
  unfold List.resize
  simp only [Nat.zero_le, ↓reduceIte]
  constructor
  · rintro ⟨o, ho, hne⟩
    refine ⟨o, ?_, hne⟩
    rcases Nat.lt_or_ge u.val (List.take n.val v.val).length with hu | hu
    · rw [List.getElem?_append_left hu] at ho
      rw [List.getElem?_take] at ho
      split at ho
      · exact ho
      · cases ho
    · rw [List.getElem?_append_right hu, List.getElem?_replicate] at ho
      split at ho
      · cases ho; exact absurd rfl hne
      · cases ho
  · rintro ⟨o, ho, hne⟩
    refine ⟨o, ?_, hne⟩
    have hu : u.val < v.val.length := (List.getElem?_eq_some_iff.mp ho).1
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_take, ite_eq_left_iff.mpr (fun hh => absurd (by omega) hh)]
    exact ho

theorem LocalClosed.mono_todo {inp : parse.Input} {nodes : Nat → Option expr_ast.Node} {owner : alloc.vec.Vec U32}
    {todo todo' : List U32} (h : LocalClosed inp nodes owner todo) (hs : ∀ c ∈ todo, c ∈ todo') :
    LocalClosed inp nodes owner todo' :=
  ⟨fun u x hm hx => ⟨(h.1 u x hm hx).1, fun c hc => ((h.1 u x hm hx).2 c hc).imp id (Or.imp (hs c) id)⟩, h.2⟩

#print axioms marked_resize


/-- `check_dependencies_for` (`parse.rs:1652-1675`): when it succeeds, every constant named at or below
its root is declared, and the checked nodes stay closed. -/
theorem dep_for_ok {self self' : parse.Input} {root owner_id : U32}
    (hid : owner_id ≠ core.num.U32.MAX) (hwf : TermStoreWF self.t.scope)
    (hlc : LocalClosed self (termCell self.t.scope) self.dep_graph.owner [])
    (h : parse.Input.check_dependencies_for self root owner_id = ok (.Ok (), self')) :
    self'.t = self.t ∧ self'.env = self.env ∧ self'.views = self.views ∧ self'.recording_deps = self.recording_deps ∧
      LocalClosed self' (termCell self.t.scope) self'.dep_graph.owner [] ∧
      (∀ n, ConstReach (termCell self.t.scope) root n → Declared self n) ∧
      MarksBound (termCell self.t.scope) (Marked self.dep_graph.owner) (Marked self'.dep_graph.owner) [root] := by
  sorry

#print axioms dep_for_ok


/-! ### Without job recording -/

/-- A node the plain dependency walk has reached. -/
def MarkedB (deps : node_memo.NodeMemo Bool) (u : U32) : Prop := memoFlag deps u.val = true

/-- Every reached node is pending in the worklist, or is a node of the arena that names only declared
constants and has all its children reached. -/
structure ClosedB (declared : U32 → Prop) (nodes : Nat → Option expr_ast.Node) (deps : node_memo.NodeMemo Bool)
    (todo : List U32) : Prop where
  closed : ∀ u x, MarkedB deps u → nodes u.val = some x →
    u ∈ todo ∨ ((∀ n ∈ nodeConsts x, declared n) ∧ ∀ c ∈ nodeChildren x, MarkedB deps c)
  present : ∀ u, MarkedB deps u → u ∈ todo ∨ ∃ x, nodes u.val = some x
  tail : MemoTailClear deps

/-- With nothing pending, a reached node names only declared constants at and below it. -/
theorem ClosedB.reach {declared : U32 → Prop} {nodes : Nat → Option expr_ast.Node} {deps : node_memo.NodeMemo Bool}
    (h : ClosedB declared nodes deps []) {u n : U32} (hr : ConstReach nodes u n) :
    MarkedB deps u → declared n := by
  induction hr with
  | here hx hn =>
    intro hm
    rcases h.1 _ _ hm hx with hm' | hm'
    · cases hm'
    · exact hm'.1 _ hn
  | child hx hc _ ih =>
    intro hm
    rcases h.1 _ _ hm hx with hm' | hm'
    · cases hm'
    · exact ih (hm'.2 _ hc)

#print axioms ClosedB.reach

/-- A marking step keeps every reached node reached and pushes each newly reached node onto the
worklist. -/
def MarkStep (deps : node_memo.NodeMemo Bool) (todo : List U32) (deps' : node_memo.NodeMemo Bool) (todo' : List U32) :
    Prop :=
  (∀ u, MarkedB deps u → MarkedB deps' u) ∧ (∀ u, MarkedB deps' u → MarkedB deps u ∨ u ∈ todo') ∧
    (∀ u ∈ todo, u ∈ todo') ∧ (MemoTailClear deps → MemoTailClear deps')

theorem MarkStep.refl (deps : node_memo.NodeMemo Bool) (todo : List U32) : MarkStep deps todo deps todo :=
  ⟨fun _ h => h, fun _ h => .inl h, fun _ h => h, id⟩

theorem MarkStep.trans {d1 d2 d3 : node_memo.NodeMemo Bool} {t1 t2 t3 : List U32} (h1 : MarkStep d1 t1 d2 t2)
    (h2 : MarkStep d2 t2 d3 t3) : MarkStep d1 t1 d3 t3 :=
  ⟨fun u h => h2.1 u (h1.1 u h), fun u h => (h2.2.1 u h).elim (fun h => (h1.2.1 u h).imp id (h2.2.2.1 u)) .inr,
    fun u h => h2.2.2.1 u (h1.2.2.1 u h), h2.2.2.2 ∘ h1.2.2.2⟩

/-- Setting a node's flag in the plain walk's table reaches it and keeps every other reached node. -/
theorem bool_mark {deps after : node_memo.NodeMemo Bool} {c : U32} {old : Bool}
    (hm : node_memo.NodeMemo.replace core.marker.CopyBool Bool.Insts.CoreDefaultDefault
      deps (UScalar.cast .Usize c) true = ok (old, after)) :
    memoFlag deps c.val = old ∧ ∀ u, MarkedB after u ↔ u = c ∨ MarkedB deps u := by
  obtain ⟨hOld, _, hMark⟩ := memo_replace_flag hm
  rw [U32.cast_Usize_val_eq] at hOld hMark
  refine ⟨hOld.symm, fun u => ?_⟩
  unfold MarkedB
  rw [hMark]
  by_cases hu : u = c
  · subst u; simp
  · have hne : u.val ≠ c.val := fun he => hu (UScalar.eq_of_val_eq he)
    simp [hne, hu]

/-- Marking the child `c` (`parse.rs:1700-1712`): set its flag, record it for undo in a transaction,
and push it onto the worklist when it was not reached before; then continue with `K`. -/
theorem mark_tail {α : Type} {deps after : node_memo.NodeMemo Bool} {c : U32} {b1 : Bool}
    (hm : node_memo.NodeMemo.replace core.marker.CopyBool Bool.Insts.CoreDefaultDefault
      deps (UScalar.cast .Usize c) true = ok (b1, after))
    {tr : Bool} {undo : alloc.vec.Vec Usize} {todo : alloc.vec.Vec U32}
    {K : node_memo.NodeMemo Bool → alloc.vec.Vec Usize → alloc.vec.Vec U32 → Result α} {r : α}
    (h : (if b1 then K after undo todo else do
        let v3 ← if tr then do
            let i2 ← lift (UScalar.cast .Usize c)
            alloc.vec.Vec.push undo i2
          else ok undo
        let todo4 ← alloc.vec.Vec.push todo c
        K after v3 todo4) = ok r) :
    ∃ v v1 todo', MarkStep deps todo.val v todo'.val ∧ (∀ u ∈ todo'.val, u ∈ todo.val ∨ u = c) ∧
      MarkedB v c ∧ K v v1 todo' = ok r := by
  obtain ⟨hget, hmk⟩ := bool_mark hm
  have hmono : ∀ u, MarkedB deps u → MarkedB after u := fun u hu => (hmk u).mpr (.inr hu)
  cases b1 with
  | true =>
    simp only [↓reduceIte] at h
    refine ⟨_, undo, todo, ⟨hmono, fun u hu => .inl ?_, fun _ h => h, memo_replace_tail hm⟩,
      fun _ h => .inl h, (hmk c).mpr (.inl rfl), h⟩
    rcases (hmk u).mp hu with rfl | hu
    · exact hget
    · exact hu
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨v3, _, h⟩ := bind_eq_ok h
    obtain ⟨todo4, hp, h⟩ := bind_eq_ok h
    refine ⟨_, v3, todo4, ⟨hmono, fun u hu => ?_, fun u hu => by rw [push_val hp]; simp [hu], memo_replace_tail hm⟩,
      fun u hu => by rw [push_val hp] at hu; simpa using hu, (hmk c).mpr (.inl rfl), h⟩
    rcases (hmk u).mp hu with rfl | hu
    · exact .inr (by rw [push_val hp]; simp)
    · exact .inl hu

/-- One step of the plain walk keeps `ClosedB`: the popped node's constants are declared and its
children are reached. -/
theorem closedB_step {inp inp' : parse.Input} {nodes : Nat → Option expr_ast.Node}
    {deps deps' : node_memo.NodeMemo Bool} {todo1 todo' : List U32} {e : U32} {x : expr_ast.Node}
    (hdecl : ∀ n, Declared inp' n ↔ Declared inp n) (hcb : ClosedB (Declared inp) nodes deps (todo1 ++ [e]))
    (hx : nodes e.val = some x) (hms : MarkStep deps todo1 deps' todo')
    (hcon : ∀ n ∈ nodeConsts x, Declared inp n) (hch : ∀ c ∈ nodeChildren x, MarkedB deps' c) :
    ClosedB (Declared inp') nodes deps' todo' := by
  refine ⟨fun u y hm hy => ?_, fun u hm => ?_, hms.2.2.2 hcb.tail⟩
  swap
  · rcases hms.2.1 u hm with hm0 | ht
    · rcases hcb.2 u hm0 with hin | hc
      · rcases List.mem_append.mp hin with hin | hin
        · exact .inl (hms.2.2.1 u hin)
        · simp only [List.mem_singleton] at hin
          subst hin
          exact .inr ⟨x, hx⟩
      · exact .inr hc
    · exact .inl ht
  rcases hms.2.1 u hm with hm0 | ht
  · rcases hcb.1 u y hm0 hy with hin | ⟨h1, h2⟩
    · rcases List.mem_append.mp hin with hin | hin
      · exact .inl (hms.2.2.1 u hin)
      · simp only [List.mem_singleton] at hin
        subst hin
        rw [hx] at hy
        cases hy
        exact .inr ⟨fun n hn => (hdecl n).mpr (hcon n hn), hch⟩
    · exact .inr ⟨fun n hn => (hdecl n).mpr (h1 n hn), fun c hc => hms.1 c (h2 c hc)⟩
  · exact .inl ht

#print axioms mark_tail
#print axioms closedB_step

/-- The literal check made when the plain dependency walk pops a node. Checking a string can also set the package cache. -/
def WalkLiteral (a b : parse.Input) : expr_ast.Node → Prop
  | .Nat _ => b.string_package = a.string_package ∧
      parse.Input.literal_dependencies a (Array.to_slice term.NAT_LITERAL_NAMES) = ok (.Ok ())
  | .Str _ => ∃ c, parse.Input.string_literal_support a = ok (.Ok (), c) ∧ b.string_package = c.string_package
  | _ => b.string_package = a.string_package

/-- Induction over the nodes actually popped by a successful plain dependency walk. Each step supplies its literal check, declared constants and the marks made on its children. -/
theorem depB_loop_induct {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (P : parse.Input → List U32 → Prop)
    (done_ : ∀ a, out.2.1 = a → P a [])
    (step : ∀ (a b : parse.Input) (tail next : List U32) (e : U32) (nd : expr_ast.Node),
      termCell a.t.scope e.val = some nd →
      b.t = a.t → b.env = a.env → b.views = a.views → b.recording_deps = a.recording_deps → b.base_verdicts = a.base_verdicts →
      WalkLiteral a b nd → MarkStep a.dependencies tail b.dependencies next →
      (∀ u ∈ next, u ∈ tail ∨ u ∈ nodeChildren nd) →
      (∀ n ∈ nodeConsts nd, Declared a n) → (∀ c ∈ nodeChildren nd, MarkedB b.dependencies c) →
      P b next → P a (tail ++ [e])) :
    ∀ todo self, parse.Input.check_dependencies_loop_loop todo self = ok out → out.1 = .Ok () →
      TermStoreWF self.t.scope → P self todo.val := by
  sorry

/-- `check_dependencies`' worklist loop (`parse.rs:1677-1721`): when it succeeds, every reached node
names only declared constants at and below it, and the nodes reached before stay reached. -/
theorem depB_loop_ok :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) out,
      parse.Input.check_dependencies_loop_loop todo self = ok out → out.1 = .Ok () →
      TermStoreWF self.t.scope →
      ∀ G : List U32, ClosedB (Declared self) (termCell self.t.scope) self.dependencies todo.val →
      (∀ g ∈ G, MarkedB self.dependencies g) →
      out.2.1.t = self.t ∧ out.2.1.env = self.env ∧ out.2.1.views = self.views ∧
        out.2.1.recording_deps = self.recording_deps ∧ ClosedB (Declared out.2.1) (termCell self.t.scope) out.2.1.dependencies [] ∧
        (∀ g ∈ G, MarkedB out.2.1.dependencies g) ∧
        MarksBound (termCell self.t.scope) (MarkedB self.dependencies) (MarkedB out.2.1.dependencies) todo.val := by
  intro todo self out run accepted wf
  let P := fun (self : parse.Input) (todo : List U32) => ∀ G : List U32, ClosedB (Declared self) (termCell self.t.scope) self.dependencies todo →
      (∀ g ∈ G, MarkedB self.dependencies g) →
      out.2.1.t = self.t ∧ out.2.1.env = self.env ∧ out.2.1.views = self.views ∧
        out.2.1.recording_deps = self.recording_deps ∧ ClosedB (Declared out.2.1) (termCell self.t.scope) out.2.1.dependencies [] ∧
        (∀ g ∈ G, MarkedB out.2.1.dependencies g) ∧
        MarksBound (termCell self.t.scope) (MarkedB self.dependencies) (MarkedB out.2.1.dependencies) todo
  apply depB_loop_induct (out := out) P _ _ todo self run accepted wf
  · intro a eq G hcb hG
    rw [eq]
    exact ⟨rfl, rfl, rfl, rfl, hcb, hG, fun _ _ _ _ hu => .inl hu⟩
  · intro self self' tail next e nd hcell ht he hv hrd _ _ hms htq hcon hch ih G hcb hG
    have hcb' := closedB_step (inp' := self') (fun n => declared_congr hv he) hcb hcell hms hcon hch
    obtain ⟨h1, h2, h3, h0, h4, h5, hb⟩ := ih G
      (by rw [ht]; exact hcb') (fun g hg => hms.1 g (hG g hg))
    refine ⟨h1.trans ht, h2.trans he, h3.trans hv, h0.trans hrd, by rw [ht] at h4; exact h4, h5, ?_⟩
    intro P hcl htP u hu
    rw [ht] at hb
    have heP : P e := htP e (List.mem_append_right _ (List.mem_singleton_self e))
    have htd2 : ∀ c ∈ next, P c := fun c hc => by
      rcases htq c hc with hc | hc
      · exact htP c (List.mem_append_left _ hc)
      · exact hcl e nd heP hcell c hc
    rcases hb P hcl htd2 u hu with hm | hm
    · rcases hms.2.1 u hm with hm | hm
      · exact .inl hm
      · exact .inr (htd2 u hm)
    · exact .inr hm

#print axioms depB_loop_ok

theorem mark_dependency_ok {self self1 : parse.Input} {e : U32} {b : Bool}
    (h : parse.Input.mark_dependency self e = ok (b, self1)) :
    self1.t = self.t ∧ self1.env = self.env ∧ self1.views = self.views ∧
      self1.recording_deps = self.recording_deps ∧ memoFlag self.dependencies e.val = b ∧
      (∀ u, MarkedB self1.dependencies u ↔ u = e ∨ MarkedB self.dependencies u) ∧
      (MemoTailClear self.dependencies → MemoTailClear self1.dependencies) := by
  unfold parse.Input.mark_dependency at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  simp only [lift] at hi
  cases Result.ok_injective hi
  obtain ⟨⟨b1, back⟩, hm, h⟩ := bind_eq_ok h
  obtain ⟨hget, hmk⟩ := bool_mark hm
  cases b1 with
  | true =>
    dsimp only at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, rfl, rfl, rfl, hget, hmk, memo_replace_tail hm⟩
  | false =>
    dsimp only at h
    split at h
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, rfl, rfl, rfl, hget, hmk, memo_replace_tail hm⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, rfl, rfl, rfl, hget, hmk, memo_replace_tail hm⟩

theorem ClosedB.congr {inp inp' : parse.Input} {nodes : Nat → Option expr_ast.Node} {deps : node_memo.NodeMemo Bool}
    {todo : List U32} (hdecl : ∀ n, Declared inp' n ↔ Declared inp n) (h : ClosedB (Declared inp) nodes deps todo) :
    ClosedB (Declared inp') nodes deps todo :=
  ⟨fun u x hm hx => (h.closed u x hm hx).imp id fun ⟨h1, h2⟩ => ⟨fun n hn => (hdecl n).mpr (h1 n hn), h2⟩,
    h.present, h.tail⟩

theorem string_literal_support_deps {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = ok (r, self')) : self'.dependencies = self.dependencies := by
  obtain ⟨b, rfl⟩ := string_literal_support_package h
  rfl

theorem check_dependencies_for_loop_deps :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) (owner : U32) (job : Bool) res,
      parse.Input.check_dependencies_for_loop_loop todo self owner job = ok res →
      res.2.1.dependencies = self.dependencies := by
  sorry

theorem check_dependencies_for_loop_deps' {todo : alloc.vec.Vec U32} {self : parse.Input} {owner : U32} {job : Bool}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (h : parse.Input.check_dependencies_for_loop_loop todo self owner job = ok res) :
    res.2.1.dependencies = self.dependencies := by
  sorry

/-- `check_dependencies_for` (`parse.rs:1741-1765`) writes only the owner table: the plain table stays. -/
theorem check_dependencies_for_deps {self self' : parse.Input} {e owner : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_dependencies_for self e owner = ok (r, self')) : self'.dependencies = self.dependencies := by
  sorry

theorem mark_dependency_dep_graph {self self' : parse.Input} {e : U32} {b : Bool}
    (h : parse.Input.mark_dependency self e = ok (b, self')) : self'.dep_graph = self.dep_graph := by
  sorry

theorem string_literal_support_dep_graph {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = ok (r, self')) : self'.dep_graph = self.dep_graph := by
  sorry

theorem check_dependencies_loop_dep_graph :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) res,
      parse.Input.check_dependencies_loop_loop todo self = ok res → res.2.1.dep_graph = self.dep_graph := by
  sorry

theorem check_dependencies_loop_dep_graph' {todo : alloc.vec.Vec U32} {self : parse.Input}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (h : parse.Input.check_dependencies_loop_loop todo self = ok res) : res.2.1.dep_graph = self.dep_graph := by
  sorry

/-- `check_dependencies` outside recording mode (`parse.rs:1719-1739`) leaves the dependency graph. -/
theorem check_dependencies_dep_graph {self self' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} (hr : self.recording_deps = false)
    (h : parse.Input.check_dependencies self e = ok (r, self')) : self'.dep_graph = self.dep_graph := by
  sorry

/-- The dependency table in use is closed: the owner table when recording jobs, with the plain table empty, and the
plain table otherwise. -/
def DepClosed (inp : parse.Input) : Prop :=
  if inp.recording_deps then
    LocalClosed inp (termCell inp.t.scope) inp.dep_graph.owner [] ∧ ∀ j, memoFlag inp.dependencies j = false
  else ClosedB (Declared inp) (termCell inp.t.scope) inp.dependencies []

/-- A node the dependency table in use marks. -/
def DepMarked (inp : parse.Input) (u : U32) : Prop :=
  if inp.recording_deps then Marked inp.dep_graph.owner u else MarkedB inp.dependencies u

/-- `check_dependencies` (`parse.rs:1630-1649`): when it succeeds, every constant named at or below
`root` is declared, the dependency table stays closed, and every node it newly marks lies in every
child-closed set containing `root`. -/
theorem dep_ok {self self' : parse.Input} {root : U32} (hwf : TermStoreWF self.t.scope)
    (hdc : DepClosed self) (h : parse.Input.check_dependencies self root = ok (.Ok (), self')) :
    self'.t = self.t ∧ self'.env = self.env ∧ self'.views = self.views ∧
      self'.recording_deps = self.recording_deps ∧ DepClosed self' ∧
      (∀ n, ConstReach (termCell self.t.scope) root n → Declared self n) ∧
      MarksBound (termCell self.t.scope) (DepMarked self) (DepMarked self') [root] := by
  sorry

#print axioms dep_ok

end Layered.Check

namespace Layered.Session

open Layered.Check

/-! ### Literal admission -/

def LiteralAt (nodes : Nat → Option expr_ast.Node) (root : U32) (nm : Lean.Name) : Prop :=
  ∃ e, NodeBelow nodes root e ∧
    (((∃ k, nodes e.val = some (.Nat k)) ∧ nm ∈ natLitNames) ∨
     ((∃ x, nodes e.val = some (.Str x)) ∧ nm ∈ strLitNames))

/-- The literal dependencies of the marked roots and the cached string flag are spelled. -/
structure LiteralAdmission (inp : parse.Input) : Prop where
  cached : inp.string_package = true → ∀ nm ∈ strLitNames, Spelled inp.env nm
  memo : ∀ root nm, DepMarked inp root → LiteralAt (termCell inp.t.scope) root nm → Spelled inp.env nm

end Layered.Session
