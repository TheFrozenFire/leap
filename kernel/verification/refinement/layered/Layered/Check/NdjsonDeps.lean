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
open Leap.EndStatement Leap.Refinement.Terms Layered.Terms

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


private theorem push_val {v v' : alloc.vec.Vec U32} {x : U32}
    (h : alloc.vec.Vec.push v x = ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

/-- The goal of the dependency walk over the worklist `todo` from `self`. -/
abbrev DepWalkPost (self out : parse.Input) (G : List U32) : Prop :=
  out.t = self.t ∧ out.env = self.env ∧ out.views = self.views ∧
    LocalClosed out (arenaCell self.t.scope.nodes) out.dep_graph.owner [] ∧
    ∀ g ∈ G, Marked out.dep_graph.owner g ∨ ∀ n, ¬ ConstReach (arenaCell self.t.scope.nodes) g n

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
      InMemoryArenaWF self.t.scope.nodes →
      ∀ G : List U32, LocalClosed self (arenaCell self.t.scope.nodes) self.dep_graph.owner todo.val →
      (∀ g ∈ G, Marked self.dep_graph.owner g ∨ g ∈ todo.val ∨
        ∀ n, ¬ ConstReach (arenaCell self.t.scope.nodes) g n) →
      DepWalkPost self out.2.1 G := by
  partial_induct parse.Input.check_dependencies_for_loop_loop
  intro loop ih todo self out h hok hwf G hlc hG
  obtain ⟨⟨o, todo1⟩, hpop, h⟩ := bind_eq_ok h
  obtain ⟨htd, ho⟩ := vec_pop_last hpop
  cases o with
  | none =>
    cases Result.ok_injective h
    have hnil : todo.val = [] := List.getLast?_eq_none_iff.mp ho.symm
    rw [hnil] at hlc hG
    exact ⟨rfl, rfl, rfl, hlc, fun g hg => (hG g hg).elim .inl
      (fun h => h.elim (fun h => absurd h List.not_mem_nil) .inr)⟩
  | some e =>
    have htodo : todo.val = todo1.val ++ [e] := by
      rw [htd]
      exact (List.dropLast_append_getLast? e ho.symm).symm
    rw [htodo] at hlc hG
    obtain ⟨idx, hidx, h⟩ := bind_eq_ok h
    simp only [lift] at hidx
    cases Result.ok_injective hidx
    obtain ⟨prev, hprev, h⟩ := bind_eq_ok h
    have hprev' := owner_index hprev
    rw [U32.cast_Usize_val_eq] at hprev'
    have hlen : e.val < self.dep_graph.owner.val.length := (List.getElem?_eq_some_iff.mp hprev').1
    have hmk : prev ≠ core.num.U32.MAX → Marked self.dep_graph.owner e := fun hne => ⟨prev, hprev', hne⟩
    have cont : ∀ (self' : parse.Input) (todo' : alloc.vec.Vec U32),
        loop todo' self' owner_id is_job = ok out →
        self'.t = self.t → self'.env = self.env → self'.views = self.views →
        ((self'.dep_graph.owner = self.dep_graph.owner ∧ todo'.val = todo1.val ∧
            (Marked self.dep_graph.owner e ∨ ∀ n, ¬ ConstReach (arenaCell self.t.scope.nodes) e n)) ∨
          (∃ v, v ≠ core.num.U32.MAX ∧ e.val < self.dep_graph.owner.val.length ∧
            self'.dep_graph.owner.val = self.dep_graph.owner.val.set e.val v ∧
            ∃ x, arenaCell self.t.scope.nodes e.val = some x ∧
              (Marked self.dep_graph.owner e ∨ ∀ n ∈ nodeConsts x, Declared self n) ∧
              todo'.val = todo1.val ++ nodeChildren x)) →
        DepWalkPost self out.2.1 G := by
      intro self' todo' hrec ht he hv hst
      have hst' : (self'.dep_graph.owner = self.dep_graph.owner ∧ todo'.val = todo1.val ∧
            (Marked self.dep_graph.owner e ∨ ∀ n, ¬ ConstReach (arenaCell self.t.scope.nodes) e n)) ∨
          (∃ v, v ≠ core.num.U32.MAX ∧ e.val < self.dep_graph.owner.val.length ∧
            self'.dep_graph.owner.val = self.dep_graph.owner.val.set e.val v ∧
            ∃ x, arenaCell self.t.scope.nodes e.val = some x ∧
              (Marked self.dep_graph.owner e ∨ ∀ n ∈ nodeConsts x, Declared self n) ∧
              todo'.val = todo1.val ++ nodeChildren x) := hst
      obtain ⟨hlc', hG'⟩ := localClosed_step (inp' := self') (owner' := self'.dep_graph.owner) (todo' := todo'.val)
        (fun n => declared_congr hv he) hlc hG hst'
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih todo' self' out hrec hok (by rw [ht]; exact hwf) G (by rw [ht]; exact hlc')
        (by rw [ht]; exact hG')
      exact ⟨h1.trans ht, h2.trans he, h3.trans hv, by rw [ht] at h4; exact h4, by rw [ht] at h5; exact h5⟩
    have herr : ∀ {e1 : error_ast.Error error.Diagnostic} {x : parse.Input} {v : alloc.vec.Vec U32},
        (ok (.Err e1, x, v) : Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
          parse.Input × alloc.vec.Vec U32)) = ok out → False := fun h => by
      cases Result.ok_injective h; cases hok
    have hset : ∀ {y : U32} {back : U32 → alloc.vec.Vec U32} (w : U32),
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) self.dep_graph.owner
          (UScalar.cast .Usize e) = ok (y, back) →
        (back w).val = self.dep_graph.owner.val.set e.val w := fun w hm => by
      rw [owner_set hm w, U32.cast_Usize_val_eq]
    obtain ⟨sv, hs, h⟩ := bind_eq_ok h
    cases is_job with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      split at hs
      · rename_i hne
        cases Result.ok_injective hs
        exact cont self todo1 h rfl rfl rfl (.inl ⟨rfl, rfl, .inl (hmk (by simpa using hne))⟩)
      · rename_i hmax
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at hs1
        cases Result.ok_injective hs1
        obtain ⟨nd, hnd, hs⟩ := bind_eq_ok hs
        have hcell := arena_index_cell hwf hnd
        rw [U32.cast_Usize_val_eq] at hcell
        obtain ⟨s2, hs2, hs⟩ := bind_eq_ok hs
        obtain ⟨s3, hs3, hs⟩ := bind_eq_ok hs
        have hpush2 : ∀ {t0 t1 t2 : alloc.vec.Vec U32} {a b : U32}, alloc.vec.Vec.push t0 a = ok t1 →
            alloc.vec.Vec.push t1 b = ok t2 → t2.val = t0.val ++ [a, b] := fun h1 h2 => by
          rw [push_val h2, push_val h1]; simp
        cases nd with
        | Const n1 us =>
          obtain ⟨r, hr, hs2⟩ := bind_eq_ok hs2
          cases r with
          | Err e1 =>
            cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
            exact (herr h).elim
          | Ok d =>
            obtain ⟨⟨y, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
            obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
            exact cont _ todo1 h rfl rfl rfl (.inr ⟨i, non_job_owner_ne hi, hlen, hset i hmut, _, hcell,
              .inr (fun n hn => by simp only [nodeConsts, List.mem_singleton] at hn; subst hn; exact ⟨d, hr⟩),
              by simp [nodeChildren]⟩)
        | App a b | Lam a b | Pi a b =>
          cases Result.ok_injective hs2
          obtain ⟨⟨y, back⟩, hmut, hs3⟩ := bind_eq_ok hs3
          obtain ⟨i, hi, hs3⟩ := bind_eq_ok hs3
          obtain ⟨t3, hp3, hs3⟩ := bind_eq_ok hs3
          obtain ⟨t4, hp4, hs3⟩ := bind_eq_ok hs3
          cases Result.ok_injective hs3; cases Result.ok_injective hs
          exact cont _ t4 h rfl rfl rfl (.inr ⟨i, checked_unowned_ne hi, hlen, hset i hmut, _, hcell,
            .inr (by simp [nodeConsts]), by rw [hpush2 hp3 hp4]; rfl⟩)
        | Let a b c =>
          obtain ⟨⟨y, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
          obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
          obtain ⟨t2, hp2, hs2⟩ := bind_eq_ok hs2
          obtain ⟨t3, hp3, hs2⟩ := bind_eq_ok hs2
          obtain ⟨t4, hp4, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
          exact cont _ t4 h rfl rfl rfl (.inr ⟨i, checked_unowned_ne hi, hlen, hset i hmut, _, hcell,
            .inr (by simp [nodeConsts]),
            by rw [push_val hp4, push_val hp3, push_val hp2]; simp [nodeChildren]⟩)
        | Proj n1 k a =>
          obtain ⟨r, hr, hs2⟩ := bind_eq_ok hs2
          cases r with
          | Err e1 =>
            cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
            exact (herr h).elim
          | Ok d =>
            obtain ⟨⟨y, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
            obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
            obtain ⟨t2, hp2, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
            exact cont _ t2 h rfl rfl rfl (.inr ⟨i, checked_unowned_ne hi, hlen, hset i hmut, _, hcell,
              .inr (fun n hn => by simp only [nodeConsts, List.mem_singleton] at hn; subst hn; exact ⟨d, hr⟩),
              by rw [push_val hp2]; simp [nodeChildren]⟩)
        | Nat k =>
          obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
          obtain ⟨r, -, hs2⟩ := bind_eq_ok hs2
          cases r with
          | Err e1 =>
            cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
            exact (herr h).elim
          | Ok _ =>
            obtain ⟨⟨y, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
            obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
            exact cont _ todo1 h rfl rfl rfl (.inr ⟨i, non_job_owner_ne hi, hlen, hset i hmut, _, hcell,
              .inr (by simp [nodeConsts]), by simp [nodeChildren]⟩)
        | Str k =>
          obtain ⟨⟨r, self1⟩, hsl, hs2⟩ := bind_eq_ok hs2
          obtain ⟨b, rfl⟩ := string_literal_support_package hsl
          cases r with
          | Err e1 =>
            cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
            exact (herr h).elim
          | Ok _ =>
            obtain ⟨⟨y, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
            obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
            exact cont _ todo1 h rfl rfl rfl (.inr ⟨i, non_job_owner_ne hi, hlen, hset i hmut, _, hcell,
              .inr (by simp [nodeConsts]), by simp [nodeChildren]⟩)
        | Bound k | Free k | «Sort» k =>
          cases Result.ok_injective hs2; cases Result.ok_injective hs3; cases Result.ok_injective hs
          exact cont self todo1 h rfl rfl rfl (.inl ⟨rfl, rfl, .inr (noConst_leaf hcell rfl rfl)⟩)
    | true =>
      simp only [↓reduceIte] at hs
      split at hs
      · rename_i heq
        cases Result.ok_injective hs
        exact cont self todo1 h rfl rfl rfl (.inl ⟨rfl, rfl, .inl (hmk (heq ▸ hid))⟩)
      · obtain ⟨s1, hs1, hj0⟩ := bind_eq_ok hs
        simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at hs1
        cases Result.ok_injective hs1
        obtain ⟨nd, hnd, hj1⟩ := bind_eq_ok hj0
        have hcell := arena_index_cell hwf hnd
        rw [U32.cast_Usize_val_eq] at hcell
        obtain ⟨s2, hs2, hj2⟩ := bind_eq_ok hj1
        -- the final answer from the shape of the node step
        have fin_inl : ∀ x todo', sv = .inl (x, todo') → loop todo' x owner_id true = ok out := by
          intro x todo' he; subst he; exact h
        have fin_job : ∀ x todo', sv = .inr (.inl (x, todo', owner_id, true)) →
            loop todo' x owner_id true = ok out := by
          intro x todo' he; subst he; exact h
        have fin_err : ∀ t, sv = .inr (.inr t) → (∃ e1, t.1 = .Err e1) → False := by
          intro t he ht; subst he
          obtain ⟨e1, he1⟩ := ht
          have := (Result.ok_injective h)
          subst this
          rw [he1] at hok; cases hok
        have route_edge : ∀ dg todo', s2 = .inr (.inl (dg, todo')) →
            sv = .inl ({ self with dep_graph := dg }, todo') := by
          intro dg todo' he; subst he
          obtain ⟨r3, hr3, hk3⟩ := bind_eq_ok hj2
          have e3 := Result.ok_injective hr3; subst e3
          obtain ⟨r4, hr4, hk4⟩ := bind_eq_ok hk3
          have e4 := Result.ok_injective hr4; subst e4
          exact (Result.ok_injective hk4).symm
        have route_set : ∀ x todo', s2 = .inr (.inr (.inl (x, todo'))) →
            sv = .inr (.inl (x, todo', owner_id, true)) := by
          intro x todo' he; subst he
          obtain ⟨r3, hr3, hk3⟩ := bind_eq_ok hj2
          have e3 := Result.ok_injective hr3; subst e3
          obtain ⟨r4, hr4, hk4⟩ := bind_eq_ok hk3
          have e4 := Result.ok_injective hr4; subst e4
          exact (Result.ok_injective hk4).symm
        have route_err : ∀ t, s2 = .inr (.inr (.inr t)) → sv = .inr (.inr t) := by
          intro t he; subst he
          obtain ⟨r3, hr3, hk3⟩ := bind_eq_ok hj2
          have e3 := Result.ok_injective hr3; subst e3
          obtain ⟨r4, hr4, hk4⟩ := bind_eq_ok hk3
          have e4 := Result.ok_injective hr4; subst e4
          exact (Result.ok_injective hk4).symm
        have hlt_ne : ∀ {i : U32}, prev < i → prev ≠ core.num.U32.MAX := fun {i} hp he => by
          subst he
          have h1 : i.val < 2 ^ 32 := by have := i.hmax; simpa using this
          have h2 : (core.num.U32.MAX).val = 2 ^ 32 - 1 := rfl
          have h3 : (core.num.U32.MAX).val < i.val := hp
          omega
        have hpush2 : ∀ {t0 t1 t2 : alloc.vec.Vec U32} {a b : U32}, alloc.vec.Vec.push t0 a = ok t1 →
            alloc.vec.Vec.push t1 b = ok t2 → t2.val = t0.val ++ [a, b] := fun h1 h2 => by
          rw [push_val h2, push_val h1]; simp
        cases nd with
        | App a b | Lam a b | Pi a b =>
          have e2 := Result.ok_injective hs2
          subst e2
          obtain ⟨r3, hr3, hk3⟩ := bind_eq_ok hj2
          generalize hcu0 : parse.CHECKED_UNOWNED = cu at hr3
          change (do let i ← cu; if prev < i then _ else _) = ok r3 at hr3
          obtain ⟨i, hi, hr3⟩ := bind_eq_ok hr3
          split at hr3
          · rename_i hlt
            obtain ⟨dg, hre, hr3⟩ := bind_eq_ok hr3
            have e3 := Result.ok_injective hr3; subst e3
            obtain ⟨r4, hr4, hk4⟩ := bind_eq_ok hk3
            have e4 := Result.ok_injective hr4; subst e4
            have hsv := (Result.ok_injective hk4).symm
            exact cont _ todo1 (fin_inl _ _ hsv) rfl rfl rfl
              (.inl ⟨record_edge_owner hre, rfl, .inl (hmk (hlt_ne hlt))⟩)
          · obtain ⟨⟨y, back⟩, hmut, hr3⟩ := bind_eq_ok hr3
            obtain ⟨t3, hp3, hr3⟩ := bind_eq_ok hr3
            obtain ⟨t4, hp4, hr3⟩ := bind_eq_ok hr3
            have e3 := Result.ok_injective hr3; subst e3
            obtain ⟨r4, hr4, hk4⟩ := bind_eq_ok hk3
            have e4 := Result.ok_injective hr4; subst e4
            have hsv := (Result.ok_injective hk4).symm
            exact cont _ t4 (fin_job _ _ hsv) rfl rfl rfl (.inr ⟨owner_id, hid, hlen, hset owner_id hmut, _, hcell,
              .inr (by simp [nodeConsts]), by rw [hpush2 hp3 hp4]; rfl⟩)
        | Const n1 us =>
          obtain ⟨s5, hs5, hc2⟩ := bind_eq_ok hs2
          cases s5 with
          | inl p =>
            obtain ⟨v, todo2⟩ := p
            have hown : todo2 = todo1 ∧ ((v = self.dep_graph.owner ∧ prev ≠ core.num.U32.MAX) ∨
                ∃ i, i ≠ core.num.U32.MAX ∧ v.val = self.dep_graph.owner.val.set e.val i ∧ Declared self n1) := by
              split at hs5
              · obtain ⟨r, hr, hs5⟩ := bind_eq_ok hs5
                cases r with
                | Err _ => cases Result.ok_injective hs5
                | Ok d =>
                  obtain ⟨⟨y, back⟩, hmut, hs5⟩ := bind_eq_ok hs5
                  obtain ⟨i, hi, hs5⟩ := bind_eq_ok hs5
                  cases Result.ok_injective hs5
                  exact ⟨rfl, .inr ⟨i, non_job_owner_ne hi, hset i hmut, d, hr⟩⟩
              · rename_i hpm
                cases Result.ok_injective hs5
                exact ⟨rfl, .inl ⟨rfl, hpm⟩⟩
            obtain ⟨htd2, hv⟩ := hown
            subst htd2
            obtain ⟨_, -, hc2⟩ := bind_eq_ok hc2
            obtain ⟨o1, -, hc2⟩ := bind_eq_ok hc2
            have hfin : ∀ dg : parse.DepGraph, dg.owner = v →
                s2 = .inr (.inr (.inl ({ self with dep_graph := dg }, todo2))) → DepWalkPost self out.2.1 G := by
              intro dg hdg hs2'
              have hl := fin_job _ _ (route_set _ _ hs2')
              rcases hv with ⟨rfl, hpm⟩ | ⟨i, hi, hvs, hdcl⟩
              · exact cont _ todo2 hl rfl rfl rfl (.inl ⟨hdg, rfl, .inl (hmk hpm)⟩)
              · exact cont _ todo2 hl rfl rfl rfl (.inr ⟨i, hi, hlen, by rw [hdg, hvs], _, hcell,
                  .inr (fun n hn => by simp only [nodeConsts, List.mem_singleton] at hn; subst hn; exact hdcl),
                  by simp [nodeChildren]⟩)
            cases o1 with
            | none => exact hfin _ rfl (Result.ok_injective hc2).symm
            | some dep =>
              obtain ⟨dg, hre, hc2⟩ := bind_eq_ok hc2
              exact hfin dg (record_edge_owner hre) (Result.ok_injective hc2).symm
          | inr t =>
            have hte : ∃ e1, t.1 = .Err e1 := by
              split at hs5
              · obtain ⟨r, -, hs5⟩ := bind_eq_ok hs5
                cases r with
                | Err e1 => cases Result.ok_injective hs5; exact ⟨e1, rfl⟩
                | Ok _ =>
                  obtain ⟨_, -, hs5⟩ := bind_eq_ok hs5
                  obtain ⟨_, -, hs5⟩ := bind_eq_ok hs5
                  cases Result.ok_injective hs5
              · cases Result.ok_injective hs5
            exact (fin_err t (route_err t (Result.ok_injective hc2).symm) hte).elim
        | Let a b c =>
          generalize hcu0 : parse.CHECKED_UNOWNED = cu at hs2
          change (do let i ← cu; if prev < i then _ else _) = ok s2 at hs2
          obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
          split at hs2
          · rename_i hlt
            obtain ⟨dg, hre, hs2⟩ := bind_eq_ok hs2
            exact cont _ todo1 (fin_inl _ _ (route_edge _ _ (Result.ok_injective hs2).symm)) rfl rfl rfl
              (.inl ⟨record_edge_owner hre, rfl, .inl (hmk (hlt_ne hlt))⟩)
          · obtain ⟨⟨y, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
            obtain ⟨t2, hp2, hs2⟩ := bind_eq_ok hs2
            obtain ⟨t3, hp3, hs2⟩ := bind_eq_ok hs2
            obtain ⟨t4, hp4, hs2⟩ := bind_eq_ok hs2
            exact cont _ t4 (fin_job _ _ (route_set _ _ (Result.ok_injective hs2).symm)) rfl rfl rfl
              (.inr ⟨owner_id, hid, hlen, hset owner_id hmut, _, hcell, .inr (by simp [nodeConsts]),
                by rw [push_val hp4, push_val hp3, push_val hp2]; simp [nodeChildren]⟩)
        | Proj n1 k a =>
          generalize hcu0 : parse.CHECKED_UNOWNED = cu at hs2
          change (do let i ← cu; if prev < i then _ else _) = ok s2 at hs2
          obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
          split at hs2
          · rename_i hlt
            obtain ⟨dg, hre, hs2⟩ := bind_eq_ok hs2
            exact cont _ todo1 (fin_inl _ _ (route_edge _ _ (Result.ok_injective hs2).symm)) rfl rfl rfl
              (.inl ⟨record_edge_owner hre, rfl, .inl (hmk (hlt_ne hlt))⟩)
          · obtain ⟨s5, hs5, hc2⟩ := bind_eq_ok hs2
            cases s5 with
            | inl todo2 =>
              have hd : todo2 = todo1 ∧ (Marked self.dep_graph.owner e ∨ Declared self n1) := by
                split at hs5
                · obtain ⟨r, hr, hs5⟩ := bind_eq_ok hs5
                  cases r with
                  | Err _ => cases Result.ok_injective hs5
                  | Ok d => cases Result.ok_injective hs5; exact ⟨rfl, .inr ⟨d, hr⟩⟩
                · rename_i hpm
                  cases Result.ok_injective hs5; exact ⟨rfl, .inl (hmk hpm)⟩
              obtain ⟨htd2, hdc⟩ := hd
              subst htd2
              obtain ⟨⟨y, back⟩, hmut, hc2⟩ := bind_eq_ok hc2
              obtain ⟨_, -, hc2⟩ := bind_eq_ok hc2
              obtain ⟨o1, -, hc2⟩ := bind_eq_ok hc2
              obtain ⟨dg, hdg, hc2⟩ := bind_eq_ok hc2
              obtain ⟨t3, hp3, hc2⟩ := bind_eq_ok hc2
              have hown : dg.owner = back owner_id := by
                cases o1 with
                | none => cases Result.ok_injective hdg; rfl
                | some _ => exact record_edge_owner hdg
              exact cont _ t3 (fin_job _ _ (route_set _ _ (Result.ok_injective hc2).symm)) rfl rfl rfl
                (.inr ⟨owner_id, hid, hlen, by rw [hown, hset owner_id hmut], _, hcell,
                  (hdc.imp id fun hd n hn => by simp only [nodeConsts, List.mem_singleton] at hn; subst hn; exact hd),
                  by rw [push_val hp3]; simp [nodeChildren]⟩)
            | inr t =>
              have hte : ∃ e1, t.1 = .Err e1 := by
                split at hs5
                · obtain ⟨r, -, hs5⟩ := bind_eq_ok hs5
                  cases r with
                  | Err e1 => cases Result.ok_injective hs5; exact ⟨e1, rfl⟩
                  | Ok _ => cases Result.ok_injective hs5
                · cases Result.ok_injective hs5
              exact (fin_err t (route_err t (Result.ok_injective hc2).symm) hte).elim
        | Nat k =>
          change (if prev = core.num.U32.MAX then _ else _) = ok s2 at hs2
          split at hs2
          · obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
            obtain ⟨r, -, hs2⟩ := bind_eq_ok hs2
            cases r with
            | Err e1 =>
              exact (fin_err _ (route_err _ (Result.ok_injective hs2).symm) ⟨e1, rfl⟩).elim
            | Ok _ =>
              obtain ⟨⟨y, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
              obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
              exact cont _ todo1 (fin_job _ _ (route_set _ _ (Result.ok_injective hs2).symm)) rfl rfl rfl
                (.inr ⟨i, non_job_owner_ne hi, hlen, hset i hmut, _, hcell, .inr (by simp [nodeConsts]),
                  by simp [nodeChildren]⟩)
          · rename_i hpm
            exact cont self todo1 (fin_job _ _ (route_set _ _ (Result.ok_injective hs2).symm)) rfl rfl rfl
              (.inl ⟨rfl, rfl, .inl (hmk hpm)⟩)
        | Str k =>
          change (if prev = core.num.U32.MAX then _ else _) = ok s2 at hs2
          split at hs2
          · obtain ⟨⟨r, self1⟩, hsl, hs2⟩ := bind_eq_ok hs2
            obtain ⟨b, rfl⟩ := string_literal_support_package hsl
            cases r with
            | Err e1 =>
              exact (fin_err _ (route_err _ (Result.ok_injective hs2).symm) ⟨e1, rfl⟩).elim
            | Ok _ =>
              obtain ⟨⟨y, back⟩, hmut, hs2⟩ := bind_eq_ok hs2
              obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
              exact cont _ todo1 (fin_job _ _ (route_set _ _ (Result.ok_injective hs2).symm)) rfl rfl rfl
                (.inr ⟨i, non_job_owner_ne hi, hlen, hset i hmut, _, hcell, .inr (by simp [nodeConsts]),
                  by simp [nodeChildren]⟩)
          · rename_i hpm
            exact cont self todo1 (fin_job _ _ (route_set _ _ (Result.ok_injective hs2).symm)) rfl rfl rfl
              (.inl ⟨rfl, rfl, .inl (hmk hpm)⟩)
        | Bound k | Free k | «Sort» k =>
          exact cont self todo1 (fin_job _ _ (route_set _ _ (Result.ok_injective hs2).symm)) rfl rfl rfl
            (.inl ⟨rfl, rfl, .inr (noConst_leaf hcell rfl rfl)⟩)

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
    LocalClosed inp nodes owner todo' := fun u x hm hx =>
  ⟨(h u x hm hx).1, fun c hc => ((h u x hm hx).2 c hc).imp id (Or.imp (hs c) id)⟩

#print axioms marked_resize


/-- `check_dependencies_for` (`parse.rs:1652-1675`): when it succeeds, every constant named at or below
its root is declared, and the checked nodes stay closed. -/
theorem dep_for_ok {self self' : parse.Input} {root owner_id : U32}
    (hid : owner_id ≠ core.num.U32.MAX) (hwf : InMemoryArenaWF self.t.scope.nodes)
    (hlc : LocalClosed self (arenaCell self.t.scope.nodes) self.dep_graph.owner [])
    (h : parse.Input.check_dependencies_for self root owner_id = ok (.Ok (), self')) :
    self'.t = self.t ∧ self'.env = self.env ∧ self'.views = self.views ∧
      LocalClosed self' (arenaCell self.t.scope.nodes) self'.dep_graph.owner [] ∧
      ∀ n, ConstReach (arenaCell self.t.scope.nodes) root n → Declared self n := by
  unfold parse.Input.check_dependencies_for at h
  obtain ⟨sc, hsc, h⟩ := bind_eq_ok h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at hsc
  cases Result.ok_injective hsc
  obtain ⟨nn, -, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  have hmv : ∀ u, Marked v u ↔ Marked self.dep_graph.owner u := by
    split at hv
    · rename_i hlt
      have hle : self.dep_graph.owner.val.length ≤ nn.val := by
        have h1 : (alloc.vec.Vec.len self.dep_graph.owner).val < nn.val := hlt
        exact Nat.le_of_lt (by simpa [alloc.vec.Vec.len] using h1)
      exact marked_resize hle hv
    · cases Result.ok_injective hv; exact fun _ => Iff.rfl
  have hlcv : ∀ (inp : parse.Input), inp.views = self.views → inp.env = self.env →
      ∀ (w : alloc.vec.Vec U32), (∀ u, Marked w u ↔ Marked v u) →
      LocalClosed inp (arenaCell self.t.scope.nodes) w [] := by
    intro inp hvw hen w hw u x hm hx
    obtain ⟨h1, h2⟩ := hlc u x ((hmv u).mp ((hw u).mp hm)) hx
    refine ⟨fun n hn => (declared_congr hvw hen).mpr (h1 n hn), fun c hc => ?_⟩
    rcases h2 c hc with hc | hc | hc
    · exact .inl ((hw c).mpr ((hmv c).mpr hc))
    · cases hc
    · exact .inr (.inr hc)
  generalize hnj0 : parse.NON_JOB_OWNER = nj0 at h
  obtain ⟨nj, hnj, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  simp only [lift] at hi2
  cases Result.ok_injective hi2
  obtain ⟨rp, hrp, h⟩ := bind_eq_ok h
  have hrp' := owner_index hrp
  rw [U32.cast_Usize_val_eq] at hrp'
  have hroot : rp ≠ core.num.U32.MAX → ∀ n, ConstReach (arenaCell self.t.scope.nodes) root n → Declared self n :=
    fun hne n hr => LocalClosed.reach (hlcv self rfl rfl v (fun _ => Iff.rfl)) hr ⟨rp, hrp', hne⟩
  obtain ⟨s1, hs1, hk⟩ := bind_eq_ok h
  have fast : ∀ (x : parse.Input), s1 = .inr (.Ok (), x) → x.t = self.t → x.env = self.env →
      x.views = self.views → (∀ u, Marked x.dep_graph.owner u ↔ Marked v u) → rp ≠ core.num.U32.MAX →
      self'.t = self.t ∧ self'.env = self.env ∧ self'.views = self.views ∧
        LocalClosed self' (arenaCell self.t.scope.nodes) self'.dep_graph.owner [] ∧
        ∀ n, ConstReach (arenaCell self.t.scope.nodes) root n → Declared self n := by
    intro x he ht hen hvw hm hne
    subst he
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hk)
    exact ⟨ht, hen, hvw, hlcv x hvw hen _ hm, hroot hne⟩
  have slow : s1 = .inl () →
      self'.t = self.t ∧ self'.env = self.env ∧ self'.views = self.views ∧
        LocalClosed self' (arenaCell self.t.scope.nodes) self'.dep_graph.owner [] ∧
        ∀ n, ConstReach (arenaCell self.t.scope.nodes) root n → Declared self n := by
    intro he
    subst he
    obtain ⟨⟨tk, v1⟩, -, hk⟩ := bind_eq_ok hk
    obtain ⟨todo1, htc, hk⟩ := bind_eq_ok hk
    have htc' : todo1.val = [] := by unfold alloc.vec.Vec.clear at htc; cases Result.ok_injective htc; rfl
    obtain ⟨todo2, htp, hk⟩ := bind_eq_ok hk
    have htp' : todo2.val = [root] := by rw [push_val htp, htc']; rfl
    obtain ⟨⟨result, self1, todo3⟩, hl, hk⟩ := bind_eq_ok hk
    obtain ⟨hres, rfl⟩ := Prod.mk.inj (Result.ok_injective hk)
    unfold parse.Input.check_dependencies_for_loop at hl
    obtain ⟨h1, h2, h3, h4, h5⟩ := dep_for_loop_ok owner_id _ hid todo2 _ _ hl hres hwf [root]
      ((hlcv { self with dep_graph := { self.dep_graph with owner := v }, dep_todo := v1 } rfl rfl v
        (fun _ => Iff.rfl)).mono_todo (fun c hc => by cases hc))
      (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact .inr (.inl (by rw [htp']; simp)))
    refine ⟨h1, h2, h3, fun u x hm hx => ?_, fun n hr => ?_⟩
    · obtain ⟨c1, c2⟩ := h4 u x hm hx
      exact ⟨fun n hn => (declared_congr rfl rfl).mpr ((declared_congr h3 h2).mpr ((declared_congr h3 h2).mp (c1 n hn))), c2⟩
    · rcases h5 root (List.mem_singleton_self _) with hm | hm
      · exact (declared_congr h3 h2).mp (LocalClosed.reach h4 hr hm)
      · exact absurd hr (hm n)
  split at hs1
  · -- a job owner
    split at hs1
    · rename_i heq
      cases Result.ok_injective hs1
      exact fast _ rfl rfl rfl rfl (fun _ => Iff.rfl) (heq ▸ hid)
    · generalize hcu0 : parse.CHECKED_UNOWNED = cu at hs1
      change (do let i3 ← cu; if rp < i3 then _ else _) = ok s1 at hs1
      obtain ⟨i3, hi3, hs1⟩ := bind_eq_ok hs1
      split at hs1
      · rename_i hlt
        have hne : rp ≠ core.num.U32.MAX := fun he => by
          subst he
          have hb1 : i3.val < 2 ^ 32 := by have := i3.hmax; simpa using this
          have hb2 : (core.num.U32.MAX).val = 2 ^ 32 - 1 := rfl
          have hb3 : (core.num.U32.MAX).val < i3.val := hlt
          omega
        obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨nd, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨bc, -, hs1⟩ := bind_eq_ok hs1
        split at hs1
        · exact slow (Result.ok_injective hs1).symm
        · obtain ⟨dg, hre, hs1⟩ := bind_eq_ok hs1
          exact fast _ (Result.ok_injective hs1).symm rfl rfl rfl
            (fun u => by rw [record_edge_owner hre]) hne
      · exact slow (Result.ok_injective hs1).symm
  · -- the non-job owner
    split at hs1
    · rename_i hne
      cases Result.ok_injective hs1
      exact fast _ rfl rfl rfl rfl (fun _ => Iff.rfl) (by simpa using hne)
    · exact slow (Result.ok_injective hs1).symm

#print axioms dep_for_ok


/-! ### Without job recording -/

/-- A node the plain dependency walk has reached. -/
def MarkedB (deps : alloc.vec.Vec Bool) (u : U32) : Prop := deps.val[u.val]? = some true

/-- Every reached node is pending in the worklist, or names only declared constants and has all its
children reached. -/
def ClosedB (inp : parse.Input) (nodes : Nat → Option expr_ast.Node) (deps : alloc.vec.Vec Bool)
    (todo : List U32) : Prop :=
  ∀ u x, MarkedB deps u → nodes u.val = some x →
    u ∈ todo ∨ ((∀ n ∈ nodeConsts x, Declared inp n) ∧ ∀ c ∈ nodeChildren x, MarkedB deps c)

/-- With nothing pending, a reached node names only declared constants at and below it. -/
theorem ClosedB.reach {inp : parse.Input} {nodes : Nat → Option expr_ast.Node} {deps : alloc.vec.Vec Bool}
    (h : ClosedB inp nodes deps []) {u n : U32} (hr : ConstReach nodes u n) :
    MarkedB deps u → Declared inp n := by
  induction hr with
  | here hx hn =>
    intro hm
    rcases h _ _ hm hx with hm' | hm'
    · cases hm'
    · exact hm'.1 _ hn
  | child hx hc _ ih =>
    intro hm
    rcases h _ _ hm hx with hm' | hm'
    · cases hm'
    · exact ih (hm'.2 _ hc)

#print axioms ClosedB.reach

end Layered.Check
