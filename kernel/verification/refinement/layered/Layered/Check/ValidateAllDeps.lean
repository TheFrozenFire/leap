import Layered.Check.NdjsonDeps
import Layered.Check.NameScoping

/-!
# Dependencies of the Validated Block (`inductive.rs:820-836`)

`validate_all` checks the dependencies of the type of every name it revisits, and of every rule
right-hand side of a recursor among them, against the environment the block ends with. A checked
term names only constants declared there.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- A constant a decoded term mentions is named at or below its root. -/
theorem constReach_of_constIn {nodes : Nat → Option expr_ast.Node} :
    ∀ {e : U32} {raw : RawTerm}, RawTermDenotes nodes e raw → ∀ {c : U32}, ConstIn c raw → ConstReach nodes e c := by
  intro e raw hr
  induction hr with
  | const h => intro c hc; obtain rfl : _ = c := hc; exact .here h (List.mem_singleton_self _)
  | app h _ _ ihf iha =>
    intro c hc
    rcases hc with hc | hc
    · exact .child h (by simp [nodeChildren]) (ihf hc)
    · exact .child h (by simp [nodeChildren]) (iha hc)
  | lam h _ _ iht ihb =>
    intro c hc
    rcases hc with hc | hc
    · exact .child h (by simp [nodeChildren]) (iht hc)
    · exact .child h (by simp [nodeChildren]) (ihb hc)
  | pi h _ _ iht ihb =>
    intro c hc
    rcases hc with hc | hc
    · exact .child h (by simp [nodeChildren]) (iht hc)
    · exact .child h (by simp [nodeChildren]) (ihb hc)
  | letE h _ _ _ iht ihv ihb =>
    intro c hc
    rcases hc with hc | hc | hc
    · exact .child h (by simp [nodeChildren]) (iht hc)
    · exact .child h (by simp [nodeChildren]) (ihv hc)
    · exact .child h (by simp [nodeChildren]) (ihb hc)
  | proj h _ ihs =>
    intro c hc
    rcases hc with hc | hc
    · subst hc; exact .here h (List.mem_singleton_self _)
    · exact .child h (by simp [nodeChildren]) (ihs hc)
  | _ => intro c hc; exact (hc : False).elim

/-- `validate_all`'s walk over a recursor's rules (`inductive.rs:828-832`): every rule right-hand side
names only declared constants, and the dependency table stays closed. -/
theorem validate_rules_deps {n0 : U32} {iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global}
    {n1 : U32} {decl : alloc.sync.Arc env.Decl} {i i1 i2 i3 : Usize} {rules : alloc.vec.Vec env.Rule} {b : Bool}
    {i4 i5 : U32} {v : alloc.vec.Vec U32} {i6 : U32} {b1 b2 : Bool} {o : Option (alloc.sync.Arc env.Identity)} :
    ∀ (iter : core.slice.iter.Iter env.Rule) (input : parse.Input) res,
      inductive.validate_all_loop0_loop0 iter input n0 iter1 n1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o =
        ok res → ∀ inp', res = Sum.inl inp' → InMemoryArenaWF input.t.scope.nodes → DepClosed input →
        DepClosed inp' ∧ inp'.t = input.t ∧ inp'.env = input.env ∧ inp'.views = input.views ∧
        inp'.recording_deps = input.recording_deps ∧
        ∀ r ∈ sliceRest iter, ∀ c, ConstReach (arenaCell input.t.scope.nodes) r.rhs c → Declared input c := by
  partial_induct inductive.validate_all_loop0_loop0
  intro loop ih iter input res h inp' hres hwf hdc
  obtain ⟨⟨o1, iter2⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o1 with
  | none =>
    cases Result.ok_injective h1
    cases hres
    have hnil : sliceRest iter = [] := List.head?_eq_none_iff.mp ho.symm
    exact ⟨hdc, rfl, rfl, rfl, rfl, by rw [hnil]; intro r hr; cases hr⟩
  | some rule =>
    simp only at h1
    have hcons : sliceRest iter = rule :: sliceRest iter2 := by
      rw [hrest]; exact (List.cons_head?_tail ho.symm).symm
    obtain ⟨⟨r, input1⟩, hcd, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    cases r with
    | Err _ =>
      cases Result.ok_injective h2
      cases hres
    | Ok u =>
      cases u
      obtain ⟨h1t, h1e, h1v, h1r, hdc1, hreach⟩ := dep_ok hwf hdc hcd
      obtain ⟨hdc', ht', he', hv', hr', hall⟩ := ih iter2 input1 res h2 inp' hres (by rw [h1t]; exact hwf) hdc1
      refine ⟨hdc', ht'.trans h1t, he'.trans h1e, hv'.trans h1v, hr'.trans h1r, fun r hr c hc => ?_⟩
      rw [hcons] at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hreach c hc
      · exact (declared_congr h1v h1e).mp (hall r hr c (by rw [h1t]; exact hc))

theorem rawTermDenotes_cell {nodes : Nat → Option expr_ast.Node} {e : U32} {r : RawTerm}
    (h : RawTermDenotes nodes e r) : ∃ x, nodes e.val = some x := by
  cases h <;> exact ⟨_, by assumption⟩

/-- The children of a decoded node decode. -/
theorem decode_child {nodes : Nat → Option expr_ast.Node} {c : U32} {rc : RawTerm} (h : RawTermDenotes nodes c rc)
    {x : expr_ast.Node} (hx : nodes c.val = some x) {d : U32} (hd : d ∈ nodeChildren x) :
    ∃ rd, RawTermDenotes nodes d rd := by
  have hr := raw_inv hx h
  cases x with
  | App a b | Lam a b | Pi a b =>
    obtain ⟨ra, rb, -, ha, hb⟩ := hr
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    exacts [⟨_, ha⟩, ⟨_, hb⟩]
  | Let a b c =>
    obtain ⟨ra, rb, rc', -, ha, hb, hc⟩ := hr
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    exacts [⟨_, ha⟩, ⟨_, hb⟩, ⟨_, hc⟩]
  | Proj n i a =>
    obtain ⟨ra, -, ha⟩ := hr
    simp only [nodeChildren, List.mem_singleton] at hd
    subst hd
    exact ⟨_, ha⟩
  | _ => simp [nodeChildren] at hd

/-- A constant named below a node of a smaller arena, in a larger one, is named below it in the smaller
one when the node decodes there. -/
theorem constReach_back {nb na : verified_arena.Arena expr_ast.Node} (hx : ArenaExtends nb na) :
    ∀ {c n : U32}, ConstReach (arenaCell na) c n → ∀ {rc : RawTerm}, RawTermDenotes (arenaCell nb) c rc →
      ConstReach (arenaCell nb) c n := by
  intro c n h
  induction h with
  | here hxa hn =>
    intro rc hr
    obtain ⟨y, hy⟩ := rawTermDenotes_cell hr
    have hy' := hx _ _ hy
    rw [hxa] at hy'
    cases hy'
    exact .here hy hn
  | child hxa hc _ ih =>
    intro rc hr
    obtain ⟨y, hy⟩ := rawTermDenotes_cell hr
    have hy' := hx _ _ hy
    rw [hxa] at hy'
    cases hy'
    obtain ⟨rd, hd⟩ := decode_child hr hy hc
    exact .child hy hc (ih hd)

/-- The dependency table in use stays closed when the node arena grows and every declared constant stays
declared. -/
theorem DepClosed.grow {a b : parse.Input} (h : DepClosed b) (hok : StoreOK b.t.u.levels b.t.scope)
    (hx : ArenaExtends b.t.scope.nodes a.t.scope.nodes) (hdecl : ∀ n, Declared b n → Declared a n)
    (hr : a.recording_deps = b.recording_deps) (ho : a.dep_graph.owner = b.dep_graph.owner)
    (hd : a.dependencies = b.dependencies) : DepClosed a := by
  unfold DepClosed at h ⊢
  rw [hr, ho, hd]
  cases hrb : b.recording_deps
  · simp only [hrb, Bool.false_eq_true, ↓reduceIte] at h ⊢
    refine ⟨fun u x hm hxa => ?_, fun u hm => ?_⟩
    · rcases h.2 u hm with hin | ⟨y, hy⟩
      · cases hin
      · have hy' := hx _ _ hy
        rw [hxa] at hy'
        cases hy'
        rcases h.1 u x hm hy with hin | ⟨h1, h2⟩
        · cases hin
        · exact .inr ⟨fun n hn => hdecl n (h1 n hn), h2⟩
    · rcases h.2 u hm with hin | ⟨y, hy⟩
      · cases hin
      · exact .inr ⟨y, hx _ _ hy⟩
  · simp only [hrb, ↓reduceIte] at h ⊢
    refine ⟨fun u x hm hxa => ?_, fun u hm => ?_⟩
    · obtain ⟨y, hy⟩ := h.2 u hm
      have hy' := hx _ _ hy
      rw [hxa] at hy'
      cases hy'
      obtain ⟨h1, h2⟩ := h.1 u x hm hy
      refine ⟨fun n hn => hdecl n (h1 n hn), fun c hc => ?_⟩
      rcases h2 c hc with hc' | hc' | hc'
      · exact .inl hc'
      · cases hc'
      · refine .inr (.inr fun n hrn => ?_)
        obtain ⟨ru, hru⟩ := hok.terms.decodes u (arenaCell_some_lt hok.terms.nodesWF hy)
        obtain ⟨rc, hrc⟩ := decode_child hru hy hc
        exact hc' n (constReach_back hx hrn hrc)
    · obtain ⟨y, hy⟩ := h.2 u hm
      exact ⟨y, hx _ _ hy⟩

#print axioms DepClosed.grow
#print axioms constReach_of_constIn
#print axioms validate_rules_deps

end Layered.Check
