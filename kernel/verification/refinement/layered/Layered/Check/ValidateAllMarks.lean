import Layered.Check.ValidateAllLits

/-!
# The Roots `validate_all` Marks (`inductive.rs:981-1000`)

The dependency walk marks the root it starts from, unless the root is a leaf with nothing to check, and never
unmarks a node. So once `validate_all` has walked the type of every name of the block and the right-hand side of
every rule, each of them is marked in the table in use.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A root the table in use marks, or a leaf with no constant, child or literal. -/
def RootMarked (a : parse.Input) (r : U32) : Prop :=
  DepMarked a r ∨ QuietLeaf (termCell a.t.scope) r

private theorem owner_index' {v : alloc.vec.Vec U32} {i : Usize} {x : U32}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i = Result.ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  cases hg : v.val[i.val]? with
  | none => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; exact absurd h (by simp)
  | some y => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; cases Result.ok_injective h; rfl

/-- The monotonic walk's loop (`parse.rs`) keeps every mark of the stream memo. -/
theorem dep_mono_loop_marks
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (todo : alloc.vec.Vec U32) (self : parse.Input)
    (h : parse.Input.check_dependencies_monotonic_loop_loop todo self = Result.ok out)
    (hok : out.1 = .Ok ()) (hwf : TermStoreWF self.t.scope) :
    ∀ u, MarkedS self.stream_memo u → MarkedS out.2.1.stream_memo u := by
  sorry

/-- `check_dependencies_monotonic` (`parse.rs`) keeps every mark of the stream memo and marks its root. -/
theorem dep_mono_marks {self self' : parse.Input} {root : U32}
    (hwf : TermStoreWF self.t.scope)
    (h : parse.Input.check_dependencies_monotonic self root = Result.ok (.Ok (), self')) :
    (∀ u, MarkedS self.stream_memo u → MarkedS self'.stream_memo u) ∧ MarkedS self'.stream_memo root := by
  sorry

/-- The plain walk (`parse.rs:1529-1545`, loop `:1577-1621`) keeps every mark and marks its root. -/
theorem plain_dep_marks {a b : parse.Input} {root : U32} (plain : a.recording_deps = false)
    (wf : TermStoreWF a.t.scope)
    (call : parse.Input.check_dependencies a root = Result.ok (.Ok (), b)) :
    (∀ u, MarkedB a.dependencies u → MarkedB b.dependencies u) ∧ MarkedB b.dependencies root := by
  unfold parse.Input.check_dependencies at call
  simp only [plain, Bool.false_eq_true, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨deps, cover, call⟩ := bind_eq_ok call
  obtain ⟨⟨old, marked⟩, mark, call⟩ := bind_eq_ok call
  obtain ⟨ht, -, -, -, -, markedAt, -⟩ := mark_dependency_ok mark
  have markEq (u) : MarkedB marked.dependencies u ↔ u = root ∨ MarkedB a.dependencies u := by
    rw [markedAt]
    simp only [MarkedB, memo_cover_flag cover]
  have atRoot := (markEq root).2 (.inl rfl)
  have keep : ∀ u, MarkedB a.dependencies u → MarkedB marked.dependencies u := fun u hu => (markEq u).2 (.inr hu)
  cases old with
  | true =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨keep, atRoot⟩
  | false =>
    obtain ⟨⟨_, v⟩, _, call⟩ := bind_eq_ok call
    obtain ⟨cleared, _, call⟩ := bind_eq_ok call
    obtain ⟨todo, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨r, visited, rest⟩, walk, call⟩ := bind_eq_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    have mono := depB_loop_induct (out := (.Ok (), visited, rest))
      (fun inp _ => ∀ u, MarkedB inp.dependencies u → MarkedB visited.dependencies u)
      (fun _ eq u hu => by subst eq; exact hu)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ marks _ _ _ ih u hu => ih u (marks.1 u hu)) todo _ walk rfl (ht ▸ wf)
    exact ⟨fun u hu => mono u (keep u hu), mono root atRoot⟩

/-- `check_dependencies` in either mode keeps every mark and leaves its root marked or a quiet leaf. -/
theorem dep_marks {a b : parse.Input} {root : U32} (wf : TermStoreWF a.t.scope) (hdc : DepClosed a)
    (call : parse.Input.check_dependencies a root = Result.ok (.Ok (), b)) :
    (∀ u, DepMarked a u → DepMarked b u) ∧ RootMarked b root := by
  sorry

theorem RootMarked.mono {a b : parse.Input} {r : U32} (h : RootMarked a r) (hm : ∀ u, DepMarked a u → DepMarked b u)
    (hx : TermArenasExtend a.t.scope b.t.scope) : RootMarked b r := by
  rcases h with h | ⟨x, hx', hc, hn, hs, hk⟩
  · exact .inl (hm r h)
  · exact .inr ⟨x, hx.cells _ _ hx', hc, hn, hs, hk⟩

/-- `validate_all`'s walk over a recursor's rules (`inductive.rs:988-992`): every rule right-hand side ends marked
or a quiet leaf, and every mark stays. -/
theorem validate_rules_marks {n0 : U32} {iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global}
    {n1 : U32} {decl : alloc.sync.Arc env.Decl} {i i1 i2 i3 : Usize} {rules : alloc.vec.Vec env.Rule} {b : Bool}
    {i4 i5 : U32} {v : alloc.vec.Vec U32} {i6 : U32} {b1 b2 : Bool} {o : Option (alloc.sync.Arc env.Identity)} :
    ∀ (iter : core.slice.iter.Iter env.Rule) (input : parse.Input) res,
      inductive.validate_all_loop0_loop0 iter input n0 iter1 n1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o =
        Result.ok res → ∀ inp', res = Sum.inl inp' → TermStoreWF input.t.scope → DepClosed input →
        DepClosed inp' ∧ inp'.t = input.t ∧ inp'.env = input.env ∧ inp'.views = input.views ∧
        (∀ u, DepMarked input u → DepMarked inp' u) ∧ ∀ r ∈ sliceRest iter, RootMarked inp' r.rhs := by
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
    exact ⟨hdc, rfl, rfl, rfl, fun _ hu => hu, by rw [hnil]; intro r hr; cases hr⟩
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
      obtain ⟨h1t, h1e, h1v, -, hdc1, -, -⟩ := dep_ok hwf hdc hcd
      obtain ⟨mono1, root1⟩ := dep_marks hwf hdc hcd
      obtain ⟨hdc', ht', he', hv', mono', hall⟩ := ih iter2 input1 res h2 inp' hres (by rw [h1t]; exact hwf) hdc1
      refine ⟨hdc', ht'.trans h1t, he'.trans h1e, hv'.trans h1v, fun u hu => mono' u (mono1 u hu),
        fun r hr => ?_⟩
      rw [hcons] at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact root1.mono mono' (by rw [ht']; exact TermArenasExtend.refl _)
      · exact hall r hr
/-- `inductive::validate_all`'s loop (`inductive.rs:981-1000`): the type of every name it revisits, and every rule
right-hand side of a recursor among them, ends marked or a quiet leaf. -/
theorem validate_all_loop_marks (hbv : BuiltinsValidateFrame) {rows : U32 → Option env.Decl} :
    ∀ (it : std.collections.hash.set.IntoIter U32 alloc.alloc.Global) (inp : parse.Input) res,
      inductive.validate_all_loop0 it inp = Result.ok res → res.1 = .Ok () →
      EnvRows inp.env rows → StoreOK inp.t.u.levels inp.t.scope → LevelArenaWF inp.t.u.levels → InstOK inp.t →
      DepClosed inp →
      (∀ u, DepMarked inp u → DepMarked res.2 u) ∧ TermArenasExtend inp.t.scope res.2.t.scope ∧
      ∀ n ∈ it.remaining, ∀ d, rows n = some d →
        RootMarked res.2 d.ty ∧
        ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
          RootMarked res.2 r.rhs := by
  sorry

/-- `inductive::validate_all` (`inductive.rs:981-1000`): the type of every name of `used`, and every rule right-hand
side of a recursor among them, ends marked or a quiet leaf, and every mark stays. -/
theorem validate_all_marks (hbv : BuiltinsValidateFrame) {inp inp' : parse.Input} {rows : U32 → Option env.Decl}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (h : inductive.validate_all inp used = Result.ok (.Ok (), inp')) (hrows : EnvRows inp.env rows)
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hdc : DepClosed inp) :
    (∀ u, DepMarked inp u → DepMarked inp' u) ∧ TermArenasExtend inp.t.scope inp'.t.scope ∧
      ∀ n, SetMem used n → ∀ d, rows n = some d → RootMarked inp' d.ty ∧
        ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
          RootMarked inp' r.rhs := by
  unfold inductive.validate_all
    std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter at h
  simp only [bind_ok] at h
  obtain ⟨mono, hx, hall⟩ := validate_all_loop_marks hbv _ _ _ h rfl hrows hok hlw hinst hdc
  exact ⟨mono, hx, fun n hn => hall n ((KernelModel.setOrder_perm used).mem_iff.mpr hn)⟩

end Layered.Check
