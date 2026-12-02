import Layered.Check.CheckBlock

/-!
# Adding a Typed Inductive Block

`inductive::add_typed` (`inductive.rs:518-557`) reads a typed block into its inductive types and
constructors, computes the block header, orders the constructors and checks the block.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem map_next_vals {T F B : Type} {inst : core.ops.function.FnMut F T B} {g : T → B}
    (hg : ∀ (c : F) x, ∃ c', inst.call_mut c x = ok (g x, c'))
    {m m' : core.iter.adapters.map.Map (core.slice.iter.Iter T) F} {o : Option B}
    (h : core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
      (core.iter.traits.iterator.IteratorSliceIter T) inst m = ok (o, m')) :
    o = ((sliceRest m.iter).map g).head? ∧ (sliceRest m'.iter).map g = ((sliceRest m.iter).map g).tail := by
  unfold core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next at h
  simp only [StdModel.mapIterator, StdModel.mapNext] at h
  obtain ⟨⟨item, it1⟩, hit, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hit
  rcases hs : sliceRest m.iter with _ | ⟨x, xs⟩
  · rw [hs] at ho hrest; subst ho
    cases Result.ok_injective h
    simp [hrest]
  · rw [hs] at ho hrest; subst ho
    obtain ⟨⟨y, f1⟩, hy, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨c', hc'⟩ := hg m.f x
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hy.symm.trans hc'))
    simp [hrest]

theorem iterToList_map {T F B : Type} {inst : core.ops.function.FnMut F T B} {g : T → B}
    (hg : ∀ (c : F) x, ∃ c', inst.call_mut c x = ok (g x, c')) :
    ∀ (m : core.iter.adapters.map.Map (core.slice.iter.Iter T) F) (acc out : List B),
      alloc.vec.FromIteratorVec.iterToList
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (core.iter.traits.iterator.IteratorSliceIter T) inst) m acc = ok out →
      out = acc.reverse ++ (sliceRest m.iter).map g := by
  partial_induct alloc.vec.FromIteratorVec.iterToList
  intro rec ih m acc out h
  obtain ⟨⟨o, m'⟩, hn, h1⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := map_next_vals hg hn
  cases o with
  | none =>
    cases Result.ok_injective h1
    rcases hs : sliceRest m.iter with _ | ⟨x, xs⟩
    · simp
    · rw [hs] at ho; simp at ho
  | some y =>
    rw [ih m' (y :: acc) out h1, hrest]
    rcases hs : sliceRest m.iter with _ | ⟨x, xs⟩
    · rw [hs] at ho; simp at ho
    · rw [hs] at ho; simp at ho; subst ho; simp

/-- Collecting a mapped slice iterator lists the images of the rest of the slice. -/
theorem collect_map_slice {T F B : Type} {inst : core.ops.function.FnMut F T B} {g : T → B}
    (hg : ∀ (c : F) x, ∃ c', inst.call_mut c x = ok (g x, c'))
    {m : core.iter.adapters.map.Map (core.slice.iter.Iter T) F} {out : alloc.vec.Vec B}
    (h : core.iter.traits.iterator.Iterator.collect.default
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (core.iter.traits.iterator.IteratorSliceIter T) inst)
      (core.iter.traits.collect.FromIteratorVec B) m = ok out) :
    out.val = (sliceRest m.iter).map g := by
  unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
    alloc.vec.FromIteratorVec.from_iter at h
  simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at h
  obtain ⟨list, hl, h1⟩ := bind_eq_ok h
  have := iterToList_map hg _ _ _ hl
  split at h1
  · cases Result.ok_injective h1
    simpa [alloc.vec.Vec.from, alloc.vec.Vec.val] using this
  · simp at h1

/-- `inductive::block_header` (`inductive.rs:493-509`): the header of a non-empty block lists its
types' names, takes the first type's parameter count and universe parameters, and interns their levels,
which only changes the terms. -/
theorem block_header_ok {input input1 : parse.Input} {inds : Slice inductive.Ind} {header : inductive.BlockHeader}
    (h : inductive.block_header input inds = ok (.Ok header, input1)) :
    header.names.val = inds.val.map (·.d.name) ∧ ∃ i0, inds.val[0]? = some i0 ∧ header.np = i0.params ∧
      header.ps = i0.d.params ∧
      term.Terms.param_levels input.t (alloc.vec.Vec.deref header.ps) = ok (header.levels, input1.t) ∧
      input1 = { input with t := input1.t } := by
  unfold inductive.block_header at h
  obtain ⟨b, -, h1⟩ := bind_eq_ok h
  split at h1
  · obtain ⟨_, -, h2⟩ := bind_eq_ok h1
    cases (Prod.mk.inj (Result.ok_injective h2)).1
  obtain ⟨it, hit, h2⟩ := bind_eq_ok h1
  unfold core.slice.Slice.iter at hit
  cases Result.ok_injective hit
  obtain ⟨m, hm, h3⟩ := bind_eq_ok h2
  simp only [core.iter.traits.iterator.Iterator.map.default] at hm
  cases Result.ok_injective hm
  obtain ⟨names, hnames, h4⟩ := bind_eq_ok h3
  obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
  obtain ⟨ps, hps, h6⟩ := bind_eq_ok h5
  rw [vec_clone_ok (fun _ => rfl) i1.d.params] at hps
  obtain rfl := Result.ok_injective hps
  obtain ⟨⟨levels, t⟩, hpl, h7⟩ := bind_eq_ok h6
  try simp only [Aeneas.Std.uncurry_apply_pair] at h7
  have h8 := Result.ok_injective h7
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h8
  obtain ⟨rfl, rfl⟩ := h8
  refine ⟨?_, i1, by simpa using slice_index_usize_eq hi1, rfl, rfl, hpl, rfl⟩
  have := collect_map_slice (g := fun i : inductive.Ind => i.d.name) (fun _ x => ⟨(), rfl⟩) hnames
  simpa [sliceRest] using this

#print axioms block_header_ok

/-- `inductive::add_typed`'s constructor loop (`inductive.rs:538-550`) stops early only on an error. -/
theorem add_typed_ctors_err (input : parse.Input) (i : U32) (names : alloc.vec.Vec U32)
    (inds : alloc.vec.Vec inductive.Ind) (iter1 : alloc.vec.into_iter.IntoIter declaration.Inductive) (i1 : U32)
    (b : Bool) (nm : U32) :
    ∀ iter (ctors : alloc.vec.Vec inductive.Ctor) r,
      inductive.add_typed_loop0_loop0 iter input i names inds ctors iter1 i1 b nm = ok (.inr r) → ∃ e, r = .Err e := by
  partial_induct inductive.add_typed_loop0_loop0
  intro loop ih iter ctors r h
  unwind h
  all_goals first
    | (have h' := Result.ok_injective h; simp only [Sum.inr.injEq] at h'; subst h'; exact ⟨_, rfl⟩)
    | (cases Result.ok_injective h)
    | exact ih _ _ _ h

/-- `inductive::add_typed` loop (`inductive.rs:525-557`): every type of the block becomes an inductive type
with the block's parameter count, and the block is checked over the header the types give. -/
theorem add_typed_loop_ok (input : parse.Input) (i : U32) (names : alloc.vec.Vec U32) :
    ∀ iter (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) out,
      inductive.add_typed_loop0 iter input i names inds ctors = ok (.Ok (), out) →
      (∀ ind ∈ inds.val, ind.params.val = i.val) →
      ∃ (inds' : alloc.vec.Vec inductive.Ind) (ctors0 ctorsO : alloc.vec.Vec inductive.Ctor)
        (header : inductive.BlockHeader) (input1 : parse.Input),
        (∀ ind ∈ inds'.val, ind.params.val = i.val) ∧
        inductive.block_header input (alloc.vec.Vec.deref inds') = ok (.Ok header, input1) ∧
        inductive.ordered_ctors (alloc.vec.Vec.deref inds') ctors0 = ok (.Ok ctorsO) ∧
        inductive.check_block input1 inds' ctorsO header .Generated = ok (.Ok (), out) := by
  partial_induct inductive.add_typed_loop0
  intro loop ih iter inds ctors out h hpar
  obtain ⟨⟨o, iter1⟩, -, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    simp only at h1
    obtain ⟨⟨r, input1⟩, hbh, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h2)).1
    | Ok header =>
    simp only at h2
    obtain ⟨r1, hoc, h3⟩ := bind_eq_ok h2
    cases r1 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h3)).1
    | Ok ctorsO => exact ⟨inds, ctors, ctorsO, header, input1, hpar, hbh, hoc, h3⟩
  | some i1 =>
    simp only at h1
    obtain ⟨_, -, h2⟩ := bind_eq_ok h1
    obtain ⟨_, -, h3⟩ := bind_eq_ok h2
    obtain ⟨_, -, h4⟩ := bind_eq_ok h3
    obtain ⟨r, -, h5⟩ := bind_eq_ok h4
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h5)).1
    | Ok val =>
    simp only at h5
    obtain ⟨i3, hi3, h6⟩ := bind_eq_ok h5
    obtain ⟨_, -, h7⟩ := bind_eq_ok h6
    obtain ⟨_, -, h8⟩ := bind_eq_ok h7
    obtain ⟨inds1, hpush, h9⟩ := bind_eq_ok h8
    obtain ⟨_, -, h10⟩ := bind_eq_ok h9
    obtain ⟨_, -, h11⟩ := bind_eq_ok h10
    obtain ⟨s1, hs1, h12⟩ := bind_eq_ok h11
    cases s1 with
    | inr r1 =>
      obtain ⟨e, rfl⟩ := add_typed_ctors_err _ _ _ _ _ _ _ _ _ _ _ hs1
      cases (Prod.mk.inj (Result.ok_injective h12)).1
    | inl v1 =>
    refine ih iter1 inds1 v1 out h12 fun ind hind => ?_
    rw [Layered.Nbe.vec_push hpush] at hind
    rcases List.mem_append.mp hind with hind | hind
    · exact hpar ind hind
    · simp only [List.mem_singleton] at hind
      subst hind
      simp only [lift] at hi3
      cases Result.ok_injective hi3
      exact cast_usize_val i

/-- `inductive::add_typed` (`inductive.rs:518-557`): the typed block is checked as a block of generated
recursors over the header of its types, on the input with the header's universe levels interned. -/
theorem add_typed_ok {input out : parse.Input} {block : declaration.InductiveBlock}
    (h : inductive.add_typed input block = ok (.Ok (), out)) :
    ∃ (inds : alloc.vec.Vec inductive.Ind) (ctors0 ctorsO : alloc.vec.Vec inductive.Ctor)
      (header : inductive.BlockHeader) (input1 : parse.Input),
      (∀ ind ∈ inds.val, ind.params.val = block.params.val) ∧
      inductive.block_header input (alloc.vec.Vec.deref inds) = ok (.Ok header, input1) ∧
      inductive.ordered_ctors (alloc.vec.Vec.deref inds) ctors0 = ok (.Ok ctorsO) ∧
      inductive.check_block input1 inds ctorsO header .Generated = ok (.Ok (), out) := by
  unfold inductive.add_typed at h
  iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
  exact add_typed_loop_ok _ _ _ _ _ _ _ h (fun _ h => by simp [alloc.vec.Vec.new] at h)

#print axioms add_typed_ok

/-- The world of an engine over grown terms extends the world of the same engine over the terms before. -/
theorem terms_grow_world (hF : NativeAuthorizedFrame) {rows : U32 → Option env.Decl} {t t' : term.Terms}
    {ev : env.Environment} (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels)
    (hE : EnvOK t ev synthetic.Context.LIVE rows) (hE' : EnvOK t' ev synthetic.Context.LIVE rows)
    (hxN : ArenaExtends t.scope.nodes t'.scope.nodes) (hxL : ArenaExtends t.u.levels t'.u.levels)
    {en : nbe.Engine} (ht : en.t = t') (hev : en.env = ev) (hctx : en.context = synthetic.Context.LIVE) :
    WorldExtends (engineWorld { en with t := t }) (engineWorld en) :=
  engineWorld_extends_grow (by rw [ht]; exact hxN) (by rw [ht]; exact hxL) (by rw [hev]; exact hE.table)
    (by rw [hev]; exact hE'.table) (fun _ _ h => h) (by rw [hev]; exact hE.namesWF) (by rw [hev]; exact hE'.namesWF)
    (ArenaExtends.refl _) rfl
    (fun n ha => by
      change native.authorized t en.env en.context n = ok true at ha
      rw [ht, hev, hctx]
      rw [hev, hctx] at ha
      rw [hF t t' ev synthetic.Context.LIVE rows n hok hlw hE hxN hxL]
      exact ha)

theorem StoreInvAt.terms_grow (hF : NativeAuthorizedFrame) {rows : U32 → Option env.Decl} {t t' : term.Terms}
    {ev : env.Environment} {kn : nbe.Known} {s : nbe.Store} (hok : StoreOK t.u.levels t.scope)
    (hlw : LevelArenaWF t.u.levels) (hE : EnvOK t ev synthetic.Context.LIVE rows)
    (hE' : EnvOK t' ev synthetic.Context.LIVE rows) (hxN : ArenaExtends t.scope.nodes t'.scope.nodes)
    (hxL : ArenaExtends t.u.levels t'.u.levels) (h : StoreInvAt t ev kn s) : StoreInvAt t' ev kn s := by
  intro en ht hev hctx hkn
  obtain ⟨G, hG⟩ := h { en with t := t } rfl hev hctx hkn
  exact ⟨G, hG.mono_world (terms_grow_world hF hok hlw hE hE' hxN hxL ht hev hctx)⟩

theorem PinD2At.terms_grow (hF : NativeAuthorizedFrame) {rows : U32 → Option env.Decl} {t t' : term.Terms}
    {ev : env.Environment} {kn : nbe.Known} (hok : StoreOK t.u.levels t.scope)
    (hlw : LevelArenaWF t.u.levels) (hE : EnvOK t ev synthetic.Context.LIVE rows)
    (hE' : EnvOK t' ev synthetic.Context.LIVE rows) (hxN : ArenaExtends t.scope.nodes t'.scope.nodes)
    (hxL : ArenaExtends t.u.levels t'.u.levels) (h : PinD2At t ev kn) : PinD2At t' ev kn := by
  intro en ht hev hctx hkn
  exact PinD2StringFallback.mono_world (terms_grow_world hF hok hlw hE hE' hxN hxL ht hev hctx)
    (h { en with t := t } rfl hev hctx hkn)
    (string_rows_worlds (en := { en with t := t }) (en' := en) (by rw [hev]; exact hE.table)
      (by rw [hev]; exact hE'.table) (fun _ _ _ hd hn => by rw [hd] at hn; cases hn))

/-- `inductive::add_typed` (`inductive.rs:518-557`) on an input satisfying the invariants: the block is
`check_block`'s run on the input with the header's universe levels interned, which satisfies every
invariant `check_block_generated_ok` reads, with the header's names the types' names. -/
theorem add_typed_block_ok (hF : NativeAuthorizedFrame) {rows : U32 → Option env.Decl}
    {input out : parse.Input} {block : declaration.InductiveBlock} {kn : nbe.Known}
    (hokI : StoreOK input.t.u.levels input.t.scope) (hlwI : LevelArenaWF input.t.u.levels)
    (hinstI : InstOK input.t) (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new input.env synthetic.Context.LIVE = ok kn)
    (hstI : StoreInvAt input.t input.env kn input.checks) (hntI : NameTablesOK input.env)
    (hpinA : PinD2At input.t input.env kn)
    (h : inductive.add_typed input block = ok (.Ok (), out)) :
    ∃ (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
      (header : inductive.BlockHeader) (input1 : parse.Input),
      inductive.check_block input1 inds ctors header .Generated = ok (.Ok (), out) ∧
      header.names.val = inds.val.map (·.d.name) ∧ header.np.val < 2 ^ 32 ∧
      input1 = { input with t := input1.t } ∧
      ArenaExtends input.t.scope.nodes input1.t.scope.nodes ∧ ArenaExtends input.t.u.levels input1.t.u.levels ∧
      StoreOK input1.t.u.levels input1.t.scope ∧ LevelArenaWF input1.t.u.levels ∧ InstOK input1.t ∧
      EnvOK input1.t input1.env synthetic.Context.LIVE rows ∧
      nbe.Known.new input1.env synthetic.Context.LIVE = ok kn ∧
      StoreInvAt input1.t input1.env kn input1.checks ∧ NameTablesOK input1.env ∧
      PinD2At input1.t input1.env kn := by
  obtain ⟨inds, -, ctorsO, header, input1, hpar, hbh, -, hcb⟩ := add_typed_ok h
  obtain ⟨hnames, i0, hi0, hnp, -, hpl, hinp1⟩ := block_header_ok hbh
  obtain ⟨hsc, hok1, hlw1, hinst1, hxL⟩ := (terms_param_levels_steps hpl).ok hokI hlwI hinstI
  have hxN : ArenaExtends input.t.scope.nodes input1.t.scope.nodes := by rw [hsc]; exact ArenaExtends.refl _
  have hev : input1.env = input.env := by rw [hinp1]
  have hck : input1.checks = input.checks := by rw [hinp1]
  have hE1 : EnvOK input1.t input.env synthetic.Context.LIVE rows := hEI.grow hxN hlwI.mem hlw1.mem hxL
  refine ⟨inds, ctorsO, header, input1, hcb, by simpa [vec_deref_val] using hnames, ?_, hinp1, hxN, hxL, hok1,
    hlw1, hinst1, by rw [hev]; exact hE1, by rw [hev]; exact hKI,
    by rw [hev, hck]; exact hstI.terms_grow hF hokI hlwI hEI hE1 hxN hxL, by rw [hev]; exact hntI,
    by rw [hev]; exact hpinA.terms_grow hF hokI hlwI hEI hE1 hxN hxL⟩
  rw [hnp, hpar i0 (List.mem_of_getElem? (by simpa [vec_deref_val] using hi0))]
  exact block.params.hBounds

#print axioms add_typed_block_ok

end Layered.Check
