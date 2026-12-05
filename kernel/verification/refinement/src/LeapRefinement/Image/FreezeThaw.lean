module

public import LeapRefinement.Image.MappedLookup
public import LeapRefinement.Models.Host
import all Aeneas.Std.Core.Core

/-!
# The declarations a freeze and a thaw return

A thaw's declaration map is its frozen product's (`thaw_decls`): `Map::clone` with the identity
clones of `u32` and `Arc<Decl>` returns the map itself (`map_clone_eq`). A returning freeze's
declaration map is its input's, or over its page budget that map renewed (`freeze_decls`).

`DeclsShape` is the declaration map of an input `from_image` returned (`from_image_shape`): a dense
index over a packed base reading through a cache of the declaration family `PagesHandle`. Under the
family premises `PagesFamilyReturn` and `PagesFamilyHostReads`, a freeze keeps every lookup and the
shape (`frozen_at_return`: a renewal reads through `renewed` of a `share` of the old cache), and so
does a thaw (`thaw_at_return`). No trim lies between the input and the reads these cover.
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.EndStatement

theorem hashMap_clone_eq {K V S A : Type} (ck : core.clone.Clone K) (cv : core.clone.Clone V)
    (cs : core.clone.Clone S) (ca : core.clone.Clone A)
    (hck : ∀ k, ck.clone k = Result.ok k) (hcv : ∀ v, cv.clone v = Result.ok v)
    (m : std.collections.hash.map.HashMap K V S A) :
    std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone ck cv cs ca m = Result.ok m := by
  obtain ⟨⟨c', b'⟩, h, hc, -⟩ := Leap.Refinement.Models.hashMap_clone_spec ck cv cs ca hck hcv m
  obtain ⟨c, b⟩ := m
  simp only at hc
  subst hc
  exact h

theorem hashSet_clone_eq {T S A : Type} (ct : core.clone.Clone T) (cs : core.clone.Clone S)
    (ca : core.clone.Clone A) (hct : ∀ x, ct.clone x = Result.ok x)
    (s : std.collections.hash.set.HashSet T S A) :
    std.collections.hash.set.HashSet.Insts.CoreCloneClone.clone ct cs ca s = Result.ok s := by
  unfold std.collections.hash.set.HashSet.Insts.CoreCloneClone.clone
  rw [hashMap_clone_eq _ _ _ _ hct (fun _ => rfl), Std.bind_ok]

theorem vec_clone_builtin {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone (BuiltinClone T) v = Result.ok v := by
  unfold alloc.vec.CloneVec.clone
  obtain ⟨s', hs', hss⟩ := spec_eq_ok (Slice.clone_spec (clone := (BuiltinClone T).clone)
    (s := v.slice) (fun _ _ => rfl))
  rw [hs', bind_tc_ok, ← hss]

/-- `Map::clone` with identity key and value clones is the map itself. -/
theorem map_clone_eq {K V : Type} (ck : core.clone.Clone K) (cv : core.clone.Clone V)
    (hck : ∀ k, ck.clone k = Result.ok k) (hcv : ∀ v, cv.clone v = Result.ok v)
    (m : Kernel.storage.Map K V) :
    Kernel.storage.Map.Insts.CoreCloneClone.clone ck cv m = Result.ok m := by
  unfold Kernel.storage.Map.Insts.CoreCloneClone.clone
  have hflat : core.option.Option.Insts.CoreCloneClone.clone
      (core.clone.CloneArc (Kernel.storage.FlatMap K V)) m.flat = Result.ok m.flat := by
    cases m.flat with
    | none => rfl
    | some x =>
      simp [core.option.Option.Insts.CoreCloneClone.clone, core.clone.CloneArc, alloc.sync.Arc.clone]
  have hundo : core.option.Option.Insts.CoreCloneClone.clone
      (Kernel.storage.MapUndo.Insts.CoreCloneClone ck cv) m.undo = Result.ok m.undo := by
    cases m.undo with
    | none => rfl
    | some u =>
      simp only [core.option.Option.Insts.CoreCloneClone.clone,
        Kernel.storage.MapUndo.Insts.CoreCloneClone, Kernel.storage.MapUndo.Insts.CoreCloneClone.clone,
        lift, core.clone.impls.CloneUsize.clone, Std.bind_ok, vec_clone_builtin]
  rw [hflat, Std.bind_ok, hashMap_clone_eq _ _ _ _ hck hcv, Std.bind_ok,
    hashSet_clone_eq _ _ _ hck, Std.bind_ok, hundo, Std.bind_ok]

/-- A thaw's declaration map is its frozen product's. -/
theorem thaw_decls {base : alloc.sync.Arc Kernel.snapshot.thaw.Frozen}
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : Kernel.parse.Input} (h : Kernel.snapshot.thaw.thaw base threads = Result.ok inp) :
    inp.env.decls = base.decls := by
  unfold Kernel.snapshot.thaw.thaw at h
  obtain ⟨terms, e_terms, r0⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨f, e_f, r1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r0
  obtain ⟨b, e_b, r2⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r1
  obtain ⟨a, e_a, r3⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r2
  obtain ⟨f1, e_f1, r4⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r3
  obtain ⟨b1, e_b1, r5⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r4
  obtain ⟨a1, e_a1, r6⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r5
  obtain ⟨f2, e_f2, r7⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r6
  obtain ⟨o, e_o, r8⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r7
  obtain ⟨th, e_th, r9⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r8
  obtain ⟨f3, e_f3, r10⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r9
  obtain ⟨c, e_c, r11⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r10
  obtain ⟨s, e_s, r12⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r11
  obtain ⟨f4, e_f4, r13⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r12
  obtain ⟨b2, e_b2, r14⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r13
  obtain ⟨a2, e_a2, r15⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r14
  obtain ⟨f5, e_f5, r16⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r15
  obtain ⟨m, e_m, r17⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r16
  obtain ⟨i, e_i, r18⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r17
  obtain ⟨input, e_input, r19⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r18
  obtain ⟨f6, e_f6, r20⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r19
  obtain ⟨b3, e_b3, r21⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r20
  obtain ⟨a3, e_a3, r22⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r21
  obtain ⟨f7, e_f7, r23⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r22
  obtain ⟨b4, e_b4, r24⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r23
  obtain ⟨a4, e_a4, r25⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r24
  obtain ⟨f8, e_f8, r26⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r25
  obtain ⟨m1, e_m1, r27⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r26
  obtain ⟨f9, e_f9, r28⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r27
  obtain ⟨m2, e_m2, r29⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r28
  obtain ⟨f10, e_f10, r30⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r29
  obtain ⟨m3, e_m3, r31⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r30
  obtain ⟨e, e_e, r32⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r31
  obtain ⟨f11, e_f11, r33⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r32
  obtain ⟨f12, e_f12, r34⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r33
  obtain ⟨input1, e_input1, r35⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r34
  obtain ⟨f13, e_f13, r36⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r35
  obtain ⟨p, e_p, r37⟩ := Leap.Refinement.Fixpoint.bind_eq_ok r36
  have hf10 : f10 = base := (Result.ok_injective e_f10).symm
  subst hf10
  rw [map_clone_eq _ _ (fun _ => rfl) (fun _ => rfl)] at e_m3
  cases Result.ok_injective e_m3
  unfold Kernel.env.Environment.from_loaded at e_e
  obtain ⟨_, ea, e_e⟩ := Leap.Refinement.Fixpoint.bind_eq_ok e_e
  obtain ⟨a1', ea1', e_e⟩ := Leap.Refinement.Fixpoint.bind_eq_ok e_e
  obtain ⟨e0, -, e_e⟩ := Leap.Refinement.Fixpoint.bind_eq_ok e_e
  cases Result.ok_injective ea1'
  cases Result.ok_injective e_e
  unfold Kernel.parse.Input.thaw_views at e_input1
  obtain ⟨mv, -, e_input1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok e_input1
  cases Result.ok_injective e_input1
  cases Result.ok_injective r37
  rfl

/-- A refused branch of a freeze returns no frozen product. -/
macro "refused_branch" h:ident : tactic =>
  `(tactic| first
    | (simp at $h:ident; done)
    | (obtain ⟨_, -, hh⟩ := Leap.Refinement.Fixpoint.bind_eq_ok $h; simp at hh))

theorem context_env {inp inp' : Kernel.parse.Input} {c : alloc.sync.Arc Kernel.synthetic.Context}
    (h : Kernel.parse.views.Input.context inp = Result.ok (c, inp')) : inp'.env = inp.env := by
  unfold Kernel.parse.views.Input.context at h
  obtain ⟨_, -, h0⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨s, hs, h1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h0
  rcases s with u | q
  · simp only at h1
    obtain ⟨_, -, h2⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h1
    obtain ⟨_, -, h3⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h2
    obtain ⟨_, -, h4⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h3
    obtain ⟨_, -, h5⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h4
    split at h5
    · obtain ⟨_, -, h6⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h5
      obtain ⟨_, -, h7⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h6
      obtain ⟨_, -, h8⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h7
      obtain ⟨_, -, h9⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h8
      obtain ⟨_, -, h10⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h9
      cases Result.ok_injective h10; rfl
    · obtain ⟨_, -, h6⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h5
      obtain ⟨_, -, h7⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h6
      split at h7
      · obtain ⟨_, -, h8⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h7
        cases Result.ok_injective h8; rfl
      · obtain ⟨_, -, h8⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h7
        obtain ⟨_, -, h9⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h8
        obtain ⟨_, -, h10⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h9
        obtain ⟨_, -, h11⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h10
        obtain ⟨_, -, h12⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h11
        cases Result.ok_injective h12; rfl
  · simp only at h1
    cases Result.ok_injective h1
    split at hs
    · simp at hs
    split at hs
    · simp at hs
    obtain ⟨_, -, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
    cases Result.ok_injective hs
    rfl

theorem freeze_tables_decls {env env' : Kernel.env.Environment}
    {names : Kernel.storage.Base (alloc.sync.Arc Str)} {keys : Kernel.storage.Base Kernel.env.NameKey}
    {nm : Kernel.storage.Map (alloc.sync.Arc Str) U32} {ni : Kernel.storage.Map Kernel.env.NameKey U32}
    {decls : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)}
    (h : Kernel.env.Environment.freeze_tables env =
      Result.ok (some (names, keys, nm, ni, decls), env')) :
    decls = env.decls := by
  unfold Kernel.env.Environment.freeze_tables at h
  obtain ⟨_, -, h0⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h0
  · simp at h0
  obtain ⟨_, -, h1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h0
  split at h1
  · simp at h1
  obtain ⟨⟨o, a⟩, -, h2⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h1
  simp only [uncurry_apply_pair] at h2
  split at h2
  · obtain ⟨⟨o1, a1⟩, -, h3⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h2
    simp only [uncurry_apply_pair] at h3
    split at h3
    · obtain ⟨_, -, h4⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h3
      obtain ⟨_, -, h5⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h4
      obtain ⟨_, -, h6⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h5
      obtain ⟨m3, e3, h7⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h6
      obtain ⟨m4, e4, h8⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h7
      cases Result.ok_injective e3
      rw [map_clone_eq _ _ (fun _ => rfl) (fun _ => rfl)] at e4
      cases Result.ok_injective e4
      have h9 := Result.ok_injective h8
      simp only [Prod.mk.injEq, Option.some.injEq] at h9
      exact h9.1.2.2.2.2.symm
    · simp at h3
  · simp at h2

/-- The declaration map's renewal in a frozen product's. -/
noncomputable abbrev renewDecls (m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)) :=
  Kernel.storage.Map.renew_pages Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
    Kernel.U32.Insts.Leap_kernelStorageStableHash m

theorem frozen_renew_decls {x y : Kernel.snapshot.thaw.Frozen}
    (h : Kernel.snapshot.thaw.Frozen.renew_pages x = Result.ok y) :
    renewDecls x.decls = Result.ok y.decls := by
  unfold Kernel.snapshot.thaw.Frozen.renew_pages at h
  obtain ⟨_, -, h0⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, -, h1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h0
  obtain ⟨_, -, h2⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h1
  obtain ⟨_, -, h3⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h2
  obtain ⟨_, -, h4⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h3
  obtain ⟨_, -, h5⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h4
  obtain ⟨_, -, h6⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h5
  obtain ⟨_, -, h7⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h6
  obtain ⟨m3, e3, h8⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h7
  cases Result.ok_injective h8
  exact e3

/-- A returning freeze's declaration map is its input's, renewed when the freeze's shared page
usage exceeds its budget. -/
theorem freeze_decls {input : Kernel.parse.Input} {budget : Usize}
    {fr : alloc.sync.Arc Kernel.snapshot.thaw.Frozen}
    (h : Kernel.snapshot.thaw.freeze_within input budget = Result.ok (.Ok fr)) :
    fr.decls = input.env.decls ∨ renewDecls input.env.decls = Result.ok fr.decls := by
  unfold Kernel.snapshot.thaw.freeze_within at h
  obtain ⟨r, -, h0⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h0
  swap
  · simp at h0
  obtain ⟨_, -, h1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h0
  split at h1
  · refused_branch h1
  obtain ⟨_, -, h2⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h1
  split at h2
  · refused_branch h2
  obtain ⟨_, -, h3⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h2
  split at h3
  · refused_branch h3
  obtain ⟨_, -, h4⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h3
  split at h4
  · refused_branch h4
  obtain ⟨_, -, h5⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h4
  split at h5
  · refused_branch h5
  obtain ⟨_, -, h6⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h5
  split at h6
  · refused_branch h6
  obtain ⟨⟨context, input1⟩, hctx, h7⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h6
  simp only [uncurry_apply_pair] at h7
  have henv := context_env hctx
  obtain ⟨_, -, h8⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h7
  obtain ⟨_, -, h9⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h8
  obtain ⟨_, -, h10⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h9
  obtain ⟨_, -, h11⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h10
  obtain ⟨_, -, h12⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h11
  obtain ⟨⟨t, verdicts1⟩, -, h13⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h12
  simp only [uncurry_apply_pair] at h13
  obtain ⟨⟨o, a⟩, -, h14⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h13
  simp only [uncurry_apply_pair] at h14
  split at h14
  · refused_branch h14
  obtain ⟨⟨o1, a1⟩, -, h15⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h14
  simp only [uncurry_apply_pair] at h15
  split at h15
  · refused_branch h15
  obtain ⟨⟨o2, a2⟩, -, h16⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h15
  simp only [uncurry_apply_pair] at h16
  split at h16
  · refused_branch h16
  obtain ⟨⟨o3, i⟩, -, h17⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h16
  simp only [uncurry_apply_pair] at h17
  split at h17
  · refused_branch h17
  obtain ⟨⟨o4, e⟩, hft, h18⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h17
  simp only [uncurry_apply_pair] at h18
  split at h18
  · refused_branch h18
  rename_i t1
  obtain ⟨names, keys, nm, ni, decls⟩ := t1
  have hdecls : decls = input.env.decls := by rw [freeze_tables_decls hft, henv]
  try simp only [uncurry_apply_pair] at h18
  obtain ⟨⟨views, input2⟩, -, h19⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h18
  simp only [uncurry_apply_pair] at h19
  obtain ⟨_, -, h20⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h19
  obtain ⟨_, -, h21⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h20
  obtain ⟨_, -, h22⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h21
  obtain ⟨_, -, h23⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h22
  split at h23
  · obtain ⟨frozen, hren, h24⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h23
    obtain ⟨a3, ha3, h25⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h24
    have h26 := Result.ok_injective h25
    simp only [core.result.Result.Ok.injEq] at h26
    subst h26
    cases Result.ok_injective ha3
    right
    rw [← hdecls]
    exact frozen_renew_decls hren
  · obtain ⟨a3, ha3, h24⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h23
    have h25 := Result.ok_injective h24
    simp only [core.result.Result.Ok.injEq] at h25
    subst h25
    cases Result.ok_injective ha3
    left
    exact hdecls

/-- A packed base over `n` records reading through the cache `p`, as `Base::from_packed` builds one
and `Base::share`/`Base::renew_pages` keep it. -/
structure PackedAt {T : Type} (b : Kernel.storage.Base T) (n : Usize)
    (p : _root_.storage.page_cache.Pages T) : Prop where
  values : b.values = alloc.vec.Vec.new T
  flat : ∃ f : Kernel.storage.Flat T, b.flat = some f ∧ f.prefix_len = n ∧ f.sealed_len = n ∧
    f.tail = alloc.vec.Vec.new T ∧ f.pages = some p

theorem slice_get_new (T : Type) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) (alloc.vec.Vec.new T).deref i =
      Result.ok none := by
  simp [core.slice.Slice.get, alloc.vec.Vec.deref, Slice.getElem?_Usize_eq, Slice.from_val]

/-- A packed base reads record `i` from its cache within its records and nothing beyond. -/
theorem base_get_packed {T : Type} {b : Kernel.storage.Base T} {n : Usize}
    {p : _root_.storage.page_cache.Pages T} (hb : PackedAt b n p) (i : Usize) :
    Kernel.storage.Base.get b i =
      if i.val < n.val then (do let t ← _root_.storage.page_cache.Pages.get p i; Result.ok (some t))
      else Result.ok none := by
  obtain ⟨hv, f, hf, hpre, hseal, htail, hpg⟩ := hb
  unfold Kernel.storage.Base.get Kernel.storage.Base.get_packed
  rw [hv, hf]
  simp only [slice_get_new, Std.bind_ok, core.option.Option.is_none, Option.isNone_some,
    Bool.false_eq_true, if_false, core.option.Option.as_ref, hpre, hseal, htail, hpg]
  by_cases hi : i.val < n.val
  · rw [if_neg (by simp only [ge_iff_le, UScalar.le_equiv]; omega),
      if_pos (by simp only [UScalar.lt_equiv]; omega), if_pos hi]
  · rw [if_pos (by simp only [ge_iff_le, UScalar.le_equiv]; omega), if_neg hi]
    simp [lift, Std.bind_ok, slice_get_new]

theorem data_clone_eq (x : Kernel.flat.Data) :
    Kernel.flat.Data.Insts.CoreCloneClone.clone x = Result.ok x := by
  cases x <;> simp [Kernel.flat.Data.Insts.CoreCloneClone.clone, lift, alloc.sync.Arc.clone,
    _root_.flat.Mapped.Insts.CoreCloneClone.clone, core.ops.range.Range.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneUsize.clone]

/-- `share` keeps a packed base, reading through the cache the `share` closure returns. -/
theorem share_packed {T : Type} {b b' : Kernel.storage.Base T} {n : Usize}
    {p : _root_.storage.page_cache.Pages T} (hb : PackedAt b n p)
    (h : Kernel.storage.Base.share b = Result.ok b') :
    ∃ q, _root_.storage.page_cache.Pages.share.Insts.CoreOpsFunctionFnOnceTupleShared0PagesPages.call_once
        () p = Result.ok q ∧ PackedAt b' n q := by
  obtain ⟨hv, f, hf, hpre, hseal, htail, hpg⟩ := hb
  unfold Kernel.storage.Base.share at h
  rw [hv, hf] at h
  simp only [alloc.vec.Vec.is_empty, Std.bind_ok, massert, htail, core.option.Option.as_ref, hpg,
    core.option.Option.map] at h
  simp only [show (alloc.vec.Vec.new T).val.isEmpty = true from rfl, ite_true, Std.bind_ok] at h
  obtain ⟨_, -, h1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, -, h2⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h1
  obtain ⟨v, -, h3⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h2
  obtain ⟨o1, ho1, h4⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h3
  obtain ⟨q, hq, ho1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok ho1
  cases Result.ok_injective ho1
  cases Result.ok_injective h4
  exact ⟨q, hq, rfl, _, rfl, hpre, hseal, rfl, rfl⟩

/-- `renew_pages` keeps a packed base, reading through the cache `renewed` returns. -/
theorem renew_packed {T : Type} {b b' : Kernel.storage.Base T} {n : Usize}
    {p : _root_.storage.page_cache.Pages T} (hb : PackedAt b n p)
    (h : Kernel.storage.Base.renew_pages b = Result.ok b') :
    ∃ q, _root_.storage.page_cache.Pages.renewed p = Result.ok q ∧ PackedAt b' n q := by
  obtain ⟨hv, f, hf, hpre, hseal, htail, hpg⟩ := hb
  unfold Kernel.storage.Base.renew_pages at h
  rw [hf] at h
  simp only [hpg] at h
  obtain ⟨q, hq, h1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective h1
  exact ⟨q, hq, hv, _, rfl, hpre, hseal, htail, rfl⟩

/-- `Map::renew_pages` of a dense map over a packed base: the same index over a packed base reading
through the cache `renewed` gives on a share of the old one. -/
theorem renew_dense {m m' : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)}
    {fa : Kernel.storage.FlatMap U32 (alloc.sync.Arc Kernel.env.Decl)} {n : Usize}
    {p : _root_.storage.page_cache.Pages (U32 × alloc.sync.Arc Kernel.env.Decl)}
    {di : Kernel.storage.packed.DenseIndex}
    (hfa : m.flat = some fa) (hb : PackedAt fa.entries n p)
    (hl : fa.lookup = .MappedDense di) (h : renewDecls m = Result.ok m') :
    ∃ q b', (∃ p1,
        _root_.storage.page_cache.Pages.share.Insts.CoreOpsFunctionFnOnceTupleShared0PagesPages.call_once
          () p = Result.ok p1 ∧ _root_.storage.page_cache.Pages.renewed p1 = Result.ok q) ∧
      PackedAt b' n q ∧ m' = { m with flat := some ⟨b', .MappedDense di⟩ } := by
  have hb' := hb
  obtain ⟨hv, f, hf, -, -, -, hpg⟩ := hb'
  unfold renewDecls Kernel.storage.Map.renew_pages at h
  rw [hfa] at h
  simp only [lift, alloc.sync.Arc.deref, Std.bind_ok,
    Kernel.storage.Base.Insts.Leap_kernelStoragePageCache.pages, core.option.Option.as_ref, hf,
    hpg, core.option.Option.is_some, Option.isSome_some, ite_true] at h
  obtain ⟨e1, he1, h1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨e2, he2, h2⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h1
  obtain ⟨l, hl', h3⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h2
  rw [hl] at hl'
  simp only [Kernel.storage.Lookup.Insts.CoreCloneClone.clone,
    Kernel.storage.packed.DenseIndex.Insts.CoreCloneClone.clone, data_clone_eq, Std.bind_ok] at hl'
  cases Result.ok_injective hl'
  obtain ⟨p1, hp1, hb1⟩ := share_packed hb he1
  obtain ⟨q, hq, hb2⟩ := renew_packed hb1 he2
  refine ⟨q, e2, ⟨p1, hp1, hq⟩, hb2, ?_⟩
  simp only [alloc.sync.Arc.new] at h3
  exact (Result.ok_injective h3).symm

/-- Two computations return the same values. -/
def OkEq {α : Type} (r r' : Result α) : Prop := ∀ x, r = Result.ok x ↔ r' = Result.ok x

namespace OkEq

theorem refl {α : Type} (r : Result α) : OkEq r r := fun _ => Iff.rfl

theorem bind_left {α β : Type} {r r' : Result α} (h : OkEq r r') (f : α → Result β) :
    OkEq (do let x ← r; f x) (do let x ← r'; f x) := by
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, hf⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hy
    rw [(h x).mp hx, Std.bind_ok]; exact hf
  · intro hy
    obtain ⟨x, hx, hf⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hy
    rw [(h x).mpr hx, Std.bind_ok]; exact hf

theorem bind_right {α β : Type} (r : Result α) {f g : α → Result β} (h : ∀ x, OkEq (f x) (g x)) :
    OkEq (do let x ← r; f x) (do let x ← r; g x) := by
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, hf⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hy
    rw [hx, Std.bind_ok]; exact (h x y).mp hf
  · intro hy
    obtain ⟨x, hx, hf⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hy
    rw [hx, Std.bind_ok]; exact (h x y).mpr hf

end OkEq

theorem observe_congr {α : Type} {r r' : Result (Option α)} (h : OkEq r r') :
    observe r = observe r' := by
  cases hr : observe r with
  | present v => exact ((observe_present.mpr ((h _).mp (observe_present.mp hr)))).symm
  | absent => exact ((observe_absent.mpr ((h _).mp (observe_absent.mp hr)))).symm
  | nonreturn =>
    refine (observe_nonreturn (fun x hx => ?_)).symm
    have := (h x).mpr hx
    cases x with
    | none => rw [observe_absent.mpr this] at hr; cases hr
    | some v => rw [observe_present.mpr this] at hr; cases hr

/-- Two dense maps with the same index, the same local updates and bases that return the same
records give every key the same lookup. -/
theorem dense_lookup_congr (m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl))
    (fa fb : Kernel.storage.FlatMap U32 (alloc.sync.Arc Kernel.env.Decl))
    {di : Kernel.storage.packed.DenseIndex} (hfa : m.flat = some fa)
    (hla : fa.lookup = .MappedDense di) (hlb : fb.lookup = .MappedDense di)
    (hget : ∀ i, OkEq (Kernel.storage.Base.get fa.entries i) (Kernel.storage.Base.get fb.entries i))
    (k : U32) :
    OkEq (lookupDeclInMap m k) (lookupDeclInMap { m with flat := some fb } k) := by
  unfold lookupDeclInMap Kernel.storage.Map.get
  apply OkEq.bind_right
  intro o
  cases o with
  | some v => exact OkEq.refl _
  | none =>
    simp only [hfa, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false]
    apply OkEq.bind_right
    intro b1
    split
    · exact OkEq.refl _
    unfold Kernel.storage.Map.get_base
    simp only [hfa, core.option.Option.as_ref, Std.bind_ok, lift, alloc.sync.Arc.deref, hla, hlb]
    apply OkEq.bind_right; intro s
    apply OkEq.bind_right; intro o1
    split
    · apply OkEq.bind_right; intro o2
      split
      · split
        · exact OkEq.refl _
        unfold Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
        exact OkEq.bind_left (OkEq.bind_left (hget _) _) _
      · exact OkEq.refl _
    · exact OkEq.refl _

/-- Packed bases on two caches of one family return the same records. -/
theorem packed_get_okEq {T D : Type} {inst : Kernel.storage.Decoder D T}
    {image : alloc.sync.Arc Kernel.flat.Image} {n : Usize}
    (hret : PagesFamilyReturn inst image n) (hreads : PagesFamilyHostReads inst image n)
    (hn : n.val + 64 ≤ Usize.max)
    {ba bb : Kernel.storage.Base T} {p q : _root_.storage.page_cache.Pages T}
    (ha : PackedAt ba n p) (hb : PackedAt bb n q)
    (hp : PagesHandle inst image n p) (hq : PagesHandle inst image n q) (i : Usize) :
    OkEq (Kernel.storage.Base.get ba i) (Kernel.storage.Base.get bb i) := by
  rw [base_get_packed ha, base_get_packed hb]
  split
  · rename_i hi
    have hwrap : i.val / 64 * 64 + 64 ≤ Usize.max := by omega
    refine OkEq.bind_left (fun v => ?_) _
    rw [get_eq_ok_iff (hret p hp) (hreads p hp) i hi hwrap,
      get_eq_ok_iff (hret q hq) (hreads q hq) i hi hwrap]
  · exact OkEq.refl _

/-- A declaration map with no flat base, or with a dense index over a packed base reading through a
cache of the declaration family of `img` over `n` records. -/
def DeclsShape (img : alloc.sync.Arc Kernel.flat.Image) (n : Usize)
    (m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)) : Prop :=
  m.flat = none ∨ ∃ fa p di, m.flat = some fa ∧ fa.lookup = .MappedDense di ∧
    PackedAt fa.entries n p ∧ PagesHandle DeclInst img n p

/-- A frozen product's declarations: every key is looked up as in the frozen input, and the map
keeps its shape. The reads go through caches of the declaration family; no trim lies between the
input and the reads. -/
theorem frozen_at_return {img : alloc.sync.Arc Kernel.flat.Image} {n : Usize}
    (hret : PagesFamilyReturn DeclInst img n) (hreads : PagesFamilyHostReads DeclInst img n)
    (hn : n.val + 64 ≤ Usize.max) {input : Kernel.parse.Input} {budget : Usize}
    {fr : alloc.sync.Arc Kernel.snapshot.thaw.Frozen}
    (hshape : DeclsShape img n input.env.decls)
    (h : Kernel.snapshot.thaw.freeze_within input budget = Result.ok (.Ok fr)) :
    (∀ k, observe (lookupDeclInMap fr.decls k) = observe (lookupDeclInMap input.env.decls k)) ∧
      DeclsShape img n fr.decls := by
  rcases freeze_decls h with heq | hren
  · rw [heq]; exact ⟨fun _ => rfl, hshape⟩
  rcases hshape with hnone | ⟨fa, p, di, hfa, hl, hpk, hp⟩
  · unfold renewDecls Kernel.storage.Map.renew_pages at hren
    rw [hnone] at hren
    have := (Result.ok_injective hren).symm
    rw [this]
    exact ⟨fun _ => rfl, .inl hnone⟩
  obtain ⟨q, b', ⟨p1, hp1, hq⟩, hb', hm'⟩ := renew_dense hfa hpk hl hren
  have hq' : PagesHandle DeclInst img n q := .renewed (.share hp hp1) hq
  rw [hm']
  refine ⟨fun k => (observe_congr (dense_lookup_congr _ fa ⟨b', .MappedDense di⟩ hfa hl rfl
    (packed_get_okEq hret hreads hn hpk hb' hp hq') k)).symm, ?_⟩
  exact .inr ⟨⟨b', .MappedDense di⟩, q, di, rfl, rfl, hb', hq'⟩

/-- A thawed input's declarations are its frozen product's: the same lookups and shape. -/
theorem thaw_at_return {base : alloc.sync.Arc Kernel.snapshot.thaw.Frozen}
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : Kernel.parse.Input} (h : Kernel.snapshot.thaw.thaw base threads = Result.ok inp)
    {img : alloc.sync.Arc Kernel.flat.Image} {n : Usize} (hshape : DeclsShape img n base.decls) :
    (∀ k, observe (lookupDeclInMap inp.env.decls k) = observe (lookupDeclInMap base.decls k)) ∧
      DeclsShape img n inp.env.decls := by
  rw [thaw_decls h]
  exact ⟨fun _ => rfl, hshape⟩

/-- The declarations of an input `from_image` returned over a loaded image have the dense shape on
the cache `Pages.new` built, over a record count with room for a page beyond it. -/
theorem from_image_shape (w64 : System.Platform.numBits = 64) {all : Slice U8} {d : Directory}
    {img : alloc.sync.Arc Kernel.flat.Image} (hL : Loaded all d img)
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {input : Kernel.parse.Input}
    (h : Kernel.snapshot.thaw.from_image img threads = Result.ok (.Ok input)) :
    ∃ n, Kernel.flat.Image.records img Kernel.flat.DECLS = Result.ok n ∧ n.val + 64 ≤ Usize.max ∧
      DeclsShape img n input.env.decls := by
  obtain ⟨n, pages, b, di, hn, hp, hb, hdi, hm⟩ := from_image_decl_pages h
  obtain ⟨mapped, f, hobs, hd, himg⟩ := hL
  obtain ⟨n', hn', hnv⟩ := spec_eq_ok (records_spec mapped all hobs hd himg Kernel.flat.DECLS
    (by rw [DECLS_val]; decide) (by rw [DECLS_val]; decide))
  rw [hn] at hn'
  cases Result.ok_injective hn'
  rw [DECLS_val] at hnv
  have hD := rangeOf_le hd (id := DECLS) (by decide) (by decide)
  rw [bytesOf_size] at hD
  have hlen := Slice.length_ineq all
  have hmax := usize_max_64 w64
  have hcD : (d.rangeOf DECLS).2 = (d.rangeOf DECLS).1 + d.countOf DECLS * 32 := by
    simp only [Directory.rangeOf]; rfl
  refine ⟨n, hn, by omega, ?_⟩
  unfold Kernel.storage.Base.from_packed at hb
  cases Result.ok_injective hb
  unfold Kernel.storage.Map.from_mapped_dense Kernel.storage.Map.from_lookup at hm
  simp only [Kernel.storage.Base.impl.len, lift, Std.bind_ok, alloc.sync.Arc.new,
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default] at hm
  rw [← Result.ok_injective hm]
  exact .inr ⟨_, pages, di, rfl, rfl, ⟨rfl, _, rfl, rfl, rfl, rfl, rfl⟩, .new hp⟩

end Leap.Image
