module

public import LeapRefinement.Image.MappedLookup
public import LeapRefinement.Models.Host
import all Aeneas.Std.Core.Core

/-!
# The declarations a freeze and a thaw return

A thaw's declaration map is its frozen product's (`thaw_decls`): `Map::clone` with the identity
clones of `u32` and `Arc<Decl>` returns the map itself (`map_clone_eq`).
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

end Leap.Image
