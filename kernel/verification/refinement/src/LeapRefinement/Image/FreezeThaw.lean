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

end Leap.Image
