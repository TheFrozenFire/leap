module

public import LeapRefinement.Host.Accessors

/-! Transfers for the `verified_interner` sources. `Interner::get` looks in the `tail` map first and, on a
miss, reads through the `base` arena into the `Map` page store; its premise is the `FlatMapOK`-shaped
`hfm` that `Accessors.mapGet_…` takes, which is vacuous for never-flat maps. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `Interner::get` at the `Univ`/`U32` instantiation on a cursor of legal
replies gives the source equation: the `tail` hash-map lookup, and on a miss the `base` deref and one
`Map::get`. -/
theorem verified_interner.Interner.get_src
    {self : verified_interner.Interner level_ast.Univ U32} {key : level_ast.Univ}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Option U32}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Twin.Bodies.L000_11
        self key).eval
      (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Twin.Bodies.L000_11
        self key).entry q = ok (r, rest)) :
    verified_interner.Interner.get level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
      level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreCloneClone
      PairUnivU32.Insts.Leap_kernelStoragePageRecord self key = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Twin.Bodies.L000_11 at h
  unfold verified_interner.Interner.get
  obtain ⟨o, ho, h⟩ := body_bind_lift_ok h
  rw [ho, bind_ok]
  cases o with
  | none =>
    obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
    have hm' : alloc.sync.Arc.deref self.base = m := Result.ok_injective hm
    subst hm'
    rw [hm, bind_ok]
    exact mapGet_Univ_U32_Blanket_PairUnivU32 hfm hq h
  | some val => exact (body_lift_ok h).1

/-- The exclusive borrow returns the same base it was given. -/
private theorem arc_exclusive_mut_fst {T : Type} {a : alloc.sync.Arc T} {r}
    (h : verified_exclusive.arc_exclusive_mut a = ok r) : r.1 = a := by
  unfold verified_exclusive.arc_exclusive_mut at h
  rw [alloc.sync.Arc.get_mut.eq_source] at h
  simp [alloc.sync.Arc.get_mut.source, core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at h
  rw [← h]

/-- A returning pure run of `Interner::insert` at the `Univ`/`U32` instantiation on a cursor of legal
replies gives the source equation: the `private` tail insert, or the `is_empty`/`leases` branches, the
last of which takes the exclusive borrow, inserts through `Map::insert` and puts it back. -/
theorem verified_interner.Interner.insert_src
    {self : verified_interner.Interner level_ast.Univ U32} {key : level_ast.Univ} {value : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : verified_interner.Interner level_ast.Univ U32}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.insert.i1971364621.LeapRefinement.Host.Twin.Bodies.L000_11
        self key value).eval
      (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.insert.i1971364621.LeapRefinement.Host.Twin.Bodies.L000_11
        self key value).entry q = ok (r, rest)) :
    verified_interner.Interner.insert level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
      level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreCloneClone
      PairUnivU32.Insts.Leap_kernelStoragePageRecord self key value = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.verified_interner.Interner.insert.i1971364621.LeapRefinement.Host.Twin.Bodies.L000_11 at h
  unfold verified_interner.Interner.insert
  by_cases hp : self.private = true
  · replace h := (body_dite_pos hp).symm.trans h
    simp only [hp, ↓reduceIte]
    simpa only [hp] using (body_lift_ok h).1
  · replace h := (body_dite_neg hp).symm.trans h
    simp only [hp, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨e, he, h⟩ := body_bind_lift_ok h
    rw [he, bind_ok]
    by_cases hb : e = true
    · replace h := (body_dite_pos hb).symm.trans h
      by_cases hl : self.leases > 0#usize
      · replace h := (body_dite_pos hl).symm.trans h
        simp only [hb, hl, ↓reduceIte]
        simpa only [hp] using (body_lift_ok h).1
      · replace h := (body_dite_neg hl).symm.trans h
        simp only [hb, hl, ↓reduceIte]
        obtain ⟨e1, mid1, hex, h⟩ := body_bind_ok h
        have hex' : verified_exclusive.arc_exclusive_mut self.base = ok e1 :=
          arc_exclusive_mut_transfer .levelInterner hq hex
        obtain ⟨u1, hu1⟩ := body_prefix _ _ hex
        have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
        obtain ⟨e2, mid2, hins, h⟩ := body_bind_ok h
        have hfm' : ∀ fm, (alloc.sync.Arc.deref e1.1).flat = some fm →
            FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
          rw [arc_exclusive_mut_fst hex']
          exact hfm
        have hins' : Kernel.storage.Map.insert level_ast.Univ.Insts.CoreHashHash
            level_ast.Univ.Insts.CoreCmpEq level_ast.Univ.Insts.Leap_kernelStorageStableHash
            level_ast.Univ.Insts.CoreCloneClone PairUnivU32.Insts.Leap_kernelStoragePageRecord
            e1.1 key value = ok e2 :=
          mapInsert_Univ_U32_PairUnivU32 hfm' hq1 hins
        rw [hex', bind_ok]
        show Std.bind (Kernel.storage.Map.insert level_ast.Univ.Insts.CoreHashHash
              level_ast.Univ.Insts.CoreCmpEq level_ast.Univ.Insts.Leap_kernelStorageStableHash
              level_ast.Univ.Insts.CoreCloneClone PairUnivU32.Insts.Leap_kernelStoragePageRecord
              e1.1 key value)
            (fun m1 => ok ({ base := e1.2 m1, tail := self.tail, «private» := false, leases := self.leases } : verified_interner.Interner level_ast.Univ U32)) = ok r
        rw [hins']
        first | rw [bind_ok] | rw [Aeneas.Std.bind_tc_ok] | simp only [Aeneas.Std.bind_tc_ok, bind_ok]
        simpa only [hp] using (body_lift_ok h).1
    · replace h := (body_dite_neg hb).symm.trans h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      simpa only [hp, hb] using (body_lift_ok h).1


end Leap.Host.Transfer
