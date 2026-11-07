import Proof.Nbe.Bodies

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Weak-head reductions compose. -/
theorem whnf_trans_aux {W : World} {Δ : Ctx} {f : Form} (h : Derives W Δ f) :
    match f with
    | .whnf a b => ∀ c, WhnfD W Δ b c → WhnfD W Δ a c
    | _ => True := by
  induction h <;> try trivial
  case whnfRefl => exact fun _ h => h
  case whnfStep =>
    intro c hc
    apply Derives.whnfStep
    · assumption
    · apply_assumption
      exact hc

theorem WhnfD.trans {W Δ a b c} (h : WhnfD W Δ a b) (h' : WhnfD W Δ b c) :
    WhnfD W Δ a c := whnf_trans_aux h c h'

/-- Numeral recognition composes with weak-head reduction. -/
theorem asNat_whnf_aux {W : World} {Δ : Ctx} {f : Form} (h : Derives W Δ f) :
    match f with
    | .asNat b k => ∀ a, WhnfD W Δ a b → Derives W Δ (.asNat a k)
    | _ => True := by
  induction h <;> try trivial
  case asLit =>
    intro a ha
    exact .asLit (ha.trans (by assumption))
  case asZero =>
    intro a ha
    exact .asZero (ha.trans (by assumption)) (by assumption)
  case asSucc =>
    intro a ha
    exact .asSucc (ha.trans (by assumption)) (by assumption) (by assumption)

theorem asNat_whnf {W Δ a b k} (hw : WhnfD W Δ a b) (h : Derives W Δ (.asNat b k)) :
    Derives W Δ (.asNat a k) := asNat_whnf_aux h a hw

/-- Only the empty spine reads as an empty elimination list. -/
theorem spine_reads_nil {R : Rd} {sp : Std.U32} (h : Reads R .spine sp []) : sp = 0#u32 := by
  generalize heq : ([] : List CElim) = es at h
  cases h with
  | nil => rfl
  | snoc => have := congrArg List.length heq; simp at this

theorem elim_reads_app {R : Rd} {e : nbe.Elim} {a : CVal}
    (h : Reads R .elim e (.app a)) : ∃ v, e = .App v ∧ ReadsVal R v a := by
  cases h with
  | app ha => exact ⟨_, rfl, ha⟩

/-- A singleton application spine contains its argument in one node over the root. -/
theorem spine_reads_singleton {R : Rd} {sp : Std.U32} {a : CVal}
    (h : Reads R .spine sp [.app a]) :
    ∃ node v, sp ≠ 0#u32 ∧ R.s.spines.val[sp.val]? = some node ∧ node.prev = 0#u32 ∧
      node.elim = .App v ∧ ReadsVal R v a := by
  generalize heq : ([CElim.app a] : List CElim) = es at h
  cases h with
  | nil => simp at heq
  | @snoc _ node es e hne hn hr he =>
    have hempty : es = [] := by
      have hl := congrArg List.length heq
      simp only [List.length_cons, List.length_nil, List.length_append] at hl
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst es
    have he' : e = .app a := by simpa using heq.symm
    subst e
    obtain ⟨v, hv, ha⟩ := elim_reads_app he
    exact ⟨node, v, hne, hn, spine_reads_nil hr, hv, ha⟩

/-- Reading a singleton application spine yields its single stored elimination. -/
theorem elims_singleton_spec {view : nbe.View} {sp : Std.U32} {node : nbe.SpineNode}
    {v : nbe.V} (hne : sp ≠ 0#u32) (hn : view.s.spines.val[sp.val]? = some node)
    (hp : node.prev = 0#u32) (he : node.elim = .App v)
    {out} (h : nbe.View.elims view sp = ok out) : out.data.val = [.App v] := by
  unfold nbe.View.elims at h
  simp only [smallvec.SmallVec.new, bind_ok] at h
  obtain ⟨mid, hloop, h⟩ := bind_eq_ok h
  rw [nbe.View.elims_loop.eq_def] at hloop
  simp only [bne_iff_ne, lift, bind_ok,
    alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
    U32.cast_Usize_val_eq, alloc.vec.Vec.getElem?_Nat_eq, hn] at hloop
  rw [ite_eq_left hne] at hloop
  obtain ⟨pushed, hpush, hloop⟩ := bind_eq_ok hloop
  rw [hp, nbe.View.elims_loop.eq_def] at hloop
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at hloop
  cases Result.ok_injective hloop
  unfold smallvec.SmallVec.push at hpush
  obtain ⟨data, hd, hpush⟩ := bind_eq_ok hpush
  cases Result.ok_injective hpush
  have hd' := vec_push hd
  change data.val = [node.elim] at hd'
  simp only [smallvec.SmallVec.Insts.CoreOpsDerefDerefMutSlice.deref_mut, lift, bind_ok] at h
  cases Result.ok_injective h
  simpa [alloc.vec.Vec.val, core.slice.Slice.reverse, he] using congrArg List.reverse hd'

/-- The argument reader of a singleton application spine returns that argument. -/
theorem args_singleton_spec {view : nbe.View} {sp : Std.U32} {node : nbe.SpineNode}
    {v : nbe.V} (hne : sp ≠ 0#u32) (hn : view.s.spines.val[sp.val]? = some node)
    (hp : node.prev = 0#u32) (he : node.elim = .App v)
    {out} (h : nbe.View.args view sp = ok out) : out.data.val = [v] := by
  unfold nbe.View.args at h
  obtain ⟨elims, helims, h⟩ := bind_eq_ok h
  have hel := elims_singleton_spec hne hn hp he helims
  simp only [smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter,
    hel, smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.map, bind_ok] at h
  unfold core.iter.traits.iterator.Iterator.collect.default at h
  dsimp only [smallvec.SmallVec.Insts.CoreIterTraitsCollectFromIterator] at h
  unfold smallvec.SmallVec.Insts.CoreIterTraitsCollectFromIterator.from_iter
    alloc.vec.FromIteratorVec.from_iter at h
  simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at h
  simp only [Aeneas.Std.bind_assoc] at h
  obtain ⟨vs, hit, h⟩ := bind_eq_ok h
  have hit' : vs = [v] := by
    rw [alloc.vec.FromIteratorVec.iterToList.eq_def] at hit
    simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      StdModel.mapIterator, StdModel.mapNext,
      smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
      nbe.View.args.closure.Insts.CoreOpsFunctionFnMutTupleElimV.call_mut, bind_ok] at hit
    repeat' (first | dsimp! at hit | simp only [bind_ok] at hit)
    rw [alloc.vec.FromIteratorVec.iterToList.eq_def] at hit
    simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      StdModel.mapIterator, StdModel.mapNext,
      smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok] at hit
    repeat' (first | dsimp! at hit | simp only [bind_ok] at hit)
    exact (Result.ok_injective hit).symm
  subst vs
  split at h
  · obtain ⟨data, hd, h⟩ := bind_eq_ok h
    cases Result.ok_injective hd
    cases Result.ok_injective h
    rfl
  · simp at h

/-- Structural comparison of optional u32 names is exact. -/
theorem option_u32_eq (x y : Option Std.U32) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 x y =
      ok (decide (x = y)) := by
  cases x <;> cases y <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]

end Kernel.Proof.Nbe
