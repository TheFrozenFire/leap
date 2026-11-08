import Proof.Nbe.ReductionReads
import Proof.Nbe.OriginPreservation

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The elimination reader traverses a spine backwards into its accumulator. -/
private theorem elims_loop_aux {R : Rd} {k h c} (hr : Reads R k h c) :
    match k, h, c with
    | .spine, sp, es => ∀ {acc out : smallvec.SmallVec (Array nbe.Elim 8#usize) nbe.Elim}
        {cs : List CElim}, List.Forall₂ (Reads R .elim) acc.data.val cs →
        nbe.View.elims_loop R.s sp acc = ok out →
        List.Forall₂ (Reads R .elim) out.data.val (cs ++ es.reverse)
    | _, _, _ => True := by
  induction hr <;> try trivial
  case nil =>
    intro acc out cs ha h
    rw [nbe.View.elims_loop.eq_def] at h
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at h
    cases Result.ok_injective h
    simpa using ha
  case snoc sp node es ce hne hn hrs he ih _ =>
    intro acc out cs ha h
    rw [nbe.View.elims_loop.eq_def] at h
    simp only [bne_iff_ne, lift, bind_ok] at h
    rw [ite_eq_left hne] at h
    obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
    have hnd' := vec_index hnd
    rw [U32.cast_Usize_val_eq, hn] at hnd'
    cases hnd'
    obtain ⟨acc', hpush, h⟩ := bind_eq_ok h
    unfold smallvec.SmallVec.push at hpush
    obtain ⟨data, hd, hpush⟩ := bind_eq_ok hpush
    cases Result.ok_injective hpush
    have hv := vec_push hd
    have ha' : List.Forall₂ (Reads R .elim) data.val (cs ++ [ce]) := by
      rw [hv]
      exact List.rel_append ha (.cons he .nil)
    have ht := ih ha' h
    simpa only [List.reverse_append, List.reverse_singleton, List.append_assoc] using ht

/-- The elimination reader appends the reversed spine to its accumulator. -/
theorem elims_loop_spec {R : Rd} {sp : Std.U32} {es : List CElim}
    (hr : Reads R .spine sp es)
    {acc out : smallvec.SmallVec (Array nbe.Elim 8#usize) nbe.Elim} {cs : List CElim}
    (ha : List.Forall₂ (Reads R .elim) acc.data.val cs)
    (h : nbe.View.elims_loop R.s sp acc = ok out) :
    List.Forall₂ (Reads R .elim) out.data.val (cs ++ es.reverse) := elims_loop_aux hr ha h

/-- The generated elimination reader returns exactly the spine's code. -/
theorem elims_spec {view : nbe.View} {names sp es out}
    (hr : Reads ⟨names, view.s, view.env⟩ .spine sp es) (h : nbe.View.elims view sp = ok out) :
    List.Forall₂ (Reads ⟨names, view.s, view.env⟩ .elim) out.data.val es := by
  unfold nbe.View.elims at h
  simp only [smallvec.SmallVec.new, bind_ok] at h
  obtain ⟨mid, hm, h⟩ := bind_eq_ok h
  have hm' := elims_loop_spec hr (cs := []) .nil hm
  simp only [smallvec.SmallVec.Insts.CoreOpsDerefDerefMutSlice.deref_mut, lift, bind_ok] at h
  cases Result.ok_injective h
  simpa [alloc.vec.Vec.val, core.slice.Slice.reverse] using (List.forall₂_reverse_iff.mpr hm')

private abbrev ArgsIterator := core.iter.adapters.map.Map
  (smallvec.IntoIter (Array nbe.Elim 8#usize) nbe.Elim) nbe.View.args.closure

private abbrev argsIteratorInst := core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
  (smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator (ArrayT8.Insts.SmallvecArray nbe.Elim))
  nbe.View.args.closure.Insts.CoreOpsFunctionFnMutTupleElimV

private theorem args_iter_spec {R : Rd} {els es}
    (hr : List.Forall₂ (Reads R .elim) els es) :
    ∀ (it : ArgsIterator) acc cs vs, it.iter.remaining = els →
      List.Forall₂ (ReadsVal R) acc cs →
      alloc.vec.FromIteratorVec.iterToList argsIteratorInst it acc = ok vs →
      ∃ args, es = appElims args ∧ List.Forall₂ (ReadsVal R) vs (cs.reverse ++ args) := by
  induction hr with
  | nil =>
    intro it acc cs vs hit ha h
    rw [alloc.vec.FromIteratorVec.iterToList.eq_def] at h
    simp only [argsIteratorInst, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      StdModel.mapIterator, StdModel.mapNext,
      smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, hit, bind_ok] at h
    repeat' (first | dsimp! at h | simp only [bind_ok] at h)
    cases Result.ok_injective h
    exact ⟨[], rfl, by simpa using List.rel_reverse ha⟩
  | @cons el ce els es he hr ih =>
    intro it acc cs vs hit ha h
    rw [alloc.vec.FromIteratorVec.iterToList.eq_def] at h
    simp only [argsIteratorInst, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      StdModel.mapIterator, StdModel.mapNext,
      smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, hit, bind_ok,
      nbe.View.args.closure.Insts.CoreOpsFunctionFnMutTupleElimV.call_mut] at h
    cases he with
    | @app v ca hv =>
      repeat' (first | dsimp! at h | simp only [bind_ok] at h)
      obtain ⟨args, hargs, hvs⟩ := ih _ _ _ vs rfl (.cons hv ha) h
      exact ⟨ca :: args, by simp [appElims, hargs], by simpa [List.reverse_cons, List.append_assoc] using hvs⟩
    | proj => simp at h

/-- The argument reader succeeds only on application spines and returns their arguments. -/
theorem args_spec {view : nbe.View} {names sp es out}
    (hr : Reads ⟨names, view.s, view.env⟩ .spine sp es) (h : nbe.View.args view sp = ok out) :
    ∃ args, es = appElims args ∧ List.Forall₂ (ReadsVal ⟨names, view.s, view.env⟩) out.data.val args := by
  unfold nbe.View.args at h
  obtain ⟨elims, helims, h⟩ := bind_eq_ok h
  have he := elims_spec hr helims
  simp only [smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter,
    smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.map, bind_ok] at h
  unfold core.iter.traits.iterator.Iterator.collect.default at h
  dsimp only [smallvec.SmallVec.Insts.CoreIterTraitsCollectFromIterator] at h
  unfold smallvec.SmallVec.Insts.CoreIterTraitsCollectFromIterator.from_iter
    alloc.vec.FromIteratorVec.from_iter at h
  simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok,
    Aeneas.Std.bind_assoc] at h
  obtain ⟨vs, hvs, h⟩ := bind_eq_ok h
  obtain ⟨args, hargs, ha⟩ := args_iter_spec he _ [] [] vs rfl .nil hvs
  split at h
  · obtain ⟨data, hd, h⟩ := bind_eq_ok h
    cases Result.ok_injective hd
    cases Result.ok_injective h
    exact ⟨args, hargs, by simpa using ha⟩
  · simp at h

/-- Every application argument in a stored elimination list is usable at its key's origin. -/
def ElimsOrigins (H : Handles) (o : LocalOrigin) (els : List nbe.Elim) : Prop :=
  ∀ v, .App v ∈ els → (H.val v).Refines o

private theorem elims_loop_origins_aux {W H R} (hH : HandlesOK W H R) {k h c}
    (hr : Reads R k h c) :
    match k, h with
    | .spine, sp => ∀ {acc out : smallvec.SmallVec (Array nbe.Elim 8#usize) nbe.Elim} {o},
        (H.spine sp).Refines o → ElimsOrigins H o acc.data.val →
        nbe.View.elims_loop R.s sp acc = ok out → ElimsOrigins H o out.data.val
    | _, _ => True := by
  induction hr <;> try trivial
  case nil =>
    intro acc out o _ ha h
    rw [nbe.View.elims_loop.eq_def] at h
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at h
    cases Result.ok_injective h
    exact ha
  case snoc sp node es ce hne hn _ _ ih _ =>
    intro acc out o hsp ha h
    rw [nbe.View.elims_loop.eq_def] at h
    simp only [bne_iff_ne, lift, bind_ok] at h
    rw [ite_eq_left hne] at h
    obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
    have hnd' := vec_index hnd
    rw [U32.cast_Usize_val_eq, hn] at hnd'
    cases hnd'
    obtain ⟨acc', hpush, h⟩ := bind_eq_ok h
    unfold smallvec.SmallVec.push at hpush
    obtain ⟨data, hd, hpush⟩ := bind_eq_ok hpush
    cases Result.ok_injective hpush
    have hv := vec_push hd
    apply ih ((hH.part (.prev hne hn)).trans hsp) ?_ h
    intro v hmem
    rw [hv, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hmem | he
    · exact ha v hmem
    · exact (hH.part (.app hne hn he.symm)).trans hsp

/-- Reading a spine preserves the origins of all its application arguments. -/
theorem elims_origins {W H} {view : nbe.View} {names sp es out o}
    (hH : HandlesOK W H ⟨names, view.s, view.env⟩) (hr : Reads ⟨names, view.s, view.env⟩ .spine sp es)
    (ho : (H.spine sp).Refines o) (h : nbe.View.elims view sp = ok out) :
    ElimsOrigins H o out.data.val := by
  unfold nbe.View.elims at h
  simp only [smallvec.SmallVec.new, bind_ok] at h
  obtain ⟨mid, hm, h⟩ := bind_eq_ok h
  have hm' := elims_loop_origins_aux hH hr ho (by intro v hv; cases hv) hm
  simp only [smallvec.SmallVec.Insts.CoreOpsDerefDerefMutSlice.deref_mut, lift, bind_ok] at h
  cases Result.ok_injective h
  intro v hv
  apply hm' v
  simpa [alloc.vec.Vec.val, core.slice.Slice.reverse] using hv

private theorem args_iter_origins {P : nbe.V → Prop} {els : List nbe.Elim} :
    ∀ (it : ArgsIterator) acc vs, it.iter.remaining = els →
      (∀ v ∈ acc, P v) → (∀ v, .App v ∈ els → P v) →
      alloc.vec.FromIteratorVec.iterToList argsIteratorInst it acc = ok vs → ∀ v ∈ vs, P v := by
  induction els with
  | nil =>
    intro it acc vs hit ha ho h
    rw [alloc.vec.FromIteratorVec.iterToList.eq_def] at h
    simp only [argsIteratorInst, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      StdModel.mapIterator, StdModel.mapNext,
      smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, hit, bind_ok] at h
    repeat' (first | dsimp! at h | simp only [bind_ok] at h)
    cases Result.ok_injective h
    intro v hv
    exact ha v (List.mem_reverse.mp hv)
  | cons el els ih =>
    intro it acc vs hit ha ho h
    rw [alloc.vec.FromIteratorVec.iterToList.eq_def] at h
    simp only [argsIteratorInst, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      StdModel.mapIterator, StdModel.mapNext,
      smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, hit, bind_ok,
      nbe.View.args.closure.Insts.CoreOpsFunctionFnMutTupleElimV.call_mut] at h
    cases el with
    | App a =>
      repeat' (first | dsimp! at h | simp only [bind_ok] at h)
      exact ih _ _ vs rfl (fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ho _ (by simp)
        · exact ha v hv) (fun v hv => ho v (List.mem_cons_of_mem _ hv)) h
    | Proj n f => simp at h

/-- Argument extraction preserves every argument's origin. -/
theorem args_origins {W H} {view : nbe.View} {names sp es out o}
    (hH : HandlesOK W H ⟨names, view.s, view.env⟩) (hr : Reads ⟨names, view.s, view.env⟩ .spine sp es)
    (ho : (H.spine sp).Refines o) (h : nbe.View.args view sp = ok out) :
    ∀ v ∈ out.data.val, (H.val v).Refines o := by
  unfold nbe.View.args at h
  obtain ⟨elims, helims, h⟩ := bind_eq_ok h
  have he := elims_origins hH hr ho helims
  simp only [smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter,
    smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.map, bind_ok] at h
  unfold core.iter.traits.iterator.Iterator.collect.default at h
  dsimp only [smallvec.SmallVec.Insts.CoreIterTraitsCollectFromIterator] at h
  unfold smallvec.SmallVec.Insts.CoreIterTraitsCollectFromIterator.from_iter
    alloc.vec.FromIteratorVec.from_iter at h
  simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok,
    Aeneas.Std.bind_assoc] at h
  obtain ⟨vs, hvs, h⟩ := bind_eq_ok h
  have ha := args_iter_origins ⟨⟨elims.data.val⟩, ()⟩ [] vs rfl (by simp) he hvs
  split at h
  · obtain ⟨data, hd, h⟩ := bind_eq_ok h
    cases Result.ok_injective hd
    cases Result.ok_injective h
    simpa [alloc.vec.Vec.from, alloc.vec.Vec.val] using ha
  · simp at h

/-- Application-only spines preserve the scoping of each argument. -/
theorem appElims_below {k xs} : CElim.BelowAll k (appElims xs) ↔ ∀ a ∈ xs, a.Below k := by
  induction xs with
  | nil => simp [appElims, CElim.BelowAll]
  | cons a xs ih =>
    simp only [appElims, List.map_cons, CElim.BelowAll] at ih ⊢
    simpa using and_congr (Iff.refl (a.Below k)) ih

/-- Application-only eliminations read back to their argument list. -/
theorem appArgs_appElims (xs : List CVal) : appArgs (appElims xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (appArgs (appElims xs)).map (a :: ·) = some (a :: xs)
    rw [ih]; rfl

theorem args_in_of_reads {R G key o vs args}
    (hr : List.Forall₂ (ReadsVal R) vs args)
    (hu : ∀ v ∈ vs, (G.handles.val v).Refines o)
    (hb : ∀ a ∈ args, ScopedBy key a) : ArgsIn R G key o vs args := by
  induction hr with
  | nil => exact .nil
  | @cons v a vs args hv hr ih =>
    exact .cons ⟨hv, hb a (by simp), hu v (by simp)⟩
      (ih (fun v hv => hu v (List.mem_cons_of_mem _ hv))
        (fun a ha => hb a (List.mem_cons_of_mem _ ha)))

/-- Argument extraction gives usable, scoped arguments for higher-order helpers. -/
theorem args_in_spec {W G} {view : nbe.View} {names sp es out key o}
    (hH : HandlesOK W G.handles ⟨names, view.s, view.env⟩) (hr : Reads ⟨names, view.s, view.env⟩ .spine sp es)
    (ho : (G.handles.spine sp).Refines o)
    (hb : ∀ k, key k → CElim.BelowAll k es) (h : nbe.View.args view sp = ok out) :
    ∃ args, es = appElims args ∧ ArgsIn ⟨names, view.s, view.env⟩ G key o out.data.val args := by
  obtain ⟨args, he, ha⟩ := args_spec hr h
  have hu := args_origins hH hr ho h
  refine ⟨args, he, ?_⟩
  have hba : ∀ a ∈ args, ScopedBy key a := by
    intro a ha k hk
    exact appElims_below.mp (he ▸ hb k hk) a ha
  exact args_in_of_reads ha hu hba

end Kernel.Proof.Nbe
