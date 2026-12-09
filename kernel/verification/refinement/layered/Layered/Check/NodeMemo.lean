import LeapRefinement.Models.Host

/-!
# Paged dependency marks

An unallocated page denotes default cells. Reading and replacing a covered
cell uses its page and offset, and increasing coverage leaves all page contents
unchanged.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models

namespace Layered.Check

private theorem page_size_val : node_memo.PAGE.val = 4096 := by simp [node_memo.PAGE]

/-- Read a flag from its page, with `false` for an unwritten cell. -/
def memoFlag (memo : node_memo.NodeMemo Bool) (index : Nat) : Bool :=
  (((memo.pages.val[index / 4096]?).join).bind fun page => page.val[index % 4096]?).getD false

/-- Every cell outside the logical length reads the default. -/
def MemoTailClear (memo : node_memo.NodeMemo Bool) : Prop :=
  ∀ j : Nat, memo.len.val ≤ j → memoFlag memo j = false

theorem memo_cover_flag {memo covered : node_memo.NodeMemo Bool} {size : Usize}
    (h : node_memo.NodeMemo.cover core.marker.CopyBool Bool.Insts.CoreDefaultDefault memo size = Result.ok covered) :
    ∀ index, memoFlag covered index = memoFlag memo index := by
  unfold node_memo.NodeMemo.cover at h
  split at h <;> (cases Result.ok_injective h; exact fun _ => rfl)

theorem memo_cover_len {memo covered : node_memo.NodeMemo Bool} {size : Usize}
    (h : node_memo.NodeMemo.cover core.marker.CopyBool Bool.Insts.CoreDefaultDefault memo size = Result.ok covered) :
    memo.len.val ≤ covered.len.val := by
  unfold node_memo.NodeMemo.cover at h
  split at h
  · rename_i hlt
    cases Result.ok_injective h
    exact Nat.le_of_lt hlt
  · cases Result.ok_injective h
    exact Nat.le_refl _

theorem memo_cover_tail {memo covered : node_memo.NodeMemo Bool} {size : Usize}
    (h : node_memo.NodeMemo.cover core.marker.CopyBool Bool.Insts.CoreDefaultDefault memo size = Result.ok covered)
    (htail : MemoTailClear memo) : MemoTailClear covered :=
  fun _ hj => (memo_cover_flag h _).trans (htail _ ((memo_cover_len h).trans hj))

private theorem memo_div {index page : Usize} (h : index / node_memo.PAGE = Result.ok page) :
    page.val = index.val / 4096 := by
  obtain ⟨q, hq, hv⟩ := UScalar.div_spec index (y := node_memo.PAGE) (by rw [page_size_val]; decide)
  have : q = page := Result.ok_injective (hq.symm.trans h)
  simpa only [this, page_size_val] using hv

private theorem memo_rem {index offset : Usize} (h : index % node_memo.PAGE = Result.ok offset) :
    offset.val = index.val % 4096 := by
  have hs := UScalar.rem_spec index (y := node_memo.PAGE) (by rw [page_size_val]; decide)
  rw [h, WP.spec_ok, page_size_val] at hs
  exact hs

private theorem vec_read {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  obtain ⟨hi, rfl⟩ := vec_index_val h
  exact List.getElem?_eq_getElem hi

private theorem vec_write {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok (x, back)) :
    v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y := by
  simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at h
  obtain ⟨old, read, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨hi, rfl⟩ := vec_index_val read
  exact ⟨List.getElem?_eq_getElem hi, alloc.vec.Vec.set_val_eq v i⟩

theorem memo_get_flag {memo : node_memo.NodeMemo Bool} {index : Usize} {flag : Bool}
    (h : node_memo.NodeMemo.get core.marker.CopyBool Bool.Insts.CoreDefaultDefault memo index = Result.ok flag) :
    flag = memoFlag memo index.val := by
  unfold node_memo.NodeMemo.get at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨pageId, divided, h⟩ := bind_eq_ok h
  rw [slice_get_usize_spec, bind_ok] at h
  simp only [alloc.vec.Vec.deref, Slice.from_val] at h
  have hpage := memo_div divided
  unfold memoFlag
  rw [← hpage]
  cases hp : memo.pages.val[pageId.val]? with
  | none =>
    rw [hp] at h
    exact (Result.ok_injective h).symm
  | some page =>
    rw [hp] at h
    cases page with
    | none => exact (Result.ok_injective h).symm
    | some page =>
      obtain ⟨offset, hr, h⟩ := bind_eq_ok h
      change flag = (page.val[index.val % 4096]?).getD false
      rw [← memo_rem hr, vec_read h]
      rfl

/-- Extending the page directory with empty slots preserves its lookup. -/
theorem memo_extend_pages {α : Type} (page : Usize) :
    ∀ (memo extended : node_memo.NodeMemo α),
      node_memo.NodeMemo.replace_loop memo page = Result.ok extended →
      extended.len = memo.len ∧
        ∀ j : Nat, (extended.pages.val[j]?).join = (memo.pages.val[j]?).join := by
  partial_induct node_memo.NodeMemo.replace_loop
  intro loop ih memo extended h
  dsimp only at h
  split at h
  · obtain ⟨pages, pushed, h⟩ := bind_eq_ok h
    obtain ⟨hlen, hread⟩ := ih _ _ h
    refine ⟨hlen, fun j => (hread j).trans ?_⟩
    change (pages.val[j]?).join = (memo.pages.val[j]?).join
    rw [vec_push_val pushed]
    by_cases hj : j < memo.pages.val.length
    · rw [List.getElem?_append_left hj]
    · have hge := Nat.le_of_not_gt hj
      rw [List.getElem?_append_right hge, List.getElem?_eq_none hge]
      cases j - memo.pages.val.length <;> rfl
  · cases Result.ok_injective h
    exact ⟨rfl, fun _ => rfl⟩

/-- Replacing a covered flag returns its old reading and changes only that cell. -/
theorem memo_replace_flag {memo updated : node_memo.NodeMemo Bool}
    {index : Usize} {value old : Bool}
    (h : node_memo.NodeMemo.replace core.marker.CopyBool Bool.Insts.CoreDefaultDefault memo index value =
      Result.ok (old, updated)) :
    old = memoFlag memo index.val ∧ updated.len = memo.len ∧
      ∀ j : Nat, memoFlag updated j = if j = index.val then value else memoFlag memo j := by
  unfold node_memo.NodeMemo.replace at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨pageId, hdiv, h⟩ := bind_eq_ok h
  obtain ⟨extended, hext, h⟩ := bind_eq_ok h
  obtain ⟨hlen, hread⟩ := memo_extend_pages pageId memo extended hext
  obtain ⟨before, hbefore, h⟩ := bind_eq_ok h
  obtain ⟨pages, hfilled, h⟩ := bind_eq_ok h
  obtain ⟨⟨page, writePage⟩, hwritePage, h⟩ := bind_eq_ok h
  cases page with
  | none => simp at h
  | some page =>
    obtain ⟨offset, hrem, h⟩ := bind_eq_ok h
    obtain ⟨⟨prior, writeCell⟩, hwriteCell, h⟩ := bind_eq_ok h
    obtain ⟨priorRead, setCell⟩ := vec_write hwriteCell
    obtain ⟨pageRead, setPage⟩ := vec_write hwritePage
    have beforeRead := vec_read hbefore
    have pageEq := memo_div hdiv
    have offsetEq := memo_rem hrem
    have prep :
        (∀ p : Nat, p ≠ pageId.val →
          (pages.val[p]?).join = (memo.pages.val[p]?).join) ∧
        (∀ k : Nat, (page.val[k]?).getD false =
          (((memo.pages.val[pageId.val]?).join).bind fun p => p.val[k]?).getD false) := by
      cases before with
      | some original =>
        simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte] at hfilled
        cases Result.ok_injective hfilled
        have same : page = original := by rw [pageRead] at beforeRead; simpa using beforeRead
        subst page
        refine ⟨fun p _ => hread p, fun k => ?_⟩
        rw [← hread _, beforeRead]
        rfl
      | none =>
        simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte] at hfilled
        obtain ⟨d, hd, hfilled⟩ := bind_eq_ok hfilled
        obtain ⟨blank, hblank, hfilled⟩ := bind_eq_ok hfilled
        obtain ⟨⟨_, back⟩, hback, hfilled⟩ := bind_eq_ok hfilled
        obtain ⟨_, setBlank⟩ := vec_write hback
        cases Result.ok_injective hfilled
        have hknown := (List.getElem?_eq_some_iff.mp beforeRead).1
        rw [setBlank, List.getElem?_set_self hknown] at pageRead
        have same : blank = page := by simpa using pageRead
        subst blank
        have zeroes := alloc.vec.from_elem_spec core.marker.CopyBool.cloneInst d node_memo.PAGE (by rfl)
        rw [hblank, WP.spec_ok] at zeroes
        have hd' : d = false := (Result.ok_injective hd).symm
        refine ⟨fun p hp => ?_, fun k => ?_⟩
        · rw [setBlank, List.getElem?_set_ne (Ne.symm hp), hread]
        · rw [zeroes.1, hd', ← hread _, beforeRead]
          simp
    simp only [core.mem.replace] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨?_, hlen, fun j => ?_⟩
    · have hprev := prep.2 offset.val
      rw [priorRead] at hprev
      simpa only [Option.getD_some, memoFlag, ← pageEq, ← offsetEq] using hprev
    · unfold memoFlag
      simp only [setPage]
      by_cases hp : j / 4096 = pageId.val
      · rw [hp, List.getElem?_set_self (List.getElem?_eq_some_iff.mp pageRead).1]
        change ((writeCell value).val[j % 4096]?).getD false = _
        rw [setCell]
        by_cases hc : j % 4096 = offset.val
        · have hj : j = index.val := by
            have hjd := Nat.div_add_mod j 4096
            have hid := Nat.div_add_mod index.val 4096
            rw [pageEq] at hp
            rw [offsetEq] at hc
            omega
          rw [hc, List.getElem?_set_self (List.getElem?_eq_some_iff.mp priorRead).1, ite_eq_left hj]
          rfl
        · have hj : j ≠ index.val := fun he => hc (he ▸ offsetEq.symm)
          rw [List.getElem?_set_ne (Ne.symm hc), ite_eq_right hj, prep.2]
      · have hj : j ≠ index.val := fun he => hp (he ▸ pageEq.symm)
        rw [List.getElem?_set_ne (Ne.symm hp), prep.1 _ hp, ite_eq_right hj]

theorem memo_replace_in_range {memo updated : node_memo.NodeMemo Bool}
    {index : Usize} {value old : Bool}
    (h : node_memo.NodeMemo.replace core.marker.CopyBool Bool.Insts.CoreDefaultDefault memo index value =
      Result.ok (old, updated)) :
    index.val < memo.len.val := by
  unfold node_memo.NodeMemo.replace at h
  obtain ⟨_, guard, _⟩ := bind_eq_ok h
  by_contra hn
  simp [massert, hn] at guard

theorem memo_replace_tail {memo updated : node_memo.NodeMemo Bool}
    {index : Usize} {value old : Bool}
    (h : node_memo.NodeMemo.replace core.marker.CopyBool Bool.Insts.CoreDefaultDefault memo index value =
      Result.ok (old, updated)) (htail : MemoTailClear memo) : MemoTailClear updated := by
  obtain ⟨_, hlen, hflag⟩ := memo_replace_flag h
  intro j hj
  rw [hlen] at hj
  have hidx := memo_replace_in_range h
  rw [hflag, ite_eq_right (by omega)]
  exact htail j hj

#print axioms memo_cover_tail
#print axioms memo_get_flag
#print axioms memo_replace_tail

end Layered.Check
