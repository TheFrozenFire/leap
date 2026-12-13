import Layered.Stateful.InductiveZeroRank
import Layered.Stateful.PackedPhys

/-! The group-order queue emits distinct, in-range group indices. Its counters account
for the user entries that remain to be visited, including repeated dependencies. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check
open Layered.Nbe (vec_index vec_index_mut_val vec_push)

namespace Layered.Stateful

private abbrev GroupOrderVec := alloc.vec.Vec Usize
private abbrev GroupUsers := alloc.vec.Vec GroupOrderVec
private abbrev GroupIndexMap := std.collections.hash.map.HashMap U32 Usize
  rustc_hash.FxBuildHasher alloc.alloc.Global
private abbrev GroupSeen := std.collections.hash.set.HashSet U32
  rustc_hash.FxBuildHasher alloc.alloc.Global

private theorem groupCount_set {xs : List (List Usize)} {i : Nat} {old new : List Usize}
    (read : xs[i]? = some old) (g : Usize) :
    (xs.set i new).flatten.count g + old.count g = xs.flatten.count g + new.count g := by
  induction xs generalizing i with
  | nil => simp at read
  | cons first tail ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at read
      subst first
      simp only [List.set_cons_zero, List.flatten_cons, List.count_append]
      omega
    | succ i =>
      have step := ih (by simpa using read)
      simp only [List.set_cons_succ, List.flatten_cons, List.count_append]
      omega

/-- Before the queue is seeded, each counter equals the number of incoming user entries. -/
private def groupCounters (ngroups : Usize) (waiting : GroupOrderVec) (users : GroupUsers) : Prop :=
  waiting.val.length = ngroups.val ∧
    ∀ g count, waiting.val[g.val]? = some count →
      count.val = (users.val.map (·.val)).flatten.count g

private theorem groupCounters_add {ngroups source dest before after previous : Usize}
    {waiting : GroupOrderVec} {users : GroupUsers} {row row' : GroupOrderVec}
    {waitBack : Usize → GroupOrderVec} {usersBack : GroupOrderVec → GroupUsers}
    (counts : groupCounters ngroups waiting users)
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) waiting source = .ok before)
    (added : Usize.checked_add before 1#usize = some after)
    (wrote : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) waiting source =
      .ok (previous, waitBack))
    (userWrite : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice GroupOrderVec) users dest =
      .ok (row, usersBack))
    (push : alloc.vec.Vec.push row source = .ok row') :
    groupCounters ngroups (waitBack after) (usersBack row') := by
  obtain ⟨_, waitSet⟩ := vec_index_mut_val wrote
  obtain ⟨userRead, userSet⟩ := vec_index_mut_val userWrite
  have waitRead := vec_index read
  have waitBound := (List.getElem?_eq_some_iff.mp waitRead).1
  have userRead' : (users.val.map (·.val))[dest.val]? = some row.val := by
    simp [List.getElem?_map, userRead]
  have addedVal := usize_checked_add_some added
  refine ⟨by simpa only [waitSet, List.length_set] using counts.1, ?_⟩
  intro g count atCount
  have sumChange := groupCount_set (new := row'.val) userRead' g
  have rowChange : row'.val.count g = row.val.count g + if source = g then 1 else 0 := by
    rw [vec_push push, List.count_append]
    by_cases same : source = g <;> simp [same]
  rw [waitSet] at atCount
  rw [userSet, List.map_set]
  by_cases same : g = source
  · subst g
    rw [List.getElem?_set_self waitBound] at atCount
    cases Option.some.inj atCount
    have old := counts.2 source before waitRead
    simp at rowChange
    change after.val = _
    have one : (1#usize : Usize).val = 1 := rfl
    omega
  · rw [List.getElem?_set_ne (by
      intro vals
      exact (Ne.symm same) (UScalar.eq_of_val_eq vals))] at atCount
    have old := counts.2 g count atCount
    simp [Ne.symm same] at rowChange
    omega

private def groupQueue (waiting order : GroupOrderVec) : Prop :=
  order.val.Nodup ∧ ∀ g ∈ order.val, waiting.val[g.val]? = some 0#usize

private theorem groupQueue_push {waiting order order' : GroupOrderVec} {g : Usize}
    (queue : groupQueue waiting order) (fresh : g ∉ order.val)
    (ready : waiting.val[g.val]? = some 0#usize) (push : alloc.vec.Vec.push order g = .ok order') :
    groupQueue waiting order' := by
  rw [groupQueue, vec_push push]
  refine ⟨List.nodup_append.mpr ⟨queue.1, by simp, ?_⟩, ?_⟩
  · intro a ha b hb
    obtain rfl : b = g := by simpa using hb
    intro eq
    exact fresh (eq ▸ ha)
  · intro x mem
    rcases List.mem_append.mp mem with old | new
    · exact queue.2 x old
    · obtain rfl : x = g := by simpa using new
      exact ready

private theorem group_seed (n : inductive.Nested) (input : parse.Input)
    (ngroups : Usize) (groupOf : GroupIndexMap) (ordinary : alloc.vec.Vec Bool)
    (ownPrefix : Bool) (g : Usize) (waiting : GroupOrderVec) (users : GroupUsers) :
    ∀ order cursor out,
      inductive.Nested.group_order_loop0_loop1_loop0 n input ngroups groupOf ordinary
        ownPrefix g waiting users order cursor = .ok out →
      groupQueue waiting order → (∀ queued ∈ order.val, queued.val < cursor.val) →
      groupQueue waiting out.2.1 := by
  partial_induct inductive.Nested.group_order_loop0_loop1_loop0
  intro loop ih order cursor out run queued before
  dsimp only at run
  split at run
  · rename_i below
    obtain ⟨ordinary', _, run⟩ := bind_eq_ok run
    have nextVal {next : Usize} (step : lift (Usize.wrapping_add cursor 1#usize) = .ok next) :
        next.val = cursor.val + 1 := by
      rw [← Result.ok_injective step]
      exact Leap.Refinement.Models.usize_wrapping_succ_val cursor (show cursor.val < ngroups.val from below) (by scalar_tac)
    have advance {next : Usize} (step : lift (Usize.wrapping_add cursor 1#usize) = .ok next) :
        ∀ x ∈ order.val, x.val < next.val := by
      intro x mem
      rw [nextVal step]
      exact (before x mem).trans (Nat.lt_succ_self _)
    split at run
    · simp only [Aeneas.Std.bind_assoc] at run
      obtain ⟨count, read, run⟩ := bind_eq_ok run
      split at run
      · rename_i zero
        obtain ⟨order', append, run⟩ := bind_eq_ok run
        obtain ⟨next, step, run⟩ := bind_eq_ok run
        have notMem : cursor ∉ order.val := fun mem => (Nat.lt_irrefl _) (before _ mem)
        have eq := vec_push append
        apply ih _ _ _ run
        · exact groupQueue_push queued notMem (by simpa [zero] using vec_index read) append
        · intro x mem
          rw [eq] at mem
          rcases List.mem_append.mp mem with old | new
          · exact advance step x old
          · obtain rfl : x = cursor := by simpa using new
            rw [nextVal step]
            exact Nat.lt_succ_self _
      · simp only [bind_ok] at run
        obtain ⟨next, step, run⟩ := bind_eq_ok run
        exact ih _ _ _ run queued (advance step)
    · simp only [bind_ok] at run
      obtain ⟨next, step, run⟩ := bind_eq_ok run
      exact ih _ _ _ run queued (advance step)
  · cases Result.ok_injective run
    exact queued

/-- The outstanding counter equals the multiplicity in the current iterator and the unvisited rows. -/
private def groupRemaining (waiting : GroupOrderVec) (tail : List Usize)
    (pending : List (List Usize)) : Prop :=
  ∀ g count, waiting.val[g.val]? = some count → count.val = (tail ++ pending.flatten).count g

private theorem group_decrement {waiting : GroupOrderVec} {g count : Usize}
    {rest : List Usize} {pending : List (List Usize)} {back : Usize → GroupOrderVec}
    (read : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) waiting g =
      .ok (count, back))
    (current : groupRemaining waiting (g :: rest) pending) :
    0 < count.val ∧ groupRemaining (back (count.wrapping_sub 1#usize)) rest pending := by
  obtain ⟨cell, set⟩ := vec_index_mut_val read
  have bound := (List.getElem?_eq_some_iff.mp cell).1
  have positive : 0 < count.val := by
    have old := current g count cell
    simp only [List.cons_append, List.count_cons_self] at old
    omega
  refine ⟨positive, ?_⟩
  intro x value atValue
  rw [set] at atValue
  by_cases same : x = g
  · subst x
    rw [List.getElem?_set_self bound] at atValue
    rw [← Option.some.inj atValue]
    have old := current g count cell
    have sub := Leap.Refinement.Models.uscalar_wrapping_sub_val count 1#usize (by
      change 1 ≤ count.val
      omega)
    simp only [List.cons_append, List.count_cons_self] at old
    have one : (1#usize : Usize).val = 1 := rfl
    exact sub.trans (by rw [one, old]; omega)
  · rw [List.getElem?_set_ne (by
      intro vals
      exact (Ne.symm same) (UScalar.eq_of_val_eq vals))] at atValue
    have old := current x value atValue
    simpa [List.count_cons, Ne.symm same, same] using old

private theorem group_visit_users (n : inductive.Nested) (input : parse.Input) (ngroups : Usize)
    (groupOf : GroupIndexMap) (ordinary : alloc.vec.Vec Bool) (ownPrefix : Bool)
    (g : Usize) (users : GroupUsers) (cursor pointer head : Usize) (row : GroupOrderVec)
    (pending : List (List Usize)) :
    ∀ it waiting order out,
      inductive.Nested.group_order_loop0_loop1_loop1_loop0 it n input ngroups groupOf ordinary
        ownPrefix g waiting users order cursor pointer head row = .ok out →
      waiting.val.length = ngroups.val → groupQueue waiting order →
      groupRemaining waiting (sliceRest it) pending →
      out.2.1.val.length = ngroups.val ∧ groupQueue out.2.1 out.2.2 ∧
        order.val <+: out.2.2.val ∧ groupRemaining out.2.1 List.nil pending := by
  partial_induct inductive.Nested.group_order_loop0_loop1_loop1_loop0
  intro loop ih it waiting order out run size queued current
  obtain ⟨⟨next, nextIt⟩, step, run⟩ := bind_eq_ok run
  obtain ⟨headEq, tailEq⟩ := slice_next_rest step
  cases rest : sliceRest it with
  | nil =>
    simp only [rest, List.head?_nil] at headEq
    subst next
    cases Result.ok_injective run
    exact ⟨size, queued, List.prefix_rfl, rest ▸ current⟩
  | cons hit tail =>
    simp only [rest, List.head?_cons] at headEq
    subst next
    obtain ⟨⟨count, back⟩, read, run⟩ := bind_eq_ok run
    obtain ⟨nextCount, sub, run⟩ := bind_eq_ok run
    obtain ⟨check, checkRead, run⟩ := bind_eq_ok run
    have subEq : nextCount = count.wrapping_sub 1#usize := (Result.ok_injective sub).symm
    subst nextCount
    obtain ⟨positive, nextRemaining⟩ := group_decrement read (rest ▸ current)
    have notQueued : hit ∉ order.val := by
      intro mem
      have zero := queued.2 hit mem
      rw [(vec_index_mut_val read).1] at zero
      have eq := Option.some.inj zero
      rw [eq] at positive
      exact (Nat.lt_irrefl 0) positive
    have nextSize : (back (count.wrapping_sub 1#usize)).val.length = ngroups.val := by
      rw [(vec_index_mut_val read).2, List.length_set, size]
    have oldZero : ∀ x ∈ order.val,
        (back (count.wrapping_sub 1#usize)).val[x.val]? = some 0#usize := by
      intro x mem
      rw [(vec_index_mut_val read).2, List.getElem?_set_ne (by
        intro vals
        exact notQueued (UScalar.eq_of_val_eq vals ▸ mem))]
      exact queued.2 x mem
    have remaining : groupRemaining (back (count.wrapping_sub 1#usize)) (sliceRest nextIt) pending := by
      rw [tailEq, rest]
      exact nextRemaining
    split at run
    · rename_i zero
      obtain ⟨order', append, run⟩ := bind_eq_ok run
      have eq := vec_push append
      have nextQueue := groupQueue_push ⟨queued.1, oldZero⟩ notQueued
        (by simpa [zero] using vec_index checkRead) append
      obtain ⟨len, finalQueue, pref, finalCounts⟩ := ih _ _ _ _ run nextSize nextQueue remaining
      exact ⟨len, finalQueue, (show order.val <+: order'.val from ⟨[hit], eq.symm⟩).trans pref, finalCounts⟩
    · exact ih _ _ _ _ run nextSize ⟨queued.1, oldZero⟩ remaining


private theorem group_not_yet_visited {order : List Usize} {i : Nat} {h : Usize}
    (nodup : order.Nodup) (read : order[i]? = some h) : h ∉ order.take i := by
  intro mem
  obtain ⟨j, readTake⟩ := List.mem_iff_getElem?.mp mem
  rw [List.getElem?_take] at readTake
  split at readTake
  · rename_i earlier
    obtain ⟨_, jRead⟩ := List.getElem?_eq_some_iff.mp readTake
    obtain ⟨_, iRead⟩ := List.getElem?_eq_some_iff.mp read
    exact (Nat.ne_of_lt earlier) ((List.Nodup.getElem_inj_iff nodup).mp (jRead.trans iRead.symm))
  · simp at readTake

private theorem group_take_next {order next : List Usize} {i : Nat} {h : Usize}
    (read : order[i]? = some h) (grown : order <+: next) :
    next.take (i + 1) = order.take i ++ [h] := by
  obtain ⟨extra, rfl⟩ := grown
  rw [List.take_append_of_le_length (Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp read).1),
    List.take_add_one, read]
  rfl

-- Visited rows are replaced by empty rows in the pending list; unvisited rows are unchanged.
private theorem group_visit_queue (input : parse.Input) (ngroups : Usize) (groupOf : GroupIndexMap)
    (ordinary : alloc.vec.Vec Bool) (ownPrefix : Bool) (g : Usize)
    (users : GroupUsers) (cursor : Usize) :
    ∀ n waiting order pointer pending out,
      inductive.Nested.group_order_loop0_loop1_loop1 n input ngroups groupOf ordinary
        ownPrefix g waiting users order cursor pointer = .ok out →
      waiting.val.length = ngroups.val → groupQueue waiting order →
      groupRemaining waiting List.nil pending →
      (∀ h ∉ order.val.take pointer.val, pending[h.val]? = (users.val[h.val]?).map (·.val)) →
      out.2.val.Nodup ∧ ∀ x ∈ out.2.val, x.val < ngroups.val := by
  partial_induct inductive.Nested.group_order_loop0_loop1_loop1
  intro loop ih n waiting order pointer pending out run size queue counts unvisited
  dsimp only at run
  split at run
  · rename_i within
    obtain ⟨h, read, run⟩ := bind_eq_ok run
    obtain ⟨row, rowRead, run⟩ := bind_eq_ok run
    obtain ⟨it, makeIt, run⟩ := bind_eq_ok run
    obtain ⟨⟨n', waiting', order'⟩, visit, run⟩ := bind_eq_ok run
    obtain ⟨pointer', increase, run⟩ := bind_eq_ok run
    have readOrder := vec_index read
    have unvisitedHead := group_not_yet_visited queue.1 readOrder
    have pendingRow : pending[h.val]? = some row.val := by
      simpa only [vec_index rowRead, Option.map_some] using unvisited h unvisitedHead
    let pending' := pending.set h.val List.nil
    have iterRest : sliceRest it = row.val := by
      unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at makeIt
      unfold core.slice.Slice.iter at makeIt
      cases Result.ok_injective makeIt
      simp [sliceRest, alloc.vec.Vec.val]
    have splitCounts : groupRemaining waiting (sliceRest it) pending' := by
      intro x count read
      have total := counts x count read
      have sliced := groupCount_set (new := []) pendingRow x
      simp only [List.count_nil, Nat.add_zero] at sliced
      rw [iterRest, List.count_append]
      simpa only [List.nil_append] using total.trans (by
        change pending.flatten.count x = row.val.count x + (pending.set h.val List.nil).flatten.count x
        omega)
    obtain ⟨size', queue', grown, counts'⟩ :=
      group_visit_users n input ngroups groupOf ordinary ownPrefix g users cursor pointer h row
        pending' _ _ _ _ visit size queue splitCounts
    have pointerVal : pointer'.val = pointer.val + 1 := by
      rw [← Result.ok_injective increase]
      exact Leap.Refinement.Models.usize_wrapping_succ_val pointer
        (List.getElem?_eq_some_iff.mp readOrder).1 order.slice.property
    apply ih _ _ _ _ _ _ run size' queue' counts'
    intro x fresh
    rw [pointerVal, group_take_next readOrder grown] at fresh
    simp only [List.mem_append, not_or] at fresh
    rw [show pending' = pending.set h.val List.nil from rfl, List.getElem?_set_ne (by
      intro eq
      have same : h = x := UScalar.eq_of_val_eq eq
      exact fresh.2 (by simp [same]))]
    exact unvisited x fresh.1
  · cases Result.ok_injective run
    exact ⟨queue.1, fun x mem => size ▸ (List.getElem?_eq_some_iff.mp (queue.2 x mem)).1⟩

private theorem group_scan_ctor (n : inductive.Nested) (input : parse.Input)
    (ngroups : Usize) (groupOf : GroupIndexMap) (ordinary : alloc.vec.Vec Bool)
    (ownPrefix : Bool) (g : Usize) (ctor : inductive.Ctor) (iter : core.slice.iter.Iter inductive.Ctor)
    (source : Usize) :
    ∀ todo waiting users seen n' input' waiting' users',
      inductive.Nested.group_order_loop0_loop1_loop2 todo n input ngroups groupOf ordinary
        ownPrefix g waiting users ctor iter source seen = .ok (.inl (n', input', waiting', users')) →
      groupCounters ngroups waiting users → groupCounters ngroups waiting' users' := by
  partial_induct inductive.Nested.group_order_loop0_loop1_loop2
  intro loop ih todo waiting users seen n' input' waiting' users' run counters
  unwind run
  all_goals try subst_vars
  all_goals first
    | exact ih _ _ _ _ _ _ _ _ run counters
    | (apply ih _ _ _ _ _ _ _ _ run
       apply groupCounters_add counters
       all_goals first | assumption | exact Result.ok_injective (by assumption))
    | (cases Result.ok_injective run; all_goals exact counters)

private theorem group_order_emit (n : inductive.Nested) (input : parse.Input) (ngroups : Usize)
    (groupOf : GroupIndexMap) (ordinary : alloc.vec.Vec Bool) (ownPrefix : Bool) (g : Usize)
    (waiting : GroupOrderVec) (users : GroupUsers)
    (counters : groupCounters ngroups waiting users)
    {n' n'' : inductive.Nested} {seeded complete : GroupOrderVec} {cursor : Usize}
    (seed : inductive.Nested.group_order_loop0_loop1_loop0 n input ngroups groupOf ordinary
      ownPrefix g waiting users (alloc.vec.Vec.new Usize) 0#usize = .ok (n', seeded, cursor))
    (visit : inductive.Nested.group_order_loop0_loop1_loop1 n' input ngroups groupOf ordinary
      ownPrefix g waiting users seeded cursor 0#usize = .ok (n'', complete)) :
    complete.val.Nodup ∧ ∀ x ∈ complete.val, x.val < ngroups.val := by
  have seededQueue := group_seed n input ngroups groupOf ordinary ownPrefix g waiting users
    _ _ _ seed (by simp [groupQueue, alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new])
  exact group_visit_queue input ngroups groupOf ordinary ownPrefix g users cursor
    n' waiting seeded 0#usize (users.val.map (·.val)) (n'', complete) visit
    counters.1 seededQueue (fun n v h => by simpa only [List.nil_append] using counters.2 n v h)
    (by intro h _; simp [List.getElem?_map])

private theorem group_order_ctors (ngroups : Usize) (groupOf : GroupIndexMap)
    (ordinary : alloc.vec.Vec Bool) (ownPrefix : Bool) (g : Usize) :
    ∀ n input waiting users iter order,
      inductive.Nested.group_order_loop0_loop1 n input ngroups groupOf ordinary ownPrefix g
        waiting users iter = .ok (.inr order) →
      groupCounters ngroups waiting users →
      order.val.Nodup ∧ ∀ x ∈ order.val, x.val < ngroups.val := by
  partial_induct inductive.Nested.group_order_loop0_loop1
  intro loop ih n input waiting users iter order run counters
  obtain ⟨⟨next, nextIt⟩, step, run⟩ := bind_eq_ok run
  cases next with
  | none =>
    unwind run
    all_goals
      cases Result.ok_injective run
      all_goals exact (group_order_emit n input ngroups groupOf ordinary ownPrefix g waiting users counters
        (by assumption) (by assumption))
  | some ctor =>
    unwind run
    all_goals try subst_vars
    all_goals first
      | exact ih _ _ _ _ _ _ run counters
      | (apply ih _ _ _ _ _ _ run
         exact group_scan_ctor n input ngroups groupOf ordinary ownPrefix g ctor nextIt
           _ _ _ _ _ _ _ _ _ (by assumption) counters)
      | cases Result.ok_injective run

private theorem group_order_init (n : inductive.Nested) (input : parse.Input) (ngroups : Usize) :
    ∀ groupOf ordinary ownPrefix cursor order,
      inductive.Nested.group_order_loop0 n input ngroups groupOf ordinary ownPrefix cursor =
        .ok (.Ok order) →
      order.val.Nodup ∧ ∀ x ∈ order.val, x.val < ngroups.val := by
  partial_induct inductive.Nested.group_order_loop0
  intro loop ih groupOf ordinary ownPrefix cursor order run
  dsimp only at run
  split at run
  · unwind run
    all_goals first | exact ih _ _ _ _ _ run | cases Result.ok_injective run
  · obtain ⟨waiting, fillWaiting, run⟩ := bind_eq_ok run
    obtain ⟨users, fillUsers, run⟩ := bind_eq_ok run
    obtain ⟨iter, makeIter, run⟩ := bind_eq_ok run
    obtain ⟨answer, called, run⟩ := bind_eq_ok run
    cases answer with
    | inl message => cases Result.ok_injective run
    | inr emitted =>
      cases Result.ok_injective run
      have waitSpec := alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize ngroups rfl
      rw [fillWaiting, WP.spec_ok] at waitSpec
      have emptyClone : (core.clone.CloneallocvecVec core.clone.CloneUsize).clone
          (alloc.vec.Vec.new Usize) = .ok (alloc.vec.Vec.new Usize) := by
        exact vec_clone_ok (inst := core.clone.CloneUsize) (fun _ => rfl) _
      have usersSpec := alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneUsize)
        (alloc.vec.Vec.new Usize) ngroups emptyClone
      rw [fillUsers, WP.spec_ok] at usersSpec
      apply group_order_ctors ngroups groupOf ordinary ownPrefix cursor _ _ _ _ _ _ called
      refine ⟨by rw [waitSpec.1, List.length_replicate], ?_⟩
      intro q count read
      have zero := (List.mem_replicate.mp (waitSpec.1 ▸ List.mem_of_getElem? read)).2
      subst count
      simp [usersSpec.1, alloc.vec.Vec.new]

set_option linter.unusedVariables false in
/-- An accepted nested group order contains distinct, in-range group indices. -/
theorem nested_group_order_sim {nst : inductive.Nested} {s : parse.Input}
    {rows : U32 → Option env.Decl} {order : alloc.vec.Vec Usize}
    (hp : RepStoreCore s rows) (hnst : NestedWF nst s)
    (hcall : inductive.Nested.group_order nst s = .ok (.Ok order)) :
    order.val.Nodup ∧ ∀ g ∈ order.val, g.val < nst.groups.val.length := by
  unfold inductive.Nested.group_order at hcall
  obtain ⟨groupOf, _, hcall⟩ := bind_eq_ok hcall
  simpa [alloc.vec.Vec.len, alloc.vec.Vec.val, Slice.len] using group_order_init _ _ _ _ _ _ _ _ hcall

end Layered.Stateful
