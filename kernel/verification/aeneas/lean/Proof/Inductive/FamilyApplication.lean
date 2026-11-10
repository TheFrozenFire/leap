import Proof.Inductive.HasOccurrence
import Proof.Inductive.ArgumentSlices
import Proof.Inductive.IteratorQuantifiers
import Proof.Terms.NodeEq
import Proof.Levels.Substitution

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-! # Family applications

`inductive.ind_app ck e inds params levels` recognizes a stored application of
a block member at the block's universe and parameter handles, with index
arguments free of members. A recognized application reads as a `FamilyApp`
of the block's member names. -/

theorem apps_getApp : ∀ e : ConLeche.Expr, apps e.getAppFn e.getAppArgs = e
  | .app f a => by
    simp only [ConLeche.Expr.getAppFn, ConLeche.Expr.getAppArgs, apps, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    exact congrArg (ConLeche.Expr.app · a) (apps_getApp f)
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => rfl

/-- Slice equality on handles decides handle-wise equality. -/
theorem u32_slice_ne_false {a b : Slice U32}
    (h : core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU32) a b =
      ok false) : a = b := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨equal, he, h⟩ := bind_eq_ok h
  change core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU32 a b = ok equal at he
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU32 a b
    (by intro x y; simp [core.cmp.impls.PartialEqU32.ne, WP.spec_ok])
  rw [he] at hs
  simp only [WP.spec_ok] at hs
  cases equal with
  | false => simp at h
  | true => exact hs.mp rfl

private theorem position_loop_found {T P : Type} (pred : core.ops.function.FnMut P T Bool) (state : P)
    (test : T → Bool) (pure : ∀ x, pred.call_mut state x = ok (test x, state)) :
    ∀ iter p index out, p = state → iter.i = index.val →
      StdModel.positionLoop (core.iter.traits.iterator.IteratorSliceIter T) pred iter p index = ok out →
      ∀ v, out.1 = some v → ∃ x, iter.slice.val[v.val]? = some x ∧ test x = true := by
  partial_induct StdModel.positionLoop
  intro rec ih iter p index out same aligned h v found
  subst same
  dsimp only at h
  obtain ⟨⟨item, rest⟩, hn, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hn
  split at hn
  · next hlt =>
    cases Result.ok_injective hn
    try dsimp! (config := {zeta := true, iota := true, proj := true}) at h
    simp only [pure, bind_ok] at h
    try dsimp! (config := {zeta := true, iota := true, proj := true}) at h
    have helem : iter.slice[iter.i]'hlt = iter.slice.val[iter.i]'hlt := rfl
    rw [helem] at h
    cases keep : test iter.slice.val[iter.i] with
    | true =>
      simp only [keep, ↓reduceIte] at h
      cases Result.ok_injective h
      cases found
      exact ⟨_, by rw [← aligned]; exact List.getElem?_eq_getElem _, keep⟩
    | false =>
      simp only [keep, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨nextIndex, hi, h⟩ := bind_eq_ok h
      have hv := UScalar.add_equiv index 1#usize
      rw [hi] at hv
      have hv : nextIndex.val = index.val + 1 := by simpa using hv.2.1
      exact ih _ _ _ _ rfl (by simp only; omega) h v found
  · cases Result.ok_injective hn
    try dsimp! (config := {zeta := true, iota := true, proj := true}) at h
    cases Result.ok_injective h
    cases found

private abbrev memberNameIterator :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorSliceIter inductive.Ind)
    inductive.ind_app.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0IndU32

private theorem collect_member_names_loop :
    ∀ iter acc out, alloc.vec.FromIteratorVec.iterToList memberNameIterator iter acc = ok out →
      out = acc.reverse ++ (iter.iter.slice.val.drop iter.iter.i).map (·.d.name) := by
  partial_induct alloc.vec.FromIteratorVec.iterToList
  intro rec ih iter acc out h
  dsimp only at h
  unfold core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
    StdModel.mapIterator StdModel.mapNext at h
  dsimp only at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next hbound =>
    simp only [bind_ok,
      inductive.ind_app.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0IndU32.call_mut] at h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    simp only [bind_ok] at h
    change rec ⟨{ iter.iter with i := iter.iter.i + 1 }, ()⟩
      (iter.iter.slice.val[iter.iter.i].d.name :: acc) = ok out at h
    have hi := ih _ _ _ h
    rw [List.drop_eq_getElem_cons hbound, List.map_cons]
    simpa [List.reverse_cons, List.append_assoc] using hi
  · simp only [bind_ok] at h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    simp only [bind_ok] at h
    cases Result.ok_injective h
    have hi : iter.iter.slice.val.length ≤ iter.iter.i := by scalar_tac
    simp [List.drop_eq_nil_iff.mpr hi]

private theorem member_names_spec {inds : Slice inductive.Ind} {names : alloc.vec.Vec U32}
    (h : core.iter.traits.iterator.Iterator.collect.default memberNameIterator
      (core.iter.traits.collect.FromIteratorVec U32) ⟨⟨inds, 0⟩, ()⟩ = ok names) :
    names.val = inds.val.map (·.d.name) := by
  unfold core.iter.traits.iterator.Iterator.collect.default
    core.iter.traits.collect.FromIteratorVec alloc.vec.FromIteratorVec.from_iter at h
  simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at h
  obtain ⟨list, collection, h⟩ := bind_eq_ok h
  have order := collect_member_names_loop _ _ _ collection
  split at h
  · cases Result.ok_injective h; simpa using order
  · simp at h

private theorem slice_to_vec_handles {s : Slice U32} {v}
    (h : alloc.slice.Slice.to_vec core.clone.CloneU32 s = ok v) : v.val = s.val := by
  unfold alloc.slice.Slice.to_vec at h
  obtain ⟨cloned, hc, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hs := Slice.clone_spec (s := s) (clone := core.clone.CloneU32.clone) (by intros; rfl)
  rw [hc, WP.spec_ok] at hs
  exact congrArg Slice.val hs.symm

private theorem forall₂_at {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {k : Nat} {x : α}, xs[k]? = some x →
      ∃ y, ys[k]? = some y ∧ R x y
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hxy _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, hxy⟩
  | _, _, .cons _ rest, _ + 1, _, h => by
    simpa using forall₂_at rest (by simpa using h)

/-- The block's former records read as its member names, each with its declared index count. -/
def FormersRead (environment : env.Environment) (nindices : ConLeche.Name → Nat) (inds : Slice inductive.Ind)
    (names : List ConLeche.Name) : Prop :=
  List.Forall₂ (fun (ind : inductive.Ind) n =>
    (∃ nm, NameReads environment.name_keys ind.d.name nm ∧ n = ConLeche.Name.ofLeanName nm) ∧
      nindices n = ind.indices.val) inds.val names

/-- Under exact name interning, a handle reading a member name is a member's handle. -/
theorem FormersRead.memberHandles {environment nindices inds names}
    (injective : Levels.NamesInjective environment.name_keys) (formers : FormersRead environment nindices inds names) :
    ∀ n nm, NameReads environment.name_keys n nm → ConLeche.Name.ofLeanName nm ∈ names →
      ∃ ind ∈ inds.val, ind.d.name = n := by
  intro n nm nameRead member
  obtain ⟨ind, indMember, ⟨nm', indRead, same⟩, -⟩ := forall₂_mem_right formers member
  exact ⟨ind, indMember, injective _ _ _ _ indRead nameRead same.symm⟩

/-- Under exact name interning, the former records' name handles are exactly the handles reading member names. -/
theorem FormersRead.memberHandlesRead {environment nindices inds names} {handles : Slice U32}
    (injective : Levels.NamesInjective environment.name_keys) (formers : FormersRead environment nindices inds names)
    (data : handles.val = inds.val.map (·.d.name)) : MemberHandlesRead environment handles names := by
  intro n nm nameRead member
  obtain ⟨ind, indMember, same⟩ := formers.memberHandles injective n nm nameRead member
  rw [data]
  exact List.mem_map.mpr ⟨ind, indMember, same⟩

/-- **A recognized family application reads as one**: when `ind_app` returns member position `val` and index handles `args`, the expression reads as an application of that member at the block's levels and parameters to index arguments free of members, which the returned handles read as. -/
theorem ind_app_family {ck out : check.Checker} {e : U32} {inds : Slice inductive.Ind} {params levels : Slice U32}
    {val : Usize} {args : alloc.vec.Vec U32} {environment locals} {E : ConLeche.Expr}
    {names : List ConLeche.Name} {nindices : ConLeche.Name → Nat} {levelValues : List ConLeche.Level}
    {paramValues : List ConLeche.Expr}
    (nodes : ArenaWF ck.en.t.scope.nodes)
    (reading : ExprReads ck.en.t environment locals e E)
    (formers : FormersRead environment nindices inds names)
    (memberHandles : ∀ n nm, NameReads environment.name_keys n nm → ConLeche.Name.ofLeanName nm ∈ names →
      ∃ ind ∈ inds.val, ind.d.name = n)
    (levelReads : List.Forall₂ (LevelReads environment.name_keys ck.en.t.u.levels) levels.val levelValues)
    (paramReads : List.Forall₂ (ExprReads ck.en.t environment locals) params.val paramValues)
    (run : inductive.ind_app ck e inds params levels = ok (some (val, args), out)) :
    ∃ n indices, names[val.val]? = some n ∧ FamilyApp names nindices levelValues paramValues E n indices ∧
      List.Forall₂ (ExprReads ck.en.t environment locals) args.val indices := by
  unfold inductive.ind_app at run
  obtain ⟨⟨head, spineArgs⟩, spineCall, run⟩ := bind_eq_ok run
  obtain ⟨argsWF, headReading, argReadings⟩ := Terms.spine_spec nodes reading spineCall
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at run
  obtain ⟨node, nodeCall, run⟩ := bind_eq_ok run
  have stored : (arenaData ck.en.t.scope.nodes)[head.val]? = some node := by
    simpa using Terms.node_index nodeCall nodes
  cases node
  case Const constName universes =>
    dsimp only at run
    simp only [core.slice.Slice.iter, bind_ok] at run
    obtain ⟨⟨found, _⟩, positionCall, run⟩ := bind_eq_ok run
    cases found with
    | none => simp at run
    | some position =>
      have located := position_loop_found
        inductive.ind_app.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndBool constName
        (fun ind => decide (ind.d.name = constName)) (fun _ => rfl) _ _ _ _ rfl rfl positionCall position rfl
      obtain ⟨ind, indAt, indName⟩ := located
      have indName : ind.d.name = constName := by simpa using indName
      obtain ⟨universeSlice, universeCall, run⟩ := bind_eq_ok run
      have universeData : universeSlice.val = universeIds universes :=
        Terms.universe_args_slice universeCall
      obtain ⟨different, differentCall, run⟩ := bind_eq_ok run
      cases different with
      | true => simp at run
      | false =>
        have sameLevels : universeSlice = levels := u32_slice_ne_false differentCall
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨argSlice, argSliceCall, run⟩ := bind_eq_ok run
        have argData : argSlice.val = Terms.argsData spineArgs := arguments_slice argsWF argSliceCall
        obtain ⟨indRecord, indCall, run⟩ := bind_eq_ok run
        have indRecordAt : inds.val[position.val]? = some indRecord := by
          unfold Slice.index_usize at indCall
          split at indCall
          · simp at indCall
          · rename_i y found
            cases Result.ok_injective indCall
            simpa using found
        rw [indAt] at indRecordAt
        cases indRecordAt
        obtain ⟨count, countCall, run⟩ := bind_eq_ok run
        have countValue : count.val = params.val.length + ind.indices.val := by
          have hv := UScalar.add_equiv (Slice.len params) ind.indices
          rw [countCall] at hv
          simpa using hv.2.1
        by_cases lengthMismatch : Slice.len argSlice ≠ count
        · simp [lengthMismatch] at run
        · simp only [lengthMismatch, bne_iff_ne] at run
          have lengths : argSlice.val.length = params.val.length + ind.indices.val := by
            have := congrArg UScalar.val (not_not.mp lengthMismatch)
            simpa [countValue] using this
          simp only [↓reduceIte] at run
          obtain ⟨prefixSlice, prefixCall, run⟩ := bind_eq_ok run
          have prefixData := argument_prefix argsWF argSliceCall prefixCall
          obtain ⟨paramsDiffer, paramsCall, run⟩ := bind_eq_ok run
          cases paramsDiffer with
          | true => simp at run
          | false =>
            have sameParams : prefixSlice = params := u32_slice_ne_false paramsCall
            simp only [Bool.false_eq_true, ↓reduceIte, core.iter.traits.iterator.Iterator.map.default,
              bind_ok] at run
            obtain ⟨memberVec, namesCall, run⟩ := bind_eq_ok run
            have namesData := member_names_spec namesCall
            obtain ⟨suffixSlice, suffixCall, run⟩ := bind_eq_ok run
            have suffixData := argument_suffix argsWF argSliceCall suffixCall
            obtain ⟨⟨occurrence, _⟩, anyCall, run⟩ := bind_eq_ok run
            cases occurrence with
            | true => simp at run
            | false =>
              have calls := slice_any_false_calls _ (by
                intro state item verdict after call
                simp only [inductive.ind_app.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut] at call
                obtain ⟨_, _, call⟩ := bind_eq_ok call
                exact (congrArg Prod.snd (Result.ok_injective call)).symm) _ _ _ anyCall
              dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
              try simp only [Bool.false_eq_true, ↓reduceIte] at run
              obtain ⟨suffixAgain, suffixAgainCall, run⟩ := bind_eq_ok run
              have suffixAgainData := argument_suffix argsWF argSliceCall suffixAgainCall
              obtain ⟨vec, vecCall, run⟩ := bind_eq_ok run
              have vecData := slice_to_vec_handles vecCall
              simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at run
              obtain ⟨⟨rfl, rfl⟩, -⟩ := run
              generalize headValue : E.getAppFn = F at headReading
              obtain ⟨_, same, read⟩ := Terms.exprReads_node headReading
              cases Option.some.inj (stored.symm.trans same)
              cases read with
              | @const _ _ nm levelsRead nameRead universeReads =>
                have levelsEq : levelsRead = levelValues :=
                  forall₂_functional (r := LevelReads environment.name_keys ck.en.t.u.levels)
                    (fun h h' => LevelReads.functional h h') universeReads
                    (by rw [← universeData, sameLevels]; exact levelReads)
                subst levelsEq
                obtain ⟨n, nameAt, ⟨nm', nameRead', nameEq⟩, countEq⟩ := forall₂_at formers indAt
                rw [indName] at nameRead'
                cases NameReads.functional nameRead nameRead'
                subst nameEq
                have np : params.len.val = params.val.length := by simp
                generalize argsValue : E.getAppArgs = Xs at argReadings
                have prefixReads := List.forall₂_take params.val.length argReadings
                have suffixReads := List.forall₂_drop params.val.length argReadings
                rw [← np, ← prefixData, sameParams] at prefixReads
                have paramsEq : Xs.take params.val.length = paramValues :=
                  forall₂_functional (r := ExprReads ck.en.t environment locals)
                    (fun h h' => ExprReads.functional h h') prefixReads paramReads
                refine ⟨_, Xs.drop params.val.length, nameAt, ⟨List.mem_of_getElem? nameAt, ?_, ?_, ?_⟩, ?_⟩
                · have lengthXs := argReadings.length_eq
                  rw [← argData, lengths] at lengthXs
                  simp only [List.length_drop, ← lengthXs, countEq]
                  omega
                · rw [← apps_getApp E, headValue, argsValue, ← paramsEq, List.take_append_drop]
                · intro index member
                  obtain ⟨handle, handleMember, indexReading⟩ := forall₂_mem_right suffixReads member
                  have call := calls handle (by
                    rw [List.drop_zero, suffixData, np]
                    exact handleMember)
                  simp only [inductive.ind_app.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut] at call
                  obtain ⟨verdict, occCall, call⟩ := bind_eq_ok call
                  have : verdict = false := congrArg Prod.fst (Result.ok_injective call)
                  subst this
                  refine has_occ_false nodes ?_ occCall indexReading
                  intro handle' nm'' nameRead'' member''
                  obtain ⟨ind', indMember, indName'⟩ := memberHandles handle' nm'' nameRead'' member''
                  simp only [alloc.vec.Vec.deref, Slice.from_val, namesData]
                  exact List.mem_map.mpr ⟨ind', indMember, indName'⟩
                · rw [vecData, suffixAgainData, np]
                  exact suffixReads
  all_goals simp at run

end Kernel.Proof.Inductive
