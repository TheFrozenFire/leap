import Layered.Check.Quotient
import Layered.Check.Instantiate

/-!
# The Quotient Package's `Eq` Check (`quotient.rs`: `check_eq`)

`check_eq` accepts only an `Eq` whose type is `{α : Sort u} → α → α → Prop` and whose constructor,
instantiated at `u`, has type `∀ {α : Sort u} (a : α), @Eq α a a`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### `bind` only replaces the term storage -/

theorem bind_loop1_scope (self : check.Checker) (e : env.Environment) (c : synthetic.Context)
    (s : nbe.Store) (v : alloc.vec.Vec U32) (v1 : alloc.vec.Vec (U32 × Option U32))
    (v2 : alloc.vec.Vec (U32 × U32)) (t1 t2 : table.Table nbe.V)
    (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool) (k : nbe.Known) (o : Option Bool)
    (b1 : Bool) (i1 i2 i3 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission) (b3 : Bool)
    (i4 : U32) (v4 : alloc.vec.Vec nbe.reduction.Evaluation) (o1 : Option U32) (b4 lambda : Bool) :
    ∀ (iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)) (t : term.Terms) (body : U32)
      (out : term.Terms × U32),
      check.Checker.bind_loop1 self iter t e c s v v1 v2 t1 t2 v3 i b k o b1 i1 i2 i3 b2 a b3 i4
        v4 o1 b4 body lambda = ok out → ScopeOnly t out.1 := by
  partial_induct check.Checker.bind_loop1
  intro loop ih iter t body out h
  obtain ⟨⟨o2, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o2 with
  | none => cases Result.ok_injective h; exact ScopeOnly.refl t
  | some v5 =>
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs1
    cases Result.ok_injective hs1
    simp only [lift, bind_ok] at h
    obtain ⟨n, _, h⟩ := bind_eq_ok h
    cases n with
    | Free i6 =>
      obtain ⟨⟨body1, t3⟩, haf, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨n1, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨body2, t4⟩, hnode, h⟩ := bind_eq_ok h
      exact ((abstract_free_scope haf).trans (terms_node_scope hnode)).trans (ih _ _ _ _ h)
    | _ => simp at h

theorem bind_loop0_scope (self : check.Checker) (e : env.Environment) (c : synthetic.Context)
    (s : nbe.Store) (v : alloc.vec.Vec U32) (v1 : alloc.vec.Vec (U32 × Option U32))
    (v2 : alloc.vec.Vec (U32 × U32)) (t1 t2 : table.Table nbe.V)
    (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool) (k : nbe.Known) (o : Option Bool)
    (b1 : Bool) (i1 i2 i3 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission) (b3 : Bool)
    (i4 : U32) (v4 : alloc.vec.Vec nbe.reduction.Evaluation) (o1 : Option U32) (b4 : Bool)
    (o2 : Option inductive.Gadgets) (lambda : Bool) (first last first1 last1 lo : U32) :
    ∀ (iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)) (t : term.Terms) (body : U32)
      (out : term.Terms × U32),
      check.Checker.bind_loop0 self iter t e c s v v1 v2 t1 t2 v3 i b k o b1 i1 i2 i3 b2 a b3 i4
        v4 o1 b4 o2 body lambda first last first1 last1 lo = ok out → ScopeOnly t out.1 := by
  partial_induct check.Checker.bind_loop0
  intro loop ih iter t body out h
  obtain ⟨⟨o3, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o3 with
  | none => cases Result.ok_injective h; exact ScopeOnly.refl t
  | some i5 =>
    obtain ⟨s1, _, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨t3, ty1⟩, hty1, h⟩ := bind_eq_ok h
    have h3 : ScopeOnly t t3 := by
      split at hty1
      · obtain ⟨_, _, hty1⟩ := bind_eq_ok hty1
        obtain ⟨⟨ty2, t4⟩, har, hty1⟩ := bind_eq_ok hty1
        cases Result.ok_injective hty1
        exact abstract_range_scope har
      · cases Result.ok_injective hty1; exact ScopeOnly.refl t
    obtain ⟨n1, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨body1, t4⟩, hnode, h⟩ := bind_eq_ok h
    exact (h3.trans (terms_node_scope hnode)).trans (ih _ _ _ _ h)

/-- `Checker::bind` replaces only the checker's term storage. -/
theorem checker_bind_scope {ck ck' : check.Checker} {vars : Slice U32} {body r : U32} {lambda : Bool}
    (h : check.Checker.bind ck vars body lambda = ok (r, ck')) :
    ∃ t' : term.Terms, ck' = { ck with en := { ck.en with t := t' } } ∧ ScopeOnly ck.en.t t' := by
  unfold check.Checker.bind at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  obtain ⟨o1, _, h⟩ := bind_eq_ok h
  obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
  cases sm with
  | inr p =>
    cases Result.ok_injective h
    split at hsm
    · simp at hsm
    · obtain ⟨s1, hs1, hsm⟩ := bind_eq_ok hsm
      split at hsm
      · simp at hsm
      · cases Result.ok_injective hsm
        split at hs1
        · simp at hs1
        · obtain ⟨bc, _, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · simp only [lift, bind_ok] at hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨⟨body1, t⟩, har, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨⟨t1, body2⟩, hl0, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs1
            exact ⟨t1, rfl, (abstract_range_scope har).trans
              (bind_loop0_scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                hl0)⟩
          · simp at hs1
  | inl _ =>
    obtain ⟨it, hit, h⟩ := bind_eq_ok h
    obtain ⟨rv, hrv, h⟩ := bind_eq_ok h
    obtain ⟨⟨t, body1⟩, hl1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨t, rfl, bind_loop1_scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl1⟩

theorem checker_local_scope {ck ck' : check.Checker} {ty h : U32} {val binder : Option U32}
    (hl : check.Checker.local ck ty val binder = ok (h, ck')) : ScopeOnly ck.en.t ck'.en.t := by
  unfold check.Checker.local at hl
  obtain ⟨⟨i, e⟩, hp, hl⟩ := bind_eq_ok hl
  obtain ⟨_, lv, _, rfl⟩ := push_local_spec hp
  cases binder with
  | none =>
    obtain ⟨⟨i1, t⟩, hn, hl⟩ := bind_eq_ok hl
    cases Result.ok_injective hl
    exact terms_node_scope hn
  | some b =>
    obtain ⟨_, _, hl⟩ := bind_eq_ok hl
    obtain ⟨⟨i1, t⟩, hn, hl⟩ := bind_eq_ok hl
    cases Result.ok_injective hl
    exact terms_node_scope hn

theorem constant_scope {t t' : term.Terms} {n i : U32} {us : Slice U32}
    (h : term.Terms.constant t n us = ok (i, t')) : ScopeOnly t t' := by
  unfold term.Terms.constant at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact terms_node_scope h

theorem apps_loop_scope :
    ∀ (iter : core.slice.iter.Iter U32) (t : term.Terms) (f : U32) (out : U32 × term.Terms),
      term.Terms.apps_loop iter t f = ok out → ScopeOnly t out.2 := by
  partial_induct term.Terms.apps_loop
  intro loop ih iter t f out h
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact ScopeOnly.refl t
  | some a =>
    obtain ⟨⟨f1, t1⟩, happ, h⟩ := bind_eq_ok h
    unfold term.Terms.app at happ
    exact (terms_node_scope happ).trans (ih _ _ _ _ h)

theorem apps_scope {t t' : term.Terms} {f i : U32} {args : Slice U32}
    (h : term.Terms.apps t f args = ok (i, t')) : ScopeOnly t t' := by
  unfold term.Terms.apps SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at h
  obtain ⟨iter, _, h⟩ := bind_eq_ok h
  exact apps_loop_scope _ _ _ _ h

/-! ### `check_eq` -/

/-- `Eq.{u} : {α : Sort u} → α → α → Prop`. -/
def eqTypeRaw (eu : U32) : RawTerm := .pi (.sort eu) (.pi (.bound 0) (.pi (.bound 1) (.sort 0#u32)))

/-- `Eq.refl.{u} : ∀ {α : Sort u} (a : α), @Eq α a a`. -/
def eqReflRaw (eq eu : U32) : RawTerm :=
  .pi (.sort eu) (.pi (.bound 0) (.app (.app (.app (.const eq [eu]) (.bound 1)) (.bound 0)) (.bound 0)))

/-- `check_eq` (`quotient.rs:99-126`): an accepted `Eq` has the canonical type, and its constructor's
type, with its universe parameters substituted by `eu`, is the canonical `Eq.refl` type. -/
theorem check_eq_sound {ck ck' : check.Checker} {eq eu : U32} {eqi eqc : env.Decl} {TI TC : RawTerm}
    {ueq : Lvl} (hok : StoreOK ck.en.t.u.levels ck.en.t.scope) (hw : LevelArenaWF ck.en.t.u.levels)
    (hinst : InstOK ck.en.t)
    (hti : RawTermDenotes (arenaCell ck.en.t.scope.nodes) eqi.ty TI)
    (htc : RawTermDenotes (arenaCell ck.en.t.scope.nodes) eqc.ty TC)
    (heu : LvlEval (arenaCell ck.en.t.u.levels) eu ueq)
    (h : quotient.check_eq ck eq eu eqi eqc = ok (.Ok (), ck')) :
    TI = eqTypeRaw eu ∧
      RawLvlMap (LevelSubst (arenaCell ck'.en.t.u.levels) eqc.params.val [ueq]) TC (eqReflRaw eq eu) ∧
      Grown ck ck' ∧ ArenaExtends ck.en.t.scope.nodes ck'.en.t.scope.nodes ∧
      ArenaExtends ck.en.t.u.levels ck'.en.t.u.levels ∧ StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧
      LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t := by
  unfold quotient.check_eq at h
  simp only [lift, bind_ok] at h
  have Q0 : QS ck.en.t ck.en.locals [(eqi.ty, TI), (eqc.ty, TC)] [] := by
    refine ⟨hok, fun p hp => ?_, fun p hp => ?_⟩
    · cases hp with
      | head => exact hti
      | tail _ hp => cases hp with
        | head => exact htc
        | tail _ hp => cases hp
    · cases hp
  obtain ⟨⟨srt, t⟩, h1, h⟩ := bind_eq_ok h
  have Q1 := qs_node (n := .Sort eu) (r := .sort eu) Q0 rfl h1
  have S1 := terms_node_scope h1
  have E1 := (terms_node_store_ok (node := .Sort eu) (r := .sort eu) Q0.ok rfl h1).2.1
  obtain ⟨⟨prop, t1⟩, h2, h⟩ := bind_eq_ok h
  have Q2 := qs_node (n := .Sort 0#u32) (r := .sort 0#u32) Q1 rfl h2
  have S2 := S1.trans (terms_node_scope h2)
  have E2 := E1.trans (terms_node_store_ok (node := .Sort 0#u32) (r := .sort 0#u32) Q1.ok rfl h2).2.1
  obtain ⟨⟨a, ck1⟩, h3, h⟩ := bind_eq_ok h
  obtain ⟨x0, hx0, hl1, Q3, G3, e3⟩ := qs_local (ck := { ck with en := { ck.en with t := t1 } }) Q2 (by qmem) h3
  have S3 := S2.trans (checker_local_scope h3)
  have E3 := E2.trans e3
  obtain ⟨⟨x, ck2⟩, h4, h⟩ := bind_eq_ok h
  obtain ⟨x1, hx1, hl2, Q4, G4, e4⟩ := qs_local (ck := ck1) Q3 (by qmem) h4
  have S4 := S3.trans (checker_local_scope h4)
  obtain ⟨⟨y, ck3⟩, h5, h⟩ := bind_eq_ok h
  obtain ⟨x2, hx2, hl3, Q5, G5, e5⟩ := qs_local (ck := ck2) Q4 (by qmem) h5
  have S5 := S4.trans (checker_local_scope h5)
  obtain ⟨⟨expEq, ck4⟩, h6, h⟩ := bind_eq_ok h
  obtain ⟨hl4, Q6, G6, e6⟩ := qs_bind (ck := ck3)
    (xs := [(x0, .sort eu), (x1, .free x0), (x2, .free x0)]) Q5
    (by simp only [to_slice_make_val]; exact .cons (by qmem) (.cons (by qmem) (.cons (by qmem) .nil)))
    (by simp) (by qmem) h6
  obtain ⟨tb, hck4, S6'⟩ := checker_bind_scope h6
  have S6 : ScopeOnly ck.en.t ck4.en.t := by rw [hck4]; exact S5.trans S6'
  have E6 := ((E3.trans e4).trans e5).trans e6
  have e0 : x0.val = ck.en.locals.val.length := hx0
  have f1 : ck1.en.locals.val.length = ck.en.locals.val.length + 1 := hl1
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  unfold term.Terms.same_structure at hb
  obtain ⟨s6, hs6, hb⟩ := bind_eq_ok hb
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs6
  cases Result.ok_injective hs6
  split at h
  · rename_i hbt
    have hTI := same_true _ Q6.ok.terms.nodesWF _ _ _ hb hbt _ _ (Q6.raws _ (List.Mem.head _))
      (Q6.raws (eqi.ty, TI) (by qmem))
    obtain ⟨⟨ef, t2⟩, h8, h⟩ := bind_eq_ok h
    have Q8 := qs_constant Q6 h8
    obtain ⟨⟨et, t3⟩, h9, h⟩ := bind_eq_ok h
    have Q9 := qs_apps Q8 (by qmem)
      (by simp only [to_slice_make_val]
          exact .cons (by qmem) (.cons (by qmem) (.cons (by qmem) .nil))) h9
    have S9 := (S6.trans (constant_scope h8)).trans (apps_scope h9)
    have hargs : List.Forall₂ (RawTermDenotes (arenaCell t2.scope.nodes))
        (Array.to_slice (Array.make 3#usize [a, x, x])).val [.free x0, .free x1, .free x1] := by
      simp only [to_slice_make_val]
      exact .cons (Q8.raws (a, .free x0) (by qmem)) (.cons (Q8.raws (x, .free x1) (by qmem))
        (.cons (Q8.raws (x, .free x1) (by qmem)) .nil))
    have E9 := (E6.trans (constant_store_ok Q6.ok h8).2.1).trans
      (apps_store_ok Q8.ok (Q8.raws _ (List.Mem.head _)) hargs h9).2.1
    obtain ⟨⟨expC, ck5⟩, h10, h⟩ := bind_eq_ok h
    obtain ⟨_, Q10, G10, e10⟩ := qs_bind (ck := { ck4 with en := { ck4.en with t := t3 } })
      (xs := [(x0, .sort eu), (x1, .free x0)]) Q9
      (by simp only [to_slice_make_val]; exact .cons (by qmem) (.cons (by qmem) .nil)) (by simp)
      (by qmem) h10
    obtain ⟨tb5, hck5, S10'⟩ := checker_bind_scope h10
    have S10 : ScopeOnly ck.en.t ck5.en.t := by rw [hck5]; exact S9.trans S10'
    have E10 : ArenaExtends ck.en.t.scope.nodes ck5.en.t.scope.nodes := E9.trans e10
    have hu5 : ck5.en.t.u = ck.en.t.u := by rw [S10]
    obtain ⟨⟨actual, t4⟩, h11, h⟩ := bind_eq_ok h
    have hvals : List.Forall₂ (LvlEval (arenaCell ck5.en.t.u.levels)) (Array.to_slice (Array.make 1#usize [eu])).val [ueq] := by
      rw [to_slice_make_val, hu5]; exact .cons heu .nil
    obtain ⟨hx11, hxl11, hok11, hw11, hi11, hr11⟩ := instantiate_levels_ok Q10.ok (by rw [hu5]; exact hw)
      hvals (hinst.scope_grow S10 E10) h11
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    split at h
    · rename_i hb1t
      cases Result.ok_injective h
      obtain ⟨raw', hraw', hmap⟩ := hr11 TC (Q10.raws (eqc.ty, TC) (by qmem))
      have hEq := same_true _ hok11.terms.nodesWF _ _ _ (by
        unfold term.Terms.same_structure at hb1
        obtain ⟨s7, hs7, hb1⟩ := bind_eq_ok hb1
        unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs7
        cases Result.ok_injective hs7
        exact hb1) hb1t _ _ ((Q10.raws _ (List.Mem.head _)).mono hx11) hraw'
      have G : Grown ck ck5 :=
        ((((((Grown.refl ck).withT t1).trans G3).trans G4).trans G5).trans G6 |>.withT t3).trans G10
      refine ⟨?_, ?_, G.withT t4, E10.trans hx11, by rw [← hu5]; exact hxl11, hok11, hw11, hi11⟩
      · simp only at hTI
        rw [← hTI]; unfold eqTypeRaw; qclose
      · have hp : (alloc.vec.Vec.deref eqc.params).val = eqc.params.val := by
          simp [alloc.vec.Vec.deref, Slice.from_val]
        rw [hp, ← hEq] at hmap
        convert hmap using 1
        unfold eqReflRaw; qclose
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h

#print axioms check_eq_sound

end Layered.Check
