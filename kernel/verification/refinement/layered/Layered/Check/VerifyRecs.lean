import Layered.Check.SuppliedRecs
import Layered.Check.RecursorDeclarations
import Layered.Check.MinorPremise
import Layered.Check.GenerateInnerOk

/-!
# Verifying Supplied Recursors (`inductive.rs:1878-2018`)

`verify_rec` matches a supplied recursor with the generated one of the same name, checks that their
metadata and rule shapes agree, instantiates the supplied type and rule right-hand sides at the
generated parameter levels, and compares the results with the generated ones by `same_term`. An
accepted record therefore reads, up to the positional renaming of the universe parameters, as the
generated recursor: its raw type and right-hand sides are the generated ones up to `LevelSubst`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `verify_rec`'s instantiation of the supplied rule right-hand sides (`inductive.rs:1997-1999`): each
remaining rule's right-hand side gets a handle reading as it with the parameters `v` substituted by the
levels `us` denote. -/
theorem verify_rec_rhss_ok (v us : alloc.vec.Vec U32) (vals : List Lvl) :
    ∀ (iter : core.slice.iter.Iter env.Rule) (i : parse.Input) (rhss : alloc.vec.Vec U32)
      (out : parse.Input × alloc.vec.Vec U32),
      inductive.verify_rec_loop0_loop0 iter i v us rhss = Result.ok out →
      StoreOK i.t.u.levels i.t.scope → LevelArenaWF i.t.u.levels → InstOK i.t →
      List.Forall₂ (LvlEval (arenaCell i.t.u.levels)) us.val vals →
      out.1 = { i with t := out.1.t } ∧
      ArenaExtends i.t.scope.nodes out.1.t.scope.nodes ∧ ArenaExtends i.t.u.levels out.1.t.u.levels ∧
      StoreOK out.1.t.u.levels out.1.t.scope ∧ LevelArenaWF out.1.t.u.levels ∧ InstOK out.1.t ∧
      ∃ new, out.2.val = rhss.val ++ new ∧
        List.Forall₂ (fun (r : env.Rule) (h : U32) => ∀ raw, RawTermDenotes (arenaCell i.t.scope.nodes) r.rhs raw →
          ∃ raw', RawTermDenotes (arenaCell out.1.t.scope.nodes) h raw' ∧
            RawLvlMap (LevelSubst (arenaCell out.1.t.u.levels) v.val vals) raw raw') (sliceRest iter) new := by
  partial_induct inductive.verify_rec_loop0_loop0
  intro loop ih iter i rhss out h hok hlw hinst hus
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    cases Result.ok_injective h
    have hnil : sliceRest iter = [] := List.head?_eq_none_iff.mp ho1.symm
    rw [hnil]
    exact ⟨rfl, ArenaExtends.refl _, ArenaExtends.refl _, hok, hlw, hinst, [], by simp, .nil⟩
  | some a =>
    simp only at h
    obtain ⟨⟨i1, t⟩, hinsta, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨rhss1, hpush, h⟩ := bind_eq_ok h
    obtain ⟨hxN, hxL, hok1, hlw1, hinst1, hraw⟩ :=
      instantiate_levels_ok hok hlw (by rw [vec_deref_val]; exact hus) hinst hinsta
    obtain ⟨hout, hxN2, hxL2, hok2, hlw2, hinst2, new, hnew, hF⟩ :=
      ih iter1 { i with t := t } rhss1 out h hok1 hlw1 hinst1 (hus.imp fun _ _ hl => hl.mono hxL)
    have hcons : sliceRest iter = a :: sliceRest iter1 := by
      rw [hrest]; exact (List.cons_head?_tail ho1.symm).symm
    refine ⟨hout, hxN.trans hxN2, hxL.trans hxL2, hok2, hlw2, hinst2, i1 :: new, ?_, ?_⟩
    · rw [hnew, Layered.Nbe.vec_push hpush]; simp
    · rw [hcons]
      refine .cons (fun raw hr => ?_) (hF.imp fun r h' hr' raw hr => hr' raw (hr.mono hxN))
      obtain ⟨raw', hr', hmap⟩ := hraw raw hr
      rw [vec_deref_val] at hmap
      exact ⟨raw', hr'.mono hxN2, hmap.mono fun l l' hl => hl.mono hxL2⟩

#print axioms verify_rec_rhss_ok

/-- `verify_rec`'s comparison of the instantiated right-hand sides with the generated rules
(`inductive.rs:2008-2016`): each remaining pair reads to the same raw term. -/
theorem verify_rec_rules_same (i : parse.Input) (i1 : U32) (v : alloc.vec.Vec U32) (i2 : U32)
    (ap ai am an : Usize) (rules : alloc.vec.Vec env.Rule) (ak : Bool) (i3 : U32) (b b1 : Bool)
    (o : Option (alloc.sync.Arc env.Identity)) (v1 : alloc.vec.Vec U32) (i4 : U32) (v2 : alloc.vec.Vec U32)
    (i5 : U32) (ep ei em en : Usize) (er : alloc.vec.Vec env.Rule) (ek : Bool) (i6 : U32) (b2 b3 : Bool)
    (o1 : Option (alloc.sync.Arc env.Identity)) (us : alloc.vec.Vec U32) (actual_ty : U32)
    (rhss : alloc.vec.Vec U32) (s : Slice U32) (s1 : Str) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter U32) (core.slice.iter.Iter env.Rule))
      (seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global)
      (out : _root_.Sum parse.Input (error_ast.Error error.Diagnostic)),
      inductive.verify_rec_loop0_loop1 iter i i1 v i2 ap ai am an rules ak i3 b b1 o v1 i4 v2 i5 ep ei em en er ek
        i6 b2 b3 o1 us actual_ty rhss seen s s1 = Result.ok out →
      ∀ i', out = .inl i' → InMemoryArenaWF i.t.scope.nodes → SameSeen (arenaCell i.t.scope.nodes) seen →
      i' = i ∧ ∀ p ∈ (sliceRest iter.fst).zip (sliceRest iter.snd), ∀ ra rb,
        RawTermDenotes (arenaCell i.t.scope.nodes) p.1 ra →
        RawTermDenotes (arenaCell i.t.scope.nodes) p.2.rhs rb → ra = rb := by
  partial_induct inductive.verify_rec_loop0_loop1
  intro loop ih iter seen out h i' hout hw hS
  subst hout
  obtain ⟨⟨o2, iter1⟩, hnext, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases zip_slice_next hnext with ⟨rfl, hemp⟩ | ⟨rhs, e, rfl, hfst, hsnd⟩
  · simp only at h
    cases Result.ok_injective h
    have hz : (sliceRest iter.fst).zip (sliceRest iter.snd) = [] := by
      rcases hemp with he | he <;> rw [he] <;> simp
    rw [hz]
    exact ⟨rfl, fun _ hp => by cases hp⟩
  · simp only at h
    obtain ⟨⟨b4, seen1⟩, hst, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hS1, hsame⟩ := same_term_ok i.t rhs e.rhs seen _ hst hw hS
    split at h
    · rename_i hb4
      obtain ⟨hi', hall⟩ := ih iter1 seen1 _ h i' rfl hw hS1
      refine ⟨hi', fun p hp => ?_⟩
      rw [hfst, hsnd, List.zip_cons_cons] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hsame hb4
      · exact hall p hp
    · unwind h
      all_goals simp at h

#print axioms verify_rec_rules_same

end Layered.Check
