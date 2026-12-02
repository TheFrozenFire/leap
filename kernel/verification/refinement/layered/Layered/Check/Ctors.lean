import Layered.Check.TypeFormers

/-!
# Constructors of an Inductive Block (`inductive.rs`: `check_ctors`)

`check_ctor_loop` checks a constructor's return type after its telescope: every index argument is
independent of the recursive fields, and the constructor's metadata names its family, its arity and
its position.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem opt_ne_false {o : Option U32} {x : U32}
    (h : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption (core.cmp.PartialEqShared core.cmp.PartialEqU32)) o
      (some x) = ok false) : o = some x := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  have hc' : c = true := by simpa using (Result.ok_injective h)
  subst hc'
  cases o <;> simp_all [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqU32.eq]

theorem core_slice_get_eq {α : Type} {s : Slice α} {i : Usize} {o : Option α}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = ok o) : o = s.val[i.val]? := by
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice at h
  dsimp only at h
  unfold core.slice.index.Usize.get at h
  exact (Result.ok_injective h).symm

/-- `inductive::check_ctor` loop (`inductive.rs:1361-1375`): an accepted walk over the index arguments
leaves the checker unchanged; each index is independent of the recursive fields, and the family at
`idx` owns the constructor at its position with the declared number of fields. -/
theorem check_ctor_loop_ok (inds : Slice inductive.Ind) :
    ∀ (ck : check.Checker) (c : inductive.Ctor) (result : U32) (fields : inductive.Fields) (np : Usize)
      (reflexive : Bool) (rf opened : alloc.vec.Vec U32) (shapes : alloc.vec.Vec (Option (U32 × Usize)))
      (values : alloc.vec.Vec U32) (ty : U32) (count idx : Usize) (indices : alloc.vec.Vec U32)
      (iter : core.slice.iter.Iter U32) (i : inductive.Ind) (s : Slice expr_ast.Node)
      (s1 : Slice scope_backend.Meta) (e : env.Environment) (c1 : synthetic.Context)
      (s2 : Slice expr_ast.Node) (s3 : Slice scope_backend.Meta) (e1 : env.Environment)
      (c2 : synthetic.Context)
      (out : _root_.Sum ((core.result.Result (Bool × (alloc.vec.Vec (Option (U32 × Usize))))
        (error_ast.Error error.Diagnostic)) × check.Checker) (Bool × check.Checker)),
      inductive.check_ctor_loop inds ck c result fields np reflexive rf opened shapes values ty count idx
        indices iter i s s1 e c1 s2 s3 e1 c2 = ok out →
      TermStoreOK ck.en.t.u.levels ck.en.t.scope →
      (∀ x ∈ sliceRest iter, x.val < arenaLen ck.en.t.scope.nodes) →
      ∀ b ck', out = .inr (b, ck') →
        ck' = ck ∧ b = reflexive ∧
        (∀ x ∈ sliceRest iter, ∀ raw, RawTermDenotes (arenaCell ck.en.t.scope.nodes) x raw →
          ∀ y ∈ rf.val, ∀ j, arenaCell ck.en.t.scope.nodes y.val = some (.Free j) → ¬ FreeIn j raw) ∧
        ∃ i1, inds.val[idx.val]? = some i1 ∧ i1.d.name = c.induct ∧ np.val ≤ count.val ∧
          count.val - np.val = c.fields.val ∧ i1.ctors.val[c.index.val]? = some c.d.name := by
  partial_induct inductive.check_ctor_loop
  intro loop ih ck c result fields np reflexive rf opened shapes values ty count idx indices iter i s s1 e c1
    s2 s3 e1 c2 out h0 hok hlt b ck' hout
  obtain ⟨⟨o, iter1⟩, hnext, hA⟩ := bind_eq_ok h0
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  obtain ⟨s4, hs4, hB⟩ := bind_eq_ok hA
  cases o with
  | none =>
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho; simp at ho
    obtain ⟨i1, hi1, hC⟩ := bind_eq_ok hs4
    obtain ⟨s5, hs5, hD⟩ := bind_eq_ok hC
    cases s5 with
    | inl _ =>
      obtain ⟨_, _, hD'⟩ := bind_eq_ok hD
      cases Result.ok_injective hD'
      cases Result.ok_injective hB
      cases hout
    | inr p =>
      cases Result.ok_injective hD
      cases Result.ok_injective hB
      cases hout
      split at hs5
      · cases Result.ok_injective hs5
      · rename_i hname
        obtain ⟨s6, hs6, hE⟩ := bind_eq_ok hs5
        cases s6 with
        | inl _ => cases Result.ok_injective hE
        | inr p' =>
          cases Result.ok_injective hE
          split at hs6
          · cases Result.ok_injective hs6
          · rename_i hcnt
            obtain ⟨i2, hi2, hF⟩ := bind_eq_ok hs6
            obtain ⟨s7, hs7, hG⟩ := bind_eq_ok hF
            cases s7 with
            | inl _ => cases Result.ok_injective hG
            | inr p'' =>
              cases Result.ok_injective hG
              split at hs7
              · cases Result.ok_injective hs7
              · rename_i hfld
                obtain ⟨o1, ho1, hH⟩ := bind_eq_ok hs7
                obtain ⟨bb, hbb, hI⟩ := bind_eq_ok hH
                cases bb with
                | true => cases Result.ok_injective hI
                | false =>
                  cases Result.ok_injective hI
                  have hge : np.val ≤ count.val := Nat.le_of_not_lt hcnt
                  have hi2v := usize_sub_val hi2 hge
                  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hname hfld
                  refine ⟨rfl, rfl, fun x hx => (by rw [hnil] at hx; cases hx), i1, ?_, hname, hge, ?_, ?_⟩
                  · rw [← slice_index_usize_eq hi1]
                  · rw [← hi2v, hfld]
                  · rw [← opt_ne_false hbb]
                    rw [core_slice_get_eq ho1]
                    simp [alloc.vec.Vec.deref]
  | some index =>
    have hrest' : sliceRest iter = index :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho; simp at ho
      | cons y ys => rw [hr] at ho hrest; simp at ho hrest; rw [ho, hrest]
    obtain ⟨r, hr, hC⟩ := bind_eq_ok hs4
    obtain ⟨r1, hr1, hD⟩ := bind_eq_ok hC
    unfold core.result.Result.map_err at hr1
    cases r with
    | Err _ =>
      obtain ⟨_, _, hr1'⟩ := bind_eq_ok hr1
      cases Result.ok_injective hr1'
      obtain ⟨_, _, hD'⟩ := bind_eq_ok hD
      cases Result.ok_injective hD'
      cases Result.ok_injective hB
      cases hout
    | Ok u =>
      cases Result.ok_injective hr1
      cases Result.ok_injective hD
      have hlt0 : index.val < arenaLen ck.en.t.scope.nodes := hlt index (by rw [hrest']; exact List.mem_cons_self)
      obtain ⟨rawi, hrawi⟩ := hok.decodes index hlt0
      have hind := independent_sound hok hrawi hr
      obtain ⟨rfl, rfl, hall, hmeta⟩ := ih ck c result fields np reflexive rf opened shapes values ty count idx
        indices iter1 i s s1 e c1 s2 s3 e1 c2 out hB hok
        (fun x hx => hlt x (by rw [hrest']; exact List.mem_cons_of_mem _ hx)) b ck' hout
      refine ⟨rfl, rfl, fun x hx raw hraw => ?_, hmeta⟩
      rw [hrest'] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · have := RawTermDenotes.functional hraw hrawi
        subst this
        simpa [alloc.vec.Vec.deref] using hind
      · exact hall x hx raw hraw

end Layered.Check
