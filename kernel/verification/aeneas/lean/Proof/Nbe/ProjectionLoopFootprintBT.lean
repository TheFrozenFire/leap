import Proof.Nbe.ProjectionHelperFootprintBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1000000000000000
set_option maxSynthPendingDepth 128

/-- Projection traversal preserves the subject, pending type and argument prefixes. -/
def ProjectionFieldsFootprintContractBT (W : World) (names : verified_arena.Arena env.NameKey)
    (f : (iter : core.ops.range.Range Std.U32) →
      (self : nbe.Engine) →
      (s : nbe.V) →
      (st : nbe.V) →
      (n : Std.U32) →
      (i : Std.U32) →
      (check1 : Bool) →
      (st1 : nbe.V) →
      (sn : Std.U32) →
      (ls : nbe.List) →
      (sp : Std.U32) →
      (params : Std.Usize) →
      (indices : Std.Usize) →
      (ctors : alloc.vec.Vec Std.U32) →
      (i1 : Std.U32) →
      (v : alloc.vec.Vec Std.U32) →
      (i2 : Std.U32) →
      (params1 : Std.Usize) →
      (indices1 : Std.Usize) →
      (b : Bool) →
      (reflexive : Bool) →
      (nested : Std.Usize) →
      (v1 : alloc.vec.Vec Std.U32) →
      (b1 : Bool) →
      (b2 : Bool) →
      (identity : Option (alloc.sync.Arc env.Identity)) →
      (prop : Bool) →
      (ty : nbe.Ty) →
      (type_args : smallvec.SmallVec (Array nbe.V 8#usize) nbe.V) →
      (s1 : Slice expr_ast.Node) →
      (s2 : Slice scope_backend.Meta) →
      (e : env.Environment) →
      (s3 : Slice expr_ast.Node) →
      (s4 : Slice scope_backend.Meta) →
      (e1 : env.Environment) →
      (s5 : Slice expr_ast.Node) →
      (s6 : Slice scope_backend.Meta) →
      (e2 : env.Environment) →
      (s7 : Slice expr_ast.Node) →
      (s8 : Slice scope_backend.Meta) →
      (e3 : env.Environment) →
      (s9 : Slice expr_ast.Node) →
      (s10 : Slice scope_backend.Meta) →
      (e4 : env.Environment) →
      Result (_root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)
    (nbe.V × nbe.Engine))) : Prop :=
  ∀ iter self s st n i check1 st1 sn ls sp params indices ctors i1 v i2 params1 indices1 b reflexive nested v1 b1 b2 identity prop ty type_args s1 s2 e s3 s4 e1 s5 s6 e2 s7 s8 e3 s9 s10 e4 out,
    f iter self s st n i check1 st1 sn ls sp params indices ctors i1 v i2 params1 indices1 b reflexive nested v1 b1 b2 identity prop ty type_args s1 s2 e s3 s4 e1 s5 s6 e2 s7 s8 e3 s9 s10 e4 = ok out →
    ∀ G Δ S key o tc, Inv W G Δ names self →
      ReadsVal (Rd.ofEngine names self) s S → ScopedBy key S → (G.handles.val s).Refines o →
      key Δ.depth → o.Allows Δ →
      TyRepBT W G Δ (Rd.ofEngine names self) key o ty tc →
      iter.end = i → iter.start.val ≤ i.val →
      (∃ nm, Spec.CNameReads self.env n nm) →
      ∀ bound, StorePrefixInv W (Rd.ofEngine names self) → S.LocalPrefix W bound →
      TyPrefixBT W bound (Rd.ofEngine names self) ty →
      PrefixPost W names bound self (projectionLoopResultBT out)

/-- Projection traversal preserves the subject, pending type and argument prefixes. -/
def ProjectionParamsFootprintContractBT (W : World) (names : verified_arena.Arena env.NameKey)
    (f : (iter : core.slice.iter.Iter nbe.V) →
      (self : nbe.Engine) →
      (s : nbe.V) →
      (st : nbe.V) →
      (n : Std.U32) →
      (i : Std.U32) →
      (check1 : Bool) →
      (st1 : nbe.V) →
      (sn : Std.U32) →
      (ls : nbe.List) →
      (sp : Std.U32) →
      (params : Std.Usize) →
      (indices : Std.Usize) →
      (ctors : alloc.vec.Vec Std.U32) →
      (i1 : Std.U32) →
      (v : alloc.vec.Vec Std.U32) →
      (i2 : Std.U32) →
      (params1 : Std.Usize) →
      (indices1 : Std.Usize) →
      (b : Bool) →
      (reflexive : Bool) →
      (nested : Std.Usize) →
      (v1 : alloc.vec.Vec Std.U32) →
      (b1 : Bool) →
      (b2 : Bool) →
      (identity : Option (alloc.sync.Arc env.Identity)) →
      (prop : Bool) →
      (ty : nbe.Ty) →
      (type_args : smallvec.SmallVec (Array nbe.V 8#usize) nbe.V) →
      (s1 : Slice nbe.V) →
      (s2 : Slice expr_ast.Node) →
      (s3 : Slice scope_backend.Meta) →
      (e : env.Environment) →
      (s4 : Slice expr_ast.Node) →
      (s5 : Slice scope_backend.Meta) →
      (e1 : env.Environment) →
      (s6 : Slice expr_ast.Node) →
      (s7 : Slice scope_backend.Meta) →
      (e2 : env.Environment) →
      (s8 : Slice expr_ast.Node) →
      (s9 : Slice scope_backend.Meta) →
      (e3 : env.Environment) →
      Result (_root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)
    (nbe.V × nbe.Engine))) : Prop :=
  ∀ iter self s st n i check1 st1 sn ls sp params indices ctors i1 v i2 params1 indices1 b reflexive nested v1 b1 b2 identity prop ty type_args s1 s2 s3 e s4 s5 e1 s6 s7 e2 s8 s9 e3 out,
    f iter self s st n i check1 st1 sn ls sp params indices ctors i1 v i2 params1 indices1 b reflexive nested v1 b1 b2 identity prop ty type_args s1 s2 s3 e s4 s5 e1 s6 s7 e2 s8 s9 e3 = ok out →
    ∀ G Δ S key o tc As, Inv W G Δ names self →
      ReadsVal (Rd.ofEngine names self) s S → ScopedBy key S → (G.handles.val s).Refines o →
      key Δ.depth → o.Allows Δ →
      TyRepBT W G Δ (Rd.ofEngine names self) key o ty tc →
      List.Forall₂ (fun a A => ReadsVal (Rd.ofEngine names self) a A ∧
        ScopedBy key A ∧ (G.handles.val a).Refines o) (iter.slice.val.drop iter.i) As →
      (∃ nm, Spec.CNameReads self.env n nm) →
      ∀ bound, StorePrefixInv W (Rd.ofEngine names self) → S.LocalPrefix W bound →
      TyPrefixBT W bound (Rd.ofEngine names self) ty → (∀ A ∈ As, A.LocalPrefix W bound) →
      PrefixPost W names bound self (projectionLoopResultBT out)

/-- Field traversal preserves suspended instantiation, conditionally checks dependent
Prop fields, and checks the selected field's final domain. -/
theorem projection_type_loop0_loop0_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hunused : UnusedValueBT W names)
    (tyPi : TyPiFootprintContract W names (Proof.Core.ty_pi fs))
    (piApply : PiApplyFootprintContract W names (Proof.Core.pi_apply fs))
    (propType : ScalarFootprintContract W names (Proof.Core.is_prop_type fs))
    (loop : ProjectionFieldsFootprintContractBT W names (Proof.Core.projection_type_loop0_loop0 fs)) :
    ProjectionFieldsFootprintContractBT W names (Proof.Core.projection_type_loop0_loop0 (Proof.Core.body fs)) := by
  intro iter self s st n i check st1 sn ls sp params indices ctors i1 v i2 params1 indices1 b reflexive nested v1 b1 b2 identity prop ty type_args s1 s2 e s3 s4 e1 s5 s6 e2 s7 s8 e3 s9 s10 e4 out h G Δ S key o tc hi hS hscS hos hk hu ht hend hle hnm bound prefixes withinS withinTy
  dsimp only [Proof.Core.projection_type_loop0_loop0, Proof.Core.body] at h
  obtain ⟨⟨next, iter1⟩, hn, h⟩ := bind_eq_ok h
  have hnext := core.iter.range.IteratorRange.next_UScalar_spec
    (ty := .U32) (cloneInst := core.clone.CloneU32) (partialOrdInst := core.cmp.PartialOrdU32) (fun _ => rfl) (fun _ _ => rfl) iter
  rw [hn, WP.spec_ok] at hnext
  obtain ⟨hstart, hend1⟩ := hnext
  cases next with
  | none =>
    have heq : iter.start.val = i.val := by
      split at hstart
      · cases hstart.1
      · rename_i hge
        have he : iter.end.val = i.val := congrArg UScalar.val hend
        omega
    change projectionFinishBT fs self prop ty = ok out at h
    exact projectionFinish_footprint ih tyPi propType h hi ht hk hu prefixes withinTy
  | some f =>
    have hlt : iter.start.val < i.val := by
      split at hstart
      · have he := congrArg UScalar.val hend; omega
      · cases hstart.1
    have hstart' : f = iter.start ∧ iter1.start.val = iter.start.val + 1 := by
      simpa [show iter.start.val < iter.end.val by simpa [hend] using hlt] using hstart
    obtain ⟨rfl, hstep⟩ := hstart'
    obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
    obtain ⟨foot1, prefixes1, result1⟩ := ty_pi_state_footprint tyPi hc1 hi ht hk hu prefixes withinTy
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ty_pi_stateBT ih hc1 hi ht hk hu
    obtain ⟨r2, herr, h⟩ := bind_eq_ok h
    cases r1 with
    | Err err =>
      simp only [core.result.Result.map_err] at herr
      obtain ⟨err', _, herr⟩ := bind_eq_ok herr
      cases Result.ok_injective herr
      obtain ⟨res, hr, h⟩ := bind_eq_ok h
      dsimp only at hr
      obtain ⟨_, -, hr⟩ := bind_eq_ok hr
      cases Result.ok_injective hr
      cases Result.ok_injective h
      exact ⟨foot1, prefixes1, fun _ h => by cases h⟩
    | Ok p =>
      simp only [core.result.Result.map_err] at herr
      cases Result.ok_injective herr
      obtain ⟨P, hP, hscP, hop, hatP, hcap, hscTerms⟩ := hq1 p rfl
      obtain ⟨P', hP', withinP⟩ := result1 p rfl
      cases PiReadsBT.functional hP' hP
      obtain ⟨res, hr, h⟩ := bind_eq_ok h
      obtain ⟨⟨uses, en2⟩, hc2, hr⟩ := bind_eq_ok hr
      obtain ⟨hen2, hyes, hno⟩ := piUsesBinder_of_invBT W names en1 p uses en2 G1 Δ1 P hc2 hi1 hP
      subst en2
      obtain ⟨select, hselect, hr⟩ := bind_eq_ok hr
      change projectionSelectBT fs en1 p s n iter.start prop uses iter1 = ok select at hselect
      have hos1 : (G1.handles.val s).Refines o := by rw [hg1.valBT hS]; exact hos
      have hpick := projectionSelect_specBT ih hunused hselect hi1 hP hscP hop hcap hscTerms
        (hS.mono hs1) hscS hos1 (hf1.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf1) (hnm.imp fun _ h => hs1.cname h)
      have safePick := projectionSelect_footprint ih propType hunused hselect hi1 hP hscP hop hcap hscTerms
        (hS.mono hs1) hscS hos1 (hf1.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf1)
        (hnm.imp fun _ h => hs1.cname h) prefixes1 withinP withinS
      cases select with
      | inr errOut =>
        obtain ⟨res', hr', hr⟩ := bind_eq_ok hr
        cases Result.ok_injective hr'
        cases Result.ok_injective hr
        cases Result.ok_injective h
        obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := hpick
        exact ⟨foot1.trans safePick.1, safePick.2.1, fun d hd => False.elim (hq2 d hd)⟩
      | inl selected =>
        rcases selected with ⟨en2, it, a⟩
        obtain ⟨hit, G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := hpick
        subst it
        obtain ⟨A, hA, hscA, hoa, hatA⟩ := hq2 a rfl
        obtain ⟨foot2, prefixes2, result2⟩ := safePick
        obtain ⟨A', hA', withinA⟩ := result2 a rfl
        cases Reads.functional hA' hA
        obtain ⟨res', hr', hr⟩ := bind_eq_ok hr
        obtain ⟨⟨r3, en3⟩, hc3, hr'⟩ := bind_eq_ok hr'
        have hg02 := hg1.trans hg2 hs1
        have hf02 := hf1.trans hf2
        have hs02 := hs1.trans hs2
        have hop2 : (piOriginBT G2 p).Refines o := by rw [hP.originBT hg2]; exact hop
        obtain ⟨foot3, prefixes3, result3⟩ := pi_apply_state_footprint piApply hc3 hi2 (hP.monoBT hs2)
          hscP hop2 hA hscA hoa (hf02.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf02) prefixes2 withinP withinA
        obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := pi_apply_stateBT ih hc3 hi2 (hP.monoBT hs2)
          hscP hop2 hcap (hscTerms.frameBT hf2) hA hscA hoa (hf02.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf02)
        have hg03 := hg02.trans hg3 hs02
        have hf03 := hf02.trans hf3
        have hs03 := hs02.trans hs3
        cases r3 with
        | Err err =>
          cases Result.ok_injective hr'
          cases Result.ok_injective hr
          cases Result.ok_injective h
          exact ⟨(foot1.trans foot2).trans foot3, prefixes3, fun _ h => by cases h⟩
        | Ok ty' =>
          cases Result.ok_injective hr'
          cases Result.ok_injective hr
          obtain ⟨tc', ht', hatInst⟩ := hq3 ty' rfl
          obtain ⟨foot4, prefixes4, result4⟩ := loop iter1 en3 s st n i check st1 sn ls sp params indices ctors i1 v i2 params1 indices1 b reflexive nested v1 b1 b2 identity prop ty' type_args s1 s2 e s3 s4 e1 s5 s6 e2 s7 s8 e3 s9 s10 e4 out h G3 Δ3 S key o tc'
            hi3 (hS.mono hs03) hscS (by rw [hg03.valBT hS]; exact hos)
            (hf03.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf03) ht'
            (hend1.trans hend) (by omega) (hnm.imp fun _ h => hs03.cname h)
            bound prefixes3 withinS (result3 ty' rfl)
          exact ⟨((foot1.trans foot2).trans foot3).trans foot4, prefixes4, result4⟩

/-- Constructor parameter traversal retains the exact pending instantiation and
then starts field traversal at zero. -/
theorem projection_type_loop0_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (tyPi : TyPiFootprintContract W names (Proof.Core.ty_pi fs))
    (piApply : PiApplyFootprintContract W names (Proof.Core.pi_apply fs))
    (fields : ProjectionFieldsFootprintContractBT W names (Proof.Core.projection_type_loop0_loop0 fs))
    (loop : ProjectionParamsFootprintContractBT W names (Proof.Core.projection_type_loop0 fs)) :
    ProjectionParamsFootprintContractBT W names (Proof.Core.projection_type_loop0 (Proof.Core.body fs)) := by
  intro iter self s st n i check st1 sn ls sp params indices ctors i1 v i2 params1 indices1 b reflexive nested v1 b1 b2 identity prop ty type_args s1 s2 s3 e s4 s5 e1 s6 s7 e2 s8 s9 e3 out h G Δ S key o tc As hi hS hscS hos hk hu ht hargs hnm bound prefixes withinS withinTy withinArgs
  dsimp only [Proof.Core.projection_type_loop0, Proof.Core.body] at h
  obtain ⟨⟨next, iter1⟩, hn, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hn
  split at hn
  · rename_i hlt
    cases Result.ok_injective hn
    rw [List.drop_eq_getElem_cons (by simpa [Slice.len] using hlt)] at hargs
    cases hargs with
    | @cons a A rest As hA hAs =>
      obtain ⟨ha, hscA, hoa⟩ := hA
      obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
      obtain ⟨foot1, prefixes1, result1⟩ := ty_pi_state_footprint tyPi hc1 hi ht hk hu prefixes withinTy
      obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ty_pi_stateBT ih hc1 hi ht hk hu
      obtain ⟨r2, herr, h⟩ := bind_eq_ok h
      cases r1 with
      | Err err =>
        simp only [core.result.Result.map_err] at herr
        obtain ⟨err', _, herr⟩ := bind_eq_ok herr
        cases Result.ok_injective herr
        obtain ⟨res, hr, h⟩ := bind_eq_ok h
        dsimp only at hr
        obtain ⟨_, -, hr⟩ := bind_eq_ok hr
        cases Result.ok_injective hr
        cases Result.ok_injective h
        exact ⟨foot1, prefixes1, fun _ h => by cases h⟩
      | Ok p =>
        simp only [core.result.Result.map_err] at herr
        cases Result.ok_injective herr
        obtain ⟨P, hP, hscP, hop, hatP, hcap, hscTerms⟩ := hq1 p rfl
        obtain ⟨P', hP', withinP⟩ := result1 p rfl
        cases PiReadsBT.functional hP' hP
        obtain ⟨res, hr, h⟩ := bind_eq_ok h
        obtain ⟨⟨r3, en2⟩, hc2, hr⟩ := bind_eq_ok hr
        have hoa1 := hoa
        rw [← hg1.valBT ha] at hoa1
        obtain ⟨foot2, prefixes2, result2⟩ := pi_apply_state_footprint piApply hc2 hi1 hP hscP hop
          (ha.mono hs1) hscA hoa1 (hf1.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf1)
          prefixes1 withinP (withinArgs A (by simp))
        obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := pi_apply_stateBT ih hc2 hi1 hP hscP hop hcap hscTerms
          (ha.mono hs1) hscA hoa1 (hf1.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf1)
        have hg02 := hg1.trans hg2 hs1
        have hf02 := hf1.trans hf2
        have hs02 := hs1.trans hs2
        cases r3 with
        | Err err =>
          cases Result.ok_injective hr
          cases Result.ok_injective h
          exact ⟨foot1.trans foot2, prefixes2, fun _ h => by cases h⟩
        | Ok ty' =>
          cases Result.ok_injective hr
          obtain ⟨tc', ht', hatInst⟩ := hq2 ty' rfl
          obtain ⟨foot3, prefixes3, result3⟩ := loop _ en2 s st n i check st1 sn ls sp params indices ctors i1 v i2 params1 indices1 b reflexive nested v1 b1 b2 identity prop ty' type_args s1 s2 s3 e s4 s5 e1 s6 s7 e2 s8 s9 e3 out h
            G2 Δ2 S key o tc' As hi2 (hS.mono hs02) hscS
            (by rw [hg02.valBT hS]; exact hos) (hf02.depth ▸ hk)
            (LocalOrigin.allows_frameBT hu hf02) ht' (hAs.imp (fun a A ⟨ha, hsc, ho⟩ =>
              ⟨ha.mono hs02, hsc, by rw [hg02.valBT ha]; exact ho⟩)) (hnm.imp fun _ h => hs02.cname h)
            bound prefixes2 withinS (result2 ty' rfl) (fun A hA => withinArgs A (by simp [hA]))
          exact ⟨(foot1.trans foot2).trans foot3, prefixes3, result3⟩
  · rename_i hge
    cases Result.ok_injective hn
    have hempty : iter.slice.val.drop iter.i = [] := List.drop_eq_nil_iff.mpr (by simpa [Slice.len] using Nat.le_of_not_gt hge)
    rw [hempty] at hargs
    cases hargs
    obtain ⟨res, hc, h⟩ := bind_eq_ok h
    have hpost := fields ⟨0#u32, i⟩ self s st n i check st1 sn ls sp params indices ctors i1 v i2 params1 indices1 b reflexive nested v1 b1 b2 identity prop ty type_args s2 s3 e s4 s5 e1 s6 s7 e2 s8 s9 e3 self.nodes self.meta self.env res hc
      G Δ S key o tc hi hS hscS hos hk hu ht rfl (by simp) hnm
      bound prefixes withinS withinTy
    have heq : res = out := by cases res <;> exact Result.ok_injective h
    subst res
    exact hpost

end Kernel.Proof.Nbe
