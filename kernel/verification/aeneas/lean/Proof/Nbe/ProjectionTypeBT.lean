import Proof.Nbe.ProjectionParamsBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1000000000000000
set_option maxSynthPendingDepth 128

/-- Skipping the proposition test supplies the infer-only projection premise. -/
noncomputable def projectionPropBT (fs : Proof.Core.Functions) (self : nbe.Engine)
    (v : nbe.V) (check : Bool) :
    Result (Sum (nbe.Engine × Bool) (core.result.Result nbe.V nbe.Failure × nbe.Engine)) :=
  if check then do
    let (r, en) ← Proof.Core.is_prop_type fs self v
    match r with
    | .Ok b => ok (.inl (en, b))
    | .Err err => ok (.inr (.Err err, en))
  else ok (.inl (self, false))

/-- The structure proposition check retains both verdicts and every error. -/
theorem projectionProp_specBT {W names fs} (ih : CoreSpec W names fs)
    {self v check out G Δ V key o}
    (h : projectionPropBT fs self v check = ok out) (hi : Inv W G Δ names self)
    (hv : ReadsVal (Rd.ofEngine names self) v V) (hsc : ScopedBy key V)
    (hov : (G.handles.val v).Refines o) (hk : key Δ.depth) (hu : o.Allows Δ) :
    match out with
    | .inl (en, prop) => EnginePost W names G Δ self (.Ok (), en)
        (fun Δ' G' _ _ => AtOrigin G' o Δ' fun Δ'' =>
          Derives W Δ'' (.projProp (if check then .full else .io) V prop))
    | .inr out => EnginePost W names G Δ self out (fun _ _ _ _ => False) := by
  unfold projectionPropBT at h
  cases check with
  | false =>
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hi, EngineExtends.refl _,
      fun _ he => by cases he; exact fun _ _ _ _ _ => .projPropIO⟩
  | true =>
    obtain ⟨⟨r, en⟩, hc, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.is_prop_type self v _ hc G Δ V hi hv (hsc _ hk) (hov _ hu)
    cases r with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | Ok prop =>
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ he => by
        cases he
        exact ((hq1 prop rfl).restrict hov).mono fun _ hp => .projPropFull hp⟩

/-- Extracted application arguments inherit the spine's binder bound. -/
theorem appArgs_scopedBT {es As k} (h : appArgs es = some As)
    (hb : CElim.BelowAll k es) : ∀ A ∈ As, A.Below k := by
  induction es generalizing As with
  | nil => cases Option.some.inj h; simp
  | cons e es ih =>
    cases e with
    | proj => cases h
    | app A =>
      simp only [appArgs] at h
      obtain ⟨As', he, rfl⟩ := Option.map_eq_some_iff.mp h
      intro B hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hb.1
      · exact ih he hb.2 B hm

/-- Application argument extraction preserves the elimination count. -/
theorem appArgs_lengthBT {es As} (h : appArgs es = some As) : es.length = As.length := by
  induction es generalizing As with
  | nil => cases Option.some.inj h; rfl
  | cons ce es ih =>
    cases ce with
    | proj => cases h
    | app A =>
      obtain ⟨As', he, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [ih he]

/-- Pairwise list evidence can retain a property of every right-hand entry. -/
theorem forall2_enrichBT {α β : Type} {R : α → β → Prop} {Q : β → Prop} {xs ys}
    (h : List.Forall₂ R xs ys) (hq : ∀ y ∈ ys, Q y) :
    List.Forall₂ (fun a b => R a b ∧ Q b) xs ys := by
  induction h with
  | nil => exact .nil
  | cons h ht ih => exact .cons ⟨h, hq _ (by simp)⟩ (ih (fun y hy => hq y (by simp [hy])))

/-- Prefix extraction reads exactly the requested initial arguments. -/
theorem smallvec_prefArgsBT {args : smallvec.SmallVec (Array nbe.V 8#usize) nbe.V}
    {p : Std.Usize} {s : Slice nbe.V}
    (h : smallvec.SmallVec.Insts.CoreOpsIndexIndex.index
      (ArrayT8.Insts.SmallvecArray nbe.V) (core.slice.index.SliceIndexRangeToUsizeSlice nbe.V)
      args ⟨p⟩ = ok s) : s.val = args.data.val.take p.val := by
  simp only [smallvec.SmallVec.Insts.CoreOpsIndexIndex.index,
    core.slice.index.SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index] at h
  split at h
  · cases Result.ok_injective h
    simp [List.slice, alloc.vec.Vec.val]
  · simp at h

/-- Projection from a constant-headed type checks the structure shape and telescope. -/
noncomputable def projectionNamedBT (fs : Proof.Core.Functions) (self : nbe.Engine)
    (view : nbe.View) (s st : nbe.V) (n i : Std.U32) (check1 : Bool)
    (val : nbe.V) (sn ls sp : Std.U32) :
    Result (core.result.Result nbe.V nbe.Failure × nbe.Engine) := do
  if sn != n
  then
    let e ←
      core.convert.IntoFrom.into
        nbe.Failure.Insts.CoreConvertFromShared0Str (toStr
        "projection structure name mismatch")
    ok (core.result.Result.Err e, self)
  else
    let b ← nbe.View.has_projections view sp
    if b
    then
      let e ←
        core.convert.IntoFrom.into
          nbe.Failure.Insts.CoreConvertFromShared0Str (toStr
          "projection structure name mismatch")
      ok (core.result.Result.Err e, self)
    else
      let r1 ← nbe.View.decl view n
      match r1 with
      | core.result.Result.Ok val1 =>
        match val1.kind with
        | env.Kind.Inductive params indices ctors b1 reflexive nested v2 =>
          let i1 := alloc.vec.Vec.len ctors
          if i1 != 1#usize
          then
            let e ←
              core.convert.IntoFrom.into
                nbe.Failure.Insts.CoreConvertFromShared0Str (toStr
                "invalid structure projection")
            ok (core.result.Result.Err e, self)
          else
            let i2 ← nbe.View.spine_len view sp
            let i3 ← lift (UScalar.cast .Usize i2)
            let i4 ← params + indices
            if i3 != i4
            then
              let e ←
                core.convert.IntoFrom.into
                  nbe.Failure.Insts.CoreConvertFromShared0Str (toStr
                  "invalid structure projection")
              ok (core.result.Result.Err e, self)
            else
              let s1 : _root_.Sum _ ((core.result.Result nbe.V
                nbe.Failure) × _) ←
                projectionPropBT fs self val check1
              match s1 with
              | Sum.inl p =>
                let (self2, prop) := p
                let i5 ←
                  alloc.vec.Vec.index
                    (core.slice.index.SliceIndexUsizeSlice Std.U32) ctors
                    0#usize
                let (r2, self3) ← Proof.Core.const_type fs self2 i5 ls
                match r2 with
                | core.result.Result.Ok val2 =>
                  let v3 ← nbe.Engine.view self3
                  let type_args ← nbe.View.args v3 sp
                  let s2 ←
                    smallvec.SmallVec.Insts.CoreOpsIndexIndex.index
                      (ArrayT8.Insts.SmallvecArray nbe.V)
                      (core.slice.index.SliceIndexRangeToUsizeSlice
                      nbe.V) type_args { «end» := params }
                  let iter ←
                    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
                      s2
                  let s3 : _root_.Sum ((core.result.Result nbe.V
                    nbe.Failure) × nbe.Engine) (nbe.V × nbe.Engine) ←
                    Proof.Core.projection_type_loop0 fs iter self3 s st n i
                      check1 val sn ls sp params indices ctors
                      val1.name val1.params val1.ty params indices b1 reflexive nested v2
                      val1.unsafe_ val1.partial val1.identity prop (nbe.Ty.Value val2)
                      type_args s2 self.nodes self.meta self.env
                      view.nodes view.meta view.env self2.nodes self2.meta
                      self2.env self3.nodes self3.meta self3.env
                  match s3 with
                  | Sum.inl p1 => ok p1
                  | Sum.inr p1 =>
                    let (v4, e) := p1
                    ok (core.result.Result.Ok v4, e)
                | core.result.Result.Err _ => ok (r2, self3)
              | Sum.inr p => ok p
        | _ =>
          let e ←
            core.convert.IntoFrom.into
              nbe.Failure.Insts.CoreConvertFromShared0Str (toStr
              "projection from non-inductive")
          ok (core.result.Result.Err e, self)
      | core.result.Result.Err e => ok (core.result.Result.Err e, self)

/-- Structure-name, declaration-shape, arity, and telescope checks establish projection typing. -/
theorem projectionNamed_specBT {W names fs} (ih : CoreSpec W names fs)
    {self view s st n i check val sn ls sp out G Δ S us cls es key o}
    (h : projectionNamedBT fs self view s st n i check val sn ls sp = ok out)
    (hi : Inv W G Δ names self) (hview : nbe.Engine.view self = ok view)
    (hslot : (Rd.ofEngine names self).slotVal val = some (.Neutral (.Const sn ls cls) sp))
    (hnm : ∃ nm, Spec.CNameReads self.env sn nm)
    (hls : (Rd.ofEngine names self).LvlsReads ls us)
    (hes : Reads (Rd.ofEngine names self) .spine sp es)
    (hS : ReadsVal (Rd.ofEngine names self) s S) (hscS : ScopedBy key S)
    (hscV : ScopedBy key (.neutral (.const sn us cls) es))
    (hos : (G.handles.val s).Refines o) (hov : (G.handles.val val).Refines o)
    (hk : key Δ.depth) (hu : o.Allows Δ) :
    EnginePost W names G Δ self out (fun Δ' G' => ValOut key o (fun Δ'' D =>
      ProjTypeD W Δ'' (if check then .full else .io) S (.neutral (.const sn us cls) es) n i.val D) Δ' G') := by
  have hV : ReadsVal (Rd.ofEngine names self) val (.neutral (.const sn us cls) es) :=
    .neutral hslot (.const hnm hls) hes
  unfold projectionNamedBT at h
  split at h
  · obtain ⟨err, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hi, EngineExtends.refl _, fun _ h => by cases h⟩
  · rename_i hname
    have heq : sn = n := UScalar.eq_of_val_eq (by simpa using hname)
    subst sn
    obtain ⟨projs, _, h⟩ := bind_eq_ok h
    cases projs with
    | true =>
      obtain ⟨err, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hi, EngineExtends.refl _, fun _ h => by cases h⟩
    | false =>
      obtain ⟨decl, hd, h⟩ := bind_eq_ok h
      cases decl with
      | Err err =>
        simp only [] at h
        cases Result.ok_injective h
        exact ⟨G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hi, EngineExtends.refl _, fun _ h => by cases h⟩
      | Ok d =>
        obtain ⟨di, hdi, hkind⟩ := (declKind_of_worldBT W names) self view n d G Δ hview hd hi
        cases hdk : d.kind <;> simp only [hdk] at h <;> try (obtain ⟨err, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h; exact ⟨G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hi, EngineExtends.refl _, fun _ h => by cases h⟩)
        rename_i params indices ctors recursive reflexive nested all
        split at h
        · obtain ⟨err, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact ⟨G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hi, EngineExtends.refl _, fun _ h => by cases h⟩
        · rename_i hctors
          have hctorsLen : ctors.val.length = 1 := by simpa using hctors
          obtain ⟨len, hlength, h⟩ := bind_eq_ok h
          have hlength' := (spineLength_of_invBT W names) self view sp es len G Δ hview hlength hi hes
          obtain ⟨cast, hcast, h⟩ := bind_eq_ok h
          have hcast' : cast.val = len.val := by
            simpa only [U32.cast_Usize_val_eq] using (congrArg UScalar.val (Result.ok_injective hcast)).symm
          obtain ⟨sum, hsum, h⟩ := bind_eq_ok h
          have hsum' := UScalar.add_equiv params indices
          rw [hsum] at hsum'
          split at h
          · obtain ⟨err, _, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            exact ⟨G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hi, EngineExtends.refl _, fun _ h => by cases h⟩
          · rename_i harity
            have hsumEq : cast.val = sum.val := by simpa using harity
            obtain ⟨phase, hphase, h⟩ := bind_eq_ok h
            have hp := projectionProp_specBT ih hphase hi hV hscV hov hk hu
            cases phase with
            | inr out1 =>
              cases Result.ok_injective h
              obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hp
              exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun d hd => False.elim (hq1 d hd)⟩
            | inl phase =>
              rcases phase with ⟨en1, prop⟩
              obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hp
              obtain ⟨ctor, hctor, h⟩ := bind_eq_ok h
              have hctor' := vec_index hctor
              have hctors' : ctors.val = [ctor] := by
                cases hcs : ctors.val with
                | nil => simp [hcs] at hctorsLen
                | cons c cs =>
                  have hc : c = ctor := by simpa [hcs] using hctor'
                  subst c
                  have hcs' : cs = [] := List.length_eq_zero_iff.mp (by simpa [hcs] using hctorsLen)
                  simp [hcs, hcs']
              obtain ⟨⟨r2, en2⟩, hc2, h⟩ := bind_eq_ok h
              obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := ih.const_type en1 ctor ls _ hc2 G1 Δ1 us hi1 (hs1.lvls hls)
              have hg02 := hg1.trans hg2 hs1
              have hf02 := hf1.trans hf2
              have hs02 := hs1.trans hs2
              cases r2 with
              | Err err =>
                cases Result.ok_injective h
                exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ h => by cases h⟩
              | Ok t =>
                obtain ⟨T, hT, hscT, hot, hatT⟩ := hq2 t rfl
                obtain ⟨view2, hv2, h⟩ := bind_eq_ok h
                obtain ⟨args, ha, h⟩ := bind_eq_ok h
                obtain ⟨As, hAs, hreads⟩ := neutralArgs_of_invBT W names en2 view2 val (.Const n ls cls) sp es args G2 Δ2 hv2 ha hi2
                  (hs02.vals _ _ hslot) (hes.mono hs02)
                have hAsLen : As.length = params.val + indices.val := by
                  have hesLen := appArgs_lengthBT hAs
                  have hsumeq : sum.val = params.val + indices.val := hsum'.2.1
                  omega
                have hscArgs : ∀ A ∈ As, ScopedBy key A := fun A hA k hk =>
                  appArgs_scopedBT hAs (hscV k hk).2 A hA
                obtain ⟨prefArgs, hpref, h⟩ := bind_eq_ok h
                have hpref' := smallvec_prefArgsBT hpref
                obtain ⟨iter, hit, h⟩ := bind_eq_ok h
                simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at hit
                cases Result.ok_injective hit
                obtain ⟨res, hloop, h⟩ := bind_eq_ok h
                have hot' := hot.trans (LocalOrigin.Refines.independent o)
                have hargs' : List.Forall₂ (fun a A => ReadsVal (Rd.ofEngine names en2) a A ∧
                    ScopedBy key A ∧ (G2.handles.val a).Refines o) prefArgs.val (As.take params.val) := by
                  rw [hpref']
                  apply List.forall₂_take params.val
                  have hh := forall2_enrichBT hreads hscArgs
                  exact hh.imp (fun a A ⟨⟨ha, hoa⟩, hsc⟩ =>
                    ⟨ha, hsc, hoa.trans (by rw [hg02.valBT hV]; exact hov)⟩)
                obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := ih.projection_type_loop0 _ en2 s st n i check val n ls sp params indices ctors d.name d.params d.ty params indices recursive reflexive nested all d.unsafe_ d.partial d.identity prop (.Value t) args prefArgs self.nodes self.meta self.env view.nodes view.meta view.env en1.nodes en1.meta en1.env en2.nodes en2.meta en2.env res hloop
                  G2 Δ2 S key o (.value T) (As.take params.val) hi2 (hS.mono hs02) hscS
                  (by rw [hg02.valBT hS]; exact hos) (hf02.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf02)
                  (.value hT (fun k _ => hscT k trivial) hot') (by simpa using hargs') (hnm.imp fun _ h => hs02.cname h)
                have heq : projectionLoopResultBT res = out := by cases res <;> exact Result.ok_injective h
                subst out
                have hprop := ((hq1 () rfl).grow hg2.locals |>.grow hg3.locals).frameBT (hf2.trans hf3)
                have hconst := ((hatT.restrict (LocalOrigin.Refines.independent o)).grow hg3.locals).frameBT hf3
                refine ⟨G3, Δ3, hg02.trans hg3 hs02, hf02.trans hf3, hi3, hs02.trans hs3, fun d hd => ?_⟩
                obtain ⟨D, hD, hscD, hod, hatD⟩ := hq3 d hd
                refine ⟨D, hD, hscD, hod, fun Δ'' hc ho hp hs => ?_⟩
                obtain ⟨T0, U, hm, hiargs, T1, T2, P, hm', hfields, hw, hpi, hdom, hguard⟩ := hatD Δ'' hc ho hp hs
                cases hm
                cases hm'
                exact .projType .whnfRefl hAs hdi (hkind.trans hdk) hctors' hAsLen
                  (hprop Δ'' hc ho hp hs) (hconst Δ'' hc ho hp hs) hiargs hfields hw hpi hdom hguard

/-- Weak-head reduction of a structure type composes with its projection derivation. -/
theorem Derives.projType_whnfBT {W Δ g S T U n i D}
    (hw : WhnfD W Δ T U) (hp : ProjTypeD W Δ g S U n i D) :
    ProjTypeD W Δ g S T n i D := by
  cases hp with
  | projType h ha hd hk hc hl hp ht hi hf hw' hpi hdom hg =>
    exact .projType (hw.whnf_transBT h) ha hd hk hc hl hp ht hi hf hw' hpi hdom hg

/-- Projection typing validates the reduced structure shape and traverses its
constructor parameters and fields at the requested checking grade. -/
theorem projection_type_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    :
    Contract.projection_type W names (Proof.Core.body fs) := by
  intro self s st n i check out h G Δ S T hi hS hT hbS hbT huS huT
  dsimp only [Proof.Core.projection_type, Proof.Core.body] at h
  obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.whnf self st _ hc1 G Δ T hi hT hbT huT
  cases r1 with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
  | Ok v =>
    obtain ⟨V, hV, hscV, hov, hatV⟩ := hq1 v rfl
    obtain ⟨view, hvw, h⟩ := bind_eq_ok h
    obtain ⟨slot, hslot, h⟩ := bind_eq_ok h
    cases hV with
    | @neutral _ hd sp ch es hv hh hes =>
      obtain ⟨view', hvw', hv'⟩ := engine_view_val hv
      have hviewEq := Result.ok_injective (hvw.symm.trans hvw')
      subst view
      have hslotEq := Result.ok_injective (hslot.symm.trans hv')
      subst slot
      cases hh with
      | rigid ht =>
        obtain ⟨err, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
      | loc hl ht =>
        obtain ⟨err, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
      | @const sn ls cls us hnm hls =>
        let key : Nat → Prop := fun k => S.Below k ∧ T.Below k
        let o := G.pairOrigin s st
        have hu : o.Allows Δ := LocalOrigin.join_allows huS huT
        have hos : (G1.handles.val s).Refines o := by
          rw [hg1.valBT hS]
          exact LocalOrigin.Refines.join_left _ _
        have hov' : (G1.handles.val v).Refines o := hov.trans (LocalOrigin.Refines.join_right huS huT)
        change projectionNamedBT fs en1 view' s st n i check v sn ls sp = ok out at h
        obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := projectionNamed_specBT ih (key := key) (o := o) h hi1 hvw'
          hv hnm hls hes (hS.mono hs1) (fun _ hk => hk.1) (fun k hk => hscV k hk.2)
          hos hov' ⟨hf1.depth ▸ hbS, hf1.depth ▸ hbT⟩ (LocalOrigin.allows_frameBT hu hf1)
        have hwhnf := (((hatV.restrict (LocalOrigin.Refines.join_right huS huT)).grow hg2.locals)).frameBT hf2
        exact ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun d hd => by
          obtain ⟨D, hD, hscD, hod, hatD⟩ := hq2 d hd
          exact ⟨D, hD, hscD, hod, fun Δ'' hc ho hp hs =>
            (hwhnf Δ'' hc ho hp hs).projType_whnfBT (hatD Δ'' hc ho hp hs)⟩⟩
    | lam hv he =>
      obtain ⟨view', hvw', hv'⟩ := engine_view_val hv
      have hviewEq := Result.ok_injective (hvw.symm.trans hvw')
      subst view
      have hslotEq := Result.ok_injective (hslot.symm.trans hv')
      subst slot
      obtain ⟨err, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | pi hv he =>
      obtain ⟨view', hvw', hv'⟩ := engine_view_val hv
      have hviewEq := Result.ok_injective (hvw.symm.trans hvw')
      subst view
      have hslotEq := Result.ok_injective (hslot.symm.trans hv')
      subst slot
      obtain ⟨err, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | lamType hv hd he =>
      obtain ⟨view', hvw', hv'⟩ := engine_view_val hv
      have hviewEq := Result.ok_injective (hvw.symm.trans hvw')
      subst view
      have hslotEq := Result.ok_injective (hslot.symm.trans hv')
      subst slot
      obtain ⟨err, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | sort hv hl =>
      obtain ⟨view', hvw', hv'⟩ := engine_view_val hv
      have hviewEq := Result.ok_injective (hvw.symm.trans hvw')
      subst view
      have hslotEq := Result.ok_injective (hslot.symm.trans hv')
      subst slot
      obtain ⟨err, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | nat hv hn =>
      obtain ⟨view', hvw', hv'⟩ := engine_view_val hv
      have hviewEq := Result.ok_injective (hvw.symm.trans hvw')
      subst view
      have hslotEq := Result.ok_injective (hslot.symm.trans hv')
      subst slot
      obtain ⟨err, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | str hv =>
      obtain ⟨view', hvw', hv'⟩ := engine_view_val hv
      have hviewEq := Result.ok_injective (hvw.symm.trans hvw')
      subst view
      have hslotEq := Result.ok_injective (hslot.symm.trans hv')
      subst slot
      obtain ⟨err, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | unused hv =>
      obtain ⟨view', hvw', hv'⟩ := engine_view_val hv
      have hviewEq := Result.ok_injective (hvw.symm.trans hvw')
      subst view
      have hslotEq := Result.ok_injective (hslot.symm.trans hv')
      subst slot
      obtain ⟨err, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩

end Kernel.Proof.Nbe
