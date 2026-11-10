import Proof.Nbe.ProjectionLoopFootprintBT
import Proof.Nbe.FamilyFootprint

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1000000000000000
set_option maxSynthPendingDepth 128

/-- Application-only spine extraction retains every argument's local prefix. -/
theorem appArgs_localPrefixBT {W es As bound} (read : appArgs es = some As)
    (within : CElim.LocalPrefixAll W bound es) : ∀ a ∈ As, a.LocalPrefix W bound := by
  induction es generalizing As with
  | nil => cases Option.some.inj read; simp
  | cons e es ih =>
    cases e with
    | proj => cases read
    | app a =>
      simp only [appArgs] at read
      obtain ⟨xs, tailRead, rfl⟩ := Option.map_eq_some_iff.mp read
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact within.1
      · exact ih tailRead within.2 b hb

/-- A conditional proposition test changes only local state within its operand's prefix. -/
theorem projectionProp_footprint {W names fs}
    (propType : ScalarFootprintContract W names (Proof.Core.is_prop_type fs))
    {self v check out G Δ V key o bound}
    (call : projectionPropBT fs self v check = ok out) (inv : Inv W G Δ names self)
    (read : ReadsVal (Rd.ofEngine names self) v V) (scope : ScopedBy key V)
    (origin : (G.handles.val v).Refines o) (depth : key Δ.depth) (usable : o.Allows Δ)
    (prefixes : StorePrefixInv W (Rd.ofEngine names self)) (within : V.LocalPrefix W bound) :
    LocalFootprint bound self (match out with | .inl p => p.1 | .inr p => p.2) ∧
    StorePrefixInv W (Rd.ofEngine names (match out with | .inl p => p.1 | .inr p => p.2)) := by
  unfold projectionPropBT at call
  cases check with
  | false => cases Result.ok_injective call; exact ⟨.refl _ _, prefixes⟩
  | true =>
    obtain ⟨⟨r, en⟩, tested, call⟩ := bind_eq_ok call
    have safe := propType self v _ tested G Δ V inv read (scope _ depth) (origin _ usable) bound prefixes within
    cases r <;> cases Result.ok_injective call <;> exact safe

/-- Structure-name, declaration-shape, arity, and telescope checks establish projection typing. -/
theorem projectionNamed_footprint {W names fs} (ih : CoreSpec W names fs)
    (propType : ScalarFootprintContract W names (Proof.Core.is_prop_type fs))
    (loop : ProjectionParamsFootprintContractBT W names (Proof.Core.projection_type_loop0 fs))
    {self view s st n i check val sn ls sp out G Δ S us cls es key o bound}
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
    StorePrefixInv W (Rd.ofEngine names self) → S.LocalPrefix W bound →
    (CVal.neutral (.const sn us cls) es).LocalPrefix W bound → PrefixPost W names bound self out := by
  intro prefixes withinS withinV
  have hV : ReadsVal (Rd.ofEngine names self) val (.neutral (.const sn us cls) es) :=
    .neutral hslot (.const hnm hls) hes
  unfold projectionNamedBT at h
  split at h
  · obtain ⟨err, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨.refl _ _, prefixes, fun _ h => by cases h⟩
  · rename_i hname
    have heq : sn = n := UScalar.eq_of_val_eq (by simpa using hname)
    subst sn
    obtain ⟨projs, _, h⟩ := bind_eq_ok h
    cases projs with
    | true =>
      obtain ⟨err, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨.refl _ _, prefixes, fun _ h => by cases h⟩
    | false =>
      obtain ⟨decl, hd, h⟩ := bind_eq_ok h
      cases decl with
      | Err err =>
        simp only [] at h
        cases Result.ok_injective h
        exact ⟨.refl _ _, prefixes, fun _ h => by cases h⟩
      | Ok d =>
        obtain ⟨di, hdi, hkind⟩ := (declKind_of_worldBT W names) self view n d G Δ hview hd hi
        cases hdk : d.kind <;> simp only [hdk] at h <;> try (obtain ⟨err, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h; exact ⟨.refl _ _, prefixes, fun _ h => by cases h⟩)
        rename_i params indices ctors recursive reflexive nested all
        split at h
        · obtain ⟨err, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact ⟨.refl _ _, prefixes, fun _ h => by cases h⟩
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
            exact ⟨.refl _ _, prefixes, fun _ h => by cases h⟩
          · rename_i harity
            have hsumEq : cast.val = sum.val := by simpa using harity
            obtain ⟨phase, hphase, h⟩ := bind_eq_ok h
            have safeProp := projectionProp_footprint propType hphase hi hV hscV hov hk hu prefixes withinV
            have hp := projectionProp_specBT ih hphase hi hV hscV hov hk hu
            cases phase with
            | inr out1 =>
              cases Result.ok_injective h
              obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hp
              obtain ⟨foot1, prefixes1⟩ := safeProp
              exact ⟨foot1, prefixes1, fun d hd => False.elim (hq1 d hd)⟩
            | inl phase =>
              rcases phase with ⟨en1, prop⟩
              obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hp
              obtain ⟨foot1, prefixes1⟩ := safeProp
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
              obtain ⟨foot2, prefixes2, result2⟩ := ih.const_type_footprint en1 ctor ls _ hc2 G1 Δ1 us hi1 (hs1.lvls hls) bound prefixes1
              obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := ih.const_type en1 ctor ls _ hc2 G1 Δ1 us hi1 (hs1.lvls hls)
              have hg02 := hg1.trans hg2 hs1
              have hf02 := hf1.trans hf2
              have hs02 := hs1.trans hs2
              cases r2 with
              | Err err =>
                cases Result.ok_injective h
                exact ⟨foot1.trans foot2, prefixes2, fun _ h => by cases h⟩
              | Ok t =>
                obtain ⟨T, hT, hscT, hot, hatT⟩ := hq2 t rfl
                obtain ⟨T', hT', withinT⟩ := result2 t rfl
                cases Reads.functional hT' hT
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
                obtain ⟨foot3, prefixes3, result3⟩ := loop _ en2 s st n i check val n ls sp params indices ctors d.name d.params d.ty params indices recursive reflexive nested all d.unsafe_ d.partial d.identity prop (.Value t) args prefArgs self.nodes self.meta self.env view.nodes view.meta view.env en1.nodes en1.meta en1.env en2.nodes en2.meta en2.env res hloop
                  G2 Δ2 S key o (.value T) (As.take params.val) hi2 (hS.mono hs02) hscS
                  (by rw [hg02.valBT hS]; exact hos) (hf02.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf02)
                  (.value hT (fun k _ => hscT k trivial) hot') (by simpa using hargs') (hnm.imp fun _ h => hs02.cname h)
                  bound prefixes2 withinS ⟨T, hT, withinT⟩
                  (fun a ha => appArgs_localPrefixBT hAs withinV.2 a (List.mem_of_mem_take ha))
                have heq : projectionLoopResultBT res = out := by cases res <;> exact Result.ok_injective h
                subst out
                exact ⟨(foot1.trans foot2).trans foot3, prefixes3, result3⟩

/-- Projection typing validates the reduced structure shape and traverses its
constructor parameters and fields at the requested checking grade. -/
theorem projection_type_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs))
    (propType : ScalarFootprintContract W names (Proof.Core.is_prop_type fs))
    (loop : ProjectionParamsFootprintContractBT W names (Proof.Core.projection_type_loop0 fs)) :
    ProjectionTypeFootprintContract W names (Proof.Core.projection_type (Proof.Core.body fs)) := by
  intro n i check self s st out h G Δ S T hi hS hT hbS hbT huS huT bound prefixes withinS withinT
  dsimp only [Proof.Core.projection_type, Proof.Core.body] at h
  obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
  obtain ⟨foot1, prefixes1, result1⟩ := whnf self st _ hc1 G Δ T hi hT hbT huT bound prefixes withinT
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.whnf self st _ hc1 G Δ T hi hT hbT huT
  cases r1 with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨foot1, prefixes1, fun _ h => by cases h⟩
  | Ok v =>
    obtain ⟨V, hV, hscV, hov, hatV⟩ := hq1 v rfl
    obtain ⟨V', hV', withinV⟩ := result1 v rfl
    cases Reads.functional hV' hV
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
        exact ⟨foot1, prefixes1, fun _ h => by cases h⟩
      | loc hl ht =>
        obtain ⟨err, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨foot1, prefixes1, fun _ h => by cases h⟩
      | @const sn ls cls us hnm hls =>
        let key : Nat → Prop := fun k => S.Below k ∧ T.Below k
        let o := G.pairOrigin s st
        have hu : o.Allows Δ := LocalOrigin.join_allows huS huT
        have hos : (G1.handles.val s).Refines o := by
          rw [hg1.valBT hS]
          exact LocalOrigin.Refines.join_left _ _
        have hov' : (G1.handles.val v).Refines o := hov.trans (LocalOrigin.Refines.join_right huS huT)
        change projectionNamedBT fs en1 view' s st n i check v sn ls sp = ok out at h
        obtain ⟨foot2, prefixes2, result2⟩ := projectionNamed_footprint ih propType loop (key := key) (o := o) h hi1 hvw'
          hv hnm hls hes (hS.mono hs1) (fun _ hk => hk.1) (fun k hk => hscV k hk.2)
          hos hov' ⟨hf1.depth ▸ hbS, hf1.depth ▸ hbT⟩ (LocalOrigin.allows_frameBT hu hf1)
          prefixes1 withinS withinV
        exact ⟨foot1.trans foot2, prefixes2, result2⟩
    | lam hv he =>
      obtain ⟨view', hvw', hv'⟩ := engine_view_val hv
      have hviewEq := Result.ok_injective (hvw.symm.trans hvw')
      subst view
      have hslotEq := Result.ok_injective (hslot.symm.trans hv')
      subst slot
      obtain ⟨err, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨foot1, prefixes1, fun _ h => by cases h⟩
    | pi hv he =>
      obtain ⟨view', hvw', hv'⟩ := engine_view_val hv
      have hviewEq := Result.ok_injective (hvw.symm.trans hvw')
      subst view
      have hslotEq := Result.ok_injective (hslot.symm.trans hv')
      subst slot
      obtain ⟨err, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨foot1, prefixes1, fun _ h => by cases h⟩
    | lamType hv hd he =>
      obtain ⟨view', hvw', hv'⟩ := engine_view_val hv
      have hviewEq := Result.ok_injective (hvw.symm.trans hvw')
      subst view
      have hslotEq := Result.ok_injective (hslot.symm.trans hv')
      subst slot
      obtain ⟨err, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨foot1, prefixes1, fun _ h => by cases h⟩
    | sort hv hl =>
      obtain ⟨view', hvw', hv'⟩ := engine_view_val hv
      have hviewEq := Result.ok_injective (hvw.symm.trans hvw')
      subst view
      have hslotEq := Result.ok_injective (hslot.symm.trans hv')
      subst slot
      obtain ⟨err, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨foot1, prefixes1, fun _ h => by cases h⟩
    | nat hv hn =>
      obtain ⟨view', hvw', hv'⟩ := engine_view_val hv
      have hviewEq := Result.ok_injective (hvw.symm.trans hvw')
      subst view
      have hslotEq := Result.ok_injective (hslot.symm.trans hv')
      subst slot
      obtain ⟨err, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨foot1, prefixes1, fun _ h => by cases h⟩
    | str hv =>
      obtain ⟨view', hvw', hv'⟩ := engine_view_val hv
      have hviewEq := Result.ok_injective (hvw.symm.trans hvw')
      subst view
      have hslotEq := Result.ok_injective (hslot.symm.trans hv')
      subst slot
      obtain ⟨err, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨foot1, prefixes1, fun _ h => by cases h⟩
    | unused hv =>
      obtain ⟨view', hvw', hv'⟩ := engine_view_val hv
      have hviewEq := Result.ok_injective (hvw.symm.trans hvw')
      subst view
      have hslotEq := Result.ok_injective (hslot.symm.trans hv')
      subst slot
      obtain ⟨err, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨foot1, prefixes1, fun _ h => by cases h⟩

end Kernel.Proof.Nbe
