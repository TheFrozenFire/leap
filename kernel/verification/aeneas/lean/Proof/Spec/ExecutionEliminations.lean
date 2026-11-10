import Proof.Spec.ExecutionElimsSupport

open Aeneas Aeneas.Std Result ConLeche Proof.Fixpoint
namespace Kernel.Proof.ModelConstruction
open Nbe
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
universe v
variable {V : Type v} {source : Reading V}

/-- Mixed-spine application retains cache provenance and root-independent
scoped replay for its complete elimination list. -/
def DependencyElimsSemantics (history : Spec.DeclHistory) (W : World) (source : Reading V) (names : verified_arena.Arena env.NameKey)
    (eliminate : nbe.Engine → nbe.V → Slice nbe.Elim →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ (self : nbe.Engine) f (elims : Slice nbe.Elim) out,
    eliminate self f elims = ok out →
    ∀ G Δ a es o, Inv W G Δ names self →
      EvalSupportCache history W source G (Rd.ofEngine names self) → ReadsVal (Rd.ofEngine names self) f a →
      List.Forall₂ ((Reads (Rd.ofEngine names self) .elim)) elims.val es →
      a.Below Δ.depth → CElim.BelowAll Δ.depth es → o.Allows Δ →
      (G.handles.val f).Refines o →
      (∀ v, nbe.Elim.App v ∈ elims.val → (G.handles.val v).Refines o) →
      DependencyEnginePost history W source names G Δ self out
        (fun Δ' G' => ValOut (fun k => a.Below k ∧ CElim.BelowAll k es) o
          (fun Δ'' r => DependencyElimsEvidence history W source a es Δ'' r) Δ' G')
/-- The mixed-spine loop retains the buffered values and all remaining
eliminations, including discarded arguments and projection owners. -/
def DependencyElimsLoopSemantics (history : Spec.DeclHistory) (W : World) (source : Reading V) (names : verified_arena.Arena env.NameKey)
    (eliminate : core.slice.iter.Iter nbe.Elim → nbe.Engine → nbe.V →
      smallvec.SmallVec (Array nbe.V 8#usize) nbe.V →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ (iter : core.slice.iter.Iter nbe.Elim) (self : nbe.Engine) f
      (args : smallvec.SmallVec (Array nbe.V 8#usize) nbe.V) out,
    eliminate iter self f args = ok out →
    ∀ G Δ a xs es o, Inv W G Δ names self →
      EvalSupportCache history W source G (Rd.ofEngine names self) → ReadsVal (Rd.ofEngine names self) f a →
      List.Forall₂ (ReadsVal (Rd.ofEngine names self)) args.data.val xs →
      List.Forall₂ ((Reads (Rd.ofEngine names self) .elim)) (iter.slice.val.drop iter.i) es →
      a.Below Δ.depth → (∀ a ∈ xs, a.Below Δ.depth) → CElim.BelowAll Δ.depth es → o.Allows Δ →
      (G.handles.val f).Refines o → (∀ v ∈ args.data.val, (G.handles.val v).Refines o) →
      (∀ v, nbe.Elim.App v ∈ iter.slice.val.drop iter.i → (G.handles.val v).Refines o) →
      DependencyEnginePost history W source names G Δ self out
        (fun Δ' G' => ValOut (fun k => a.Below k ∧ (∀ a ∈ xs, a.Below k) ∧ CElim.BelowAll k es) o
          (fun Δ'' r => DependencyElimsEvidence history W source a (appElims xs ++ es) Δ'' r) Δ' G')

/-- The elimination loop batches application arguments and prepares each projection at its reduction gate. -/
theorem apply_elims_loop_dependency_body {history W names fs}
    (many : DependencyApplyManySemantics history W source names (Proof.Core.apply_many fs))
    (reduce : DependencyValueSemantics history W source names Form.whnf (Proof.Core.whnf fs))
    (project : DependencyProjectSemantics history W source names (Proof.Core.project fs))
    (loop : DependencyElimsLoopSemantics history W source names (Proof.Core.apply_elims_loop fs)) :
    DependencyElimsLoopSemantics history W source names (Proof.Core.apply_elims_loop (Proof.Core.body fs)) := by
  intro iter self f args out h G Δ a xs es o hinv cache ha has hes hba hbxs hbes huo huf huxs hues
  dsimp only [Proof.Core.apply_elims_loop, Proof.Core.body] at h
  obtain ⟨⟨next, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    cases Result.ok_injective hnext
    have hdrop : iter.slice.val.drop iter.i = iter.slice[iter.i] :: iter.slice.val.drop (iter.i + 1) := by
      exact List.drop_eq_getElem_cons hlt
    rw [hdrop] at hes
    generalize hitem : iter.slice[iter.i] = elim at h hes hdrop
    cases hes with
    | @cons elim ce rest cs he hes =>
      obtain ⟨s, hstep, h⟩ := bind_eq_ok h
      have hues' : ∀ v, nbe.Elim.App v ∈ iter.slice.val.drop (iter.i + 1) →
          (G.handles.val v).Refines o := fun v hv => hues v (hdrop ▸ List.mem_cons_of_mem _ hv)
      cases he with
      | @app arg b hb =>
        obtain ⟨args1, hpush, hstep⟩ := bind_eq_ok hstep
        have hargs1 : args1.data.val = args.data.val ++ [arg] := by
          unfold smallvec.SmallVec.push at hpush
          obtain ⟨data, hd, hpush⟩ := bind_eq_ok hpush
          cases Result.ok_injective hpush
          exact Levels.vec_push_val hd
        cases Result.ok_injective hstep
        have huarg : (G.handles.val arg).Refines o := hues _ (by rw [hdrop]; simp)
        obtain ⟨G1, Δ1, hg1, hf1, hinv1, hx1, cache1, flow1, hq1⟩ :=
          loop _ self f args1 out h G Δ a (xs ++ [b]) _ o hinv cache ha
            (by rw [hargs1]; exact readsVals_snoc has hb) hes hba
            (by intro b hm; rcases List.mem_append.mp hm with hm | hm
                · exact hbxs b hm
                · obtain rfl := List.mem_singleton.mp hm; exact hbes.1)
            hbes.2 huo huf
            (by intro v hv; rw [hargs1] at hv; rcases List.mem_append.mp hv with hv | hv
                · exact huxs v hv
                · obtain rfl := List.mem_singleton.mp hv; exact huarg) hues'
        refine ⟨G1, Δ1, hg1, hf1, hinv1, hx1, cache1, flow1, fun r hr => ?_⟩
        obtain ⟨b, hb, hsc, hu, hat⟩ := hq1 r hr
        refine ⟨b, hb, fun k hk => hsc k ⟨hk.1, ?_, hk.2.2.2⟩, hu, ?_⟩
        · intro b hm
          rcases List.mem_append.mp hm with hm | hm
          · exact hk.2.1 b hm
          · obtain rfl := List.mem_singleton.mp hm; exact hk.2.2.1
        · intro replay current permitted parameters scope
          simpa [DependencyElimsEvidence, appElims, List.map_append, List.append_assoc] using
            hat replay current permitted parameters scope
      | @proj n i hnm =>
        obtain ⟨slice, hslice, hstep⟩ := bind_eq_ok hstep
        cases Result.ok_injective hslice
        obtain ⟨⟨r, self1⟩, hmany, hstep⟩ := bind_eq_ok hstep
        obtain ⟨G1, Δ1, hg1, hf1, hinv1, hx1, cache1, flow1, hq1⟩ :=
          many self f _ _ hmany G Δ a xs o hinv cache ha has hba hbxs huo huf huxs
        cases r with
        | Err err =>
          cases Result.ok_injective hstep
          cases Result.ok_injective h
          exact ⟨G1, Δ1, hg1, hf1, hinv1, hx1, cache1, flow1, fun _ h => by cases h⟩
        | Ok val =>
          obtain ⟨b, hb, hscb, hub, hatb⟩ := hq1 val rfl
          obtain ⟨args1, hclear, hstep⟩ := bind_eq_ok hstep
          have hargs1 : args1.data.val = [] := by cases Result.ok_injective hclear; rfl
          obtain ⟨view, hv, hstep⟩ := bind_eq_ok hstep
          obtain ⟨red, hred, hstep⟩ := bind_eq_ok hstep
          have hred' := reducible_spec hv hb hred
          obtain ⟨prep, hprep, hstep⟩ := bind_eq_ok hstep
          have after : ∀ (self2 : nbe.Engine) val2 G2 Δ2 b',
              GhostExtends G1 G2 (Rd.ofEngine names self1) → FrameGrows Δ1 Δ2 →
              Inv W G2 Δ2 names self2 →
              EngineExtends G1 G2 (Rd.ofEngine names self1) (Rd.ofEngine names self2) →
              EvalSupportCache history W source G2 (Rd.ofEngine names self2) →
              DependencyFrameFlow history source Δ1 Δ2 →
              ReadsVal (Rd.ofEngine names self2) val2 b' →
              ScopedBy (fun k => a.Below k ∧ (∀ a ∈ xs, a.Below k) ∧ CElim.BelowAll k (.proj n i.val :: cs)) b' →
              (G2.handles.val val2).Refines o →
              AtOrigin G2 o Δ2 (DependencyProjPrepEvidence history W source b b') →
              prep = Sum.inl (self2, val2, { iter with i := iter.i + 1 }) →
              DependencyEnginePost history W source names G Δ self out
                (fun Δ' G' => ValOut (fun k => a.Below k ∧ (∀ a ∈ xs, a.Below k) ∧
                    CElim.BelowAll k (.proj n i.val :: cs)) o
                  (fun Δ'' r => DependencyElimsEvidence history W source a (appElims xs ++ .proj n i.val :: cs) Δ'' r) Δ' G') := by
            intro self2 val2 G2 Δ2 b' hg2 hf2 hinv2 hx2 cache2 flow2 hread hsc hu hprepared heq
            subst prep
            obtain ⟨⟨rproj, self3⟩, hproject, hstep⟩ := bind_eq_ok hstep
            obtain ⟨G3, Δ3, hg3, hf3, hinv3, hx3, cache3, flow3, hq3⟩ :=
              project self2 val2 n i _ hproject G2 Δ2 b' hinv2 cache2 hread
                (by rw [hf2.depth, hf1.depth]; exact hsc _ ⟨hba, hbxs, hbes⟩)
                (hu _ ((hf1.trans hf2).allows huo)) (hnm.imp fun _ h => (hx1.trans hx2).cname h)
            cases rproj with
            | Err err =>
              cases Result.ok_injective hstep
              cases Result.ok_injective h
              exact ⟨G3, Δ3, hg1.trans (hg2.trans hg3 hx2) hx1, hf1.trans (hf2.trans hf3),
                hinv3, hx1.trans (hx2.trans hx3), cache3, flow1.trans (flow2.trans flow3), fun _ h => by cases h⟩
            | Ok val3 =>
              cases Result.ok_injective hstep
              obtain ⟨c, hc, hscc, huc, hatc⟩ := hq3 val3 rfl
              have hsc' : ScopedBy (fun k => a.Below k ∧ (∀ a ∈ xs, a.Below k) ∧
                  CElim.BelowAll k (.proj n i.val :: cs)) c := fun k hk => hscc k (hsc k hk)
              have hge := hg1.trans (hg2.trans hg3 hx2) hx1
              have hxe := hx1.trans (hx2.trans hx3)
              obtain ⟨G4, Δ4, hg4, hf4, hinv4, hx4, cache4, flow4, hq4⟩ :=
                loop _ self3 val3 args1 out h G3 Δ3 c [] _ o hinv3 cache3 hc
                  (by rw [hargs1]; exact .nil)
                  (readsElims_mono hes hxe) (by rw [hf3.depth, hf2.depth, hf1.depth]; exact hsc' _ ⟨hba, hbxs, hbes⟩)
                  (by simp) (by rw [hf3.depth, hf2.depth, hf1.depth]; exact hbes)
                  ((hf1.trans (hf2.trans hf3)).allows huo) (huc.trans hu)
                  (by rw [hargs1]; simp) (readsElims_origins hge hes hues')
              refine ⟨G4, Δ4, hge.trans hg4 hxe, hf1.trans (hf2.trans (hf3.trans hf4)),
                hinv4, hxe.trans hx4, cache4, flow1.trans (flow2.trans (flow3.trans flow4)), fun r hr => ?_⟩
              obtain ⟨d, hd, hscd, hud, hatd⟩ := hq4 r hr
              refine ⟨d, hd, fun k hk => hscd k ⟨hsc' k hk, by simp, hk.2.2⟩, hud, ?_⟩
              have hflush := dependency_elims_atOrigin_grow
                (hatb.mono fun _ evidence => evidence.elims)
                (hg2.trans (hg3.trans hg4 hx3) hx2).locals
              have hnorm := dependency_prep_atOrigin_grow hprepared (hg3.trans hg4 hx3).locals
              have hproj := dependency_project_atOrigin_grow (hatc.restrict hu) hg4.locals
              intro Δ'' hcur ho hp hs
              have hfl := hflush Δ'' hcur ho (hp.trans (hf2.trans (hf3.trans hf4)).extends_.params)
                (hs.trans (hf2.trans (hf3.trans hf4)).scope)
              have hpr := hnorm Δ'' hcur ho (hp.trans (hf3.trans hf4).extends_.params)
                (hs.trans (hf3.trans hf4).scope)
              have projected := hproj Δ'' hcur ho (hp.trans hf4.extends_.params) (hs.trans hf4.scope)
              have hrest := hatd Δ'' hcur ho hp hs
              refine ⟨?_, ?_⟩
              · have hd := hfl.1.applyElims_append ((hpr.1.project projected.1).applyElims_append
                  (by simpa [appElims] using hrest.1))
                simpa [List.append_assoc] using hd
              · intro root frameSupport functionSupport eliminationsSupport
                have applicationsSupport := fun elimination member =>
                  eliminationsSupport elimination (List.mem_append_left _ member)
                have checkedFlush := hfl.2 root frameSupport functionSupport applicationsSupport
                have bSupport := (supported_elims_parts checkedFlush.formSupport).2.2
                have prepared := hpr.2 root frameSupport bSupport
                have ownerSupport : Supported source
                    (fun nm => Spec.Installed history nm ∧ Spec.DependsOn history root nm) (.name n) :=
                  (eliminationsSupport (.proj n i.val) (List.mem_append_right _ (by simp))).child
                    (by simp [subjectChildren])
                have checkedProject := projected.2 root frameSupport (prepared.result_support bSupport) ownerSupport
                have checkedProjection := prepared.project bSupport ownerSupport checkedProject
                have cSupport : Supported source
                    (fun nm => Spec.Installed history nm ∧ Spec.DependsOn history root nm) (.value c) :=
                  checkedProject.formSupport.child (by simp [subjectChildren, formSubjects])
                have restSupport := fun elimination member =>
                  eliminationsSupport elimination (List.mem_append_right _ (List.mem_cons_of_mem _ member))
                have checkedRest := hrest.2 root frameSupport cSupport (by simpa [appElims] using restSupport)
                simpa [List.append_assoc, appElims] using checkedFlush.applyElims_append
                  (checkedProjection.applyElims_append checkedRest)
          cases red with
          | false =>
            have heq := Result.ok_injective hprep
            apply after self1 val G1 Δ1 b (.refl _ _) (.refl _) hinv1 (.refl _) cache1 (.refl _ _ _) hb
              (fun k hk => hscb k ⟨hk.1, hk.2.1⟩) hub ?_ heq.symm
            intro Δ'' _ _ _ _
            exact ⟨.stuck (fun hr => Bool.false_ne_true (hred'.mpr hr)),
              fun _ _ _ => .stuck (fun hr => Bool.false_ne_true (hred'.mpr hr))⟩
          | true =>
            obtain ⟨⟨rwhnf, self2⟩, hwhnf, hprep⟩ := bind_eq_ok hprep
            obtain ⟨G2, Δ2, hg2, hf2, hinv2, hx2, cache2, flow2, hq2⟩ :=
              reduce self1 val _ hwhnf G1 Δ1 b hinv1 cache1 hb
                (by rw [hf1.depth]; exact hscb _ ⟨hba, hbxs⟩) (hub _ (hf1.allows huo))
            cases rwhnf with
            | Err err =>
              cases Result.ok_injective hprep
              cases Result.ok_injective hstep
              cases Result.ok_injective h
              exact ⟨G2, Δ2, hg1.trans hg2 hx1, hf1.trans hf2, hinv2, hx1.trans hx2, cache2, flow1.trans flow2,
                fun _ h => by cases h⟩
            | Ok val2 =>
              obtain ⟨b', hb', hscb', hub', hatb'⟩ := hq2 val2 rfl
              apply after self2 val2 G2 Δ2 b' hg2 hf2 hinv2 hx2 cache2 flow2 hb'
                (fun k hk => hscb' k (hscb k ⟨hk.1, hk.2.1⟩)) (hub'.trans hub) ?_
                (Result.ok_injective hprep).symm
              exact (hatb'.restrict hub).mono fun _ hw =>
                ⟨.reduced (hred'.mp rfl) hw.1, fun root frameSupport inputSupport =>
                  .reduced (hred'.mp rfl) (hw.2 root frameSupport inputSupport)⟩
  · rename_i hge
    cases Result.ok_injective hnext
    have hdrop : iter.slice.val.drop iter.i = [] := List.drop_eq_nil_iff.mpr (by
      have hlen : iter.slice.len.val = iter.slice.val.length := by simp [Slice.len]
      omega)
    rw [hdrop] at hes
    cases hes
    obtain ⟨slice, hslice, h⟩ := bind_eq_ok h
    cases Result.ok_injective hslice
    obtain ⟨G1, Δ1, hg1, hf1, hinv1, hx1, cache1, flow1, hq1⟩ :=
      many self f _ out h G Δ a xs o hinv cache ha has hba hbxs huo huf huxs
    refine ⟨G1, Δ1, hg1, hf1, hinv1, hx1, cache1, flow1, fun r hr => ?_⟩
    obtain ⟨b, hb, hsc, hu, hat⟩ := hq1 r hr
    exact ⟨b, hb, fun k hk => hsc k ⟨hk.1, hk.2.1⟩, hu,
      hat.mono fun _ hd => by simpa using hd.elims⟩

/-- Elimination application initializes an empty argument buffer and an iterator at its first elimination. -/
theorem apply_elims_dependency_body {history W names fs}
    (loop : DependencyElimsLoopSemantics history W source names (Proof.Core.apply_elims_loop fs)) :
    DependencyElimsSemantics history W source names (Proof.Core.apply_elims (Proof.Core.body fs)) := by
  intro self f elims out h G Δ a es o hinv cache ha hes hba hbes huo huf hues
  dsimp only [Proof.Core.apply_elims, Proof.Core.body] at h
  obtain ⟨args, hargs, h⟩ := bind_eq_ok h
  cases Result.ok_injective hargs
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  cases Result.ok_injective hiter
  obtain ⟨G1, Δ1, hg, hf, hinv1, hx, cache1, flow1, hq⟩ :=
    loop _ self f _ out h G Δ a [] es o hinv cache ha .nil
      (by simpa using hes) hba (by simp) hbes huo huf (by simp) (by simpa using hues)
  refine ⟨G1, Δ1, hg, hf, hinv1, hx, cache1, flow1, fun r hr => ?_⟩
  obtain ⟨b, hb, hsc, hu, hat⟩ := hq r hr
  exact ⟨b, hb, fun k hk => hsc k ⟨hk.1, by simp, hk.2⟩, hu,
    hat.mono fun _ hd => by simpa [DependencyElimsEvidence, appElims] using hd⟩


end Kernel.Proof.ModelConstruction
