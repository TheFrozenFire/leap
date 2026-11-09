import Proof.Nbe.ManyBE
import Proof.Levels.Polynomial

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Elimination derivations compose by appending their elimination lists. -/
theorem Derives.applyElims_append {W Δ f es g rest r}
    (h : Derives W Δ (.applyElims f es g)) (hr : Derives W Δ (.applyElims g rest r)) :
    Derives W Δ (.applyElims f (es ++ rest) r) := by
  induction es generalizing f with
  | nil => cases h; exact hr
  | cons e es ih =>
    cases e with
    | app a => cases h with
      | elimsApp ha he => exact .elimsApp ha (ih he)
    | proj n i => cases h with
      | elimsProjRed hred hw hp he => exact .elimsProjRed hred hw hp (ih he)
      | elimsProj hred hp he => exact .elimsProj hred hp (ih he)

/-- A represented elimination list persists as the store grows. -/
theorem readsElims_mono {R R' es cs} (h : List.Forall₂ ((Reads R .elim)) es cs)
    (hx : StoreExtends R R') : List.Forall₂ ((Reads R' .elim)) es cs := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (hr.mono hx) ih

/-- Appending one argument preserves a list of value readings. -/
theorem readsVals_snoc {R vs xs arg b} (h : List.Forall₂ (ReadsVal R) vs xs)
    (hb : ReadsVal R arg b) : List.Forall₂ (ReadsVal R) (vs ++ [arg]) (xs ++ [b]) := by
  induction h with
  | nil => exact .cons hb .nil
  | cons hr _ ih => exact .cons hr ih

/-- Application arguments in represented eliminations have a code reading. -/
theorem readsElims_mem {R es cs} (h : List.Forall₂ ((Reads R .elim)) es cs) :
    ∀ v, nbe.Elim.App v ∈ es → ∃ a, ReadsVal R v a := by
  induction h with
  | nil => simp
  | cons hr ht ih =>
    intro v hv
    rcases List.mem_cons.mp hv with he | he
    · cases he
      cases hr with
      | app ha => exact ⟨_, ha⟩
    · exact ih v he

/-- Origins of represented elimination arguments persist with ghost growth. -/
theorem readsElims_origins {G G' R es cs o} (hg : GhostExtends G G' R)
    (h : List.Forall₂ ((Reads R .elim)) es cs)
    (hu : ∀ v, nbe.Elim.App v ∈ es → (G.handles.val v).Refines o) :
    ∀ v, nbe.Elim.App v ∈ es → (G'.handles.val v).Refines o := by
  intro v hv
  obtain ⟨a, ha⟩ := readsElims_mem h v hv
  rw [hg.valOrigin ha]
  exact hu v hv

/-- The reducibility flag exactly reads the code's reduction gate. -/
theorem reducible_spec {names} {self : nbe.Engine} {view : nbe.View} {v a b}
    (hv : nbe.Engine.view self = ok view) (ha : ReadsVal (Rd.ofEngine names self) v a)
    (h : nbe.View.reducible view v = ok b) : b = true ↔ Reducible a := by
  unfold nbe.View.reducible at h
  obtain ⟨node, hn, h⟩ := bind_eq_ok h
  have hs := view_val_slot (names := names) hv hn
  cases ha with
  | neutral hs' hh hsp =>
    rw [hs'] at hs
    cases hs
    cases hh with
    | rigid hty => cases Result.ok_injective h; simp [Reducible]
    | @const n l c us hl =>
      cases c <;> cases Result.ok_injective h <;> simp [Reducible]
    | loc hi hty =>
      obtain ⟨j, hj, h⟩ := bind_eq_ok h
      simp only [lift] at hj
      cases Result.ok_injective hj
      obtain ⟨info, hinfo, h⟩ := bind_eq_ok h
      cases Result.ok_injective hv
      have hinfo := vec_index hinfo
      rw [U32.cast_Usize_val_eq, hi] at hinfo
      cases hinfo
      cases Result.ok_injective h
      simp [Reducible, core.option.Option.is_some]
  | lam hs' henv =>
    rw [hs'] at hs; cases hs; cases Result.ok_injective h; simp [Reducible]
  | pi hs' henv =>
    rw [hs'] at hs; cases hs; cases Result.ok_injective h; simp [Reducible]
  | lamType hs' hd henv =>
    rw [hs'] at hs; cases hs; cases Result.ok_injective h; simp [Reducible]
  | sort hs' hl =>
    rw [hs'] at hs; cases hs; cases Result.ok_injective h; simp [Reducible]
  | nat hs' hn =>
    rw [hs'] at hs; cases hs; cases Result.ok_injective h; simp [Reducible]
  | str hs' =>
    rw [hs'] at hs; cases hs; cases Result.ok_injective h; simp [Reducible]
  | unused hs' =>
    rw [hs'] at hs; cases hs; cases Result.ok_injective h; simp [Reducible]

/-- A projection uses a weak head reduct exactly when its input is reducible. -/
inductive ProjPrep (W : World) (Δ : Ctx) (a : CVal) : CVal → Prop where
  | reduced {b} : Reducible a → WhnfD W Δ a b → ProjPrep W Δ a b
  | stuck : ¬ Reducible a → ProjPrep W Δ a a

/-- Projection preparation persists as local declarations grow. -/
theorem ProjPrep.locals_mono {W Δ a b} (h : ProjPrep W Δ a b) {Δ'} (hx : FrameExtends Δ Δ') :
    ProjPrep W Δ' a b := by
  cases h with
  | reduced hr hw => exact .reduced hr (hw.locals_mono hx)
  | stuck hr => exact .stuck hr

/-- Projection preparation replays after local-table growth. -/
theorem ProjPrep.atOrigin_grow {W G G' o Δ a b}
    (hT : LocalTable.Grows G.locals G'.locals)
    (h : AtOrigin G o Δ fun Δ'' => ProjPrep W Δ'' a b) :
    AtOrigin G' o Δ fun Δ'' => ProjPrep W Δ'' a b := by
  intro Δ'' hc ho hp hs
  have hd := h (Δ''.restrictTo G.locals) rfl (by cases o <;> exact ho) hp hs
  refine hd.locals_mono ⟨rfl, fun k l hl => ?_⟩
  rw [hc]
  exact hT _ _ _ hl

/-- A prepared input and its projection form the corresponding one-element elimination derivation. -/
theorem ProjPrep.project {W Δ a b n i c} (h : ProjPrep W Δ a b)
    (hp : Derives W Δ (.project b n i c)) : Derives W Δ (.applyElims a [.proj n i] c) := by
  cases h with
  | reduced hr hw => exact .elimsProjRed hr hw hp .elimsNil
  | stuck hr => exact .elimsProj hr hp .elimsNil

/-- The elimination loop batches application arguments and prepares each projection at its reduction gate. -/
theorem apply_elims_loop_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.apply_elims_loop W names (Proof.Core.body fs) := by
  intro iter self f args out h G Δ a xs es o hinv ha has hes hba hbxs hbes huo huf huxs hues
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
        obtain ⟨G1, Δ1, hg1, hf1, hinv1, hx1, hq1⟩ :=
          ih.apply_elims_loop _ self f args1 out h G Δ a (xs ++ [b]) _ o hinv ha
            (by rw [hargs1]; exact readsVals_snoc has hb) hes hba
            (by intro b hm; rcases List.mem_append.mp hm with hm | hm
                · exact hbxs b hm
                · obtain rfl := List.mem_singleton.mp hm; exact hbes.1)
            hbes.2 huo huf
            (by intro v hv; rw [hargs1] at hv; rcases List.mem_append.mp hv with hv | hv
                · exact huxs v hv
                · obtain rfl := List.mem_singleton.mp hv; exact huarg) hues'
        refine ⟨G1, Δ1, hg1, hf1, hinv1, hx1, fun r hr => ?_⟩
        obtain ⟨b, hb, hsc, hu, hat⟩ := hq1 r hr
        refine ⟨b, hb, fun k hk => hsc k ⟨hk.1, ?_, hk.2.2.2⟩, hu, ?_⟩
        · intro b hm
          rcases List.mem_append.mp hm with hm | hm
          · exact hk.2.1 b hm
          · obtain rfl := List.mem_singleton.mp hm; exact hk.2.2.1
        · exact hat.mono fun _ hd => by simpa [appElims, List.map_append, List.append_assoc] using hd
      | @proj n i hnm =>
        obtain ⟨slice, hslice, hstep⟩ := bind_eq_ok hstep
        cases Result.ok_injective hslice
        obtain ⟨⟨r, self1⟩, hmany, hstep⟩ := bind_eq_ok hstep
        obtain ⟨G1, Δ1, hg1, hf1, hinv1, hx1, hq1⟩ :=
          ih.apply_many self f _ _ hmany G Δ a xs o hinv ha has hba hbxs huo huf huxs
        cases r with
        | Err err =>
          cases Result.ok_injective hstep
          cases Result.ok_injective h
          exact ⟨G1, Δ1, hg1, hf1, hinv1, hx1, fun _ h => by cases h⟩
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
              ReadsVal (Rd.ofEngine names self2) val2 b' →
              ScopedBy (fun k => a.Below k ∧ (∀ a ∈ xs, a.Below k) ∧ CElim.BelowAll k (.proj n i.val :: cs)) b' →
              (G2.handles.val val2).Refines o →
              AtOrigin G2 o Δ2 (fun Δ'' => ProjPrep W Δ'' b b') →
              prep = Sum.inl (self2, val2, { iter with i := iter.i + 1 }) →
              EnginePost W names G Δ self out
                (fun Δ' G' => ValOut (fun k => a.Below k ∧ (∀ a ∈ xs, a.Below k) ∧
                    CElim.BelowAll k (.proj n i.val :: cs)) o
                  (fun Δ'' r => Derives W Δ'' (.applyElims a (appElims xs ++ .proj n i.val :: cs) r)) Δ' G') := by
            intro self2 val2 G2 Δ2 b' hg2 hf2 hinv2 hx2 hread hsc hu hprepared heq
            subst prep
            obtain ⟨⟨rproj, self3⟩, hproject, hstep⟩ := bind_eq_ok hstep
            obtain ⟨G3, Δ3, hg3, hf3, hinv3, hx3, hq3⟩ :=
              ih.project self2 val2 n i _ hproject G2 Δ2 b' hinv2 hread
                (by rw [hf2.depth, hf1.depth]; exact hsc _ ⟨hba, hbxs, hbes⟩)
                (hu _ ((hf1.trans hf2).allows huo)) (hnm.imp fun _ h => (hx1.trans hx2).cname h)
            cases rproj with
            | Err err =>
              cases Result.ok_injective hstep
              cases Result.ok_injective h
              exact ⟨G3, Δ3, hg1.trans (hg2.trans hg3 hx2) hx1, hf1.trans (hf2.trans hf3),
                hinv3, hx1.trans (hx2.trans hx3), fun _ h => by cases h⟩
            | Ok val3 =>
              cases Result.ok_injective hstep
              obtain ⟨c, hc, hscc, huc, hatc⟩ := hq3 val3 rfl
              have hsc' : ScopedBy (fun k => a.Below k ∧ (∀ a ∈ xs, a.Below k) ∧
                  CElim.BelowAll k (.proj n i.val :: cs)) c := fun k hk => hscc k (hsc k hk)
              have hge := hg1.trans (hg2.trans hg3 hx2) hx1
              have hxe := hx1.trans (hx2.trans hx3)
              obtain ⟨G4, Δ4, hg4, hf4, hinv4, hx4, hq4⟩ :=
                ih.apply_elims_loop _ self3 val3 args1 out h G3 Δ3 c [] _ o hinv3 hc
                  (by rw [hargs1]; exact .nil)
                  (readsElims_mono hes hxe) (by rw [hf3.depth, hf2.depth, hf1.depth]; exact hsc' _ ⟨hba, hbxs, hbes⟩)
                  (by simp) (by rw [hf3.depth, hf2.depth, hf1.depth]; exact hbes)
                  ((hf1.trans (hf2.trans hf3)).allows huo) (huc.trans hu)
                  (by rw [hargs1]; simp) (readsElims_origins hge hes hues')
              refine ⟨G4, Δ4, hge.trans hg4 hxe, hf1.trans (hf2.trans (hf3.trans hf4)),
                hinv4, hxe.trans hx4, fun r hr => ?_⟩
              obtain ⟨d, hd, hscd, hud, hatd⟩ := hq4 r hr
              refine ⟨d, hd, fun k hk => hscd k ⟨hsc' k hk, by simp, hk.2.2⟩, hud, ?_⟩
              have hflush := hatb.grow (hg2.trans (hg3.trans hg4 hx3) hx2).locals
              have hnorm := ProjPrep.atOrigin_grow (hg3.trans hg4 hx3).locals hprepared
              have hproj := (hatc.restrict hu).grow hg4.locals
              intro Δ'' hcur ho hp hs
              have hfl := hflush Δ'' hcur ho (hp.trans (hf2.trans (hf3.trans hf4)).extends_.params)
                (hs.trans (hf2.trans (hf3.trans hf4)).scope)
              have hpr := (hnorm Δ'' hcur ho (hp.trans (hf3.trans hf4).extends_.params)
                (hs.trans (hf3.trans hf4).scope)).project
                  (hproj Δ'' hcur ho (hp.trans hf4.extends_.params) (hs.trans hf4.scope))
              have hrest := hatd Δ'' hcur ho hp hs
              have hd := hfl.applyElims_append (hpr.applyElims_append (by simpa [appElims] using hrest))
              simpa [List.append_assoc] using hd
          cases red with
          | false =>
            have heq := Result.ok_injective hprep
            apply after self1 val G1 Δ1 b (.refl _ _) (.refl _) hinv1 (.refl _) hb
              (fun k hk => hscb k ⟨hk.1, hk.2.1⟩) hub ?_ heq.symm
            intro Δ'' _ _ _ _
            exact .stuck (fun hr => Bool.false_ne_true (hred'.mpr hr))
          | true =>
            obtain ⟨⟨rwhnf, self2⟩, hwhnf, hprep⟩ := bind_eq_ok hprep
            obtain ⟨G2, Δ2, hg2, hf2, hinv2, hx2, hq2⟩ :=
              ih.whnf self1 val _ hwhnf G1 Δ1 b hinv1 hb
                (by rw [hf1.depth]; exact hscb _ ⟨hba, hbxs⟩) (hub _ (hf1.allows huo))
            cases rwhnf with
            | Err err =>
              cases Result.ok_injective hprep
              cases Result.ok_injective hstep
              cases Result.ok_injective h
              exact ⟨G2, Δ2, hg1.trans hg2 hx1, hf1.trans hf2, hinv2, hx1.trans hx2,
                fun _ h => by cases h⟩
            | Ok val2 =>
              obtain ⟨b', hb', hscb', hub', hatb'⟩ := hq2 val2 rfl
              apply after self2 val2 G2 Δ2 b' hg2 hf2 hinv2 hx2 hb'
                (fun k hk => hscb' k (hscb k ⟨hk.1, hk.2.1⟩)) (hub'.trans hub) ?_
                (Result.ok_injective hprep).symm
              exact (hatb'.restrict hub).mono fun _ hw => .reduced (hred'.mp rfl) hw
  · rename_i hge
    cases Result.ok_injective hnext
    have hdrop : iter.slice.val.drop iter.i = [] := List.drop_eq_nil_iff.mpr (by
      have hlen : iter.slice.len.val = iter.slice.val.length := by simp [Slice.len]
      omega)
    rw [hdrop] at hes
    cases hes
    obtain ⟨slice, hslice, h⟩ := bind_eq_ok h
    cases Result.ok_injective hslice
    obtain ⟨G1, Δ1, hg1, hf1, hinv1, hx1, hq1⟩ :=
      ih.apply_many self f _ out h G Δ a xs o hinv ha has hba hbxs huo huf huxs
    refine ⟨G1, Δ1, hg1, hf1, hinv1, hx1, fun r hr => ?_⟩
    obtain ⟨b, hb, hsc, hu, hat⟩ := hq1 r hr
    exact ⟨b, hb, fun k hk => hsc k ⟨hk.1, hk.2.1⟩, hu,
      hat.mono fun _ hd => by simpa using hd⟩

/-- Elimination application initializes an empty argument buffer and an iterator at its first elimination. -/
theorem apply_elims_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.apply_elims W names (Proof.Core.body fs) := by
  intro self f elims out h G Δ a es o hinv ha hes hba hbes huo huf hues
  dsimp only [Proof.Core.apply_elims, Proof.Core.body] at h
  obtain ⟨args, hargs, h⟩ := bind_eq_ok h
  cases Result.ok_injective hargs
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  cases Result.ok_injective hiter
  obtain ⟨G1, Δ1, hg, hf, hinv1, hx, hq⟩ :=
    ih.apply_elims_loop _ self f _ out h G Δ a [] es o hinv ha .nil
      (by simpa using hes) hba (by simp) hbes huo huf (by simp) (by simpa using hues)
  refine ⟨G1, Δ1, hg, hf, hinv1, hx, fun r hr => ?_⟩
  obtain ⟨b, hb, hsc, hu, hat⟩ := hq r hr
  exact ⟨b, hb, fun k hk => hsc k ⟨hk.1, by simp, hk.2⟩, hu,
    hat.mono fun _ hd => by simpa [appElims] using hd⟩

end Kernel.Proof.Nbe
