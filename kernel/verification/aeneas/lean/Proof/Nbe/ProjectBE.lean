import Proof.Nbe.ApplyBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A successful declaration view returns the world's declaration with the same kind. -/
theorem StructuralWorldMatches.view_decl {W names self view n d} (hm : StructuralWorldMatches W names self)
    (hv : nbe.Engine.view self = ok view) (hd : nbe.View.decl view n = ok (.Ok d)) :
    ∃ di, W.decl n = some di ∧ di.kind = d.kind := by
  cases Result.ok_injective hv
  replace hd := view_decl_get hd
  unfold env.Environment.get at hd
  obtain ⟨decls, hdecls, hd⟩ := bind_eq_ok hd
  simp only [lift, alloc.sync.Arc.deref] at hdecls
  cases Result.ok_injective hdecls
  obtain ⟨raw, hraw, hd⟩ := bind_eq_ok hd
  change Spec.lookupDecl self.env n = ok raw at hraw
  rcases hm.decls n with ⟨d', di, hr, hdi, hread⟩ | ⟨hr, hnone⟩
  · rw [hr] at hraw
    cases Result.ok_injective hraw
    obtain ⟨mapped, hmap, hd⟩ := bind_eq_ok hd
    simp [core.option.Option.map,
      alloc.sync.AsRefArcT.as_ref.Insts.CoreOpsFunctionFnOnceTupleShared0ArcShared0T.call_once] at hmap
    subst mapped
    have he : d' = d := by simpa [core.option.Option.ok_or_else] using hd
    subst d'
    exact ⟨di, hdi, hread.kind⟩
  · rw [hr] at hraw
    cases Result.ok_injective hraw
    obtain ⟨mapped, hmap, hd⟩ := bind_eq_ok hd
    have he : mapped = none := by simpa [core.option.Option.map] using hmap.symm
    subst mapped
    unfold core.option.Option.ok_or_else at hd
    obtain ⟨err, he, hd⟩ := bind_eq_ok hd
    cases Result.ok_injective hd

/-- A neutral's spine has an origin refining its value's origin. -/
theorem HandlesOK.neutral_spine {W H R v h sp} (hh : HandlesOK W H R)
    (hs : R.slotVal v = some (.Neutral h sp)) : (H.spine sp).Refines (H.val v) := by
  obtain ⟨slot, hn, he⟩ := Option.map_eq_some_iff.mp hs
  have hp := hh.slots v slot hn
  rw [he] at hp
  exact hp.2.1

/-- An application elimination's value inherits its list's rigid-variable bound. -/
theorem CElim.BelowAll.get_app {k : Nat} {es : List CElim} {j : Nat} {a : CVal} (h : CElim.BelowAll k es)
    (he : es[j]? = some (.app a)) : a.Below k := by
  induction es generalizing j with
  | nil => simp at he
  | cons e es ih => cases j with
    | zero => cases he; exact h.1
    | succ j => cases e with
      | app b => exact ih h.2 he
      | proj n i => exact ih h he

/-- Projection preparation either preserves the input or expands a string and reduces it. -/
inductive ProjectPrep (W : World) (Δ : Ctx) : CVal → CVal → Prop where
  | refl {a} : ProjectPrep W Δ a a
  | string {e c b} : Derives W Δ (.strCtor (.str e) c) → WhnfD W Δ c b →
      ProjectPrep W Δ (.str e) b

/-- Prepared projections compose with projection derivations. -/
theorem ProjectPrep.project {W Δ a b n i r} (h : ProjectPrep W Δ a b)
    (hp : Derives W Δ (.project b n i r)) : Derives W Δ (.project a n i r) := by
  cases h with
  | refl => exact hp
  | string hc hw => exact .strProj hc hw hp

/-- Projection preparation persists under local-table growth. -/
theorem ProjectPrep.grow {W G G' o Δ a b}
    (hg : LocalTable.Grows G.locals G'.locals)
    (h : AtOrigin G o Δ fun Δ'' => ProjectPrep W Δ'' a b) :
    AtOrigin G' o Δ fun Δ'' => ProjectPrep W Δ'' a b := by
  intro Δ'' hc ho hp hs
  have hd := h (Δ''.restrictTo G.locals) rfl (by cases o <;> exact ho) hp hs
  have hx : FrameExtends (Δ''.restrictTo G.locals) Δ'' := ⟨rfl, fun i l hl => by
    rw [hc]; exact hg _ _ _ hl⟩
  cases hd with
  | refl => exact .refl
  | string hc hw => exact .string (hc.locals_mono hx) (hw.locals_mono hx)

/-- Projection selects a fitting constructor field, extends a stuck neutral, or expands a string. -/
theorem project_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hneutral : NeedsBE.NeutralAppSpec W names) :
    Contract.project W names (Proof.Core.body fs) := by
  intro self s n i out h G Δ a hinv ha hba hu hnm
  dsimp only [Proof.Core.project, Proof.Core.body] at h
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  obtain ⟨node, hn, h⟩ := bind_eq_ok h
  have hslot := view_val_slot (names := names) hv hn
  obtain ⟨prep, hprep, h⟩ := bind_eq_ok h
  have after : ∀ self1 s1 G1 Δ1 b,
      GhostExtends G G1 (Rd.ofEngine names self) → FrameGrows Δ Δ1 →
      Inv W G1 Δ1 names self1 → EngineExtends G G1 (Rd.ofEngine names self) (Rd.ofEngine names self1) →
      ReadsVal (Rd.ofEngine names self1) s1 b → ScopedBy a.Below b →
      (G1.handles.val s1).Refines (G.handles.val s) →
      AtOrigin G1 (G.handles.val s) Δ1 (fun Δ'' => ProjectPrep W Δ'' a b) →
      prep = Sum.inl (self1, s1) →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut a.Below (G.handles.val s)
          (fun Δ'' r => Derives W Δ'' (.project a n i.val r)) Δ' G') := by
    intro self1 s1 G1 Δ1 b hg1 hf1 hinv1 hx1 hb hsc hub hprepared heq
    subst prep
    obtain ⟨view1, hv1, h⟩ := bind_eq_ok h
    obtain ⟨node1, hn1, h⟩ := bind_eq_ok h
    have hslot1 := view_val_slot (names := names) hv1 hn1
    have neutral : ∀ head sp, node1 = .Neutral head sp →
        (∀ ch es, Reads (Rd.ofEngine names self1) .head head ch →
          Reads (Rd.ofEngine names self1) .spine sp es → ProjStuck W ch es n i.val) →
        (do let (v, self2) ← nbe.Engine.neutral_app self1 s1 (.Proj n i)
            ok (core.result.Result.Ok v, self2)) = ok out →
        EnginePost W names G Δ self out
          (fun Δ' G' => ValOut a.Below (G.handles.val s)
            (fun Δ'' r => Derives W Δ'' (.project a n i.val r)) Δ' G') := by
      intro head sp he hstuck hcall
      subst node1
      obtain ⟨ch, es, rfl, hh, hsp⟩ := hb.neutral_inv hslot1
      obtain ⟨⟨v, self2⟩, happ, hcall⟩ := bind_eq_ok hcall
      cases Result.ok_injective hcall
      obtain ⟨G2, Δ2, hg2, hf2, hinv2, hx2, hq2⟩ :=
        hneutral self1 s1 (.Proj n i) v self2 happ G1 Δ1 ch es (.proj n i.val)
          (G.handles.val s) hinv1 hb (.proj (hnm.imp fun _ h => hx1.cname h)) (hf1.allows hu) hub (by intros; contradiction)
      obtain ⟨hr, hur⟩ := hq2 v rfl
      refine ⟨G2, Δ2, hg1.trans hg2 hx1, hf1.trans hf2, hinv2, hx1.trans hx2, fun r he => ?_⟩
      cases he
      refine ⟨_, hr, fun k hk => ?_, hur, ?_⟩
      · have hbk := hsc k hk
        exact ⟨hbk.1, hbk.2.append True.intro⟩
      · have hp := ProjectPrep.grow hg2.locals hprepared
        intro Δ'' hc ho hp' hs
        exact (hp Δ'' hc ho (hp'.trans hf2.extends_.params) (hs.trans hf2.scope)).project
          (.neutralProj (hstuck ch es hh hsp))
    cases node1 with
    | Neutral head sp =>
      dsimp only at h
      cases head with
      | Const c levels cls =>
        dsimp only at h
        cases cls with
        | Constructor =>
          obtain ⟨projs, hprojs, h⟩ := bind_eq_ok h
          obtain ⟨ch, es, rfl, hh, hsp⟩ := hb.neutral_inv hslot1
          cases hh with
          | const hnm hlevels =>
            have hpn := (NeedsBE.spineView_spec W names).projections hinv1 hv1 hsp hprojs
            cases projs with
            | true =>
              apply neutral _ _ rfl ?_ h
              intro ch es' hh' hsp'
              have he := (Reads.const hnm hlevels).functional hh'
              have hes := hsp.functional hsp'
              subst ch; subst es'
              exact Or.inr (Or.inl (fun hnp => Bool.noConfusion (hpn.mpr hnp)))
            | false =>
              obtain ⟨rd, hd, h⟩ := bind_eq_ok h
              cases rd with
              | Err err =>
                cases Result.ok_injective h
                exact ⟨G1, Δ1, hg1, hf1, hinv1, hx1, fun _ h => by cases h⟩
              | Ok decl =>
                dsimp only at h
                obtain ⟨di, hdi, hkind⟩ := hinv1.world.view_decl hv1 hd
                have fallback : (∀ n' p f, di.kind = .Constructor n' p f →
                    n' ≠ n ∨ es.length ≤ p.val + i.val) →
                    (do let (v, self2) ← nbe.Engine.neutral_app self1 s1 (.Proj n i)
                        ok (core.result.Result.Ok v, self2)) = ok out →
                    EnginePost W names G Δ self out
                      (fun Δ' G' => ValOut a.Below (G.handles.val s)
                        (fun Δ'' r => Derives W Δ'' (.project a n i.val r)) Δ' G') := by
                  intro hnot hcall
                  apply neutral _ _ rfl ?_ hcall
                  intro ch es' hh' hsp'
                  cases hh' with
                  | const hnm hls =>
                    rw [← Rd.LvlsReads.functional hlevels hls, ← hsp.functional hsp']
                    exact Or.inr (Or.inr ⟨c, _, di, rfl, hdi, hnot⟩)
                cases hk : decl.kind with
                | Constructor induct params fields =>
                  rw [hk] at h
                  dsimp only at h
                  split at h
                  · rename_i hind
                    subst induct
                    obtain ⟨j, hj, h⟩ := bind_eq_ok h
                    simp only [lift] at hj; cases Result.ok_injective hj
                    obtain ⟨pos, hpos, h⟩ := bind_eq_ok h
                    have hpos' : pos.val = params.val + i.val := by
                      have ht := UScalar.add_equiv params (UScalar.cast .Usize i)
                      rw [hpos] at ht
                      have this := ht.2.1
                      rw [U32.cast_Usize_val_eq] at this
                      exact this
                    obtain ⟨pos32, hpos32, h⟩ := bind_eq_ok h
                    simp only [lift] at hpos32; cases Result.ok_injective hpos32
                    obtain ⟨len, hlen, h⟩ := bind_eq_ok h
                    have hlen' := (NeedsBE.spineView_spec W names).length hinv1 hv1 hsp hlen
                    split at h
                    · obtain ⟨args, hargs, h⟩ := bind_eq_ok h
                      obtain ⟨j, hj, h⟩ := bind_eq_ok h
                      simp only [lift] at hj; cases Result.ok_injective hj
                      obtain ⟨pos', hpos', h⟩ := bind_eq_ok h
                      have hpos'' : pos'.val = params.val + i.val := by
                        have ht := UScalar.add_equiv params (UScalar.cast .Usize i)
                        rw [hpos'] at ht
                        have this := ht.2.1
                        rw [U32.cast_Usize_val_eq] at this
                        exact this
                      obtain ⟨v, hindex, h⟩ := bind_eq_ok h
                      cases Result.ok_injective h
                      have hindex' : args.data.val[pos'.val]? = some v := by
                        unfold smallvec.SmallVec.Insts.CoreOpsIndexIndex.index at hindex
                        simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at hindex
                        split at hindex
                        · simp at hindex
                        · rename_i x hx
                          cases Result.ok_injective hindex
                          exact hx
                      obtain ⟨xs, hes, hrs, hargsorig⟩ := (NeedsBE.spineView_spec W names).args hinv1 hv1 hsp hargs
                      obtain ⟨r, hxr, hr⟩ := readsVals_index hrs pos'.val v hindex'
                      have her : es[params.val + i.val]? = some (.app r) := by
                        rw [hes, appElims, List.getElem?_map, ← hpos'', hxr]; rfl
                      refine ⟨G1, Δ1, hg1, hf1, hinv1, hx1, fun result he => ?_⟩
                      cases he
                      refine ⟨r, hr, fun k hk => (hsc k hk).2.get_app her, ?_, ?_⟩
                      · exact (hargsorig v (List.mem_of_getElem? hindex')).trans ((hinv1.handles.neutral_spine hslot1).trans hub)
                      · intro Δ'' hc ho hp hs
                        exact (hprepared Δ'' hc ho hp hs).project
                          (.ctorProj hdi (hkind.trans hk) (hpn.mp rfl) her)
                    · apply fallback ?_ h
                      intro n' p f he
                      have hctor := (hkind.trans hk).symm.trans he
                      cases hctor
                      exact Or.inr (by
                        rename_i hge
                        simp only [UScalar.lt_equiv] at hge
                        rw [UScalar.cast_val_eq] at hge
                        have hmod := Nat.mod_le pos.val (2 ^ UScalarTy.U32.numBits)
                        omega)
                  · apply fallback ?_ h
                    intro n' p f he
                    have hctor := (hkind.trans hk).symm.trans he
                    cases hctor
                    exact Or.inl (by assumption)
                | _ =>
                  rw [hk] at h
                  dsimp only at h
                  apply fallback ?_ h
                  intro n' p f he
                  rw [hkind, hk] at he
                  cases he
        | _ =>
          apply neutral _ _ rfl ?_ h
          intro ch es hh hsp
          cases hh
          exact Or.inl (by intros; intro he; cases he)
      | _ =>
        apply neutral _ _ rfl ?_ h
        intro ch es hh hsp
        cases hh
        exact Or.inl (by intros; intro he; cases he)
    | _ =>
      obtain ⟨err, herr, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hinv1, hx1, fun _ h => by cases h⟩
  cases node with
  | Str e =>
    have hae : a = .str e := by cases ha <;> simp_all
    subst a
    obtain ⟨⟨r, self1⟩, hc, hprep⟩ := bind_eq_ok hprep
    obtain ⟨G1, Δ1, hg1, hf1, hinv1, hx1, hq1⟩ := ih.string_constructor self s _ hc G Δ (.str e) hinv ha hba hu
    cases r with
    | Err err =>
      cases Result.ok_injective hprep
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hinv1, hx1, fun _ h => by cases h⟩
    | Ok val =>
      obtain ⟨b, hb, hscb, hub, hatb⟩ := hq1 val rfl
      obtain ⟨⟨rwhnf, self2⟩, hw, hprep⟩ := bind_eq_ok hprep
      obtain ⟨G2, Δ2, hg2, hf2, hinv2, hx2, hq2⟩ := ih.whnf self1 val _ hw G1 Δ1 b hinv1 hb
        (by rw [hf1.depth]; exact hscb _ hba) (hub _ (hf1.allows hu))
      cases rwhnf with
      | Err err =>
        cases Result.ok_injective hprep
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg1.trans hg2 hx1, hf1.trans hf2, hinv2, hx1.trans hx2, fun _ h => by cases h⟩
      | Ok val2 =>
        obtain ⟨c, hc, hscc, huc, hatc⟩ := hq2 val2 rfl
        apply after self2 val2 G2 Δ2 c (hg1.trans hg2 hx1) (hf1.trans hf2) hinv2 (hx1.trans hx2)
          hc (fun k hk => hscc k (hscb k hk)) (huc.trans hub) ?_ (Result.ok_injective hprep).symm
        have hp := hatb.grow hg2.locals
        intro Δ'' hcur ho hp' hs
        exact .string (hp Δ'' hcur ho (hp'.trans hf2.extends_.params) (hs.trans hf2.scope))
          ((hatc.restrict hub) Δ'' hcur ho hp' hs)
  | _ =>
    exact after self s G Δ a (.refl _ _) (.refl _) hinv (.refl _) ha (fun _ hk => hk)
      (.refl _) (fun _ _ _ _ _ => .refl) (Result.ok_injective hprep).symm

end Kernel.Proof.Nbe
