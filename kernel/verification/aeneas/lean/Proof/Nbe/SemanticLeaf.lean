import Proof.Nbe.SemanticSpec
import Proof.Nbe.SemanticSupport

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Evaluation and inference keep leaves satisfied

Every head a judgment's results reach is a head of its inputs, a frame local's
code or a constant, so satisfied inputs in a frame whose locals' codes are
satisfied give satisfied results (`Derives.leafSat`). -/

universe v

variable {V : Type v} [SetTheory V]

section

variable {W : World} {R : Reading V} {Δ : Ctx} {θ : Valuation V}

/-- The cells term `e` mentions have satisfied leaves. -/
def CellsSat (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (σ : CEnv) (e : Std.U32) :
    Prop :=
  ∀ i c, Mentions W e i → σ.cell i = some c → LeafSat W R Δ θ c

/-- The application arguments of a spine have satisfied leaves. -/
def ElimsSat (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (es : List CElim) : Prop :=
  ∀ a, CElim.app a ∈ es → LeafSat W R Δ θ a

/-- The frame's locals' codes have satisfied leaves. -/
def FrameLeaf (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) : Prop :=
  ∀ i l, Δ.locals i = some l → LeafSat W R Δ θ (l.code i)

theorem ls_const_nil {n us c} : LeafSat W R Δ θ (.neutral (.const n us c) []) := by
  intro h hin
  cases hin with
  | head => trivial
  | headTy hh => cases hh
  | arg hm => simp at hm

theorem ls_named {n us c} (h : W.Named n us c) : LeafSat W R Δ θ c := by
  obtain ⟨_, _, rfl⟩ := h; exact ls_const_nil

mutual

/-- **A head reachable in a tag variant is reachable in the code**, unless it
is a constant head: variation keeps rigid and local heads and their types,
and captured cells and spine arguments vary cell by cell. -/
theorem HeadIn.tagBack {W : World} {h : CHead} :
    ∀ {c c' : CVal}, TagVariant W.ClassFits c c' → HeadIn W h c' →
      (∃ n us cl, h = .const n us cl) ∨ HeadIn W h c
  | _, _, hv, .head => by
    cases hv with
    | neutral hh _ =>
      cases hh with
      | rigid _ => exact Or.inr .head
      | loc _ => exact Or.inr .head
      | const _ _ => exact Or.inl ⟨_, _, _, rfl⟩
  | _, _, hv, .headTy hin => by
    cases hv with
    | neutral hh _ => exact (HeadInHead.tagBack hh hin).imp id .headTy
  | _, _, hv, .arg hm hin => by
    cases hv with
    | neutral _ hs =>
      obtain ⟨a, ha, hva⟩ := CElim.TagVariants.app_rev hs _ hm
      exact (HeadIn.tagBack hva hin).imp id (.arg ha)
  | _, _, hv, .lam hcm hcell hin => by
    cases hv with
    | lam hσ =>
      obtain ⟨a, ha, hva⟩ := CEnv.TagVariant.cell_rev hσ hcell
      exact (HeadIn.tagBack hva hin).imp id (.lam hcm ha)
  | _, _, hv, .pi hcm hcell hin => by
    cases hv with
    | pi hσ =>
      obtain ⟨a, ha, hva⟩ := CEnv.TagVariant.cell_rev hσ hcell
      exact (HeadIn.tagBack hva hin).imp id (.pi hcm ha)
  | _, _, hv, .lamTypeDom hin => by
    cases hv with
    | lamType hd _ => exact (HeadIn.tagBack hd hin).imp id .lamTypeDom
  | _, _, hv, .lamTypeEnv hm hcell hin => by
    cases hv with
    | lamType _ hσ =>
      obtain ⟨a, ha, hva⟩ := CEnv.TagVariant.cell_rev hσ hcell
      exact (HeadIn.tagBack hva hin).imp id (.lamTypeEnv hm ha)

theorem HeadInHead.tagBack {W : World} {h : CHead} :
    ∀ {hd hd' : CHead}, CHead.TagVariant W.ClassFits hd hd' → HeadInHead W h hd' →
      (∃ n us cl, h = .const n us cl) ∨ HeadInHead W h hd
  | _, _, hh, .rigid hin => by cases hh; exact Or.inr (.rigid hin)
  | _, _, hh, .loc hin => by cases hh; exact Or.inr (.loc hin)

end

/-- A tag variant of a code with satisfied leaves has satisfied leaves. -/
theorem LeafSat.tagVariant {c c'} (hl : LeafSat W R Δ θ c) (hv : TagVariant W.ClassFits c c') :
    LeafSat W R Δ θ c' := fun h hin =>
  (HeadIn.tagBack hv hin).elim (fun ⟨_, _, _, he⟩ => by subst he; trivial) (hl h)

theorem ls_sort {u} : LeafSat W R Δ θ (.sort u) := fun _ hin => by cases hin
theorem ls_nat {k} : LeafSat W R Δ θ (.nat k) := fun _ hin => by cases hin
theorem ls_str {e} : LeafSat W R Δ θ (.str e) := fun _ hin => by cases hin
theorem ls_unused : LeafSat W R Δ θ .unused := fun _ hin => by cases hin

theorem ls_neutral {h es} (hh : LeafSat W R Δ θ (.neutral h [])) (hes : ElimsSat W R Δ θ es) :
    LeafSat W R Δ θ (.neutral h es) := by
  intro h' hin
  cases hin with
  | head => exact hh _ .head
  | headTy hh' => exact hh _ (.headTy hh')
  | arg hm hin => exact hes _ hm _ hin

theorem ls_neutral_head {h es} (hv : LeafSat W R Δ θ (.neutral h es)) :
    LeafSat W R Δ θ (.neutral h []) := by
  intro h' hin
  cases hin with
  | head => exact hv _ .head
  | headTy hh' => exact hv _ (.headTy hh')
  | arg hm => simp at hm

theorem ls_neutral_arg {h es a} (hv : LeafSat W R Δ θ (.neutral h es)) (hm : CElim.app a ∈ es) :
    LeafSat W R Δ θ a := fun _ hin => hv _ (.arg hm hin)

theorem ls_neutral_elims {h es} (hv : LeafSat W R Δ θ (.neutral h es)) : ElimsSat W R Δ θ es :=
  fun _ hm => ls_neutral_arg hv hm

theorem ls_append_app {h es a} (hv : LeafSat W R Δ θ (.neutral h es)) (ha : LeafSat W R Δ θ a) :
    LeafSat W R Δ θ (.neutral h (es ++ [.app a])) := by
  refine ls_neutral (ls_neutral_head hv) fun b hm => ?_
  rcases List.mem_append.mp hm with hm | hm
  · exact ls_neutral_arg hv hm
  · simp only [List.mem_singleton, CElim.app.injEq] at hm; subst hm; exact ha

theorem ls_append_proj {h es n i} (hv : LeafSat W R Δ θ (.neutral h es)) :
    LeafSat W R Δ θ (.neutral h (es ++ [.proj n i])) := by
  refine ls_neutral (ls_neutral_head hv) fun b hm => ?_
  rcases List.mem_append.mp hm with hm | hm
  · exact ls_neutral_arg hv hm
  · simp at hm

theorem ls_snoc_app {c a} (hc : LeafSat W R Δ θ c) (ha : LeafSat W R Δ θ a) :
    LeafSat W R Δ θ (c.snoc (.app a)) := by
  cases c with
  | neutral h es => exact ls_append_app hc ha
  | _ => exact hc

theorem ls_snoc_proj {c n i} (hc : LeafSat W R Δ θ c) : LeafSat W R Δ θ (c.snoc (.proj n i)) := by
  cases c with
  | neutral h es => exact ls_append_proj hc
  | _ => exact hc

theorem ls_natCtor {k c} (h : NatCtor W k c) : LeafSat W R Δ θ c := by
  cases k with
  | zero => obtain ⟨_, _, hn⟩ := h; exact ls_named hn
  | succ k =>
    obtain ⟨_, _, _, _, rfl⟩ := h
    exact ls_neutral ls_const_nil fun b hm => by
      simp only [List.mem_singleton, CElim.app.injEq] at hm; subst hm; exact ls_nat

theorem ls_nativeResult {op a b r} (h : NativeResult W op a b r) : LeafSat W R Δ θ r := by
  cases op <;> simp only [NativeResult] at h
  case ShiftLeft => rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> (subst h; exact ls_nat)
  all_goals first
    | (subst h; exact ls_nat)
    | (obtain ⟨_, rfl⟩ := h; exact ls_nat)
    | (obtain ⟨_, _, hn⟩ := h; exact ls_named hn)

theorem ls_lam {d σ b} (hc : ∀ i c, ClosureMentions W d b i → σ.cell i = some c → LeafSat W R Δ θ c) :
    LeafSat W R Δ θ (.lam d σ b) := by
  intro h hin
  cases hin with
  | lam hi hc' hin => exact hc _ _ hi hc' _ hin

theorem ls_lam_cell {d σ b i c} (hv : LeafSat W R Δ θ (.lam d σ b)) (hi : ClosureMentions W d b i)
    (hc : σ.cell i = some c) : LeafSat W R Δ θ c := fun _ hin => hv _ (.lam hi hc hin)

theorem ls_pi_cell {d σ b i c} (hv : LeafSat W R Δ θ (.pi d σ b)) (hi : ClosureMentions W d b i)
    (hc : σ.cell i = some c) : LeafSat W R Δ θ c := fun _ hin => hv _ (.pi hi hc hin)

theorem ls_lamType {d σ b} (hd : LeafSat W R Δ θ d)
    (hc : ∀ i c, Mentions W b (i + 1) → σ.cell i = some c → LeafSat W R Δ θ c) :
    LeafSat W R Δ θ (.lamType d σ b) := by
  intro h hin
  cases hin with
  | lamTypeDom hin => exact hd _ hin
  | lamTypeEnv hi hc' hin => exact hc _ _ hi hc' _ hin

theorem ls_lamType_dom {d σ b} (hv : LeafSat W R Δ θ (.lamType d σ b)) : LeafSat W R Δ θ d :=
  fun _ hin => hv _ (.lamTypeDom hin)

theorem ls_lamType_cell {d σ b i c} (hv : LeafSat W R Δ θ (.lamType d σ b))
    (hi : Mentions W b (i + 1)) (hc : σ.cell i = some c) : LeafSat W R Δ θ c :=
  fun _ hin => hv _ (.lamTypeEnv hi hc hin)

theorem ls_headTy_rigid {k ty} (hv : LeafSat W R Δ θ (.neutral (.rigid k ty) [])) :
    LeafSat W R Δ θ ty := fun _ hin => hv _ (.headTy (.rigid hin))

theorem ls_headTy_loc {id i ty v} (hv : LeafSat W R Δ θ (.neutral (.loc id i ty v) [])) :
    LeafSat W R Δ θ ty := fun _ hin => hv _ (.headTy (.loc hin))

theorem cellsSat_mono {σ c e} (h : CellsSat W R Δ θ σ e) (hm : ∀ i, Mentions W c i → Mentions W e i) :
    CellsSat W R Δ θ σ c := fun i a hi hc => h i a (hm i hi) hc

theorem cellsSat_push {σ : CEnv} {x : CVal} {b : Std.U32} (hx : LeafSat W R Δ θ x)
    (hc : ∀ i c, Mentions W b (i + 1) → σ.cell i = some c → LeafSat W R Δ θ c) :
    CellsSat W R Δ θ (σ.push x) b := by
  intro i a hi ha
  cases i with
  | zero => simp only [CEnv.cell_push_zero, Option.some.injEq] at ha; subst ha; exact hx
  | succ i => exact hc i a hi ha

theorem cellsSat_empty {s e} : CellsSat W R Δ θ (.mk s []) e := fun _ _ _ hc => by
  simp [CEnv.cell, CEnv.cells] at hc

theorem cellsSat_root {ps us e} : CellsSat W R Δ θ (CEnv.root ps us) e := cellsSat_empty

theorem elimsSat_appElims {args} (h : ∀ a ∈ args, LeafSat W R Δ θ a) :
    ElimsSat W R Δ θ (appElims args) := fun a hm => by
  simp only [appElims, List.mem_map, CElim.app.injEq] at hm
  obtain ⟨b, hb, rfl⟩ := hm
  exact h b hb

theorem elimsSat_tail {e es} (h : ElimsSat W R Δ θ (e :: es)) : ElimsSat W R Δ θ es :=
  fun a hm => h a (List.mem_cons_of_mem _ hm)

/-- The closure an evaluation builds reads cells the closure term mentions. -/
theorem cellsSat_agree {σ σ' e d b} (h : CellsSat W R Δ θ σ e) (hA : Agree W e σ σ')
    (hm : ∀ j, ClosureMentions W d b j → Mentions W e j) :
    ∀ i c, ClosureMentions W d b i → σ'.cell i = some c → LeafSat W R Δ θ c :=
  fun i c hi hc => h i c (hm i hi) (by rw [hA.2 i (hm i hi)]; exact hc)

theorem LeafSat.unrescope {a ps sc} (h : LeafSat W R (Δ.rescope ps sc) θ a) : LeafSat W R Δ θ a :=
  h.rescope Δ.params Δ.scope

end

/-- The judgments' results have satisfied leaves when their inputs do. -/
def Form.LeafOK (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) : Form → Prop
  | .eval σ e v => CellsSat W R Δ θ σ e → LeafSat W R Δ θ v
  | .apply f a r => LeafSat W R Δ θ f → LeafSat W R Δ θ a → LeafSat W R Δ θ r
  | .applyElims f es r => LeafSat W R Δ θ f → ElimsSat W R Δ θ es → LeafSat W R Δ θ r
  | .project s _ _ r => LeafSat W R Δ θ s → LeafSat W R Δ θ r
  | .strList _ _ r => LeafSat W R Δ θ r
  | .strCtor _ r => LeafSat W R Δ θ r
  | .stringType _ _ τ => LeafSat W R Δ θ τ
  | .whnf v r => LeafSat W R Δ θ v → LeafSat W R Δ θ r
  | .step v r => LeafSat W R Δ θ v → LeafSat W R Δ θ r
  | .iotaK _ _ _ m m' => LeafSat W R Δ θ m → LeafSat W R Δ θ m'
  | .iotaEta _ m m' => LeafSat W R Δ θ m → LeafSat W R Δ θ m'
  | .iotaLit m m' => LeafSat W R Δ θ m → LeafSat W R Δ θ m'
  | .kCtor _ _ m c => LeafSat W R Δ θ m → LeafSat W R Δ θ c
  | .structEta _ m r => LeafSat W R Δ θ m → LeafSat W R Δ θ r
  | .etaFields m _ _ _ acc r => LeafSat W R Δ θ m → LeafSat W R Δ θ acc → LeafSat W R Δ θ r
  | .instMany T args R' => LeafSat W R Δ θ T → (∀ a ∈ args, LeafSat W R Δ θ a) → LeafSat W R Δ θ R'
  | .majorPremise _ _ pre D => (∀ a ∈ pre, LeafSat W R Δ θ a) → LeafSat W R Δ θ D
  | .dom v D => LeafSat W R Δ θ v → LeafSat W R Δ θ D
  | .constType _ _ T => LeafSat W R Δ θ T
  | .headTy _ h τ => LeafSat W R Δ θ (.neutral h []) → LeafSat W R Δ θ τ
  | .infer _ σ e τ => CellsSat W R Δ θ σ e → LeafSat W R Δ θ τ
  | .vtype _ v τ => LeafSat W R Δ θ v → LeafSat W R Δ θ τ
  | .inst p a τ => LeafSat W R Δ θ p → LeafSat W R Δ θ a → LeafSat W R Δ θ τ
  | .spine _ c T es τ => LeafSat W R Δ θ c → LeafSat W R Δ θ T → ElimsSat W R Δ θ es →
      LeafSat W R Δ θ τ
  | .projType _ s st _ _ τ => LeafSat W R Δ θ s → LeafSat W R Δ θ st → LeafSat W R Δ θ τ
  | .projFields s _ _ _ _ T R' => LeafSat W R Δ θ s → LeafSat W R Δ θ T → LeafSat W R Δ θ R'
  | _ => True

/-- **The judgments keep leaves satisfied**: in a frame whose locals' codes are
satisfied, a judgment with satisfied inputs has satisfied results. -/
theorem Derives.leafSat {W : World} {R : Reading V} {θ : Valuation V} {Δ f} (h : Derives W Δ f) :
    FrameLeaf W R Δ θ → f.LeafOK W R Δ θ := by
  induction h with
  | bound hn hc => intro _ henv; exact henv _ _ (.bound hn) hc
  | free _ hl => intro hfl _; exact hfl _ _ hl
  | sort _ _ hv => intro _ _; subst hv; exact ls_sort
  | const _ _ _ hv => intro _ _; subst hv; exact ls_const_nil
  | nat => intro _ _; exact ls_nat
  | str => intro _ _; exact ls_str
  | lam hn hA =>
    intro _ henv
    exact ls_lam (cellsSat_agree henv hA fun j hj => hj.elim (.lamD hn) (.lamB hn))
  | pi hn hA =>
    intro _ henv
    refine fun h hin => ?_
    cases hin with
    | pi hi hc hin =>
      exact cellsSat_agree henv hA (fun j hj => hj.elim (.piD hn) (.piB hn)) _ _ hi hc _ hin
  | app hn _ _ _ ihf iha ihr =>
    intro hfl henv
    exact ihr hfl (ihf hfl (cellsSat_mono henv fun _ hm => .appF hn hm))
      (iha hfl (cellsSat_mono henv fun _ hm => .appA hn hm))
  | letE hn _ _ ihv ihb =>
    intro hfl henv
    exact ihb hfl (cellsSat_push (ihv hfl (cellsSat_mono henv fun _ hm => .letV hn hm))
      fun i c hi hc => henv i c (.letB hn hi) hc)
  | proj hn _ _ ihs ihp =>
    intro hfl henv; exact ihp hfl (ihs hfl (cellsSat_mono henv fun _ hm => .proj hn hm))
  | beta _ ihb =>
    intro hfl hf ha
    exact ihb hfl (cellsSat_push ha fun i c hi hc => ls_lam_cell hf (Or.inr hi) hc)
  | succLit _ => intro _ _ _; exact ls_nat
  | neutralApp _ => intro _ hf ha; exact ls_append_app hf ha
  | elimsNil => intro _ hf _; exact hf
  | elimsApp _ _ iha ihes =>
    intro hfl hf hes
    exact ihes hfl (iha hfl hf (hes _ List.mem_cons_self)) (elimsSat_tail hes)
  | elimsProjRed _ _ _ _ ihw ihp ihes =>
    intro hfl hf hes; exact ihes hfl (ihp hfl (ihw hfl hf)) (elimsSat_tail hes)
  | elimsProj _ _ _ ihp ihes =>
    intro hfl hf hes; exact ihes hfl (ihp hfl hf) (elimsSat_tail hes)
  | ctorProj _ _ _ hget => intro _ hs; exact ls_neutral_arg hs (List.mem_of_getElem? hget)
  | neutralProj _ => intro _ hs; exact ls_append_proj hs
  | strProj _ _ _ ihsc ihw ihp => intro hfl _; exact ihp hfl (ihw hfl (ihsc hfl))
  | strNil _ _ _ _ _ hchC hniC _ _ iha _ => intro hfl; exact iha hfl (ls_named hniC) (ls_named hchC)
  | strCons _ _ _ _ hchC hcoC hcnC _ _ _ _ _ ihL ih1 ih2 ih3 ih4 _ =>
    intro hfl
    exact ih4 hfl (ih3 hfl (ih1 hfl (ls_named hcoC) (ls_named hchC)) (ih2 hfl (ls_named hcnC) ls_nat))
      (ihL hfl)
  | strCtor _ _ _ holC _ ihL iha => intro hfl; exact iha hfl (ls_named holC) (ihL hfl)
  | stringIO _ hn => intro _; exact ls_named hn
  | stringFull _ hn _ _ _ _ _ _ _ _ _ _ _ _ _ _ => intro _; exact ls_named hn
  | whnfRefl => intro _ hv; exact hv
  | whnfStep _ _ ihs ihw => intro hfl hv; exact ihw hfl (ihs hfl hv)
  | stepLocal _ _ ihev ihel =>
    intro hfl hv; exact ihel hfl (ihev hfl cellsSat_empty) (ls_neutral_elims hv)
  | stepNative _ _ _ _ _ hr _ _ => intro _ _; exact ls_nativeResult hr
  | stepDelta _ _ _ _ _ _ ihev ihel =>
    intro hfl hv; exact ihel hfl (ihev hfl cellsSat_root) (ls_neutral_elims hv)
  | stepIota _ _ _ hm0 _ _ _ _ hca _ _ _ _ _ _ _ _ _ ihK ihE ihW ihL _ ihrhs ihapp ihrest =>
    intro hfl hv
    have h0 := ls_neutral_arg hv (leadingArgs_fst_mem (List.mem_of_getElem? hm0))
    have hc := ihL hfl (ihW hfl (ihE hfl (ihK hfl h0)))
    refine ihrest hfl (ihapp hfl (ihrhs hfl cellsSat_root) (elimsSat_appElims fun a ha => ?_))
      fun a hm => ls_neutral_arg hv (leadingArgs_snd_mem hm)
    simp only [List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · exact ls_neutral_arg hv (leadingArgs_fst_mem (List.mem_of_mem_take ha))
    · exact ls_neutral_arg hc (appArgs_mem hca (List.mem_of_mem_drop ha))
    · exact ls_neutral_arg hv (leadingArgs_fst_mem (List.mem_of_mem_drop ha))
  | stepQuot _ _ hm0 _ _ hf _ _ _ ihW _ ih1 ih2 ih3 =>
    intro hfl hv
    have h0 := ls_neutral_arg hv (leadingArgs_fst_mem (List.mem_of_getElem? hm0))
    exact ih3 hfl (ih2 hfl (ih1 hfl (ls_neutral_arg hv (leadingArgs_fst_mem (List.mem_of_getElem? hf)))
      (ls_neutral_arg (ihW hfl h0) (by simp))) (elimsSat_appElims fun a ha => ls_neutral_arg hv
        (leadingArgs_fst_mem (List.mem_of_mem_drop ha))))
      fun a hm => ls_neutral_arg hv (leadingArgs_snd_mem hm)
  | iotaPlain => intro _ hm; exact hm
  | iotaKLike _ ihk => intro hfl hm; exact ihk hfl hm
  | etaSame => intro _ hm; exact hm
  | etaExpand _ _ ihs => intro hfl hm; exact ihs hfl hm
  | litSame => intro _ hm; exact hm
  | litNat hc => intro _ _; exact ls_natCtor hc
  | litStr _ _ ihsc ihw => intro hfl _; exact ihw hfl (ihsc hfl)
  | kCtor _ _ _ hta _ _ _ _ hcc _ _ _ _ ihv ihw ihel _ _ _ =>
    intro hfl hm
    exact ihel hfl (ls_named hcc) (elimsSat_appElims fun a ha =>
      ls_neutral_arg (ihw hfl (ihv hfl hm)) (appArgs_mem hta (List.mem_of_mem_take ha)))
  | structEta _ _ _ _ hta _ _ _ _ _ _ _ hcc _ _ ihv ihw _ ihel ihef =>
    intro hfl hm
    exact ihef hfl hm (ihel hfl (ls_named hcc) (elimsSat_appElims fun a ha =>
      ls_neutral_arg (ihw hfl (ihv hfl hm)) (appArgs_mem hta (List.mem_of_mem_take ha))))
  | etaFieldsDone => intro _ _ hacc; exact hacc
  | etaFieldsNext _ _ _ _ ihp iha ihr =>
    intro hfl hm hacc; exact ihr hfl hm (iha hfl hacc (ihp hfl hm))
  | instNil => intro _ hT _; exact hT
  | instCons _ _ _ _ ihw ihinst ihmany =>
    intro hfl hT hargs
    exact ihmany hfl (ihinst hfl (ihw hfl hT) (hargs _ List.mem_cons_self))
      fun a ha => hargs a (List.mem_cons_of_mem _ ha)
  | majorPremise _ _ _ _ _ ihct ihmany ihw ihdom =>
    intro hfl hpre; exact ihdom hfl (ihw hfl (ihmany hfl (ihct hfl) hpre))
  | domLam _ ihev => intro hfl hv; exact ihev hfl fun i c hm hc => ls_lam_cell hv (Or.inl hm) hc
  | domPi _ ihev => intro hfl hv; exact ihev hfl fun i c hm hc => ls_pi_cell hv (Or.inl hm) hc
  | domLamType => intro _ hv; exact ls_lamType_dom hv
  | constType _ _ _ ihev => intro hfl; exact ihev hfl cellsSat_root
  | headRigid => intro _ hh; exact ls_headTy_rigid hh
  | headLoc => intro _ hh; exact ls_headTy_loc hh
  | headConst _ _ _ _ ihct => intro hfl _; exact ihct hfl
  | inferBound hn hc _ ihv => intro hfl henv; exact ihv hfl (henv _ _ (.bound hn) hc)
  | inferFree _ hl _ ihv => intro hfl _; exact ihv hfl (hfl _ _ hl)
  | inferSort _ _ _ hτ => intro _ _; subst hτ; exact ls_sort
  | inferConst _ _ _ ihh => intro hfl _; exact ihh hfl ls_const_nil
  | inferNat _ _ hnm => intro _ _; exact ls_named hnm
  | inferStr _ _ ihst => intro hfl _; exact ihst hfl
  | appIOUses hn _ _ _ _ _ _ ihf ihw iha ihinst =>
    intro hfl henv
    exact ihinst hfl (ihw hfl (ihf hfl (cellsSat_mono henv fun _ hm => .appF hn hm)))
      (iha hfl (cellsSat_mono henv fun _ hm => .appA hn hm))
  | appIOAvoids hn _ _ _ _ _ ihf ihw ihinst =>
    intro hfl henv
    exact ihinst hfl (ihw hfl (ihf hfl (cellsSat_mono henv fun _ hm => .appF hn hm))) ls_unused
  | appFullUses hn _ _ _ _ _ _ _ _ _ _ ihf ihw _ _ _ _ iha ihinst =>
    intro hfl henv
    exact ihinst hfl (ihw hfl (ihf hfl (cellsSat_mono henv fun _ hm => .appF hn hm)))
      (iha hfl (cellsSat_mono henv fun _ hm => .appA hn hm))
  | appFullAvoids hn _ _ _ _ _ _ _ _ _ ihf ihw _ _ _ _ ihinst =>
    intro hfl henv
    exact ihinst hfl (ihw hfl (ihf hfl (cellsSat_mono henv fun _ hm => .appF hn hm))) ls_unused
  | lamIO hn _ hA ihd =>
    intro hfl henv
    exact ls_lamType (ihd hfl (cellsSat_mono henv fun _ hm => .lamD hn hm))
      fun i c hi hc => cellsSat_agree henv hA (fun j hj => hj.elim (.lamD hn) (.lamB hn)) i c
        (Or.inr hi) hc
  | lamFull hn _ _ _ _ _ _ hA _ _ ihd _ =>
    intro hfl henv
    exact ls_lamType (ihd hfl (cellsSat_mono henv fun _ hm => .lamD hn hm))
      fun i c hi hc => cellsSat_agree henv hA (fun j hj => hj.elim (.lamD hn) (.lamB hn)) i c
        (Or.inr hi) hc
  | inferPi => intro _ _; exact ls_sort
  | letIO hn _ _ ihv ihb =>
    intro hfl henv
    exact ihb hfl (cellsSat_push (ihv hfl (cellsSat_mono henv fun _ hm => .letV hn hm))
      fun i c hi hc => henv i c (.letB hn hi) hc)
  | letFull hn _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihv ihb =>
    intro hfl henv
    exact ihb hfl (cellsSat_push (ihv hfl (cellsSat_mono henv fun _ hm => .letV hn hm))
      fun i c hi hc => henv i c (.letB hn hi) hc)
  | inferProj hn _ _ _ ihs ihsv ihpt =>
    intro hfl henv
    exact ihpt hfl (ihsv hfl (cellsSat_mono henv fun _ hm => .proj hn hm))
      (ihs hfl (cellsSat_mono henv fun _ hm => .proj hn hm))
  | @ioOfFull Δ σ e τ ps sc _ ih =>
    intro hfl henv
    exact (ih (fun i l hl => (hfl i l hl).rescope ps sc)
      fun i c hm hc => (henv i c hm hc).rescope ps sc).unrescope
  | vSortIO => intro _ _; exact ls_sort
  | vSortFull _ => intro _ _; exact ls_sort
  | vNat _ hn => intro _ _; exact ls_named hn
  | vStr _ ihst => intro hfl _; exact ihst hfl
  | vLamIO _ ihdom =>
    intro hfl hv
    exact ls_lamType (ihdom hfl hv) fun i c hi hc => ls_lam_cell hv (Or.inr hi) hc
  | vLamFull _ _ _ _ _ _ _ _ ihdom _ =>
    intro hfl hv
    exact ls_lamType (ihdom hfl hv) fun i c hi hc => ls_lam_cell hv (Or.inr hi) hc
  | vPiIO => intro _ _; exact ls_sort
  | vPiFull => intro _ _; exact ls_sort
  | vLamTypeFull => intro _ _; exact ls_sort
  | vNeutral _ _ ihh ihsp =>
    intro hfl hv
    exact ihsp hfl (ls_neutral_head hv) (ihh hfl (ls_neutral_head hv)) (ls_neutral_elims hv)
  | vtypeVariant hv _ ih => intro hfl hc; exact ih hfl (hc.tagVariant hv)
  | spineNil => intro _ _ hT _; exact hT
  | spineAppIO _ _ _ _ ihw ihinst ihsp =>
    intro hfl hc hT hes
    exact ihsp hfl (ls_snoc_app hc (hes _ List.mem_cons_self))
      (ihinst hfl (ihw hfl hT) (hes _ List.mem_cons_self)) (elimsSat_tail hes)
  | spineAppFull _ _ _ _ _ _ _ _ ihw _ _ _ _ ihinst ihsp =>
    intro hfl hc hT hes
    exact ihsp hfl (ls_snoc_app hc (hes _ List.mem_cons_self))
      (ihinst hfl (ihw hfl hT) (hes _ List.mem_cons_self)) (elimsSat_tail hes)
  | spineProj _ _ ihpt ihsp =>
    intro hfl hc hT hes
    exact ihsp hfl (ls_snoc_proj hc) (ihpt hfl hc hT) (elimsSat_tail hes)
  | instPi _ ihev =>
    intro hfl hp ha
    exact ihev hfl (cellsSat_push ha fun i c hi hc => ls_pi_cell hp (Or.inr hi) hc)
  | instLamType _ ihinf =>
    intro hfl hp ha
    exact ihinf hfl (cellsSat_push ha fun i c hi hc => ls_lamType_cell hp hi hc)
  | projType _ hsa _ _ _ _ _ _ _ _ _ _ _ _ ihw _ ihct ihmany ihfields ihw2 ihdom _ =>
    intro hfl hs hst
    exact ihdom hfl (ihw2 hfl (ihfields hfl hs (ihmany hfl (ihct hfl) fun a ha =>
      ls_neutral_arg (ihw hfl hst) (appArgs_mem hsa (List.mem_of_mem_take ha)))))
  | projFieldsDone => intro _ _ hT; exact hT
  | projFieldsUses _ _ _ _ _ _ _ _ _ ihw _ _ ihproj ihinst ihrest =>
    intro hfl hs hT; exact ihrest hfl hs (ihinst hfl (ihw hfl hT) (ihproj hfl hs))
  | projFieldsAvoids _ _ _ _ _ _ ihw ihinst ihrest =>
    intro hfl hs hT; exact ihrest hfl hs (ihinst hfl (ihw hfl hT) ls_unused)
  | _ => intro _; trivial

/-- The codes of a satisfied frame's locals are satisfied. -/
theorem FrameSat.frameLeaf {W : World} {R : Reading V} {Δ θ} (h : FrameSat W R Δ θ) :
    FrameLeaf W R Δ θ := by
  intro i l hl hd hin
  obtain ⟨_, hls, -, hm, hv⟩ := h i l hl
  cases hin with
  | head => obtain ⟨X, hX, -, hx⟩ := hm; exact ⟨⟨X, hX, hx⟩, hv⟩
  | headTy hh => cases hh with | loc hin => exact hls _ hin
  | arg hm' => simp at hm'

/-- **Evaluation and inference keep leaves satisfied.** -/
theorem leafSatPreserved {W : World} {R : Reading V} : LeafSatPreserved W R := by
  intro Δ θ σ e hFS hc
  exact ⟨fun v hv => hv.leafSat hFS.frameLeaf hc, fun τ hτ => hτ.leafSat hFS.frameLeaf hc⟩

end Kernel.Proof.Nbe
