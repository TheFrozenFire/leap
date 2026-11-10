import Proof.Nbe.Realize
import Proof.Nbe.Scope

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Rigid variables a computation reaches

`Occ W a l ty`: the rigid variable of level `l` and type `ty` occurs in code `a`
where a computation or a denotation can reach it: as a head, in a head's type,
in a spine argument, in a captured cell its closure's terms mention, or in a
lambda's type's domain. A closure's unmentioned cells are unconstrained by
evaluation and unread by everything, so they are not reached. Every rigid
variable a judgment's results reach occurs in its inputs (`Derives.occ`). -/

mutual

inductive Occ (W : World) : CVal → Nat → CVal → Prop
  | head {l ty es} : Occ W (.neutral (.rigid l ty) es) l ty
  | headTy {h es l ty} : OccHead W h l ty → Occ W (.neutral h es) l ty
  | arg {h es a l ty} : CElim.app a ∈ es → Occ W a l ty → Occ W (.neutral h es) l ty
  | lam {d σ b i a l ty} : ClosureMentions W d b i → σ.cell i = some a → Occ W a l ty →
      Occ W (.lam d σ b) l ty
  | pi {d σ b i a l ty} : ClosureMentions W d b i → σ.cell i = some a → Occ W a l ty →
      Occ W (.pi d σ b) l ty
  | lamTypeDom {d σ b l ty} : Occ W d l ty → Occ W (.lamType d σ b) l ty
  | lamTypeEnv {d σ b i a l ty} : Mentions W b (i + 1) → σ.cell i = some a → Occ W a l ty →
      Occ W (.lamType d σ b) l ty

inductive OccHead (W : World) : CHead → Nat → CVal → Prop
  | rigid {k ty l ty'} : Occ W ty l ty' → OccHead W (.rigid k ty) l ty'
  | loc {id i ty v l ty'} : Occ W ty l ty' → OccHead W (.loc id i ty v) l ty'

end

/-- A rigid variable occurs in a cell term `e` mentions. -/
def EnvOcc (W : World) (σ : CEnv) (e : Std.U32) (l : Nat) (ty : CVal) : Prop :=
  ∃ i a, Mentions W e i ∧ σ.cell i = some a ∧ Occ W a l ty

/-- A rigid variable occurs in an application argument of a spine. -/
def ElimsOcc (W : World) (es : List CElim) (l : Nat) (ty : CVal) : Prop :=
  ∃ a, CElim.app a ∈ es ∧ Occ W a l ty

/-- A rigid variable occurs in a list member. -/
def ListOcc (W : World) (xs : List CVal) (l : Nat) (ty : CVal) : Prop :=
  ∃ a ∈ xs, Occ W a l ty

/-- The rigid variables a judgment's results reach occur in its inputs. -/
def Form.OccOK (W : World) : Form → Prop
  | .eval σ e v => ∀ l ty, Occ W v l ty → EnvOcc W σ e l ty
  | .apply f a r => ∀ l ty, Occ W r l ty → Occ W f l ty ∨ Occ W a l ty
  | .applyElims f es r => ∀ l ty, Occ W r l ty → Occ W f l ty ∨ ElimsOcc W es l ty
  | .project s _ _ r => ∀ l ty, Occ W r l ty → Occ W s l ty
  | .strList _ _ r => ∀ l ty, ¬ Occ W r l ty
  | .strCtor s r => ∀ l ty, Occ W r l ty → Occ W s l ty
  | .stringType _ s τ => ∀ l ty, Occ W τ l ty → Occ W s l ty
  | .whnf v r => ∀ l ty, Occ W r l ty → Occ W v l ty
  | .step v r => ∀ l ty, Occ W r l ty → Occ W v l ty
  | .iotaK _ _ _ m m' => ∀ l ty, Occ W m' l ty → Occ W m l ty
  | .iotaEta _ m m' => ∀ l ty, Occ W m' l ty → Occ W m l ty
  | .iotaLit m m' => ∀ l ty, Occ W m' l ty → Occ W m l ty
  | .kCtor _ _ m c => ∀ l ty, Occ W c l ty → Occ W m l ty
  | .structEta _ m r => ∀ l ty, Occ W r l ty → Occ W m l ty
  | .etaFields m _ _ _ acc r => ∀ l ty, Occ W r l ty → Occ W m l ty ∨ Occ W acc l ty
  | .instMany T args R => ∀ l ty, Occ W R l ty → Occ W T l ty ∨ ListOcc W args l ty
  | .majorPremise _ _ pre D => ∀ l ty, Occ W D l ty → ListOcc W pre l ty
  | .dom v D => ∀ l ty, Occ W D l ty → Occ W v l ty
  | .constType _ _ T => ∀ l ty, ¬ Occ W T l ty
  | .headTy _ h τ => ∀ l ty, Occ W τ l ty → OccHead W h l ty
  | .infer _ σ e τ => ∀ l ty, Occ W τ l ty → EnvOcc W σ e l ty
  | .vtype _ v τ => ∀ l ty, Occ W τ l ty → Occ W v l ty
  | .inst p a τ => ∀ l ty, Occ W τ l ty → Occ W p l ty ∨ Occ W a l ty
  | .spine _ c T es τ => ∀ l ty, Occ W τ l ty → Occ W c l ty ∨ Occ W T l ty ∨ ElimsOcc W es l ty
  | .projType _ s st _ _ τ => ∀ l ty, Occ W τ l ty → Occ W s l ty ∨ Occ W st l ty
  | .projFields s _ _ _ _ T R => ∀ l ty, Occ W R l ty → Occ W s l ty ∨ Occ W T l ty
  | _ => True

/-! ## Shapes without rigid variables -/

theorem CElim.BelowAll.mem {K : Nat} {a : CVal} :
    ∀ {es : List CElim}, CElim.BelowAll K es → CElim.app a ∈ es → a.Below K
  | [], _, hm => by simp at hm
  | .app b :: es, h, hm => by
    simp only [CElim.BelowAll] at h
    rcases List.mem_cons.mp hm with he | he
    · cases he; exact h.1
    · exact CElim.BelowAll.mem h.2 he
  | .proj .. :: es, h, hm => by
    simp only [CElim.BelowAll] at h
    rcases List.mem_cons.mp hm with he | he
    · cases he
    · exact CElim.BelowAll.mem h he


mutual

theorem Occ.level_lt {W : World} {K : Nat} : ∀ {a l ty}, Occ W a l ty → a.Below K → l < K
  | _, _, _, .head, h => h.1.1
  | _, _, _, .headTy hh, h => OccHead.level_lt hh h.1
  | _, _, _, .arg hm ho, h => Occ.level_lt ho (CElim.BelowAll.mem h.2 hm)
  | _, _, _, .lam _ hc ho, h => Occ.level_lt ho (CEnv.Below.cell h hc)
  | _, _, _, .pi _ hc ho, h => Occ.level_lt ho (CEnv.Below.cell h hc)
  | _, _, _, .lamTypeDom ho, h => Occ.level_lt ho h.1
  | _, _, _, .lamTypeEnv _ hc ho, h => Occ.level_lt ho (CEnv.Below.cell h.2 hc)

theorem OccHead.level_lt {W : World} {K : Nat} : ∀ {h l ty}, OccHead W h l ty → h.Below K → l < K
  | _, _, _, .rigid ho, h => Occ.level_lt ho h.2
  | _, _, _, .loc ho, h => Occ.level_lt ho h

end

theorem Occ.not_below_zero {W : World} {a l ty} (h : a.Below 0) : ¬ Occ W a l ty :=
  fun ho => Nat.not_lt_zero _ (ho.level_lt h)

/-! ## Occurrences in particular shapes -/

section Shapes

variable {W : World} {l : Nat} {ty : CVal}

theorem occ_const_nil {n us c} : ¬ Occ W (.neutral (.const n us c) []) l ty := by
  intro h
  cases h with
  | headTy hh => cases hh
  | arg hm => simp at hm

theorem occ_named {n us c} (h : W.Named n us c) : ¬ Occ W c l ty := by
  obtain ⟨_, _, rfl⟩ := h
  exact occ_const_nil

theorem occ_sort {u} : ¬ Occ W (.sort u) l ty := by intro h; cases h
theorem occ_nat {k} : ¬ Occ W (.nat k) l ty := by intro h; cases h
theorem occ_str {e} : ¬ Occ W (.str e) l ty := by intro h; cases h
theorem occ_unused : ¬ Occ W .unused l ty := by intro h; cases h

theorem occ_natCtor {k c} (h : NatCtor W k c) : ¬ Occ W c l ty := by
  cases k with
  | zero => obtain ⟨_, _, hn⟩ := h; exact occ_named hn
  | succ k =>
    obtain ⟨_, _, _, _, rfl⟩ := h
    intro ho
    cases ho with
    | headTy hh => cases hh
    | arg hm ho =>
      simp only [List.mem_singleton, CElim.app.injEq] at hm
      subst hm; exact occ_nat ho

theorem occ_nativeResult {op a b r} (h : NativeResult W op a b r) : ¬ Occ W r l ty := by
  cases op <;> simp only [NativeResult] at h
  case ShiftLeft => rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> (subst h; exact occ_nat)
  all_goals first
    | (subst h; exact occ_nat)
    | (obtain ⟨_, rfl⟩ := h; exact occ_nat)
    | (obtain ⟨_, _, hn⟩ := h; exact occ_named hn)

theorem occ_neutral_inv {h es} (ho : Occ W (.neutral h es) l ty) :
    Occ W (.neutral h []) l ty ∨ ElimsOcc W es l ty := by
  cases ho with
  | head => exact Or.inl .head
  | headTy hh => exact Or.inl (.headTy hh)
  | arg hm ho => exact Or.inr ⟨_, hm, ho⟩

theorem occ_neutral_extend {h es} (ho : Occ W (.neutral h []) l ty) :
    Occ W (.neutral h es) l ty := by
  cases ho with
  | head => exact .head
  | headTy hh => exact .headTy hh
  | arg hm => simp at hm

theorem occ_of_elims {h es} (ho : ElimsOcc W es l ty) : Occ W (.neutral h es) l ty := by
  obtain ⟨a, hm, ho⟩ := ho
  exact .arg hm ho

theorem occ_append_app {h es a} (ho : Occ W (.neutral h (es ++ [.app a])) l ty) :
    Occ W (.neutral h es) l ty ∨ Occ W a l ty := by
  rcases occ_neutral_inv ho with ho | ⟨b, hm, hb⟩
  · exact Or.inl (occ_neutral_extend ho)
  · rcases List.mem_append.mp hm with hm | hm
    · exact Or.inl (.arg hm hb)
    · simp only [List.mem_singleton, CElim.app.injEq] at hm
      subst hm; exact Or.inr hb

theorem occ_append_proj {h es n i} (ho : Occ W (.neutral h (es ++ [.proj n i])) l ty) :
    Occ W (.neutral h es) l ty := by
  rcases occ_neutral_inv ho with ho | ⟨b, hm, hb⟩
  · exact occ_neutral_extend ho
  · rcases List.mem_append.mp hm with hm | hm
    · exact .arg hm hb
    · simp at hm

theorem occ_snoc_app {c a} (ho : Occ W (c.snoc (.app a)) l ty) : Occ W c l ty ∨ Occ W a l ty := by
  cases c with
  | neutral h es => exact occ_append_app ho
  | _ => exact Or.inl ho

theorem occ_snoc_proj {c n i} (ho : Occ W (c.snoc (.proj n i)) l ty) : Occ W c l ty := by
  cases c with
  | neutral h es => exact occ_append_proj ho
  | _ => exact ho

theorem elimsOcc_cons_app {a es} (ho : ElimsOcc W (.app a :: es) l ty) :
    Occ W a l ty ∨ ElimsOcc W es l ty := by
  obtain ⟨b, hm, hb⟩ := ho
  rcases List.mem_cons.mp hm with hm | hm
  · cases hm; exact Or.inl hb
  · exact Or.inr ⟨b, hm, hb⟩

theorem elimsOcc_mono {es es'} (ho : ElimsOcc W es l ty) (hs : ∀ e ∈ es, e ∈ es') :
    ElimsOcc W es' l ty := by
  obtain ⟨b, hm, hb⟩ := ho
  exact ⟨b, hs _ hm, hb⟩

theorem elimsOcc_appElims {args} (ho : ElimsOcc W (appElims args) l ty) : ListOcc W args l ty := by
  obtain ⟨b, hm, hb⟩ := ho
  simp only [appElims, List.mem_map, CElim.app.injEq] at hm
  obtain ⟨a, ha, rfl⟩ := hm
  exact ⟨a, ha, hb⟩

theorem leadingArgs_fst_mem : ∀ {es : List CElim} {a : CVal}, a ∈ (leadingArgs es).1 →
    CElim.app a ∈ es
  | [], _, h => by simp [leadingArgs] at h
  | .app b :: es, a, h => by
    simp only [leadingArgs, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (leadingArgs_fst_mem h)
  | .proj .. :: _, _, h => by simp [leadingArgs] at h

theorem leadingArgs_snd_mem : ∀ {es : List CElim} {e : CElim}, e ∈ (leadingArgs es).2 → e ∈ es
  | [], _, h => by simp [leadingArgs] at h
  | .app _ :: es, _, h => List.mem_cons_of_mem _ (leadingArgs_snd_mem (es := es) h)
  | .proj .. :: _, _, h => h

theorem appArgs_mem : ∀ {es : List CElim} {args : List CVal} {a : CVal}, appArgs es = some args →
    a ∈ args → CElim.app a ∈ es
  | [], args, a, h, ha => by simp [appArgs] at h; subst h; simp at ha
  | .app b :: es, args, a, h, ha => by
    simp only [appArgs, Option.map_eq_some_iff] at h
    obtain ⟨rest, hr, rfl⟩ := h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (appArgs_mem hr ha)
  | .proj .. :: _, _, _, h, _ => by simp [appArgs] at h

/-- An occurrence in a leading argument occurs in the spine. -/
theorem listOcc_leading {es : List CElim} {xs : List CVal}
    (hs : ∀ a ∈ xs, a ∈ (leadingArgs es).1) (ho : ListOcc W xs l ty) : ElimsOcc W es l ty := by
  obtain ⟨a, ha, hb⟩ := ho
  exact ⟨a, leadingArgs_fst_mem (hs a ha), hb⟩

/-- An occurrence in a spine's arguments occurs in the spine. -/
theorem listOcc_appArgs {es : List CElim} {args xs : List CVal} (h : appArgs es = some args)
    (hs : ∀ a ∈ xs, a ∈ args) (ho : ListOcc W xs l ty) : ElimsOcc W es l ty := by
  obtain ⟨a, ha, hb⟩ := ho
  exact ⟨a, appArgs_mem h (hs a ha), hb⟩

theorem envOcc_mono {σ c e} (ho : EnvOcc W σ c l ty) (hm : ∀ i, Mentions W c i → Mentions W e i) :
    EnvOcc W σ e l ty := by
  obtain ⟨i, a, hi, hc, ha⟩ := ho
  exact ⟨i, a, hm i hi, hc, ha⟩

theorem envOcc_push {σ : CEnv} {x : CVal} {b : Std.U32} (ho : EnvOcc W (σ.push x) b l ty) :
    Occ W x l ty ∨ ∃ i a, Mentions W b (i + 1) ∧ σ.cell i = some a ∧ Occ W a l ty := by
  obtain ⟨i, a, hi, hc, ha⟩ := ho
  cases i with
  | zero =>
    simp only [CEnv.cell_push_zero, Option.some.injEq] at hc
    subst hc; exact Or.inl ha
  | succ i => exact Or.inr ⟨i, a, hi, hc, ha⟩

theorem envOcc_empty {s e} : ¬ EnvOcc W (.mk s []) e l ty := by
  rintro ⟨i, a, -, hc, -⟩
  simp [CEnv.cell, CEnv.cells] at hc

theorem envOcc_root {ps us e} : ¬ EnvOcc W (CEnv.root ps us) e l ty := envOcc_empty

/-- An occurrence in the cells a closure's terms mention occurs in the
closure's environment as the closure term mentions it. -/
theorem envOcc_agree {σ σ' e d b i a} (hA : Agree W e σ σ')
    (hm : ∀ j, ClosureMentions W d b j → Mentions W e j) (hi : ClosureMentions W d b i)
    (hc : σ'.cell i = some a) (ha : Occ W a l ty) : EnvOcc W σ e l ty :=
  ⟨i, a, hm i hi, by rw [hA.2 i (hm i hi)]; exact hc, ha⟩

end Shapes


mutual

/-- **An occurrence in a tag variant occurs in the code**: variation keeps the
rigid heads, the head types and the shape, and captured cells and spine
arguments vary cell by cell. -/
theorem Occ.tagBack {W : World} :
    ∀ {c c' : CVal} {l : Nat} {ty : CVal}, TagVariant W.ClassFits c c' → Occ W c' l ty → Occ W c l ty
  | _, _, _, _, hv, .head => by
    cases hv with
    | neutral hh _ => cases hh; exact .head
  | _, _, _, _, hv, .headTy ho => by
    cases hv with
    | neutral hh _ => exact .headTy (OccHead.tagBack hh ho)
  | _, _, _, _, hv, .arg hm ho => by
    cases hv with
    | neutral _ hs =>
      obtain ⟨a, ha, hva⟩ := CElim.TagVariants.app_rev hs _ hm
      exact .arg ha (Occ.tagBack hva ho)
  | _, _, _, _, hv, .lam hcm hcell ho => by
    cases hv with
    | lam hσ =>
      obtain ⟨a, ha, hva⟩ := CEnv.TagVariant.cell_rev hσ hcell
      exact .lam hcm ha (Occ.tagBack hva ho)
  | _, _, _, _, hv, .pi hcm hcell ho => by
    cases hv with
    | pi hσ =>
      obtain ⟨a, ha, hva⟩ := CEnv.TagVariant.cell_rev hσ hcell
      exact .pi hcm ha (Occ.tagBack hva ho)
  | _, _, _, _, hv, .lamTypeDom ho => by
    cases hv with
    | lamType hd _ => exact .lamTypeDom (Occ.tagBack hd ho)
  | _, _, _, _, hv, .lamTypeEnv hm hcell ho => by
    cases hv with
    | lamType _ hσ =>
      obtain ⟨a, ha, hva⟩ := CEnv.TagVariant.cell_rev hσ hcell
      exact .lamTypeEnv hm ha (Occ.tagBack hva ho)

theorem OccHead.tagBack {W : World} :
    ∀ {h h' : CHead} {l : Nat} {ty : CVal}, CHead.TagVariant W.ClassFits h h' → OccHead W h' l ty →
      OccHead W h l ty
  | _, _, _, _, hh, .rigid ho => by cases hh; exact .rigid ho
  | _, _, _, _, hh, .loc ho => by cases hh; exact .loc ho

end

theorem occ_localCode {W : World} {lc : LocalCode} {i l ty} (hb : lc.ty.Below 0) :
    ¬ Occ W (lc.code i) l ty := by
  intro ho
  rcases occ_neutral_inv ho with h | ⟨_, hm, _⟩
  · cases h with
    | headTy hh => cases hh with | loc ho => exact Occ.not_below_zero hb ho
    | arg hm => simp at hm
  · simp at hm

/-- **Every rigid variable a judgment's results reach occurs in its inputs**,
in a frame whose local types mention no rigid variable. -/
theorem Derives.occ {W Δ f} (h : Derives W Δ f) :
    (∀ i l, Δ.locals i = some l → l.ty.Below 0) → f.OccOK W := by
  induction h with
  | bound hn hc => intro _ l ty hp; exact ⟨_, _, .bound hn, hc, hp⟩
  | free hn hl => intro hfr l ty hp; exact absurd hp (occ_localCode (hfr _ _ hl))
  | sort hn hl hv => intro _ l ty hp; subst hv; exact absurd hp occ_sort
  | const hn ha hc hv => intro _ l ty hp; subst hv; exact absurd hp occ_const_nil
  | nat hn hk => intro _ l ty hp; exact absurd hp occ_nat
  | str hn => intro _ l ty hp; exact absurd hp occ_str
  | lam hn hA =>
    intro _ l ty hp
    cases hp with
    | lam hi hc ho => exact envOcc_agree hA (fun j hj => hj.elim (.lamD hn) (.lamB hn)) hi hc ho
  | pi hn hA =>
    intro _ l ty hp
    cases hp with
    | pi hi hc ho => exact envOcc_agree hA (fun j hj => hj.elim (.piD hn) (.piB hn)) hi hc ho
  | app hn _ _ _ ihf iha ihr =>
    intro hfr l ty hp
    rcases ihr hfr l ty hp with h | h
    · exact envOcc_mono (ihf hfr l ty h) fun _ hm => .appF hn hm
    · exact envOcc_mono (iha hfr l ty h) fun _ hm => .appA hn hm
  | letE hn _ _ ihv ihb =>
    intro hfr l ty hp
    rcases envOcc_push (ihb hfr l ty hp) with h | ⟨i, a, hi, hc, ha⟩
    · exact envOcc_mono (ihv hfr l ty h) fun _ hm => .letV hn hm
    · exact ⟨i, a, .letB hn hi, hc, ha⟩
  | proj hn _ _ ihs ihp =>
    intro hfr l ty hp
    exact envOcc_mono (ihs hfr l ty (ihp hfr l ty hp)) fun _ hm => .proj hn hm
  | beta _ ihb =>
    intro hfr l ty hp
    rcases envOcc_push (ihb hfr l ty hp) with h | ⟨i, a, hi, hc, ha⟩
    · exact Or.inr h
    · exact Or.inl (.lam (Or.inr hi) hc ha)
  | succLit _ => intro _ l ty hp; exact absurd hp occ_nat
  | neutralApp _ => intro _ l ty hp; exact occ_append_app hp
  | elimsNil => intro _ l ty hp; exact Or.inl hp
  | elimsApp _ _ iha ihes =>
    intro hfr l ty hp
    rcases ihes hfr l ty hp with h | h
    · rcases iha hfr l ty h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨_, List.mem_cons_self, h⟩
    · exact Or.inr (elimsOcc_mono h fun _ hm => List.mem_cons_of_mem _ hm)
  | elimsProjRed _ _ _ _ ihw ihp ihes =>
    intro hfr l ty hp
    rcases ihes hfr l ty hp with h | h
    · exact Or.inl (ihw hfr l ty (ihp hfr l ty h))
    · exact Or.inr (elimsOcc_mono h fun _ hm => List.mem_cons_of_mem _ hm)
  | elimsProj _ _ _ ihp ihes =>
    intro hfr l ty hp
    rcases ihes hfr l ty hp with h | h
    · exact Or.inl (ihp hfr l ty h)
    · exact Or.inr (elimsOcc_mono h fun _ hm => List.mem_cons_of_mem _ hm)
  | ctorProj _ _ _ hget => intro _ l ty hp; exact .arg (List.mem_of_getElem? hget) hp
  | neutralProj _ => intro _ l ty hp; exact occ_append_proj hp
  | strProj _ _ _ ihsc ihw ihp =>
    intro hfr l ty hp; exact ihsc hfr l ty (ihw hfr l ty (ihp hfr l ty hp))
  | strNil _ _ _ _ _ hchC hniC _ _ iha _ =>
    intro hfr l ty hp
    rcases iha hfr l ty hp with h | h
    · exact occ_named hniC h
    · exact occ_named hchC h
  | strCons _ _ _ _ hchC hcoC hcnC _ _ _ _ _ ihL ih1 ih2 ih3 ih4 _ =>
    intro hfr l ty hp
    rcases ih4 hfr l ty hp with h | h
    · rcases ih3 hfr l ty h with h | h
      · rcases ih1 hfr l ty h with h | h
        · exact occ_named hcoC h
        · exact occ_named hchC h
      · rcases ih2 hfr l ty h with h | h
        · exact occ_named hcnC h
        · exact occ_nat h
    · exact ihL hfr l ty h
  | strCtor _ _ _ holC _ ihL iha =>
    intro hfr l ty hp
    exfalso
    rcases iha hfr l ty hp with h | h
    · exact occ_named holC h
    · exact ihL hfr l ty h
  | stringIO _ hn => intro _ l ty hp; exact absurd hp (occ_named hn)
  | stringFull _ hn _ _ _ _ _ _ _ _ _ _ _ _ _ _ => intro _ l ty hp; exact absurd hp (occ_named hn)
  | whnfRefl => intro _ l ty hp; exact hp
  | whnfStep _ _ ihs ihw => intro hfr l ty hp; exact ihs hfr l ty (ihw hfr l ty hp)
  | stepLocal _ _ ihev ihel =>
    intro hfr l ty hp
    rcases ihel hfr l ty hp with h | h
    · exact absurd (ihev hfr l ty h) envOcc_empty
    · exact occ_of_elims h
  | stepNative _ _ _ _ _ hr _ _ => intro _ l ty hp; exact absurd hp (occ_nativeResult hr)
  | stepDelta _ _ _ _ _ _ ihev ihel =>
    intro hfr l ty hp
    rcases ihel hfr l ty hp with h | h
    · exact absurd (ihev hfr l ty h) envOcc_root
    · exact occ_of_elims h
  | stepIota _ _ _ hm0 _ _ _ _ hca _ _ _ _ _ _ _ _ _ ihK ihE ihW ihL _ ihrhs ihapp ihrest =>
    intro hfr l ty hp
    rcases ihrest hfr l ty hp with h | h
    · rcases ihapp hfr l ty h with h | h
      · exact absurd (ihrhs hfr l ty h) envOcc_root
      · obtain ⟨a, ha, hb⟩ := elimsOcc_appElims h
        simp only [List.mem_append] at ha
        rcases ha with (ha | ha) | ha
        · exact occ_of_elims ⟨a, leadingArgs_fst_mem (List.mem_of_mem_take ha), hb⟩
        · have h3 := ihL hfr l ty (.arg (appArgs_mem hca (List.mem_of_mem_drop ha)) hb)
          have h0 := ihK hfr l ty (ihE hfr l ty (ihW hfr l ty h3))
          exact occ_of_elims ⟨_, leadingArgs_fst_mem (List.mem_of_getElem? hm0), h0⟩
        · exact occ_of_elims ⟨a, leadingArgs_fst_mem (List.mem_of_mem_drop ha), hb⟩
    · exact occ_of_elims (elimsOcc_mono h fun _ hm => leadingArgs_snd_mem hm)
  | stepQuot _ _ hm0 _ _ hf _ _ _ ihW _ ih1 ih2 ih3 =>
    intro hfr l ty hp
    rcases ih3 hfr l ty hp with h | h
    · rcases ih2 hfr l ty h with h | h
      · rcases ih1 hfr l ty h with h | h
        · exact occ_of_elims ⟨_, leadingArgs_fst_mem (List.mem_of_getElem? hf), h⟩
        · have h0 := ihW hfr l ty (.arg (by simp) h)
          exact occ_of_elims ⟨_, leadingArgs_fst_mem (List.mem_of_getElem? hm0), h0⟩
      · obtain ⟨a, ha, hb⟩ := elimsOcc_appElims h
        exact occ_of_elims ⟨a, leadingArgs_fst_mem (List.mem_of_mem_drop ha), hb⟩
    · exact occ_of_elims (elimsOcc_mono h fun _ hm => leadingArgs_snd_mem hm)
  | iotaPlain => intro _ l ty hp; exact hp
  | iotaKLike _ ihk => intro hfr l ty hp; exact ihk hfr l ty hp
  | etaSame => intro _ l ty hp; exact hp
  | etaExpand _ _ ihs => intro hfr l ty hp; exact ihs hfr l ty hp
  | litSame => intro _ l ty hp; exact hp
  | litNat hc => intro _ l ty hp; exact absurd hp (occ_natCtor hc)
  | litStr _ _ ihsc ihw => intro hfr l ty hp; exact ihsc hfr l ty (ihw hfr l ty hp)
  | kCtor _ _ _ hta _ _ _ _ hcc _ _ _ _ ihv ihw ihel _ _ _ =>
    intro hfr l ty hp
    rcases ihel hfr l ty hp with h | h
    · exact absurd h (occ_named hcc)
    · obtain ⟨a, ha, hb⟩ := elimsOcc_appElims h
      exact ihv hfr l ty (ihw hfr l ty (.arg (appArgs_mem hta (List.mem_of_mem_take ha)) hb))
  | structEta _ _ _ _ hta _ _ _ _ _ _ _ hcc _ _ ihv ihw _ ihel ihef =>
    intro hfr l ty hp
    rcases ihef hfr l ty hp with h | h
    · exact h
    · rcases ihel hfr l ty h with h | h
      · exact absurd h (occ_named hcc)
      · obtain ⟨a, ha, hb⟩ := elimsOcc_appElims h
        exact ihv hfr l ty (ihw hfr l ty (.arg (appArgs_mem hta (List.mem_of_mem_take ha)) hb))
  | etaFieldsDone => intro _ l ty hp; exact Or.inr hp
  | etaFieldsNext _ _ _ _ ihp iha ihr =>
    intro hfr l ty hp
    rcases ihr hfr l ty hp with h | h
    · exact Or.inl h
    · rcases iha hfr l ty h with h | h
      · exact Or.inr h
      · exact Or.inl (ihp hfr l ty h)
  | instNil => intro _ l ty hp; exact Or.inl hp
  | instCons _ _ _ _ ihw ihinst ihmany =>
    intro hfr l ty hp
    rcases ihmany hfr l ty hp with h | ⟨a', ha', hb⟩
    · rcases ihinst hfr l ty h with h | h
      · exact Or.inl (ihw hfr l ty h)
      · exact Or.inr ⟨_, List.mem_cons_self, h⟩
    · exact Or.inr ⟨a', List.mem_cons_of_mem _ ha', hb⟩
  | majorPremise _ _ _ _ _ ihct ihmany ihw ihdom =>
    intro hfr l ty hp
    rcases ihmany hfr l ty (ihw hfr l ty (ihdom hfr l ty hp)) with h | h
    · exact absurd h (ihct hfr l ty)
    · exact h
  | domLam _ ihev =>
    intro hfr l ty hp
    obtain ⟨i, a, hi, hc, ha⟩ := ihev hfr l ty hp
    exact .lam (Or.inl hi) hc ha
  | domPi _ ihev =>
    intro hfr l ty hp
    obtain ⟨i, a, hi, hc, ha⟩ := ihev hfr l ty hp
    exact .pi (Or.inl hi) hc ha
  | domLamType => intro _ l ty hp; exact .lamTypeDom hp
  | constType _ _ _ ihev => intro hfr l ty hp; exact envOcc_root (ihev hfr l ty hp)
  | headRigid => intro _ l ty hp; exact .rigid hp
  | headLoc => intro _ l ty hp; exact .loc hp
  | headConst _ _ _ _ ihct => intro hfr l ty hp; exact absurd hp (ihct hfr l ty)
  | inferBound hn hc _ ihv => intro hfr l ty hp; exact ⟨_, _, .bound hn, hc, ihv hfr l ty hp⟩
  | inferFree _ hl _ ihv =>
    intro hfr l ty hp; exact absurd (ihv hfr l ty hp) (occ_localCode (hfr _ _ hl))
  | inferSort _ _ _ hτ => intro _ l ty hp; subst hτ; exact absurd hp occ_sort
  | inferConst _ _ _ ihh => intro hfr l ty hp; have := ihh hfr l ty hp; cases this
  | inferNat _ _ hnm => intro _ l ty hp; exact absurd hp (occ_named hnm)
  | inferStr _ _ ihst => intro hfr l ty hp; exact absurd (ihst hfr l ty hp) occ_str
  | appIOUses hn _ _ _ _ _ _ ihf ihw iha ihinst =>
    intro hfr l ty hp
    rcases ihinst hfr l ty hp with h | h
    · exact envOcc_mono (ihf hfr l ty (ihw hfr l ty h)) fun _ hm => .appF hn hm
    · exact envOcc_mono (iha hfr l ty h) fun _ hm => .appA hn hm
  | appIOAvoids hn _ _ _ _ _ ihf ihw ihinst =>
    intro hfr l ty hp
    rcases ihinst hfr l ty hp with h | h
    · exact envOcc_mono (ihf hfr l ty (ihw hfr l ty h)) fun _ hm => .appF hn hm
    · exact absurd h occ_unused
  | appFullUses hn _ _ _ _ _ _ _ _ _ _ ihf ihw _ _ _ _ iha ihinst =>
    intro hfr l ty hp
    rcases ihinst hfr l ty hp with h | h
    · exact envOcc_mono (ihf hfr l ty (ihw hfr l ty h)) fun _ hm => .appF hn hm
    · exact envOcc_mono (iha hfr l ty h) fun _ hm => .appA hn hm
  | appFullAvoids hn _ _ _ _ _ _ _ _ _ ihf ihw _ _ _ _ ihinst =>
    intro hfr l ty hp
    rcases ihinst hfr l ty hp with h | h
    · exact envOcc_mono (ihf hfr l ty (ihw hfr l ty h)) fun _ hm => .appF hn hm
    · exact absurd h occ_unused
  | lamIO hn _ hA ihd =>
    intro hfr l ty hp
    cases hp with
    | lamTypeDom h => exact envOcc_mono (ihd hfr l ty h) fun _ hm => .lamD hn hm
    | lamTypeEnv hi hc ha =>
      exact envOcc_agree hA (fun j hj => hj.elim (.lamD hn) (.lamB hn)) (Or.inr hi) hc ha
  | lamFull hn _ _ _ _ _ _ hA _ _ ihd _ =>
    intro hfr l ty hp
    cases hp with
    | lamTypeDom h => exact envOcc_mono (ihd hfr l ty h) fun _ hm => .lamD hn hm
    | lamTypeEnv hi hc ha =>
      exact envOcc_agree hA (fun j hj => hj.elim (.lamD hn) (.lamB hn)) (Or.inr hi) hc ha
  | inferPi => intro _ l ty hp; exact absurd hp occ_sort
  | letIO hn _ _ ihv ihb =>
    intro hfr l ty hp
    rcases envOcc_push (ihb hfr l ty hp) with h | ⟨i, a, hi, hc, ha⟩
    · exact envOcc_mono (ihv hfr l ty h) fun _ hm => .letV hn hm
    · exact ⟨i, a, .letB hn hi, hc, ha⟩
  | letFull hn _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihv ihb =>
    intro hfr l ty hp
    rcases envOcc_push (ihb hfr l ty hp) with h | ⟨i, a, hi, hc, ha⟩
    · exact envOcc_mono (ihv hfr l ty h) fun _ hm => .letV hn hm
    · exact ⟨i, a, .letB hn hi, hc, ha⟩
  | inferProj hn _ _ _ ihs ihsv ihpt =>
    intro hfr l ty hp
    rcases ihpt hfr l ty hp with h | h
    · exact envOcc_mono (ihsv hfr l ty h) fun _ hm => .proj hn hm
    · exact envOcc_mono (ihs hfr l ty h) fun _ hm => .proj hn hm
  | ioOfFull _ ih => intro hfr l ty hp; exact ih hfr l ty hp
  | vSortIO => intro _ l ty hp; exact absurd hp occ_sort
  | vSortFull _ => intro _ l ty hp; exact absurd hp occ_sort
  | vNat _ hn => intro _ l ty hp; exact absurd hp (occ_named hn)
  | vStr _ ihst => intro hfr l ty hp; exact ihst hfr l ty hp
  | vLamIO _ ihdom =>
    intro hfr l ty hp
    cases hp with
    | lamTypeDom h => exact ihdom hfr l ty h
    | lamTypeEnv hi hc ha => exact .lam (Or.inr hi) hc ha
  | vLamFull _ _ _ _ _ _ _ _ ihdom _ =>
    intro hfr l ty hp
    cases hp with
    | lamTypeDom h => exact ihdom hfr l ty h
    | lamTypeEnv hi hc ha => exact .lam (Or.inr hi) hc ha
  | vPiIO => intro _ l ty hp; exact absurd hp occ_sort
  | vPiFull => intro _ l ty hp; exact absurd hp occ_sort
  | vLamTypeFull => intro _ l ty hp; exact absurd hp occ_sort
  | vNeutral _ _ ihh ihsp =>
    intro hfr l ty hp
    rcases ihsp hfr l ty hp with h | h | h
    · exact occ_neutral_extend h
    · exact .headTy (ihh hfr l ty h)
    · exact occ_of_elims h
  | vtypeVariant hv _ ih => intro hfr l ty hp; exact Occ.tagBack hv (ih hfr l ty hp)
  | spineNil => intro _ l ty hp; exact Or.inr (Or.inl hp)
  | spineAppIO _ _ _ _ ihw ihinst ihsp =>
    intro hfr l ty hp
    rcases ihsp hfr l ty hp with h | h | h
    · rcases occ_snoc_app h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨_, List.mem_cons_self, h⟩)
    · rcases ihinst hfr l ty h with h | h
      · exact Or.inr (Or.inl (ihw hfr l ty h))
      · exact Or.inr (Or.inr ⟨_, List.mem_cons_self, h⟩)
    · exact Or.inr (Or.inr (elimsOcc_mono h fun _ hm => List.mem_cons_of_mem _ hm))
  | spineAppFull _ _ _ _ _ _ _ _ ihw _ _ _ _ ihinst ihsp =>
    intro hfr l ty hp
    rcases ihsp hfr l ty hp with h | h | h
    · rcases occ_snoc_app h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨_, List.mem_cons_self, h⟩)
    · rcases ihinst hfr l ty h with h | h
      · exact Or.inr (Or.inl (ihw hfr l ty h))
      · exact Or.inr (Or.inr ⟨_, List.mem_cons_self, h⟩)
    · exact Or.inr (Or.inr (elimsOcc_mono h fun _ hm => List.mem_cons_of_mem _ hm))
  | spineProj _ _ ihpt ihsp =>
    intro hfr l ty hp
    rcases ihsp hfr l ty hp with h | h | h
    · exact Or.inl (occ_snoc_proj h)
    · rcases ihpt hfr l ty h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (elimsOcc_mono h fun _ hm => List.mem_cons_of_mem _ hm))
  | instPi _ ihev =>
    intro hfr l ty hp
    rcases envOcc_push (ihev hfr l ty hp) with h | ⟨i, a, hi, hc, ha⟩
    · exact Or.inr h
    · exact Or.inl (.pi (Or.inr hi) hc ha)
  | instLamType _ ihinf =>
    intro hfr l ty hp
    rcases envOcc_push (ihinf hfr l ty hp) with h | ⟨i, a, hi, hc, ha⟩
    · exact Or.inr h
    · exact Or.inl (.lamTypeEnv hi hc ha)
  | projType _ hsa _ _ _ _ _ _ _ _ _ _ _ _ ihw _ ihct ihmany ihfields ihw2 ihdom _ =>
    intro hfr l ty hp
    have h := ihw2 hfr l ty (ihdom hfr l ty hp)
    rcases ihfields hfr l ty h with h | h
    · exact Or.inl h
    · rcases ihmany hfr l ty h with h | h
      · exact absurd h (ihct hfr l ty)
      · obtain ⟨a, ha, hb⟩ := h
        exact Or.inr (ihw hfr l ty (.arg (appArgs_mem hsa (List.mem_of_mem_take ha)) hb))
  | projFieldsDone => intro _ l ty hp; exact Or.inr hp
  | projFieldsUses _ _ _ _ _ _ _ _ _ ihw _ _ ihproj ihinst ihrest =>
    intro hfr l ty hp
    rcases ihrest hfr l ty hp with h | h
    · exact Or.inl h
    · rcases ihinst hfr l ty h with h | h
      · exact Or.inr (ihw hfr l ty h)
      · exact Or.inl (ihproj hfr l ty h)
  | projFieldsAvoids _ _ _ _ _ _ ihw ihinst ihrest =>
    intro hfr l ty hp
    rcases ihrest hfr l ty hp with h | h
    · exact Or.inl h
    · rcases ihinst hfr l ty h with h | h
      · exact Or.inr (ihw hfr l ty h)
      · exact absurd h occ_unused
  | _ => intro _; trivial

end Kernel.Proof.Nbe
