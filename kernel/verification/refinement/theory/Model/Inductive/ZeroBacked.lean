module

public import Model.Inductive.ZeroIh
public import SessionTheory.Inductive.StageInj

/-!
# Backed ordinary edges (`Model.Inductive.ZeroBacked`)

1. Injectivity at a stage rule set beyond `ind_inj_at`: `Π` binders and bodies
   (`forallE_inj_at`), the indices of an older family (`ind_idx_inj_at`), and the distinctness of an
   older family and a `Π` (`ind_forallE_absurd_at`). Each reads the stage judgment in the
   predecessor (`stage_reading`), applies the predecessor's injectivity there, and comes back along
   the unfoldings (`slots_back`), as `ind_inj_at` does.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory

/-! ### 1. Injectivity at a stage rule set -/

section StageInjectivity

variable {ζ₀ : Sigs} {ι : IndSig} {ℓ : Nat} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}

noncomputable local instance : DecidableEq (Slot ι ℓ) := Classical.decEq _

theorem SlotsIn.indexType_there {P : Slot ι ℓ → Prop} {ι' : IndSig} (B : Inductive ζ₀ ι')
    (ls : Fin ι'.nlevels → Level ℓ) (s : Fin ι'.nsorts) {n : Nat}
    {ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {is : Fin (ι'.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hps : ∀ q, (ps q).SlotsIn P) (his : ∀ j, (is j).SlotsIn P) (i : Fin (ι'.nindices s)) :
    ((B.map (.step .refl)).indexType ls s ps is i).SlotsIn P := by
  have h : (B.map (.step .refl)).indexType ls s ps is i =
      ((B.indexType ls s (fun q => (Expr.var (Fin.castAdd _ q) : Expr ζ₀ ℓ (ι'.nparams + ι'.nindices s)))
        (fun j => .var (Fin.natAdd _ j)) i).map (.step .refl)).subst (Fin.append ps is) := by
    rw [Inductive.indexType_map, Inductive.indexType_subst]
    simp
  rw [h]
  refine (Expr.SlotsIn.of_step _).subst fun v => ?_
  refine Fin.addCases (fun q => ?_) (fun j => ?_) v
  · simpa only [Fin.append_left] using hps q
  · simpa only [Fin.append_right] using his j

variable (hE₀ : EnvWF E₀) (hI : InductiveBlockWF E₀ I) {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}
  (hK : K = stageFRules ∨ K = stageCRules ∨ K = stageR0Rules)
include hE₀ hI hK

/-- `Π`-injectivity at a stage rule set: convertible `Π`s have convertible domains and, over the
first domain, convertible bodies. -/
theorem forallE_inj_at {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (hΓ : (E₀.snoc (.inductive I))[Γ] ⊢[K] ok)
    {A A' : Expr (ζ₀.snoc (.inductive ι)) ℓ n} {B B' : Expr (ζ₀.snoc (.inductive ι)) ℓ (n + 1)}
    {u : Level ℓ}
    (h : (E₀.snoc (.inductive I))[Γ] ⊢[K] .forallE A B ≡ .forallE A' B' : .sort u) :
    TypeEqR (E₀.snoc (.inductive I)) K Γ A A' ∧ TypeEqR (E₀.snoc (.inductive I)) K (Γ.snoc A) B B' := by
  have hQ := stage_quotRegular hK
  have hF := stage_formation hK
  have hHead := headOK_stage (ℓ := ℓ) hE₀ hI hK
  obtain ⟨⟨uA, hA⟩, ⟨uB, hB⟩⟩ := DefeqR.forallE_inv h.left
  obtain ⟨⟨uA', hA'⟩, ⟨uB', hB'⟩⟩ := DefeqR.forallE_inv h.right
  have hΓA : (E₀.snoc (.inductive I))[Γ.snoc A] ⊢[K] ok := .snoc hΓ ⟨uA, hA⟩
  obtain ⟨SΓ, pΓ, rΓ, oΓ⟩ := ctx_slots_full hF hΓA
  obtain ⟨Sh, ph, bh, oh₁, oh₂, -⟩ := slots_full hF h
  have hS₀ : ∀ x ∈ SΓ ∪ Sh, Permitted K I x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact pΓ x hx
    · exact ph x hx
  obtain ⟨N, Ω, sl, hΩ, hsl, back⟩ := stage_reading hE₀ hI hK hS₀
  have hΓA' := rΓ Ω sl hΩ fun x hx => hsl x (by simp [hx])
  have hΓ' : E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ ok := by
    have .snoc h0 _ := hΓA'
    exact h0
  have h' := bh Ω sl hΓ' fun x hx => hsl x (by simp [hx])
  simp only [slotInterp, fun_instL_param, Level.inst_id] at h'
  obtain ⟨hAA, hBB⟩ := TypeEq.forallE_inj hE₀ hΓ' (.single ⟨_, h'⟩)
  -- the domains
  obtain ⟨lA, hAl⟩ := TypeEq.sort_uniq hE₀ hΓ' hAA
  have hbackA := back hΓ (oΓ.1.mono fun x hx => by simp [hx]) (oh₁.1.mono fun x hx => by simp [hx])
    (oh₂.1.mono fun x hx => by simp [hx]) (t := .sort lA) trivial
    (by simpa [slotInterp, Level.inst_id] using hAl)
  have rA₁ := (slots_back hQ hHead hA).2
  have rA₂ := (slots_back hQ hHead hA').1
  have hAtyp : TypeEqR (E₀.snoc (.inductive I)) K Γ A A' :=
    .tail (.tail (.single ⟨_, rA₁⟩) ⟨_, hbackA⟩) ⟨_, rA₂⟩
  refine ⟨hAtyp, ?_⟩
  -- the bodies
  obtain ⟨lB, hBl⟩ := TypeEq.sort_uniq hE₀ hΓA' hBB
  have hbackB := back hΓA (oΓ.mono fun x hx => by simp [hx]) (oh₁.2.mono fun x hx => by simp [hx])
    (oh₂.2.mono fun x hx => by simp [hx]) (t := .sort lB) trivial
    (by simpa [slotInterp, Level.inst_id] using hBl)
  have hB'A : (E₀.snoc (.inductive I))[Γ.snoc A] ⊢[K] B' : .sort uB' :=
    DefeqR.snocConvTy (TypeEqR.symm hAtyp) hB'
  have rB₁ := (slots_back hQ hHead hB).2
  have rB₂ := (slots_back hQ hHead hB'A).1
  exact .tail (.tail (.single ⟨_, rB₁⟩) ⟨_, hbackB⟩) ⟨_, rB₂⟩

/-- An older family is not convertible to a `Π` at a stage rule set. -/
theorem ind_forallE_absurd_at {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (hΓ : (E₀.snoc (.inductive I))[Γ] ⊢[K] ok) {ι' : IndSig} {η₀ : Head ζ₀ (.inductive ι')}
    {s : Fin ι'.nsorts} {ls : Fin ι'.nlevels → Level ℓ}
    {ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {is : Fin (ι'.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {A : Expr (ζ₀.snoc (.inductive ι)) ℓ n} {B : Expr (ζ₀.snoc (.inductive ι)) ℓ (n + 1)} {u : Level ℓ}
    (h : (E₀.snoc (.inductive I))[Γ] ⊢[K] .ind (.there η₀) s ls ps is ≡ .forallE A B : .sort u) : False := by
  have hF := stage_formation hK
  obtain ⟨SΓ, pΓ, rΓ, -⟩ := ctx_slots_full hF hΓ
  obtain ⟨Sh, ph, bh, -, -, -⟩ := slots_full hF h
  have hS₀ : ∀ x ∈ SΓ ∪ Sh, Permitted K I x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact pΓ x hx
    · exact ph x hx
  obtain ⟨N, Ω, sl, hΩ, hsl, -⟩ := stage_reading hE₀ hI hK hS₀
  have hΓ' := rΓ Ω sl hΩ fun x hx => hsl x (by simp [hx])
  have h' := bh Ω sl hΓ' fun x hx => hsl x (by simp [hx])
  simp only [slotInterp, fun_instL_param, Level.inst_id] at h'
  exact typeEq_ind_forallE_absurd hE₀ hΓ' (.single ⟨_, h'⟩)

/-- Index injectivity of an older family at a stage rule set. -/
theorem ind_idx_inj_at {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (hΓ : (E₀.snoc (.inductive I))[Γ] ⊢[K] ok) {ι' : IndSig} {η₀ : Head ζ₀ (.inductive ι')}
    {s : Fin ι'.nsorts} {ls₁ ls₂ : Fin ι'.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {is₁ is₂ : Fin (ι'.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (h : (E₀.snoc (.inductive I))[Γ] ⊢[K] .ind (.there η₀) s ls₁ ps₁ is₁ ≡ .ind (.there η₀) s ls₂ ps₂ is₂ :
      .sort ((E₀.get η₀).block.level{ls₁})) :
    ∀ i, (E₀.snoc (.inductive I))[Γ] ⊢[K] is₁ i ≡ is₂ i :
      ((E₀.snoc (.inductive I)).get (.there η₀)).block.indexType ls₁ s ps₁ is₁ i := by
  intro i
  have hQ := stage_quotRegular hK
  have hF := stage_formation hK
  have hHead := headOK_stage (ℓ := ℓ) hE₀ hI hK
  have hB := inductiveWF_stage hE₀ hI hK (.there η₀)
  obtain ⟨SΓ, pΓ, rΓ, oΓ⟩ := ctx_slots_full hF hΓ
  obtain ⟨Sh, ph, bh, oh₁, oh₂, -⟩ := slots_full hF h
  have hS₀ : ∀ x ∈ SΓ ∪ Sh, Permitted K I x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact pΓ x hx
    · exact ph x hx
  obtain ⟨N, Ω, sl, hΩ, hsl, back⟩ := stage_reading hE₀ hI hK hS₀
  have hΓ' := rΓ Ω sl hΩ fun x hx => hsl x (by simp [hx])
  have h' := bh Ω sl hΓ' fun x hx => hsl x (by simp [hx])
  simp only [slotInterp, fun_instL_param, Level.inst_id] at h'
  obtain ⟨hls, -, hisE₀⟩ := Defeq.ind_inj hE₀ hΓ' h'
  subst hls
  -- typings of the indices in the extension
  obtain ⟨ps₁', is₁', hps₁', his₁', -⟩ := DefeqR.ind_inv h.left
  obtain ⟨ps₂', is₂', hps₂', his₂', -⟩ := DefeqR.ind_inv h.right
  have hi₁ : (E₀.snoc (.inductive I))[Γ] ⊢[K] is₁ i :
      ((E₀.snoc (.inductive I)).get (.there η₀)).block.indexType ls₁ s ps₁ is₁ i :=
    (hB.indexType_congr i hps₁' his₁').conv (his₁' i).right
  have hi₂ : (E₀.snoc (.inductive I))[Γ] ⊢[K] is₂ i :
      ((E₀.snoc (.inductive I)).get (.there η₀)).block.indexType ls₁ s ps₂ is₂ i :=
    (hB.indexType_congr i hps₂' his₂').conv (his₂' i).right
  -- the reading of the indices' conversion at the read index type
  obtain ⟨ps₁₀, is₁₀, hps₁₀, his₁₀, -⟩ := Defeq.ind_inv h'.left
  have hi₁E₀ := ((hE₀.inductiveWF η₀).indexType_congr i hps₁₀ his₁₀).conv (his₁₀ i).right
  obtain ⟨t, ht⟩ := hisE₀ i
  have hE := Defeq.retype hE₀ hΓ' ht hi₁E₀
  have hslp : ∀ q, (ps₁ q).SlotsIn (· ∈ SΓ ∪ Sh) := fun q => oh₁.1 q |>.mono fun x hx => by simp [hx]
  have hsli₁ : ∀ j, (is₁ j).SlotsIn (· ∈ SΓ ∪ Sh) := fun j => oh₁.2 j |>.mono fun x hx => by simp [hx]
  have hsli₂ : ∀ j, (is₂ j).SlotsIn (· ∈ SΓ ∪ Sh) := fun j => oh₂.2 j |>.mono fun x hx => by simp [hx]
  have hback := back hΓ (oΓ.mono fun x hx => by simp [hx]) (hsli₁ i) (hsli₂ i)
    (t := ((E₀.snoc (.inductive I)).get (.there η₀)).block.indexType ls₁ s ps₁ is₁ i)
    (by rw [block_there]; exact SlotsIn.indexType_there _ _ _ hslp hsli₁ i)
    (by rw [block_there, slotInterp_indexType]; exact hE)
  -- back in the extension
  obtain ⟨u, hT⟩ := hi₁.regular hQ
  have hTconv := (slots_back hQ hHead hT).2
  have h₁ := (slots_back hQ hHead hi₁).2
  have hmid := DefeqR.defeqDF hTconv.symm hback
  have h₂ := retype_at hE₀ hI hK hΓ (slots_back hQ hHead hi₂).1 hmid.right
  exact h₁.trans (hmid.trans h₂)

end StageInjectivity

/-! ### 2. Inverting convertible `Π`-telescopes over older families at `.noRec` -/

section PiInv

variable {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}

theorem teleEqNoRec_cons_zb {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {A₁ A₂ : Expr (ζ₀.snoc (.inductive ι)) ℓ n} (hA : TypeEqNoRec E₀ I Γ A₁ A₂) :
    ∀ {m : Nat} {Δ₁ Δ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ (n + 1) m},
      TeleEqNoRec E₀ I (Γ.snoc A₁) Δ₁ Δ₂ →
      TeleEqNoRec E₀ I Γ ((Ctx.nil.snoc A₁) ++ Δ₁) ((Ctx.nil.snoc A₂) ++ Δ₂)
  | _, .nil, .nil, .nil => .snoc .nil hA
  | _, .snoc Δ₁' B₁, .snoc Δ₂' B₂, .snoc hrest hB => by
    have ih := teleEqNoRec_cons_zb hA hrest
    refine .snoc ih ?_
    change TypeEqNoRec E₀ I (Γ ++ ((Ctx.nil.snoc A₁) ++ Δ₁')) B₁ B₂
    have happ : Γ ++ ((Ctx.nil.snoc A₁) ++ Δ₁') = (Γ.snoc A₁) ++ Δ₁' := by
      rw [← Tele.append_assoc]; rfl
    rwa [happ]

/-- Two convertible `Π`-telescopes over older families at `.noRec` have the same length,
binder-wise convertible telescopes and convertible families. -/
theorem pi_ind_typeEqNoRec_inv {ℓ : Nat} (hE₀ : EnvWF E₀) (hI : InductiveBlockWF E₀ I) :
    ∀ {k₁ k₂ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      (Δ₁ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n (n + k₁)) (Δ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n (n + k₂))
      {ι₁ ι₂ : IndSig} {η₁ : Head ζ₀ (.inductive ι₁)} {η₂ : Head ζ₀ (.inductive ι₂)}
      {s₁ : Fin ι₁.nsorts} {s₂ : Fin ι₂.nsorts}
      {ls₁ : Fin ι₁.nlevels → Level ℓ} {ls₂ : Fin ι₂.nlevels → Level ℓ}
      {ps₁ : Fin ι₁.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ (n + k₁)}
      {ps₂ : Fin ι₂.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ (n + k₂)}
      {is₁ : Fin (ι₁.nindices s₁) → Expr (ζ₀.snoc (.inductive ι)) ℓ (n + k₁)}
      {is₂ : Fin (ι₂.nindices s₂) → Expr (ζ₀.snoc (.inductive ι)) ℓ (n + k₂)},
      ((E₀.snoc (.inductive I))[Γ] ⊢[.noRec] ok) →
      TypeEqNoRec E₀ I Γ (Ctx.pi (Expr.ind (.there η₁) s₁ ls₁ ps₁ is₁) Δ₁)
        (Ctx.pi (Expr.ind (.there η₂) s₂ ls₂ ps₂ is₂) Δ₂) →
      ∃ (hk : k₁ = k₂),
        TeleEqNoRec E₀ I Γ Δ₁ (Δ₂.castEnd (congrArg (n + ·) hk.symm)) ∧
        ((E₀.snoc (.inductive I))[Γ ++ Δ₁] ⊢[.noRec] ok) ∧
        TypeEqNoRec E₀ I (Γ ++ Δ₁) (Expr.ind (.there η₁) s₁ ls₁ ps₁ is₁)
          ((Expr.ind (.there η₂) s₂ ls₂ ps₂ is₂).rename (Fin.cast (congrArg (n + ·) hk.symm))) := by
  intro k₁
  induction k₁ with
  | zero =>
    intro k₂ n Γ Δ₁ Δ₂ ι₁ ι₂ η₁ η₂ s₁ s₂ ls₁ ls₂ ps₁ ps₂ is₁ is₂ hΓ h
    have hΔ₁ : Δ₁ = .nil := tele_nil_of_eq_zi Δ₁
    subst hΔ₁
    cases k₂ with
    | zero =>
      have hΔ₂ : Δ₂ = .nil := tele_nil_of_eq_zi Δ₂
      subst hΔ₂
      refine ⟨rfl, .nil, hΓ, ?_⟩
      rwa [expr_rename_cast_rfl_zi]
    | succ k₂' =>
      obtain ⟨A₂, Δ₂', rfl⟩ := tele_cons_decomp_zi Δ₂
      rw [pi_castEnd_zi, pi_snoc_append_zi] at h
      obtain ⟨l, hl⟩ := TypeEqR.sort_uniq_at hE₀ hI (Or.inl rfl) hΓ h
      exact False.elim (ind_forallE_absurd_at hE₀ hI (Or.inl rfl) hΓ hl)
  | succ k₁' ih =>
    intro k₂ n Γ Δ₁ Δ₂ ι₁ ι₂ η₁ η₂ s₁ s₂ ls₁ ls₂ ps₁ ps₂ is₁ is₂ hΓ h
    obtain ⟨A₁, Δ₁', rfl⟩ := tele_cons_decomp_zi Δ₁
    cases k₂ with
    | zero =>
      have hΔ₂ : Δ₂ = .nil := tele_nil_of_eq_zi Δ₂
      subst hΔ₂
      rw [pi_castEnd_zi, pi_snoc_append_zi] at h
      obtain ⟨l, hl⟩ := TypeEqR.sort_uniq_at hE₀ hI (Or.inl rfl) hΓ (TypeEqR.symm h)
      exact False.elim (ind_forallE_absurd_at hE₀ hI (Or.inl rfl) hΓ hl)
    | succ k₂' =>
      obtain ⟨A₂, Δ₂', rfl⟩ := tele_cons_decomp_zi Δ₂
      rw [pi_castEnd_zi, pi_castEnd_zi, pi_snoc_append_zi, pi_snoc_append_zi] at h
      obtain ⟨l, hl⟩ := TypeEqR.sort_uniq_at hE₀ hI (Or.inl rfl) hΓ h
      obtain ⟨hA, hbody⟩ := forallE_inj_at hE₀ hI (Or.inl rfl) hΓ hl
      have hΓA : (E₀.snoc (.inductive I))[Γ.snoc A₁] ⊢[.noRec] ok := .snoc hΓ (TypeEqR.left hA)
      simp only [Expr.rename] at hbody
      obtain ⟨hk', htele', hΓ', hind'⟩ := ih Δ₁' Δ₂' hΓA hbody
      subst hk'
      have hApp : Γ ++ ((Ctx.nil.snoc A₁) ++ Δ₁') = (Γ.snoc A₁) ++ Δ₁' := by
        rw [← Tele.append_assoc]; rfl
      refine ⟨rfl, ?_, ?_, ?_⟩
      · have hcons := teleEqNoRec_cons_zb hA htele'
        have hcast : ∀ {a b : Nat} (hab : a = b) (D₁ D₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n a),
            TeleEqNoRec E₀ I Γ D₁ D₂ → TeleEqNoRec E₀ I Γ (D₁.castEnd hab) (D₂.castEnd hab) := by
          intro a b hab D₁ D₂ hD; subst hab; exact hD
        exact hcast (show n + 1 + k₁' = n + (k₁' + 1) by omega) _ _ hcons
      · have hcast : ∀ {a b : Nat} (hab : a = b) (D₁ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n a),
            ((E₀.snoc (.inductive I))[Γ ++ D₁] ⊢[.noRec] ok) →
            ((E₀.snoc (.inductive I))[Γ ++ D₁.castEnd hab] ⊢[.noRec] ok) := by
          intro a b hab D₁ hok; subst hab; exact hok
        exact hcast (show n + 1 + k₁' = n + (k₁' + 1) by omega) ((Ctx.nil.snoc A₁) ++ Δ₁')
          (by rwa [hApp])
      · have hcast : ∀ {a b : Nat} (hab : a = b) (D₁ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n a)
            (e₁ e₂ : Expr (ζ₀.snoc (.inductive ι)) ℓ b),
            TypeEqNoRec E₀ I (Γ ++ D₁) (e₁.rename (Fin.cast hab.symm)) (e₂.rename (Fin.cast hab.symm)) →
            TypeEqNoRec E₀ I (Γ ++ D₁.castEnd hab) e₁ (e₂.rename (Fin.cast rfl)) := by
          intro a b hab D₁ e₁ e₂ hte; subst hab
          rw [expr_rename_cast_rfl_zi, expr_rename_cast_rfl_zi] at hte
          rwa [expr_rename_cast_rfl_zi]
        apply hcast (show n + 1 + k₁' = n + (k₁' + 1) by omega) ((Ctx.nil.snoc A₁) ++ Δ₁')
        rw [hApp]
        have hrfl_ren : (Expr.ind (.there η₂) s₂ ls₂
            (fun a => (ps₂ a).rename (Fin.cast (show n + (k₁' + 1) = n + 1 + k₁' by omega)))
            (fun a => (is₂ a).rename (Fin.cast (show n + (k₁' + 1) = n + 1 + k₁' by omega)))).rename
              (Fin.cast rfl) =
            (Expr.ind (.there η₂) s₂ ls₂ ps₂ is₂).rename (Fin.cast (show n + (k₁' + 1) = n + 1 + k₁' by omega)) := by
          rw [expr_rename_cast_rfl_zi]; rfl
        rw [hrfl_ren] at hind'
        exact hind'

end PiInv

end Model
