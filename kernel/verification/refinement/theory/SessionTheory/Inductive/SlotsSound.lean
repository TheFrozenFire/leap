module

public import SessionTheory.Inductive.Slots
public import SessionTheory.Inductive.TeleApps
public import SessionTheory.Inductive.HeadSubst

@[expose] public section

/-!
# Judgments of a Stage Read in the Predecessor (L1)

A judgment of the extension `E₀.snoc (.inductive I)` at a rule set allowing only formation rules at the new
head reads, behind a slot context typing the slots of its formation instances, as a judgment of `E₀`.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value

variable {ζ₀ : Sigs} {ι : IndSig} {ℓ : Nat}

/-- The head specification of a slot's role in the extension. -/
def slotSpec (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) : Slot ι ℓ → HeadSpec (ζ₀.snoc (.inductive ι)) ℓ
  | .fam s ls => indHeadSpec (E₀.snoc (.inductive I)) .here s ls
  | .ctor s c ls => canonCtorHeadSpec (E₀.snoc (.inductive I)) .here s c ls
  | .recr s ls l => recrHeadSpec (E₀.snoc (.inductive I)) .here s ls l

/-- A slot term typed in the slot context at the reading of its role's head type. -/
def SlotOK (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) {N : Nat} (Ω : Ctx ζ₀ ℓ 0 N)
    (sl : Slot ι ℓ → Expr ζ₀ ℓ N) (x : Slot ι ℓ) : Prop :=
  E₀[Ω ++ slotInterpCtx Level.param sl (slotSpec E₀ I x).tele] ⊢ ok ∧
  E₀[Ω ++ slotInterpCtx Level.param sl (slotSpec E₀ I x).tele] ⊢
    slotInterp Level.param sl (slotSpec E₀ I x).ret typ ∧
  E₀[Ω] ⊢ sl x : (slotInterpCtx Level.param sl (slotSpec E₀ I x).tele).pi
    (slotInterp Level.param sl (slotSpec E₀ I x).ret)

/-- A slot whose formation rule the rule set allows at the new head. -/
def Permitted (K : HeadRuleSet (ζ₀.snoc (.inductive ι))) (I : Inductive ζ₀ ι) : Slot ι ℓ → Prop
  | .fam _ _ => K.allow .here .indDF
  | .ctor _ _ _ => K.allow .here .ctorDF
  | .recr _ ls l => K.allow .here .recrDF ∧ I.RecAllowed ls l

/-- The reading of a judgment behind any slot context that types the slots of `S`. -/
def SlotsBody (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (S : Finset (Slot ι ℓ)) {n : Nat}
    (Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n) (e₁ e₂ t : Expr (ζ₀.snoc (.inductive ι)) ℓ n) : Prop :=
  ∀ {N : Nat} (Ω : Ctx ζ₀ ℓ 0 N) (sl : Slot ι ℓ → Expr ζ₀ ℓ N),
    E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ ok → (∀ x ∈ S, SlotOK E₀ I Ω sl x) →
    E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ slotInterp Level.param sl e₁ ≡ slotInterp Level.param sl e₂ :
      slotInterp Level.param sl t

theorem SlotsBody.mono {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {S S' : Finset (Slot ι ℓ)} {n : Nat}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {e₁ e₂ t : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hS : S ⊆ S') (h : SlotsBody E₀ I S Γ e₁ e₂ t) : SlotsBody E₀ I S' Γ e₁ e₂ t :=
  fun Ω sl hΓ hsl => h Ω sl hΓ fun x hx => hsl x (hS hx)

/-- A judgment of the extension with a finite set of permitted slots behind which it reads in `E₀`. -/
def SlotsSound (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (K : HeadRuleSet (ζ₀.snoc (.inductive ι))) {n : Nat}
    (Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n) (e₁ e₂ t : Expr (ζ₀.snoc (.inductive ι)) ℓ n) : Prop :=
  ∃ S : Finset (Slot ι ℓ), (∀ x ∈ S, Permitted K I x) ∧ SlotsBody E₀ I S Γ e₁ e₂ t

open Classical in
theorem slotsSound_family {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}
    {α : Type} [Finite α] {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {e₁ e₂ t : α → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (h : ∀ a, SlotsSound E₀ I K Γ (e₁ a) (e₂ a) (t a)) :
    ∃ S : Finset (Slot ι ℓ), (∀ x ∈ S, Permitted K I x) ∧ ∀ a, SlotsBody E₀ I S Γ (e₁ a) (e₂ a) (t a) := by
  have := Fintype.ofFinite α
  choose S hP hB using h
  refine ⟨Finset.univ.biUnion S, fun x hx => ?_, fun a => SlotsBody.mono ?_ (hB a)⟩
  · obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.mp hx
    exact hP a x ha
  · exact Finset.subset_biUnion_of_mem S (Finset.mem_univ a)

variable {N : Nat} (sl : Slot ι ℓ → Expr ζ₀ ℓ N)

theorem slotSubst_inst {n : Nat} (a : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotSubst Level.param sl (Subst.id.extend a) = Subst.id.extend (slotInterp Level.param sl a) := by
  funext v
  by_cases h : v.val < N + n
  · have hv : v = Fin.castSucc ⟨v.val, h⟩ := Fin.ext rfl
    rw [hv, Subst.extend_castSucc]
    simp only [slotSubst, Fin.val_castSucc]
    split
    · rfl
    · rename_i h'
      rw [show (⟨v.val - N, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨v.val - N, by omega⟩ from Fin.ext rfl,
        Subst.extend_castSucc]
      simp only [Subst.id, slotInterp]
      congr 1
      apply Fin.ext
      simp
      omega
  · have hv : v = Fin.last (N + n) := Fin.ext (by simp; omega)
    rw [hv, Subst.extend_last]
    simp only [slotSubst, Fin.val_last]
    rw [dite_eq_right_of_eq_false (by simp), show (⟨N + n - N, by omega⟩ : Fin (n + 1)) = Fin.last n from Fin.ext (by simp),
      Subst.extend_last]

theorem slotInterp_inst {n : Nat} (e' : Expr (ζ₀.snoc (.inductive ι)) ℓ (n + 1))
    (a : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl (e'.inst a) = (slotInterp Level.param sl e').inst (slotInterp Level.param sl a) := by
  rw [Expr.inst, slotInterp_subst, slotSubst_inst]
  rfl

theorem slotInterp_var_last {n : Nat} :
    slotInterp Level.param sl (.var (Fin.last n) : Expr (ζ₀.snoc (.inductive ι)) ℓ (n + 1)) =
      .var (Fin.last (N + n)) := by
  simp only [slotInterp]
  congr 1

theorem slotSubst_eq_extSubst {k n : Nat} (xs : Subst (ζ₀.snoc (.inductive ι)) ℓ k n) :
    slotSubst Level.param sl xs = extSubst (fun q => slotInterp Level.param sl (xs q)) := rfl

/-- A slot term applied to the readings of a node's arguments that are pairwise convertible at the slot's
telescope entries. -/
theorem slot_apps_congr {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {n : Nat} (Ω : Ctx ζ₀ ℓ 0 N)
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} (hΓ : E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ ok)
    {x : Slot ι ℓ} (hx : SlotOK E₀ I Ω sl x)
    {xs₁ xs₂ P : Fin (slotSpec E₀ I x).arity → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hP : ∀ q, ((slotSpec E₀ I x).tele.get q).subst xs₁ = P q)
    (h : ∀ q, E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ slotInterp Level.param sl (xs₁ q) ≡
      slotInterp Level.param sl (xs₂ q) : slotInterp Level.param sl (P q)) :
    E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ ((sl x).wkN n).apps (fun q => slotInterp Level.param sl (xs₁ q)) ≡
      ((sl x).wkN n).apps (fun q => slotInterp Level.param sl (xs₂ q)) :
        slotInterp Level.param sl ((slotSpec E₀ I x).ret.subst xs₁) := by
  rw [slotInterp_subst, slotSubst_eq_extSubst]
  refine tele_apps_congr Ω (slotInterpCtx Level.param sl Γ) hΓ hx.1 hx.2.1 hx.2.2 fun q => ?_
  rw [slotInterpCtx_get]
  have hq := h q
  rwa [← hP, slotInterp_subst, slotSubst_eq_extSubst] at hq

/-- An older expression substituted by the extension's terms reads as the expression substituted by their
readings. -/
theorem slotInterp_map_subst {m n : Nat} (Y : Expr ζ₀ ℓ m) (σ : Subst (ζ₀.snoc (.inductive ι)) ℓ m n) :
    slotInterp Level.param sl ((Y.map (.step .refl)).subst σ) =
      Y.subst (fun v => slotInterp Level.param sl (σ v)) := by
  rw [slotInterp_subst, slotInterp_map, Expr.instL_param, Expr.rename_subst]
  congr 1
  funext v
  exact slotSubst_natAdd _ _ σ v

@[simp] theorem fun_instL_param {k : Nat} (us : Fin k → Level ℓ) : us{(Level.param : Param ℓ → Level ℓ)} = us :=
  funext fun i => Level.inst_id (us i)

theorem append_slotInterp {a b n : Nat} (xs : Fin a → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (ys : Fin b → Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    Fin.append (fun q => slotInterp Level.param sl (xs q)) (fun q => slotInterp Level.param sl (ys q)) =
      fun q => slotInterp Level.param sl (Fin.append xs ys q) := by
  funext q
  refine Fin.addCases (fun i => ?_) (fun j => ?_) q <;> simp

theorem slotSpec_fam_get_subst (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) {n : Nat} (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (is : Fin (ι.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n) (q : Fin (slotSpec E₀ I (.fam s ls)).arity) :
    (((slotSpec E₀ I (.fam s ls)).tele.get q).subst (Fin.append ps is)) =
      Fin.append (fun p => (I.map (.step .refl)).paramType ls ps p)
        (fun i => (I.map (.step .refl)).indexType ls s ps is i) q :=
  indHeadSpec_get_subst _ _ s ls ps is q

theorem slotInterp_ind_here {n : Nat} (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n) (is : Fin (ι.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl (.ind .here s ls ps is) =
      ((sl (.fam s ls)).wkN n).apps (fun q => slotInterp Level.param sl (Fin.append ps is q)) := by
  simp only [slotInterp, fun_instL_param, append_slotInterp]

theorem slotSpec_ctor_get_subst (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (ls : Fin ι.nlevels → Level ℓ) {n : Nat} (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (fds : Fin (ι.ctors s c).nfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (q : Fin (slotSpec E₀ I (.ctor s c ls)).arity) :
    (((slotSpec E₀ I (.ctor s c ls)).tele.get q).subst (Fin.append ps (Fin.append fds recFds))) =
      Fin.append (fun p => (I.map (.step .refl)).paramType ls ps p)
        (Fin.append
          (fun f => (((I.map (.step .refl)).ctors s c).ordinary f).type{ls}.subst
            (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))
          (fun r => (((I.map (.step .refl)).ctors s c).recursive r).instantiatedType (I.map (.step .refl)) .here ls
            ps (Fin.append ps fds))) q :=
  canonCtorHeadSpec_get_subst _ _ s c ls ps fds recFds q

theorem slotSpec_ctor_ret_subst (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (ls : Fin ι.nlevels → Level ℓ) {n : Nat} (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (fds : Fin (ι.ctors s c).nfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    Expr.subst (m := (slotSpec E₀ I (.ctor s c ls)).arity) (Fin.append ps (Fin.append fds recFds))
        (slotSpec E₀ I (.ctor s c ls)).ret =
      .ind .here s ls ps fun i => ((I.map (.step .refl)).ctors s c).targetIndex ls ps fds i :=
  canonCtorHeadSpec_ret_subst _ _ s c ls ps fds recFds

theorem slotInterp_ctor_here {n : Nat} (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (fds : Fin (ι.ctors s c).nfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl (.ctor .here s c ls ps fds recFds) =
      ((sl (.ctor s c ls)).wkN n).apps (fun q => slotInterp Level.param sl (Fin.append ps (Fin.append fds recFds) q)) := by
  simp only [slotInterp, fun_instL_param, append_slotInterp]

section OlderHeads

variable {ι' : IndSig} (B : Inductive ζ₀ ι') (ls : Fin ι'.nlevels → Level ℓ) {n : Nat}
  (ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)

theorem slotInterp_paramType (p : Fin ι'.nparams) :
    slotInterp Level.param sl ((B.map (.step .refl)).paramType ls ps p) =
      B.paramType ls (fun q => slotInterp Level.param sl (ps q)) p := by
  have h : (B.map (.step .refl)).paramType ls ps p =
      ((B.paramType ls (fun q => (Expr.var q : Expr ζ₀ ℓ ι'.nparams)) p).map (.step .refl)).subst ps := by
    rw [Inductive.paramType_map, Inductive.paramType_subst]
    rfl
  rw [h, slotInterp_map_subst, Inductive.paramType_subst]
  rfl

theorem slotInterp_indexType (s : Fin ι'.nsorts) (is : Fin (ι'.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (i : Fin (ι'.nindices s)) :
    slotInterp Level.param sl ((B.map (.step .refl)).indexType ls s ps is i) =
      B.indexType ls s (fun q => slotInterp Level.param sl (ps q)) (fun j => slotInterp Level.param sl (is j)) i := by
  have h : (B.map (.step .refl)).indexType ls s ps is i =
      ((B.indexType ls s (fun q => (Expr.var (Fin.castAdd _ q) : Expr ζ₀ ℓ (ι'.nparams + ι'.nindices s)))
        (fun j => .var (Fin.natAdd _ j)) i).map (.step .refl)).subst (Fin.append ps is) := by
    rw [Inductive.indexType_map, Inductive.indexType_subst]
    simp
  rw [h, slotInterp_map_subst, Inductive.indexType_subst]
  simp

end OlderHeads

open Classical in
theorem forall_mem_union {P : Slot ι ℓ → Prop} {S₁ S₂ : Finset (Slot ι ℓ)} (h₁ : ∀ x ∈ S₁, P x)
    (h₂ : ∀ x ∈ S₂, P x) : ∀ x ∈ S₁ ∪ S₂, P x :=
  fun x hx => (Finset.mem_union.mp hx).elim (h₁ x) (h₂ x)

open Classical in
/-- **L1 (`slots_sound`).** -/
theorem slots_sound {E₀ : Env ζ₀} (hE₀ : EnvWF E₀) {I : Inductive ζ₀ ι}
    {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}
    (hK : ∀ k, K.allow .here k → k = .indDF ∨ k = .ctorDF ∨ k = .recrDF)
    {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {e₁ e₂ t : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (h : (E₀.snoc (.inductive I))[Γ] ⊢[K] e₁ ≡ e₂ : t) : SlotsSound E₀ I K Γ e₁ e₂ t := by
  induction h with
  | var _ ih =>
    obtain ⟨S, hP, hB⟩ := ih
    refine ⟨S, hP, fun Ω sl hΓ hsl => ?_⟩
    have h := hB Ω sl hΓ hsl
    rw [← slotInterpCtx_get] at h ⊢
    exact .var h
  | symm _ ih =>
    obtain ⟨S, hP, hB⟩ := ih
    exact ⟨S, hP, fun Ω sl hΓ hsl => (hB Ω sl hΓ hsl).symm⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨S₁, hP₁, hB₁⟩ := ih₁
    obtain ⟨S₂, hP₂, hB₂⟩ := ih₂
    refine ⟨S₁ ∪ S₂, fun x hx => (Finset.mem_union.mp hx).elim (hP₁ x) (hP₂ x), fun Ω sl hΓ hsl => ?_⟩
    exact (hB₁ Ω sl hΓ fun x hx => hsl x (Finset.mem_union_left _ hx)).trans
      (hB₂ Ω sl hΓ fun x hx => hsl x (Finset.mem_union_right _ hx))
  | sortDF =>
    refine ⟨∅, by simp, fun Ω sl _ _ => ?_⟩
    simp only [slotInterp, Level.inst_id]
    exact .sortDF
  | appDF _ _ _ _ _ iht iht' ihf iha ihr =>
    obtain ⟨S₁, hP₁, h₁⟩ := iht
    obtain ⟨S₂, hP₂, h₂⟩ := iht'
    obtain ⟨S₃, hP₃, h₃⟩ := ihf
    obtain ⟨S₄, hP₄, h₄⟩ := iha
    obtain ⟨S₅, hP₅, h₅⟩ := ihr
    refine ⟨S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅, forall_mem_union (forall_mem_union (forall_mem_union
      (forall_mem_union hP₁ hP₂) hP₃) hP₄) hP₅, fun Ω sl hΓ hsl => ?_⟩
    have ht := h₁ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    have ht' := h₂ Ω sl (hΓ.snoc ⟨_, ht⟩) fun x hx => hsl x (by simp [hx])
    have hf := h₃ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    have ha := h₄ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    have hr := h₅ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    simp only [slotInterp_inst] at hr ⊢
    exact .appDF ht ht' hf ha hr
  | lamDF _ _ _ _ _ iht iht' iht₂' ihe ihe' =>
    obtain ⟨S₁, hP₁, h₁⟩ := iht
    obtain ⟨S₂, hP₂, h₂⟩ := iht'
    obtain ⟨S₃, hP₃, h₃⟩ := iht₂'
    obtain ⟨S₄, hP₄, h₄⟩ := ihe
    obtain ⟨S₅, hP₅, h₅⟩ := ihe'
    refine ⟨S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅, forall_mem_union (forall_mem_union (forall_mem_union
      (forall_mem_union hP₁ hP₂) hP₃) hP₄) hP₅, fun Ω sl hΓ hsl => ?_⟩
    have ht := h₁ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    have hΓ₁ := hΓ.snoc ⟨_, ht.left⟩
    have hΓ₂ := hΓ.snoc ⟨_, ht.right⟩
    exact .lamDF ht (h₂ Ω sl hΓ₁ fun x hx => hsl x (by simp [hx])) (h₃ Ω sl hΓ₂ fun x hx => hsl x (by simp [hx]))
      (h₄ Ω sl hΓ₁ fun x hx => hsl x (by simp [hx])) (h₅ Ω sl hΓ₂ fun x hx => hsl x (by simp [hx]))
  | forallEDF _ _ _ iht ih₁ ih₂ =>
    obtain ⟨S₁, hP₁, h₁⟩ := iht
    obtain ⟨S₂, hP₂, h₂⟩ := ih₁
    obtain ⟨S₃, hP₃, h₃⟩ := ih₂
    refine ⟨S₁ ∪ S₂ ∪ S₃, forall_mem_union (forall_mem_union hP₁ hP₂) hP₃, fun Ω sl hΓ hsl => ?_⟩
    have ht := h₁ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    have hb₁ := h₂ Ω sl (hΓ.snoc ⟨_, ht.left⟩) fun x hx => hsl x (by simp [hx])
    have hb₂ := h₃ Ω sl (hΓ.snoc ⟨_, ht.right⟩) fun x hx => hsl x (by simp [hx])
    simp only [slotInterp, Level.inst_id] at ht hb₁ hb₂ ⊢
    exact .forallEDF ht hb₁ hb₂
  | defeqDF _ _ iht ihe =>
    obtain ⟨S₁, hP₁, h₁⟩ := iht
    obtain ⟨S₂, hP₂, h₂⟩ := ihe
    refine ⟨S₁ ∪ S₂, forall_mem_union hP₁ hP₂, fun Ω sl hΓ hsl => ?_⟩
    exact .defeqDF (h₁ Ω sl hΓ fun x hx => hsl x (by simp [hx])) (h₂ Ω sl hΓ fun x hx => hsl x (by simp [hx]))
  | beta _ _ _ _ _ _ iht iht' ihe' ihe iht'e ihee =>
    obtain ⟨S₁, hP₁, h₁⟩ := iht
    obtain ⟨S₂, hP₂, h₂⟩ := iht'
    obtain ⟨S₃, hP₃, h₃⟩ := ihe'
    obtain ⟨S₄, hP₄, h₄⟩ := ihe
    obtain ⟨S₅, hP₅, h₅⟩ := iht'e
    obtain ⟨S₆, hP₆, h₆⟩ := ihee
    refine ⟨S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅ ∪ S₆, forall_mem_union (forall_mem_union (forall_mem_union
      (forall_mem_union (forall_mem_union hP₁ hP₂) hP₃) hP₄) hP₅) hP₆, fun Ω sl hΓ hsl => ?_⟩
    have ht := h₁ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    have hΓ₁ := hΓ.snoc ⟨_, ht⟩
    have h5 := h₅ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    have h6 := h₆ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    simp only [slotInterp_inst] at h5 h6 ⊢
    exact .beta ht (h₂ Ω sl hΓ₁ fun x hx => hsl x (by simp [hx])) (h₃ Ω sl hΓ₁ fun x hx => hsl x (by simp [hx]))
      (h₄ Ω sl hΓ fun x hx => hsl x (by simp [hx])) h5 h6
  | zeta _ _ _ _ iht ihv ihr ihe =>
    obtain ⟨S₁, hP₁, h₁⟩ := iht
    obtain ⟨S₂, hP₂, h₂⟩ := ihv
    obtain ⟨S₃, hP₃, h₃⟩ := ihr
    obtain ⟨S₄, hP₄, h₄⟩ := ihe
    refine ⟨S₁ ∪ S₂ ∪ S₃ ∪ S₄, forall_mem_union (forall_mem_union (forall_mem_union hP₁ hP₂) hP₃) hP₄,
      fun Ω sl hΓ hsl => ?_⟩
    have h4 := h₄ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    simp only [slotInterp_inst] at h4 ⊢
    exact .zeta (h₁ Ω sl hΓ fun x hx => hsl x (by simp [hx])) (h₂ Ω sl hΓ fun x hx => hsl x (by simp [hx]))
      (h₃ Ω sl hΓ fun x hx => hsl x (by simp [hx])) h4
  | eta _ _ _ _ _ iht iht' ihtw ihew ihe =>
    obtain ⟨S₁, hP₁, h₁⟩ := iht
    obtain ⟨S₂, hP₂, h₂⟩ := iht'
    obtain ⟨S₃, hP₃, h₃⟩ := ihtw
    obtain ⟨S₄, hP₄, h₄⟩ := ihew
    obtain ⟨S₅, hP₅, h₅⟩ := ihe
    refine ⟨S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅, forall_mem_union (forall_mem_union (forall_mem_union
      (forall_mem_union hP₁ hP₂) hP₃) hP₄) hP₅, fun Ω sl hΓ hsl => ?_⟩
    have ht := h₁ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    have hΓ₁ := hΓ.snoc ⟨_, ht⟩
    have h3 := h₃ Ω sl hΓ₁ fun x hx => hsl x (by simp [hx])
    have h4 := h₄ Ω sl hΓ₁ fun x hx => hsl x (by simp [hx])
    simp only [slotInterp, Expr.wk, slotInterp_wkFrom] at h3 h4 ⊢
    exact .eta ht (h₂ Ω sl hΓ₁ fun x hx => hsl x (by simp [hx])) h3 h4 (h₅ Ω sl hΓ fun x hx => hsl x (by simp [hx]))
  | proofIrrel _ _ _ ihp ih₁ ih₂ =>
    obtain ⟨S₁, hP₁, h₁⟩ := ihp
    obtain ⟨S₂, hP₂, h₂⟩ := ih₁
    obtain ⟨S₃, hP₃, h₃⟩ := ih₂
    refine ⟨S₁ ∪ S₂ ∪ S₃, forall_mem_union (forall_mem_union hP₁ hP₂) hP₃, fun Ω sl hΓ hsl => ?_⟩
    have hp := h₁ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    simp only [slotInterp, Level.inst_id] at hp
    exact .proofIrrel hp (h₂ Ω sl hΓ fun x hx => hsl x (by simp [hx])) (h₃ Ω sl hΓ fun x hx => hsl x (by simp [hx]))
  | @indDF n Γ ι' η s ls ps₁ ps₂ is₁ is₂ _ _ hr ihps ihis =>
    obtain ⟨Sp, hPp, hBp⟩ := slotsSound_family ihps
    obtain ⟨Si, hPi, hBi⟩ := slotsSound_family ihis
    cases η with
    | here =>
      refine ⟨insert (.fam s ls) (Sp ∪ Si), fun x hx => ?_, fun Ω sl hΓ hsl => ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hr
        · exact forall_mem_union hPp hPi x hx
      have hx := hsl (.fam s ls) (Finset.mem_insert_self _ _)
      have h := slot_apps_congr sl Ω hΓ hx (xs₁ := Fin.append ps₁ is₁) (xs₂ := Fin.append ps₂ is₂)
        (slotSpec_fam_get_subst E₀ I s ls ps₁ is₁) fun q => by
        refine Fin.addCases (m := ι.nparams) (n := ι.nindices s) (fun p => ?_) (fun i => ?_) q
        · simp only [Fin.append_left]
          exact hBp p Ω sl hΓ fun x hx => hsl x (by simp [hx])
        · simp only [Fin.append_right]
          exact hBi i Ω sl hΓ fun x hx => hsl x (by simp [hx])
      rw [slotInterp_ind_here, slotInterp_ind_here]
      exact h
    | there η₀ =>
      refine ⟨Sp ∪ Si, forall_mem_union hPp hPi, fun Ω sl hΓ hsl => ?_⟩
      have hB : ((E₀.snoc (.inductive I)).get (.there η₀)).block = (E₀.get η₀).block.map (.step .refl) :=
        Entry.block_map _ _
      have hps := fun p => hBp p Ω sl hΓ fun x hx => hsl x (by simp [hx])
      have his := fun i => hBi i Ω sl hΓ fun x hx => hsl x (by simp [hx])
      simp only [hB, slotInterp_paramType, slotInterp_indexType] at hps his
      have h := Defeq.indDF hps his
      simpa [slotInterp, hB, Inductive.map] using h
  | @ctorDF n Γ ι' η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ _ _ _ _ _ _ hr ihps ihf ihr ihft ihrt iht =>
    obtain ⟨Sp, hPp, hBp⟩ := slotsSound_family ihps
    obtain ⟨Sf, hPf, hBf⟩ := slotsSound_family ihf
    obtain ⟨Sr, hPr, hBr⟩ := slotsSound_family ihr
    cases η with
    | here =>
      refine ⟨insert (.ctor s c ls) (Sp ∪ Sf ∪ Sr), fun x hx => ?_, fun Ω sl hΓ hsl => ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hr
        · exact forall_mem_union (forall_mem_union hPp hPf) hPr x hx
      have hx := hsl (.ctor s c ls) (Finset.mem_insert_self _ _)
      have h := slot_apps_congr sl Ω hΓ hx (xs₁ := Fin.append ps₁ (Fin.append fds₁ recFds₁))
        (xs₂ := Fin.append ps₂ (Fin.append fds₂ recFds₂))
        (slotSpec_ctor_get_subst E₀ I s c ls ps₁ fds₁ recFds₁) fun q => by
        refine Fin.addCases (m := ι.nparams) (fun p => ?_) (fun j => ?_) q
        · simp only [Fin.append_left]
          exact hBp p Ω sl hΓ fun x hx => hsl x (by simp [hx])
        · simp only [Fin.append_right]
          refine Fin.addCases (fun f => ?_) (fun r => ?_) j
          · simp only [Fin.append_left]
            exact hBf f Ω sl hΓ fun x hx => hsl x (by simp [hx])
          · simp only [Fin.append_right]
            exact hBr r Ω sl hΓ fun x hx => hsl x (by simp [hx])
      rw [slotSpec_ctor_ret_subst E₀ I s c ls ps₁ fds₁ recFds₁] at h
      rw [slotInterp_ctor_here, slotInterp_ctor_here]
      exact h
    | there η₀ => sorry
  | _ => sorry

end Leap.SessionTheory
