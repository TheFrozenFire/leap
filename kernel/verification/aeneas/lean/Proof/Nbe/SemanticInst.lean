import Proof.Nbe.SemanticLemmas
import Proof.Nbe.SemanticCompleteRuns
import Proof.Nbe.SemanticSpecViews

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

variable {history : Spec.DeclHistory}

/-! # The ordinary-Π case of `InstSound`

The instantiated type is the body evaluated under the argument; the fibre is
the body evaluated under a variable of the domain, at a level fresh for the
domain, the captured environment and its cells' instantiating values. Both
evaluations instantiate the kernel's one check of the body, under its own
variable, by the argument and by the fresh variable. Evaluation soundness gives
both the body's denotation at the argument's value, and realization meets
denotation on each side: the domain and both evaluations of the body are
evaluation results under complete environments, so they are not λ types
(`DerivesS.complete`). Directly witnessed views are realizations, so the
statement over selected views follows (`instSound_pi`). -/

universe v

/-- Finitely many cells: their chosen descriptors' instantiating values lie
below one level. -/
theorem cells_bound {σ : CEnv} {P : CVal → Descr → Prop}
    (h : ∀ i c, σ.cell i = some c → ∃ A, P c A) :
    ∃ K, ∀ i c, σ.cell i = some c → ∃ A, P c A ∧ ∀ e ∈ A.inst, e.val.Below K := by
  have hl : ∀ l : List InstEntry, ∃ K, ∀ e ∈ l, e.val.Below K := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons e l ih =>
      obtain ⟨k₁, h₁⟩ := CVal.exists_below e.val
      obtain ⟨k₂, h₂⟩ := ih
      refine ⟨max k₁ k₂, ?_⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨h₁.mono (Nat.le_max_left _ _), fun e' he' => (h₂ e' he').mono (Nat.le_max_right _ _)⟩
  have hn : ∀ n, ∃ K, ∀ i c, i < n → σ.cell i = some c →
      ∃ A, P c A ∧ ∀ e ∈ A.inst, e.val.Below K := by
    intro n
    induction n with
    | zero => exact ⟨0, fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨K, hK⟩ := ih
      rcases hc : σ.cell n with _ | c
      · refine ⟨K, fun i c' hi hc' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact hK i c' hi hc'
        · rw [hc] at hc'; cases hc'
      · obtain ⟨A, hA⟩ := h n c hc
        obtain ⟨K', hK'⟩ := hl A.inst
        refine ⟨max K K', fun i c' hi hc' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · obtain ⟨A', hA', hb⟩ := hK i c' hi hc'
          exact ⟨A', hA', fun e he => (hb e he).mono (Nat.le_max_left _ _)⟩
        · rw [hc] at hc'; cases hc'
          exact ⟨A, hA, fun e he => (hK' e he).mono (Nat.le_max_right _ _)⟩
  obtain ⟨K, hK⟩ := hn σ.cells.length
  refine ⟨K, fun i c hc => hK i c ?_ hc⟩
  by_contra hi
  have : σ.cells[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hi)
  simp [CEnv.cell, this] at hc

/-- An environment extended by a value instantiates the same environment
extended by a fresh source variable, the value instantiating the variable. -/
theorem envInst_push {W : World} {Δ : Ctx} {e : Std.U32} {σ : CEnv} {k : Nat} {D : CVal} {A : DescrTy}
    {c : CVal} (hσ : σ.Fresh k) :
    EnvInst W Δ e [⟨k, D, A, c⟩] (σ.push (.rigidVar k D)) (σ.push c) := by
  refine ⟨rfl, fun i a₀ _ h => ?_, fun i a₀ a _ h h' => ?_⟩
  · cases i with
    | zero => rfl
    | succ i => simp only [CEnv.cell_push_succ] at h ⊢; rw [h]; rfl
  · cases i with
    | zero =>
      simp only [CEnv.cell_push_zero, Option.some.injEq] at h h'
      subst h h'
      exact .var (List.mem_singleton.mpr rfl)
    | succ i =>
      simp only [CEnv.cell_push_succ] at h h'
      rw [h] at h'; cases h'
      exact .same fun j hj => by
        simp only [instLevels, List.map_cons, List.map_nil, List.mem_singleton] at hj
        subst hj; exact hσ.cell h

/-- An environment instantiates itself under no source variables. -/
theorem envInst_self {W : World} {Δ e σ} : EnvInst W Δ e [] σ σ :=
  ⟨rfl, fun _ _ _ h => by rw [h]; rfl, fun _ _ _ _ h h' => by
    rw [h] at h'; cases h'; exact .same fun _ hj => by simp [instLevels] at hj⟩

/-- Ready captures are good, by the typed fundamental lemma. -/
theorem ReadyCaptures.typed {V : Type v} [SetTheory V] {W : World} {R : Reading V} {Δ : Ctx}
    {θ : Valuation V} {σ : CEnv} {e : Std.U32} {ρ : Nat → V}
    (hc : ReadyCaptures W R Δ θ σ e ρ) (hRS : ReadySound W R) (hSW : SemWorld history W R)
    (hFS : FrameSat W R Δ θ) : TypedCaptures W R Δ θ σ e ρ :=
  ⟨hc, fun i a hm ha => by
    obtain ⟨A, hA, -⟩ := hc.2.2 i a hm ha
    exact (hRS Δ θ a A hSW hFS hA (hc.2.1 i a hm ha)).2.2⟩

/-- A code reducing to a sort is not a λ type. -/
theorem whnf_sort_not_lamType {W : World} {Δ x u} (h : WhnfD W Δ x (.sort u)) : ¬ x.IsLamType := by
  intro hx
  cases x with
  | lamType d σ b =>
    change Derives W Δ (.whnf (.lamType d σ b) (.sort u)) at h
    cases h with
    | whnfStep hs _ => cases hs
  | _ => exact hx

/-- A rigid variable at an evaluation of a domain term that is not a λ type is
ready at the term. -/
theorem readyVal_rigidVar {W : World} {Δ σ d k dc} (hd : EvalD W Δ σ d dc) (hdc : ¬ dc.IsLamType) :
    ReadyVal W Δ (.rigidVar k dc) ⟨.term σ d, []⟩ :=
  .code (.inst (ps := Δ.params) (sc := Δ.scope) (w := 0) .nil (.vNeutral .headRigid .spineNil) (.atom hdc)
    (.same fun _ hj => by simp [instLevels] at hj)) hd

variable {V : Type v} [SetTheory V]

/-- **The ordinary-Π instantiation on realizations**, from evaluation
soundness, the typed fundamental lemma, realization meeting denotation, ready
terms' denotations and fresh-variable invariance, for a capture-complete Π
and a complete argument in a complete frame of a world whose stored
declaration terms are closed. -/
theorem instMeaning_pi {W : World} {R : Reading V} (hE : EvalSound W R) (hRS : ReadySound W R)
    (hRD : RealizesDenote W R) (hWD : ReadyWellDenoted W R) (hFI : FreshInvariant W R)
    (hW : WorldComplete W) :
    ∀ Δ θ d σ b a τ code D B x T, SemWorld history W R → FrameSat W R Δ θ →
      LeafSat W R Δ θ (.pi d σ b) → LeafSat W R Δ θ a →
      TypeRealizes W Δ R θ (.pi d σ b) (.pi code D B) → ValDenotes W R Δ θ a x → x ∈ˢ D →
      PiCapturesSat W R Δ θ (.pi d σ b) → InstCompatible W Δ (.pi d σ b) a →
      FrameComplete W Δ → CVal.Complete W (.pi d σ b) → ValComplete W a →
      InstD W Δ (.pi d σ b) a τ → TypeRealizes W Δ R θ τ T → T.meaning = (B x).meaning := by
  intro Δ θ d σ b a τ code D B x T hSW hFS hLp hLa hp hx hxD hPC hc hΔc hPc haC hi hT
  have hdomC : ∀ dc, EvalD W Δ σ d dc → ValComplete W dc := fun dc hd => by
    obtain ⟨s, hs⟩ := hd.sized
    exact (hs.complete hW hΔc) (hPc.pi_env.mono fun _ hi => Or.inl hi)
  have hbodyL : ∀ c v, ValComplete W c → EvalD W Δ (σ.push c) b v → ¬ v.IsLamType := fun c v hc hv => by
    obtain ⟨s, hs⟩ := hv.sized
    exact ((hs.complete hW hΔc) (EnvComplete.push (m := Mentions W b)
      (hPc.pi_env.mono fun _ hi => Or.inr hi) hc)).2
  have hrf : ∀ i l, Δ.locals i = some l → l.ty.Below 0 := fun i l hl => (hFS i l hl).1
  cases hp with
  | @rPi _ _ _ _ _ dc D' Kr β Bk _ hd hD' _ _ hβ hB he =>
  cases hi with
  | instPi hτ =>
  obtain ⟨hPi, haR⟩ := hc
  cases hPi with
  | pi hdt hdts hD₁ hσ₁ hD₁f hbt hbts =>
  have hcells : ∀ i c, ClosureMentions W d b i → σ.cell i = some c → LeafSat W R Δ θ c :=
    fun _ _ hi hc => hLp.pi_cell hi hc
  obtain ⟨K, hcellsA⟩ := cells_bound (P := fun c A => ReadySat W R Δ θ c A) hPC
  have hden : ∀ i, ∃ y, ∀ c, ClosureMentions W d b i → σ.cell i = some c →
      ValDenotes W R Δ θ c y := by
    intro i
    by_cases hi : ClosureMentions W d b i
    · rcases hci : σ.cell i with _ | c
      · exact ⟨pt, fun _ _ h => by cases h⟩
      · obtain ⟨A, hA, -⟩ := hcellsA i c hci
        obtain ⟨⟨y, hy⟩, -⟩ := hRS Δ θ c A hSW hFS hA (hcells i c hi hci)
        exact ⟨y, fun c' _ h => by cases h; exact hy⟩
    · exact ⟨pt, fun _ h => absurd h hi⟩
  choose ρ hρ using hden
  -- The domain.
  have hcap' : ReadyCaptures W R Δ θ σ d ρ := ⟨fun i c hm hc => hρ i c (Or.inl hm) hc,
    fun i c hm hc => hcells i c (Or.inl hm) hc, fun i c hm hc => by
      obtain ⟨A, hA, -⟩ := hcellsA i c hc
      exact ⟨A, hA, (hRS Δ θ c A hSW hFS hA (hcells i c (Or.inl hm) hc)).2.1 _
        (hρ i c (Or.inl hm) hc)⟩⟩
  have hcap := ReadyCaptures.typed hcap' hRS hSW hFS
  have hRTd : ReadyTerm W Δ σ d _ [] := ⟨σ, _, _, .nil, hdt, envInst_self⟩
  obtain ⟨yd, hyd⟩ := (hWD Δ θ σ d _ [] ρ hSW hFS hcap hRTd).2
  obtain ⟨hvdc, ⟨_, -, hεd, -, hRdc⟩, hgdc, hLdc, -⟩ := hE Δ θ σ d _ [] dc ρ yd hSW hFS hcap hRTd hyd hd
  have hRTdc : ReadyTypeSat W R Δ θ dc := ReadySat.type
    ⟨hRdc .atom 0 (.atom (whnf_sort_not_lamType hdts)), fun e he => by
      rcases List.mem_append.mp he with he | he
      · exact hεd e he
      · cases he⟩ hdts
  have hdcL := (hdomC _ hd).2
  have hDm : D'.meaning = yd := hRD Δ θ dc D' yd hSW hFS hLdc hgdc hRTdc hdcL hD' hvdc
  -- The fibre, at a level fresh for everything it depends on.
  obtain ⟨k, hkK, hk1, hk2⟩ := exists_fresh [dc] [σ] (max K Kr)
  have hσk : σ.Fresh k := hk2 σ (by simp)
  have hdck : dc.Fresh k := hk1 dc (by simp)
  have hfr : ∀ i c, σ.cell i = some c → c.Fresh k := fun _ _ hc => hσk.cell hc
  have hFS₂ := hFS.bind hFI k dc x
  have hLdc₂ : LeafSat W R Δ (θ.bind k dc x) dc := ((hFI Δ θ k dc x dc hrf hdck).2.2.2).mp hLdc
  have hHS : HeadSat W R Δ (θ.bind k dc x) (.rigid k dc) := fun T' hT' => by
    rw [Valuation.bind_rigid]
    have hT'θ := ((hFI Δ θ k dc x dc hrf hdck).2.1 T').mpr hT'
    rw [hRD Δ θ dc T' yd hSW hFS hLdc hgdc hRTdc hdcL hT'θ hvdc, ← hDm]
    exact hxD
  have hLv₂ := LeafSat.rigidVar hHS hLdc₂
  have hRv : ReadyVal W Δ (.rigidVar k dc) ⟨.term σ d, []⟩ := readyVal_rigidVar hd hdcL
  have hvv₂ : ValDenotes W R Δ (θ.bind k dc x) (.rigidVar k dc) x := by
    have h := Sem.rigid (W := W) (R := R) (Δ := Δ) (θ := θ.bind k dc x) (k := k) (ty := dc)
    rwa [Valuation.bind_rigid] at h
  have hcap₂' : ReadyCaptures W R Δ (θ.bind k dc x) (σ.push (.rigidVar k dc)) b (push x ρ) := by
    refine ⟨fun i c hm hc => ?_, fun i c hm hc => ?_, fun i c hm hc => ?_⟩
    · cases i with
      | zero =>
        simp only [CEnv.cell_push_zero, Option.some.injEq] at hc
        subst hc; exact hvv₂
      | succ i =>
        simp only [CEnv.cell_push_succ] at hc
        exact ((hFI Δ θ k dc x c hrf (hfr i c hc)).1 _).mp (hρ i c (Or.inr hm) hc)
    · cases i with
      | zero =>
        simp only [CEnv.cell_push_zero, Option.some.injEq] at hc
        subst hc; exact hLv₂
      | succ i =>
        simp only [CEnv.cell_push_succ] at hc
        exact ((hFI Δ θ k dc x c hrf (hfr i c hc)).2.2.2).mp (hcells i c (Or.inr hm) hc)
    · cases i with
      | zero =>
        simp only [CEnv.cell_push_zero, Option.some.injEq] at hc
        subst hc
        have hs : ReadySat W R Δ (θ.bind k dc x) (.rigidVar k dc) ⟨.term σ d, []⟩ :=
          ⟨hRv, fun _ h => by cases h⟩
        exact ⟨_, hs, (hRS Δ _ _ _ hSW hFS₂ hs hLv₂).2.1 x hvv₂⟩
      | succ i =>
        simp only [CEnv.cell_push_succ] at hc
        obtain ⟨A, hA, hb⟩ := hcellsA i c hc
        have hs : ReadySat W R Δ (θ.bind k dc x) c A := ⟨hA.1, fun e he =>
          ((hFI Δ θ k dc x e.val hrf ((hb e he).fresh (le_of_max_le_left hkK))).2.2.2).mp (hA.2 e he)⟩
        have hLc := ((hFI Δ θ k dc x c hrf (hfr i c hc)).2.2.2).mp (hcells i c (Or.inr hm) hc)
        exact ⟨A, hs, (hRS Δ _ c A hSW hFS₂ hs hLc).2.1 _
          (((hFI Δ θ k dc x c hrf (hfr i c hc)).1 _).mp (hρ i c (Or.inr hm) hc))⟩
  have hcap₂ := ReadyCaptures.typed hcap₂' hRS hSW hFS₂
  have hRTb₂ : ReadyTerm W Δ (σ.push (.rigidVar k dc)) b _ [⟨_, _, .term σ d, .rigidVar k dc⟩] :=
    ⟨_, _, _, .cons .nil (by simp [instLevels]) hD₁ hRv, hbt, envInst_push hσ₁⟩
  obtain ⟨yb, hyb⟩ := (hWD Δ _ _ b _ _ _ hSW hFS₂ hcap₂ hRTb₂).2
  have hβk := hβ k (le_of_max_le_right hkK)
  obtain ⟨hvβ, ⟨_, -, hεβ, -, hRβ⟩, hgβ, hLβ, -⟩ := hE Δ _ _ b _ _ (β k) _ yb hSW hFS₂ hcap₂ hRTb₂ hyb hβk
  have hRTβ : ReadyTypeSat W R Δ (θ.bind k dc x) (β k) := ReadySat.type
    ⟨hRβ .atom 0 (.atom (whnf_sort_not_lamType hbts)), fun e he => by
      rcases List.mem_append.mp he with he | he
      · exact hεβ e he
      · simp only [List.mem_singleton] at he; subst he; exact hLv₂⟩ hbts
  have hBm : (Bk k x).meaning = yb :=
    hRD Δ _ (β k) (Bk k x) yb hSW hFS₂ hLβ hgβ hRTβ
      (hbodyL _ _ ⟨(CVal.Complete.rigid (hdomC _ hd).1 (by simp) (by simp)), fun h => h⟩ hβk)
      (hB k (le_of_max_le_right hkK) x hxD) hvβ
  -- The instantiated type.
  have hcapa' : ReadyCaptures W R Δ θ (σ.push a) b (push x ρ) := by
    refine ⟨fun i c hm hc => ?_, fun i c hm hc => ?_, fun i c hm hc => ?_⟩
    · cases i with
      | zero =>
        simp only [CEnv.cell_push_zero, Option.some.injEq] at hc
        subst hc; exact hx
      | succ i => exact hρ i c (Or.inr hm) hc
    · cases i with
      | zero =>
        simp only [CEnv.cell_push_zero, Option.some.injEq] at hc
        subst hc; exact hLa
      | succ i => exact hcells i c (Or.inr hm) hc
    · cases i with
      | zero =>
        simp only [CEnv.cell_push_zero, Option.some.injEq] at hc
        subst hc
        have hs : ReadySat W R Δ θ a ⟨.term σ d, []⟩ := ⟨haR, fun _ h => by cases h⟩
        exact ⟨_, hs, (hRS Δ θ a _ hSW hFS hs hLa).2.1 x hx⟩
      | succ i =>
        obtain ⟨A, hA, -⟩ := hcellsA i c hc
        exact ⟨A, hA, (hRS Δ θ c A hSW hFS hA (hcells i c (Or.inr hm) hc)).2.1 _ (hρ i c (Or.inr hm) hc)⟩
  have hcapa := ReadyCaptures.typed hcapa' hRS hSW hFS
  have hRTba : ReadyTerm W Δ (σ.push a) b _ [⟨_, _, .term σ d, a⟩] :=
    ⟨_, _, _, .cons .nil (by simp [instLevels]) hD₁ haR, hbt, envInst_push hσ₁⟩
  obtain ⟨hvτ, ⟨_, -, hετ, -, hRτ⟩, hgτ, hLτ, -⟩ := hE Δ θ _ b _ _ τ _ yb hSW hFS hcapa hRTba hyb hτ
  have hRTτ : ReadyTypeSat W R Δ θ τ := ReadySat.type
    ⟨hRτ .atom 0 (.atom (whnf_sort_not_lamType hbts)), fun e he => by
      rcases List.mem_append.mp he with he | he
      · exact hετ e he
      · simp only [List.mem_singleton] at he; subst he; exact hLa⟩ hbts
  rw [hRD Δ θ τ T yb hSW hFS hLτ hgτ hRTτ (hbodyL _ _ haC hτ) hT hvτ, (he k (le_of_max_le_right hkK) x hxD).meaning_eq.symm,
    hBm]

/-- **The ordinary-Π case of `InstSound`**: directly witnessed views are
realizations (`instMeaning_pi`). -/
theorem instSound_pi {W : World} {R : Reading V} (hE : EvalSound W R) (hRS : ReadySound W R)
    (hRD : RealizesDenote W R) (hWD : ReadyWellDenoted W R) (hFI : FreshInvariant W R)
    (hW : WorldComplete W) :
    ∀ Δ θ d σ b a τ κp wp code D B x κ w T, SemWorld history W R → FrameSat W R Δ θ → FrameComplete W Δ →
      CVal.Complete W (.pi d σ b) → ValComplete W a → LeafSat W R Δ θ (.pi d σ b) → LeafSat W R Δ θ a →
      ViewCert.OK W Δ κp (.pi d σ b) wp → κp.Direct (.pi d σ b) →
      ViewDen W R Δ κp θ (.pi d σ b) (.pi code D B) → ValDenotes W R Δ θ a x → x ∈ˢ D →
      PiCapturesSat W R Δ θ (.pi d σ b) → InstCompatible W Δ (.pi d σ b) a → InstD W Δ (.pi d σ b) a τ →
      ViewCert.OK W Δ κ τ w → κ.Direct τ → ViewDen W R Δ κ θ τ T → T.meaning = (B x).meaning := by
  intro Δ θ d σ b a τ κp wp code D B x κ w T hSW hFS hΔc hPc haC hLp hLa hokp hdp hp hx hxD hPC hc hi
    hok hd hT
  have hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0 := fun i l hl => (hFS i l hl).1
  exact instMeaning_pi hE hRS hRD hWD hFI hW Δ θ d σ b a τ code D B x T hSW hFS hLp hLa
    (hp.realizes hfr hokp hdp) hx hxD hPC hc hΔc hPc haC hi (hT.realizes hfr hok hd)

end Kernel.Proof.Nbe
