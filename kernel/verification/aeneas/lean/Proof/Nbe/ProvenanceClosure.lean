import Proof.Nbe.ProvenanceJoin

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # A checked closure returning a closure, observed after β

Ghost λ provenance (`ClosureCert`): a closure `λ d. b` with captures `σ`
carries the source check of its body as a generic template: the source
captures `σs`, the evaluation of the domain `Ds` under them, a fresh rigid
variable `k : Ds`, the full inference `bt` of the body under `σs` extended by
`k`, and a correspondence of the source captures with the actual ones within
`C`. Its bound is the certificate's size; a checked λ supplies it, from its
value check (`closureCert_of_vLamFull`) or from its occurrence's check and
evaluation (`closureCert_of_lamFull`). δ and iota supply it from the
installed definitions' and rules' checks, which the installer invariant
records.

At β with an argument `a` designated for `k`, its checking evidence recorded,
the body, here a λ, evaluates to a closure `r`, whose infer-only value type `τ`
a later observation computes. Two typed instantiation coherences relate the
generic body type `bt` (source valuation, `k` bound to `a`'s denotation) with
actual types:
- **left** (`lam_result_corr`): `bt` corresponds to `τ`: one inner body term,
  inner domains evaluated from one domain term under linked cells (cell 0 by
  `rigidArg`), captures linked; within the correspondence and designation
  bounds plus the certificate's and the observation's sizes;
- **right** (`lam_inst_link`): `bt` is linked by `sameInfer` to the actual
  instantiation `ta` of the closure's type at `a`, within the certificate,
  the designation and the instantiation.

The cross-valuation equality `⟦τ⟧ = ⟦ta⟧` is derived from the two coherences
(`lam_result_coherent`), interpreting each at its explicit bound, which is
below the observation's measure, at the source valuation for `bt` and the
actual valuation for `τ` and `ta`. The comparison in the middle is reflexive
here: the slot type is the closure's own type. -/

universe v

variable {V : Type v} [SetTheory V]

/-- **Ghost λ provenance**: the source check of a closure's body, as a generic
template, with its correspondence to the actual captures, within `B`. -/
def ClosureCert (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (F : CVal) (B : Nat) : Prop :=
  ∃ d σ b σs Ds k bt sd sb C, F = .lam d σ b ∧ DerivesS W Δ (.eval σs d Ds) sd ∧ σs.Fresh k ∧
    Ds.Fresh k ∧ DerivesS W Δ (.infer .full (σs.push (.rigidVar k Ds)) b bt) sb ∧
    CellsLinked W Δ arg (ClosureMentions W d b) σs σ C ∧ sd + sb + C ≤ B

/-- Equal cells are linked without evidence. -/
theorem CellsLinked.of_eq {W : World} {Δ arg m} (σ : CEnv)
    (hf : ∀ i c, σ.cell i = some c → DesigFresh arg c) : CellsLinked W Δ arg m σ σ 0 :=
  ⟨rfl, fun _ _ => Iff.rfl, fun i c c' _ h h' => by
    rw [h] at h'; cases h'; exact ⟨0, le_refl _, .refl (hf i c h)⟩⟩

/-- Links extend across a tag variant of the target environment, cell by cell. -/
theorem CellsLinked.variantR {W : World} {Δ arg m} {σ σ' σ'' : CEnv} {B : Nat}
    (h : CellsLinked W Δ arg m σ σ' B) (hv : CEnv.TagVariant W.ClassFits σ' σ'') :
    CellsLinked W Δ arg m σ σ'' B := by
  refine ⟨h.1.trans (CEnv.TagVariant.subst_eq hv), fun i hm => ?_, fun i c₀ c'' hm h₀ h'' => ?_⟩
  · rw [h.2.1 i hm]
    exact ⟨fun hs => CEnv.TagVariant.cell_isSome hv hs, fun hs => CEnv.TagVariant.cell_isSome (TagRel.symm hv) hs⟩
  · obtain ⟨c', h', hc⟩ := CEnv.TagVariant.cell_rev hv h''
    obtain ⟨k, hk, hp⟩ := h.2.2 i c₀ c' hm h₀ h'
    exact ⟨k, hk, .variant hp hc⟩

/-- **A closure's infer-only value type, through tag variants**: the λ type of
its domain evaluated under the closure's environment or a tag variant of it. -/
theorem DerivesS.vtype_lam_io_inv {W : World} {Δ d σ b τ s}
    (h : DerivesS W Δ (.vtype .io (.lam d σ b) τ) s) :
    ∃ σ' D sd, (σ' = σ ∨ CEnv.TagVariant W.ClassFits σ σ') ∧ DerivesS W Δ (.eval σ' d D) sd ∧
      τ = .lamType D σ' b ∧ sd < s := by
  generalize hf : Form.vtype .io (.lam d σ b) τ = f at h
  induction h generalizing σ τ with
  | vLamIO hd =>
    cases hf
    cases hd with
    | domLam he => exact ⟨_, _, _, Or.inl rfl, he, rfl, by omega⟩
  | vPiIO hpi _ => cases hf; exact hpi.elim
  | vtypeVariant hv _ ih =>
    cases hf
    cases hv with
    | lam hσ =>
      obtain ⟨σ', D, sd, hvar, he, rfl, hlt⟩ := ih rfl
      refine ⟨σ', D, sd, Or.inr ?_, he, rfl, by omega⟩
      rcases hvar with rfl | hvar
      · exact hσ
      · exact TagRel.trans hσ hvar
  | _ => cases hf

/-- **A closure's full value typing, through tag variants**: the domain
evaluation and the body inference under the closure's environment or a tag
variant of it. -/
theorem DerivesS.vtype_lam_full_inv {W : World} {Δ d σ b T s}
    (h : DerivesS W Δ (.vtype .full (.lam d σ b) T) s) :
    ∃ σ' D k bt sd sb, (σ' = σ ∨ CEnv.TagVariant W.ClassFits σ σ') ∧ DerivesS W Δ (.eval σ' d D) sd ∧
      σ'.Below k ∧ D.Below k ∧ DerivesS W Δ (.infer .full (σ'.push (.rigidVar k D)) b bt) sb ∧
      sd + sb < s := by
  generalize hf : Form.vtype .full (.lam d σ b) T = f at h
  induction h generalizing σ T with
  | vLamFull _ _ hd hfr hDf hb =>
    cases hf
    cases hd with
    | domLam he => exact ⟨_, _, _, _, _, _, Or.inl rfl, he, hfr, hDf, hb, by omega⟩
  | vtypeVariant hv _ ih =>
    cases hf
    cases hv with
    | lam hσ =>
      obtain ⟨σ', D, k, bt, sd, sb, hvar, he, hfr, hDf, hb, hlt⟩ := ih rfl
      refine ⟨σ', D, k, bt, sd, sb, Or.inr ?_, he, hfr, hDf, hb, by omega⟩
      rcases hvar with rfl | hvar
      · exact hσ
      · exact TagRel.trans hσ hvar
  | _ => cases hf

/-- **A checked λ is a source of its own certificate.** -/
theorem closureCert_of_vLamFull {W : World} {Δ arg d σ b T s}
    (hf : ∀ i c, σ.cell i = some c → DesigFresh arg c)
    (h : DerivesS W Δ (.vtype .full (.lam d σ b) T) s) : ClosureCert W Δ arg (.lam d σ b) s := by
  obtain ⟨σ', D, k, bt, sd, sb, hvar, he, hfr, hDf, hb, hlt⟩ := DerivesS.vtype_lam_full_inv h
  refine ⟨d, σ, b, σ', _, _, _, sd, sb, 0, rfl, he, hfr.fresh le_rfl, hDf.fresh le_rfl, hb, ?_, by omega⟩
  rcases hvar with rfl | hvar
  · exact CellsLinked.of_eq σ' hf
  · refine (CellsLinked.of_eq σ' fun i c' h' => ?_).variantR (TagRel.symm hvar)
    obtain ⟨c, hc, hv⟩ := CEnv.TagVariant.cell_rev hvar h'
    exact (hf i c hc).tagVariant hv

/-- Captures agreeing on what a λ occurrence mentions are linked without
evidence on what its closure mentions. -/
theorem CellsLinked.of_agree {W : World} {Δ arg e d b} {σ σ' : CEnv} (hn : W.node e = some (.Lam d b))
    (hf : ∀ i c, σ.cell i = some c → DesigFresh arg c)
    (h : Agree W e σ σ') : CellsLinked W Δ arg (ClosureMentions W d b) σ σ' 0 := by
  have hm : ∀ i, ClosureMentions W d b i → Mentions W e i := fun i hm =>
    hm.elim (fun h => .lamD hn h) (fun h => .lamB hn h)
  refine ⟨h.1, fun i hi => by rw [h.2 i (hm i hi)], fun i c c' hi hc hc' => ?_⟩
  have hfc := hf i c hc
  rw [h.2 i (hm i hi), hc'] at hc
  cases hc
  exact ⟨0, le_refl _, .refl hfc⟩

/-- **A λ checked by `lamFull` is a source of its closure's certificate**: the
closure its evaluation builds carries the check of its body. -/
theorem closureCert_of_lamFull {W : World} {Δ arg σ e T F s se}
    (hf : ∀ i c, σ.cell i = some c → DesigFresh arg c)
    (h : DerivesS W Δ (.infer .full σ e T) s) (he : DerivesS W Δ (.eval σ e F) se) {d b}
    (hn : W.node e = some (.Lam d b)) : ClosureCert W Δ arg F s := by
  cases h with
  | lamFull hn' _ _ hd hfr hDf hb _ =>
    rw [hn] at hn'; cases hn'
    cases he with
    | lam hn'' hag =>
      rw [hn] at hn''; cases hn''
      exact ⟨d, _, b, σ, _, _, _, _, _, 0, rfl, hd, hfr.fresh le_rfl, hDf.fresh le_rfl, hb, CellsLinked.of_agree hn hf hag, by omega⟩
    | _ => simp_all
  | _ => simp_all

/-- Cells of the source captures extended by the rigid variable, against the
actual captures extended by its designated argument. -/
theorem push_rigid_link {W : World} {Δ arg k D a nk C} {σs σ : CEnv} {m : Nat → Prop}
    (harg : arg k D = some a) (hchk : ArgChecked W Δ D a nk) (hc : CellsLinked W Δ arg m σs σ C) :
    ∀ i c₀ c₀', (∀ j, i = j + 1 → m j) → (σs.push (.rigidVar k D)).cell i = some c₀ →
      (σ.push a).cell i = some c₀' → ∃ k', k' ≤ max C nk ∧ Prov W Δ arg c₀ c₀' k' :=
  push_cell_link harg hchk hc

/-- The full inference of a λ occurrence is its type: the domain evaluated
under the environment, the captures agreeing with it. -/
theorem infer_full_lam {W : World} {Δ σ e T s d₂ b₂} (hn : W.node e = some (.Lam d₂ b₂))
    (h : DerivesS W Δ (.infer .full σ e T) s) :
    ∃ D σ' e₁, DerivesS W Δ (.eval σ d₂ D) e₁ ∧ e₁ < s ∧ Agree W e σ σ' ∧ T = .lamType D σ' b₂ := by
  cases h with
  | lamFull hn' _ _ he _ _ _ hag =>
    rw [hn] at hn'; cases hn'
    exact ⟨_, _, _, he, by omega, hag, rfl⟩
  | _ => simp_all

/-- The infer-only inference of a λ occurrence is its type, its domain
evaluated in a rescoping of the frame. -/
theorem infer_io_lam {W : World} {Δ σ e T s d₂ b₂} (hn : W.node e = some (.Lam d₂ b₂))
    (h : DerivesS W Δ (.infer .io σ e T) s) :
    ∃ ps sc D σ' e₁, DerivesS W (Δ.rescope ps sc) (.eval σ d₂ D) e₁ ∧ e₁ < s ∧ Agree W e σ σ' ∧
      T = .lamType D σ' b₂ := by
  cases h with
  | lamIO hn' he hag =>
    rw [hn] at hn'; cases hn'
    exact ⟨Δ.params, Δ.scope, _, _, _, he, by omega, hag, rfl⟩
  | ioOfFull hf =>
    obtain ⟨D, σ', e₁, he, hlt, hag, rfl⟩ := infer_full_lam hn hf
    exact ⟨_, _, D, σ', e₁, he, by omega, hag, rfl⟩
  | _ => simp_all

/-- **Left coherence, core.** A generic λ type — the inner λ's domain evaluated
under generic captures extended by a rigid variable, in a rescoping of the
frame — corresponds to the infer-only value type of the closure β produces
from the actual captures extended by the variable's designated argument. -/
theorem lam_result_corr_core {W : World} {Δ arg d σ b σg Ds k C a nk d₂ b₂ D₂ σg' e₁ ps sc r τ sr sv}
    (hc : CellsLinked W Δ arg (ClosureMentions W d b) σg σ C)
    (harg : arg k Ds = some a) (hchk : ArgChecked W Δ Ds a nk)
    (hn : W.node b = some (.Lam d₂ b₂))
    (he₁ : DerivesS W (Δ.rescope ps sc) (.eval (σg.push (.rigidVar k Ds)) d₂ D₂) e₁)
    (hag : Agree W b (σg.push (.rigidVar k Ds)) σg')
    (hβ : DerivesS W Δ (.eval (σ.push a) b r) sr) (hv : DerivesS W Δ (.vtype .io r τ) sv) :
    PiCorrB W Δ arg (.lamType D₂ σg' b₂) τ (max C nk + e₁ + sv) := by
  cases hβ with
  | lam hn'' hag' =>
    rw [hn] at hn''; cases hn''
    rename_i σ₂
    obtain ⟨σ₃, D, sd, hvar, he₂, rfl, hlt⟩ := DerivesS.vtype_lam_io_inv hv
    have hcell := push_rigid_link harg hchk hc
    have hlink : ∀ i c₀ c₀', Mentions W b i →
        (σg.push (.rigidVar k Ds)).cell i = some c₀ → (σ.push a).cell i = some c₀' →
        ∃ k', k' ≤ max C nk ∧ Prov W Δ arg c₀ c₀' k' :=
      fun i c₀ c₀' hm h₀ h₀' => hcell i c₀ c₀' (fun j hj => by subst hj; exact Or.inr hm) h₀ h₀'
    have hsupp : ∀ i, Mentions W b i →
        (((σg.push (.rigidVar k Ds)).cell i).isSome ↔ ((σ.push a).cell i).isSome) := by
      intro i hm
      cases i with
      | zero => simp
      | succ i => simpa using hc.2.1 i (Or.inr hm)
    have hsub : (σg.push (.rigidVar k Ds)).subst = (σ.push a).subst := by simpa using hc.1
    have hcb : CellsLinked W Δ arg (Mentions W b) (σg.push (.rigidVar k Ds)) σ₂ (max C nk) :=
      ⟨by rw [hsub, hag'.1], fun i hm => by rw [← hag'.2 i hm]; exact hsupp i hm,
        fun i c₀ c₀' hm h₀ h₀' => by rw [← hag'.2 i hm] at h₀'; exact hlink i c₀ c₀' hm h₀ h₀'⟩
    have hc₃ : CellsLinked W Δ arg (Mentions W b) (σg.push (.rigidVar k Ds)) σ₃ (max C nk) := by
      rcases hvar with rfl | hvar
      · exact hcb
      · exact hcb.variantR hvar
    refine Or.inr ⟨_, _, _, _, b₂, max C nk + _ + _, rfl, rfl, by omega,
      Prov.sameOcc_of_links_rescope (n := max C nk) (ps' := Δ.params) (sc' := Δ.scope) hc₃.1
        (fun i hm => hc₃.2.1 i (.lamD hn hm)) (fun i c₀ c₀' hm h₀ h₀' => hc₃.2.2 i c₀ c₀' (.lamD hn hm) h₀ h₀')
        he₁ he₂,
      ⟨?_, fun i hm => ?_, fun i c₀ c₀' hm h₀ h₀' => ?_⟩⟩
    · rw [← hag.1]; exact hc₃.1
    · rw [← hag.2 i (.lamB hn hm)]; exact hc₃.2.1 i (.lamB hn hm)
    · rw [← hag.2 i (.lamB hn hm)] at h₀
      obtain ⟨k', hk', hp⟩ := hc₃.2.2 i c₀ c₀' (.lamB hn hm) h₀ h₀'
      exact ⟨k', by omega, hp⟩
  | _ => simp_all

/-- **Left coherence.** The generic body type of a closure whose body is a λ
corresponds to the infer-only value type of the closure β produces. -/
theorem lam_result_corr {W : World} {Δ arg d σ b σs Ds k bt sb C a nk d₂ b₂ r τ sr sv}
    (hb : DerivesS W Δ (.infer .full (σs.push (.rigidVar k Ds)) b bt) sb)
    (hc : CellsLinked W Δ arg (ClosureMentions W d b) σs σ C)
    (harg : arg k Ds = some a) (hchk : ArgChecked W Δ Ds a nk)
    (hn : W.node b = some (.Lam d₂ b₂))
    (hβ : DerivesS W Δ (.eval (σ.push a) b r) sr) (hv : DerivesS W Δ (.vtype .io r τ) sv) :
    PiCorrB W Δ arg bt τ (max C nk + sb + sv) := by
  obtain ⟨D, σ', e₁, he, hlt, hag, rfl⟩ := infer_full_lam hn hb
  exact (lam_result_corr_core (ps := Δ.params) (sc := Δ.scope) hc harg hchk hn he hag hβ hv).mono
    (by omega)

open Classical in
/-- A `sameInfer` link from per-cell links bounded by `n`. -/
theorem Prov.sameInfer_of_links {W : World} {Δ arg} {σ σ' : CEnv} {e c c' s s' n}
    (hs : σ.subst = σ'.subst) (hsupp : ∀ i, Mentions W e i → ((σ.cell i).isSome ↔ (σ'.cell i).isSome))
    (hl : ∀ i c₀ c₀', Mentions W e i → σ.cell i = some c₀ → σ'.cell i = some c₀' →
      ∃ k, k ≤ n ∧ Prov W Δ arg c₀ c₀' k)
    (he : DerivesS W Δ (.infer .io σ e c) s) (he' : DerivesS W Δ (.infer .io σ' e c') s') :
    Prov W Δ arg c c' (n + s + s') := by
  let P : Nat → Nat → Prop := fun i k => k ≤ n ∧ ∀ c₀ c₀', Mentions W e i → σ.cell i = some c₀ →
    σ'.cell i = some c₀' → Prov W Δ arg c₀ c₀' k
  let sz : Nat → Nat := fun i => if h : ∃ k, P i k then choose h else 0
  have hP : ∀ i, (∃ k, P i k) → P i (sz i) := fun i h => by
    simp only [sz, dif_pos h]; exact choose_spec h
  refine .sameInfer (sz := sz) hs hsupp (fun i c₀ c₀' hm h₀ h₀' => ?_) (fun i => ?_) he he'
  · obtain ⟨k, hk, hp⟩ := hl i c₀ c₀' hm h₀ h₀'
    have hex : ∃ k, P i k := ⟨k, hk, fun a a' _ ha ha' => by
      rw [h₀] at ha; rw [h₀'] at ha'; cases ha; cases ha'; exact hp⟩
    exact (hP i hex).2 c₀ c₀' hm h₀ h₀'
  · by_cases h : ∃ k, P i k
    · exact (hP i h).1
    · simp only [sz, dif_neg h]; exact Nat.zero_le _

/-- **Right coherence.** The generic body type is linked by `sameInfer` to the
actual instantiation of the closure's type at the designated argument, its
captures linked to the source captures within `C'`. -/
theorem lam_inst_link {W : World} {Δ arg b σs σt Ds k bt sb C' a nk ta si}
    (hb : DerivesS W Δ (.infer .full (σs.push (.rigidVar k Ds)) b bt) sb)
    (hc : CellsLinked W Δ arg (fun i => Mentions W b (i + 1)) σs σt C')
    (harg : arg k Ds = some a) (hchk : ArgChecked W Δ Ds a nk)
    (hi : DerivesS W Δ (.infer .io (σt.push a) b ta) si) :
    ∃ n, n ≤ max C' nk + (sb + 1) + si ∧ Prov W Δ arg bt ta n := by
  have hb' : DerivesS W Δ (.infer .io (σs.push (.rigidVar k Ds)) b bt) (sb + 1) := by
    have := DerivesS.ioOfFull (Δ := Δ) (ps := Δ.params) (sc := Δ.scope) (by simpa [Ctx.rescope] using hb)
    simpa using this
  have hcell := push_rigid_link (m := fun i => Mentions W b (i + 1)) harg hchk hc
  refine ⟨_, le_refl _, Prov.sameInfer_of_links (n := max C' nk) (by simpa using hc.1) (fun i hm => ?_)
    (fun i c₀ c₀' hm h₀ h₀' => hcell i c₀ c₀' (fun j hj => by subst hj; exact hm) h₀ h₀') hb' hi⟩
  cases i with
  | zero => simp
  | succ i => simpa using hc.2.1 i hm

/-- **Inference soundness, meaning part, below measure `N`**, at a
valuation: a supplied full inference under cells that denote infers a type
that means something through every certificate fitting it, the inference and
the certificate below `N`. It is the joint induction's conclusion at smaller
measure. -/
def InferDenotes (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (N : Nat) : Prop :=
  ∀ σ e τ s κ w, (∀ i c, σ.cell i = some c → ∃ X, ValDenotes W R Δ θ c X) →
    DerivesS W Δ (.infer .full σ e τ) s → ViewCert.OK W Δ κ τ w → s + w < N → ∃ X, Interp W R Δ κ θ τ X

/-- **A certificate's generic body type means something** through a fitting
certificate, under a valuation of its rigid variable whose source captures
denote, by inference soundness at the certificate's own size. -/
theorem cert_denotes {W : World} {R : Reading V} {Δ θs N} {σs : CEnv} {k Ds b bt sb κ w}
    (hD : InferDenotes W R Δ θs N)
    (hcells : ∀ i c, σs.cell i = some c → ∃ X, ValDenotes W R Δ θs c X)
    (hb : DerivesS W Δ (.infer .full (σs.push (.rigidVar k Ds)) b bt) sb) (hf : ViewCert.OK W Δ κ bt w)
    (hN : sb + w < N) : ∃ G, Interp W R Δ κ θs bt G := by
  refine hD _ _ _ _ _ _ (fun i c hc => ?_) hb hf hN
  cases i with
  | zero =>
    simp only [CEnv.cell_push_zero, Option.some.injEq] at hc
    subst hc
    exact ⟨_, .rigid⟩
  | succ i => exact hcells i c (by simpa using hc)

/-- **The β-produced closure's observed type is the closure type's actual
instantiation.** A checked closure (`ClosureCert` components) whose body is a
λ, applied by β to an argument designated for its rigid variable with
checking evidence, returns a closure whose infer-only value type `τ` means,
through its certificate, what the actual instantiation `ta` of the closure's
type at the argument means through its own. Both coherences, and the
certificate's meaning, are interpreted below the observation's measure: the
certificate, the designation, the instantiation, the observation and the
three certificates. -/
theorem lam_result_coherent {W : World} {R : Reading V} {Δ arg cert θs θ}
    {d σ b σs σt Ds k bt sb C C' a nk d₂ b₂ r τ sr sv ta si κbt κτ κta wbt wτ wta}
    (hI : ProvInterpV W R Δ arg cert θs θ (C + C' + nk + sb + si + sv + wbt + wτ + wta + 2))
    (hcbt : cert bt) (hcτ : cert τ) (hcta : cert ta)
    (hfbt : ViewCert.OK W Δ κbt bt wbt) (hfτ : ViewCert.OK W Δ κτ τ wτ) (hfta : ViewCert.OK W Δ κta ta wta)
    (hD : InferDenotes W R Δ θs (C + C' + nk + sb + si + sv + wbt + wτ + wta + 2))
    (hbind : Binds W R Δ arg M θs θ)
    (hcells : ∀ i c, σs.cell i = some c → ∃ X, ValDenotes W R Δ θs c X)
    (hb : DerivesS W Δ (.infer .full (σs.push (.rigidVar k Ds)) b bt) sb)
    (hc : CellsLinked W Δ arg (ClosureMentions W d b) σs σ C)
    (hct : CellsLinked W Δ arg (fun i => Mentions W b (i + 1)) σs σt C')
    (harg : arg k Ds = some a) (hchk : ArgChecked W Δ Ds a nk)
    (hn : W.node b = some (.Lam d₂ b₂))
    (hβ : DerivesS W Δ (.eval (σ.push a) b r) sr) (hv : DerivesS W Δ (.vtype .io r τ) sv)
    (hi : DerivesS W Δ (.infer .io (σt.push a) b ta) si) :
    ∀ X Y, Interp W R Δ κτ θ τ X → Interp W R Δ κta θ ta Y → X = Y := by
  intro X Y hX hY
  obtain ⟨G, hG⟩ := cert_denotes hD hcells hb hfbt (by omega)
  obtain ⟨hlink, hcorr⟩ := hI _ hbind
  have hL := lam_result_corr hb hc harg hchk hn hβ hv
  obtain ⟨n, hn', hR⟩ := lam_inst_link hb hct harg hchk hi
  have h₁ := hcorr _ _ _ _ _ _ _ hcbt hcτ ⟨_, _, _, hL, hfbt, hfτ, rfl⟩ (by omega) hG hX
  have h₂ := hlink _ _ _ _ _ _ _ hcbt hcta ⟨_, _, _, hR, hfbt, hfta, rfl⟩ (by omega) hG hY
  exact h₁.symm.trans h₂

end Kernel.Proof.Nbe
