import Proof.Nbe.ProvenanceDesig

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Delayed type observations rooted in checked provenance

An infer-only observation of a closure's type (`vLamIO`), or an infer-only
instantiation whose body is a λ (`lamIO`), gives a λ type with no recorded body
typing. Such a type `τ` is observed relative to a **checked source anchor**
(`TypeObs`): a λ type `A` with a recorded witness (`ViewCert.OK`), whose
domain and captures are linked to `τ`'s under the designation map that
instantiates the source variables by actual values, together with the
supplied run that observed `τ`. `τ` needs no certificate of its own; it is
interpreted by the anchor at the corresponding source valuation
(`ObsMeans`). Two observations agree only through recorded evidence: every
use of `τ` is verified against its anchor.

On the application body with the function from a cell, the closure `G`'s
source certificate is the anchor's origin: when `G`'s body is a λ, its inner
`lamFull` check is the returned closure's generic body check, and the
returned closure's observed type is anchored there, its captures and domain
transported through the argument's designation (`typeObs_of_cert`). For a
subsequent application of the returned closure to a checked argument
(`obs_apply_sound`):
- the argument lies in the anchor's domain: the domain link, the recorded
  conversion with the argument's checked type, and the checked typing;
- the application's result lies in the anchor's fibre at the argument: the
  body's generic check against its actual evaluation, the anchor's rigid
  variable designated to the argument (`InstArgSound`);
- the kernel's instantiation of `τ` at the argument means that fibre: the
  generic and actual infer-only inferences of the body are linked
  (`ProvInterpV`).
Each step is an obligation below explicit bounds, not an equality by
definition. -/

universe v

variable {V : Type v} [SetTheory V]

/-- `τ` is the result of a supplied infer-only observation: a value's type or
an instantiation. -/
def Observed (W : World) (Δ : Ctx) (τ : CVal) : Prop :=
  (∃ r s, DerivesS W Δ (.vtype .io r τ) s) ∨ ∃ P a s, DerivesS W Δ (.inst P a τ) s

/-- **A delayed type observation**: the observed λ type `τ` is the checked
anchor `A` (recorded witness `κ`) with its domain and the captures its body
mentions instantiated under `arg`, within `n`. -/
def TypeObs (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (τ A : CVal) (κ : ViewCert) (n : Nat) :
    Prop :=
  Observed W Δ τ ∧ ∃ D σ b Da σa w kD B, A = .lamType D σ b ∧ τ = .lamType Da σa b ∧ ViewCert.OK W Δ κ A w ∧
    Prov W Δ arg D Da kD ∧ CellsLinked W Δ arg (fun i => Mentions W b (i + 1)) σ σa B ∧ n = w + kD + B

/-- **The meaning of an observation**: the anchor's, through its certificate,
at the source valuation that `arg` relates to the actual one. -/
def ObsMeans (W : World) (R : Reading V) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (A : CVal)
    (κ : ViewCert) (θ : Valuation V) (X : V) : Prop :=
  ∃ θs, Binds W R Δ arg θs θ ∧ Interp W R Δ κ θs A X

/-- **The returned closure's observed type is anchored at the closure's source
certificate.** A checked closure (source captures `σs`, rigid `kc : Ds`
designated to the actual argument `Xa`, body a λ) runs its body by β and
returns a closure whose infer-only type `τ` is observed. The source body
check's inner `lamFull` supplies the anchor and its witness: the source
domain `D₂`, a level `k₂`, the inner body's full inference `bt₂`; given
certificates of `D₂` and `bt₂`, `τ` is observed relative to that anchor. -/
theorem typeObs_of_cert {W : World} {Δ arg} {dG bG d₂ b₂ : Std.U32} {σs σG : CEnv} {kc Ds Xa nk C btG sb r τ sr sv}
    (hc : CellsLinked W Δ arg (ClosureMentions W dG bG) σs σG C) (harg : arg kc Ds = some Xa)
    (hchk : ArgChecked W Δ Ds Xa nk) (hn : W.node bG = some (.Lam d₂ b₂))
    (hb : DerivesS W Δ (.infer .full (σs.push (.rigidVar kc Ds)) bG btG) sb)
    (hβ : DerivesS W Δ (.eval (σG.push Xa) bG r) sr) (hv : DerivesS W Δ (.vtype .io r τ) sv) :
    ∃ D₂ k₂ bt₂ sb₂, DerivesS W Δ (.infer .full ((σs.push (.rigidVar kc Ds)).push (.rigidVar k₂ D₂)) b₂ bt₂) sb₂ ∧
      sb₂ < sb ∧ ∀ κD κb wD wb, ViewCert.OK W Δ κD D₂ wD → ViewCert.OK W Δ κb bt₂ wb →
        ∃ n, TypeObs W Δ arg τ (.lamType D₂ (σs.push (.rigidVar kc Ds)) b₂) (.pi D₂ k₂ D₂ bt₂ κD κb) n := by
  cases hb with
  | @lamFull _ _ σ' _ dom body dt u dd k₂ bt₂ s1 s2 s3 s4 hn' _ _ he hσk hdk hinner _ =>
    rw [hn] at hn'; cases hn'
    refine ⟨dd, k₂, bt₂, s4, hinner, by omega, fun κD κb wD wb hκD hκb => ?_⟩
    have hcorr := lam_result_corr_core (ps := Δ.params) (sc := Δ.scope) hc harg hchk hn he
      ⟨rfl, fun _ _ => rfl⟩ hβ hv
    rcases hcorr with ⟨_, _, _, _, h, -⟩ | ⟨D, Da, σ, σa, b, k, hA, hτ, hk, hD, hcl⟩
    · cases h
    · simp only [CVal.lamType.injEq] at hA
      obtain ⟨hD1, hσ1, hb1⟩ := hA
      subst hD1 hσ1 hb1
      have hio : DerivesS W Δ (.infer .io ((σs.push (.rigidVar kc Ds)).push (.rigidVar k₂ dd)) b₂ bt₂) (s4 + 1) :=
        DerivesS.ioOfFull (ps := Δ.params) (sc := Δ.scope) hinner
      have hok : ViewCert.OK W Δ (.pi dd k₂ dd bt₂ κD κb) (.lamType dd (σs.push (.rigidVar kc Ds)) b₂)
          (1 + (s4 + 1 + 1) + wD + wb + 1) :=
        .pi (P := .lamType dd (σs.push (.rigidVar kc Ds)) b₂) (show IsPi (.lamType dd _ b₂) from trivial)
          .domLamType ⟨hdk, hσk⟩ hdk (.instLamType hio) hκD hκb
      exact ⟨_, ⟨Or.inl ⟨_, _, hv⟩, _, _, _, _, _, _, _, _, rfl, hτ, hok, hD, hcl, rfl⟩⟩
  | _ => simp_all

/-- Valuations binding a designation map, with one more variable bound at
the source to an actual value's denotation, bind the extended map. -/
theorem Binds.set {W : World} {R : Reading V} {Δ arg θs θ} (h : Binds W R Δ arg θs θ) {k D z x}
    (hz : ValDenotes W R Δ θ z x) : Binds W R Δ (desigSet arg k D z) (θs.bind k D x) θ := by
  classical
  refine ⟨h.1, h.2.1, fun k' D' hn => ?_, fun k' D' a ha => ?_⟩
  · by_cases hk : k' = k ∧ D' = D
    · simp [desigSet, hk] at hn
    · simp only [desigSet, hk, ↓reduceIte] at hn
      simp only [Valuation.bind, hk, ↓reduceIte]
      exact h.2.2.1 k' D' hn
  · by_cases hk : k' = k ∧ D' = D
    · obtain ⟨rfl, rfl⟩ := hk
      simp only [desigSet, and_self, ↓reduceIte, Option.some.injEq] at ha
      subst ha
      simpa [Valuation.bind] using hz
    · simp only [desigSet, hk, ↓reduceIte] at ha
      simp only [Valuation.bind, hk, ↓reduceIte]
      exact h.2.2.2 k' D' a ha

/-- Captures extended by a linked pair of values stay linked. -/
theorem CellsLinked.push_link {W : World} {Δ arg} {m : Nat → Prop} {σ σ' : CEnv} {B a a' k}
    (h : CellsLinked W Δ arg (fun i => m (i + 1)) σ σ' B) (ha : Prov W Δ arg a a' k) :
    CellsLinked W Δ arg m (σ.push a) (σ'.push a') (max B k) := by
  refine ⟨by simpa using h.1, fun i hi => ?_, fun i c c' hi hc hc' => ?_⟩
  · cases i with
    | zero => simp
    | succ i => simpa using h.2.1 i hi
  · cases i with
    | zero =>
      simp only [CEnv.cell_push_zero, Option.some.injEq] at hc hc'
      subst hc hc'
      exact ⟨k, Nat.le_max_right _ _, ha⟩
    | succ i =>
      obtain ⟨k', hk', hp⟩ := h.2.2 i c c' hi (by simpa using hc) (by simpa using hc')
      exact ⟨k', Nat.le_trans hk' (Nat.le_max_left _ _), hp⟩

/-- **A subsequent application of an observed closure is sound relative to
its anchor.** The anchor `lamType d σA b` has the generic body check `bt` at
`k : d`; the observed type's domain `Dr` and captures `σr` are linked to the
anchor's. The returned closure `lam _ σr b` is applied to an actual argument
`z` denoting `x`, checked at `tz` with the recorded conversion of `Dr` with
`tz`; its body evaluates to `out` and the kernel instantiates `τ` at `z` to
`ta`. Under the anchor's variable designated to `z` (`desigSet arg k d z`),
with the anchor's links transported to that map:
- `z` lies in the anchor's domain at the source valuation;
- `out` lies in the anchor's fibre at `x`;
- `ta` means that fibre.
Every interpretation is invoked below `N`. -/
theorem obs_apply_sound {W : World} {R : Reading V} {Δ arg cert θs θ N}
    {d : CVal} {σA σr : CEnv} {b : Std.U32} {k bt sb Dr z x tz s₁ s₂ out sβ ta si kD kD₅ B₅}
    {κD κDr κtz κb κta wD wDr wtz wb wta}
    (hI : ProvInterpV W R Δ arg cert θs θ N) (hC : ConvInterpV W R Δ θ cert N) (hS : CheckedSound W R Δ θ N)
    (hI₅ : ProvInterpV W R Δ (desigSet arg k d z) cert (θs.bind k d x) θ N)
    (hA₅ : InstArgSound W R Δ (desigSet arg k d z) (θs.bind k d x) θ N)
    (hbind : Binds W R Δ arg θs θ) (hz : ValDenotes W R Δ θ z x)
    (hgen : DerivesS W Δ (.infer .full (σA.push (.rigidVar k d)) b bt) sb)
    (hdl : Prov W Δ arg d Dr kD) (hdl₅ : Prov W Δ (desigSet arg k d z) d Dr kD₅)
    (hcl₅ : CellsLinked W Δ (desigSet arg k d z) (fun i => Mentions W b (i + 1)) σA σr B₅)
    (hty : CheckedTyping W Δ z tz s₁) (hcz : ConvEither W Δ Dr tz s₂)
    (hout : DerivesS W Δ (.eval (σr.push z) b out) sβ) (hta : DerivesS W Δ (.infer .io (σr.push z) b ta) si)
    (hcd : cert d) (hcDr : cert Dr) (hctz : cert tz) (hcbt : cert bt) (hcta : cert ta)
    (hfD : CertFits W Δ κD d wD) (hfDr : CertFits W Δ κDr Dr wDr) (hftz : CertFits W Δ κtz tz wtz)
    (hfb : CertFits W Δ κb bt wb) (hfta : CertFits W Δ κta ta wta)
    (hDr : ∃ Y, Interp W R Δ κDr θ Dr Y) (htz : ∃ Y, Interp W R Δ κtz θ tz Y)
    (hN : kD + wD + wDr < N ∧ s₂ + wDr + wtz < N ∧ s₁ + wtz < N ∧
      max B₅ (kD₅ + (s₂ + 0) + s₁) + sb + sβ + wb < N ∧
      max B₅ (kD₅ + (s₂ + 0) + s₁) + (sb + 1) + si + wb + wta < N) :
    (∀ X, Interp W R Δ κD θs d X → x ∈ˢ X) ∧
    (∀ T Y, Interp W R Δ κb (θs.bind k d x) bt T → ValDenotes W R Δ θ out Y → Y ∈ˢ T) ∧
    (∀ T T', Interp W R Δ κb (θs.bind k d x) bt T → Interp W R Δ κta θ ta T' → T = T') := by
  obtain ⟨hN₁, hN₂, hN₃, hN₄, hN₅⟩ := hN
  obtain ⟨YDr, hYDr⟩ := hDr
  obtain ⟨Ytz, hYtz⟩ := htz
  refine ⟨fun X hX => ?_, fun T Y hT hY => ?_, fun T T' hT hT' => ?_⟩
  · -- The argument lies in the anchor's domain.
    have h₁ := (hI hbind).1 _ _ _ _ _ _ _ hcd hcDr ⟨_, _, _, hdl, hfD, hfDr, rfl⟩ (by omega) hX hYDr
    have h₂ : YDr = Ytz := by
      rcases hcz with h | h
      · exact hC _ _ _ _ _ _ _ hcDr hctz ⟨_, _, _, h, hfDr, hftz, rfl⟩ (by omega) hYDr hYtz
      · exact (hC _ _ _ _ _ _ _ hctz hcDr ⟨_, _, _, h, hftz, hfDr, rfl⟩ (by omega) hYtz hYDr).symm
    rw [h₁, h₂]
    exact hS _ _ _ _ _ _ _ hty hftz (by omega) hYtz hz
  · -- The application's result lies in the anchor's fibre.
    have hdes : desigSet arg k d z k d = some z := by simp [desigSet]
    have hlink := Prov.rigidVia hdes hdl₅ (.step hcz .refl) hty
    have hcells := hcl₅.push_link hlink
    exact hA₅ _ _ _ _ _ _ _ _ _ _ _ _ hcells hgen hout hfb (by omega) hT hY
  · -- The kernel's instantiation means the anchor's fibre.
    have hdes : desigSet arg k d z k d = some z := by simp [desigSet]
    have hlink := Prov.rigidVia hdes hdl₅ (.step hcz .refl) hty
    have hcells := hcl₅.push_link hlink
    have hio : DerivesS W Δ (.infer .io (σA.push (.rigidVar k d)) b bt) (sb + 1) :=
      DerivesS.ioOfFull (ps := Δ.params) (sc := Δ.scope) hgen
    have hL := Prov.sameInfer_of_links hcells.1 hcells.2.1 hcells.2.2 hio hta
    exact ((hI₅ (hbind.set hz)).1 _ _ _ _ _ _ _ hcbt hcta ⟨_, _, _, hL, hfb, hfta, rfl⟩ (by omega) hT hT')

end Kernel.Proof.Nbe
