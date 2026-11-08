import Proof.Nbe.ProvenanceDesig
import Proof.Nbe.SizedRename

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
source certificate is the anchor's origin (`cert_anchor`): when `G`'s body is
a λ, its inner `lamFull` check is the returned closure's generic body check.
Both types of the application share it (`fa_common_anchor`):
- the returned closure's observed type `τ`, its captures and domain
  transported through the argument's designation (`typeObs_of_cert`);
- the generic instantiation `bt`, through a chained observation (`ObsPath`:
  links and recorded conversions, each at its own valuations): the recorded
  comparison's instantiation of `G`'s type at its rigid is observed under the
  paired designation of the certificate's rigid (`typeObs_of_inst`), the
  comparison carries it to the exposure's instantiation, and the alignment's
  link to `bt` (`bt_anchored`).
For a subsequent application of the returned closure to a checked argument
(`obs_apply_sound`, from the observation's own links by re-choosing the
anchor's level above their lifting bound: `obs_apply_sound_of_links`):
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

/-- **The anchor a closure's source certificate gives** when its body is a λ:
the inner `lamFull` check of the body's body, at a level fresh for the
domain and the source environment. -/
theorem cert_anchor {W : World} {Δ} {bG d₂ b₂ : Std.U32} {σ : CEnv} {btG sb}
    (hn : W.node bG = some (.Lam d₂ b₂)) (hb : DerivesS W Δ (.infer .full σ bG btG) sb) :
    ∃ D₂ k₂ bt₂ sD sb₂, DerivesS W Δ (.eval σ d₂ D₂) sD ∧ σ.Fresh k₂ ∧ D₂.Fresh k₂ ∧
      DerivesS W Δ (.infer .full (σ.push (.rigidVar k₂ D₂)) b₂ bt₂) sb₂ ∧ sD + sb₂ < sb := by
  cases hb with
  | lamFull hn' _ _ he hσk hdk hinner _ =>
    rw [hn] at hn'; cases hn'
    exact ⟨_, _, _, _, _, he, hσk, hdk, hinner, by omega⟩
  | _ => simp_all

/-- The anchor's certificate fits it: its domain, the anchor level, the inner
body's infer-only instantiation, and certificates of the domain and the
inner body type. -/
theorem anchor_ok {W : World} {Δ} {b₂ : Std.U32} {σ : CEnv} {D₂ k₂ bt₂ sb₂ κD κb wD wb}
    (hσk : σ.Fresh k₂) (hdk : D₂.Fresh k₂)
    (hinner : DerivesS W Δ (.infer .full (σ.push (.rigidVar k₂ D₂)) b₂ bt₂) sb₂)
    (hκD : ViewCert.OK W Δ κD D₂ wD) (hκb : ViewCert.OK W Δ κb bt₂ wb) :
    ViewCert.OK W Δ (.pi D₂ k₂ D₂ bt₂ κD κb) (.lamType D₂ σ b₂) (1 + (sb₂ + 1 + 1) + wD + wb + 1) :=
  .pi (P := .lamType D₂ σ b₂) (show IsPi (.lamType D₂ σ b₂) from trivial) .domLamType ⟨hdk, hσk⟩ hdk
    (.instLamType (DerivesS.ioOfFull (ps := Δ.params) (sc := Δ.scope) hinner)) hκD hκb

/-- **The returned closure's observed type is anchored at the closure's source
certificate.** A checked closure (source captures `σs`, rigid `kc : Ds`
designated to the actual argument `Xa`, body a λ) runs its body by β and
returns a closure whose infer-only type `τ` is observed; the certificate's
anchor (`cert_anchor`) is its observation's anchor, given certificates of
the anchor's domain and inner body type. -/
theorem typeObs_of_cert {W : World} {Δ arg} {dG bG d₂ b₂ : Std.U32} {σs σG : CEnv} {kc Ds Xa nk C r τ sr sv}
    {D₂ k₂ bt₂ sD sb₂ κD κb wD wb}
    (hc : CellsLinked W Δ arg (ClosureMentions W dG bG) σs σG C) (harg : arg kc Ds = some Xa)
    (hchk : ArgChecked W Δ Ds Xa nk) (hn : W.node bG = some (.Lam d₂ b₂))
    (he : DerivesS W Δ (.eval (σs.push (.rigidVar kc Ds)) d₂ D₂) sD) (hσk : (σs.push (.rigidVar kc Ds)).Fresh k₂)
    (hdk : D₂.Fresh k₂) (hinner : DerivesS W Δ (.infer .full ((σs.push (.rigidVar kc Ds)).push (.rigidVar k₂ D₂)) b₂ bt₂) sb₂)
    (hκD : ViewCert.OK W Δ κD D₂ wD) (hκb : ViewCert.OK W Δ κb bt₂ wb)
    (hβ : DerivesS W Δ (.eval (σG.push Xa) bG r) sr) (hv : DerivesS W Δ (.vtype .io r τ) sv) :
    ∃ n, TypeObs W Δ arg τ (.lamType D₂ (σs.push (.rigidVar kc Ds)) b₂) (.pi D₂ k₂ D₂ bt₂ κD κb) n := by
  have hcorr := lam_result_corr_core (ps := Δ.params) (sc := Δ.scope) hc harg hchk hn he
    ⟨rfl, fun _ _ => rfl⟩ hβ hv
  rcases hcorr with ⟨_, _, _, _, h, -⟩ | ⟨D, Da, σ, σa, b, k, hA, hτ, hk, hD, hcl⟩
  · cases h
  · simp only [CVal.lamType.injEq] at hA
    obtain ⟨hD1, hσ1, hb1⟩ := hA
    subst hD1 hσ1 hb1
    exact ⟨_, ⟨Or.inl ⟨_, _, hv⟩, _, _, _, _, _, _, _, _, rfl, hτ, anchor_ok hσk hdk hinner hκD hκb, hD, hcl,
      rfl⟩⟩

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
    (hfD : ViewCert.OK W Δ κD d wD) (hfDr : ViewCert.OK W Δ κDr Dr wDr) (hftz : ViewCert.OK W Δ κtz tz wtz)
    (hfb : ViewCert.OK W Δ κb bt wb) (hfta : ViewCert.OK W Δ κta ta wta)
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

/-- **An observation's links lift** to every designation of one more variable
at a level from some bound on. -/
theorem obs_links_lift {W : World} {Δ arg} {d Dr : CVal} {kD : Nat} {σA σr : CEnv} {b : Std.U32} {B : Nat}
    (hdl : Prov W Δ arg d Dr kD) (hcl : CellsLinked W Δ arg (fun i => Mentions W b (i + 1)) σA σr B) :
    ∃ L, ∀ k, L ≤ k → ∀ D a, Prov W Δ (desigSet arg k D a) d Dr kD ∧
      CellsLinked W Δ (desigSet arg k D a) (fun i => Mentions W b (i + 1)) σA σr B := by
  obtain ⟨L₁, h₁⟩ := hdl.lift
  obtain ⟨L₂, h₂⟩ := hcl.lift
  exact ⟨max L₁ L₂, fun k hk D a => ⟨h₁ k (by omega) D a, h₂ k (by omega) D a⟩⟩

/-- **An anchor's body check at a level above any bound**, the check renamed
from the recorded level, in a frame whose local types mention no rigid
variable. -/
theorem anchor_rechoose {W : World} {Δ : Ctx} (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    {σA : CEnv} {d bt : CVal} {b : Std.U32} {k sb : Nat}
    (hgen : DerivesS W Δ (.infer .full (σA.push (.rigidVar k d)) b bt) sb) (hσ : σA.Fresh k) (hd : d.Fresh k)
    (L : Nat) : ∃ k', L ≤ k' ∧ σA.Fresh k' ∧ d.Fresh k' ∧
      DerivesS W Δ (.infer .full (σA.push (.rigidVar k' d)) b (bt.rename (Equiv.swap k k'))) sb := by
  obtain ⟨k', hL, hc, he⟩ := exists_fresh [d] [σA] L
  have hd' := hc d (by simp)
  have hσ' := he σA (by simp)
  exact ⟨k', hL, hσ', hd', hgen.alpha ⟨hσ, hσ'⟩ ⟨hd, hd'⟩ fun i l hl =>
    ⟨(hfr i l hl).fresh (Nat.zero_le _), (hfr i l hl).fresh (Nat.zero_le _)⟩⟩

/-- **A subsequent application of an observed closure is sound relative to
its anchor, from the observation's own links.** The anchor's body check is
re-chosen at a level above the bound to which the observation's links lift
(`obs_links_lift`, `anchor_rechoose`); at that level `obs_apply_sound`
applies with the links under the extended designation map. -/
theorem obs_apply_sound_of_links {W : World} {R : Reading V} {Δ arg cert θs θ N}
    (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    {d : CVal} {σA σr : CEnv} {b : Std.U32} {k bt sb Dr z x tz s₁ s₂ out sβ ta si kD B}
    (hgen : DerivesS W Δ (.infer .full (σA.push (.rigidVar k d)) b bt) sb) (hσ : σA.Fresh k) (hd : d.Fresh k)
    (hdl : Prov W Δ arg d Dr kD) (hcl : CellsLinked W Δ arg (fun i => Mentions W b (i + 1)) σA σr B)
    (hty : CheckedTyping W Δ z tz s₁) (hcz : ConvEither W Δ Dr tz s₂)
    (hout : DerivesS W Δ (.eval (σr.push z) b out) sβ) (hta : DerivesS W Δ (.infer .io (σr.push z) b ta) si) :
    ∃ k', σA.Fresh k' ∧ d.Fresh k' ∧
      DerivesS W Δ (.infer .full (σA.push (.rigidVar k' d)) b (bt.rename (Equiv.swap k k'))) sb ∧
      ∀ {κD κDr κtz κb κta wD wDr wtz wb wta},
        ProvInterpV W R Δ arg cert θs θ N → ConvInterpV W R Δ θ cert N → CheckedSound W R Δ θ N →
        ProvInterpV W R Δ (desigSet arg k' d z) cert (θs.bind k' d x) θ N →
        InstArgSound W R Δ (desigSet arg k' d z) (θs.bind k' d x) θ N →
        Binds W R Δ arg θs θ → ValDenotes W R Δ θ z x →
        cert d → cert Dr → cert tz → cert (bt.rename (Equiv.swap k k')) → cert ta →
        ViewCert.OK W Δ κD d wD → ViewCert.OK W Δ κDr Dr wDr → ViewCert.OK W Δ κtz tz wtz →
        ViewCert.OK W Δ κb (bt.rename (Equiv.swap k k')) wb → ViewCert.OK W Δ κta ta wta →
        (∃ Y, Interp W R Δ κDr θ Dr Y) → (∃ Y, Interp W R Δ κtz θ tz Y) →
        (kD + wD + wDr < N ∧ s₂ + wDr + wtz < N ∧ s₁ + wtz < N ∧
          max B (kD + (s₂ + 0) + s₁) + sb + sβ + wb < N ∧
          max B (kD + (s₂ + 0) + s₁) + (sb + 1) + si + wb + wta < N) →
        (∀ X, Interp W R Δ κD θs d X → x ∈ˢ X) ∧
        (∀ T Y, Interp W R Δ κb (θs.bind k' d x) (bt.rename (Equiv.swap k k')) T → ValDenotes W R Δ θ out Y →
          Y ∈ˢ T) ∧
        (∀ T T', Interp W R Δ κb (θs.bind k' d x) (bt.rename (Equiv.swap k k')) T →
          Interp W R Δ κta θ ta T' → T = T') := by
  obtain ⟨L, hL⟩ := obs_links_lift hdl hcl
  obtain ⟨k', hk', hσ', hd', hgen'⟩ := anchor_rechoose hfr hgen hσ hd L
  obtain ⟨hdl₅, hcl₅⟩ := hL k' hk' d z
  exact ⟨k', hσ', hd', hgen', fun hI hC hS hI₅ hA₅ hbind hz hcd hcDr hctz hcbt hcta hfD hfDr hftz hfb hfta
    hDr htz hN => obs_apply_sound hI hC hS hI₅ hA₅ hbind hz hgen' hdl hdl₅ hcl₅ hty hcz hout hta hcd hcDr hctz
      hcbt hcta hfD hfDr hftz hfb hfta hDr htz hN⟩

/-- Linked captures on what `m` selects are linked on less. -/
theorem CellsLinked.restrict {W : World} {Δ arg} {m m' : Nat → Prop} {σ σ' : CEnv} {B : Nat}
    (h : CellsLinked W Δ arg m σ σ' B) (hm : ∀ i, m' i → m i) : CellsLinked W Δ arg m' σ σ' B :=
  ⟨h.1, fun i hi => h.2.1 i (hm i hi), fun i c c' hi => h.2.2 i c c' (hm i hi)⟩

/-- **The comparison's instantiation of the closure's type is anchored at the
closure's source certificate.** A recorded comparison instantiates the
closure's own type `lamType DT σT bG` at a rigid `k' : dx`; under a designation
map linking the source captures to `σT` and designating the certificate's
rigid `kc : Ds` to `k' : dx` (a paired designation, its link `hpair`), the
instantiation `b2` is observed relative to the certificate's anchor. -/
theorem typeObs_of_inst {W : World} {Δ arg} {dG bG d₂ b₂ : Std.U32} {σs σT : CEnv} {kc Ds k' dx DT C mp b2 sb2}
    {D₂ k₂ bt₂ sD sb₂ κD κb wD wb}
    (hcert : CellsLinked W Δ arg (ClosureMentions W dG bG) σs σT C)
    (hpair : Prov W Δ arg (.rigidVar kc Ds) (.rigidVar k' dx) mp) (hn : W.node bG = some (.Lam d₂ b₂))
    (he : DerivesS W Δ (.eval (σs.push (.rigidVar kc Ds)) d₂ D₂) sD) (hσk : (σs.push (.rigidVar kc Ds)).Fresh k₂)
    (hdk : D₂.Fresh k₂) (hinner : DerivesS W Δ (.infer .full ((σs.push (.rigidVar kc Ds)).push (.rigidVar k₂ D₂)) b₂ bt₂) sb₂)
    (hκD : ViewCert.OK W Δ κD D₂ wD) (hκb : ViewCert.OK W Δ κb bt₂ wb)
    (hb2 : DerivesS W Δ (.inst (.lamType DT σT bG) (.rigidVar k' dx) b2) sb2) :
    ∃ n, TypeObs W Δ arg b2 (.lamType D₂ (σs.push (.rigidVar kc Ds)) b₂) (.pi D₂ k₂ D₂ bt₂ κD κb) n := by
  cases hb2 with
  | instLamType hi =>
    obtain ⟨ps, sc, D₂', σ₂, e₁, he₂, -, hag, rfl⟩ := infer_io_lam hn hi
    have hpush := (hcert.restrict (m' := fun i => Mentions W bG (i + 1)) fun _ h => Or.inr h).push_link hpair
    have hD := Prov.sameOcc_of_links_rescope (n := max C mp) (ps := Δ.params) (sc := Δ.scope)
      hpush.1 (fun i hm => hpush.2.1 i (.lamD hn hm))
      (fun i c c' hm h₀ h₀' => hpush.2.2 i c c' (.lamD hn hm) h₀ h₀') he he₂
    have hcl : CellsLinked W Δ arg (fun i => Mentions W b₂ (i + 1)) (σs.push (.rigidVar kc Ds)) σ₂ (max C mp) :=
      ⟨by rw [← hag.1]; exact hpush.1, fun i hm => by rw [← hag.2 i (.lamB hn hm)]; exact hpush.2.1 i (.lamB hn hm),
        fun i c c' hm h₀ h₀' => by
          rw [← hag.2 i (.lamB hn hm)] at h₀'
          exact hpush.2.2 i c c' (.lamB hn hm) h₀ h₀'⟩
    exact ⟨_, ⟨Or.inr ⟨.lamType DT σT bG, .rigidVar k' dx, _, .instLamType (d := DT) hi⟩, _, _, _, _, _, _, _, _,
      rfl, rfl, anchor_ok hσk hdk hinner hκD hκb, hD, hcl, rfl⟩⟩

/-- **A chained observation** of `τ` relative to the anchor `A` (certificate
`κ`), meaning `X` at the valuation `θ`, within `n`: an observation at its
corresponding source valuation; a link from an observed code, the link's
valuations corresponding; or a recorded conversion from an observed code, at
one valuation. -/
inductive ObsPath (W : World) (R : Reading V) (Δ : Ctx) :
    CVal → CVal → ViewCert → Valuation V → V → Nat → Prop
  | base {arg τ A κ n θ X} : TypeObs W Δ arg τ A κ n → ObsMeans W R Δ arg A κ θ X → ObsPath W R Δ τ A κ θ X n
  | link {arg τ τ' A κ θ₁ θ₂ X n m} : ObsPath W R Δ τ A κ θ₁ X n → Prov W Δ arg τ τ' m →
      Binds W R Δ arg θ₁ θ₂ → ObsPath W R Δ τ' A κ θ₂ X (n + m + 1)
  | conv {τ τ' A κ θ X n s} : ObsPath W R Δ τ A κ θ X n → ConvEither W Δ τ τ' s →
      ObsPath W R Δ τ' A κ θ X (n + s + 1)

/-- **The generic instantiation is anchored at the closure's source certificate**,
through the alignment. Run A instantiates its exposure `P` at its argument
`Xg` (`bt`); the recorded comparison of the cell's type with the closure's own
type instantiates its exposure `D'` (`b1`) and the closure's type (`b2`) at
its rigid `k' : dx`, and compares them. With `D'` corresponding to `P` and
`k' : dx` linked to `Xg` under `arg₁` (`inst_link_gen`), and the certificate's
rigid designated to `k' : dx` under `arg₃` (`rigidPair`): `b2` is observed
relative to the certificate's anchor (`typeObs_of_inst`), the comparison
carries the observation to `b1`, and the link carries it to `bt`, each step at
its own valuations. -/
theorem bt_anchored {W : World} {R : Reading V} {Δ arg₁ arg₃}
    {D' P Xg bt b1 b2 dx k' B kx s s' sc} {dG bG d₂ b₂ : Std.U32} {σs σT : CEnv} {kc Ds DT C s₃ sb2}
    {D₂ k₂ bt₂ sD sb₂ κD κb wD wb}
    (hcorr : PiCorrB W Δ arg₁ D' P B) (hx : Prov W Δ arg₁ (.rigidVar k' dx) Xg kx)
    (h₁ : DerivesS W Δ (.inst D' (.rigidVar k' dx) b1) s) (h₂ : DerivesS W Δ (.inst P Xg bt) s')
    (hcmp : ConvEither W Δ b2 b1 sc)
    (hcert : CellsLinked W Δ arg₃ (ClosureMentions W dG bG) σs σT C)
    (harg₃ : arg₃ kc Ds = some (.rigidVar k' dx)) (hDs : ConvEither W Δ Ds dx s₃)
    (hn : W.node bG = some (.Lam d₂ b₂))
    (he : DerivesS W Δ (.eval (σs.push (.rigidVar kc Ds)) d₂ D₂) sD) (hσk : (σs.push (.rigidVar kc Ds)).Fresh k₂)
    (hdk : D₂.Fresh k₂) (hinner : DerivesS W Δ (.infer .full ((σs.push (.rigidVar kc Ds)).push (.rigidVar k₂ D₂)) b₂ bt₂) sb₂)
    (hκD : ViewCert.OK W Δ κD D₂ wD) (hκb : ViewCert.OK W Δ κb bt₂ wb)
    (hb2 : DerivesS W Δ (.inst (.lamType DT σT bG) (.rigidVar k' dx) b2) sb2) :
    ∃ n, ∀ θ₁ θs X, ObsMeans W R Δ arg₃ (.lamType D₂ (σs.push (.rigidVar kc Ds)) b₂) (.pi D₂ k₂ D₂ bt₂ κD κb)
      θ₁ X → Binds W R Δ arg₁ θ₁ θs →
      ObsPath W R Δ bt (.lamType D₂ (σs.push (.rigidVar kc Ds)) b₂) (.pi D₂ k₂ D₂ bt₂ κD κb) θs X n := by
  obtain ⟨n', -, hlink⟩ := inst_link_gen hcorr hx h₁ h₂
  obtain ⟨n, hobs2⟩ := typeObs_of_inst hcert (Prov.rigidPair harg₃ hDs) hn he hσk hdk hinner hκD hκb hb2
  exact ⟨_, fun θ₁ θs X hX hb₁ => .link (.conv (.base hobs2 hX) hcmp) hlink hb₁⟩

/-- **The application body's two types share one origin**: the generic
instantiation `bt` and the returned closure's observed type `τ` are both
observed relative to the anchor the closure's source certificate gives,
`bt` through the alignment and `τ` through the argument's designation. -/
theorem fa_common_anchor {W : World} {R : Reading V} {Δ arg₁ arg₃ arg₄}
    {D' P Xg bt b1 b2 dx k' B kx s s' sc} {dG bG : Std.U32} {σs σT σG : CEnv} {kc Ds DT C C₄ s₃ sb2 btG sb}
    {Xa nk r τ sr sv}
    (hcorr : PiCorrB W Δ arg₁ D' P B) (hx : Prov W Δ arg₁ (.rigidVar k' dx) Xg kx)
    (h₁ : DerivesS W Δ (.inst D' (.rigidVar k' dx) b1) s) (h₂ : DerivesS W Δ (.inst P Xg bt) s')
    (hcmp : ConvEither W Δ b2 b1 sc)
    (hcert₃ : CellsLinked W Δ arg₃ (ClosureMentions W dG bG) σs σT C)
    (harg₃ : arg₃ kc Ds = some (.rigidVar k' dx)) (hDs : ConvEither W Δ Ds dx s₃)
    (hb2 : DerivesS W Δ (.inst (.lamType DT σT bG) (.rigidVar k' dx) b2) sb2)
    (hcert₄ : CellsLinked W Δ arg₄ (ClosureMentions W dG bG) σs σG C₄) (harg₄ : arg₄ kc Ds = some Xa)
    (hchk : ArgChecked W Δ Ds Xa nk)
    (hβ : DerivesS W Δ (.eval (σG.push Xa) bG r) sr) (hv : DerivesS W Δ (.vtype .io r τ) sv)
    {d₂ b₂ : Std.U32} (hn : W.node bG = some (.Lam d₂ b₂))
    (hb : DerivesS W Δ (.infer .full (σs.push (.rigidVar kc Ds)) bG btG) sb) :
    ∃ D₂ k₂ bt₂, ∀ κD κb wD wb, ViewCert.OK W Δ κD D₂ wD → ViewCert.OK W Δ κb bt₂ wb →
      (∃ n, ∀ θ₁ θs X, ObsMeans W R Δ arg₃ (.lamType D₂ (σs.push (.rigidVar kc Ds)) b₂) (.pi D₂ k₂ D₂ bt₂ κD κb)
        θ₁ X → Binds W R Δ arg₁ θ₁ θs →
        ObsPath W R Δ bt (.lamType D₂ (σs.push (.rigidVar kc Ds)) b₂) (.pi D₂ k₂ D₂ bt₂ κD κb) θs X n) ∧
      ∃ n, TypeObs W Δ arg₄ τ (.lamType D₂ (σs.push (.rigidVar kc Ds)) b₂) (.pi D₂ k₂ D₂ bt₂ κD κb) n := by
  obtain ⟨D₂, k₂, bt₂, sD, sb₂, he, hσk, hdk, hinner, -⟩ := cert_anchor hn hb
  exact ⟨D₂, k₂, bt₂, fun κD κb wD wb hκD hκb =>
    ⟨bt_anchored hcorr hx h₁ h₂ hcmp hcert₃ harg₃ hDs hn he hσk hdk hinner hκD hκb hb2,
     typeObs_of_cert hcert₄ harg₄ hchk hn he hσk hdk hinner hκD hκb hβ hv⟩⟩

end Kernel.Proof.Nbe
