import Proof.Nbe.FragmentObligations
import Proof.Nbe.FragmentInterp

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Coherence of λ types

Two λ types `lamType D₁ σ₁ b` and `lamType D₂ σ₂ b` of one body, with linked
domains and linked captures, mean equally through recorded Π certificates
(`lamType_coherent`). The domains are a link's two endpoints, interpreted
strictly below. The fibres are two inferences of `b` under the captures
extended by the certificates' binders `(k₁, A₁)` and `(k₂, A₂)`: both
certificates are renamed, moving their binders up to one level `K''` above the
designation bound (`shiftUp`), and the fibres are compared there by inference
coherence strictly below, with the source binder designated to the actual
one and both bound to one value. The shifted valuations read a moved
variable as the original and agree with the given ones below `K''`
(`shiftVal`), so the scoped binding survives (`Binds.shift`). Each binder's
type means its domain's meaning, through its certificate's recorded binder
conversion (conversion soundness strictly below), so the two binders' types
mean alike (`DesigTypes.shift`). The fragment's
completeness premises are those the semantic statements already take:
`WorldComplete` from the world's matching (`WorldMatches.worldComplete`) and
`FrameComplete`, the premise of `VTypeSound` and `InstSound`. -/

universe v

variable {V : Type v} [SetTheory V]

/-! ## Views through Π and atom certificates -/

theorem ViewDen.atom_inv {W : World} {R : Reading V} {Δ θ c T} (h : ViewDen W R Δ .atom θ c T) :
    ∃ X, T = .atom X ∧ ValDenotes W R Δ θ c X := by
  cases h with
  | atom hX => exact ⟨_, rfl, hX⟩

theorem Interp.pi_inv {W : World} {R : Reading V} {Δ θ D k A β dc bc P X}
    (h : Interp W R Δ (.pi D k A β dc bc) θ P X) :
    ∃ (DV : TypeShape CVal V) (BV : V → TypeShape CVal V), ViewDen W R Δ dc θ D DV ∧
      (∀ x, x ∈ˢ DV.meaning → ViewDen W R Δ bc (θ.bind k A x) β (BV x)) ∧
      X = piV DV.meaning fun x => (BV x).meaning := by
  obtain ⟨T, hT, rfl⟩ := h
  cases hT with
  | pi hD hB => exact ⟨_, _, hD, hB, rfl⟩

/-! ## The shifted valuation -/

/-- The valuation reading the variables moved by `shiftUp k K`, at and above
`K`, as their originals under `θ.bind k A x`, and agreeing with `θ` below `K`. -/
noncomputable def shiftVal (θ : Valuation V) (k K : Nat) (A : CVal) (x : V) : Valuation V :=
  { θ with rigid := fun l ty =>
      if K ≤ l then (θ.bind k A x).rigid (l - (K - k)) (ty.rename (Function.invFun (shiftUp k K)))
      else θ.rigid l ty }

theorem shiftVal_low {θ : Valuation V} {k K A x l ty} (hl : l < K) :
    (shiftVal θ k K A x).rigid l ty = θ.rigid l ty := by
  simp [shiftVal, Nat.not_le.mpr hl]

theorem shiftVal_moved {θ : Valuation V} {k K A x l ty} (hk : k ≤ K) (hl : k ≤ l) :
    (shiftVal θ k K A x).rigid (shiftUp k K l) (ty.rename (shiftUp k K)) = (θ.bind k A x).rigid l ty := by
  have hinv : Function.invFun (shiftUp k K) ∘ shiftUp k K = id :=
    funext fun j => Function.leftInverse_invFun (shiftUp_strictMono (k := k) (k' := K)).injective j
  have hs : shiftUp k K l = l + (K - k) := by unfold shiftUp; split_ifs <;> omega
  simp only [shiftVal, hs, show K ≤ l + (K - k) by omega, ↓reduceIte, Nat.add_sub_cancel,
    CVal.rename_rename, hinv, CVal.rename_id]

/-- **The shifted valuation reads a renamed view's variables as the original**,
for the variables of a well-leveled view and the binder. -/
theorem shiftVal_reads {θ : Valuation V} {k K A x l ty} (hk : k ≤ K) (hw : ty.Below l ∨ (l = k ∧ ty = A))
    (hA : A.Below k) :
    (shiftVal θ k K A x).rigid (shiftUp k K l) (ty.rename (shiftUp k K)) = (θ.bind k A x).rigid l ty := by
  by_cases hl : k ≤ l
  · exact shiftVal_moved hk hl
  · have hl' : l < k := Nat.lt_of_not_le hl
    have hty : ty.Below k := by
      rcases hw with hw | ⟨rfl, _⟩
      · exact hw.mono hl'.le
      · omega
    rw [shiftUp_lt hl', CVal.shift_eq_self hty, shiftVal_low (by omega)]
    have hne : ¬ (l = k ∧ ty = A) := fun h => by omega
    simp [Valuation.bind, hne]

/-! ## Designating the binder -/

/-- **A scoped binding survives the binder designation**: shifting both sides'
binders to `K''` above the designation bound and designating the source
binder to the actual one, both read as `x`. -/
theorem Binds.shift {W : World} {R : Reading V} {Δ : Ctx} {arg M K θs θ}
    (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0) (hb : Binds W R Δ arg M θs θ)
    (hK : ArgBelow arg K) (hMK : M ≤ K) {k₁ k₂ K'' A₁ A₂ x} (hK₁ : k₁ ≤ K'') (hK₂ : k₂ ≤ K'')
    (hKK : K ≤ K'') (hA₁ : A₁.Below k₁) (hA₂ : A₂.Below k₂) :
    Binds W R Δ (desigSet arg K'' A₁ (.rigidVar K'' A₂)) M (shiftVal θs k₁ K'' A₁ x)
      (shiftVal θ k₂ K'' A₂ x) := by
  classical
  refine ⟨hb.1, hb.2.1, fun l ty hl hn => ?_, fun l ty a ha => ?_⟩
  · have hne : ¬ (l = K'' ∧ ty = A₁) := fun h => by omega
    simp only [desigSet, hne, ↓reduceIte] at hn
    rw [shiftVal_low (by omega), shiftVal_low (by omega)]
    exact hb.2.2.1 l ty hl hn
  · by_cases hk : l = K'' ∧ ty = A₁
    · obtain ⟨rfl, rfl⟩ := hk
      simp only [desigSet, and_self, ↓reduceIte, Option.some.injEq] at ha
      subst ha
      have h₁ := shiftVal_moved (θ := θs) (A := ty) (x := x) (ty := ty) hK₁ (le_refl k₁)
      have h₂ := shiftVal_moved (θ := θ) (A := A₂) (x := x) (ty := A₂) hK₂ (le_refl k₂)
      rw [shiftUp_self hK₁, CVal.shift_eq_self hA₁] at h₁
      rw [shiftUp_self hK₂, CVal.shift_eq_self hA₂] at h₂
      have hr : ValDenotes W R Δ (shiftVal θ k₂ l A₂ x) (.rigidVar l A₂)
          ((shiftVal θ k₂ l A₂ x).rigid l A₂) := Sem.rigid
      rw [h₁]; rw [h₂] at hr
      simpa [Valuation.bind] using hr
    · simp only [desigSet, hk, ↓reduceIte] at ha
      obtain ⟨hkK, -, haK⟩ := hK l ty a ha
      rw [shiftVal_low (by omega)]
      have h := Sem.agree (f := .val Δ θ a (θs.rigid l ty)) (hb.2.2.2 l ty a ha) hfr
        (shiftVal θ k₂ K'' A₂ x).rigid fun l' ty' ho =>
          (shiftVal_low (θ := θ) (by have := (ho.below_pair haK).1; omega)).symm
      exact h

/-! ## Recorded λ types -/

section Recorded

variable {W : World} {tr : Trace}

theorem DerivesT.domLamType_inv {Δ d σ b D n} (h : DerivesT W tr Δ (.dom (.lamType d σ b) D) n) : D = d := by
  cases h with
  | domLamType => rfl

theorem DerivesT.instLamType_inv {Δ d σ b a τ n} (h : DerivesT W tr Δ (.inst (.lamType d σ b) a τ) n) :
    ∃ m, m ∈ tr.deps n ∧ DerivesT W tr Δ (.infer .io (σ.push a) b τ) m := by
  cases h with
  | instLamType hi hd => exact ⟨_, by simp [hd], hi⟩

theorem Trace.supp_union' {T : Trace} {A B : Finset Nat} : T.supp (A ∪ B) = T.supp A ∪ T.supp B := by
  classical
  simp [Trace.supp, Finset.union_biUnion]

theorem Trace.supp_subset_of_mem {T : Trace} {S : Finset Nat} {n : Nat} (h : n ∈ S) :
    T.supp {n} ⊆ T.supp S :=
  Trace.supp_mono fun i hi => ⟨i, by rw [Finset.mem_singleton.mp hi]; exact h, .refl⟩

theorem Trace.supp_subset_of_subset {T : Trace} {S S' : Finset Nat} (h : S ⊆ S') : T.supp S ⊆ T.supp S' :=
  Trace.supp_mono fun i hi => ⟨i, h hi, .refl⟩

theorem Trace.supp_dep {T : Trace} {n m : Nat} (h : m ∈ T.deps n) : T.supp {m} ⊆ T.supp {n} :=
  Trace.supp_mono fun i hi => ⟨n, Finset.mem_singleton_self _, by rw [Finset.mem_singleton.mp hi]; exact .dep h .refl⟩

end Recorded

/-- A code below the shifted levels denotes at the shifted valuation what it
denotes at the original one. -/
theorem ValDenotes.of_shiftVal {W : World} {R : Reading V} {Δ : Ctx}
    (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0) {θ : Valuation V} {k K A x} {c : CVal} {X : V}
    (hc : c.Below K) (h : ValDenotes W R Δ (shiftVal θ k K A x) c X) : ValDenotes W R Δ θ c X := by
  have h' := Sem.agree (f := .val Δ (shiftVal θ k K A x) c X) h hfr θ.rigid fun l ty ho =>
    shiftVal_low (by have := (ho.below_pair hc).1; omega)
  exact h'

theorem CVal.Below.rigidVar_ty {k K : Nat} {A : CVal} (h : (CVal.rigidVar k A).Below K) : A.Below K :=
  h.1.2

/-- A code below the shifted levels denotes at the original valuation what it
denotes at the shifted one. -/
theorem ValDenotes.to_shiftVal {W : World} {R : Reading V} {Δ : Ctx}
    (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0) {θ : Valuation V} {k K A x} {c : CVal} {X : V}
    (hc : c.Below K) (h : ValDenotes W R Δ θ c X) : ValDenotes W R Δ (shiftVal θ k K A x) c X :=
  Sem.agree (f := .val Δ θ c X) h hfr (shiftVal θ k K A x).rigid fun l ty ho =>
    (shiftVal_low (θ := θ) (by have := (ho.below_pair hc).1; omega)).symm

/-- **The designations' types survive the binder designation**, given that the
two new binders' types mean alike. -/
theorem DesigTypes.shift {W : World} {R : Reading V} {Δ : Ctx} {arg des K θs θ}
    (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0) (hbt : DesigTypes W R Δ arg des θs θ)
    (hK : ArgBelow arg K) {k₁ k₂ K'' A₁ A₂ x} (hKK : K ≤ K'') (hK₁ : k₁ ≤ K'') (hK₂ : k₂ ≤ K'')
    (hA₁ : A₁.Below k₁) (hA₂ : A₂.Below k₂)
    (hnew : ∀ X Y, ValDenotes W R Δ θs A₁ X → ValDenotes W R Δ θ A₂ Y → X = Y) :
    DesigTypes W R Δ (desigSet arg K'' A₁ (.rigidVar K'' A₂)) (desSet des K'' A₁ .binder)
      (shiftVal θs k₁ K'' A₁ x) (shiftVal θ k₂ K'' A₂ x) := by
  classical
  refine ⟨fun k A k' A' hB ha X Y hX hY => ?_, fun k D ta hd => ?_⟩
  · by_cases hk : k = K'' ∧ A = A₁
    · obtain ⟨rfl, rfl⟩ := hk
      simp only [desigSet, and_self, ↓reduceIte, Option.some.injEq] at ha
      cases ha
      exact hnew X Y (ValDenotes.of_shiftVal hfr (hA₁.mono hK₁) hX)
        (ValDenotes.of_shiftVal hfr (hA₂.mono hK₂) hY)
    · simp only [desigSet, hk, ↓reduceIte] at ha
      simp only [desSet, hk, ↓reduceIte] at hB
      obtain ⟨-, hAK, haK⟩ := hK k A _ ha
      exact hbt.1 k A k' A' hB ha X Y (ValDenotes.of_shiftVal hfr (hAK.mono hKK) hX)
        (ValDenotes.of_shiftVal hfr (haK.rigidVar_ty.mono hKK) hY)
  · by_cases hk : k = K'' ∧ D = A₁
    · simp [desSet, hk] at hd
    · simp only [desSet, hk, ↓reduceIte] at hd
      obtain ⟨hs, htk, X, hX⟩ := hbt.2 k D ta hd
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs
      have hkK := (hK k D a ha).1
      refine ⟨by simp [desigSet, hk, ha], htk, X, ValDenotes.to_shiftVal hfr (htk.mono (by omega)) hX⟩

/-! ## The fibre's captures -/

section Fibre

variable {W : World} {tr : Trace} {R : Reading V} {Δ : Ctx}

/-- **The fibre's captures are linked**: cell by cell, and the two binders by
the binder link, under the binder designation. -/
theorem CellsLinkedT.fibre {arg : Nat → CVal → Option CVal} {des : Nat → CVal → Option Desig} {M K K'' : Nat}
    {A₁ A₂ : CVal} {Sσ : Finset Nat} {σ₁ σ₂ : CEnv} {b : Std.U32} (hK : ArgBelow arg K) (hMK : M ≤ K)
    (hKK : K ≤ K'') (hσ : CellsLinkedT W tr Δ arg des M (fun i => Mentions W b (i + 1)) σ₁ σ₂ Sσ)
    (hA₁ : ValComplete W A₁) (hA₂ : ValComplete W A₂) :
    CellsLinkedT W tr Δ (desigSet arg K'' A₁ (.rigidVar K'' A₂)) (desSet des K'' A₁ .binder) M
      (Mentions W b) (σ₁.push (.rigidVar K'' A₁)) (σ₂.push (.rigidVar K'' A₂)) Sσ := by
  refine ⟨by simpa using hσ.1, fun i hi => ?_, fun i c c' hi hc hc' => ?_⟩
  · cases i with
    | zero => simp
    | succ i => simpa using hσ.2.1 i hi
  · cases i with
    | zero =>
      simp only [CEnv.cell_push_zero, Option.some.injEq] at hc hc'
      subst hc hc'
      exact ⟨∅, Finset.empty_subset _, .binder (by simp [desSet]) (by simp [desigSet]) hA₁ hA₂⟩
    | succ i =>
      simp only [CEnv.cell_push_succ] at hc hc'
      obtain ⟨S₀, hS₀, hp⟩ := hσ.2.2 i c c' hi hc hc'
      exact ⟨S₀, hS₀, ProvT.extend hK hMK hKK (fun _ _ h => desSet_other (by omega)) hp⟩

/-- **The fibre's captures are complete**: the binder, a rigid variable of a
complete type, and the captures. -/
theorem fibre_cells {σ : CEnv} {K'' : Nat} {A : CVal} {b : Std.U32} (hA : ValComplete W A)
    (hc : ∀ i c, Mentions W b (i + 1) → σ.cell i = some c → ValComplete W c) :
    ∀ i c, Mentions W b i → (σ.push (.rigidVar K'' A)).cell i = some c → ValComplete W c := by
  intro i c hm h
  cases i with
  | zero =>
    simp only [CEnv.cell_push_zero, Option.some.injEq] at h
    subst h
    exact ⟨.rigid hA.1 (by simp) (by simp), by simp [CVal.rigidVar, CVal.IsLamType]⟩
  | succ i =>
    simp only [CEnv.cell_push_succ] at h
    exact hc i c hm h

end Fibre

/-! ## Coherence of two λ types -/

/-- **Two λ types of one body with linked domains and captures mean equally**
through recorded Π certificates, given the fragment's claims below every
instance recording only their links' and certificates' nodes. -/
theorem lamType_coherent {W : World} {R : Reading V} {Δ : Ctx} {tr : Trace}
    {arg : Nat → CVal → Option CVal} {des : Nat → CVal → Option Desig} {M K : Nat} {cert : CVal → Prop}
    {θs θ : Valuation V} {o : SupInst}
    (IH : ∀ o', (supportOrder tr).rel o' o → ∀ arg des M K θs θ, FragAll W R Δ tr arg des M K cert θs θ o')
    (hR : ReadingMatches W R) (hcert : ∀ c, ValComplete W c → cert c)
    (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0) (hb : Binds W R Δ arg M θs θ)
    (hbt : DesigTypes W R Δ arg des θs θ) (hK : ArgBelow arg K) (hMK : M ≤ K) {D₁ D₂ : CVal} {σ₁ σ₂ : CEnv}
    {b : Std.U32} {SD Sσ S₁ S₂ : Finset Nat} {κ₁ κ₂ : ViewCert} {X Y : V}
    (hD : ProvT W tr Δ arg des M D₁ D₂ SD) (hD₁ : ValComplete W D₁) (hD₂ : ValComplete W D₂)
    (hσ : CellsLinkedT W tr Δ arg des M (fun i => Mentions W b (i + 1)) σ₁ σ₂ Sσ)
    (hs₁ : ∀ i, Mentions W b (i + 1) → (σ₁.cell i).isSome)
    (hc₁ : ∀ i c, Mentions W b (i + 1) → σ₁.cell i = some c → ValComplete W c)
    (hc₂ : ∀ i c, Mentions W b (i + 1) → σ₂.cell i = some c → ValComplete W c)
    (hfrag : FragUnder W b)
    (hκ₁ : ViewCertT.OK W tr Δ κ₁ (.lamType D₁ σ₁ b) S₁) (hκ₂ : ViewCertT.OK W tr Δ κ₂ (.lamType D₂ σ₂ b) S₂)
    (hn₁ : κ₁.NoInst) (hn₂ : κ₂.NoInst) (hbc₁ : κ₁.BindersComplete W) (hbc₂ : κ₂.BindersComplete W)
    (hw₁ : CertWellLeveled W κ₁ (.lamType D₁ σ₁ b)) (hw₂ : CertWellLeveled W κ₂ (.lamType D₂ σ₂ b))
    (hd₁ : Disjoint (tr.supp S₁) (tr.supp (SD ∪ Sσ ∪ S₂))) (hd₂ : Disjoint (tr.supp S₂) (tr.supp (SD ∪ Sσ)))
    (hlt : ∀ rk C, (∀ i ∈ C, ∃ j ∈ SD ∪ Sσ ∪ S₁ ∪ S₂, tr.Reach j i) → (supportOrder tr).rel ⟨rk, C⟩ o)
    (hX : Interp W R Δ κ₁ θs (.lamType D₁ σ₁ b) X) (hY : Interp W R Δ κ₂ θ (.lamType D₂ σ₂ b) Y) :
    X = Y := by
  cases hκ₁ with
  | atom hl => exact absurd trivial hl
  | inst => exact hn₁.elim
  | @pi _ D₁' k₁ A₁ β₁ dc₁ bc₁ nD₁ nβ₁ SD₁ Sβ₁ Sc₁ _ hdom₁ hPk₁ hAk₁ hconv₁ hinst₁ hdc₁ hbc₁' hdi₁ hdj₁ =>
  cases hκ₂ with
  | atom hl => exact absurd trivial hl
  | inst => exact hn₂.elim
  | @pi _ D₂' k₂ A₂ β₂ dc₂ bc₂ nD₂ nβ₂ SD₂ Sβ₂ Sc₂ _ hdom₂ hPk₂ hAk₂ hconv₂ hinst₂ hdc₂ hbc₂' hdi₂ hdj₂ =>
  obtain rfl := hdom₁.domLamType_inv
  obtain rfl := hdom₂.domLamType_inv
  obtain ⟨nI₁, hnI₁, hI₁⟩ := hinst₁.instLamType_inv
  obtain ⟨nI₂, hnI₂, hI₂⟩ := hinst₂.instLamType_inv
  obtain ⟨-, hσ₁k⟩ : D₁'.Below k₁ ∧ σ₁.Below k₁ := hPk₁
  obtain ⟨-, hσ₂k⟩ : D₂'.Below k₂ ∧ σ₂.Below k₂ := hPk₂
  obtain ⟨DV₁, BV₁, hDV₁, hBV₁, rfl⟩ := hX.pi_inv
  obtain ⟨DV₂, BV₂, hDV₂, hBV₂, rfl⟩ := hY.pi_inv
  obtain ⟨rfl, -⟩ := hdc₁.atom_of_not hD₁.2
  obtain ⟨rfl, -⟩ := hdc₂.atom_of_not hD₂.2
  obtain ⟨XD₁, rfl, hXD₁⟩ := hDV₁.atom_inv
  obtain ⟨XD₂, rfl, hXD₂⟩ := hDV₂.atom_inv
  -- The domains: a link interpreted strictly below.
  have hdom : XD₁ = XD₂ :=
    (IH _ (hlt rankInterp SD fun i hi => ⟨i, by simp [hi], .refl⟩) arg des M K θs θ).interp hb D₁' D₂' SD
      XD₁ XD₂ hD₁ hD₂ hD rfl hXD₁ hXD₂
  -- The supports' disjointness, piece by piece.
  have hS₁ : ∀ {A}, A ⊆ insert nD₁ (insert nβ₁ (SD₁ ∪ Sβ₁ ∪ Sc₁)) → tr.supp A ⊆ tr.supp
      (insert nD₁ (insert nβ₁ (SD₁ ∪ Sβ₁ ∪ Sc₁))) := Trace.supp_subset_of_subset
  have hS₂ : ∀ {A}, A ⊆ insert nD₂ (insert nβ₂ (SD₂ ∪ Sβ₂ ∪ Sc₂)) → tr.supp A ⊆ tr.supp
      (insert nD₂ (insert nβ₂ (SD₂ ∪ Sβ₂ ∪ Sc₂))) := Trace.supp_subset_of_subset
  have hβ₁ : tr.supp {nI₁} ⊆ tr.supp {nβ₁} := Trace.supp_dep hnI₁
  have hβ₂ : tr.supp {nI₂} ⊆ tr.supp {nβ₂} := Trace.supp_dep hnI₂
  simp only [Trace.supp_union', Finset.disjoint_union_right] at hd₁ hd₂ hdi₁ hdi₂
  obtain ⟨⟨hd₁D, hd₁σ⟩, hd₁₂⟩ := hd₁
  obtain ⟨hd₂D, hd₂σ⟩ := hd₂
  obtain ⟨⟨hdi₁D, hdi₁β⟩, hdi₁c⟩ := hdi₁
  obtain ⟨⟨hdi₂D, hdi₂β⟩, hdi₂c⟩ := hdi₂
  have m₁β : tr.supp {nβ₁} ⊆ tr.supp (insert nD₁ (insert nβ₁ (SD₁ ∪ Sβ₁ ∪ Sc₁))) := hS₁ (by simp)
  have m₁B : tr.supp Sβ₁ ⊆ tr.supp (insert nD₁ (insert nβ₁ (SD₁ ∪ Sβ₁ ∪ Sc₁))) :=
    hS₁ fun i hi => by simp [hi]
  have m₁c : tr.supp Sc₁ ⊆ tr.supp (insert nD₁ (insert nβ₁ (SD₁ ∪ Sβ₁ ∪ Sc₁))) :=
    hS₁ fun i hi => by simp [hi]
  have m₂β : tr.supp {nβ₂} ⊆ tr.supp (insert nD₂ (insert nβ₂ (SD₂ ∪ Sβ₂ ∪ Sc₂))) := hS₂ (by simp)
  have m₂B : tr.supp Sβ₂ ⊆ tr.supp (insert nD₂ (insert nβ₂ (SD₂ ∪ Sβ₂ ∪ Sc₂))) :=
    hS₂ fun i hi => by simp [hi]
  have m₂c : tr.supp Sc₂ ⊆ tr.supp (insert nD₂ (insert nβ₂ (SD₂ ∪ Sβ₂ ∪ Sc₂))) :=
    hS₂ fun i hi => by simp [hi]
  -- The binders' types mean the domains' common meaning, through the
  -- certificates' recorded binder conversions.
  have hA₁D : ∀ X, ValDenotes W R Δ θs A₁ X → X = XD₁ := fun Z hZ => by
    rcases hconv₁ with ⟨rfl, -⟩ | ⟨nc, hc, rfl⟩
    · exact ValComplete.determinate hR hD₁.1 hD₁.2 _ _ hZ hXD₁
    · exact (IH _ (hlt rankConv (insert nc (∅ ∪ ∅)) fun i hi => ⟨nc, by simp, by simp at hi; subst hi; exact .refl⟩)
        arg des M K θs θ).convSource A₁ D₁' .atom .atom nc ∅ ∅ Z XD₁ (hcert _ hbc₁.1) (hcert _ hD₁) hc
        (.atom hbc₁.1.2) (.atom hD₁.2) rfl (Interp.atom_iff.mpr hZ) (Interp.atom_iff.mpr hXD₁)
  have hA₂D : ∀ Y, ValDenotes W R Δ θ A₂ Y → Y = XD₂ := fun Z hZ => by
    rcases hconv₂ with ⟨rfl, -⟩ | ⟨nc, hc, rfl⟩
    · exact ValComplete.determinate hR hD₂.1 hD₂.2 _ _ hZ hXD₂
    · exact (IH _ (hlt rankConv (insert nc (∅ ∪ ∅)) fun i hi => ⟨nc, by simp, by simp at hi; subst hi; exact .refl⟩)
        arg des M K θs θ).conv A₂ D₂' .atom .atom nc ∅ ∅ Z XD₂ (hcert _ hbc₂.1) (hcert _ hD₂) hc
        (.atom hbc₂.1.2) (.atom hD₂.2) rfl (Interp.atom_iff.mpr hZ) (Interp.atom_iff.mpr hXD₂)
  -- The fibres, compared at a common level above the designation bound.
  refine (congrArg (fun A => piV A fun x => (BV₁ x).meaning) hdom).trans (piV_congr fun x hx => ?_)
  have hx₁ : x ∈ˢ XD₁ := hdom ▸ hx
  set K'' := max K (max k₁ k₂) with hK''
  have hK₁ : k₁ ≤ K'' := by omega
  have hK₂ : k₂ ≤ K'' := by omega
  have hKK : K ≤ K'' := by omega
  have hr₁ : ∀ l ty, CertReach W bc₁ β₁ l ty →
      (shiftVal θs k₁ K'' A₁ x).rigid (shiftUp k₁ K'' l) (ty.rename (shiftUp k₁ K'')) =
        (θs.bind k₁ A₁ x).rigid l ty := fun l ty hr => by
    refine shiftVal_reads hK₁ ?_ hAk₁
    by_cases hk : l = k₁ ∧ ty = A₁
    · exact Or.inr hk
    · exact Or.inl (hw₁ l ty (Or.inr (Or.inr (Or.inr ⟨hr, hk⟩))))
  have hr₂ : ∀ l ty, CertReach W bc₂ β₂ l ty →
      (shiftVal θ k₂ K'' A₂ x).rigid (shiftUp k₂ K'' l) (ty.rename (shiftUp k₂ K'')) =
        (θ.bind k₂ A₂ x).rigid l ty := fun l ty hr => by
    refine shiftVal_reads hK₂ ?_ hAk₂
    by_cases hk : l = k₂ ∧ ty = A₂
    · exact Or.inr hk
    · exact Or.inl (hw₂ l ty (Or.inr (Or.inr (Or.inr ⟨hr, hk⟩))))
  have hV₁ := ViewDen.rename hfr (hBV₁ x hx₁) _ shiftUp_strictMono _ hr₁
  have hV₂ := ViewDen.rename hfr (hBV₂ x hx) _ shiftUp_strictMono _ hr₂
  have hwB₁ : CertWellLeveled W bc₁ β₁ := fun l ty hr => by
    by_cases hk : l = k₁ ∧ ty = A₁
    · obtain ⟨rfl, rfl⟩ := hk; exact hAk₁
    · exact hw₁ l ty (Or.inr (Or.inr (Or.inr ⟨hr, hk⟩)))
  have hwB₂ : CertWellLeveled W bc₂ β₂ := fun l ty hr => by
    by_cases hk : l = k₂ ∧ ty = A₂
    · obtain ⟨rfl, rfl⟩ := hk; exact hAk₂
    · exact hw₂ l ty (Or.inr (Or.inr (Or.inr ⟨hr, hk⟩)))
  have hI₁' := hI₁.rename (shiftUp_strictMono (k := k₁) (k' := K''))
  have hI₂' := hI₂.rename (shiftUp_strictMono (k := k₂) (k' := K''))
  rw [Ctx.rename_rigidFree _ hfr] at hI₁' hI₂'
  simp only [Form.rename, CEnv.push_rename, CVal.rename_rigidVar, shiftUp_self hK₁, shiftUp_self hK₂,
    CEnv.shift_eq_self hσ₁k, CEnv.shift_eq_self hσ₂k, CVal.shift_eq_self hAk₁, CVal.shift_eq_self hAk₂]
    at hI₁' hI₂'
  have hlt' := hlt rankInferCoh (insert nI₁ (insert nI₂ (Sσ ∪ Sβ₁ ∪ Sβ₂)))
    fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_union] at hi
      rcases hi with rfl | rfl | (hi | hi) | hi
      · exact ⟨nβ₁, by simp, .dep hnI₁ .refl⟩
      · exact ⟨nβ₂, by simp, .dep hnI₂ .refl⟩
      · exact ⟨i, by simp [hi], .refl⟩
      · exact ⟨i, by simp [hi], .refl⟩
      · exact ⟨i, by simp [hi], .refl⟩
  exact (IH _ hlt' (desigSet arg K'' A₁ (.rigidVar K'' A₂)) (desSet des K'' A₁ .binder) M
    (K'' + 1) (shiftVal θs k₁ K'' A₁ x) (shiftVal θ k₂ K'' A₂ x)).inferCoh
    (Binds.shift hfr hb hK hMK hK₁ hK₂ hKK hAk₁ hAk₂)
    (DesigTypes.shift hfr hbt hK hKK hK₁ hK₂ hAk₁ hAk₂ fun X Y hX hY =>
      (hA₁D X hX).trans (hdom.trans (hA₂D Y hY).symm))
    (fun k D a ha => by
      by_cases hk : k = K'' ∧ D = A₁
      · obtain ⟨rfl, rfl⟩ := hk
        simp only [desigSet, and_self, ↓reduceIte, Option.some.injEq] at ha
        subst ha
        exact ⟨by omega, hAk₁.mono (by omega), ⟨by omega, hAk₂.mono (by omega)⟩, trivial⟩
      · simp only [desigSet, hk, ↓reduceIte] at ha
        obtain ⟨h₁, h₂, h₃⟩ := hK k D a ha
        exact ⟨by omega, h₂.mono (by omega), h₃.mono (by omega)⟩)
    (by omega) _ _ b .io .io _ _ Δ.params Δ.scope Δ.params Δ.scope _ nI₁ nI₂ (bc₁.rename (shiftUp k₁ K'')) (bc₂.rename (shiftUp k₂ K''))
    Sβ₁ Sβ₂ _ _ hfrag
    (fun i hi => by cases i with | zero => simp | succ i => simpa using hs₁ i hi)
    (fibre_cells hbc₁.1 hc₁) (fibre_cells hbc₂.1 hc₂)
    (CellsLinkedT.fibre hK hMK hKK hσ hbc₁.1 hbc₂.1) hI₁' hI₂'
    (hbc₁'.rename hfr shiftUp_strictMono hn₁.2) (hbc₂'.rename hfr shiftUp_strictMono hn₂.2)
    hn₁.2.rename hn₂.2.rename hbc₁.2.2.rename hbc₂.2.2.rename
    (hwB₁.rename shiftUp_strictMono) (hwB₂.rename shiftUp_strictMono)
    (by
      simp only [Trace.supp_union', Finset.disjoint_union_right]
      exact ⟨⟨hd₁σ.mono_left (hβ₁.trans m₁β), hdi₁β.mono_left hβ₁⟩, hd₁₂.mono (hβ₁.trans m₁β) m₂B⟩)
    (by
      simp only [Trace.supp_union', Finset.disjoint_union_right]
      exact ⟨⟨hd₂σ.mono_left (hβ₂.trans m₂β), (hd₁₂.mono m₁B (hβ₂.trans m₂β)).symm⟩, hdi₂β.mono_left hβ₂⟩)
    (by
      simp only [Trace.supp_union', Finset.disjoint_union_right]
      exact ⟨hd₁σ.mono_left m₁B, hd₁₂.mono m₁B m₂B⟩)
    (hd₂σ.mono_left m₂B)
    rfl ⟨_, hV₁, TypeShape.meaning_mapCode _ _⟩ ⟨_, hV₂, TypeShape.meaning_mapCode _ _⟩

/-! ## The λ body -/

section LamBody

variable {W : World} {tr : Trace}

theorem DerivesT.lamFull_inv {Δ σ e d b bt n} (hn : W.node e = some (.Lam d b))
    (h : DerivesT W tr Δ (.infer .full σ e bt) n) :
    ∃ σ' D m, m ∈ tr.deps n ∧ DerivesT W tr Δ (.eval σ d D) m ∧ Agree W e σ σ' ∧ bt = .lamType D σ' b := by
  cases h with
  | lamFull hn' _ _ he _ _ _ hag hd =>
    rw [hn] at hn'; cases hn'
    exact ⟨_, _, _, by simp [hd], he, hag, rfl⟩
  | _ => simp_all

theorem DerivesT.evalLam_inv {Δ σ e d b r n} (hn : W.node e = some (.Lam d b))
    (h : DerivesT W tr Δ (.eval σ e r) n) : ∃ σ', Agree W e σ σ' ∧ r = .lam d σ' b := by
  cases h with
  | lam hn' hag _ => rw [hn] at hn'; cases hn'; exact ⟨_, hag, rfl⟩
  | _ => simp_all

/-- **A closure's infer-only value type, through tag variants**: the domain
evaluated under the closure's environment or a variant of it, recorded below. -/
theorem DerivesT.vtype_lam_io_inv {Δ d σ b τ n} (h : DerivesT W tr Δ (.vtype .io (.lam d σ b) τ) n) :
    ∃ σ' D m, (σ' = σ ∨ CEnv.TagVariant W.ClassFits σ σ') ∧ DerivesT W tr Δ (.eval σ' d D) m ∧
      tr.Reach n m ∧ τ = .lamType D σ' b := by
  generalize hf : Form.vtype .io (.lam d σ b) τ = f at h
  induction h generalizing σ τ with
  | @vLamIO _ _ _ _ _ nd₁ nd hd hdd =>
    cases hf
    cases hd with
    | @domLam _ _ _ _ _ ne₁ _ he hde =>
      exact ⟨_, _, _, Or.inl rfl, he, .dep (show nd₁ ∈ tr.deps nd by simp [hdd])
        (.dep (show ne₁ ∈ tr.deps nd₁ by simp [hde]) .refl), rfl⟩
  | vPiIO hpi _ _ => cases hf; exact hpi.elim
  | @vtypeVariant _ _ _ _ _ nd₁ nd hv _ hdd ih =>
    cases hf
    cases hv with
    | lam hσ =>
      obtain ⟨σ', D, m, hvar, he, hr, rfl⟩ := ih rfl
      refine ⟨σ', D, m, Or.inr ?_, he, .dep (show nd₁ ∈ tr.deps nd by simp [hdd]) hr, rfl⟩
      rcases hvar with rfl | hvar
      · exact hσ
      · exact TagRel.trans hσ hvar
  | _ => cases hf

/-- Links carry over to environments agreeing on what they link. -/
theorem CellsLinkedT.agree {Δ arg des M m} {σ σ' τ τ' : CEnv} {S} (h : CellsLinkedT W tr Δ arg des M m σ σ' S)
    (h₁ : σ.subst = τ.subst ∧ ∀ i, m i → σ.cell i = τ.cell i)
    (h₂ : σ'.subst = τ'.subst ∧ ∀ i, m i → σ'.cell i = τ'.cell i) : CellsLinkedT W tr Δ arg des M m τ τ' S :=
  ⟨h₁.1 ▸ h₂.1 ▸ h.1, fun i hi => by rw [← h₁.2 i hi, ← h₂.2 i hi]; exact h.2.1 i hi,
    fun i c c' hi hc hc' => h.2.2 i c c' hi (by rw [h₁.2 i hi]; exact hc) (by rw [h₂.2 i hi]; exact hc')⟩

theorem Trace.supp_insert' {T : Trace} {a : Nat} {S : Finset Nat} : T.supp (insert a S) = T.supp {a} ∪ T.supp S := by
  rw [Finset.insert_eq, Trace.supp_union']

end LamBody

/-- **The body coherence of a λ**, from the fragment's claims strictly below:
the generic type and the observed type are two λ types of the inner body,
with domains evaluated from one occurrence under linked captures and linked
captures (`lamType_coherent`). Every call records the domains' evaluations,
the links and the certificates, and drops the generic inference node. -/
theorem BodyCoherenceT.lam_case {W : World} {R : Reading V} {Δ : Ctx} {tr : Trace}
    {arg : Nat → CVal → Option CVal} {des : Nat → CVal → Option Desig} {M K : Nat} {cert : CVal → Prop}
    {θs θ : Valuation V} {o : SupInst}
    (IH : ∀ o', (supportOrder tr).rel o' o → ∀ arg des M K θs θ, FragAll W R Δ tr arg des M K cert θs θ o')
    (hR : ReadingMatches W R) (hcert : ∀ c, ValComplete W c → cert c)
    (hW : WorldComplete W) (hΔc : FrameComplete W Δ) (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    (hb : Binds W R Δ arg M θs θ) (hbt : DesigTypes W R Δ arg des θs θ) (hK : ArgBelow arg K) (hMK : M ≤ K)
    {σg σa : CEnv} {b d₂ b₂ : Std.U32} {bt r τ : CVal} {S : Finset Nat} {ng ne nv : Nat}
    {κbt κτ : ViewCert} {Sbt Sτ : Finset Nat} {X Y : V}
    (hn : W.node b = some (.Lam d₂ b₂)) (hfrag : FragTerm W b)
    (hsg : ∀ j, Mentions W b j → (σg.cell j).isSome)
    (hcg : ∀ j c, Mentions W b j → σg.cell j = some c → ValComplete W c ∧ ∃ X, ValDenotes W R Δ θs c X)
    (hca : ∀ j c, Mentions W b j → σa.cell j = some c → ValComplete W c ∧ ∃ X, ValDenotes W R Δ θ c X)
    (hl : CellsLinkedT W tr Δ arg des M (Mentions W b) σg σa S)
    (hg : DerivesT W tr Δ (.infer .full σg b bt) ng) (he : DerivesT W tr Δ (.eval σa b r) ne)
    (hv : DerivesT W tr Δ (.vtype .io r τ) nv) (hκbt : ViewCertT.OK W tr Δ κbt bt Sbt)
    (hκτ : ViewCertT.OK W tr Δ κτ τ Sτ) (hn₁ : κbt.NoInst) (hn₂ : κτ.NoInst)
    (hc₁ : κbt.BindersComplete W) (hc₂ : κτ.BindersComplete W) (hw₁ : CertWellLeveled W κbt bt)
    (hw₂ : CertWellLeveled W κτ τ)
    (hdg : Disjoint (tr.supp {ng}) (tr.supp (insert ne (insert nv (S ∪ Sbt ∪ Sτ)))))
    (hdv : Disjoint (tr.supp {nv}) (tr.supp (S ∪ Sbt ∪ Sτ)))
    (hdc : Disjoint (tr.supp Sbt) (tr.supp (S ∪ Sτ))) (hdc' : Disjoint (tr.supp Sτ) (tr.supp S))
    (ho : o = ⟨rankBody, insert ng (insert ne (insert nv (S ∪ Sbt ∪ Sτ)))⟩)
    (hX : Interp W R Δ κbt θs bt X) (hY : Interp W R Δ κτ θ τ Y) : X = Y := by
  obtain ⟨σg', Dg, m₃, hm₃, hDg, hagg, rfl⟩ := hg.lamFull_inv hn
  obtain ⟨σa', haga, rfl⟩ := he.evalLam_inv hn
  obtain ⟨σv, Da, ma, hvar, hDa, hreach, rfl⟩ := hv.vtype_lam_io_inv
  -- The actual captures, through the closure's environment and its variant.
  have hla : CellsLinkedT W tr Δ arg des M (Mentions W b) σg σa' S :=
    hl.agree ⟨rfl, fun _ _ => rfl⟩ ⟨haga.1, fun i hi => haga.2 i hi⟩
  have hlv : CellsLinkedT W tr Δ arg des M (Mentions W b) σg σv S := by
    rcases hvar with rfl | hvar
    · exact hla
    · exact hla.variantR hvar
  have hcv : ∀ j c, Mentions W b j → σv.cell j = some c → ValComplete W c ∧ ∃ X, ValDenotes W R Δ θ c X := by
    intro j c hj hc
    have hc' : ∃ c₀, σa'.cell j = some c₀ ∧ (c₀ = c ∨ TagVariant W.ClassFits c₀ c) := by
      rcases hvar with rfl | hvar
      · exact ⟨c, hc, Or.inl rfl⟩
      · obtain ⟨c₀, h₀, hv₀⟩ := CEnv.TagVariant.cell_rev hvar hc
        exact ⟨c₀, h₀, Or.inr hv₀⟩
    obtain ⟨c₀, h₀, hv₀⟩ := hc'
    rw [← haga.2 j hj] at h₀
    obtain ⟨hcc, X, hX⟩ := hca j c₀ hj h₀
    rcases hv₀ with rfl | hv₀
    · exact ⟨hcc, X, hX⟩
    · exact ⟨⟨hcc.1.tagVariant hv₀, (TagVariant.isLamType_iff hv₀).not.mp hcc.2⟩, X,
        hX.tagVariant hcc.1 hcc.2 hv₀⟩
  have hsv : ∀ j, Mentions W b j → (σv.cell j).isSome := by
    intro j hj
    have hsa : (σa'.cell j).isSome := by
      rw [← haga.2 j hj]; exact (hl.2.1 j hj).mp (hsg j hj)
    rcases hvar with rfl | hvar
    · exact hsa
    · exact CEnv.TagVariant.cell_isSome hvar hsa
  -- The domains: evaluations of one occurrence under linked captures.
  have hDgS := hDg.derives.sized
  have hDaS := hDa.derives.sized
  have hDgC : ValComplete W Dg := hDgS.choose_spec.complete hW hΔc
    ⟨fun i hi => hsg i (Mentions.lamD hn hi), fun i a hi ha => (hcg i a (Mentions.lamD hn hi) ha).1⟩
  have hDaC : ValComplete W Da := hDaS.choose_spec.complete hW hΔc
    ⟨fun i hi => hsv i (Mentions.lamD hn hi), fun i a hi ha => (hcv i a (Mentions.lamD hn hi) ha).1⟩
  have hD : ProvT W tr Δ arg des M Dg Da (insert m₃ (insert ma S)) :=
    ProvT.sameOcc_of_links (ps := Δ.params) (sc := Δ.scope) (ps' := Δ.params) (sc' := Δ.scope)
      (Or.inr (hfrag.lam_dom hn)) (hlv.restrict fun i hi => Mentions.lamD hn hi) (by simpa [Ctx.rescope] using hDg)
      (by simpa [Ctx.rescope] using hDa)
  -- The inner body's captures.
  have hσ : CellsLinkedT W tr Δ arg des M (fun i => Mentions W b₂ (i + 1)) σg' σv S :=
    ((hlv.agree ⟨hagg.1, fun i hi => hagg.2 i hi⟩ ⟨rfl, fun _ _ => rfl⟩).restrict
      fun i hi => Mentions.lamB hn hi)
  -- Supports.
  have hm₃s : tr.supp {m₃} ⊆ tr.supp {ng} := Trace.supp_dep hm₃
  have hmas : tr.supp {ma} ⊆ tr.supp {nv} :=
    Trace.supp_mono fun i hi => ⟨nv, Finset.mem_singleton_self _, by rw [Finset.mem_singleton.mp hi]; exact hreach⟩
  simp only [Trace.supp_insert', Trace.supp_union', Finset.disjoint_union_right] at hdg hdv hdc
  obtain ⟨hgne, hgnv, ⟨hgS, hgbt⟩, hgτ⟩ := hdg
  obtain ⟨⟨hvS, hvbt⟩, hvτ⟩ := hdv
  obtain ⟨hbtS, hbtτ⟩ := hdc
  have hng : ng ∈ tr.supp {ng} := Trace.mem_supp.mpr ⟨ng, Finset.mem_singleton_self _, .refl⟩
  refine lamType_coherent IH hR hcert hfr hb hbt hK hMK hD hDgC hDaC hσ
    (fun i hi => by rw [← hagg.2 i (Mentions.lamB hn hi)]; exact hsg i (Mentions.lamB hn hi))
    (fun i c hi hc => (hcg i c (Mentions.lamB hn hi) (by rw [hagg.2 i (Mentions.lamB hn hi)]; exact hc)).1)
    (fun i c hi hc => (hcv i c (Mentions.lamB hn hi) hc).1)
    (hfrag.lam_body hn) hκbt hκτ hn₁ hn₂ hc₁ hc₂ hw₁ hw₂ ?_ ?_ ?_ hX hY
  · simp only [Trace.supp_insert', Trace.supp_union', Finset.disjoint_union_right]
    exact ⟨⟨⟨(hgbt.symm.mono_right hm₃s), (hvbt.symm.mono_right hmas), hbtS⟩, hbtS⟩, hbtτ⟩
  · simp only [Trace.supp_insert', Trace.supp_union', Finset.disjoint_union_right]
    exact ⟨⟨(hgτ.symm.mono_right hm₃s), (hvτ.symm.mono_right hmas), hdc'⟩, hdc'⟩
  · intro rk C hC
    subst ho
    refine Prod.Lex.left _ _ (Trace.supp_lt (r := ng) (fun i hi => ?_) ?_ ?_)
    · obtain ⟨j, hj, hji⟩ := hC i hi
      simp only [Finset.mem_union, Finset.mem_insert] at hj
      rcases hj with (((rfl | rfl | hj) | hj) | hj) | hj
      · exact ⟨ng, by simp, .dep hm₃ hji⟩
      · exact ⟨nv, by simp, hreach.trans hji⟩
      · exact ⟨j, by simp [hj], hji⟩
      · exact ⟨j, by simp [hj], hji⟩
      · exact ⟨j, by simp [hj], hji⟩
      · exact ⟨j, by simp [hj], hji⟩
    · exact Trace.mem_supp.mpr ⟨ng, by simp, .refl⟩
    · intro h
      obtain ⟨i, hi, hir⟩ := Trace.mem_supp.mp h
      obtain ⟨j, hj, hji⟩ := hC i hi
      have hjng : ng ∈ tr.supp {j} := Trace.mem_supp.mpr ⟨j, Finset.mem_singleton_self _, hji.trans hir⟩
      simp only [Finset.mem_union, Finset.mem_insert] at hj
      rcases hj with (((rfl | rfl | hj) | hj) | hj) | hj
      · have := (hji.trans hir).le; have := tr.deps_lt _ _ hm₃; omega
      · exact Finset.disjoint_left.mp hgnv hng (hmas hjng)
      · exact Finset.disjoint_left.mp hgS hng (Trace.supp_subset_of_mem hj hjng)
      · exact Finset.disjoint_left.mp hgS hng (Trace.supp_subset_of_mem hj hjng)
      · exact Finset.disjoint_left.mp hgbt hng (Trace.supp_subset_of_mem hj hjng)
      · exact Finset.disjoint_left.mp hgτ hng (Trace.supp_subset_of_mem hj hjng)

end Kernel.Proof.Nbe
