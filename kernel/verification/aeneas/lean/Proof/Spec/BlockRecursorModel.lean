import Proof.Spec.BlockPackageReading
import Proof.Spec.RecursorIota
import ConLeche.Semantics.Tower.BlockRecTower

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction
open Model Semantics ConLeche.Term

universe v
variable {V : Type v} [SetTheory V]

namespace BlockModelAtValuation

variable {cval : Name → (Name → Nat) → V} {names : List Name} {d : BlockData V}
  (model : BlockModelAtValuation cval names d)
  {ψ : Name → Nat} {ρp : Nat → V}

include model

/-- The block operator is accessible at every fitting parameter frame. -/
theorem accessible (hs : Sat V (d.params ψ).reverse ρp) :
    AccW (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp) := by
  obtain ⟨A, hA, hfit⟩ := model.fitAcc ψ ρp hs
  exact ⟨A, hA, hfit.accTuple (model.fibre ψ ρp hs)⟩

/-- Simultaneous induction over the block's least fixed point. -/
theorem induction (hs : Sat V (d.params ψ).reverse ρp) (P : Nat → V → V → Prop)
    (step : ∀ c, c < d.N → ∀ t, t ∈ˢ d.idx ψ ρp c → ∀ x,
      x ∈ˢ app (d.Φ ψ ρp (sepTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp) P) c) t → P c t x) :
    ∀ c, c < d.N → ∀ t, t ∈ˢ d.idx ψ ρp c → ∀ x,
      x ∈ˢ app (lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp) c) t → P c t x :=
  lfpTuple_induction ((model.accessible hs).closed (model.maps ψ ρp hs))
    (model.accessible hs).mono (model.maps ψ ρp hs) P step

/-- Every carrier element is an injection of fitting stored constructor fields. -/
theorem cases (hs : Sat V (d.params ψ).reverse ρp) {c : Nat} (hc : c < d.N)
    {t x : V} (ht : t ∈ˢ d.idx ψ ρp c)
    (hx : x ∈ˢ app (lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp) c) t) :
    ∃ j fs, d.StoredFit ψ ρp t c j fs ∧ x = d.inj ψ c j fs := by
  have heq := lfpTuple_eq ((model.accessible hs).closed (model.maps ψ ρp hs))
    (model.accessible hs).mono (model.maps ψ ρp hs) hc
  rw [← heq] at hx
  obtain ⟨j, fs, hfit, hinj⟩ := (model.fibre ψ ρp hs _ (lfpTuple_mem _ _ _ _) c hc t ht x).mp hx
  exact ⟨j, fs, (model.carrier ψ ρp hs c hc t ht j fs).mp hfit, hinj⟩

/-- At a positive block sort, membership of a constructor injection recovers its own fitting fields. -/
theorem fields_of_injection (hs : Sat V (d.params ψ).reverse ρp) (hw : d.w ψ ≠ 0)
    {c j : Nat} (hc : c < d.N) (hj : j < (d.ctorsM c).length) {t : V} (ht : t ∈ˢ d.idx ψ ρp c)
    {fs : List V} (hlen : fs.length = ((d.Fss c ψ).getD j []).length)
    (hx : d.inj ψ c j fs ∈ˢ app (lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp) c) t) :
    d.StoredFit ψ ρp t c j fs := by
  obtain ⟨j', fs', hfit, heq⟩ := model.cases hs hc ht hx
  obtain ⟨rfl, rfl⟩ := model.mkInj ψ hw c hc j fs j' fs' hj hfit.1 hlen hfit.2.1.length_eq heq
  exact hfit

/-- A member of a proof-valued block's carrier is the proof point. -/
theorem proof_point (hs : Sat V (d.params ψ).reverse ρp) (hw : d.w ψ = 0)
    {c : Nat} (hc : c < d.N) {t x : V} (ht : t ∈ˢ d.idx ψ ρp c)
    (hx : x ∈ˢ app (lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp) c) t) : x = pt := by
  obtain ⟨j, fs, hfit, heq⟩ := model.cases hs hc ht hx
  exact heq.trans (model.mkZero ψ hw c j fs)

end BlockModelAtValuation

/-- A constructor decoding records its class, constructor, fitting fields and tagged major. -/
def BlockRecursorDec (d : BlockData V) (ψ : Name → Nat) (ρp : Nat → V)
    (u : V) (e : Nat × Nat × List V) : Prop :=
  e.1 < d.N ∧ ∃ t, t ∈ˢ d.idx ψ ρp e.1 ∧ d.StoredFit ψ ρp t e.1 e.2.1 e.2.2 ∧
    u = tagged e.1 t (d.inj ψ e.1 e.2.1 e.2.2)

/-- Every recursive call of a hole-fitting decoding is an occurrence of the same family tuple. -/
def BlockRecursorSupported (d : BlockData V) (ψ : Name → Nat) (ρp : Nat → V)
    (pred : (Nat × Nat × List V) → V) : Prop :=
  ∀ X, InTupleSpace (d.w ψ) d.N (d.idx ψ ρp) X → ∀ c, c < d.N →
    ∀ t, t ∈ˢ d.idx ψ ρp c → ∀ j fs, d.toLfp.HFits ψ ρp X t c j fs →
    ∀ u, u ∈ˢ pred (c, j, fs) → ∃ m i x, InTup d.N (d.idx ψ ρp) X (m, i, x) ∧ u = tagged m i x

/-- The graph induction principle follows from accessibility and support of recursive calls. -/
theorem blockRecursor_induction {cval : Name → (Name → Nat) → V} {names : List Name} {d : BlockData V}
    (model : BlockModelAtValuation cval names d) {ψ : Name → Nat} {ρp : Nat → V}
    (hs : Sat V (d.params ψ).reverse ρp) {pred : (Nat × Nat × List V) → V}
    (supported : BlockRecursorSupported d ψ ρp pred) (P : V → Prop)
    (step : ∀ u, u ∈ˢ unionSet d.N (d.idx ψ ρp) (lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp)) →
      (∃ e, BlockRecursorDec d ψ ρp u e ∧ ∀ z, z ∈ˢ pred e → P z) → P u) :
    ∀ u, u ∈ˢ unionSet d.N (d.idx ψ ρp) (lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp)) → P u := by
  have h := model.induction hs (fun c t x => P (tagged c t x)) (by
    intro c hc t ht x hx
    obtain ⟨j, fs, hfit, rfl⟩ := (model.fibre ψ ρp hs _ (sepTuple_mem _ _ _ _ _) c hc t ht x).mp hx
    have hlfp := (model.fitAcc ψ ρp hs).choose_spec.2.mono
      (sepTuple_mem _ _ _ _ _) (lfpTuple_mem _ _ _ _) (sepTuple_le _ _ _ _ _) hc hfit
    have hxlfp : d.inj ψ c j fs ∈ˢ app (lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp) c) t := by
      rw [← lfpTuple_eq ((model.accessible hs).closed (model.maps ψ ρp hs))
        (model.accessible hs).mono (model.maps ψ ρp hs) hc]
      exact (model.fibre ψ ρp hs _ (lfpTuple_mem _ _ _ _) c hc t ht _).mpr ⟨j, fs, hlfp, rfl⟩
    refine step _ (tagged_mem_unionSet hc ht hxlfp) ⟨(c, j, fs),
      ⟨hc, t, ht, (model.carrier ψ ρp hs c hc t ht j fs).mp hlfp, rfl⟩, ?_⟩
    intro z hz
    obtain ⟨m, i, y, hm, rfl⟩ := supported _ (sepTuple_mem _ _ _ _ _) c hc t ht j fs hfit z hz
    exact (mem_app_sepTuple_imp hm.2.1 hm.2.2).2)
  intro u hu
  obtain ⟨c, hc, t, ht, x, hx, rfl⟩ := mem_unionSet.mp hu
  exact h c hc t ht x hx

/-- Decodings at a positive block sort are unique by constructor injectivity. -/
theorem blockRecursorDec_unique {cval : Name → (Name → Nat) → V} {names : List Name} {d : BlockData V}
    (model : BlockModelAtValuation cval names d) {ψ : Name → Nat} {ρp : Nat → V}
    (hw : d.w ψ ≠ 0) {u : V} {e e' : Nat × Nat × List V}
    (he : BlockRecursorDec d ψ ρp u e) (he' : BlockRecursorDec d ψ ρp u e') : e = e' := by
  obtain ⟨c, j, fs⟩ := e
  obtain ⟨c', j', fs'⟩ := e'
  obtain ⟨hc, t, ht, hf, hu⟩ := he
  obtain ⟨hc', t', ht', hf', hu'⟩ := he'
  obtain ⟨rfl, rfl, hinj⟩ := tagged_inj (hu.symm.trans hu')
  obtain ⟨rfl, rfl⟩ := model.mkInj ψ hw c hc j fs j' fs' hf.1 hf'.1
    hf.2.1.length_eq hf'.2.1.length_eq hinj
  rfl

/-- **(SEM3) Large elimination from a proof-valued block fixes its constructor and fields at each index.** This is the semantic content of the installer's elimination-scope, large-elimination and K certificates. -/
def FieldsFixed (d : BlockData V) (ψ : Name → Nat) (ρp : Nat → V) (ℓ : Nat) : Prop :=
  Sat V (d.params ψ).reverse ρp → d.w ψ = 0 → ℓ ≠ 0 → ∀ u,
    u ∈ˢ unionSet d.N (d.idx ψ ρp) (lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp)) →
    ∀ e e', BlockRecursorDec d ψ ρp u e → BlockRecursorDec d ψ ρp u e' → e = e'

/-- The graph data and the semantic inputs of primitive recursion at one parameter frame. -/
structure BlockRecursorGraph (d : BlockData V) (ψ : Name → Nat) (ρp : Nat → V) (ℓ : Nat)
    (pred : (Nat × Nat × List V) → V) (ready : Prop) where
  /-- The elimination motive at a tagged major. -/
  bound : V → V
  /-- The residue at the fields and a graph of recursive-call values. -/
  step : (Nat × Nat × List V) → V → V
  /-- At fitting parameters, recursive calls are occurrences of every tuple at which their constructor hole-fits. -/
  supported : Sat V (d.params ψ).reverse ρp → BlockRecursorSupported d ψ ρp pred
  /-- The motive is a set of the eliminating universe on every carrier major. -/
  boundTyped : ready → Sat V (d.params ψ).reverse ρp → ∀ u,
    u ∈ˢ unionSet d.N (d.idx ψ ρp) (lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp)) →
    bound u ∈ˢ (univ ℓ : V)
  /-- The rule residue inhabits its motive when recursive calls carry graph values. -/
  stepTyped : ready → Sat V (d.params ψ).reverse ρp → ∀ u,
    u ∈ˢ unionSet d.N (d.idx ψ ρp) (lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp)) →
    ∀ e, BlockRecursorDec d ψ ρp u e → ∀ g,
    g ∈ˢ piSet (pred e) (fun z => app (gGraph ℓ
      (unionSet d.N (d.idx ψ ρp) (lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp)))
      (BlockRecursorDec d ψ ρp) pred bound step) z) → step e g ∈ˢ bound u
  /-- The checked large-elimination certificates fix a proof block's constructor fields. -/
  fieldsFixed : FieldsFixed d ψ ρp ℓ

namespace BlockRecursorGraph

variable {cval : Name → (Name → Nat) → V} {names : List Name} {d : BlockData V}
  (model : BlockModelAtValuation cval names d) {ψ : Name → Nat} {ρp : Nat → V} {ℓ : Nat}
  {pred : (Nat × Nat × List V) → V} {ready : Prop} (G : BlockRecursorGraph d ψ ρp ℓ pred ready)

/-- The graph recursion kit, with induction derived from the accessible least fixed point. -/
noncomputable def kit (hs : Sat V (d.params ψ).reverse ρp) (hr : ready) :
    GraphRecKit ℓ (unionSet d.N (d.idx ψ ρp)
      (lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp))) (Nat × Nat × List V) where
  Dec := BlockRecursorDec d ψ ρp
  pred := pred
  B := G.bound
  st := G.step
  hpred := by
    intro u hu e he z hz
    obtain ⟨hc, t, ht, hf, -⟩ := he
    have hhole := (model.carrier ψ ρp hs e.1 hc t ht e.2.1 e.2.2).mpr hf
    obtain ⟨m, i, x, hm, rfl⟩ := G.supported hs _ (lfpTuple_mem _ _ _ _) e.1 hc t ht e.2.1 e.2.2 hhole z hz
    exact tagged_mem_unionSet hm.1 hm.2.1 hm.2.2
  hB := G.boundTyped hr hs
  hst := G.stepTyped hr hs
  huniq := by
    intro u hu e e' he he'
    by_cases hℓ : ℓ = 0
    · exact Or.inr fun x y hx hy =>
        (eq_pt_of_mem_univZero (by simpa [hℓ, univ_zero] using G.boundTyped hr hs u hu) hx).trans
          (eq_pt_of_mem_univZero (by simpa [hℓ, univ_zero] using G.boundTyped hr hs u hu) hy).symm
    · by_cases hw : d.w ψ = 0
      · exact Or.inl (G.fieldsFixed hs hw hℓ u hu e e' he he')
      · exact Or.inl (blockRecursorDec_unique model hw he he')
  ind := blockRecursor_induction model hs (G.supported hs)

end BlockRecursorGraph

end Kernel.Proof.ModelConstruction
