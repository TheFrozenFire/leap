import Proof.Nbe.TypeObsRecorded

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Origins below a depth

A recorded origin is recorded at a depth `K` bounding the levels its cells,
codes and descriptor reach. Every origin has one: depths are monotone
(`OriginT.mono`) and finitely many codes and certificates are below some
level (`CVal.exists_below`, `ViewCert.exists_levelsBelow`), so a produced
origin is recorded at the maximum of its parts' depths
(`OriginT.produced_exists`). A valuation changed only at levels from `K` up
keeps every selected view of a certificate and code below `K`
(`ViewDen.agree`), hence keeps an origin recorded at depth `K` satisfied
(`OriginSat.agree`): binding a fresh variable at a level from `K` up leaves
the cells' evidence in place. A recorded inference under a binder moves to
any higher binder level at the same node (`DerivesT.alpha`), so a binder's
body is inferred at a level above the cells' depth. -/

universe v

variable {V : Type v} [SetTheory V] {W : World} {tr : Trace}

theorem ViewCert.LevelsBelow.mono {K K' : Nat} (hK : K ≤ K') : ∀ {κ : ViewCert}, κ.LevelsBelow K → κ.LevelsBelow K'
  | .atom, _ => trivial
  | .pi .., ⟨hk, hD, hA, hβ, hdc, hbc⟩ =>
    ⟨Nat.lt_of_lt_of_le hk hK, hD.mono hK, hA.mono hK, hβ.mono hK, hdc.mono hK, hbc.mono hK⟩
  | .inst .., ⟨hP, ha, hcP⟩ => ⟨hP.mono hK, ha.mono hK, hcP.mono hK⟩

/-- Every certificate's codes and binder levels are below some level. -/
theorem ViewCert.exists_levelsBelow : ∀ κ : ViewCert, ∃ K, κ.LevelsBelow K
  | .atom => ⟨0, trivial⟩
  | .pi D k A β dc bc => by
    obtain ⟨K₁, h₁⟩ := CVal.exists_below D
    obtain ⟨K₂, h₂⟩ := CVal.exists_below A
    obtain ⟨K₃, h₃⟩ := CVal.exists_below β
    obtain ⟨K₄, h₄⟩ := ViewCert.exists_levelsBelow dc
    obtain ⟨K₅, h₅⟩ := ViewCert.exists_levelsBelow bc
    refine ⟨max (k + 1) (max K₁ (max K₂ (max K₃ (max K₄ K₅)))), by omega, h₁.mono (by omega),
      h₂.mono (by omega), h₃.mono (by omega), h₄.mono (by omega), h₅.mono (by omega)⟩
  | .inst P cP a => by
    obtain ⟨K₁, h₁⟩ := CVal.exists_below P
    obtain ⟨K₂, h₂⟩ := CVal.exists_below a
    obtain ⟨K₃, h₃⟩ := ViewCert.exists_levelsBelow cP
    exact ⟨max K₁ (max K₂ K₃), h₁.mono (by omega), h₂.mono (by omega), h₃.mono (by omega)⟩

/-- **Depths are monotone**: an origin recorded at depth `K` is recorded at
every greater depth. -/
theorem OriginT.mono {Δ K K' o a S} (hK : K ≤ K') (h : OriginT W tr Δ K o a S) : OriginT W tr Δ K' o a S := by
  induction h with
  | binder hk hD hc => exact .binder (Nat.lt_of_lt_of_le hk hK) hD hc
  | produced Sc hi he hκ hta hκK hc hb _ hS ih =>
    exact .produced Sc hi he hκ (hta.mono hK) (hκK.mono hK) hc (fun j c hj hj' => (hb j c hj hj').mono hK)
      (fun j c hj hj' => ih j c hj hj') hS
  | compared _ hn ih => exact .compared ih hn

theorem EnvOriginT.mono {Δ K K' m σ Γ S} (hK : K ≤ K') (h : EnvOriginT W tr Δ K m σ Γ S) :
    EnvOriginT W tr Δ K' m σ Γ S := by
  obtain ⟨Sc, hc, hS⟩ := h
  exact ⟨Sc, fun i c hi hci => ⟨(hc i c hi hci).1, (hc i c hi hci).2.mono hK⟩, hS⟩

/-- **A produced value has a recorded origin at some depth**: above its
cells' origins' depth, its cells, its checked type and its descriptor. -/
theorem OriginT.produced_exists {Δ K₀ σ₀ t ta κ Γ₀ a ni ne Sκ S₀} (Sc : Nat → Finset Nat)
    (hi : DerivesT W tr Δ (.infer .full σ₀ t ta) ni) (he : DerivesT W tr Δ (.eval σ₀ t a) ne)
    (hκ : TypeObsT W tr Δ ta κ Sκ) (hc : ∀ j c, Mentions W t j → σ₀.cell j = some c → ValComplete W c)
    (ho : ∀ j c, Mentions W t j → σ₀.cell j = some c → OriginT W tr Δ K₀ (Γ₀ j) c (Sc j))
    (hS : ∀ j, Mentions W t j → Sc j ⊆ S₀) :
    ∃ K, K₀ ≤ K ∧ OriginT W tr Δ K (.produced σ₀ t ta κ Γ₀) a (insert ni (insert ne (Sκ ∪ S₀))) := by
  obtain ⟨K₁, h₁⟩ := CEnv.exists_below σ₀
  obtain ⟨K₂, h₂⟩ := CVal.exists_below ta
  obtain ⟨K₃, h₃⟩ := ViewCert.exists_levelsBelow κ
  refine ⟨max K₀ (max K₁ (max K₂ K₃)), by omega, .produced Sc hi he hκ (h₂.mono (by omega))
    (h₃.mono (by omega)) hc (fun j c _ hj => (h₁.cell hj).mono (by omega))
    (fun j c hj hj' => (ho j c hj hj').mono (by omega)) hS⟩

/-- **Selected views are local to the levels below `K`**: a certificate and
code below `K` select the same views under valuations agreeing on the rigid
variables below `K`. -/
theorem ViewDen.agree {R : Reading V} {Δ : Ctx} (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0) {K : Nat}
    {κ θ c T} (h : ViewDen W R Δ κ θ c T) :
    κ.LevelsBelow K → c.Below K → ∀ r : Nat → CVal → V, (∀ l ty, l < K → θ.rigid l ty = r l ty) →
      ViewDen W R Δ κ { θ with rigid := r } c T := by
  induction h with
  | @atom θ c X hX =>
    intro _ hc r hr
    exact .atom (Sem.agree (f := .val Δ θ c X) hX hfr r fun l ty ho => hr l ty (ho.level_lt hc))
  | @pi θ P D k A β dc bc DV BV hD hB ihD ihB =>
    intro hκ hP r hr
    obtain ⟨hk, hDK, hAK, hβK, hdc, hbc⟩ := hκ
    refine .pi (ihD hdc hDK r hr) fun x hx => ?_
    exact ihB x hx hbc hβK (({ θ with rigid := r } : Valuation V).bind k A x).rigid fun l ty hl => by
      simp only [Valuation.bind]
      split_ifs
      · rfl
      · exact hr l ty hl
  | @instView θ P cP a τ code D x B hP ha hx ihP =>
    intro hκ _ r hr
    obtain ⟨hPK, haK, hcP⟩ := hκ
    exact .instView (ihP hcP hPK r hr) (Sem.agree (f := .val Δ θ a x) ha hfr r
      fun l ty ho => hr l ty (ho.level_lt haK)) hx
  | @instClosure θ d σ b a τ ρ D x Y hcells hD ha hx hY =>
    intro hκ _ r hr
    obtain ⟨hPK, haK, -⟩ := hκ
    refine .instClosure (fun i c hi hc => ?_) hD (Sem.agree (f := .val Δ θ a x) ha hfr r
      fun l ty ho => hr l ty (ho.level_lt haK)) hx hY
    exact Sem.agree (f := .val Δ θ c (ρ i)) (hcells i c hi hc) hfr r
      fun l ty ho => hr l ty (ho.level_lt ((show CEnv.Below K σ from hPK).cell hc))

/-- **An origin recorded at depth `K` is satisfied alike** under valuations
agreeing on the rigid variables below `K`. -/
theorem OriginSat.agree {R : Reading V} {Δ : Ctx} (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    {K : Nat} {θ : Valuation V} (r : Nat → CVal → V) (hr : ∀ l ty, l < K → θ.rigid l ty = r l ty)
    {o c S} (ho : OriginT W tr Δ K o c S) {x : V} (h : OriginSat W R Δ θ o c x) :
    OriginSat W R Δ { θ with rigid := r } o c x := by
  have hr' : ∀ l ty, l < K → r l ty = ({ θ with rigid := r } : Valuation V).rigid l ty := fun _ _ _ => rfl
  induction ho generalizing x with
  | @binder k D hk hD _ =>
    obtain ⟨-, X, hX, hty, hx⟩ := h
    exact ⟨rfl, X, Sem.agree (f := .val Δ θ D X) hX hfr r fun l ty ho => hr l ty
      (Nat.lt_trans (ho.level_lt hD) hk), hty, hx⟩
  | @produced σ₀ t ta κ Γ₀ a ni ne Sκ S₀ Sc _ _ _ hta hκK _ hb _ _ _ =>
    obtain ⟨⟨T, hT⟩, hmem, ρ₀, hcells, hden⟩ := h
    refine ⟨⟨T, hT.agree hfr hκK hta r hr⟩, fun T' hT' => hmem T' ?_, ρ₀, fun j c hj hc => ?_, hden⟩
    · have := hT'.agree (K := K) hfr hκK hta θ.rigid fun l ty hl => (hr l ty hl).symm
      exact this
    · exact Sem.agree (f := .val Δ θ c (ρ₀ j)) (hcells j c hj hc) hfr r
        fun l ty ho => hr l ty (ho.level_lt (hb j c hj hc))
  | compared _ _ ih => exact ih h

/-- **Alpha-invariance of recorded inferences**: an inference under a binder
whose rigid variable has level `k`, above its captures, domain and local
types, is recorded at the same node as the inference at any higher level
`k'`, with the result shifted. -/
theorem DerivesT.alpha {Δ : Ctx} {g : Grade} {σ : CEnv} {b : Std.U32} {d β : CVal} {k k' n : Nat}
    (h : DerivesT W tr Δ (.infer g (σ.push (.rigidVar k d)) b β) n) (hk : k ≤ k')
    (hσ : σ.Below k) (hd : d.Below k) (hl : ∀ i l, Δ.locals i = some l → l.ty.Below k) :
    DerivesT W tr Δ (.infer g (σ.push (.rigidVar k' d)) b (β.rename (shiftUp k k'))) n := by
  have hr := h.rename (shiftUp_strictMono (k := k) (k' := k'))
  have hσ' : σ.rename (shiftUp k k') = σ := CEnv.shift_eq_self hσ
  have hd' : d.rename (shiftUp k k') = d := CVal.shift_eq_self hd
  have hΔ : Δ.rename (shiftUp k k') = Δ :=
    Ctx.rename_eq_self fun j hj i l hil => (hl i l hil).fresh (shiftUp_moved hj)
  simpa only [Form.rename, CEnv.push_rename, CVal.rename_rigidVar, hσ', hd', hΔ, shiftUp_self hk] using hr

end Kernel.Proof.Nbe
