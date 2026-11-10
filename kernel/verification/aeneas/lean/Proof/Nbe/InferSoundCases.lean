import Proof.Nbe.FragmentClosed
import Proof.Nbe.Contracts

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Full inference at instances of the support order, rule by rule

Each case proves `InferSoundT`'s conclusion for one inference rule, from the
claims strictly below the instance its consumer supplies.
- **a sort** (`InferSoundT.sort_case`): the inferred type is the next
  universe, which is not a λ type, so its descriptor is the atom; a sort
  term denotes its universe, a member of the next one;
- **a bound variable bound by a binder** (`InferSoundT.bound_binder_case`): the
  cell is the binder's rigid variable, whose recorded value type is its
  domain, not a λ type; its value lies in the domain's designated meaning,
  a type, which is every denotation of the complete domain;
- **a free variable** (`InferSoundT.free_case`): the local's recorded value
  type is its type, complete and not a λ type as executed frame construction
  gives (`LocalOpeningCallback.frame_localTypes_complete`), and the frame
  places the local's value in that type's designated meaning. -/

universe v

variable {V : Type v} [SetTheory V] {W : World} {tr : Trace}

/-- A sort's inference, possibly in another checking scope, returns the next
universe of its level under the captures. -/
theorem DerivesT.inferSort_inv {Δ g σ e j τ n} (hn : W.node e = some (.Sort j))
    (h : DerivesT W tr Δ (.infer g σ e τ) n) :
    ∃ u, W.level j = some u ∧ τ = .sort (u.under σ).succ := by
  cases h with
  | inferSort hn' hl _ hτ _ => rw [hn] at hn'; cases hn'; exact ⟨_, hl, hτ⟩
  | ioOfFull h' _ =>
    cases h' with
    | inferSort hn' hl _ hτ _ => rw [hn] at hn'; cases hn'; exact ⟨_, hl, hτ⟩
    | _ => simp_all
  | _ => simp_all

/-- **`InferSoundT` at a sort.** -/
theorem InferSoundT.sort_case {R : Reading V} {Δ : Ctx} {θ : Valuation V} {history σ e τ ρ n j}
    (hSW : SemWorld history W R) (hn : W.node e = some (.Sort j))
    (hd : DerivesT W tr Δ (.infer .full σ e τ) n) :
    ∃ κ Sκ, TypeObsT W tr Δ τ κ Sκ ∧ tr.supp Sκ ⊆ tr.supp {n} ∧ (∃ T, ViewDen W R Δ κ θ τ T) ∧
      ∀ y, TermDen R (σ.subst θ.φ) (θ.free Δ) ρ e y →
        TermWD R (σ.subst θ.φ) (θ.free Δ) ρ e ∧ ∀ T, ViewDen W R Δ κ θ τ T → IOMem T y := by
  obtain ⟨u, hl, rfl⟩ := hd.inferSort_inv hn
  refine ⟨.atom, ∅, .atom (by simp [CVal.IsLamType]), by simp [Trace.supp], ⟨_, .atom .sort⟩,
    fun y hy => ⟨?_, fun T hT => ?_⟩⟩
  · obtain ⟨E, hE, -⟩ := hy
    refine ⟨E, hE, ?_⟩
    rw [hSW.reads.nodes] at hn
    cases hE <;> simp_all
    exact .sort
  · cases hT with
    | atom hx =>
      rw [ValDenotes.sort_inv hx, hy.sort_inv hSW.reads hn hl]
      exact ⟨IsTy_univ _, univ_mem_univ _⟩

/-- **A matched frame's local types are complete and not λ types** when its
annotations are closed: each is the evaluation of its annotation under the
empty environment, in a complete frame of a complete world
(`DerivesS.complete`). Executed frame construction supplies the closed
annotations (`LocalOpeningCallback.frame_localTypes_complete`). -/
theorem FrameMatches.localTypes_complete {names Δ en} (hm : FrameMatches W names Δ en)
    (hW : WorldComplete W) (hΔc : FrameComplete W Δ)
    (hcl : ∀ (i : Nat) t v, en.locals.val[i]? = some (t, v) → TermClosed W t) :
    ∀ i l, Δ.locals i = some l → ValComplete W l.ty := by
  intro i l hl
  obtain ⟨_, term, hloc, -, -, -, -, heval⟩ := hm.locals i l hl
  obtain ⟨_, hs⟩ := Derives.sized heval
  exact hs.complete hW hΔc ⟨fun j hj => absurd hj (hcl i term l.value hloc j),
    fun j _ hj _ => absurd hj (hcl i term l.value hloc j)⟩

/-- A local's value type, through tag variants, is its type. -/
theorem vtype_loc_inv {Δ g id i ty v τ} (h : VTypeD W Δ g (.neutral (.loc id i ty v) []) τ) : τ = ty := by
  have hh := VTypeD.headNil_inv (fun _ hh => hh.loc_inv) h
  cases hh; rfl

/-- A free variable's full inference types its local by the local's type. -/
theorem DerivesT.inferFree_full_inv {Δ σ e j τ n} (hn : W.node e = some (.Free j))
    (h : DerivesT W tr Δ (.infer .full σ e τ) n) : ∃ l, Δ.locals j.val = some l ∧ τ = l.ty := by
  cases h with
  | inferFree hn' hl hv _ =>
    rw [hn] at hn'; cases hn'
    have hv' := hv.derives
    simp only [LocalCode.code] at hv'
    exact ⟨_, hl, vtype_loc_inv hv'⟩
  | _ => simp_all

/-- Every denotation of a complete code that is not a λ type is a designated
meaning containing `x` that is a type, and the code has one. -/
theorem atom_iomem {R : Reading V} {Δ θ c X x} (hR : ReadingMatches W R) (hc : ValComplete W c)
    (hX : ValDenotes W R Δ θ c X) (hty : IsTy X) (hx : x ∈ˢ X) :
    (∃ T, ViewDen W R Δ .atom θ c T) ∧ ∀ T, ViewDen W R Δ .atom θ c T → IOMem T x := by
  refine ⟨⟨_, .atom hX⟩, fun T hT => ?_⟩
  cases hT with
  | atom hY =>
    obtain rfl := ValComplete.determinate hR hc.1 hc.2 X _ hX hY
    exact ⟨hty, hx⟩

/-- **`InferSoundT` at a bound variable bound by a binder.** -/
theorem InferSoundT.bound_binder_case {R : Reading V} {Δ : Ctx} {θ : Valuation V}
    {history K σ e τ ρ n i k D S}
    (hSW : SemWorld history W R) (hn : W.node e = some (.Bound i))
    (hd : DerivesT W tr Δ (.infer .full σ e τ) n) (hc : σ.cell i.val = some (.rigidVar k D))
    (ho : OriginT W tr Δ K (.binder k D) (.rigidVar k D) S)
    (hsat : OriginSat W R Δ θ (.binder k D) (.rigidVar k D) (ρ i.val)) :
    ∃ κ Sκ, TypeObsT W tr Δ τ κ Sκ ∧ tr.supp Sκ ⊆ tr.supp {n} ∧ (∃ T, ViewDen W R Δ κ θ τ T) ∧
      ∀ y, TermDen R (σ.subst θ.φ) (θ.free Δ) ρ e y →
        TermWD R (σ.subst θ.φ) (θ.free Δ) ρ e ∧ ∀ T, ViewDen W R Δ κ θ τ T → IOMem T y := by
  obtain ⟨_, hs⟩ := hd.derives.sized
  rw [infer_rigid_full hn hc hs]
  have hD : ValComplete W D := by cases ho with | binder _ _ h => exact h
  obtain ⟨-, X, hX, hty, hx⟩ := hsat
  obtain ⟨hex, hmem⟩ := atom_iomem hSW.reads hD hX hty hx
  refine ⟨.atom, ∅, .atom hD.2, by simp [Trace.supp], hex, fun y hy => ⟨?_, fun T hT => ?_⟩⟩
  · obtain ⟨E, hE, -⟩ := hy
    refine ⟨E, hE, ?_⟩
    rw [hSW.reads.nodes] at hn
    cases hE <;> simp_all
    exact .bvar
  · rw [hy.bound_inv hSW.reads hn]
    exact hmem T hT

/-- **`InferSoundT` at a free variable**, in a frame whose local types are
complete and not λ types. -/
theorem InferSoundT.free_case {R : Reading V} {Δ : Ctx} {θ : Valuation V} {history σ e τ ρ n j}
    (hSW : SemWorld history W R) (hFS : FrameSat W R Δ θ)
    (hΔl : ∀ i l, Δ.locals i = some l → ValComplete W l.ty) (hn : W.node e = some (.Free j))
    (hd : DerivesT W tr Δ (.infer .full σ e τ) n) :
    ∃ κ Sκ, TypeObsT W tr Δ τ κ Sκ ∧ tr.supp Sκ ⊆ tr.supp {n} ∧ (∃ T, ViewDen W R Δ κ θ τ T) ∧
      ∀ y, TermDen R (σ.subst θ.φ) (θ.free Δ) ρ e y →
        TermWD R (σ.subst θ.φ) (θ.free Δ) ρ e ∧ ∀ T, ViewDen W R Δ κ θ τ T → IOMem T y := by
  obtain ⟨l, hl, rfl⟩ := hd.inferFree_full_inv hn
  obtain ⟨-, -, -, ⟨X, hX, hty, hx⟩, -⟩ := hFS j.val l hl
  obtain ⟨hex, hmem⟩ := atom_iomem hSW.reads (hΔl _ _ hl) hX hty hx
  refine ⟨.atom, ∅, .atom (hΔl _ _ hl).2, by simp [Trace.supp], hex, fun y hy => ⟨?_, fun T hT => ?_⟩⟩
  · obtain ⟨E, hE, -⟩ := hy
    refine ⟨E, hE, ?_⟩
    rw [hSW.reads.nodes] at hn
    cases hE <;> simp_all
    exact .fvar
  · rw [hy.free_inv hSW.reads hn]
    have hfree : θ.free Δ j.val = θ.loc l.id := by simp [Valuation.free, hl]
    rw [hfree]
    exact hmem T hT

end Kernel.Proof.Nbe
