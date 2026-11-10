import Proof.Nbe.FragmentClosed

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Recorded results have recorded descriptors

Every recorded full inference under complete captures, and every recorded
full value type of a complete code, in a complete frame of a complete world,
has a source descriptor (`TypeObsT`) recorded below its node
(`DerivesT.typeObs`). A result that is not a λ type has the atom. A λ type is
produced only by a λ's or closure's check, whose body's full inference gives
the source template (`lamFull`, `vLamFull`); by an application whose
function's type is a λ type, which weak-head reduction leaves in place, so
the recorded instantiation of the function type's descriptor describes it;
and through a `let` body, a captured cell's value type or a tag variant,
which pass a descriptor on. Constant, head, spine, projection and string
types are complete codes that are not λ types (`DerivesS.complete`). -/

variable {W : World} {tr : Trace}

/-- A local's value type, through tag variants, is its type. -/
theorem vtype_loc_inv {Δ g id i ty v τ} (h : VTypeD W Δ g (.neutral (.loc id i ty v) []) τ) : τ = ty := by
  have hh := VTypeD.headNil_inv (fun _ hh => hh.loc_inv) h
  cases hh; rfl

/-- Weak-head reduction leaves a λ type in place: no step starts from one. -/
theorem Derives.whnf_lamType_eq {Δ d σ b r} (h : Derives W Δ (.whnf (.lamType d σ b) r)) :
    r = .lamType d σ b := by
  generalize hf : Form.whnf (.lamType d σ b) r = f at h
  cases h with
  | whnfRefl => cases hf; rfl
  | whnfStep hs _ =>
    cases hf
    generalize hg : Form.step (.lamType d σ b) _ = g at hs
    cases hs <;> cases hg
  | _ => cases hf

/-- The atom describes a recorded result that is not a λ type. -/
theorem typeObs_atom {Δ τ n} (hl : ¬ τ.IsLamType) :
    ∃ κ S, TypeObsT W tr Δ τ κ S ∧ tr.supp S ⊆ tr.supp {n} :=
  ⟨.atom, ∅, .atom hl, by simp [Trace.supp]⟩

set_option maxHeartbeats 1000000 in
/-- **Recorded full inferences and full value types have recorded
descriptors below their nodes.** -/
theorem DerivesT.typeObs (hW : WorldComplete W) : ∀ n,
    (∀ Δ σ e τ, DerivesT W tr Δ (.infer .full σ e τ) n → FrameComplete W Δ →
      EnvComplete W (Mentions W e) σ → ∃ κ S, TypeObsT W tr Δ τ κ S ∧ tr.supp S ⊆ tr.supp {n}) ∧
    (∀ Δ a τ, DerivesT W tr Δ (.vtype .full a τ) n → FrameComplete W Δ → CVal.Complete W a →
      ∃ κ S, TypeObsT W tr Δ τ κ S ∧ tr.supp S ⊆ tr.supp {n}) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have below : ∀ {m S}, m ∈ tr.deps n → tr.supp S ⊆ tr.supp {m} → tr.supp S ⊆ tr.supp {n} :=
    fun hm hS => hS.trans (Trace.supp_dep hm)
  have dep : ∀ {m}, m ∈ tr.deps n → m < n := fun hm => tr.deps_lt _ _ hm
  refine ⟨fun Δ σ e τ hd hΔ henv => ?_, fun Δ a τ hd hΔ ha => ?_⟩
  · by_cases hl : τ.IsLamType
    swap
    · exact typeObs_atom hl
    cases hd with
    | @inferBound _ _ _ _ i c _ nd1 _ hn hc hv hdeps =>
      have hm : nd1 ∈ tr.deps n := by simp [hdeps]
      obtain ⟨κ, S, hobs, hS⟩ := (ih nd1 (dep hm)).2 _ _ _ hv hΔ (henv.2 _ _ (.bound hn) hc).1
      exact ⟨κ, S, hobs, below hm hS⟩
    | inferFree hn hloc hv _ =>
      have hv' := hv.derives
      simp only [LocalCode.code] at hv'
      exact absurd (vtype_loc_inv hv' ▸ hl) (hΔ _ _ hloc).1.2
    | inferSort _ _ _ hτ _ => subst hτ; exact absurd hl (by simp [CVal.IsLamType])
    | inferConst _ _ hh _ =>
      obtain ⟨_, hs⟩ := hh.derives.sized
      exact absurd hl (hs.complete hW hΔ (.const (by simp) (by simp))).2
    | inferNat _ _ hnm _ => exact absurd hl (ValComplete.named hnm).2
    | inferStr _ hst _ =>
      obtain ⟨_, hs⟩ := hst.derives.sized
      exact absurd hl (hs.complete hW hΔ).2
    | @appFullUses _ _ _ f a T P _ _ _ A _ nd1 nd2 _ _ _ _ nd7 nd8 _ hn hf hw _ _ _ _ _ _ he hi hdeps =>
      have hm1 : nd1 ∈ tr.deps n := by simp [hdeps]
      have hm8 : nd8 ∈ tr.deps n := by simp [hdeps]
      obtain ⟨_, sf⟩ := hf.derives.sized
      obtain ⟨_, sw⟩ := hw.derives.sized
      obtain ⟨_, se⟩ := he.derives.sized
      obtain ⟨_, si⟩ := hi.derives.sized
      have hfe : EnvComplete W (Mentions W f) σ := henv.mono fun _ h => .appF hn h
      have hT := sf.complete hW hΔ hfe
      have hP := sw.complete hW hΔ hT
      have hA := se.complete hW hΔ (henv.mono fun _ h => .appA hn h)
      by_cases hPl : P.IsLamType
      · have hTl : T.IsLamType := by
          by_contra hTn; exact (hP.2 hTn) hPl
        obtain ⟨d', σ₂, b', rfl⟩ : ∃ d σ₁ b, T = .lamType d σ₁ b := by
          cases T <;> simp_all [CVal.IsLamType]
        have hTP := Derives.whnf_lamType_eq hw.derives
        obtain ⟨κ, S, hobs, hS⟩ := (ih nd1 (dep hm1)).1 _ _ _ _ hf hΔ hfe
        rw [← hTP] at hobs
        refine ⟨_, _, .inst hl hPl hobs hA.2 hi, ?_⟩
        rw [Trace.supp_insert']
        exact Finset.union_subset (Trace.supp_dep hm8) (below hm1 hS)
      · exact absurd hl ((si.complete hW hΔ hP.1 hA).2 hPl)
    | @appFullAvoids _ _ _ f a T P _ _ _ _ nd1 nd2 _ _ _ _ nd7 _ hn hf hw _ _ _ _ _ _ hi hdeps =>
      have hm1 : nd1 ∈ tr.deps n := by simp [hdeps]
      have hm7 : nd7 ∈ tr.deps n := by simp [hdeps]
      obtain ⟨_, sf⟩ := hf.derives.sized
      obtain ⟨_, sw⟩ := hw.derives.sized
      obtain ⟨_, si⟩ := hi.derives.sized
      have hfe : EnvComplete W (Mentions W f) σ := henv.mono fun _ h => .appF hn h
      have hT := sf.complete hW hΔ hfe
      have hP := sw.complete hW hΔ hT
      have hU : ValComplete W .unused := ⟨.unused, fun h => h⟩
      by_cases hPl : P.IsLamType
      · have hTl : T.IsLamType := by
          by_contra hTn; exact (hP.2 hTn) hPl
        obtain ⟨d', σ₂, b', rfl⟩ : ∃ d σ₁ b, T = .lamType d σ₁ b := by
          cases T <;> simp_all [CVal.IsLamType]
        have hTP := Derives.whnf_lamType_eq hw.derives
        obtain ⟨κ, S, hobs, hS⟩ := (ih nd1 (dep hm1)).1 _ _ _ _ hf hΔ hfe
        rw [← hTP] at hobs
        refine ⟨_, _, .inst hl hPl hobs hU.2 hi, ?_⟩
        rw [Trace.supp_insert']
        exact Finset.union_subset (Trace.supp_dep hm7) (below hm1 hS)
      · exact absurd hl ((si.complete hW hΔ hP.1 hU).2 hPl)
    | @lamFull _ _ σ' _ dom body _ _ d k bt _ _ nd3 nd4 _ hn _ _ hev hσk hdk hb hag hdeps =>
      have hm4 : nd4 ∈ tr.deps n := by simp [hdeps]
      obtain ⟨_, sev⟩ := hev.derives.sized
      have hd : ValComplete W d := sev.complete hW hΔ (henv.mono fun _ h => .lamD hn h)
      have hbe : EnvComplete W (Mentions W body) (σ.push (.rigidVar k d)) :=
        EnvComplete.push (henv.mono fun _ h => .lamB hn h)
          ⟨.rigid hd.1 hd.2 (by simp) (by simp), by simp [CVal.rigidVar, CVal.IsLamType]⟩
      obtain ⟨B, SB, hB, hSB⟩ := (ih nd4 (dep hm4)).1 _ _ _ _ hb hΔ hbe
      refine ⟨_, _, .lam hd.2 hσk hdk (fun i hi => hag.2 i (.lamB hn hi)) hb hB, ?_⟩
      rw [Trace.supp_insert']
      exact Finset.union_subset (Trace.supp_dep hm4) (below hm4 hSB)
    | inferPi => exact absurd hl (by simp [CVal.IsLamType])
    | @letFull _ _ _ t v b _ _ _ _ _ x _ _ _ _ _ _ _ nd7 nd8 _ hn _ _ _ _ _ _ hx hb hdeps =>
      have hm8 : nd8 ∈ tr.deps n := by simp [hdeps]
      obtain ⟨_, sx⟩ := hx.derives.sized
      have hxc : ValComplete W x := sx.complete hW hΔ (henv.mono fun _ h => .letV hn h)
      obtain ⟨κ, S, hobs, hS⟩ := (ih nd8 (dep hm8)).1 _ _ _ _ hb hΔ
        (EnvComplete.push (henv.mono fun _ h => .letB hn h) hxc)
      exact ⟨κ, S, hobs, below hm8 hS⟩
    | inferProj hn hs hev hpt _ =>
      obtain ⟨_, ss⟩ := hs.derives.sized
      obtain ⟨_, sev⟩ := hev.derives.sized
      obtain ⟨_, spt⟩ := hpt.derives.sized
      have henvs : EnvComplete W (Mentions W _) σ := henv.mono fun _ h => .proj hn h
      exact absurd hl (spt.complete hW hΔ (sev.complete hW hΔ henvs) (ss.complete hW hΔ henvs)).2
  · by_cases hl : τ.IsLamType
    swap
    · exact typeObs_atom hl
    cases hd with
    | vSortFull => exact absurd hl (by simp [CVal.IsLamType])
    | vNat _ hnm _ => exact absurd hl (ValComplete.named hnm).2
    | vStr hst _ =>
      obtain ⟨_, hs⟩ := hst.derives.sized
      exact absurd hl (hs.complete hW hΔ).2
    | @vLamFull _ d σ b _ _ D k bt _ _ nd3 nd4 _ _ _ hdom hσk hDk hb hdeps =>
      have hm4 : nd4 ∈ tr.deps n := by simp [hdeps]
      obtain ⟨_, sdom⟩ := hdom.derives.sized
      have hD : ValComplete W D := sdom.complete hW hΔ ha
      have hbe : EnvComplete W (Mentions W b) (σ.push (.rigidVar k D)) :=
        EnvComplete.push (ha.lam_env.mono fun _ h => Or.inr h)
          ⟨.rigid hD.1 hD.2 (by simp) (by simp), by simp [CVal.rigidVar, CVal.IsLamType]⟩
      obtain ⟨B, SB, hB, hSB⟩ := (ih nd4 (dep hm4)).1 _ _ _ _ hb hΔ hbe
      refine ⟨_, _, .lam hD.2 hσk hDk (fun _ _ => rfl) hb hB, ?_⟩
      rw [Trace.supp_insert']
      exact Finset.union_subset (Trace.supp_dep hm4) (below hm4 hSB)
    | vPiFull => exact absurd hl (by simp [CVal.IsLamType])
    | vLamTypeFull => exact absurd hl (by simp [CVal.IsLamType])
    | vNeutral hh hsp _ =>
      obtain ⟨hh0, hes⟩ := ha.neutral_inv
      obtain ⟨_, sh⟩ := hh.derives.sized
      obtain ⟨_, ssp⟩ := hsp.derives.sized
      exact absurd hl (ssp.complete hW hΔ hh0.val_neutral (sh.complete hW hΔ hh0) hes).2
    | @vtypeVariant _ _ _ c' _ nd1 _ hv hd' hdeps =>
      have hm1 : nd1 ∈ tr.deps n := by simp [hdeps]
      obtain ⟨κ, S, hobs, hS⟩ := (ih nd1 (dep hm1)).2 _ _ _ hd' hΔ (ha.tagVariant hv)
      exact ⟨κ, S, hobs, below hm1 hS⟩

/-- What a full inference reads: every cell its term mentions. -/
def Form.ReadsCells (W : World) : Form → Prop
  | .infer .full σ e _ => ∀ i, Mentions W e i → (σ.cell i).isSome
  | _ => True

/-- **A full inference reads every mentioned cell**: it infers every subterm,
looking up each bound variable, under binders in the extended environment. -/
theorem Derives.readsCells {Δ f} (h : Derives W Δ f) : f.ReadsCells W := by
  induction h with
  | @inferBound _ g _ _ _ _ _ hn hc _ _ =>
    cases g
    · intro i hi
      cases hi <;> simp_all
    · trivial
  | @inferFree _ g _ _ _ _ _ hn _ _ _ =>
    cases g
    · intro i hi; cases hi <;> simp_all
    · trivial
  | @inferSort _ g _ _ _ _ _ hn _ _ _ =>
    cases g
    · intro i hi; cases hi <;> simp_all
    · trivial
  | @inferConst _ g _ _ _ _ _ _ _ hn _ _ _ =>
    cases g
    · intro i hi; cases hi <;> simp_all
    · trivial
  | @inferNat _ g _ _ _ _ _ hn _ _ =>
    cases g
    · intro i hi; cases hi <;> simp_all
    · trivial
  | @inferStr _ g _ _ _ _ hn _ _ =>
    cases g
    · intro i hi; cases hi <;> simp_all
    · trivial
  | appFullUses hn _ _ _ _ _ _ _ _ _ _ ihf _ _ iha =>
    intro i hi
    cases hi with
    | appF hn' h => rw [hn] at hn'; cases hn'; exact ihf i h
    | appA hn' h => rw [hn] at hn'; cases hn'; exact iha i h
    | _ => simp_all
  | appFullAvoids hn _ _ _ _ _ _ _ _ _ ihf _ _ iha =>
    intro i hi
    cases hi with
    | appF hn' h => rw [hn] at hn'; cases hn'; exact ihf i h
    | appA hn' h => rw [hn] at hn'; cases hn'; exact iha i h
    | _ => simp_all
  | lamFull hn _ _ _ _ _ _ _ ihd _ _ ihb =>
    intro i hi
    cases hi with
    | lamD hn' h => rw [hn] at hn'; cases hn'; exact ihd i h
    | lamB hn' h => rw [hn] at hn'; cases hn'; simpa using ihb (i + 1) h
    | _ => simp_all
  | @inferPi _ g _ _ _ _ _ _ _ _ _ _ hn _ _ _ _ _ _ _ ihd _ _ ihb _ =>
    cases g
    · intro i hi
      cases hi with
      | piD hn' h => rw [hn] at hn'; cases hn'; exact ihd i h
      | piB hn' h => rw [hn] at hn'; cases hn'; simpa using ihb (i + 1) h
      | _ => simp_all
    · trivial
  | letFull hn _ _ _ _ _ _ _ _ iht _ ihv _ _ _ _ ihb =>
    intro i hi
    cases hi with
    | letT hn' h => rw [hn] at hn'; cases hn'; exact iht i h
    | letV hn' h => rw [hn] at hn'; cases hn'; exact ihv i h
    | letB hn' h => rw [hn] at hn'; cases hn'; simpa using ihb (i + 1) h
    | _ => simp_all
  | @inferProj _ g _ _ _ _ _ _ _ _ hn _ _ _ ihs _ _ =>
    cases g
    · intro i hi
      cases hi with
      | proj hn' h => rw [hn] at hn'; cases hn'; exact ihs i h
      | _ => simp_all
    · trivial
  | _ => trivial

/-- **A node determines its rule**, so recorded derivations of different
forms sit at different nodes: an inference is not a weak-head reduction. -/
theorem DerivesT.ne_infer_whnf {Δ Δ' g σ e τ v r n₁ n₂} (h₁ : DerivesT W tr Δ (.infer g σ e τ) n₁)
    (h₂ : DerivesT W tr Δ' (.whnf v r) n₂) : n₁ ≠ n₂ := by
  rintro rfl
  cases h₁ <;> cases h₂ <;> simp_all

/-- An inference is not an evaluation. -/
theorem DerivesT.ne_infer_eval {Δ Δ' g σ e τ σ' e' v n₁ n₂} (h₁ : DerivesT W tr Δ (.infer g σ e τ) n₁)
    (h₂ : DerivesT W tr Δ' (.eval σ' e' v) n₂) : n₁ ≠ n₂ := by
  rintro rfl
  cases h₁ <;> cases h₂ <;> simp_all

end Kernel.Proof.Nbe
