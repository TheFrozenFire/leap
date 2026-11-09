import Proof.Nbe.SizedRename
import Proof.Nbe.SemanticFresh
import Proof.Nbe.Support

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

set_option maxHeartbeats 2000000

/-- Inference transports across agreement when the local types contain no rigid variables. -/
theorem inferS_agree : ∀ s, ∀ {W Δ g σ σ' e T},
    DerivesS W Δ (.infer g σ e T) s →
    (∀ i l, Δ.locals i = some l → l.ty.Below 0) →
    Agree W e σ σ' → InferD W Δ g σ' e T := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro W Δ g σ σ' e T h hf hA
    cases h with
    | inferBound hn hv ht =>
      exact .inferBound hn ((hA.2 _ (.bound hn)).symm.trans hv) ht.derives
    | inferFree hn hl ht => exact .inferFree hn hl ht.derives
    | inferSort hn hl ha he =>
      exact .inferSort hn hl (by simpa only [← Lvl.under_congr hA.1] using ha)
        (by simpa only [← Lvl.under_congr hA.1] using he)
    | @inferConst _ g σ e n us ls c τ s1 hn hu ht =>
      apply Derives.inferConst hn hu
      have eq : ls.map (·.under σ) = ls.map (·.under σ') :=
        List.map_congr_left fun u _ => Lvl.under_congr hA.1 u
      simpa only [← eq] using ht.derives
    | inferNat hn hk ht => exact .inferNat hn hk ht
    | inferStr hn ht => exact .inferStr hn ht.derives
    | appIOUses hn ht hw hp hu ha hi =>
      exact .appIOUses hn (ih _ (by omega) ht hf (hA.sub fun _ h => .appF hn h))
        hw.derives hp hu (EvalD.agree ha.derives (hA.sub fun _ h => .appA hn h)) hi.derives
    | appIOAvoids hn ht hw hp hu hi =>
      exact .appIOAvoids hn (ih _ (by omega) ht hf (hA.sub fun _ h => .appF hn h))
        hw.derives hp hu hi.derives
    | appFullUses hn ht hw hp hd ha hc hc' hu hev hi =>
      exact .appFullUses hn (ih _ (by omega) ht hf (hA.sub fun _ h => .appF hn h))
        hw.derives hp hd.derives (ih _ (by omega) ha hf (hA.sub fun _ h => .appA hn h))
        (fun h => (hc h).derives) (fun h => (hc' h).derives) hu (EvalD.agree hev.derives (hA.sub fun _ h => .appA hn h)) hi.derives
    | appFullAvoids hn ht hw hp hd ha hc hc' hu hi =>
      exact .appFullAvoids hn (ih _ (by omega) ht hf (hA.sub fun _ h => .appF hn h))
        hw.derives hp hd.derives (ih _ (by omega) ha hf (hA.sub fun _ h => .appA hn h))
        (fun h => (hc h).derives) (fun h => (hc' h).derives) hu hi.derives
    | lamIO hn hd ha =>
      exact .lamIO hn (EvalD.agree hd.derives (hA.sub fun _ h => .lamD hn h)) (hA.symm.trans ha)
    | @lamFull _ σ σc e dom body dt u d k bt sd sw se sb hn hd hw he hσ hD hb ha =>
      obtain ⟨k', _, hdk, hσk⟩ := exists_fresh [d] [σ, σ'] 0
      have hd' : d.Fresh k' := hdk _ (by simp)
      have hs' : σ.Fresh k' := hσk _ (by simp)
      have ht' : σ'.Fresh k' := hσk _ (by simp)
      have hb' := hb.alpha ⟨hσ, hs'⟩ ⟨hD, hd'⟩
        (fun i l hl => ⟨(hf i l hl).fresh (by omega), (hf i l hl).fresh (by omega)⟩)
      exact .lamFull hn (ih _ (by omega) hd hf (hA.sub fun _ h => .lamD hn h)) hw.derives
        (EvalD.agree he.derives (hA.sub fun _ h => .lamD hn h)) ht' hd'
        (ih _ (by omega) hb' hf (hA.under (fun _ h => .lamB hn h) _)) (hA.symm.trans ha)
    | @inferPi _ g σ e dom body dt u1 d k bt u2 sd sw se sb swb hn hd hw he hσ hD hb hwb =>
      obtain ⟨k', _, hdk, hσk⟩ := exists_fresh [d] [σ, σ'] 0
      have hd' : d.Fresh k' := hdk _ (by simp)
      have hs' : σ.Fresh k' := hσk _ (by simp)
      have ht' : σ'.Fresh k' := hσk _ (by simp)
      have hb' := hb.alpha ⟨hσ, hs'⟩ ⟨hD, hd'⟩
        (fun i l hl => ⟨(hf i l hl).fresh (by omega), (hf i l hl).fresh (by omega)⟩)
      have hΔ : Δ.rename (Equiv.swap k k') = Δ := Ctx.rename_eq_self
        (fun j _ i l hl => (hf i l hl).fresh (Nat.zero_le j))
      have hwb' := hwb.derives.rename (Equiv.swap k k').injective
      simp only [Form.rename, CVal.rename_sort, hΔ] at hwb'
      exact .inferPi hn (ih _ (by omega) hd hf (hA.sub fun _ h => .piD hn h)) hw.derives
        (EvalD.agree he.derives (hA.sub fun _ h => .piD hn h)) ht' hd'
        (ih _ (by omega) hb' hf (hA.under (fun _ h => .piB hn h) _)) hwb'
    | letIO hn hv hb =>
      exact .letIO hn (EvalD.agree hv.derives (hA.sub fun _ h => .letV hn h))
        (ih _ (by omega) hb hf (hA.under (fun _ h => .letB hn h) _))
    | letFull hn ht hw hv hev hc hc' hx hb =>
      exact .letFull hn (ih _ (by omega) ht hf (hA.sub fun _ h => .letT hn h)) hw.derives
        (ih _ (by omega) hv hf (hA.sub fun _ h => .letV hn h))
        (EvalD.agree hev.derives (hA.sub fun _ h => .letT hn h))
        (fun h => (hc h).derives) (fun h => (hc' h).derives) (EvalD.agree hx.derives (hA.sub fun _ h => .letV hn h))
        (ih _ (by omega) hb hf (hA.under (fun _ h => .letB hn h) _))
    | inferProj hn ht hv hp =>
      exact .inferProj hn (ih _ (by omega) ht hf (hA.sub fun _ h => .proj hn h))
        (EvalD.agree hv.derives (hA.sub fun _ h => .proj hn h)) hp.derives
    | ioOfFull ht => exact .ioOfFull (ih _ (by omega) ht hf hA)

/-- Captured-environment agreement preserves inference in rigid-free local frames. -/
theorem InferD.agree_of_rigidFree {W Δ g σ σ' e T} (h : InferD W Δ g σ e T)
    (hf : ∀ i l, Δ.locals i = some l → l.ty.Below 0) (hA : Agree W e σ σ') :
    InferD W Δ g σ' e T := by
  obtain ⟨s, hs⟩ := h.sized
  exact inferS_agree s hs hf hA

end Kernel.Proof.Nbe
