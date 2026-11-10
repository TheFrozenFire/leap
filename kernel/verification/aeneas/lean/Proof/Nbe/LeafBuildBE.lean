import Proof.Nbe.LeafValueBE
import Proof.Nbe.SortPrimitiveBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Import, substitute and intern a source sort with environment-independent leaf evidence. -/
theorem build_sort_leaf {W names G Δ self env σ e j l1 self1 l2 self2 v self3}
    (himport : NeedsBE.ImportLevelSpec W names) (hsubst : NeedsBE.SubstLevelSpec W names)
    (hinv : Inv W G Δ names self)
    (hσ : EnvRep (Rd.ofEngine names self) env σ) (hn : W.node e = some (.Sort j))
    (h1 : nbe.Engine.import_level self j = ok (l1, self1))
    (h2 : nbe.Engine.subst_level self1 env l1 = ok (l2, self2))
    (h3 : nbe.Engine.sort self2 l2 = ok (v, self3)) :
    NeedsBE.StoreOpPost W names G Δ self v self3 (LeafValue W σ e) := by
  obtain ⟨⟨G1, Δ1, hg1, hf1, hi1, hx1, hq1⟩, hp1⟩ := himport _ _ _ _ h1 G Δ e hinv hn
  obtain ⟨u, hu, hl1⟩ := hq1 l1 rfl
  obtain ⟨⟨G2, Δ2, hg2, hf2, hi2, hx2, hq2⟩, hp2⟩ :=
    hsubst _ _ _ _ _ h2 G1 Δ1 σ u hi1 (hσ.mono hx1) hl1
  have hl2 := hq2 l2 rfl
  obtain ⟨⟨G3, Δ3, hg3, hf3, hi3, hx3, hq3⟩, hp3⟩ := NeedsBE.sort_spec W names _ _ _ _ h3 G2 Δ2 _ hi2 hl2
  obtain ⟨hv, hi⟩ := hq3 v rfl
  refine ⟨⟨G3, Δ3, hg1.trans (hg2.trans hg3 hx2) hx1, hf1.trans (hf2.trans hf3), hi3,
    hx1.trans (hx2.trans hx3), fun w hw => ?_⟩, hp1.trans (hp2.trans hp3)⟩
  cases hw
  refine ⟨.sort (u.under σ), hv, fun _ => trivial, hi, fun τ ht Δ' _ _ => ?_⟩
  apply Derives.sort hn hu
  apply congrArg CVal.sort
  funext φ
  exact congrArg u (congrFun ht.symm φ)

/-- Import, substitute and intern a constant with environment-independent leaf evidence. -/
theorem build_const_leaf {W names G Δ self env σ e n args l1 self1 l2 self2 v self3}
    (hlevels : NeedsBE.ConstLevelsSpec W names) (hsubst : NeedsBE.SubstListSpec W names)
    (hconstant : NeedsBE.ConstantSpec W names) (hinv : Inv W G Δ names self)
    (hσ : EnvRep (Rd.ofEngine names self) env σ) (hn : W.node e = some (.Const n args))
    (h1 : nbe.Engine.const_levels self e = ok (l1, self1))
    (h2 : nbe.Engine.subst_list self1 env l1 = ok (l2, self2))
    (h3 : nbe.Engine.constant self2 n l2 = ok (v, self3)) :
    NeedsBE.StoreOpPost W names G Δ self v self3 (LeafValue W σ e) := by
  obtain ⟨⟨G1, Δ1, hg1, hf1, hi1, hx1, hq1⟩, hp1⟩ := hlevels _ _ _ _ h1 G Δ n args hinv hn
  obtain ⟨us, hus, hl1⟩ := hq1 l1 rfl
  obtain ⟨⟨G2, Δ2, hg2, hf2, hi2, hx2, hq2⟩, hp2⟩ :=
    hsubst _ _ _ _ _ h2 G1 Δ1 σ us hi1 (hσ.mono hx1) hl1
  have hl2 := hq2 l2 rfl
  obtain ⟨⟨G3, Δ3, hg3, hf3, hi3, hx3, hq3⟩, hp3⟩ := hconstant _ _ _ _ _ h3 G2 Δ2 _ hi2 (hi2.constName hn) hl2
  obtain ⟨c, hc, hv, hi⟩ := hq3 v rfl
  refine ⟨⟨G3, Δ3, hg1.trans (hg2.trans hg3 hx2) hx1, hf1.trans (hf2.trans hf3), hi3,
    hx1.trans (hx2.trans hx3), fun w hw => ?_⟩, hp1.trans (hp2.trans hp3)⟩
  cases hw
  refine ⟨.neutral (.const n (us.map (·.under σ)) c) [], hv, fun _ => ⟨trivial, trivial⟩, hi,
    fun τ ht Δ' _ _ => ?_⟩
  apply Derives.const hn hus hc
  apply congrArg (fun ls => CVal.neutral (.const n ls c) [])
  apply List.map_congr_left
  intro u hu
  funext φ
  exact congrArg u (congrFun ht.symm φ)

end Kernel.Proof.Nbe
