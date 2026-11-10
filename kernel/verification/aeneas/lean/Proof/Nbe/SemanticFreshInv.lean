import Proof.Nbe.SemanticAgree
import Proof.Nbe.SemanticLemmas

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Fresh variables are invisible

A code fresh for a level reaches no rigid variable of that level, so binding
one changes none of its judgments (`Sem.agree`); its heads are fresh too, so
neither does it change their satisfaction. -/

universe v

theorem CElim.FreshAll.mem {k : Nat} {a : CVal} :
    ∀ {es : List CElim}, CElim.FreshAll k es → CElim.app a ∈ es → a.Fresh k
  | [], _, hm => by simp at hm
  | .app b :: es, h, hm => by
    simp only [CElim.FreshAll] at h
    rcases List.mem_cons.mp hm with he | he
    · cases he; exact h.1
    · exact CElim.FreshAll.mem h.2 he
  | .proj .. :: es, h, hm => by
    simp only [CElim.FreshAll] at h
    rcases List.mem_cons.mp hm with he | he
    · cases he
    · exact CElim.FreshAll.mem h he

mutual

theorem Occ.level_ne {W : World} {k : Nat} : ∀ {a l ty}, Occ W a l ty → a.Fresh k → l ≠ k
  | _, _, _, .head, h => h.1.1
  | _, _, _, .headTy hh, h => OccHead.level_ne hh h.1
  | _, _, _, .arg hm ho, h => Occ.level_ne ho (CElim.FreshAll.mem h.2 hm)
  | _, _, _, .lam _ hc ho, h => Occ.level_ne ho (CEnv.Fresh.cell h hc)
  | _, _, _, .pi _ hc ho, h => Occ.level_ne ho (CEnv.Fresh.cell h hc)
  | _, _, _, .lamTypeDom ho, h => Occ.level_ne ho h.1
  | _, _, _, .lamTypeEnv _ hc ho, h => Occ.level_ne ho (CEnv.Fresh.cell h.2 hc)

theorem OccHead.level_ne {W : World} {k : Nat} : ∀ {h l ty}, OccHead W h l ty → h.Fresh k → l ≠ k
  | _, _, _, .rigid ho, h => Occ.level_ne ho h.2
  | _, _, _, .loc ho, h => Occ.level_ne ho h

end

mutual

theorem HeadIn.fresh {W : World} {k : Nat} {h : CHead} : ∀ {a}, HeadIn W h a → a.Fresh k →
    h.Fresh k
  | _, .head, ha => ha.1
  | _, .headTy hh, ha => HeadInHead.fresh hh ha.1
  | _, .arg hm hin, ha => HeadIn.fresh hin (CElim.FreshAll.mem ha.2 hm)
  | _, .lam _ hc hin, ha => HeadIn.fresh hin (CEnv.Fresh.cell ha hc)
  | _, .pi _ hc hin, ha => HeadIn.fresh hin (CEnv.Fresh.cell ha hc)
  | _, .lamTypeDom hin, ha => HeadIn.fresh hin ha.1
  | _, .lamTypeEnv _ hc hin, ha => HeadIn.fresh hin (CEnv.Fresh.cell ha.2 hc)

theorem HeadInHead.fresh {W : World} {k : Nat} {h : CHead} : ∀ {h'}, HeadInHead W h h' →
    h'.Fresh k → h.Fresh k
  | _, .rigid hin, ha => HeadIn.fresh hin ha.2
  | _, .loc hin, ha => HeadIn.fresh hin ha

end

variable {V : Type v} [SetTheory V]

/-- Binding a level a code is fresh for agrees with the valuation on what the
code reaches. -/
theorem bind_agree {W : World} {θ : Valuation V} {k d x a} (ha : a.Fresh k) :
    ∀ l ty, Occ W a l ty → θ.rigid l ty = (θ.bind k d x).rigid l ty := by
  intro l ty ho
  have hl := ho.level_ne ha
  simp [Valuation.bind, hl]

/-- **Fresh variables are invisible.** -/
theorem freshInvariant {W : World} {R : Reading V} : FreshInvariant W R := by
  intro Δ θ k d x a hfr ha
  have hto {f : SForm V} (h : Sem W R f) (hf : f.frame = Δ) (hc : f.code = a) (hv : f.val' = θ) :
      Sem W R (f.withRigid (θ.bind k d x).rigid) := by
    subst hf hc hv
    exact h.agree hfr _ (bind_agree ha)
  have hback {f : SForm V} (h : Sem W R f) (hf : f.frame = Δ) (hc : f.code = a)
      (hv : f.val' = θ.bind k d x) : Sem W R (f.withRigid θ.rigid) := by
    subst hf hc
    exact h.agree hfr _ fun l ty ho => by rw [hv]; exact (bind_agree ha l ty ho).symm
  have realize_iff : ∀ {c : CVal}, c.Fresh k → ∀ T,
      TypeRealizes W Δ R θ c T ↔ TypeRealizes W Δ R (θ.bind k d x) c T := fun hc T =>
    ⟨fun h => h.agree hfr _ (bind_agree hc),
     fun h => h.agree hfr _ fun l ty ho => (bind_agree hc l ty ho).symm⟩
  have val_iff : ∀ {c : CVal}, c.Fresh k → ∀ y,
      ValDenotes W R Δ θ c y ↔ ValDenotes W R Δ (θ.bind k d x) c y := fun hc y =>
    ⟨fun h => h.agree hfr _ (bind_agree hc),
     fun h => h.agree hfr _ fun l ty ho => (bind_agree hc l ty ho).symm⟩
  refine ⟨fun y => ⟨fun h => hto h rfl rfl rfl, fun h => hback h rfl rfl rfl⟩,
    fun T => ⟨fun h => hto h rfl rfl rfl, fun h => hback h rfl rfl rfl⟩,
    ⟨fun h => hto h rfl rfl rfl, fun h => hback h rfl rfl rfl⟩, ⟨fun h hd hin => ?_, fun h hd hin => ?_⟩⟩
  · have hf := hin.fresh ha
    cases hd with
    | rigid l ty =>
      have hv : (θ.bind k d x).rigid l ty = θ.rigid l ty := by simp [Valuation.bind, hf.1]
      show TypeMem W R Δ (θ.bind k d x) ty ((θ.bind k d x).rigid l ty)
      rw [hv]
      obtain ⟨X, hX, hm⟩ := h _ hin
      exact ⟨X, (val_iff hf.2 X).mp hX, hm⟩
    | loc id i ty v =>
      obtain ⟨⟨X, hX, hm⟩, hl⟩ := h _ hin
      exact ⟨⟨X, (val_iff hf X).mp hX, hm⟩, hl⟩
    | const => trivial
  · have hf := hin.fresh ha
    cases hd with
    | rigid l ty =>
      have hv : (θ.bind k d x).rigid l ty = θ.rigid l ty := by simp [Valuation.bind, hf.1]
      show TypeMem W R Δ θ ty (θ.rigid l ty)
      rw [← hv]
      obtain ⟨X, hX, hm⟩ := h _ hin
      exact ⟨X, (val_iff hf.2 X).mpr hX, hm⟩
    | loc id i ty v =>
      obtain ⟨⟨X, hX, hm⟩, hl⟩ := h _ hin
      exact ⟨⟨X, (val_iff hf X).mpr hX, hm⟩, hl⟩
    | const => trivial

end Kernel.Proof.Nbe
