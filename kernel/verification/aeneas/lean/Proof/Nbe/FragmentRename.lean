import Proof.Nbe.FragmentLevels
import Proof.Nbe.TracedRename
import Proof.Nbe.SemanticComplete

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Renaming recorded certificates

A strictly monotone renaming maps a recorded Π-only certificate to a recorded
certificate of the renamed code at the same nodes (`ViewCertT.OK.rename`), and
keeps codes complete, binder types complete and reached variables
well-leveled. -/

universe v

variable {V : Type v} [SetTheory V]

variable {ρ : Nat → Nat}

theorem CVal.isLamType_rename (c : CVal) : (c.rename ρ).IsLamType ↔ c.IsLamType := by
  cases c <;> simp [CVal.rename, CVal.IsLamType]

theorem CElim.mem_renameAll_app {es : List CElim} {a : CVal} (h : CElim.app a ∈ CElim.renameAll ρ es) :
    ∃ a₀, CElim.app a₀ ∈ es ∧ a = a₀.rename ρ := by
  rw [CElim.renameAll_eq_map] at h
  obtain ⟨e, he, heq⟩ := List.mem_map.mp h
  cases e with
  | app a₀ => simp only [CElim.rename, CElim.app.injEq] at heq; exact ⟨a₀, he, heq.symm⟩
  | proj => simp [CElim.rename] at heq

theorem CEnv.cell_rename_some {σ : CEnv} {i : Nat} {a : CVal} (h : (σ.rename ρ).cell i = some a) :
    ∃ a₀, σ.cell i = some a₀ ∧ a = a₀.rename ρ := by
  rw [CEnv.cell_rename, Option.map_eq_some_iff] at h
  obtain ⟨a₀, h₀, rfl⟩ := h
  exact ⟨a₀, h₀, rfl⟩

/-- Renaming keeps a code complete. -/
theorem CVal.Complete.rename {W : World} {c : CVal} (h : CVal.Complete W c) : CVal.Complete W (c.rename ρ) := by
  induction h with
  | @rigid _ ty _ _ hl _ hnl ihty ihes =>
    simp only [CVal.rename_neutral, CHead.rename_rigid]
    refine .rigid ihty ((CVal.isLamType_rename ty).not.mpr hl) (fun a ha => ?_) (fun a ha => ?_) <;>
      obtain ⟨a₀, h₀, rfl⟩ := CElim.mem_renameAll_app ha
    · exact ihes a₀ h₀
    · exact (CVal.isLamType_rename a₀).not.mpr (hnl a₀ h₀)
  | @loc _ _ ty _ _ _ hl hv _ hnl ihty ihes =>
    simp only [CVal.rename_neutral, CHead.rename_loc]
    refine .loc ihty ((CVal.isLamType_rename ty).not.mpr hl) hv (fun a ha => ?_) (fun a ha => ?_) <;>
      obtain ⟨a₀, h₀, rfl⟩ := CElim.mem_renameAll_app ha
    · exact ihes a₀ h₀
    · exact (CVal.isLamType_rename a₀).not.mpr (hnl a₀ h₀)
  | const _ hnl ihes =>
    simp only [CVal.rename_neutral, CHead.rename_const]
    refine .const (fun a ha => ?_) (fun a ha => ?_) <;>
      obtain ⟨a₀, h₀, rfl⟩ := CElim.mem_renameAll_app ha
    · exact ihes a₀ h₀
    · exact (CVal.isLamType_rename a₀).not.mpr (hnl a₀ h₀)
  | lam hs _ hnl ih =>
    simp only [CVal.rename_lam]
    refine .lam (fun i hi => by simpa using hs i hi) (fun i a hi ha => ?_) (fun i a hi ha => ?_) <;>
      obtain ⟨a₀, h₀, rfl⟩ := CEnv.cell_rename_some ha
    · exact ih i a₀ hi h₀
    · exact (CVal.isLamType_rename a₀).not.mpr (hnl i a₀ hi h₀)
  | pi hs _ hnl ih =>
    simp only [CVal.rename_pi]
    refine .pi (fun i hi => by simpa using hs i hi) (fun i a hi ha => ?_) (fun i a hi ha => ?_) <;>
      obtain ⟨a₀, h₀, rfl⟩ := CEnv.cell_rename_some ha
    · exact ih i a₀ hi h₀
    · exact (CVal.isLamType_rename a₀).not.mpr (hnl i a₀ hi h₀)
  | lamType _ hdl hs _ hnl ihd ih =>
    simp only [CVal.rename_lamType]
    refine .lamType ihd ((CVal.isLamType_rename _).not.mpr hdl) (fun i hi => by simpa using hs i hi)
      (fun i a hi ha => ?_) (fun i a hi ha => ?_) <;>
      obtain ⟨a₀, h₀, rfl⟩ := CEnv.cell_rename_some ha
    · exact ih i a₀ hi h₀
    · exact (CVal.isLamType_rename a₀).not.mpr (hnl i a₀ hi h₀)
  | sort => exact .sort
  | nat => exact .nat
  | str => exact .str
  | unused => exact .unused

theorem ValComplete.rename {W : World} {c : CVal} (h : ValComplete W c) : ValComplete W (c.rename ρ) :=
  ⟨h.1.rename, (CVal.isLamType_rename c).not.mpr h.2⟩

theorem ViewCert.NoInst.rename {κ : ViewCert} (h : κ.NoInst) : (κ.rename ρ).NoInst := by
  induction κ with
  | atom => trivial
  | pi _ _ _ _ _ _ ihd ihb => exact ⟨ihd h.1, ihb h.2⟩
  | inst => exact h.elim

theorem ViewCert.BindersComplete.rename {W : World} {κ : ViewCert} (h : κ.BindersComplete W) :
    (κ.rename ρ).BindersComplete W := by
  induction κ with
  | atom => trivial
  | pi _ _ _ _ _ _ ihd ihb => exact ⟨h.1.rename, ihd h.2.1, ihb h.2.2⟩
  | inst _ _ _ ih => exact ih h

mutual

/-- **Every variable a renamed code reaches is the renaming of one the code
reaches.** -/
theorem CVal.occ_rename_inv {W : World} : ∀ (c : CVal) {l' ty'}, Occ W (c.rename ρ) l' ty' →
    ∃ l ty, Occ W c l ty ∧ l' = ρ l ∧ ty' = ty.rename ρ
  | .neutral h es, l', ty', ho => by
    rw [CVal.rename_neutral] at ho
    rcases occ_neutral_inv ho with ho | ⟨a, hm, ha⟩
    · cases h with
      | rigid k ty₀ =>
        rw [CHead.rename_rigid] at ho
        cases ho with
        | head => exact ⟨k, ty₀, occ_neutral_extend .head, rfl, rfl⟩
        | headTy hh =>
          cases hh with
          | rigid ho' =>
            obtain ⟨l, ty, h', rfl, rfl⟩ := CVal.occ_rename_inv ty₀ ho'
            exact ⟨l, ty, occ_neutral_extend (.headTy (.rigid h')), rfl, rfl⟩
        | arg hm => simp at hm
      | loc id i ty₀ v =>
        rw [CHead.rename_loc] at ho
        cases ho with
        | headTy hh =>
          cases hh with
          | loc ho' =>
            obtain ⟨l, ty, h', rfl, rfl⟩ := CVal.occ_rename_inv ty₀ ho'
            exact ⟨l, ty, occ_neutral_extend (.headTy (.loc h')), rfl, rfl⟩
        | arg hm => simp at hm
      | const =>
        rw [CHead.rename_const] at ho
        cases ho with
        | headTy hh => cases hh
        | arg hm => simp at hm
    · obtain ⟨l, ty, a₀, h₀, h', rfl, rfl⟩ := CElim.occ_renameAll_inv es hm ha
      exact ⟨l, ty, .arg h₀ h', rfl, rfl⟩
  | .lam d (.mk s cs) b, l', ty', ho => by
    cases ho with
    | lam hi hc ho' =>
      obtain ⟨a₀, l, ty, h₀, h', rfl, rfl⟩ := CEnv.occ_cells_inv cs _ hc ho'
      exact ⟨l, ty, .lam hi h₀ h', rfl, rfl⟩
  | .pi d (.mk s cs) b, l', ty', ho => by
    cases ho with
    | pi hi hc ho' =>
      obtain ⟨a₀, l, ty, h₀, h', rfl, rfl⟩ := CEnv.occ_cells_inv cs _ hc ho'
      exact ⟨l, ty, .pi hi h₀ h', rfl, rfl⟩
  | .lamType d (.mk s cs) b, l', ty', ho => by
    cases ho with
    | lamTypeDom ho' =>
      obtain ⟨l, ty, h', rfl, rfl⟩ := CVal.occ_rename_inv d ho'
      exact ⟨l, ty, .lamTypeDom h', rfl, rfl⟩
    | lamTypeEnv hi hc ho' =>
      obtain ⟨a₀, l, ty, h₀, h', rfl, rfl⟩ := CEnv.occ_cells_inv cs _ hc ho'
      exact ⟨l, ty, .lamTypeEnv hi h₀ h', rfl, rfl⟩
  | .sort _, _, _, ho => by cases ho
  | .nat _, _, _, ho => by cases ho
  | .str _, _, _, ho => by cases ho
  | .unused, _, _, ho => by cases ho

theorem CElim.occ_renameAll_inv {W : World} : ∀ (es : List CElim) {a l' ty'},
    CElim.app a ∈ CElim.renameAll ρ es → Occ W a l' ty' →
    ∃ l ty a₀, CElim.app a₀ ∈ es ∧ Occ W a₀ l ty ∧ l' = ρ l ∧ ty' = ty.rename ρ
  | [], _, _, _, h, _ => by simp [CElim.renameAll] at h
  | .app a₀ :: es, a, l', ty', h, ho => by
    simp only [CElim.renameAll, List.mem_cons, CElim.app.injEq] at h
    rcases h with rfl | h
    · obtain ⟨l, ty, h', rfl, rfl⟩ := CVal.occ_rename_inv a₀ ho
      exact ⟨l, ty, a₀, by simp, h', rfl, rfl⟩
    · obtain ⟨l, ty, a₁, hm, h', rfl, rfl⟩ := CElim.occ_renameAll_inv es h ho
      exact ⟨l, ty, a₁, List.mem_cons_of_mem _ hm, h', rfl, rfl⟩
  | .proj n i :: es, a, l', ty', h, ho => by
    simp only [CElim.renameAll, List.mem_cons, reduceCtorEq, false_or] at h
    obtain ⟨l, ty, a₁, hm, h', rfl, rfl⟩ := CElim.occ_renameAll_inv es h ho
    exact ⟨l, ty, a₁, List.mem_cons_of_mem _ hm, h', rfl, rfl⟩

theorem CEnv.occ_cells_inv {W : World} {s : Assign → Assign} : ∀ (cs : List (Option CVal)) (i : Nat) {a l' ty'},
    (CEnv.mk s (CEnv.renameCells ρ cs)).cell i = some a → Occ W a l' ty' →
    ∃ a₀ l ty, (CEnv.mk s cs).cell i = some a₀ ∧ Occ W a₀ l ty ∧ l' = ρ l ∧ ty' = ty.rename ρ
  | [], i, _, _, _, h, _ => by simp [CEnv.renameCells, CEnv.cell, CEnv.cells] at h
  | none :: cs, 0, _, _, _, h, _ => by simp [CEnv.renameCells, CEnv.cell, CEnv.cells] at h
  | none :: cs, i + 1, a, l', ty', h, ho => by
    have h' : (CEnv.mk s (CEnv.renameCells ρ cs)).cell i = some a := by
      simpa [CEnv.renameCells, CEnv.cell, CEnv.cells] using h
    obtain ⟨a₀, l, ty, h₀, ho', rfl, rfl⟩ := CEnv.occ_cells_inv cs i h' ho
    exact ⟨a₀, l, ty, by simpa [CEnv.cell, CEnv.cells] using h₀, ho', rfl, rfl⟩
  | some a₀ :: cs, 0, a, l', ty', h, ho => by
    simp [CEnv.renameCells, CEnv.cell, CEnv.cells] at h
    subst h
    obtain ⟨l, ty, h', rfl, rfl⟩ := CVal.occ_rename_inv a₀ ho
    exact ⟨a₀, l, ty, by simp [CEnv.cell, CEnv.cells], h', rfl, rfl⟩
  | some a₀ :: cs, i + 1, a, l', ty', h, ho => by
    have h' : (CEnv.mk s (CEnv.renameCells ρ cs)).cell i = some a := by
      simpa [CEnv.renameCells, CEnv.cell, CEnv.cells] using h
    obtain ⟨a₁, l, ty, h₀, ho', rfl, rfl⟩ := CEnv.occ_cells_inv cs i h' ho
    exact ⟨a₁, l, ty, by simpa [CEnv.cell, CEnv.cells] using h₀, ho', rfl, rfl⟩

end

/-- Every variable a renamed certified view reaches is the renaming of one the
view reaches. -/
theorem CertReach.rename_inv {W : World} (hρ : Function.Injective ρ) :
    ∀ {κ : ViewCert} {c : CVal} {l' ty'}, CertReach W (κ.rename ρ) (c.rename ρ) l' ty' →
      ∃ l ty, CertReach W κ c l ty ∧ l' = ρ l ∧ ty' = ty.rename ρ
  | .atom, c, l', ty', h => CVal.occ_rename_inv _ h
  | .pi D k A β dc bc, c, l', ty', h => by
    simp only [ViewCert.rename, CertReach] at h
    rcases h with h | h | h | ⟨h, hne⟩
    · obtain ⟨l, ty, ho, rfl, rfl⟩ := CVal.occ_rename_inv _ h
      exact ⟨l, ty, Or.inl ho, rfl, rfl⟩
    · obtain ⟨l, ty, ho, rfl, rfl⟩ := CVal.occ_rename_inv _ h
      exact ⟨l, ty, Or.inr (Or.inl ho), rfl, rfl⟩
    · obtain ⟨l, ty, ho, rfl, rfl⟩ := CertReach.rename_inv hρ h
      exact ⟨l, ty, Or.inr (Or.inr (Or.inl ho)), rfl, rfl⟩
    · obtain ⟨l, ty, ho, rfl, rfl⟩ := CertReach.rename_inv hρ h
      exact ⟨l, ty, Or.inr (Or.inr (Or.inr ⟨ho, fun ⟨h₁, h₂⟩ => hne ⟨by rw [h₁], by rw [h₂]⟩⟩)), rfl, rfl⟩
  | .inst P cP a, c, l', ty', h => by
    simp only [ViewCert.rename, CertReach] at h
    rcases h with h | h | h
    · obtain ⟨l, ty, ho, rfl, rfl⟩ := CVal.occ_rename_inv _ h
      exact ⟨l, ty, Or.inl ho, rfl, rfl⟩
    · obtain ⟨l, ty, ho, rfl, rfl⟩ := CVal.occ_rename_inv _ h
      exact ⟨l, ty, Or.inr (Or.inl ho), rfl, rfl⟩
    · obtain ⟨l, ty, ho, rfl, rfl⟩ := CertReach.rename_inv hρ h
      exact ⟨l, ty, Or.inr (Or.inr ho), rfl, rfl⟩

/-- Renaming keeps a certified view well-leveled. -/
theorem CertWellLeveled.rename {W : World} (hρ : StrictMono ρ) {κ c} (h : CertWellLeveled W κ c) :
    CertWellLeveled W (κ.rename ρ) (c.rename ρ) := fun _ _ hr => by
  obtain ⟨l, ty, hr₀, rfl, rfl⟩ := CertReach.rename_inv hρ.injective hr
  exact (h l ty hr₀).rename hρ

section Traced

variable {W : World} {tr : Trace}

/-- A recorded binder conversion renames to one at the same node. -/
theorem BinderConvT.rename {Δ A D S} (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    (hρ : StrictMono ρ) (h : BinderConvT W tr Δ A D S) : BinderConvT W tr Δ (A.rename ρ) (D.rename ρ) S := by
  have hΔ : Δ.rename ρ = Δ := Ctx.rename_rigidFree ρ hfr
  rcases h with ⟨rfl, rfl⟩ | ⟨n, hc | hc, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · have := hc.rename hρ
    rw [hΔ] at this
    exact Or.inr ⟨n, Or.inl this, rfl⟩
  · have := hc.rename hρ
    rw [hΔ] at this
    exact Or.inr ⟨n, Or.inr this, rfl⟩

/-- **A recorded Π-only certificate renames** to a recorded certificate of the
renamed code, at the same nodes. -/
theorem ViewCertT.OK.rename {Δ κ c S} (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    (hρ : StrictMono ρ) (h : ViewCertT.OK W tr Δ κ c S) (hn : κ.NoInst) :
    ViewCertT.OK W tr Δ (κ.rename ρ) (c.rename ρ) S := by
  have hΔ : Δ.rename ρ = Δ := Ctx.rename_rigidFree ρ hfr
  revert hn
  induction h with
  | atom hl => intro _; exact .atom ((CVal.isLamType_rename _).not.mpr hl)
  | pi hP hD hPk hAk hc hβ _ _ hd₁ hd₂ ihD ihβ =>
    intro hn
    have hD' := hD.rename hρ
    have hβ' := hβ.rename hρ
    rw [hΔ] at hD' hβ'
    simp only [Form.rename, CVal.rename_rigidVar] at hD' hβ'
    exact .pi ((CVal.isLamType_rename _).mpr hP) hD' (hPk.rename hρ) (hAk.rename hρ) (hc.rename hfr hρ) hβ'
      (ihD hn.1) (ihβ hn.2) hd₁ hd₂
  | inst => intro hn; exact hn.elim

end Traced

end Kernel.Proof.Nbe
