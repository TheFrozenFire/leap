import Proof.Nbe.SemanticFreshInv
import Proof.Nbe.Rename

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Renaming rigid levels in the semantic judgments

A strictly monotone renaming of rigid levels maps a denotation, realization or
grading to the judgment of the renamed code, at a valuation reading each
renamed variable as the original (`Sem.rename`); it keeps every binder above
the variables it meets. Realization is therefore alpha-invariant upwards:
fibres realized at one level above a Π's captures and domain are realized at
every higher level, with views that agree structurally
(`TypeRealizes.pi_of_one`). -/

universe v

mutual

theorem CVal.rename_rename (f g : Nat → Nat) : ∀ a : CVal, (a.rename f).rename g = a.rename (g ∘ f)
  | .neutral h es => by
    simp only [CVal.rename_neutral, CHead.rename_rename f g h, CElim.renameAll_rename f g es]
  | .lam d σ b => by simp only [CVal.rename_lam, CEnv.rename_rename f g σ]
  | .pi d σ b => by simp only [CVal.rename_pi, CEnv.rename_rename f g σ]
  | .lamType d σ b => by
    simp only [CVal.rename_lamType, CVal.rename_rename f g d, CEnv.rename_rename f g σ]
  | .sort _ | .nat _ | .str _ | .unused => by simp

theorem CHead.rename_rename (f g : Nat → Nat) : ∀ h : CHead, (h.rename f).rename g = h.rename (g ∘ f)
  | .rigid k ty => by simp only [CHead.rename_rigid, CVal.rename_rename f g ty, Function.comp_apply]
  | .loc id i ty v => by simp only [CHead.rename_loc, CVal.rename_rename f g ty]
  | .const .. => by simp

theorem CElim.renameAll_rename (f g : Nat → Nat) : ∀ es : List CElim,
    CElim.renameAll g (CElim.renameAll f es) = CElim.renameAll (g ∘ f) es
  | [] => rfl
  | .app a :: es => by
    simp only [CElim.renameAll, CVal.rename_rename f g a, CElim.renameAll_rename f g es]
  | .proj n i :: es => by simp only [CElim.renameAll, CElim.renameAll_rename f g es]

theorem CEnv.rename_rename (f g : Nat → Nat) : ∀ σ : CEnv, (σ.rename f).rename g = σ.rename (g ∘ f)
  | .mk s cs => by simp only [CEnv.rename, CEnv.renameCells_rename f g cs]

theorem CEnv.renameCells_rename (f g : Nat → Nat) : ∀ cs : List (Option CVal),
    CEnv.renameCells g (CEnv.renameCells f cs) = CEnv.renameCells (g ∘ f) cs
  | [] => rfl
  | none :: cs => by simp only [CEnv.renameCells, CEnv.renameCells_rename f g cs]
  | some a :: cs => by
    simp only [CEnv.renameCells, CVal.rename_rename f g a, CEnv.renameCells_rename f g cs]

end

theorem CVal.rename_id (a : CVal) : a.rename id = a :=
  CVal.rename_eq_self fun _ h => absurd rfl h

theorem CEnv.rename_id (σ : CEnv) : σ.rename id = σ :=
  CEnv.rename_eq_self fun _ h => absurd rfl h

/-! ## Type views with renamed codes -/

variable {V : Type v} [SetTheory V]

/-- A type view with its codes mapped. -/
def TypeShape.mapCode (g : CVal → CVal) : TypeShape CVal V → TypeShape CVal V
  | .atom X => .atom X
  | .pi c A B => .pi (g c) A fun x => (B x).mapCode g

theorem TypeShape.meaning_mapCode (g : CVal → CVal) :
    ∀ T : TypeShape CVal V, (T.mapCode g).meaning = T.meaning
  | .atom _ => rfl
  | .pi c A B => by
    simp only [TypeShape.mapCode, TypeShape.meaning]
    exact piV_congr fun x _ => TypeShape.meaning_mapCode g (B x)

theorem TypeShape.graded_mapCode (g : CVal → CVal) :
    ∀ T : TypeShape CVal V, (T.mapCode g).Graded ↔ T.Graded
  | .atom _ => Iff.rfl
  | .pi c A B => by
    simp only [TypeShape.mapCode, TypeShape.Graded]
    exact and_congr Iff.rfl (forall_congr' fun x => imp_congr_right fun _ =>
      TypeShape.graded_mapCode g (B x))

/-- A view with mapped codes agrees structurally with the view. -/
theorem TypeShape.mapCode_equivalent (g : CVal → CVal) :
    ∀ T : TypeShape CVal V, (T.mapCode g).Equivalent T
  | .atom _ => .atom
  | .pi c A B => .pi fun x _ => TypeShape.mapCode_equivalent g (B x)

/-- Views agreeing structurally agree with their codes mapped apart. -/
theorem TypeShape.Equivalent.mapCode₂ {T U : TypeShape CVal V} (h : T.Equivalent U)
    (f g : CVal → CVal) : (T.mapCode f).Equivalent (U.mapCode g) := by
  induction h with
  | atom => exact .atom
  | pi _ ih => exact .pi ih

theorem TypeShape.Equivalent.mapCode (g : CVal → CVal) {T U : TypeShape CVal V}
    (h : T.Equivalent U) : (T.mapCode g).Equivalent (U.mapCode g) := by
  induction h with
  | atom => exact .atom
  | pi _ ih => exact .pi ih

/-! ## The renaming theorem -/

/-- The judgment of the renamed code, at the valuation with rigid part `r`, with
the view's codes renamed. -/
def SForm.rename (ρ : Nat → Nat) (r : Nat → CVal → V) : SForm V → SForm V
  | .val Δ θ a x => .val Δ { θ with rigid := r } (a.rename ρ) x
  | .realizes Δ θ τ T => .realizes Δ { θ with rigid := r } (τ.rename ρ) (T.mapCode (CVal.rename ρ))
  | .graded Δ θ a => .graded Δ { θ with rigid := r } (a.rename ρ)

theorem Ctx.rename_rigidFree {Δ : Ctx} (ρ : Nat → Nat)
    (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0) : Δ.rename ρ = Δ :=
  Ctx.rename_eq_self fun j _ i l hl => (hfr i l hl).fresh (Nat.zero_le j)

mutual

theorem Occ.below_pair {W : World} {k : Nat} : ∀ {a l ty}, Occ W a l ty → a.Below k →
    l < k ∧ ty.Below k
  | _, _, _, .head, h => h.1
  | _, _, _, .headTy hh, h => OccHead.below_pair hh h.1
  | _, _, _, .arg hm ho, h => Occ.below_pair ho (CElim.BelowAll.mem h.2 hm)
  | _, _, _, .lam _ hc ho, h => Occ.below_pair ho (CEnv.Below.cell h hc)
  | _, _, _, .pi _ hc ho, h => Occ.below_pair ho (CEnv.Below.cell h hc)
  | _, _, _, .lamTypeDom ho, h => Occ.below_pair ho h.1
  | _, _, _, .lamTypeEnv _ hc ho, h => Occ.below_pair ho (CEnv.Below.cell h.2 hc)

theorem OccHead.below_pair {W : World} {k : Nat} : ∀ {h l ty}, OccHead W h l ty → h.Below k →
    l < k ∧ ty.Below k
  | _, _, _, .rigid ho, h => Occ.below_pair ho h.2
  | _, _, _, .loc ho, h => Occ.below_pair ho h

end

/-- **Renaming rigid levels**: a judgment holds of the code renamed by a
strictly monotone map, at a valuation reading each renamed reached variable as
the original. -/
theorem Sem.rename {W : World} {R : Reading V} {f : SForm V}
    (h : Sem W R f) (hfr : ∀ i l, f.frame.locals i = some l → l.ty.Below 0) :
    ∀ ρ : Nat → Nat, StrictMono ρ → ∀ r : Nat → CVal → V,
      (∀ l ty, Occ W f.code l ty → r (ρ l) (ty.rename ρ) = f.val'.rigid l ty) →
      Sem W R (f.rename ρ r) := by
  induction h with
  | @rigid Δ θ k ty =>
    intro ρ hρ r hr
    have this : r (ρ k) (ty.rename ρ) = θ.rigid k ty := hr k ty .head
    simp only [SForm.rename, CVal.rename_neutral, CHead.rename_rigid, CElim.renameAll_nil]
    rw [← this]
    exact .rigid
  | loc =>
    intro ρ hρ r _
    simp only [SForm.rename, CVal.rename_neutral, CHead.rename_loc, CElim.renameAll_nil]
    exact .loc
  | const hX =>
    intro ρ hρ r _
    simp only [SForm.rename, CVal.rename_neutral, CHead.rename_const, CElim.renameAll_nil]
    exact .const hX
  | spineApp _ _ ihF ihA =>
    intro ρ hρ r hr
    have h1 := ihF hfr ρ hρ r fun l ty ho => hr l ty (occ_append_left ho)
    have h2 := ihA hfr ρ hρ r fun l ty ho => hr l ty (occ_append_arg ho)
    simp only [SForm.rename, CVal.rename_neutral, CElim.renameAll_append, CElim.renameAll_cons,
      CElim.renameAll_nil, CElim.rename_app] at h1 h2 ⊢
    exact .spineApp h1 h2
  | spineProj _ hp ihS =>
    intro ρ hρ r hr
    have h1 := ihS hfr ρ hρ r fun l ty ho => hr l ty (occ_append_left ho)
    simp only [SForm.rename, CVal.rename_neutral, CElim.renameAll_append, CElim.renameAll_cons,
      CElim.renameAll_nil, CElim.rename_proj] at h1 ⊢
    exact .spineProj h1 hp
  | lam _ hd hb ihc =>
    intro ρ hρ r hr
    simp only [SForm.rename, CVal.rename_lam]
    refine .lam (fun i a hi hc => ?_) (by rw [CEnv.subst_rename]; exact hd)
      (by rw [CEnv.subst_rename]; exact hb)
    rw [CEnv.cell_rename, Option.map_eq_some_iff] at hc
    obtain ⟨a₀, hc₀, rfl⟩ := hc
    exact ihc i a₀ hi hc₀ hfr ρ hρ r fun l ty ho => hr l ty (.lam hi hc₀ ho)
  | pi _ hd hb ihc =>
    intro ρ hρ r hr
    simp only [SForm.rename, CVal.rename_pi]
    refine .pi (fun i a hi hc => ?_) (by rw [CEnv.subst_rename]; exact hd)
      (by rw [CEnv.subst_rename]; exact hb)
    rw [CEnv.cell_rename, Option.map_eq_some_iff] at hc
    obtain ⟨a₀, hc₀, rfl⟩ := hc
    exact ihc i a₀ hi hc₀ hfr ρ hρ r fun l ty ho => hr l ty (.pi hi hc₀ ho)
  | @lamType Δ θ d σ b T _ ih =>
    intro ρ hρ r hr
    have h1 := ih hfr ρ hρ r hr
    have h2 := Sem.lamType h1
    simp only [SForm.rename, TypeShape.meaning_mapCode] at h2 ⊢
    exact h2
  | sort => intro ρ hρ r _; simp only [SForm.rename, CVal.rename_sort]; exact .sort
  | nat hX => intro ρ hρ r _; simp only [SForm.rename, CVal.rename_nat]; exact .nat hX
  | str hX => intro ρ hρ r _; simp only [SForm.rename, CVal.rename_str]; exact .str hX
  | rSort => intro ρ hρ r _; simp only [SForm.rename, CVal.rename_sort, TypeShape.mapCode]; exact .rSort
  | rNeutral _ ih =>
    intro ρ hρ r hr
    have h1 := ih hfr ρ hρ r hr
    simp only [SForm.rename, TypeShape.mapCode] at h1 ⊢
    exact .rNeutral h1
  | @rPi Δ θ d σ b dc D K β Bk B hd _ hσK hdcK hβ _ he ihD ihB =>
    intro ρ hρ r hr
    have hΔ : ∀ f : Nat → Nat, Δ.rename f = Δ := fun f => Ctx.rename_rigidFree f hfr
    have hocc := hd.occ hfr
    have hd' : EvalD W Δ (σ.rename ρ) d (dc.rename ρ) := by
      have := hd.rename hρ; rwa [hΔ] at this
    have hD' := ihD hfr ρ hρ r fun l ty ho => by
      obtain ⟨i, a, hi, hc, ha⟩ := hocc l ty ho
      exact hr l ty (.pi (Or.inl hi) hc ha)
    simp only [SForm.rename] at hD'
    have hσρ : ∀ k', σ.rename (shiftUp (ρ K) k' ∘ ρ) = σ.rename ρ := fun k' => by
      rw [← CEnv.rename_rename]; exact CEnv.shift_eq_self (hσK.rename hρ)
    have hdcρ : ∀ k', dc.rename (shiftUp (ρ K) k' ∘ ρ) = dc.rename ρ := fun k' => by
      rw [← CVal.rename_rename]; exact CVal.shift_eq_self (hdcK.rename hρ)
    have key : Sem W R (.realizes Δ { θ with rigid := r } (.pi d (σ.rename ρ) b)
        (.pi (.pi d (σ.rename ρ) b) (D.mapCode (CVal.rename ρ)).meaning
          fun x => (B x).mapCode (CVal.rename ρ))) := by
      refine .rPi (K := ρ K) (β := fun k' => (β K).rename (shiftUp (ρ K) k' ∘ ρ))
        (Bk := fun k' x => (Bk K x).mapCode (CVal.rename (shiftUp (ρ K) k' ∘ ρ))) hd' hD'
        (hσK.rename hρ) (hdcK.rename hρ) (fun k' hk => ?_) (fun k' hk x hx => ?_)
        (fun k' _ x hx => ?_)
      · have := (hβ K le_rfl).rename ((shiftUp_strictMono (k := ρ K) (k' := k')).comp hρ)
        rw [hΔ] at this
        simpa [Form.rename, CEnv.push_rename, CVal.rename_rigidVar, hσρ, hdcρ, shiftUp_self hk]
          using this
      · rw [TypeShape.meaning_mapCode] at hx
        have h1 := ihB K le_rfl x hx hfr (shiftUp (ρ K) k' ∘ ρ) ((shiftUp_strictMono (k := ρ K) (k' := k')).comp hρ)
          ((({ θ with rigid := r } : Valuation V)).bind k' (dc.rename ρ) x).rigid fun l ty ho => by
            have below : ∀ {l₀ ty₀}, l₀ < K → ty₀.Below K →
                r (ρ l₀) (ty₀.rename ρ) = θ.rigid l₀ ty₀ →
                (({ θ with rigid := r } : Valuation V).bind k' (dc.rename ρ) x).rigid
                  ((shiftUp (ρ K) k' ∘ ρ) l₀) (ty₀.rename (shiftUp (ρ K) k' ∘ ρ)) =
                  (θ.bind K dc x).rigid l₀ ty₀ := fun {l₀ ty₀} hl hty heq => by
              have hρl : ρ l₀ < ρ K := hρ hl
              have hty' : ty₀.rename (shiftUp (ρ K) k' ∘ ρ) = ty₀.rename ρ := by
                rw [← CVal.rename_rename]; exact CVal.shift_eq_self (hty.rename hρ)
              have hne : ¬ (ρ l₀ = k' ∧ ty₀.rename ρ = dc.rename ρ) := fun h => by omega
              have hne' : ¬ (l₀ = K ∧ ty₀ = dc) := fun h => by omega
              simp only [Function.comp, shiftUp_lt hρl, hty', Valuation.bind, hne, hne', ↓reduceIte]
              exact heq
            rcases envOcc_push ((hβ K le_rfl).occ hfr l ty ho) with h' | ⟨i, a, hi, hc, ha⟩
            · cases h' with
              | head =>
                simp [Valuation.bind, shiftUp_self hk, hdcρ, SForm.val']
              | headTy hh =>
                cases hh with
                | rigid ho' =>
                  obtain ⟨hl, hty⟩ := ho'.below_pair hdcK
                  obtain ⟨j, a, hj, hc, ha⟩ := hocc l ty ho'
                  exact below hl hty (hr l ty (.pi (Or.inl hj) hc ha))
              | arg hm => simp at hm
            · obtain ⟨hl, hty⟩ := ha.below_pair (hσK.cell hc)
              exact below hl hty (hr l ty (.pi (Or.inr hi) hc ha))
        exact h1
      · rw [TypeShape.meaning_mapCode] at hx
        exact (he K le_rfl x hx).mapCode₂ _ _
    rw [TypeShape.meaning_mapCode] at key
    simpa only [SForm.rename, CVal.rename_pi, TypeShape.mapCode] using key
  | @rLamType Δ θ d σ b D K β Bk B _ hdK hσK hβ _ he ihD ihB =>
    intro ρ hρ r hr
    have hΔ : ∀ f : Nat → Nat, Δ.rename f = Δ := fun f => Ctx.rename_rigidFree f hfr
    have hD' := ihD hfr ρ hρ r fun l ty ho => hr l ty (.lamTypeDom ho)
    simp only [SForm.rename] at hD'
    have hσρ : ∀ k', σ.rename (shiftUp (ρ K) k' ∘ ρ) = σ.rename ρ := fun k' => by
      rw [← CEnv.rename_rename]; exact CEnv.shift_eq_self (hσK.rename hρ)
    have hdρ : ∀ k', d.rename (shiftUp (ρ K) k' ∘ ρ) = d.rename ρ := fun k' => by
      rw [← CVal.rename_rename]; exact CVal.shift_eq_self (hdK.rename hρ)
    have key : Sem W R (.realizes Δ { θ with rigid := r } (.lamType (d.rename ρ) (σ.rename ρ) b)
        (.pi (.lamType (d.rename ρ) (σ.rename ρ) b) (D.mapCode (CVal.rename ρ)).meaning
          fun x => (B x).mapCode (CVal.rename ρ))) := by
      refine .rLamType (K := ρ K) (β := fun k' => (β K).rename (shiftUp (ρ K) k' ∘ ρ))
        (Bk := fun k' x => (Bk K x).mapCode (CVal.rename (shiftUp (ρ K) k' ∘ ρ))) hD'
        (hdK.rename hρ) (hσK.rename hρ) (fun k' hk => ?_) (fun k' hk x hx => ?_)
        (fun k' _ x hx => ?_)
      · have := (hβ K le_rfl).rename ((shiftUp_strictMono (k := ρ K) (k' := k')).comp hρ)
        rw [hΔ] at this
        simpa [Form.rename, CEnv.push_rename, CVal.rename_rigidVar, hσρ, hdρ, shiftUp_self hk]
          using this
      · rw [TypeShape.meaning_mapCode] at hx
        have h1 := ihB K le_rfl x hx hfr (shiftUp (ρ K) k' ∘ ρ) ((shiftUp_strictMono (k := ρ K) (k' := k')).comp hρ)
          ((({ θ with rigid := r } : Valuation V)).bind k' (d.rename ρ) x).rigid fun l ty ho => by
            have below : ∀ {l₀ ty₀}, l₀ < K → ty₀.Below K →
                r (ρ l₀) (ty₀.rename ρ) = θ.rigid l₀ ty₀ →
                (({ θ with rigid := r } : Valuation V).bind k' (d.rename ρ) x).rigid
                  ((shiftUp (ρ K) k' ∘ ρ) l₀) (ty₀.rename (shiftUp (ρ K) k' ∘ ρ)) =
                  (θ.bind K d x).rigid l₀ ty₀ := fun {l₀ ty₀} hl hty heq => by
              have hρl : ρ l₀ < ρ K := hρ hl
              have hty' : ty₀.rename (shiftUp (ρ K) k' ∘ ρ) = ty₀.rename ρ := by
                rw [← CVal.rename_rename]; exact CVal.shift_eq_self (hty.rename hρ)
              have hne : ¬ (ρ l₀ = k' ∧ ty₀.rename ρ = d.rename ρ) := fun h => by omega
              have hne' : ¬ (l₀ = K ∧ ty₀ = d) := fun h => by omega
              simp only [Function.comp, shiftUp_lt hρl, hty', Valuation.bind, hne, hne', ↓reduceIte]
              exact heq
            rcases envOcc_push ((hβ K le_rfl).occ hfr l ty ho) with h' | ⟨i, a, hi, hc, ha⟩
            · cases h' with
              | head =>
                simp [Valuation.bind, shiftUp_self hk, hdρ, SForm.val']
              | headTy hh =>
                cases hh with
                | rigid ho' =>
                  obtain ⟨hl, hty⟩ := ho'.below_pair hdK
                  exact below hl hty (hr l ty (.lamTypeDom ho'))
              | arg hm => simp at hm
            · obtain ⟨hl, hty⟩ := ha.below_pair (hσK.cell hc)
              exact below hl hty (hr l ty (.lamTypeEnv hi hc ha))
        exact h1
      · rw [TypeShape.meaning_mapCode] at hx
        exact (he K le_rfl x hx).mapCode₂ _ _
    rw [TypeShape.meaning_mapCode] at key
    simpa only [SForm.rename, CVal.rename_lamType, TypeShape.mapCode] using key
  | gHead =>
    intro ρ hρ r _
    simp only [SForm.rename, CVal.rename_neutral, CElim.renameAll_nil]
    exact .gHead
  | gApp _ _ _ _ hc ih1 ih2 ih3 ih4 =>
    intro ρ hρ r hr
    have h1 := ih1 hfr ρ hρ r fun l ty ho => hr l ty (occ_append_left ho)
    have h2 := ih2 hfr ρ hρ r fun l ty ho => hr l ty (occ_append_arg ho)
    have h3 := ih3 hfr ρ hρ r fun l ty ho => hr l ty (occ_append_left ho)
    have h4 := ih4 hfr ρ hρ r fun l ty ho => hr l ty (occ_append_arg ho)
    simp only [SForm.rename, CVal.rename_neutral, CElim.renameAll_append, CElim.renameAll_cons,
      CElim.renameAll_nil, CElim.rename_app] at h1 h2 h3 h4 ⊢
    exact .gApp h1 h2 h3 h4 hc
  | gProj _ ih =>
    intro ρ hρ r hr
    have h1 := ih hfr ρ hρ r fun l ty ho => hr l ty (occ_append_left ho)
    simp only [SForm.rename, CVal.rename_neutral, CElim.renameAll_append, CElim.renameAll_cons,
      CElim.renameAll_nil, CElim.rename_proj] at h1 ⊢
    exact .gProj h1
  | gLam _ _ hd hb ihg ihv =>
    intro ρ hρ r hr
    simp only [SForm.rename, CVal.rename_lam]
    refine .gLam (fun i a hi hc => ?_) (fun i a hi hc => ?_) (by rw [CEnv.subst_rename]; exact hd)
      (by rw [CEnv.subst_rename]; exact hb)
    · rw [CEnv.cell_rename, Option.map_eq_some_iff] at hc
      obtain ⟨a₀, hc₀, rfl⟩ := hc
      exact ihg i a₀ hi hc₀ hfr ρ hρ r fun l ty ho => hr l ty (.lam hi hc₀ ho)
    · rw [CEnv.cell_rename, Option.map_eq_some_iff] at hc
      obtain ⟨a₀, hc₀, rfl⟩ := hc
      exact ihv i a₀ hi hc₀ hfr ρ hρ r fun l ty ho => hr l ty (.lam hi hc₀ ho)
  | gPi _ _ hd hb ihg ihv =>
    intro ρ hρ r hr
    simp only [SForm.rename, CVal.rename_pi]
    refine .gPi (fun i a hi hc => ?_) (fun i a hi hc => ?_) (by rw [CEnv.subst_rename]; exact hd)
      (by rw [CEnv.subst_rename]; exact hb)
    · rw [CEnv.cell_rename, Option.map_eq_some_iff] at hc
      obtain ⟨a₀, hc₀, rfl⟩ := hc
      exact ihg i a₀ hi hc₀ hfr ρ hρ r fun l ty ho => hr l ty (.pi hi hc₀ ho)
    · rw [CEnv.cell_rename, Option.map_eq_some_iff] at hc
      obtain ⟨a₀, hc₀, rfl⟩ := hc
      exact ihv i a₀ hi hc₀ hfr ρ hρ r fun l ty ho => hr l ty (.pi hi hc₀ ho)
  | gLamType _ hg ih =>
    intro ρ hρ r hr
    have h1 := ih hfr ρ hρ r hr
    simp only [SForm.rename] at h1 ⊢
    exact .gLamType h1 ((TypeShape.graded_mapCode _ _).mpr hg)
  | gSort => intro ρ hρ r _; simp only [SForm.rename, CVal.rename_sort]; exact .gSort
  | gNat => intro ρ hρ r _; simp only [SForm.rename, CVal.rename_nat]; exact .gNat
  | gStr => intro ρ hρ r _; simp only [SForm.rename, CVal.rename_str]; exact .gStr

/-! ## Alpha-invariance of realization -/


/-- Moving the binder level up reads the variables a fibre reaches alike. -/
theorem shift_bind_rigid {W : World} {θ : Valuation V} {k k' : Nat} {σ : CEnv} {dc : CVal} {x : V}
    {b : Std.U32} (hk : k ≤ k') (hσ : σ.Below k) (hdc : dc.Below k)
    {l ty} (ho : EnvOcc W (σ.push (.rigidVar k dc)) b l ty) :
    (θ.bind k' dc x).rigid (shiftUp k k' l) (ty.rename (shiftUp k k')) = (θ.bind k dc x).rigid l ty := by
  have fixed : ∀ {l ty}, l < k → ty.Below k →
      (θ.bind k' dc x).rigid (shiftUp k k' l) (ty.rename (shiftUp k k')) = (θ.bind k dc x).rigid l ty :=
    fun {l ty} hl hty => by
      have h1 : ¬ (l = k' ∧ ty = dc) := fun h => by omega
      have h2 : ¬ (l = k ∧ ty = dc) := fun h => by omega
      simp [shiftUp_lt hl, CVal.shift_eq_self hty, Valuation.bind, h1, h2]
  rcases envOcc_push ho with h' | ⟨i, a, -, hc, ha⟩
  · cases h' with
    | head => simp [shiftUp_self hk, CVal.shift_eq_self hdc, Valuation.bind]
    | headTy hh =>
      cases hh with
      | rigid ho' =>
        obtain ⟨h1, h3⟩ := ho'.below_pair hdc
        exact fixed h1 h3
    | arg hm => simp at hm
  · obtain ⟨h1, h3⟩ := ha.below_pair (CEnv.Below.cell hσ hc)
    exact fixed h1 h3

/-- **Alpha-invariance of realization**: a Π whose fibres are realized at one
level above its captures and domain is realized, with the same fibre family,
at every higher level. -/
theorem TypeRealizes.pi_of_one {W : World} {R : Reading V} {Δ θ d σ b dc D k β}
    {B : V → TypeShape CVal V} (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    (hd : EvalD W Δ σ d dc) (hD : TypeRealizes W Δ R θ dc D) (hσ : σ.Below k) (hdc : dc.Below k)
    (hβ : EvalD W Δ (σ.push (.rigidVar k dc)) b β)
    (hB : ∀ x, x ∈ˢ D.meaning → TypeRealizes W Δ R (θ.bind k dc x) β (B x)) :
    TypeRealizes W Δ R θ (.pi d σ b) (.pi (.pi d σ b) D.meaning B) := by
  have hΔ : ∀ f : Nat → Nat, Δ.rename f = Δ := fun f => Ctx.rename_rigidFree f hfr
  refine .rPi (K := k) (β := fun k' => β.rename (shiftUp k k'))
    (Bk := fun k' x => (B x).mapCode (CVal.rename (shiftUp k k'))) hd hD hσ hdc
    (fun k' hk => ?_) (fun k' hk x hx => ?_) (fun k' _ x _ => TypeShape.mapCode_equivalent _ _)
  · have := hβ.rename (shiftUp_strictMono (k := k) (k' := k'))
    rw [hΔ] at this
    simpa [Form.rename, CEnv.shift_eq_self hσ, CVal.shift_eq_self hdc, shiftUp_self hk] using this
  · exact (hB x hx).rename hfr (shiftUp k k') shiftUp_strictMono (θ.bind k' dc x).rigid fun l ty ho =>
      shift_bind_rigid hk hσ hdc (hβ.occ hfr l ty ho)

/-- **Alpha-invariance of a lambda type's realization.** -/
theorem TypeRealizes.lamType_of_one {W : World} {R : Reading V} {Δ θ d σ b D k β}
    {B : V → TypeShape CVal V} (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    (hD : TypeRealizes W Δ R θ d D) (hd : d.Below k) (hσ : σ.Below k)
    (hβ : InferD W Δ .io (σ.push (.rigidVar k d)) b β)
    (hB : ∀ x, x ∈ˢ D.meaning → TypeRealizes W Δ R (θ.bind k d x) β (B x)) :
    TypeRealizes W Δ R θ (.lamType d σ b) (.pi (.lamType d σ b) D.meaning B) := by
  have hΔ : ∀ f : Nat → Nat, Δ.rename f = Δ := fun f => Ctx.rename_rigidFree f hfr
  refine .rLamType (K := k) (β := fun k' => β.rename (shiftUp k k'))
    (Bk := fun k' x => (B x).mapCode (CVal.rename (shiftUp k k'))) hD hd hσ
    (fun k' hk => ?_) (fun k' hk x hx => ?_) (fun k' _ x _ => TypeShape.mapCode_equivalent _ _)
  · have := hβ.rename (shiftUp_strictMono (k := k) (k' := k'))
    rw [hΔ] at this
    simpa [Form.rename, CEnv.shift_eq_self hσ, CVal.shift_eq_self hd, shiftUp_self hk] using this
  · exact (hB x hx).rename hfr (shiftUp k k') shiftUp_strictMono (θ.bind k' d x).rigid fun l ty ho =>
      shift_bind_rigid hk hσ hd (hβ.occ hfr l ty ho)

end Kernel.Proof.Nbe
