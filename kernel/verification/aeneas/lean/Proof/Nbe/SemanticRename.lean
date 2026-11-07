import Proof.Nbe.SemanticFreshInv
import Proof.Nbe.Rename

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Renaming rigid levels in the semantic judgments

A permutation of rigid levels maps a denotation, realization or grading to the
judgment of the renamed code, at a valuation reading each renamed variable as
the original (`Sem.rename`). Realization is therefore alpha-invariant: fibres
realized at one fresh level are realized at every fresh level, with views that
agree structurally (`TypeRealizes.pi_of_one`). -/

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

theorem CVal.rename_symm (π : Equiv.Perm Nat) (a : CVal) : (a.rename π).rename π.symm = a := by
  rw [CVal.rename_rename]
  have : (π.symm : Nat → Nat) ∘ π = id := funext fun j => π.symm_apply_apply j
  rw [this, CVal.rename_id]

theorem CEnv.rename_symm (π : Equiv.Perm Nat) (σ : CEnv) : (σ.rename π).rename π.symm = σ := by
  rw [CEnv.rename_rename]
  have : (π.symm : Nat → Nat) ∘ π = id := funext fun j => π.symm_apply_apply j
  rw [this, CEnv.rename_id]

theorem CVal.rename_perm_inj (π : Equiv.Perm Nat) {a b : CVal} (h : a.rename π = b.rename π) :
    a = b := by
  rw [← CVal.rename_symm π a, h, CVal.rename_symm]

/-- A renamed environment is fresh for a level when the environment is fresh
for its preimage. -/
theorem CEnv.Fresh.of_rename (π : Equiv.Perm Nat) {σ : CEnv} {k} (h : (σ.rename π).Fresh k) :
    σ.Fresh (π.symm k) := by
  have := h.rename (ρ := π.symm) π.symm.injective
  rwa [CEnv.rename_symm] at this

theorem CVal.Fresh.of_rename (π : Equiv.Perm Nat) {a : CVal} {k} (h : (a.rename π).Fresh k) :
    a.Fresh (π.symm k) := by
  have := h.rename (ρ := π.symm) π.symm.injective
  rwa [CVal.rename_symm] at this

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

theorem TypeShape.Equivalent.mapCode (g : CVal → CVal) {T U : TypeShape CVal V}
    (h : T.Equivalent U) : (T.mapCode g).Equivalent (U.mapCode g) := by
  induction h with
  | atom => exact .atom
  | pi _ ih => exact .pi ih

/-! ## The renaming theorem -/

/-- The judgment of the renamed code, at the valuation with rigid part `r`, with
the view's codes renamed. -/
def SForm.rename (π : Equiv.Perm Nat) (r : Nat → CVal → V) : SForm V → SForm V
  | .val Δ θ a x => .val Δ { θ with rigid := r } (a.rename π) x
  | .realizes Δ θ τ T => .realizes Δ { θ with rigid := r } (τ.rename π) (T.mapCode (CVal.rename π))
  | .graded Δ θ a => .graded Δ { θ with rigid := r } (a.rename π)

theorem Ctx.rename_rigidFree {Δ : Ctx} (π : Equiv.Perm Nat)
    (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0) : Δ.rename π = Δ :=
  Ctx.rename_eq_self fun j _ i l hl => (hfr i l hl).fresh (Nat.zero_le j)

/-- A renamed binding reads a renamed variable as the original. -/
theorem bind_rename_rigid {θ θ' : Valuation V} (π : Equiv.Perm Nat) {k₀ dc x} {l : Nat} {ty : CVal}
    (hr : (l = k₀ ∧ ty = dc → False) → θ'.rigid (π l) (ty.rename π) = θ.rigid l ty) :
    (θ'.bind (π k₀) (dc.rename π) x).rigid (π l) (ty.rename π) = (θ.bind k₀ dc x).rigid l ty := by
  by_cases hk : l = k₀ ∧ ty = dc
  · obtain ⟨rfl, rfl⟩ := hk
    simp [Valuation.bind]
  · have hk' : ¬ (π l = π k₀ ∧ ty.rename π = dc.rename π) := fun ⟨h1, h2⟩ =>
      hk ⟨π.injective h1, CVal.rename_perm_inj π h2⟩
    simp only [Valuation.bind, hk, hk', ↓reduceIte]
    exact hr hk

/-- **Renaming rigid levels**: a judgment holds of the renamed code at a
valuation reading each renamed reached variable as the original. -/
theorem Sem.rename {W : World} {R : Reading V} (π : Equiv.Perm Nat) {f : SForm V}
    (h : Sem W R f) (hfr : ∀ i l, f.frame.locals i = some l → l.ty.Below 0) :
    ∀ r : Nat → CVal → V, (∀ l ty, Occ W f.code l ty → r (π l) (ty.rename π) = f.val'.rigid l ty) →
      Sem W R (f.rename π r) := by
  induction h with
  | @rigid Δ θ k ty =>
    intro r hr
    have this : r (π k) (ty.rename π) = θ.rigid k ty := hr k ty .head
    simp only [SForm.rename, CVal.rename_neutral, CHead.rename_rigid, CElim.renameAll_nil]
    rw [← this]
    exact .rigid
  | loc =>
    intro r _
    simp only [SForm.rename, CVal.rename_neutral, CHead.rename_loc, CElim.renameAll_nil]
    exact .loc
  | const hX =>
    intro r _
    simp only [SForm.rename, CVal.rename_neutral, CHead.rename_const, CElim.renameAll_nil]
    exact .const hX
  | spineApp _ _ ihF ihA =>
    intro r hr
    have h1 := ihF hfr r fun l ty ho => hr l ty (occ_append_left ho)
    have h2 := ihA hfr r fun l ty ho => hr l ty (occ_append_arg ho)
    simp only [SForm.rename, CVal.rename_neutral, CElim.renameAll_append, CElim.renameAll_cons,
      CElim.renameAll_nil, CElim.rename_app] at h1 h2 ⊢
    exact .spineApp h1 h2
  | spineProj _ hp ihS =>
    intro r hr
    have h1 := ihS hfr r fun l ty ho => hr l ty (occ_append_left ho)
    simp only [SForm.rename, CVal.rename_neutral, CElim.renameAll_append, CElim.renameAll_cons,
      CElim.renameAll_nil, CElim.rename_proj] at h1 ⊢
    exact .spineProj h1 hp
  | lam _ hd hb ihc =>
    intro r hr
    simp only [SForm.rename, CVal.rename_lam]
    refine .lam (fun i a hi hc => ?_) (by rw [CEnv.subst_rename]; exact hd)
      (by rw [CEnv.subst_rename]; exact hb)
    rw [CEnv.cell_rename, Option.map_eq_some_iff] at hc
    obtain ⟨a₀, hc₀, rfl⟩ := hc
    exact ihc i a₀ hi hc₀ hfr r fun l ty ho => hr l ty (.lam hi hc₀ ho)
  | pi _ hd hb ihc =>
    intro r hr
    simp only [SForm.rename, CVal.rename_pi]
    refine .pi (fun i a hi hc => ?_) (by rw [CEnv.subst_rename]; exact hd)
      (by rw [CEnv.subst_rename]; exact hb)
    rw [CEnv.cell_rename, Option.map_eq_some_iff] at hc
    obtain ⟨a₀, hc₀, rfl⟩ := hc
    exact ihc i a₀ hi hc₀ hfr r fun l ty ho => hr l ty (.pi hi hc₀ ho)
  | @lamType Δ θ d σ b T _ ih =>
    intro r hr
    have h1 := ih hfr r hr
    have h2 := Sem.lamType h1
    simp only [SForm.rename, TypeShape.meaning_mapCode] at h2 ⊢
    exact h2
  | sort => intro r _; simp only [SForm.rename, CVal.rename_sort]; exact .sort
  | nat hX => intro r _; simp only [SForm.rename, CVal.rename_nat]; exact .nat hX
  | str hX => intro r _; simp only [SForm.rename, CVal.rename_str]; exact .str hX
  | rSort => intro r _; simp only [SForm.rename, CVal.rename_sort, TypeShape.mapCode]; exact .rSort
  | rNeutral _ ih =>
    intro r hr
    have h1 := ih hfr r hr
    simp only [SForm.rename, TypeShape.mapCode] at h1 ⊢
    exact .rNeutral h1
  | @rPi Δ θ d σ b dc D β Bk B hd _ hβ _ he ihD ihB =>
    intro r hr
    have hΔ : Δ.rename π = Δ := Ctx.rename_rigidFree π hfr
    have hocc := hd.occ hfr
    have hd' : EvalD W Δ (σ.rename π) d (dc.rename π) := by
      have := hd.rename π.injective; rwa [hΔ] at this
    have hD' := ihD hfr r fun l ty ho => by
      obtain ⟨i, a, hi, hc, ha⟩ := hocc l ty ho
      exact hr l ty (.pi (Or.inl hi) hc ha)
    have key : Sem W R (.realizes Δ { θ with rigid := r } (.pi d (σ.rename π) b)
        (.pi (.pi d (σ.rename π) b) (D.mapCode (CVal.rename π)).meaning
          fun x => (B x).mapCode (CVal.rename π))) := by
      refine .rPi (β := fun k => (β (π.symm k)).rename π)
        (Bk := fun k x => (Bk (π.symm k) x).mapCode (CVal.rename π)) hd' hD'
        (fun k hσ hdc => ?_) (fun k hσ hdc x hx => ?_) (fun k hσ hdc x hx => ?_)
      · have := (hβ (π.symm k) (CEnv.Fresh.of_rename π hσ) (CVal.Fresh.of_rename π hdc)).rename
          π.injective
        rw [hΔ] at this
        simpa [Form.rename] using this
      · rw [TypeShape.meaning_mapCode] at hx
        have hσ0 := CEnv.Fresh.of_rename π hσ
        have hdc0 := CVal.Fresh.of_rename π hdc
        have h1 := ihB (π.symm k) hσ0 hdc0 x hx hfr
          ((({ θ with rigid := r } : Valuation V)).bind k (dc.rename π) x).rigid fun l ty ho => by
            have hb := bind_rename_rigid π (θ := θ) (θ' := { θ with rigid := r }) (k₀ := π.symm k)
              (dc := dc) (x := x) (l := l) (ty := ty) (fun hne => ?_)
            · rw [Equiv.apply_symm_apply] at hb; exact hb
            rcases envOcc_push ((hβ _ hσ0 hdc0).occ hfr l ty ho) with h' | ⟨i, a, hi, hc, ha⟩
            · cases h' with
              | head => exact absurd ⟨rfl, rfl⟩ hne
              | headTy hh =>
                cases hh with
                | rigid ho' =>
                  obtain ⟨j, a, hj, hc, ha⟩ := hocc l ty ho'
                  exact hr l ty (.pi (Or.inl hj) hc ha)
              | arg hm => simp at hm
            · exact hr l ty (.pi (Or.inr hi) hc ha)
        exact h1
      · rw [TypeShape.meaning_mapCode] at hx
        exact (he _ (CEnv.Fresh.of_rename π hσ) (CVal.Fresh.of_rename π hdc) x hx).mapCode _
    rw [TypeShape.meaning_mapCode] at key
    simpa only [SForm.rename, CVal.rename_pi, TypeShape.mapCode] using key
  | @rLamType Δ θ d σ b D β Bk B _ hβ _ he ihD ihB =>
    intro r hr
    have hΔ : Δ.rename π = Δ := Ctx.rename_rigidFree π hfr
    have hD' := ihD hfr r fun l ty ho => hr l ty (.lamTypeDom ho)
    have key : Sem W R (.realizes Δ { θ with rigid := r } (.lamType (d.rename π) (σ.rename π) b)
        (.pi (.lamType (d.rename π) (σ.rename π) b) (D.mapCode (CVal.rename π)).meaning
          fun x => (B x).mapCode (CVal.rename π))) := by
      refine .rLamType (β := fun k => (β (π.symm k)).rename π)
        (Bk := fun k x => (Bk (π.symm k) x).mapCode (CVal.rename π)) hD'
        (fun k hd hσ => ?_) (fun k hd hσ x hx => ?_) (fun k hd hσ x hx => ?_)
      · have := (hβ (π.symm k) (CVal.Fresh.of_rename π hd) (CEnv.Fresh.of_rename π hσ)).rename
          π.injective
        rw [hΔ] at this
        simpa [Form.rename] using this
      · rw [TypeShape.meaning_mapCode] at hx
        have hd0 := CVal.Fresh.of_rename π hd
        have hσ0 := CEnv.Fresh.of_rename π hσ
        have h1 := ihB (π.symm k) hd0 hσ0 x hx hfr
          ((({ θ with rigid := r } : Valuation V)).bind k (d.rename π) x).rigid fun l ty ho => by
            have hb := bind_rename_rigid π (θ := θ) (θ' := { θ with rigid := r }) (k₀ := π.symm k)
              (dc := d) (x := x) (l := l) (ty := ty) (fun hne => ?_)
            · rw [Equiv.apply_symm_apply] at hb; exact hb
            rcases envOcc_push ((hβ _ hd0 hσ0).occ hfr l ty ho) with h' | ⟨i, a, hi, hc, ha⟩
            · cases h' with
              | head => exact absurd ⟨rfl, rfl⟩ hne
              | headTy hh => cases hh with | rigid ho' => exact hr l ty (.lamTypeDom ho')
              | arg hm => simp at hm
            · exact hr l ty (.lamTypeEnv hi hc ha)
        exact h1
      · rw [TypeShape.meaning_mapCode] at hx
        exact (he _ (CVal.Fresh.of_rename π hd) (CEnv.Fresh.of_rename π hσ) x hx).mapCode _
    rw [TypeShape.meaning_mapCode] at key
    simpa only [SForm.rename, CVal.rename_lamType, TypeShape.mapCode] using key
  | gHead =>
    intro r _
    simp only [SForm.rename, CVal.rename_neutral, CElim.renameAll_nil]
    exact .gHead
  | gApp _ _ _ _ hc ih1 ih2 ih3 ih4 =>
    intro r hr
    have h1 := ih1 hfr r fun l ty ho => hr l ty (occ_append_left ho)
    have h2 := ih2 hfr r fun l ty ho => hr l ty (occ_append_arg ho)
    have h3 := ih3 hfr r fun l ty ho => hr l ty (occ_append_left ho)
    have h4 := ih4 hfr r fun l ty ho => hr l ty (occ_append_arg ho)
    simp only [SForm.rename, CVal.rename_neutral, CElim.renameAll_append, CElim.renameAll_cons,
      CElim.renameAll_nil, CElim.rename_app] at h1 h2 h3 h4 ⊢
    exact .gApp h1 h2 h3 h4 hc
  | gProj _ ih =>
    intro r hr
    have h1 := ih hfr r fun l ty ho => hr l ty (occ_append_left ho)
    simp only [SForm.rename, CVal.rename_neutral, CElim.renameAll_append, CElim.renameAll_cons,
      CElim.renameAll_nil, CElim.rename_proj] at h1 ⊢
    exact .gProj h1
  | gLam _ _ hd hb ihg ihv =>
    intro r hr
    simp only [SForm.rename, CVal.rename_lam]
    refine .gLam (fun i a hi hc => ?_) (fun i a hi hc => ?_) (by rw [CEnv.subst_rename]; exact hd)
      (by rw [CEnv.subst_rename]; exact hb)
    · rw [CEnv.cell_rename, Option.map_eq_some_iff] at hc
      obtain ⟨a₀, hc₀, rfl⟩ := hc
      exact ihg i a₀ hi hc₀ hfr r fun l ty ho => hr l ty (.lam hi hc₀ ho)
    · rw [CEnv.cell_rename, Option.map_eq_some_iff] at hc
      obtain ⟨a₀, hc₀, rfl⟩ := hc
      exact ihv i a₀ hi hc₀ hfr r fun l ty ho => hr l ty (.lam hi hc₀ ho)
  | gPi _ _ hd hb ihg ihv =>
    intro r hr
    simp only [SForm.rename, CVal.rename_pi]
    refine .gPi (fun i a hi hc => ?_) (fun i a hi hc => ?_) (by rw [CEnv.subst_rename]; exact hd)
      (by rw [CEnv.subst_rename]; exact hb)
    · rw [CEnv.cell_rename, Option.map_eq_some_iff] at hc
      obtain ⟨a₀, hc₀, rfl⟩ := hc
      exact ihg i a₀ hi hc₀ hfr r fun l ty ho => hr l ty (.pi hi hc₀ ho)
    · rw [CEnv.cell_rename, Option.map_eq_some_iff] at hc
      obtain ⟨a₀, hc₀, rfl⟩ := hc
      exact ihv i a₀ hi hc₀ hfr r fun l ty ho => hr l ty (.pi hi hc₀ ho)
  | gLamType _ hg ih =>
    intro r hr
    have h1 := ih hfr r hr
    simp only [SForm.rename] at h1 ⊢
    exact .gLamType h1 ((TypeShape.graded_mapCode _ _).mpr hg)
  | gSort => intro r _; simp only [SForm.rename, CVal.rename_sort]; exact .gSort
  | gNat => intro r _; simp only [SForm.rename, CVal.rename_nat]; exact .gNat
  | gStr => intro r _; simp only [SForm.rename, CVal.rename_str]; exact .gStr

/-! ## Alpha-invariance of realization -/

mutual

theorem Occ.fresh_pair {W : World} {k : Nat} : ∀ {a l ty}, Occ W a l ty → a.Fresh k →
    l ≠ k ∧ ty.Fresh k
  | _, _, _, .head, h => h.1
  | _, _, _, .headTy hh, h => OccHead.fresh_pair hh h.1
  | _, _, _, .arg hm ho, h => Occ.fresh_pair ho (CElim.FreshAll.mem h.2 hm)
  | _, _, _, .lam _ hc ho, h => Occ.fresh_pair ho (CEnv.Fresh.cell h hc)
  | _, _, _, .pi _ hc ho, h => Occ.fresh_pair ho (CEnv.Fresh.cell h hc)
  | _, _, _, .lamTypeDom ho, h => Occ.fresh_pair ho h.1
  | _, _, _, .lamTypeEnv _ hc ho, h => Occ.fresh_pair ho (CEnv.Fresh.cell h.2 hc)

theorem OccHead.fresh_pair {W : World} {k : Nat} : ∀ {h l ty}, OccHead W h l ty → h.Fresh k →
    l ≠ k ∧ ty.Fresh k
  | _, _, _, .rigid ho, h => Occ.fresh_pair ho h.2
  | _, _, _, .loc ho, h => Occ.fresh_pair ho h

end

/-- The swap of two levels fixes a code fresh for both. -/
theorem CVal.rename_swap_eq {a : CVal} {k k' : Nat} (h : a.Fresh k) (h' : a.Fresh k') :
    a.rename (Equiv.swap k k') = a :=
  CVal.rename_eq_self fun j hj => by rcases swap_moved hj with rfl | rfl <;> assumption

theorem CEnv.rename_swap_eq {σ : CEnv} {k k' : Nat} (h : σ.Fresh k) (h' : σ.Fresh k') :
    σ.rename (Equiv.swap k k') = σ :=
  CEnv.rename_eq_self fun j hj => by rcases swap_moved hj with rfl | rfl <;> assumption

/-- Swapping the binder level reads the variables a fibre reaches alike. -/
theorem swap_bind_rigid {W : World} {θ : Valuation V} {k k' : Nat} {σ : CEnv} {dc : CVal} {x : V}
    {b : Std.U32} (hσ : σ.Fresh k) (hσ' : σ.Fresh k') (hdc : dc.Fresh k) (hdc' : dc.Fresh k')
    {l ty} (ho : EnvOcc W (σ.push (.rigidVar k dc)) b l ty) :
    (θ.bind k' dc x).rigid (Equiv.swap k k' l) (ty.rename (Equiv.swap k k')) =
      (θ.bind k dc x).rigid l ty := by
  have fixed : ∀ {l ty}, l ≠ k → l ≠ k' → ty.Fresh k → ty.Fresh k' →
      (θ.bind k' dc x).rigid (Equiv.swap k k' l) (ty.rename (Equiv.swap k k')) =
        (θ.bind k dc x).rigid l ty := fun h1 h2 h3 h4 => by
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, CVal.rename_swap_eq h3 h4]
    simp [Valuation.bind, h1, h2]
  rcases envOcc_push ho with h' | ⟨i, a, -, hc, ha⟩
  · cases h' with
    | head =>
      rw [Equiv.swap_apply_left, CVal.rename_swap_eq hdc hdc']
      simp [Valuation.bind]
    | headTy hh =>
      cases hh with
      | rigid ho' =>
        obtain ⟨h1, h3⟩ := ho'.fresh_pair hdc
        obtain ⟨h2, h4⟩ := ho'.fresh_pair hdc'
        exact fixed h1 h2 h3 h4
    | arg hm => simp at hm
  · obtain ⟨h1, h3⟩ := ha.fresh_pair (CEnv.Fresh.cell hσ hc)
    obtain ⟨h2, h4⟩ := ha.fresh_pair (CEnv.Fresh.cell hσ' hc)
    exact fixed h1 h2 h3 h4

/-- **Alpha-invariance of realization**: a Π whose fibres are realized at one
level fresh for it is realized, with the same fibre family, at every fresh
level. -/
theorem TypeRealizes.pi_of_one {W : World} {R : Reading V} {Δ θ d σ b dc D k β}
    {B : V → TypeShape CVal V} (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    (hd : EvalD W Δ σ d dc) (hD : TypeRealizes W Δ R θ dc D) (hσ : σ.Fresh k) (hdc : dc.Fresh k)
    (hβ : EvalD W Δ (σ.push (.rigidVar k dc)) b β)
    (hB : ∀ x, x ∈ˢ D.meaning → TypeRealizes W Δ R (θ.bind k dc x) β (B x)) :
    TypeRealizes W Δ R θ (.pi d σ b) (.pi (.pi d σ b) D.meaning B) := by
  have hΔ : ∀ π : Equiv.Perm Nat, Δ.rename π = Δ := fun π => Ctx.rename_rigidFree π hfr
  refine .rPi (β := fun k' => β.rename (Equiv.swap k k'))
    (Bk := fun k' x => (B x).mapCode (CVal.rename (Equiv.swap k k'))) hd hD
    (fun k' hσ' hdc' => ?_) (fun k' hσ' hdc' x hx => ?_)
    (fun k' _ _ x _ => TypeShape.mapCode_equivalent _ _)
  · have := hβ.rename (Equiv.swap k k').injective
    rw [hΔ] at this
    simpa [Form.rename, CEnv.rename_swap_eq hσ hσ', CVal.rename_swap_eq hdc hdc'] using this
  · have h := (hB x hx).rename (Equiv.swap k k') hfr (θ.bind k' dc x).rigid fun l ty ho =>
      swap_bind_rigid hσ hσ' hdc hdc' (hβ.occ hfr l ty ho)
    exact h

/-- **Alpha-invariance of a lambda type's realization.** -/
theorem TypeRealizes.lamType_of_one {W : World} {R : Reading V} {Δ θ d σ b D k β}
    {B : V → TypeShape CVal V} (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    (hD : TypeRealizes W Δ R θ d D) (hd : d.Fresh k) (hσ : σ.Fresh k)
    (hβ : InferD W Δ .io (σ.push (.rigidVar k d)) b β)
    (hB : ∀ x, x ∈ˢ D.meaning → TypeRealizes W Δ R (θ.bind k d x) β (B x)) :
    TypeRealizes W Δ R θ (.lamType d σ b) (.pi (.lamType d σ b) D.meaning B) := by
  have hΔ : ∀ π : Equiv.Perm Nat, Δ.rename π = Δ := fun π => Ctx.rename_rigidFree π hfr
  refine .rLamType (β := fun k' => β.rename (Equiv.swap k k'))
    (Bk := fun k' x => (B x).mapCode (CVal.rename (Equiv.swap k k'))) hD
    (fun k' hd' hσ' => ?_) (fun k' hd' hσ' x hx => ?_)
    (fun k' _ _ x _ => TypeShape.mapCode_equivalent _ _)
  · have := hβ.rename (Equiv.swap k k').injective
    rw [hΔ] at this
    simpa [Form.rename, CEnv.rename_swap_eq hσ hσ', CVal.rename_swap_eq hd hd'] using this
  · have h := (hB x hx).rename (Equiv.swap k k') hfr (θ.bind k' d x).rigid fun l ty ho =>
      swap_bind_rigid hσ hσ' hd hd' (hβ.occ hfr l ty ho)
    exact h

end Kernel.Proof.Nbe
