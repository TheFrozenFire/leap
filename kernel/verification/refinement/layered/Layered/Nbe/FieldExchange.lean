import SessionTheory.Rows
import Metalean.Typing.InstLevel

/-!
# Field exchanges at a universe instance

A former row carries, for each of its constructors, the completed exchange between the written (public) field telescope of its decoration and the positional field telescope, stated at the block's own universe parameters (`Leap.SessionTheory.RowFieldExchange`). At any universe instance `ls` it gives the two well-formed contexts and the two typed renamings between them: the permutation's renaming from the positional telescope into the written one, and its inverse back. These are what a constructor head over the written fields needs (`ctorHeadSpec_wf_of_subst`).
-/

set_option autoImplicit false

open Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory

namespace Layered.Nbe

theorem substWFR_instLevel {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ ℓ' n m : Nat}
    {Γ₁ : Ctx ζ ℓ 0 n} {Γ₂ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}
    (h : SubstWFR E K Γ₁ Γ₂ σ) (ls : Param ℓ → Level ℓ') :
    SubstWFR E K Γ₁{ls} Γ₂{ls} σ{ls} := by
  intro v
  have := (h v).instLevel ls
  simpa [Ctx.get_instL] using this

theorem ctx_castEnd_instL {ζ : Sigs} {ℓ₁ ℓ₂ a b c : Nat} (ls : Param ℓ₁ → Level ℓ₂) (h : b = c)
    (Δ : Ctx ζ ℓ₁ a b) : (Δ.castEnd h){ls} = (Δ{ls}).castEnd h := by
  subst h; rfl

section Exchange

variable {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)} {dec : IndBlockDecor E η}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

theorem posFields_instL {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) :
    (posFields E η (.inl s) c){ls} = ((((E.get η).block.ctors s c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..)) := by
  unfold posFields
  rw [ctx_castEnd_instL, Env.allFieldTele_instL, Env.allFieldTele_inl]
  congr 2

theorem exchange_pub_wf (hex : RowFieldExchange E η dec (.inl s) c) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) :
    E[(E.get η).block.params{ls} ++ (dec.srcFields (.inl s) c){ls}] ⊢ ok := by
  obtain ⟨hpub, -⟩ := hex
  have := CtxWFR.instLevel ls hpub
  simpa using this

theorem exchange_pos_wf (hex : RowFieldExchange E η dec (.inl s) c) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) :
    E[(E.get η).block.params{ls} ++ ((((E.get η).block.ctors s c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..))] ⊢ ok := by
  obtain ⟨-, hpos, -⟩ := hex
  have := CtxWFR.instLevel ls hpos
  rw [Ctx.instL_append] at this
  convert this using 3
  exact (posFields_instL ls).symm

/-- The permutation's renaming is a typed substitution from the canonical field telescope into the written one. -/
theorem exchange_toSubst (hex : RowFieldExchange E η dec (.inl s) c) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) :
    E[(E.get η).block.params{ls} ++ (dec.srcFields (.inl s) c){ls}] ⊢ (dec.ctorPerm (.inl s) c).toSubst ⊣
      (E.get η).block.params{ls} ++ ((((E.get η).block.ctors s c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..)) := by
  obtain ⟨-, -, hsub, -⟩ := hex
  have := substWFR_instLevel hsub ls
  simp only [Ctx.instL_append] at this
  convert this using 2
  all_goals first
    | exact (posFields_instL ls).symm
    | (funext v
       by_cases hv : v.val < ι.nparams <;>
         simp [Perm.toSubst, Perm.toRen, hv, InstLevel.inst_apply, Expr.inst_var])

/-- The inverse renaming is a typed substitution from the written field telescope into the canonical one. -/
theorem exchange_invSubst (hex : RowFieldExchange E η dec (.inl s) c) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) :
    E[(E.get η).block.params{ls} ++ ((((E.get η).block.ctors s c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..))] ⊢ (dec.ctorPerm (.inl s) c).invSubst ⊣
      (E.get η).block.params{ls} ++ (dec.srcFields (.inl s) c){ls} := by
  obtain ⟨-, -, -, hsub, -⟩ := hex
  have := substWFR_instLevel hsub ls
  simp only [Ctx.instL_append] at this
  convert this using 2
  all_goals first
    | exact (posFields_instL ls).symm
    | (funext v
       by_cases hv : v.val < ι.nparams <;>
         simp [Perm.invSubst, Perm.invRen, hv, InstLevel.inst_apply, Expr.inst_var])

/-- A constructor head over the written fields of a former row's decoration is well-typed. -/
theorem ctorHeadSpec_wf_of_exchange (hE : EnvWF E) (hex : RowFieldExchange E η dec (.inl s) c) {ℓ : Nat}
    (ls : Fin ι.nlevels → Level ℓ) :
    let H := ctorHeadSpec E η s c ls (dec.ctorPerm (.inl s) c) (dec.srcFields (.inl s) c){ls}
    E[H.tele] ⊢ ok ∧ E[H.tele] ⊢ H.body : H.ret :=
  ctorHeadSpec_wf_of_subst hE (exchange_pub_wf hex ls) (exchange_toSubst hex ls)

/-- The exchange of a constructor with no fields: its written and positional field telescopes are both
empty, both renamings are the identity on the parameters, and its target indices are typed by the block. -/
theorem rowFieldExchange_arity_zero (hE : EnvWF E) (dec : IndBlockDecor E η) {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} (h0 : ι.allCtorArity (.inl s) c = 0) :
    RowFieldExchange E η dec (.inl s) c := by
  have hB := hE.inductiveWF η
  have hvar : ∀ v : Var (ι.nparams + ι.allCtorArity (.inl s) c), v.val < ι.nparams := fun v => by
    have := v.isLt; omega
  have hnf : (ι.ctors s c).nfields = 0 := by
    simp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at h0; omega
  have hsrc : dec.srcFields (.inl s) c = posFields E η (.inl s) c :=
    Ctx.ext _ _ fun p hp hp' => absurd hp' (by omega)
  have hpsTele : TeleWF E (fun _ => True) .nil (E.get η).block.params := hB.params
  have hΓp : E[(E.get η).block.params] ⊢ ok := by simpa using hpsTele.appendCtxWF .nil
  have hΓ : E[(E.get η).block.params ++ posFields E η (.inl s) c] ⊢ ok :=
    ((hB.allFieldTele (.inl s) c hΓp (fun q => by simpa using hΓp.var q)).castEnd _).appendCtxWF hΓp
  have hid : ∀ (σ : Subst ζ ι.nlevels (ι.nparams + ι.allCtorArity (.inl s) c) (ι.nparams + ι.allCtorArity (.inl s) c)),
      (∀ v, σ v = .var v) → σ = Subst.id := fun σ h => funext h
  have hsubId : SubstWFR E .all ((E.get η).block.params ++ posFields E η (.inl s) c)
      ((E.get η).block.params ++ posFields E η (.inl s) c) Subst.id := by
    intro v
    rw [Expr.subst_id]
    exact hΓ.var v
  unfold RowFieldExchange
  dsimp only
  rw [hsrc]
  have hpub : (fun v : Var (ι.nparams + ι.allCtorArity (.inl s) c) =>
      if h : v.val < ι.nparams then (Expr.var v : Expr ζ ι.nlevels (ι.nparams + ι.allCtorArity (.inl s) c))
      else .var ⟨ι.nparams + ((dec.ctorPerm (.inl s) c).toLean ⟨v.val - ι.nparams, by omega⟩).val,
        by have := ((dec.ctorPerm (.inl s) c).toLean ⟨v.val - ι.nparams, by omega⟩).isLt; omega⟩) = Subst.id :=
    hid _ fun v => dif_pos (hvar v)
  have hpos : (fun v : Var (ι.nparams + ι.allCtorArity (.inl s) c) =>
      if h : v.val < ι.nparams then (Expr.var v : Expr ζ ι.nlevels (ι.nparams + ι.allCtorArity (.inl s) c))
      else .var ⟨ι.nparams + ((dec.ctorPerm (.inl s) c).toMeta ⟨v.val - ι.nparams, by omega⟩).val,
        by have := ((dec.ctorPerm (.inl s) c).toMeta ⟨v.val - ι.nparams, by omega⟩).isLt; omega⟩) = Subst.id :=
    hid _ fun v => dif_pos (hvar v)
  rw [hpub, hpos]
  refine ⟨hΓ, hΓ, hsubId, hsubId, fun v => by simp, fun v => by simp, fun f => absurd f.isLt (by omega),
    fun k => ?_, fun q => absurd ((dec.ctorPerm (.inl s) c).toLean
      (ι.allCtorIhFieldPos (.inl s) c (publicIhCoreIdx dec (.inl s) c q))).isLt (by omega),
    fun q₁ q₂ _ => absurd ((dec.ctorPerm (.inl s) c).toLean
      (ι.allCtorIhFieldPos (.inl s) c (publicIhCoreIdx dec (.inl s) c q₁))).isLt (by omega)⟩
  -- the target index, read over the parameters and the (absent) fields, is typed by the block
  have hfds : ∀ (f₁ f₂ : Fin (ι.allCtorNfields (.inl s) c) → Expr ζ ι.nlevels (ι.nparams + ι.allCtorArity (.inl s) c)),
      f₁ = f₂ := fun f₁ f₂ => funext fun f => absurd f.isLt (by simp [IndSig.allCtorNfields]; omega)
  have hσ : E[(E.get η).block.params ++ posFields E η (.inl s) c] ⊢
      Fin.append (fun q : Fin ι.nparams => (.var ⟨q.val, by omega⟩ : Expr ζ ι.nlevels (ι.nparams + ι.allCtorArity (.inl s) c)))
        (fun f : Fin (ι.ctors s c).nfields => (.var ⟨ι.nparams + f.val, by omega⟩ : Expr ζ ι.nlevels _)) ⊣
      ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele){(Level.param : Fin ι.nlevels → Level ι.nlevels)} := by
    intro v
    have hv : v.val < ι.nparams := by have := v.isLt; omega
    have hva : Fin.append (fun q : Fin ι.nparams => (.var ⟨q.val, by omega⟩ : Expr ζ ι.nlevels (ι.nparams + ι.allCtorArity (.inl s) c)))
        (fun f : Fin (ι.ctors s c).nfields => (.var ⟨ι.nparams + f.val, by omega⟩ : Expr ζ ι.nlevels _)) v =
        .var ⟨v.val, by omega⟩ := by
      have : v = Fin.castAdd _ ⟨v.val, hv⟩ := Fin.ext rfl
      rw [this, Fin.append_left]
    rw [hva]
    have h := hΓ.var ⟨v.val, by omega⟩
    convert h using 1
    rw [Ctx.instL_param, Ctx.get_eq_entry_rename _ _ v.val v.isLt rfl,
      Ctx.get_eq_entry_rename _ _ v.val (by omega) rfl,
      Ctx.entry_append_left _ _ (Nat.zero_le _) hv, Ctx.entry_append_left _ _ (Nat.zero_le _) hv,
      Expr.rename_subst]
    congr 1
    funext w
    simp only [Subst.precomp, Fin.castLE]
    have : (⟨w.val, by omega⟩ : Var (ι.nparams + (ι.ctors s c).nfields)) =
        Fin.castAdd _ ⟨w.val, by omega⟩ := Fin.ext rfl
    rw [this, Fin.append_left]
  have hty := hB.targetIndex s c k hσ
  simp only [Ctx.instL_param] at hty
  refine ⟨⟨_, ?_⟩, ⟨_, ?_⟩⟩ <;>
  · rw [Expr.subst_id]
    convert hty using 2 <;> first | rfl | exact hfds _ _ | (funext q; rfl)

end Exchange

end Layered.Nbe
