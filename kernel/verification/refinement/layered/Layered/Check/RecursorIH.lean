import Layered.Check.RecursorMinor
import Layered.Check.ShapePerm

/-!
# A Recursor's Induction Hypotheses

The positivity check records each recursive field's shape: a Π over the constructor's earlier locals and the field's
own argument locals, ending in the application of a block family. A minor premise reopens the shape at its own
parameter and field locals, opens fresh argument locals, and binds the induction hypothesis over them: the motive at
the family's indices applied to the field at the arguments. When the shape's closed reading is convertible to the Π of
the constructor's parameters and earlier fields over the field's telescope and family, the arguments read as that
telescope and the family as that family, for any length of the telescope.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalTele ExprDenotes liftFree arenaCell UnivDenotes denoteCoord
    listToFinFun)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- **A reopened shape in its own frame.** A shape's body past the reopening locals `oqs`, whose reading over a frame
`Pq` is convertible to `Xq.pi Fq`, walked over its argument locals `args`, reads over `Pq`: the arguments bind as a
telescope convertible over it to `Xq` and the family as a type convertible to `Fq`. -/
theorem shape_reopen_read {L : LogicalWorld} {gs : Option inductive.Gadgets}
    (hG : ∀ g, gs = some g → GadgetsSound L g.unary.val g.binary.val)
    {oqs args : List (U32 × RawTerm)} {a : Nat}
    {Pq : Metalean.Ctx L.ζ L.ps.length 0 (0 + ((oqs.map (·.1)).reverse).length)}
    {Xq : Metalean.Ctx L.ζ L.ps.length (0 + ((oqs.map (·.1)).reverse).length)
      (0 + ((oqs.map (·.1)).reverse).length + a)}
    {Fq : Expr L.ζ L.ps.length (0 + ((oqs.map (·.1)).reverse).length + a)}
    {rbM rbF : RawTerm} (hmbM : rbM.maxBound ≤ oqs.length)
    {c' : U32} {T : Expr L.ζ L.ps.length (0 + ((oqs.map (·.1)).reverse).length)}
    (hc' : RawTermDenotes L.nodes c' rbM)
    (hcD : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Pq) (fun _ => none) c' T)
    (hcP : ExprProjTeleOK L.E L.B L.nodes c' T) (hPok : L.E[Pq] ⊢ ok) (hTEq : L.E[Pq] ⊢ T ≡ Xq.pi Fq typ)
    (hfp : FieldPeel gs rbM oqs args rbF)
    (ha : args.length = a) (hpw : (oqs ++ args).Pairwise (fun a b => a.1.val < b.1.val))
    (hloc : ∀ q ∈ args, ∃ h, RawTermDenotes L.nodes h q.2) :
    ∃ (ΔA : Metalean.Ctx L.ζ L.ps.length (0 + ((oqs.map (·.1)).reverse).length)
        (0 + (((oqs ++ args).map (·.1)).reverse).length))
      (tF : Expr L.ζ L.ps.length (0 + (((oqs ++ args).map (·.1)).reverse).length))
      (hA : 0 + ((oqs.map (·.1)).reverse).length + a = 0 + (((oqs ++ args).map (·.1)).reverse).length),
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none)
        ((oqs.map (·.1)).reverse) (varTele Pq) args (((oqs ++ args).map (·.1)).reverse) ΔA (varTele (Pq ++ ΔA)) ∧
      L.E[Pq ++ ΔA] ⊢ ok ∧ CtxEquiv L.E (Pq ++ ΔA) (Pq ++ teleRecast rfl hA Xq) ∧
      L.E[Pq ++ ΔA] ⊢ tF ≡ exprRecast rfl hA Fq typ ∧ (∀ q ∈ args, q.2.maxBound = 0) ∧
      ∃ cEnd, RawTermDenotes L.nodes cEnd rbF ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Pq ++ ΔA)) (fun _ => none) cEnd tF ∧
        ExprProjTeleOK L.E L.B L.nodes cEnd tF := by
  obtain ⟨clos', ΔA, tF, hclos', hbind, hokA, hpiA, hmbq, cEnd, hcR, hcD', hcP'⟩ :=
    fieldPeel_read (k := 0) (φ₀ := fun _ => none) hG hfp ((oqs.map (·.1)).reverse) Pq c' T rfl hpw
      (fun _ _ => rfl) hloc hPok hTEq.left hc' hmbM (by rw [liftFreeN_none']; exact hcD) hcP
  subst hclos'
  have hA : 0 + ((oqs.map (·.1)).reverse).length + a = 0 + (((oqs ++ args).map (·.1)).reverse).length := by
    simp [ha]; omega
  -- the opened telescope against the field's telescope
  have hpi2 : L.E[.nil] ⊢ (Pq ++ ΔA).pi tF ≡ (Pq ++ teleRecast rfl hA Xq).pi (exprRecast rfl hA Fq) typ := by
    refine hpiA.trans ?_
    rw [ctx_pi_append', pi_teleRecast]
    exact ctxEquiv_pi_typeEq L.hE hPok (CtxEquiv.refl hPok) hTEq
  obtain ⟨hctx, htF⟩ := ctx_pi_inj L.hE hokA hpi2
  refine ⟨ΔA, tF, hA, hbind, hokA, hctx, htF, hmbq, cEnd, hcR, ?_, hcP'⟩
  rw [liftFreeN_none'] at hcD'; exact hcD'


/-- Stacked locals over `S` read as locals stacked over a base that stacks `S`. -/
theorem extendFreeStack_unstack_cast {k : Nat} (φ₀ : U32 → Option (Var k)) (S clos : List U32)
    (h : k + (clos ++ S).length = k + S.length + clos.length) :
    (fun fv => (extendFreeStack φ₀ (clos ++ S) fv).map (Fin.cast h)) = extendFreeStack (extendFreeStack φ₀ S) clos := by
  funext fv
  rw [← extendFreeStack_append_cast φ₀ S clos h.symm fv, Option.map_map]
  cases extendFreeStack (extendFreeStack φ₀ S) clos fv <;> rfl

/-- **Unstacking a binder list.** A binder list read with the locals `clos ++ S` stacked reads with only `clos`
stacked over a base map that stacks `S`: the inverse of `BindRawDenotes.rebase`. -/
theorem BindRawDenotes.unstack {L : LogicalWorld} {k : Nat} {φ₀ : U32 → Option (Var k)} (S : List U32) :
    ∀ (qs : List (U32 × RawTerm)) (clos clos' C' : List U32)
      (Γ : Metalean.Ctx L.ζ L.ps.length 0 (k + (clos ++ S).length))
      (Δ : Metalean.Ctx L.ζ L.ps.length (k + (clos ++ S).length) (k + C'.length)) {m' : Nat}
      (Ξ' : LocalTele L.ζ L.ps.length (k + C'.length) m')
      (h₁ : k + (clos ++ S).length = k + S.length + clos.length)
      (h₂ : k + C'.length = k + S.length + clos'.length),
      C' = clos' ++ S →
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φ₀ (clos ++ S) (varTele Γ) qs C' Δ Ξ' →
      (∀ q ∈ qs, q.1 ∉ S) →
      ∃ Δ' : Metalean.Ctx L.ζ L.ps.length (k + S.length + clos.length) (k + S.length + clos'.length),
        BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (extendFreeStack φ₀ S) clos
          (varTele (ctxRecast rfl h₁ Γ)) qs clos' Δ' (varTele (ctxRecast rfl h₂ (Γ ++ Δ))) ∧
        ctxRecast rfl h₂ (Γ ++ Δ) = ctxRecast rfl h₁ Γ ++ Δ'
  | [], clos, clos', C', Γ, Δ, _, Ξ', h₁, h₂, hC, h, _ => by
    cases h
    obtain rfl := List.append_cancel_right hC
    exact ⟨.nil, .nil, rfl⟩
  | (xi, rT) :: rest, clos, clos', C', Γ, Δ, _, Ξ', h₁, h₂, hC, h, hqS => by
    cases h with
    | @cons _ _ _ _ _ _ ty A _ _ Δ_rest _ hxiFresh hxiNot hTyR hTyD hTyP hRest =>
    have hxS : xi ∉ S := hqS _ List.mem_cons_self
    have hxc : xi ∉ clos := fun hm => hxiNot (List.mem_append_left _ hm)
    have hφx : extendFreeStack φ₀ S xi = none := by
      rw [extendFreeStack_not_mem φ₀ S xi hxS, hxiFresh]; rfl
    have hA := exprDenotes_recast h₁ hTyD
    rw [extendFreeStack_unstack_cast φ₀ S clos h₁] at hA
    have h₁' : k + ((xi :: clos) ++ S).length = k + S.length + (xi :: clos).length := by
      simp; omega
    obtain ⟨Δ'r, hbR, heqR⟩ := BindRawDenotes.unstack S rest (xi :: clos) clos' C' (Γ.snoc A) Δ_rest Ξ' h₁' h₂ hC
      hRest (fun q hq => hqS q (List.mem_cons_of_mem _ hq))
    have hsn : ctxRecast rfl h₁' (Γ.snoc A) = (ctxRecast rfl h₁ Γ).snoc (exprRecast rfl h₁ A) :=
      ctxRecast_append_snoc h₁ h₁' Γ A
    have hassoc : Γ ++ ((Tele.nil.snoc A) ++ Δ_rest) = (Γ.snoc A) ++ Δ_rest := by
      rw [← Tele.append_assoc]; rfl
    refine ⟨Tele.append (Tele.nil.snoc (exprRecast rfl h₁ A)) Δ'r, ?_, ?_⟩
    · rw [hassoc]
      have hb : BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (extendFreeStack φ₀ S) (xi :: clos)
          (varTele (ctxRecast rfl h₁' (Γ.snoc A))) rest clos' Δ'r
          (varTele (ctxRecast rfl h₂ (Γ.snoc A ++ Δ_rest))) := hbR
      rw [hsn] at hb
      exact .cons hφx hxc hTyR hA (exprProjTeleOK_recast h₁ hTyP) hb
    · rw [hassoc]
      have he : ctxRecast rfl h₂ (Γ.snoc A ++ Δ_rest) = Tele.append (ctxRecast rfl h₁' (Γ.snoc A)) Δ'r := heqR
      rw [he, hsn]
      exact Tele.append_assoc (ctxRecast rfl h₁ Γ) (Tele.nil.snoc (exprRecast rfl h₁ A)) Δ'r


/-- **Renaming a reading's base.** A reading over `Γ₁ ++ Δ` of a term without loose bound variables reads over
`Γ₂` extended by `Δ` substituted along a typed renaming `ρ` of the base, as its renaming, under any free map that
sends the locals the reading maps to their renamed variables. -/
theorem exprDenotes_rename_base {L : LogicalWorld} {n₁ n₂ k : Nat} {Γ₁ : Metalean.Ctx L.ζ L.ps.length 0 n₁}
    {Γ₂ : Metalean.Ctx L.ζ L.ps.length 0 n₂} (ρ : Ren n₁ n₂)
    (hρ : L.E[Γ₂] ⊢ (fun v => Expr.var (ρ v) : Subst L.ζ L.ps.length n₁ n₂) ⊣ Γ₁)
    {Δ : Metalean.Ctx L.ζ L.ps.length n₁ (n₁ + k)}
    (hΔ : TeleWF L.E (fun _ => True) Γ₁ Δ) (hΓΔ : L.E[Γ₁ ++ Δ] ⊢ ok)
    {φ : U32 → Option (Var (n₁ + k))} {e : U32} {t : Expr L.ζ L.ps.length (n₁ + k)} {r : RawTerm}
    (hd : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Γ₁ ++ Δ)) φ e t)
    (hp : ExprProjTeleOK L.E L.B L.nodes e t) (hr : RawTermDenotes L.nodes e r) (hmb : r.maxBound = 0)
    (hty : ∃ T, L.E[Γ₁ ++ Δ] ⊢ t : T) {φ₂ : U32 → Option (Var (n₂ + k))}
    (hφ : ∀ fv v, φ fv = some v → φ₂ fv = some (ρ.liftN k v)) :
    ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup
      (varTele (Γ₂ ++ Ctx.substN (fun v => Expr.var (ρ v)) k Δ)) φ₂ e (t.rename (ρ.liftN k)) ∧
    ExprProjTeleOK L.E L.B L.nodes e (t.rename (ρ.liftN k)) := by
  have hσ : L.E[Γ₂ ++ Ctx.substN (fun v => Expr.var (ρ v)) k Δ] ⊢
      (Subst.liftN (fun v => Expr.var (ρ v)) k) ⊣ Γ₁ ++ Δ := SubstWF.liftN hΔ hρ
  refine exprDenotes_rename_ctx hd hp _ _ (ρ.liftN k) (Subst.liftN (fun v => Expr.var (ρ v)) k) 0 r hr (by omega)
    (Nat.zero_le _) (Nat.zero_le _) (fun i hi => absurd hi (Nat.not_lt_zero _)) hφ (fun v => ?_) ?_ ?_ ?_
  · rw [varTele_letSubst, varTele_letSubst, Expr.subst_id, Subst.liftN_vars]
    rfl
  · rw [varTele_toCtx, varTele_toCtx]; exact hσ
  · rw [varTele_toCtx]; exact hΓΔ
  · rw [varTele_toCtx, varTele_letSubst, Expr.subst_id]; exact hty


theorem ren_liftN_val {a n : Nat} (ρ : Ren a n) :
    ∀ (k : Nat) (v : Fin (a + k)),
      (ρ.liftN k v).val = if h : v.val < a then (ρ ⟨v.val, h⟩).val else n + (v.val - a)
  | 0, v => by simp [Ren.liftN]
  | k + 1, v => by
    cases v using Fin.lastCases with
    | last => simp [Ren.liftN, Ren.lift_last]
    | cast v =>
      rw [Ren.liftN, Ren.lift_castSucc, Fin.val_castSucc, ren_liftN_val ρ k v]
      simp

/-- **Renaming a binder list's base.** A binder list read over `Γ₁` extended by `Δpre`, its stacked locals
`clos` read through `φ₁`, reads over `Γ₂` extended by `Δpre` substituted along a typed renaming `ρ`, under any base
map `φ₂` sending `φ₁`'s locals to their renamed variables. -/
theorem bindRaw_rename_base {L : LogicalWorld} {n₁ n₂ : Nat} {Γ₁ : Metalean.Ctx L.ζ L.ps.length 0 n₁}
    {Γ₂ : Metalean.Ctx L.ζ L.ps.length 0 n₂} (ρ : Ren n₁ n₂)
    (hρ : L.E[Γ₂] ⊢ (fun v => Expr.var (ρ v) : Subst L.ζ L.ps.length n₁ n₂) ⊣ Γ₁)
    {φ₁ : U32 → Option (Var n₁)} {φ₂ : U32 → Option (Var n₂)}
    (hφ : ∀ fv v, φ₁ fv = some v → φ₂ fv = some (ρ v)) :
    ∀ (qs : List (U32 × RawTerm)) (clos clos' : List U32) (Δpre : Metalean.Ctx L.ζ L.ps.length n₁ (n₁ + clos.length))
      (Δ : Metalean.Ctx L.ζ L.ps.length (n₁ + clos.length) (n₁ + clos'.length)) {m' : Nat}
      (Ξ' : LocalTele L.ζ L.ps.length (n₁ + clos'.length) m'),
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φ₁ clos (varTele (Γ₁ ++ Δpre)) qs clos' Δ Ξ' →
      L.E[(Γ₁ ++ Δpre) ++ Δ] ⊢ ok → clos.Nodup →
      (∀ q ∈ qs, q.2.maxBound = 0) → (∀ q ∈ qs, φ₂ q.1 = none) →
      ∃ Δ' : Metalean.Ctx L.ζ L.ps.length (n₂ + clos.length) (n₂ + clos'.length),
        BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φ₂ clos
          (varTele (Γ₂ ++ Ctx.substN (fun v => Expr.var (ρ v)) clos.length Δpre)) qs clos' Δ'
          (varTele (Γ₂ ++ Ctx.substN (fun v => Expr.var (ρ v)) clos'.length (Δpre ++ Δ)))
  | [], clos, clos', Δpre, Δ, _, Ξ', h, _, _, _, _ => by
    cases h
    exact ⟨.nil, .nil⟩
  | (xi, rT) :: rest, clos, clos', Δpre, Δ, _, Ξ', h, hok, hnd, hmb, hfr => by
    cases h with
    | @cons _ _ _ _ _ _ ty A _ _ Δ_rest _ hxiFresh hxiNot hTyR hTyD hTyP hRest =>
    have hassoc : (Γ₁ ++ Δpre) ++ ((Tele.nil.snoc A) ++ Δ_rest) = ((Γ₁ ++ Δpre).snoc A) ++ Δ_rest := by
      rw [← Tele.append_assoc]; rfl
    rw [hassoc] at hok
    have hokA := ctxWF_append_left hok
    have hokP : L.E[Γ₁ ++ Δpre] ⊢ ok := ctxWF_append_left (Δ := Tele.nil.snoc A) hokA
    obtain ⟨u, hAu⟩ : ∃ u, L.E[Γ₁ ++ Δpre] ⊢ A : .sort u := by cases hokA with | snoc _ hA => exact hA
    have hφ' : ∀ fv v, extendFreeStack φ₁ clos fv = some v →
        extendFreeStack φ₂ clos fv = some (ρ.liftN clos.length v) := by
      intro fv v hv
      by_cases hm : fv ∈ clos
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
        rw [extendFreeStack_getElem φ₁ clos hnd j hj] at hv
        cases hv
        rw [extendFreeStack_getElem φ₂ clos hnd j hj]
        congr 1
        apply Fin.ext
        rw [ren_liftN_val]
        simp only
        split
        · omega
        · omega
      · rw [extendFreeStack_not_mem φ₁ clos fv hm] at hv
        rw [extendFreeStack_not_mem φ₂ clos fv hm]
        cases hP : φ₁ fv with
        | none => rw [hP] at hv; cases hv
        | some w =>
          rw [hP] at hv
          cases hv
          rw [hφ fv w hP]
          simp only [Option.map_some, Option.some.injEq]
          apply Fin.ext
          rw [ren_liftN_val]
          simp [w.isLt]
    obtain ⟨hA', hpA'⟩ := exprDenotes_rename_base (Δ := Δpre) ρ hρ (teleWF_of_ok hokP) hokP hTyD hTyP hTyR
      (hmb _ List.mem_cons_self) ⟨_, hAu⟩ hφ'
    have hσeq : A.subst (Subst.liftN (fun v => Expr.var (ρ v) : Subst L.ζ L.ps.length n₁ n₂) clos.length) =
        A.rename (ρ.liftN clos.length) := by
      rw [Subst.liftN_vars, Expr.subst_vars]
    obtain ⟨Δ'r, hbindR⟩ := bindRaw_rename_base ρ hρ hφ rest (xi :: clos) clos' (Δpre.snoc A) Δ_rest Ξ' hRest hok
      (List.nodup_cons.mpr ⟨hxiNot, hnd⟩) (fun q hq => hmb q (List.mem_cons_of_mem _ hq))
      (fun q hq => hfr q (List.mem_cons_of_mem _ hq))
    have hΞ : Ctx.substN (fun v => Expr.var (ρ v) : Subst L.ζ L.ps.length n₁ n₂) (xi :: clos).length (Δpre.snoc A) =
        (Ctx.substN (fun v => Expr.var (ρ v) : Subst L.ζ L.ps.length n₁ n₂) clos.length Δpre).snoc
          (A.rename (ρ.liftN clos.length)) := by
      rw [← hσeq]; rfl
    rw [hΞ] at hbindR
    have hΔeq : Δpre ++ ((Tele.nil.snoc A) ++ Δ_rest) = Δpre.snoc A ++ Δ_rest := by
      rw [← Tele.append_assoc]; rfl
    refine ⟨(Tele.nil.snoc (A.rename (ρ.liftN clos.length))) ++ Δ'r, ?_⟩
    rw [hΔeq]
    exact .cons (hfr _ List.mem_cons_self) hxiNot hTyR hA' hpA' hbindR


/-- **A typed family application.** The head of a family applied to a list of its parameters and indices,
when typed, is convertible at its type to the family at those arguments. -/
theorem indHead_foldl_defeq {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
    (args : List (Expr ζ ℓ n)) (hlen : args.length = ι.nparams + ι.nindices s) {T : Expr ζ ℓ n}
    (h : E[Γ] ⊢ args.foldl .app (indHeadSpec E η s ls).term.wkClosed : T) :
    E[Γ] ⊢ args.foldl .app (indHeadSpec E η s ls).term.wkClosed ≡
      .ind η s ls (fun p => args[p.val]'(by omega)) (fun i => args[ι.nparams + i.val]'(by omega)) : T := by
  have happ : args.foldl .app (indHeadSpec E η s ls).term.wkClosed =
      (indHeadSpec E η s ls).term.wkClosed.apps (fun i : Fin (ι.nparams + ι.nindices s) => args[i.val]'(by omega)) :=
    applyArgs_eq_apps _ args hlen
  rw [happ] at h ⊢
  have hsat := HeadSpec.term_saturate_defeq (indHeadSpec E η s ls) hE hΓ h
  have hbody : (indHeadSpec E η s ls).body.subst
      (fun i : Fin (ι.nparams + ι.nindices s) => args[i.val]'(by omega)) =
      .ind η s ls (fun p => args[p.val]'(by omega)) (fun i => args[ι.nparams + i.val]'(by omega)) := by
    rfl
  exact hbody ▸ hsat


/-- **A family application's indices.** A reading of a family constant applied to arguments, convertible to the
family `t` at indices `idx'`, reads its arguments past the parameters as terms convertible to `idx'`. -/
theorem family_spine_indices {L : LogicalWorld} {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    (hΓ : L.E[Γ] ⊢ ok) {φ : U32 → Option (Var n)} {e : U32} {r : RawTerm} {tF : Expr L.ζ L.ps.length n}
    (hr : RawTermDenotes L.nodes e r)
    (hd : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ e tF)
    (hp : ExprProjTeleOK L.E L.B L.nodes e tF)
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {t : Fin ι.nsorts} {ls : Fin ι.nlevels → Level L.ps.length}
    {ps' : Fin ι.nparams → Expr L.ζ L.ps.length n} {idx' : Fin (ι.nindices t) → Expr L.ζ L.ps.length n}
    (hT : L.E[Γ] ⊢ tF ≡ .ind η t ls ps' idx' typ)
    {nI : U32} {us : List U32} (hhead : (RawTerm.spine r).1 = .const nI us)
    (hlen : (RawTerm.spine r).2.length = ι.nparams + ι.nindices t)
    {occ : Occurrence} (hres : L.B.resolve nI = some occ) (hco : L.B.coord occ = some (.ind η t)) :
    ∃ (argHs : List U32) (args' : List (Expr L.ζ L.ps.length n)) (hargs : args'.length = ι.nparams + ι.nindices t),
      List.Forall₂ (RawTermDenotes L.nodes) argHs (RawTerm.spine r).2 ∧
      List.Forall₂ (ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ) argHs args' ∧
      List.Forall₂ (ExprProjTeleOK L.E L.B L.nodes) argHs args' ∧
      ∀ i : Fin (ι.nindices t), ∃ T, L.E[Γ] ⊢ args'[ι.nparams + i.val]'(by omega) ≡ idx' i : T := by
  obtain ⟨eH, h', argHs, args', heq, hrH, hdH, -, hfr, hfd, hfp⟩ := exprDenotes_spine_decomp r hr hd hp
  rw [hhead] at hrH
  cases hrH with
  | const hc =>
  have hinv : ∃ (lsL : List (Level L.ps.length)) (t₀ : Expr L.ζ L.ps.length 0),
      denoteCoord L.E L.B (.ind η t) lsL = some t₀ ∧ h' = t₀.wkClosed := by
    cases hdH with
    | const hc' hres' hco' _ hdt =>
      rw [hc] at hc'; cases hc'
      rw [hres] at hres'; cases hres'
      rw [hco] at hco'; cases hco'
      exact ⟨_, _, hdt, rfl⟩
    | _ => simp_all
  obtain ⟨lsL, t₀, hden, rfl⟩ := hinv
  simp only [denoteCoord, Option.map_eq_some_iff] at hden
  obtain ⟨lsF, -, rfl⟩ := hden
  have hargsLen : args'.length = ι.nparams + ι.nindices t := by
    rw [← hfd.length_eq, hfr.length_eq, hlen]
  obtain ⟨l, hl⟩ := hT.left
  rw [heq] at hl
  have hsat := indHead_foldl_defeq L.hE hΓ args' hargsLen hl
  have hind : L.E[Γ] ⊢ .ind η t lsF (fun p => args'[p.val]'(by omega)) (fun i => args'[ι.nparams + i.val]'(by omega))
      ≡ .ind η t ls ps' idx' typ :=
    (TypeEq.ofDefEq hsat.symm).trans (heq ▸ hT)
  obtain ⟨-, hidx⟩ := typeEq_ind_inj L.hE hΓ hind
  exact ⟨argHs, args', hargsLen, hfr, hfd, hfp, hidx⟩




/-- A binder list read over a variable frame ends at the frame extended by its telescope. -/
theorem BindRawDenotes.final_eq {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {k : Nat} {φ₀ : U32 → Option (Var k)}
    {m m' : Nat} {clos clos' : List U32} {Ξ : LocalTele ζ ps.length (k + clos.length) m}
    {xs : List (U32 × RawTerm)} {Δ : Metalean.Ctx ζ ps.length (k + clos.length) (k + clos'.length)}
    {Ξ' : LocalTele ζ ps.length (k + clos'.length) m'}
    (h : BindRawDenotes E K B nodes levels ps hnodup φ₀ clos Ξ xs clos' Δ Ξ') :
    ∀ (Γ : Metalean.Ctx ζ ps.length 0 (k + clos.length)), m = k + clos.length → HEq Ξ (varTele Γ) →
      HEq Ξ' (varTele (Γ ++ Δ)) := by
  induction h with
  | nil => intro Γ _ hΞ; exact hΞ
  | @cons m₀ _ _ Ξ _ _ _ A _ _ Δ_rest _ _ _ _ _ _ _ ih =>
    intro Γ hm hΞ
    subst hm
    have hΓ : Ξ = varTele Γ := eq_of_heq hΞ
    subst hΓ
    have h1 := ih (Γ.snoc A) (by simp only [List.length_cons]; omega) HEq.rfl
    have hassoc : Γ ++ ((Tele.nil.snoc A) ++ Δ_rest) = (Γ.snoc A) ++ Δ_rest := by
      rw [← Tele.append_assoc]; rfl
    rw [hassoc]; exact h1

/-- Context extension cancels on the left. -/
theorem ctx_append_cancel_left {ζ : Sigs} {ℓ n : Nat} (Γ : Metalean.Ctx ζ ℓ 0 n) {m : Nat}
    (Δ₁ : Metalean.Ctx ζ ℓ n m) : ∀ {Δ₂ : Metalean.Ctx ζ ℓ n m}, Γ ++ Δ₁ = Γ ++ Δ₂ → Δ₁ = Δ₂ := by
  induction Δ₁ with
  | nil =>
    intro Δ₂ _
    cases Δ₂ with
    | nil => rfl
    | snoc Δ₂ _ => exact absurd (Tele.le Δ₂) (by omega)
  | snoc Δ₁ A ih =>
    intro Δ₂ h
    cases Δ₂ with
    | nil => exact absurd (Tele.le Δ₁) (by omega)
    | snoc Δ₂ B =>
      have h' : (Γ ++ Δ₁).snoc A = (Γ ++ Δ₂).snoc B := h
      injection h' with _ h1 h2
      rw [ih h1, h2]



/-- A local found by `freeMapOfList` is the list's local at the found position. -/
theorem freeMapOfList_spec {k : Nat} {qs : List (U32 × RawTerm)} (hlen : qs.length = k) {fv : U32} {v : Var k}
    (h : freeMapOfList qs hlen fv = some v) : (qs[v.val]'(by omega)).1 = fv := by
  unfold freeMapOfList at h
  split at h
  · rename_i j hj
    split at h
    · cases h
      obtain ⟨_, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
      exact of_decide_eq_true hp
    · cases h
  · cases h

/-- Instantiating a term whose spine has a constant head leaves a spine with that head only if the term's own
spine has it. -/
theorem spine_const_of_substBlock (args : List RawTerm) (hargs : ∀ a ∈ args, ∃ fv, a = .free fv) (d : Nat)
    {n : U32} {us : List U32} :
    ∀ (r : RawTerm), (RawTerm.spine (r.substBlock args d)).1 = .const n us → (RawTerm.spine r).1 = .const n us
  | .app f a, h => by
    simp only [RawTerm.substBlock, RawTerm.spine] at h ⊢
    exact spine_const_of_substBlock args hargs d f h
  | .const _ _, h => by simpa [RawTerm.substBlock, RawTerm.spine] using h
  | .bound i, h => by
    simp only [RawTerm.substBlock] at h
    split at h
    · simp [RawTerm.spine] at h
    · split at h
      · rename_i hi
        obtain ⟨fv, hfv⟩ := hargs _ (List.getElem_mem (by omega : args.length - 1 - (i - d) < args.length))
        rw [hfv] at h; simp [RawTerm.shift, RawTerm.spine] at h
      · simp [RawTerm.spine] at h
  | .free _, h | .sort _, h | .natLit _, h | .strLit _, h | .lam _ _, h | .pi _ _, h
  | .letE _ _ _, h | .proj _ _ _, h => by simp [RawTerm.substBlock, RawTerm.spine] at h







theorem typeEq_wk_snoc' {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    (D : Expr ζ ℓ n) {t₁ t₂ : Expr ζ ℓ n} (h : E[Γ] ⊢ t₁ ≡ t₂ typ) :
    E[Γ.snoc D] ⊢ t₁.wk ≡ t₂.wk typ := by
  induction h using Relation.TransGen.trans_induction_on with
  | single d =>
    obtain ⟨u, d⟩ := d
    exact .ofDefEq (d.wk D)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Entrywise convertible contexts have convertible variable types. -/
theorem ctxEquiv_get_typeEq {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Metalean.Ctx ζ ℓ 0 n} (h : CtxEquiv E Γ₁ Γ₂) :
    ∀ v : Var n, E[Γ₁] ⊢ Γ₁.get v ≡ Γ₂.get v typ := by
  induction h with
  | nil => intro v; exact v.elim0
  | snoc hprev ht ih =>
    intro v
    cases v using Fin.lastCases with
    | last => simpa [Ctx.get] using typeEq_wk_snoc' _ ht
    | cast w => simpa [Ctx.get, Nat.ne_of_lt w.isLt] using typeEq_wk_snoc' _ (ih w)

theorem typeEq_ctxEquiv_toRight' {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ₁ Γ₂ : Metalean.Ctx ζ ℓ 0 n}
    (h : CtxEquiv E Γ₁ Γ₂) {t₁ t₂ : Expr ζ ℓ n} (ht : E[Γ₁] ⊢ t₁ ≡ t₂ typ) : E[Γ₂] ⊢ t₁ ≡ t₂ typ := by
  induction ht using Relation.TransGen.trans_induction_on with
  | single d => obtain ⟨u, d⟩ := d; exact .ofDefEq (ctxEquiv_toRight h d)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A substitution typed against a context is typed against any entrywise convertible one. -/
theorem substWF_of_ctxEquiv {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Δ P : Metalean.Ctx ζ ℓ 0 n}
    {Γ₂ : Metalean.Ctx ζ ℓ 0 m} (h : CtxEquiv E Δ P) {σ : Subst ζ ℓ n m} (hσ : E[Γ₂] ⊢ σ ⊣ P) :
    E[Γ₂] ⊢ σ ⊣ Δ := fun v => by
  have hg := typeEq_ctxEquiv_toRight' h (ctxEquiv_get_typeEq h v)
  have hs := TypeEq.substitution hσ hg
  exact hs.symm.conv (hσ v)


theorem foldl_app_rename {ζ : Sigs} {ℓ m n : Nat} (ρ : Ren m n) :
    ∀ (args : List (Expr ζ ℓ m)) (h : Expr ζ ℓ m),
      (args.foldl .app h).rename ρ = (args.map (·.rename ρ)).foldl .app (h.rename ρ)
  | [], _ => rfl
  | a :: rest, h => by
    simp only [List.foldl_cons, List.map_cons]
    rw [foldl_app_rename ρ rest (.app h a)]
    rfl

private theorem rename_bound_args_wk {ζ : Sigs} {ℓ n k : Nat} :
    (List.ofFn fun i : Fin k => (Expr.var (Fin.natAdd n i) : Expr ζ ℓ (n + k))).map
      (fun e => e.rename (Ren.wkFrom (n + k))) =
    List.ofFn fun i : Fin k => (Expr.var (Fin.natAdd n i.castSucc) : Expr ζ ℓ (n + k + 1)) := by
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  change Expr.var (Ren.wkFrom (n + k) (Fin.natAdd n i)) = Expr.var (Fin.natAdd n i.castSucc)
  exact congrArg Expr.var ((Ren.wkFrom_of_lt _ (Fin.isLt _)).trans (Fin.ext rfl))







end Layered.Check
