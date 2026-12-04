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

/-- **A reopened shape in its own frame.** A closed shape whose reading is convertible to `Pq.pi (Xq.pi Fq)`,
peeled at the reopening locals `oqs` and walked over its argument locals `args`, reads over a frame entrywise
convertible to `Pq`: the arguments bind as a telescope convertible over it to `Xq` and the family as a type
convertible to `Fq`. -/
theorem shape_reopen_read {L : LogicalWorld} {gs : Option inductive.Gadgets}
    (hG : ∀ g, gs = some g → GadgetsSound L g.unary.val g.binary.val)
    {sh : U32} {rsh : RawTerm} (hsh : RawTermDenotes L.nodes sh rsh) (hmbS : rsh.maxBound = 0)
    {S : Expr L.ζ L.ps.length 0}
    (hSD : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) sh S)
    (hSP : ExprProjTeleOK L.E L.B L.nodes sh S)
    {oqs args : List (U32 × RawTerm)} {a : Nat}
    {Pq : Metalean.Ctx L.ζ L.ps.length 0 (0 + ((oqs.map (·.1)).reverse).length)}
    {Xq : Metalean.Ctx L.ζ L.ps.length (0 + ((oqs.map (·.1)).reverse).length)
      (0 + ((oqs.map (·.1)).reverse).length + a)}
    {Fq : Expr L.ζ L.ps.length (0 + ((oqs.map (·.1)).reverse).length + a)}
    (hSEq : L.E[.nil] ⊢ S ≡ Pq.pi (Xq.pi Fq) typ)
    {rbM rbF : RawTerm} (hpeel : PeelRaw rsh oqs.length rbM) (hfp : FieldPeel gs rbM oqs args rbF)
    (ha : args.length = a) (hpw : (oqs ++ args).Pairwise (fun a b => a.1.val < b.1.val))
    (hloc : ∀ q ∈ args, ∃ h, RawTermDenotes L.nodes h q.2) :
    ∃ (Δq : Metalean.Ctx L.ζ L.ps.length 0 (0 + ((oqs.map (·.1)).reverse).length))
      (ΔA : Metalean.Ctx L.ζ L.ps.length (0 + ((oqs.map (·.1)).reverse).length)
        (0 + (((oqs ++ args).map (·.1)).reverse).length))
      (tF : Expr L.ζ L.ps.length (0 + (((oqs ++ args).map (·.1)).reverse).length))
      (hA : 0 + ((oqs.map (·.1)).reverse).length + a = 0 + (((oqs ++ args).map (·.1)).reverse).length),
      CtxEquiv L.E Δq Pq ∧ L.E[Δq] ⊢ ok ∧
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none)
        ((oqs.map (·.1)).reverse) (varTele Δq) args (((oqs ++ args).map (·.1)).reverse) ΔA (varTele (Δq ++ ΔA)) ∧
      L.E[Δq ++ ΔA] ⊢ ok ∧ CtxEquiv L.E (Δq ++ ΔA) (Δq ++ teleRecast rfl hA Xq) ∧
      L.E[Δq ++ ΔA] ⊢ tF ≡ exprRecast rfl hA Fq typ ∧ (∀ q ∈ args, q.2.maxBound = 0) ∧
      ∃ cEnd, RawTermDenotes L.nodes cEnd rbF ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Δq ++ ΔA)) (fun _ => none) cEnd tF ∧
        ExprProjTeleOK L.E L.B L.nodes cEnd tF := by
  have hlenM : ((oqs.map (·.1)).reverse).length = oqs.length := by simp
  obtain ⟨hpp, hlit⟩ := hpeel.toRawPiPeel
  obtain ⟨Δ, c', R', t', hR', hc', hdT, hpT, hSeq⟩ :=
    exprDenotes_peel .nil sh rsh S hsh hSD hSP ((oqs.map (·.1)).reverse).length
      (fun j hj => hlit j (by omega))
  rw [hlenM, hpp] at hR'
  cases hR'
  rw [Tele.nil_append] at hSeq hdT
  have hSeq' : S = Δ.pi t' := hSeq
  subst hSeq'
  obtain ⟨l, hl⟩ := hSEq.left
  obtain ⟨hΔok, -⟩ := Ctx.pi_isType_inv (Γ := .nil) Δ .nil hl
  rw [Tele.nil_append] at hΔok
  obtain ⟨hΔP, ht'⟩ := ctx_pi_inj L.hE hΔok hSEq
  have hmbM : rbM.maxBound ≤ oqs.length := by have := hpeel.maxBound_le; omega
  obtain ⟨clos', ΔA, tF, hclos', hbind, hokA, hpiA, hmbq, cEnd, hcR, hcD, hcP⟩ :=
    fieldPeel_read (k := 0) (φ₀ := fun _ => none) hG hfp ((oqs.map (·.1)).reverse) Δ c' t' rfl hpw
      (fun _ _ => rfl) hloc hΔok ht'.left hc' hmbM (by rw [liftFreeN_none']; exact hdT) hpT
  subst hclos'
  have hA : 0 + ((oqs.map (·.1)).reverse).length + a = 0 + (((oqs ++ args).map (·.1)).reverse).length := by
    simp [ha]; omega
  -- the opened telescope against the field's telescope
  have hpi2 : L.E[.nil] ⊢ (Δ ++ ΔA).pi tF ≡ (Δ ++ teleRecast rfl hA Xq).pi (exprRecast rfl hA Fq) typ := by
    refine hpiA.trans ?_
    rw [ctx_pi_append', pi_teleRecast]
    exact ctxEquiv_pi_typeEq L.hE hΔok (CtxEquiv.refl hΔok) ht'
  obtain ⟨hctx, htF⟩ := ctx_pi_inj L.hE hokA hpi2
  refine ⟨Δ, ΔA, tF, hA, hΔP, hΔok, hbind, hokA, hctx, htF, hmbq, cEnd, hcR, ?_, hcP⟩
  rw [liftFreeN_none'] at hcD; exact hcD

#print axioms shape_reopen_read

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

#print axioms BindRawDenotes.unstack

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

#print axioms exprDenotes_rename_base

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

#print axioms bindRaw_rename_base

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
    simp [indHeadSpec, Expr.subst]
  exact hbody ▸ hsat

#print axioms indHead_foldl_defeq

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

#print axioms family_spine_indices

/-- **A reopened shape over its reopening locals.** `shape_reopen_read` with the reopening locals read through the base
map rather than stacked: the arguments bind over the frame as a telescope convertible over it to `Xq`. -/
theorem shape_reopen_read_base {L : LogicalWorld} {gs : Option inductive.Gadgets}
    (hG : ∀ g, gs = some g → GadgetsSound L g.unary.val g.binary.val)
    {sh : U32} {rsh : RawTerm} (hsh : RawTermDenotes L.nodes sh rsh) (hmbS : rsh.maxBound = 0)
    {S : Expr L.ζ L.ps.length 0}
    (hSD : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) sh S)
    (hSP : ExprProjTeleOK L.E L.B L.nodes sh S)
    {oqs args : List (U32 × RawTerm)}
    {Pq : Metalean.Ctx L.ζ L.ps.length 0 (0 + ((oqs.map (·.1)).reverse).length)}
    {Xq : Metalean.Ctx L.ζ L.ps.length (0 + ((oqs.map (·.1)).reverse).length)
      (0 + ((oqs.map (·.1)).reverse).length + ((args.map (·.1)).reverse).length)}
    {Fq : Expr L.ζ L.ps.length (0 + ((oqs.map (·.1)).reverse).length + ((args.map (·.1)).reverse).length)}
    (hSEq : L.E[.nil] ⊢ S ≡ Pq.pi (Xq.pi Fq) typ)
    {rbM rbF : RawTerm} (hpeel : PeelRaw rsh oqs.length rbM) (hfp : FieldPeel gs rbM oqs args rbF)
    (hpw : (oqs ++ args).Pairwise (fun a b => a.1.val < b.1.val))
    (hloc : ∀ q ∈ args, ∃ h, RawTermDenotes L.nodes h q.2) :
    ∃ (Δq : Metalean.Ctx L.ζ L.ps.length 0 (0 + ((oqs.map (·.1)).reverse).length))
      (ΔA : Metalean.Ctx L.ζ L.ps.length (0 + ((oqs.map (·.1)).reverse).length)
        (0 + ((oqs.map (·.1)).reverse).length + ((args.map (·.1)).reverse).length))
      (tF : Expr L.ζ L.ps.length (0 + ((oqs.map (·.1)).reverse).length + ((args.map (·.1)).reverse).length)),
      CtxEquiv L.E Δq Pq ∧ L.E[Δq] ⊢ ok ∧
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup
        (extendFreeStack (k := 0) (fun _ => none) ((oqs.map (·.1)).reverse)) List.nil (varTele Δq) args
        ((args.map (·.1)).reverse) ΔA (varTele (Δq ++ ΔA)) ∧
      L.E[Δq ++ ΔA] ⊢ ok ∧ CtxEquiv L.E (Δq ++ ΔA) (Δq ++ Xq) ∧
      L.E[Δq ++ ΔA] ⊢ tF ≡ Fq typ ∧ (∀ q ∈ args, q.2.maxBound = 0) ∧
      ∃ cEnd, RawTermDenotes L.nodes cEnd rbF ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Δq ++ ΔA)) (fun _ => none) cEnd tF ∧
        ExprProjTeleOK L.E L.B L.nodes cEnd tF := by
  obtain ⟨Δq, ΔA, tF, hA, hΔP, hΔok, hbind, hokA, hctx, htF, hmbq, cEnd, hcR, hcD, hcP⟩ :=
    shape_reopen_read hG hsh hmbS hSD hSP hSEq hpeel hfp (by simp) hpw hloc
  have hC : ((oqs ++ args).map (·.1)).reverse = (args.map (·.1)).reverse ++ (oqs.map (·.1)).reverse := by simp
  have h₁ : 0 + ((List.nil : List U32) ++ (oqs.map (·.1)).reverse).length =
      0 + ((oqs.map (·.1)).reverse).length + (List.nil : List U32).length :=
    rfl
  have h₂ : 0 + (((oqs ++ args).map (·.1)).reverse).length =
      0 + ((oqs.map (·.1)).reverse).length + ((args.map (·.1)).reverse).length := by simp; omega
  obtain ⟨ΔA', hbind', heq⟩ := BindRawDenotes.unstack (L := L) (k := 0) (φ₀ := fun _ => none) ((oqs.map (·.1)).reverse)
    args List.nil ((args.map (fun q : U32 × RawTerm => q.1)).reverse)
    (((oqs ++ args).map (fun q : U32 × RawTerm => q.1)).reverse) Δq ΔA (varTele (Δq ++ ΔA)) h₁ h₂ hC
    hbind (fun q hq hm => by
      obtain ⟨p, hp, hpq⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
      have := (List.pairwise_append.mp hpw).2.2 p hp q hq
      rw [hpq] at this; exact Nat.lt_irrefl _ this)
  have hΔq : ctxRecast rfl h₁ Δq = Δq := rfl
  rw [hΔq] at hbind' heq
  rw [heq] at hbind'
  have hokA' : L.E[Δq ++ ΔA'] ⊢ ok := by rw [← heq]; exact ctxWF_recast h₂ hokA
  have hctx' := ctxEquiv_recast h₂ hctx
  rw [heq, ctxRecast_append (rfl : 0 + ((oqs.map (·.1)).reverse).length = _) h₂, teleRecast_trans] at hctx'
  have hcD' := exprDenotes_recast h₂ hcD
  rw [heq] at hcD'
  have htF' := typeEq_recast h₂ htF
  rw [heq, exprRecast_trans] at htF'
  refine ⟨Δq, ΔA', exprRecast rfl h₂ tF, hΔP, hΔok, hbind', hokA', hctx', htF', hmbq, cEnd, hcR, ?_,
    exprProjTeleOK_recast h₂ hcP⟩
  simpa using hcD'

#print axioms shape_reopen_read_base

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

/-- **A reopened shape's arguments in a minor premise's frame.** Arguments bound over a frame `Δq` (the reopening
locals read through the base map) as a telescope convertible over `Δq` to `Xq` bind over any frame `Γm` that `Δq`
renames into along a typed `ρ`, as a telescope convertible over `Γm` to `Xq` substituted along `ρ`. -/
theorem args_into_frame {L : LogicalWorld} {M K : Nat} {Δq : Metalean.Ctx L.ζ L.ps.length 0 M}
    {φq : U32 → Option (Var M)} {args : List (U32 × RawTerm)}
    {ΔA Xq : Metalean.Ctx L.ζ L.ps.length M (M + ((args.map (·.1)).reverse).length)}
    (hbind : BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φq List.nil (varTele Δq) args
      ((args.map (·.1)).reverse) ΔA (varTele (Δq ++ ΔA)))
    (hokA : L.E[Δq ++ ΔA] ⊢ ok) (hctx : CtxEquiv L.E (Δq ++ ΔA) (Δq ++ Xq))
    (hmbq : ∀ q ∈ args, q.2.maxBound = 0)
    {Γm : Metalean.Ctx L.ζ L.ps.length 0 K} (hΓm : L.E[Γm] ⊢ ok) (ρ : Ren M K)
    (hρ : L.E[Γm] ⊢ (fun v => Expr.var (ρ v) : Subst L.ζ L.ps.length M K) ⊣ Δq)
    {φm : U32 → Option (Var K)} (hφ : ∀ fv v, φq fv = some v → φm fv = some (ρ v))
    (hfr : ∀ q ∈ args, φm q.1 = none) :
    BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φm List.nil (varTele Γm) args
      ((args.map (·.1)).reverse) (Ctx.substN (fun v => Expr.var (ρ v)) ((args.map (·.1)).reverse).length ΔA)
      (varTele (Γm ++ Ctx.substN (fun v => Expr.var (ρ v)) ((args.map (·.1)).reverse).length ΔA)) ∧
    L.E[Γm ++ Ctx.substN (fun v => Expr.var (ρ v)) ((args.map (·.1)).reverse).length ΔA] ⊢ ok ∧
    CtxEquiv L.E (Γm ++ Ctx.substN (fun v => Expr.var (ρ v)) ((args.map (·.1)).reverse).length ΔA)
      (Γm ++ Ctx.substN (fun v => Expr.var (ρ v)) ((args.map (·.1)).reverse).length Xq) := by
  obtain ⟨Δ', hb⟩ := bindRaw_rename_base (Γ₁ := Δq) (Γ₂ := Γm) ρ hρ hφ args List.nil ((args.map (·.1)).reverse)
    .nil ΔA (varTele (Δq ++ ΔA)) hbind (by simpa using hokA) List.nodup_nil hmbq hfr
  rw [Tele.nil_append] at hb
  have hfin := eq_of_heq (BindRawDenotes.final_eq hb Γm rfl HEq.rfl)
  have hΔ' : Δ' = Ctx.substN (fun v => Expr.var (ρ v)) ((args.map (·.1)).reverse).length ΔA := by
    have h2 := congrArg LocalTele.toCtx hfin
    rw [varTele_toCtx, varTele_toCtx] at h2
    exact ctx_append_cancel_left Γm _ h2.symm
  subst hΔ'
  exact ⟨hb, (TeleWF.substitution hρ (teleWF_of_ok hokA)).appendCtxWF hΓm, ctxEquiv_substN hρ hΓm hctx hokA⟩

#print axioms args_into_frame

end Layered.Check
