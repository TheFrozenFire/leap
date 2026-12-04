import Layered.Check.RecursorCanon

/-!
# A Recursor's Minor Premises Against the Public Ones

Each minor premise binds its constructor's fields, the induction hypotheses of its recursive fields, and returns the
motive at the constructor's target indices applied to the constructor. Read over the parameters and motives, it is
convertible to the public minor premise type `publicCaseType`.

Coverage restriction: a recursive field has an empty argument telescope (its type is the family applied to the
parameters and indices); `Acc`-like and infinitary families such as `Nat → T` fields are not covered.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalTele ExprDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell UnivDenotes listToFinFun
    publicRecrTele publicPrimaryCaseBinders publicAuxCaseBinders recrHeadSpecWithPerm publicCaseType
    publicCaseTele)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

theorem PeelRaw.toRawPiPeel {r r' : RawTerm} {n : Nat} (h : PeelRaw r n r') :
    rawPiPeel r n = some r' ∧ ∀ j < n, ∃ a b, rawPiPeel r j = some (.pi a b) := by
  induction h with
  | zero => exact ⟨by rename_i r; cases r <;> rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | @succ ra rb rbF m _ ih =>
    refine ⟨by simpa [Layered.Check.rawPiPeel] using ih.1, fun j hj => ?_⟩
    cases j with
    | zero => exact ⟨ra, rb, rfl⟩
    | succ j =>
      obtain ⟨a, b, hab⟩ := ih.2 j (by omega)
      exact ⟨a, b, by simpa [Layered.Check.rawPiPeel] using hab⟩

theorem PeelRaw.maxBound_le {r r' : RawTerm} {n : Nat} (h : PeelRaw r n r') : r'.maxBound ≤ r.maxBound + n := by
  induction h with
  | zero => omega
  | @succ ra rb rbF m _ ih =>
    simp only [RawTerm.maxBound]
    omega

/-- **A constructor's fields over the parameters and motives.** A constructor whose type reads as a type convertible to
`Π Pc, B` has its parameter-instantiated tail, at the handle the minor premise walk starts from, read over the
parameters `Δ1` extended by the motives `ΔM` as a type convertible to `B` weakened past the motives. -/
theorem ctor_base_read {L : LogicalWorld} {np : Nat} {Pc : Metalean.Ctx L.ζ L.ps.length 0 np}
    {B : Expr L.ζ L.ps.length np} {pqs : List (U32 × RawTerm)}
    (hn : np = 0 + ((pqs.map (·.1)).reverse).length)
    {Δ1 : Metalean.Ctx L.ζ L.ps.length 0 (0 + ((pqs.map (·.1)).reverse).length)} (hok1 : L.E[Δ1] ⊢ ok)
    (hΓP : CtxEquiv L.E Δ1 (ctxRecast rfl hn Pc)) {S : List U32}
    {ΔM : Metalean.Ctx L.ζ L.ps.length (0 + ((pqs.map (·.1)).reverse).length)
      (0 + (S ++ (pqs.map (·.1)).reverse).length)} (hok2 : L.E[Δ1 ++ ΔM] ⊢ ok)
    (hndP : (pqs.map (·.1)).Nodup) (hdisj : ∀ x ∈ S, x ∉ (pqs.map (·.1)).reverse)
    {ty : U32} {R rbP : RawTerm} {ty' : Expr L.ζ L.ps.length 0} (hR : RawTermDenotes L.nodes ty R)
    (hmb : R.maxBound = 0)
    (hd : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ty ty')
    (hpt : ExprProjTeleOK L.E L.B L.nodes ty ty') (hEq : L.E[.nil] ⊢ ty' ≡ Pc.pi B typ)
    (hpeel : PeelRaw R np rbP) {h : U32}
    (hh : RawTermDenotes L.nodes h (rbP.substBlock (pqs.map fun q => RawTerm.free q.1) 0)) :
    ∃ T : Expr L.ζ L.ps.length (0 + (S ++ (pqs.map (·.1)).reverse).length),
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Δ1 ++ ΔM))
        (extendFreeStack (k := 0) (fun _ => none) (S ++ (pqs.map (·.1)).reverse)) h T ∧
      ExprProjTeleOK L.E L.B L.nodes h T ∧
      L.E[Δ1 ++ ΔM] ⊢ T ≡ (exprRecast rfl hn B).rename (midRen (Tele.le ΔM) 0) typ := by
  obtain ⟨hpp, hlit⟩ := hpeel.toRawPiPeel
  have hEq' : L.E[.nil] ⊢ ty' ≡ (ctxRecast rfl hn Pc).pi (exprRecast rfl hn B) typ := by
    rw [pi_ctxRecast]; exact hEq
  obtain ⟨c', R', T, hR', hc', hdT, hpT, hTB⟩ := family_tail_read (k := np) (by omega) hR hd hpt hlit hEq' hΓP
  rw [hpp] at hR'
  cases hR'
  have hlenX : (pqs.map (·.1)).length = np := by simp at hn; simp; omega
  obtain ⟨hdO, hpO⟩ := exprDenotes_openFree_aux (k := 0) (fun _ => none) (pqs.map (·.1)) (fun _ _ => rfl) hndP
    hdT hpT 0 (by simp) (fun fv => by rw [liftFreeN_none']; rfl) hc'
    (by have := hpeel.maxBound_le; omega) (by rw [List.map_map]; exact hh)
  have hφO : (fun fv => (liftFreeN 0 (extendFreeStack (k := 0) (fun _ => none) (pqs.map (·.1)).reverse) fv).map
      (fun v => (⟨v.val, by have := revLen (pqs.map (·.1)); omega⟩ :
        Var (0 + ((pqs.map (·.1)).reverse).length)))) =
      extendFreeStack (k := 0) (fun _ => none) (pqs.map (·.1)).reverse := by
    funext fv
    simp only [liftFreeN]
    cases extendFreeStack (k := 0) (fun _ => none) (pqs.map (·.1)).reverse fv <;> rfl
  rw [hφO] at hdO
  obtain ⟨u, hu⟩ := hTB.left
  have hφ : ∀ fv v, extendFreeStack (k := 0) (fun _ => none) (pqs.map (·.1)).reverse fv = some v →
      extendFreeStack (k := 0) (fun _ => none) (S ++ (pqs.map (·.1)).reverse) fv =
        some (midRen (Tele.le ΔM) 0 v) := by
    intro fv v hv
    have hfc := mem_of_extendFreeStack_none hv
    rw [extendFreeStack_append_lift _ S _ (fun hm => hdisj fv hm hfc), hv]
    simp only [Option.map_some]
    congr 1
    unfold midRen
    split
    · rfl
    · rename_i hlt; exact absurd v.isLt (by omega)
  obtain ⟨hdW, hpW⟩ := exprDenotes_weaken_mid (X := ΔM) (Δ := .nil) (k := 0) hok2 .nil hok1 hdO hpO hh
    (by
      have hmbS := maxBound_substBlock_free (pqs.map (·.1)) rbP 0 (by have := hpeel.maxBound_le; simp at hlenX ⊢; omega)
      simp only [List.map_map, Function.comp_def] at hmbS
      exact Nat.le_zero.mp hmbS)
    ⟨_, hu⟩ hφ
  refine ⟨_, hdW, hpW, ?_⟩
  have hs := TypeEq.substitution (substWF_append_weaken Δ1 ΔM hok2) hTB
  rw [subst_emb_eq_rename (Tele.le ΔM), subst_emb_eq_rename (Tele.le ΔM)] at hs
  exact hs

#print axioms ctor_base_read

end Layered.Check
