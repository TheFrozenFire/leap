import Layered.Nbe.Sound.PreLemmas
import Metalean.Metatheory.SubjectReduction
import Metalean.Metatheory.Injectivity
import Metalean.Metatheory.Conversion
import Metalean.Typing.Inversion
import Metalean.Typing.InstLevel
import Metalean.Typing.TypeEq
import Metalean.Semantics.Inversion
import Metalean.Semantics.Interpretation
import Metalean.Semantics.Domain.Decoder.Stages

/-!
# Shared Metalean & Logical-World Helpers for Item 4

Shared lemmas over `WorldAgreesC`, `Below`, `LvlDenotes`, `CEnvRepOn`, `RepC`, `ExprDenotes`,
and `Metalean.Defeq` / `TypeEq` used by the Item 4 per-rule soundness proofs.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean CategoryTheory
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalTele denoteCoord litC litN litL litS
   StageOwnerOK splitFields ExprDenotes UnivDenotes RawUnivDenotes fixedSpellings)

namespace Layered.Nbe

/-! ### 1. `WorldAgreesC` Monotonicity and `NoLocals` -/

theorem WorldAgreesC.mono {W : World} {g : GenContextC} {K₁ K₂ : Std.U32 → Prop} {L : LogicalWorld}
    (hsub : ∀ c, K₁ c → CFootprint W g K₂ c) (h : WorldAgreesC W g K₂ L) :
    WorldAgreesC W g K₁ L where
  declSound := h.declSound
  resolvesSafeFoot := fun n d hfoot hd hs => h.resolvesSafeFoot n d (hfoot.mono hsub) hd hs
  spellingsAgree := h.spellingsAgree
  knownMatch := h.knownMatch
  nodesAgree := h.nodesAgree
  levelsAgree := h.levelsAgree
  reservedBuiltins := h.reservedBuiltins
  nativeSound := h.nativeSound

theorem WorldAgreesC.of_sub {W : World} {g : GenContextC} {K₁ K₂ : Std.U32 → Prop} {L : LogicalWorld}
    (hsub : ∀ c, K₁ c → K₂ c) (h : WorldAgreesC W g K₂ L) :
    WorldAgreesC W g K₁ L :=
  h.mono (fun _ hk => .ofKey (hsub _ hk))

theorem NoLocals.rescope {Δ : Ctx} {ps sc u pa} (h : NoLocals Δ) :
    NoLocals (Δ.rescope ps sc u pa) := h

/-! ### 2. `Below`, `RigidDomBelow`, and `extendRigid` -/

theorem CHead_and_CVal_Below_mono {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) :
    (∀ {v : CVal}, v.Below d₁ → v.Below d₂) ∧
    (∀ {h : CHead}, h.Below d₁ → h.Below d₂) ∧
    (∀ {σ : CEnv}, σ.Below d₁ → σ.Below d₂) := by
  have hv : ∀ {v : CVal}, v.Below d₁ → v.Below d₂ := by
    intro v hb
    refine @CVal.Below.rec d₁
      (fun v _ => v.Below d₂)
      (fun h _ => h.Below d₂)
      (fun σ _ => σ.Below d₂)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ v hb
    · intro h args _ _ ihh iha; exact .neutral ihh (fun a ha => iha a ha)
    · intro dom σ body _ ih; exact .lam ih
    · intro dom σ body _ ih; exact .pi ih
    · intro dom σ body _ _ ihd ihσ; exact .lamType ihd ihσ
    · intro u; exact .sort
    · intro n; exact .nat
    · intro e; exact .str
    · exact .unused
    · intro lvl ty hlt _ ih; exact .rigid (Nat.lt_of_lt_of_le hlt hle) ih
    · intro id idx ty val _ ih; exact .loc ih
    · intro n us cls; exact .const
    · intro o f r _ ih; exact .proj ih
    · intro s cs _ ih; exact .mk (fun a ha => ih a ha)
  have hh : ∀ {h : CHead}, h.Below d₁ → h.Below d₂ := by
    intro h hb
    cases hb with
    | rigid hlt hty => exact .rigid (Nat.lt_of_lt_of_le hlt hle) (hv hty)
    | loc hty => exact .loc (hv hty)
    | const => exact .const
    | proj hr => exact .proj (hv hr)
  have hσ : ∀ {σ : CEnv}, σ.Below d₁ → σ.Below d₂ := by
    intro σ hb
    cases hb with
    | mk hc => exact .mk (fun a ha => hv (hc a ha))
  exact ⟨hv, hh, hσ⟩

theorem CVal.Below.mono {v : CVal} {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) (h : v.Below d₁) : v.Below d₂ :=
  (CHead_and_CVal_Below_mono hle).1 h

theorem CHead.Below.mono {h : CHead} {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) (hb : h.Below d₁) : h.Below d₂ :=
  (CHead_and_CVal_Below_mono hle).2.1 hb

theorem CEnv.Below.mono {σ : CEnv} {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) (h : σ.Below d₁) : σ.Below d₂ :=
  (CHead_and_CVal_Below_mono hle).2.2 h

theorem CEnv.Below.push {σ : CEnv} {v : CVal} {d : Nat} (hσ : σ.Below d) (hv : v.Below d) :
    (σ.push v).Below d := by
  cases hσ with
  | mk hc =>
    refine .mk (fun a ha => ?_)
    rcases List.mem_cons.mp ha with h | h
    · cases h; exact hv
    · exact hc a h

theorem CEnv.Below.root {ps : List Std.U32} {us : List Lvl} {d : Nat} :
    (CEnv.root ps us).Below d :=
  .mk (fun _ ha => by cases ha)

theorem CVal.Below.rigidVar {k : Nat} {ty : CVal} (hty : ty.Below k) :
    (CVal.rigidVar k ty).Below (k + 1) :=
  .neutral (.rigid (Nat.lt_succ_self k) (hty.mono (Nat.le_succ k))) (fun _ ha => by cases ha)

theorem CVal.Below.of_named {W : World} {n us v} (h : W.Named n us v) {d : Nat} : v.Below d := by
  rcases h with ⟨cls, _, rfl⟩
  exact .neutral .const (fun _ ha => by cases ha)

theorem RigidDomBelow.mono {n : Nat} {β : Nat → Option (Var n)} {d₁ d₂ : Nat}
    (hle : d₁ ≤ d₂) (h : RigidDomBelow β d₁) : RigidDomBelow β d₂ :=
  fun lvl hne => Nat.lt_of_lt_of_le (h lvl hne) hle

theorem RigidDomBelow.extend {n : Nat} {β : Nat → Option (Var n)} {d : Nat}
    (h : RigidDomBelow β d) : RigidDomBelow (extendRigid β d) (d + 1) := by
  intro lvl hne
  by_cases heq : lvl = d
  · omega
  · simp only [extendRigid, heq, ↓reduceIte] at hne
    have hne' : β lvl ≠ none := by
      intro hnone; simp [hnone] at hne
    exact Nat.lt_succ_of_lt (h lvl hne')

theorem RigidDomBelow.restrict {n : Nat} {β : Nat → Option (Var n)} {k : Nat} :
    RigidDomBelow (restrictRigid β k) k := by
  intro lvl hne
  by_cases hlt : lvl < k
  · exact hlt
  · simp [restrictRigid, hlt] at hne

theorem restrictRigid_agree {n : Nat} (β : Nat → Option (Var n)) (k : Nat) :
    ∀ lvl < k, β lvl = restrictRigid β k lvl := by
  intro lvl hlt; simp [restrictRigid, hlt]

theorem extendRigid_agree_map {n : Nat} (β : Nat → Option (Var n)) (k : Nat) :
    ∀ lvl < k, (β lvl).map Fin.castSucc = extendRigid β k lvl := by
  intro lvl hlt
  have hne : lvl ≠ k := by omega
  simp [extendRigid, hne]

/-! ### 3. `LvlDenotes`, `RawUnivEval`, `UnivDenotes`, and `SubstDenotesC` -/

theorem AssignMatches.exists_assign {ps : List Std.U32} (hnd : ps.Nodup) (ν : Param ps.length → Nat) :
    ∃ φ : Assign, AssignMatches ps φ ν := by
  refine ⟨fun p =>
    match ps.idxOf? p with
    | some i => if h : i < ps.length then ν ⟨i, h⟩ else 0
    | none => 0, ?_⟩
  intro i
  have hidx : ps.idxOf? ps[i.val] = some i.val := by
    rw [List.idxOf?_eq_some_iff]
    refine ⟨i.isLt, rfl, ?_⟩
    intro j hj
    have hne : j ≠ i.val := by omega
    intro heq
    exact hne (by
      have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j, by omega⟩) (a₂ := i) heq
      exact congrArg Fin.val this)
  simp [hidx, i.isLt]

theorem LvlDenotes.unique {ps : List Std.U32} (hnd : ps.Nodup) {u : Lvl} {lv₁ lv₂ : Level ps.length}
    (h₁ : LvlDenotes ps u lv₁) (h₂ : LvlDenotes ps u lv₂) : lv₁ = lv₂ := by
  ext ν
  obtain ⟨φ, hφ⟩ := AssignMatches.exists_assign hnd ν
  rw [← h₁ ν φ hφ, h₂ ν φ hφ]

theorem LvlDenotes.eq_zero_of_zero {ps : List Std.U32} {u : Lvl}
    (h : LvlDenotes ps u .zero) : u = Lvl.zero := by
  funext φ
  have hm : AssignMatches ps φ (fun i => φ ps[i]) := fun _ => rfl
  simpa [Lvl.zero] using h (fun i => φ ps[i]) φ hm

theorem LvlDenotes.zero {ps : List Std.U32} : LvlDenotes ps Lvl.zero .zero :=
  fun _ _ _ => rfl

theorem LvlDenotes.succ {ps : List Std.U32} {u : Lvl} {lv : Level ps.length}
    (h : LvlDenotes ps u lv) : LvlDenotes ps u.succ lv.succ :=
  fun ν φ hφ => by simp [Lvl.succ, h ν φ hφ]

theorem LvlDenotes.max {ps : List Std.U32} {u v : Lvl} {lu lv : Level ps.length}
    (hu : LvlDenotes ps u lu) (hv : LvlDenotes ps v lv) : LvlDenotes ps (u.max v) (lu.max lv) :=
  fun ν φ hφ => by simp [Lvl.max, hu ν φ hφ, hv ν φ hφ]

theorem LvlDenotes.imax {ps : List Std.U32} {u v : Lvl} {lu lv : Level ps.length}
    (hu : LvlDenotes ps u lu) (hv : LvlDenotes ps v lv) : LvlDenotes ps (u.imax v) (lu.imax lv) := by
  intro ν φ hφ
  simp only [Lvl.imax, Level.eval_imax, Nat.imax, hu ν φ hφ, hv ν φ hφ]

theorem LvlDenotes.inst {ps₀ ps : List Std.U32} {u : Lvl} {s : Assign → Assign}
    {ls : Param ps₀.length → Level ps.length} {lv : Level ps₀.length}
    (hs : SubstDenotesC ps₀ ps s ls) (hu : LvlDenotes ps₀ u lv) :
    LvlDenotes ps (fun φ => u (s φ)) (lv{ls}) := by
  intro ν φ hφ
  rw [Level.eval_inst]
  exact hu (fun i => (ls i).eval ν) (s φ) (hs ν φ hφ)

theorem RawUnivEval.det {src : Nat → Option level_ast.Univ} {l : Std.U32} {u₁ u₂ : Lvl}
    (h₁ : RawUnivEval src l u₁) (h₂ : RawUnivEval src l u₂) : u₁ = u₂ := by
  induction h₁ generalizing u₂ with
  | zero hz => cases h₂ with | zero _ => rfl | _ => simp_all
  | param hp => cases h₂ with | param hp' => rw [hp] at hp'; cases hp'; rfl | _ => simp_all
  | succ hs _ ih =>
    cases h₂ with | succ hs' ha' => rw [hs] at hs'; cases hs'; rw [ih ha'] | _ => simp_all
  | max hm _ _ iha ihb =>
    cases h₂ with | max hm' ha' hb' => rw [hm] at hm'; cases hm'; rw [iha ha', ihb hb'] | _ => simp_all
  | imax hm _ _ iha ihb =>
    cases h₂ with | imax hm' ha' hb' => rw [hm] at hm'; cases hm'; rw [iha ha', ihb hb'] | _ => simp_all

theorem RawUnivDenotes_lvlDenotes {src : Nat → Option level_ast.Univ} {ps : List Std.U32}
    {hnd : ps.Nodup} {l : Std.U32} {r : RawLevel ps.length} {u : Lvl}
    (hd : RawUnivDenotes src ps hnd l r) (he : RawUnivEval src l u) :
    LvlDenotes ps u ⟦r⟧ := by
  induction hd generalizing u with
  | zero hz =>
    cases he with | zero _ => exact LvlDenotes.zero | _ => simp_all
  | @param l p i hp hi =>
    cases he with
    | param hp' =>
      rw [hp] at hp'; cases hp'
      intro ν φ hφ; rw [← hi]; exact hφ i
    | _ => simp_all
  | succ hs _ ih =>
    cases he with
    | succ hs' ha' => rw [hs] at hs'; cases hs'; exact (ih ha').succ
    | _ => simp_all
  | max hm _ _ iha ihb =>
    cases he with
    | max hm' ha' hb' => rw [hm] at hm'; cases hm'; exact (iha ha').max (ihb hb')
    | _ => simp_all
  | imax hm _ _ iha ihb =>
    cases he with
    | imax hm' ha' hb' => rw [hm] at hm'; cases hm'; exact (iha ha').imax (ihb hb')
    | _ => simp_all

theorem UnivDenotes_lvlDenotes {src : Nat → Option level_ast.Univ} {ps : List Std.U32}
    {hnd : ps.Nodup} {l : Std.U32} {lv : Level ps.length} {u : Lvl}
    (hd : UnivDenotes src ps hnd l lv) (he : RawUnivEval src l u) :
    LvlDenotes ps u lv := by
  rcases hd with ⟨r, hr, rfl⟩
  exact RawUnivDenotes_lvlDenotes hr he

theorem SubstDenotesC.id {ps : List Std.U32} : SubstDenotesC ps ps _root_.id Level.param :=
  fun _ _ hφ => hφ

theorem SubstDenotesC.root {ps₀ ps : List Std.U32} (hnd₀ : ps₀.Nodup)
    {us : List Lvl} {ls : List (Level ps.length)}
    (hlen : ls.length = ps₀.length) (hden : List.Forall₂ (LvlDenotes ps) us ls) :
    SubstDenotesC ps₀ ps (CEnv.root ps₀ us).subst (fun i => ls[i.val]'(by omega)) := by
  intro ν φ hφ i
  have hus : us.length = ps₀.length := hden.length_eq.trans hlen
  have hzip : ∀ (xs : List Std.U32) (ys : List Lvl) (_ : xs.Nodup) (j : Nat) (hj : j < xs.length)
      (hbl : ys.length = xs.length),
      (xs.zip ys).find? (fun p => p.1 == xs[j]'hj) = some (xs[j]'hj, ys[j]'(by omega)) := by
    intro xs
    induction xs with
    | nil => intro _ _ j hj _; cases hj
    | cons a xs ih =>
      intro ys hnd j hj hbl
      cases ys with
      | nil => cases hbl
      | cons b ys =>
        cases j with
        | zero => simp
        | succ j' =>
          have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
          have hne : (a == xs[j']'(Nat.lt_of_succ_lt_succ hj)) = false := by
            rw [beq_eq_false_iff_ne]
            intro heq; exact hna (heq ▸ List.getElem_mem _)
          simp only [List.zip_cons_cons, List.find?_cons, List.getElem_cons_succ, hne]
          exact ih ys hnd' j' (Nat.lt_of_succ_lt_succ hj) (Nat.succ.inj hbl)
  have hfound := hzip ps₀ us hnd₀ i.val i.isLt hus
  simp only [CEnv.root, CEnv.subst, substOf]
  have hfound' : (ps₀.zip us).find? (fun p => p.1 == ps₀[i]) = some (ps₀[i], us[i.val]'(by omega)) :=
    hfound
  rw [hfound']
  exact (List.forall₂_iff_get.mp hden).2 i.val (by omega) (by omega) ν φ hφ

/-! ### 4. `CEnvRepOn` and `RepC` Helpers -/

theorem CEnvRepOn.mono {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {β : Nat → Option (Var n)}
    {σ : CEnv} {ps₀ : List Std.U32} {hnd₀ : ps₀.Nodup} {k : Nat}
    {ls : Param ps₀.length → Level L.ps.length} {sub : Subst L.ζ L.ps.length k n}
    {sup₁ sup₂ : Nat → Prop} (himp : ∀ i, sup₂ i → sup₁ i)
    (h : CEnvRepOn W L Γ β σ ps₀ hnd₀ k ls sub sup₁) :
    CEnvRepOn W L Γ β σ ps₀ hnd₀ k ls sub sup₂ :=
  ⟨h.1, h.2.1, fun i hi hs => h.2.2 i hi (himp i hs)⟩

theorem CEnvRepOn.root {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {β : Nat → Option (Var n)}
    {ps₀ : List Std.U32} (hnd₀ : ps₀.Nodup) {us : List Lvl} {ls : List (Level L.ps.length)}
    (hlen : ls.length = ps₀.length) (hden : List.Forall₂ (LvlDenotes L.ps) us ls)
    (sup : Nat → Prop) :
    CEnvRepOn W L Γ β (CEnv.root ps₀ us) ps₀ hnd₀ 0 (fun i => ls[i.val]'(by omega)) Fin.elim0 sup :=
  ⟨SubstDenotesC.root hnd₀ hlen hden, fun v => Fin.elim0 v, fun _ hi _ => by cases hi⟩

theorem CEnvRepOn.push {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {β : Nat → Option (Var n)}
    {σ : CEnv} {ps₀ : List Std.U32} {hnd₀ : ps₀.Nodup} {k : Nat}
    {ls : Param ps₀.length → Level L.ps.length} {sub : Subst L.ζ L.ps.length k n}
    {sup : Nat → Prop} {a : CVal} {a' : Expr L.ζ L.ps.length n}
    (hσ : CEnvRepOn W L Γ β σ ps₀ hnd₀ k ls sub (fun i => sup (i + 1)))
    (ha : RepC W L Γ β a a') (hty : ∃ T, L.E[Γ] ⊢ a' : T) :
    CEnvRepOn W L Γ β (σ.push a) ps₀ hnd₀ (k + 1) ls (sub.extend a') sup := by
  refine ⟨hσ.1, ?_, ?_⟩
  · intro v
    cases v using Fin.lastCases with
    | last => simpa [Subst.extend] using hty
    | cast w => simpa [Subst.extend] using hσ.2.1 w
  · intro i hi hs
    cases i with
    | zero =>
      refine ⟨a, rfl, ?_⟩
      have hidx : (⟨k + 1 - 1 - 0, by omega⟩ : Fin (k + 1)) = Fin.last k := by ext; simp
      rw [hidx, Subst.extend_last]
      exact ha
    | succ j =>
      obtain ⟨v, hcell, hrep⟩ := hσ.2.2 j (Nat.lt_of_succ_lt_succ hi) hs
      refine ⟨v, hcell, ?_⟩
      have hidx : (⟨k + 1 - 1 - (j + 1), by omega⟩ : Fin (k + 1)) =
          Fin.castSucc ⟨k - 1 - j, by omega⟩ := by ext; simp; omega
      rw [hidx, Subst.extend_castSucc]
      exact hrep

theorem CEnvRepOn.push_unused {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {β : Nat → Option (Var n)}
    {σ : CEnv} {ps₀ : List Std.U32} {hnd₀ : ps₀.Nodup} {k : Nat}
    {ls : Param ps₀.length → Level L.ps.length} {sub : Subst L.ζ L.ps.length k n}
    {sup : Nat → Prop} {a : CVal} {a' : Expr L.ζ L.ps.length n}
    (h0 : ¬ sup 0)
    (hσ : CEnvRepOn W L Γ β σ ps₀ hnd₀ k ls sub (fun i => sup (i + 1)))
    (hty : ∃ T, L.E[Γ] ⊢ a' : T) :
    CEnvRepOn W L Γ β (σ.push a) ps₀ hnd₀ (k + 1) ls (sub.extend a') sup := by
  refine ⟨hσ.1, ?_, ?_⟩
  · intro v
    cases v using Fin.lastCases with
    | last => simpa [Subst.extend] using hty
    | cast w => simpa [Subst.extend] using hσ.2.1 w
  · intro i hi hs
    cases i with
    | zero => exact (h0 hs).elim
    | succ j =>
      obtain ⟨v, hcell, hrep⟩ := hσ.2.2 j (Nat.lt_of_succ_lt_succ hi) hs
      refine ⟨v, hcell, ?_⟩
      have hidx : (⟨k + 1 - 1 - (j + 1), by omega⟩ : Fin (k + 1)) =
          Fin.castSucc ⟨k - 1 - j, by omega⟩ := by ext; simp; omega
      rw [hidx, Subst.extend_castSucc]
      exact hrep

theorem RepC.wk_extendRigid {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {D : Expr L.ζ L.ps.length n}
    {β : Nat → Option (Var n)} {k : Nat} {v : CVal} {e : Expr L.ζ L.ps.length n}
    (hb : v.Below k) (hr : RepC W L Γ β v e) :
    RepC W L (Γ.snoc D) (extendRigid β k) v e.wk :=
  Sound.repC_frame L k (Γ.snoc D) (fun lvl => (β lvl).map Fin.castSucc) (extendRigid β k) v e.wk
    hb (extendRigid_agree_map β k) (Sound.repC_wk L Γ D β v e hr)

theorem RepC.rigidVar {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {D : Expr L.ζ L.ps.length n}
    {β : Nat → Option (Var n)} {k : Nat} {dx : CVal}
    (hdxB : dx.Below k) (hdx : RepC W L Γ β dx D) :
    RepC W L (Γ.snoc D) (extendRigid β k) (.rigidVar k dx) (.var (Fin.last n)) := by
  have hget : (Γ.snoc D).get (Fin.last n) = D.wk := by simp [Ctx.get]
  have hr : RepC W L (Γ.snoc D) (extendRigid β k) dx ((Γ.snoc D).get (Fin.last n)) := by
    rw [hget]; exact hdx.wk_extendRigid hdxB
  exact RepC.neutral (args' := List.nil) (.rigid (by simp [extendRigid]) hr) rfl (fun _ hi => by cases hi)

theorem CEnvRepOn.wk_snoc_rigid {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {D : Expr L.ζ L.ps.length n}
    {β : Nat → Option (Var n)} {σ : CEnv} {ps₀ : List Std.U32} {hnd₀ : ps₀.Nodup} {k : Nat}
    {ls : Param ps₀.length → Level L.ps.length} {sub : Subst L.ζ L.ps.length k n}
    {sup : Nat → Prop} {lvl : Nat} {dx : CVal}
    (hΓ : L.E[Γ.snoc D] ⊢ ok)
    (hσB : σ.Below lvl) (hdxB : dx.Below lvl) (hdx : RepC W L Γ β dx D)
    (hσ : CEnvRepOn W L Γ β σ ps₀ hnd₀ k ls sub (fun i => sup (i + 1))) :
    CEnvRepOn W L (Γ.snoc D) (extendRigid β lvl) (σ.push (.rigidVar lvl dx)) ps₀ hnd₀ (k + 1) ls
      sub.lift sup := by
  have hlift : sub.lift = Subst.extend (fun v => (sub v).wk) (.var (Fin.last n)) := by
    funext v
    cases v using Fin.lastCases with
    | last => simp [Subst.lift, Subst.extend]
    | cast w =>
      have hw : (w.castSucc : Fin (k + 1)).val < k := w.isLt
      simp [Subst.lift]
  rw [hlift]
  have hσw : CEnvRepOn W L (Γ.snoc D) (extendRigid β lvl) σ ps₀ hnd₀ k ls (fun v => (sub v).wk)
      (fun i => sup (i + 1)) := by
    refine ⟨hσ.1, fun v => let ⟨T, hT⟩ := hσ.2.1 v; ⟨T.wk, Defeq.wk D hT⟩, fun i hi hs => ?_⟩
    obtain ⟨v, hcell, hrep⟩ := hσ.2.2 i hi hs
    have hvB : v.Below lvl := by
      cases hσB with
      | @mk s cs hc =>
        simp only [CEnv.cell, CEnv.cells] at hcell
        cases hget : cs[i]? with
        | none => simp [hget] at hcell
        | some opt => simp [hget] at hcell; subst hcell; exact hc v (List.mem_of_getElem? hget)
    exact ⟨v, hcell, hrep.wk_extendRigid hvB⟩
  have hvar : L.E[Γ.snoc D] ⊢ .var (Fin.last n) : (Γ.snoc D).get (Fin.last n) :=
    hΓ.var (Fin.last n)
  exact hσw.push (RepC.rigidVar hdxB hdx) ⟨_, hvar⟩

end Layered.Nbe

namespace Layered.Nbe.Sound

/-! ### 5. `Metalean` Typing / Defeq Helpers -/

theorem Defeq.wkClosed_defeq {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {e₁ e₂ T : Expr ζ ℓ 0} (hΓ : E[Γ] ⊢ ok) (h : E[.nil] ⊢ e₁ ≡ e₂ : T) :
    E[Γ] ⊢ e₁.wkClosed ≡ e₂.wkClosed : T.wkClosed := by
  induction n with
  | zero =>
    cases Γ; exact h
  | succ m ih =>
    cases Γ with
    | snoc Γ' D =>
      have hΓ' : E[Γ'] ⊢ ok := by cases hΓ with | snoc h1 _ => exact h1
      exact Defeq.wk D (ih hΓ')

open CoherentShape Presheaf in
theorem TypeEq_sort_ne_forallE {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {u : Level ℓ} {D : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
    (h : E[Γ] ⊢ .sort u ≡ .forallE D B typ) : False := by
  have ⟨_, hr⟩ := h.right
  have ⟨⟨_, hD⟩, ⟨_, hB⟩⟩ := hr.forallE_inv
  have hp : piAtom (Ty.pairOfTyping (⟨Γ, hΓ⟩ : CtxCat E ℓ).as hD hB) ∈
      ((rawInterpret (CodeAssignment.piLimit E ℓ) (⟨Γ, hΓ⟩ : CtxCat E ℓ) (.forallE D B)).app _ (𝟙 _).op
        fun _ ↦ ⊥).app (𝟙 _) := by
    rw [rawInterpret_forallE _ hD hB, RawFamily.mem_piAtom_pi_value_iff]
    simp
  rw [← h.rawInterpret_eq hΓ hE, rawInterpret_sort, RawFamily.sort_value] at hp
  change piAtom _ ≤ sortAtom u at hp
  cases hp with
  | collapse hc => nomatch hc

theorem Defeq.not_lam_sort {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {D : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)} {u : Level ℓ}
    (h : E[Γ] ⊢ .lam D B : .sort u) : False := by
  have ⟨_, _, hteq⟩ := h.lam_inv hΓ
  exact TypeEq_sort_ne_forallE hE hΓ hteq

theorem Defeq.applySpine_head_congr {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    {h₁ h₂ T U : Expr ζ ℓ n} {sp : List (Expr ζ ℓ n)}
    (hh : E[Γ] ⊢ h₁ ≡ h₂ : T)
    (hty : E[Γ] ⊢ Metalean.Checker.Value.applySpine h₁ sp : U) :
    E[Γ] ⊢ Metalean.Checker.Value.applySpine h₁ sp ≡
      Metalean.Checker.Value.applySpine h₂ sp : U := by
  induction sp generalizing U with
  | nil => exact Defeq.retype hE hΓ hh hty
  | cons a rest ih =>
    simp only [Metalean.Checker.Value.applySpine] at hty ⊢
    obtain ⟨t₁, t', hf, ha, _⟩ := Defeq.app_inv hty
    have hrest := ih hf
    have ⟨_, hπTy⟩ := hrest.regular
    have ⟨⟨_, ht₁⟩, ⟨_, ht'⟩⟩ := Defeq.forallE_inv hπTy
    have happ := Defeq.appDF ht₁ ht' hrest ha (ht'.inst_congr ha)
    exact Defeq.retype hE hΓ happ hty

theorem Expr.inst_eq_subst_extend {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ (n + 1)) (a : Expr ζ ℓ n) :
    e.inst a = e.subst (Subst.id.extend a) := rfl

theorem Expr.subst_lift_inst {ζ : Sigs} {ℓ k n : Nat} (e : Expr ζ ℓ (k + 1))
    (sub : Subst ζ ℓ k n) (a : Expr ζ ℓ n) :
    (e.subst sub.lift).inst a = e.subst (sub.extend a) := by
  rw [Expr.inst_eq_subst_extend, Expr.subst_subst]
  congr 1
  funext v
  cases v using Fin.lastCases with
  | last => simp [Subst.comp, Subst.lift, Subst.extend]
  | cast w =>
    have hw : (w.castSucc : Fin (k + 1)).val < k := w.isLt
    simp only [Subst.comp, Subst.lift, hw, ↓reduceDIte, Expr.wk, Expr.wkFrom_subst,
      Subst.extend_castSucc]
    have hsub : (fun x : Var n => (Subst.id.extend a) (Ren.wkFrom n x)) = Subst.id := by
      funext x
      have hx : Ren.wkFrom n x = x.castSucc := by ext; simp [Ren.wkFrom, show x.val < n by omega]
      rw [hx, Subst.extend_castSucc]
    rw [hsub, Expr.subst_id]
    rfl

theorem Defeq.app_typed_congr {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {f₁ f₂ a₁ a₂ D : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
    (hf : E[Γ] ⊢ f₁ ≡ f₂ : .forallE D B) (ha : E[Γ] ⊢ a₁ ≡ a₂ : D) :
    E[Γ] ⊢ .app f₁ a₁ ≡ .app f₂ a₂ : B.inst a₁ := by
  have ⟨_, hπTy⟩ := hf.regular
  have ⟨⟨_, hD⟩, ⟨_, hB⟩⟩ := Defeq.forallE_inv hπTy
  exact Defeq.appDF hD hB hf ha (hB.inst_congr ha)

theorem Defeq.lam_eta_eq {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {D f : Expr ζ ℓ n} {B TB : Expr ζ ℓ (n + 1)}
    (hD : ∃ u, E[Γ] ⊢ D : .sort u)
    (hf : E[Γ] ⊢ f : .forallE D TB)
    (hbody : E[Γ.snoc D] ⊢ B ≡ .app f.wk (.var (Fin.last n)) : TB) :
    E[Γ] ⊢ .lam D B ≡ f : .forallE D TB := by
  obtain ⟨u₁, hDu⟩ := hD
  have ⟨u₂, hTB⟩ := hbody.regular
  have hlam : E[Γ] ⊢ .lam D B ≡ .lam D (.app f.wk (.var (Fin.last n))) : .forallE D TB :=
    Defeq.lamDF hDu hTB hTB hbody hbody
  have hDw : E[Γ.snoc D] ⊢ D.wk : .sort u₁ := Defeq.wk D hDu
  have hfw : E[Γ.snoc D] ⊢ f.wk : .forallE D.wk (TB.wkFrom n) := by
    have hw := Defeq.wk D hf
    simpa [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n)] using hw
  have heta : E[Γ] ⊢ .lam D (.app f.wk (.var (Fin.last n))) ≡ f : .forallE D TB :=
    Defeq.eta hDu hTB hDw hfw hf
  exact hlam.trans heta

theorem Expr.wkClosed_instL_subst {ζ : Sigs} {ℓ₁ ℓ₂ k n : Nat}
    (t : Expr ζ ℓ₁ 0) (ls : Param ℓ₁ → Level ℓ₂) (sub : Subst ζ ℓ₂ k n) :
    ((t.wkClosed (n := k)){ls}).subst sub = (t{ls}).wkClosed (n := n) := by
  rw [Expr.wkClosed_instL, Expr.wkClosed_subst]

private theorem publicCaseTele_instL {ζ : Sigs} (E : Env ζ) {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ₁ ℓ₂ n : Nat} (lsFun : Param ℓ₁ → Level ℓ₂)
    (ls : Fin ι.nlevels → Level ℓ₁)
    (ps : Fin ι.nparams → Expr ζ ℓ₁ n) (ms : ι.SortIdx → Expr ζ ℓ₁ n)
    (d : IndBlockDecor E η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (Leap.EndStatement.publicCaseTele E η ls ps ms d t c){lsFun} =
      Leap.EndStatement.publicCaseTele E η (fun i => (ls i){lsFun})
        (fun p => (ps p){lsFun}) (fun s => (ms s){lsFun}) d t c := by
  unfold Leap.EndStatement.publicCaseTele
  simp only [Metalean.Ctx.instL_append]
  congr 1
  · rw [Metalean.Ctx.instL_substN, Metalean.Ctx.instL_instL]
    rfl
  · rw [Metalean.Ctx.ofTypes_instL]
    congr 1
    funext k
    simp only [InstLevel.inst_tuple, Expr.instL_subst]
    congr 1
    · funext v; split <;> rfl
    · unfold Leap.EndStatement.allIhType
      cases t with
      | inl s₀ => exact Ctor.ihType_instL _ _ _ _ _ _ _
      | inr a => exact AuxCtor.ihType_instL _ _ _ _ _ _ _

private theorem publicCaseType_instL {ζ : Sigs} (E : Env ζ) {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ₁ ℓ₂ n : Nat} (lsFun : Param ℓ₁ → Level ℓ₂)
    (ls : Fin ι.nlevels → Level ℓ₁)
    (ps : Fin ι.nparams → Expr ζ ℓ₁ n) (ms : ι.SortIdx → Expr ζ ℓ₁ n)
    (d : IndBlockDecor E η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (Leap.EndStatement.publicCaseType E η ls ps ms d t c){lsFun} =
      Leap.EndStatement.publicCaseType E η (fun i => (ls i){lsFun})
        (fun p => (ps p){lsFun}) (fun s => (ms s){lsFun}) d t c := by
  unfold Leap.EndStatement.publicCaseType
  rw [Metalean.Ctx.pi_instL, publicCaseTele_instL]
  congr 1
  simp only [Expr.instL_app, Expr.instL_apps, Expr.wkN_instL]
  congr 1
  · congr 1
    funext i
    simp only [Env.allTargetIndex_instL, InstLevel.inst_tuple, Expr.wkN_instL, Expr.inst_var]
  · cases t with
    | inl s₀ =>
      simp only [Expr.inst_ctor, Expr.wkN_instL, Expr.inst_var, InstLevel.inst_tuple]
    | inr a =>
      simp only [Expr.inst_ctor, Expr.wkN_instL, Expr.inst_var, InstLevel.inst_tuple,
        Inductive.auxParams_instL]
      congr 1
      exact Inductive.auxLevels_instL (I := (E.get η).block) (a := a) (ls := ls) (ls' := lsFun)

private theorem publicRecrTele_instL {ζ : Sigs} (E : Env ζ) {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ₁ ℓ₂ : Nat} (s : ι.SortIdx)
    (ls : Fin ι.nlevels → Level ℓ₁) (l : Level ℓ₁) (d : IndBlockDecor E η)
    (lsFun : Param ℓ₁ → Level ℓ₂) :
    (Leap.EndStatement.publicRecrTele E η s ls l d){lsFun} =
      Leap.EndStatement.publicRecrTele E η s (fun i => (ls i){lsFun}) (l{lsFun}) d := by
  unfold Leap.EndStatement.publicRecrTele Env.primaryMotiveBinders Env.auxMotiveBinders
    Leap.EndStatement.publicPrimaryCaseBinders Leap.EndStatement.publicAuxCaseBinders
  change Tele.snoc (InstLevel.inst lsFun (_ : Metalean.Ctx ζ ℓ₁ 0 _)) _ = Tele.snoc _ _
  simp only [Metalean.Ctx.instL_append, Metalean.Ctx.instL_instL, Metalean.Ctx.ofTypes_instL,
    Env.allMotiveType_instL, Env.allIndexTele_instL, publicCaseType_instL,
    Inductive.sortType_instL, Expr.wkN_instL, Expr.inst_var, InstLevel.inst_tuple]
  refine congrArg (fun x => Tele.snoc x _) (congrArg (fun x => x ++ _) ?_)
  refine congrArg₂ (· ++ ·) (congrArg (fun x => _ ++ x) ?_) ?_
  · congr 1; funext tag; congr 1; funext t; cases t <;> rfl
  · congr 1; funext tag; congr 1; funext t; cases t <;> rfl

private theorem recrHeadSpecWithPerm_instL {ζ : Sigs} (E : Env ζ) {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ₁ ℓ₂ : Nat} (s : ι.SortIdx)
    (ls : Fin ι.nlevels → Level ℓ₁) (l : Level ℓ₁) (d : IndBlockDecor E η)
    (lsFun : Param ℓ₁ → Level ℓ₂) :
    (Leap.EndStatement.recrHeadSpecWithPerm E η s ls l d).instL lsFun =
      Leap.EndStatement.recrHeadSpecWithPerm E η s (fun i => (ls i){lsFun}) (l{lsFun}) d := by
  unfold Metalean.Checker.Value.HeadSpec.instL Leap.EndStatement.recrHeadSpecWithPerm
  dsimp only
  rw [publicRecrTele_instL]
  congr 1
  · simp only [Expr.inst_recr, Expr.inst_var, InstLevel.inst_tuple]
    congr 1
    funext t' c'
    rw [Metalean.Ctx.lam_instL, Env.allCaseTele_instL]
    simp only [Expr.instL_apps, Expr.inst_var, InstLevel.inst_tuple]
    rfl
  · simp only [IndSig.recrBody, Inductive.motiveResult_instL, Expr.inst_var, InstLevel.inst_tuple]

theorem denoteCoord_instL {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {ℓ₁ ℓ₂ : Nat} {rc : RoleCoord (ζ := ζ)}
    {ls : List (Level ℓ₁)} {t : Expr ζ ℓ₁ 0} (lsFun : Param ℓ₁ → Level ℓ₂)
    (h : denoteCoord E B rc ls = some t) :
    denoteCoord E B rc (ls.map (·{lsFun})) = some (t{lsFun}) := by
  cases rc with
  | const kind nl η =>
    simp only [denoteCoord, Leap.EndStatement.listToFinFun] at h ⊢
    split at h
    · rename_i hlen
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      simp only [List.length_map, hlen, ↓reduceDIte, Option.map_some,
        Expr.inst_const, InstLevel.inst_tuple, List.getElem_map]
    · cases h
  | ind η s =>
    simp only [denoteCoord, Leap.EndStatement.listToFinFun] at h ⊢
    split at h
    · rename_i hlen
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      simp only [List.length_map, hlen, ↓reduceDIte, Option.map_some, Option.some.injEq]
      rw [← Metalean.Checker.Value.HeadSpec.term_instL]
      congr 1
      unfold Metalean.Checker.Value.HeadSpec.instL Metalean.Checker.Value.indHeadSpec
      simp only [Metalean.Ctx.instL_instL, Expr.inst_ind, Expr.inst_sort, Expr.inst_var,
        Level.inst_inst, InstLevel.inst_tuple, List.getElem_map]
    · cases h
  | @ctor ι η s c =>
    unfold denoteCoord at h ⊢
    dsimp only at h ⊢
    cases hd : B.indDecor η with
    | none => simp [hd] at h
    | some d =>
      simp only [hd, Bind.bind, Option.bind, Pure.pure, Leap.EndStatement.listToFinFun] at h ⊢
      by_cases hlen : ls.length = ι.nlevels
      · simp only [hlen, ↓reduceDIte, List.length_map, Option.some.injEq] at h ⊢
        subst h
        rw [← Metalean.Checker.Value.HeadSpec.term_instL]
        congr 1
        unfold Metalean.Checker.Value.HeadSpec.instL Metalean.Checker.Value.ctorHeadSpec
        simp only [Metalean.Ctx.instL_append, Metalean.Ctx.instL_instL, Expr.inst_ctor, Expr.inst_ind,
          Expr.inst_var, Ctor.targetIndex_instL, InstLevel.inst_tuple, List.getElem_map]
      · simp [hlen] at h
  | @recr ι η s =>
    unfold denoteCoord at h ⊢
    dsimp only at h ⊢
    cases hd : B.indDecor η with
    | none => simp [hd] at h
    | some d =>
      simp only [hd, Bind.bind, Option.bind, Pure.pure] at h ⊢
      by_cases hop : d.onlyProp = true
      · simp only [hop, ↓reduceIte, Leap.EndStatement.listToFinFun] at h ⊢
        by_cases hlen : ls.length = ι.nlevels
        · simp only [hlen, ↓reduceDIte, List.length_map, Option.some.injEq] at h ⊢
          subst h
          rw [← Metalean.Checker.Value.HeadSpec.term_instL, recrHeadSpecWithPerm_instL]
          simp only [Level.inst_zero, List.getElem_map]
        · simp [hlen] at h
      · simp only [hop, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases ls with
        | nil => cases h
        | cons l rest =>
          simp only [List.map_cons, Leap.EndStatement.listToFinFun] at h ⊢
          by_cases hlen : rest.length = ι.nlevels
          · simp only [hlen, ↓reduceDIte, List.length_map, Option.some.injEq] at h ⊢
            subst h
            rw [← Metalean.Checker.Value.HeadSpec.term_instL, recrHeadSpecWithPerm_instL]
            simp only [List.getElem_map]
          · simp [hlen] at h
  | quotTy η =>
    cases ls with
    | nil => simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h
    | cons u rest =>
      cases rest with
      | cons _ _ => simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h
      | nil =>
        simp only [denoteCoord, Metalean.Checker.Value.quotHeadSpec, Option.map_some,
          Option.some.injEq, List.map] at h ⊢
        subst h
        rw [← Metalean.Checker.Value.HeadSpec.term_instL]
        rfl
  | quotMk η =>
    cases ls with
    | nil => simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h
    | cons u rest =>
      cases rest with
      | cons _ _ => simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h
      | nil =>
        simp only [denoteCoord, Metalean.Checker.Value.quotHeadSpec, Option.map_some,
          Option.some.injEq, List.map] at h ⊢
        subst h
        rw [← Metalean.Checker.Value.HeadSpec.term_instL]
        rfl
  | quotLift η =>
    cases ls with
    | nil => simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h
    | cons u rest =>
      cases rest with
      | nil => simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h
      | cons v rest2 =>
        cases rest2 with
        | cons _ _ => simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h
        | nil =>
          simp only [denoteCoord, Metalean.Checker.Value.quotHeadSpec, Option.map_some,
            Option.some.injEq, List.map] at h ⊢
          subst h
          rw [← Metalean.Checker.Value.HeadSpec.term_instL]
          congr 1
          have hv : (fun i : Fin 1 => Level.inst lsFun (![v] i)) = ![Level.inst lsFun v] := by
            funext i; match i with | ⟨0, _⟩ => rfl
          simp only [Metalean.Checker.Value.HeadSpec.instL, InstLevel.inst, Metalean.Ctx.instL,
            Tele.map, Quot.relType, Quot.compatType, Quot.eqApp, Expr.appList, List.foldl,
            Expr.instL, Expr.wk, Expr.wkFrom, Expr.rename, Expr.prop, hv,
            Fin.fun_vecCons, Fin.fun_vecEmpty]
          rfl
  | quotInd η =>
    cases ls with
    | nil => simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h
    | cons u rest =>
      cases rest with
      | cons _ _ => simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h
      | nil =>
        simp only [denoteCoord, Metalean.Checker.Value.quotHeadSpec, Option.map_some,
          Option.some.injEq, List.map] at h ⊢
        subst h
        rw [← Metalean.Checker.Value.HeadSpec.term_instL]
        rfl

end Layered.Nbe.Sound
