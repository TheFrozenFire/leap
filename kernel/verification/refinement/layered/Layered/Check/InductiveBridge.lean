import Layered.Check.InductiveSoundness
import Layered.Check.Ctors
import Layered.Check.RecursorRule
import Layered.Check.EnvGrow
import Layered.Check.Continuing
import Layered.Nbe.NbeSoundness
import Layered.Nbe.Sound.NatOpEquations
import LeapRefinement.EndStatement.Realizes

/-!
# Physical-to-Logical Inductive Bridge (`InductiveBridge`)

Connects the outer physical checker certificates (`Layered.Check.TypeFormers`,
`Layered.Check.Ctors`, `Layered.Check.Positive`, `Layered.Check.Unannotate`,
`Layered.Check.RecursorRule`) through `Layered.Check.Stage1Bridge`, `Layered.Check.FamAxBridge`,
and `Layered.Check.InductiveSoundness` to `Metalean` inductive block admission and post-admission
`WorldAgreesC` extension:

1. **`RawTerm` ↔ `CleanTerm` / `Avoids` / `ExprDenotes` / `ExprProjTeleOK` / `Unannotates`:**
   - `cleanTerm_of_noOcc_noFreeIn`: translates `HasOcc` (`¬ Occ`) + `Independent` (`¬ FreeIn`)
     directly into `Stage1Bridge.CleanTerm`.
   - `avoids_of_maxBound`: connects `RawTerm.maxBound` to `Nbe.Avoids`.
   - `exprDenotes_rawTerm_eq`, `exprDenotes_substOne_free`, `exprDenotes_close_free`,
     `exprDenotes_bindRaw`: syntactic identity of `ExprDenotes` + `ExprProjTeleOK` under opening
     (`.Bound ↦ .Free`) and closing (`.Free ↦ .Bound`, `bindRaw`).
   - `GadgetsSound`, `gadgetsSound_of_canonical`, `unannotates_defeq`: proves stripping canonical
     unary/binary type annotations (`outParam`, `semiOutParam`, `optParam`, `autoParam`) preserves
     `Metalean.Defeq`.
2. **`OpenedRun` → `LocalsOK` & `TeleSteps` / `FormerCert` → `E₀` `TeleWF`:**
   - `varTele`, `varMapOfLocals`, `localsOK_of_openedRun`, `localTableSubClosed_of_filter`:
     bridges checker locals into `LocalsOK` (via `localsOK_of_openLocals`) and constructs
     ordinary-only `LocalTableSubClosed` filters for `Stage1Bridge.replays_strengthen_stage1`.
   - `teleSteps_to_teleWF` & `formerCert_to_teleWF`: turns `TeleSteps` and `FormerCert` into
     `Metalean.TeleWF E₀` with closed `TypeEq` to `Δ.pi (.sort lv)`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalTele ExprDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell
    publicRuleRedexCtx publicRuleRedexRet publicRuleRedexPiType publicRuleSaturatedRedex
    recrHeadSpecWithPerm)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-! ### 1. `RawTerm` ↔ `CleanTerm` / `Avoids` / `ExprDenotes` / `Unannotates` Bridges -/

/-- No constant/projection owner from `names` occurs in `e` (`CTermNames`) when `¬ Occ` holds. -/
theorem ctermNames_not_mem_of_noOcc {nodes : Nat → Option expr_ast.Node}
    {names : List U32} {natOcc strOcc : Prop} {e : U32} {r : RawTerm}
    (hr : RawTermDenotes nodes e r) (hno : ¬ Occ names natOcc strOcc r) :
    ∀ c, CTermNames (fun u => nodes u.val) e c → c ∉ names := by
  intro c hc
  induction hc generalizing r with
  | const h1 =>
    cases hr <;> simp_all
    intro hm; exact hno (.const hm)
  | projOwner h1 =>
    cases hr <;> simp_all
    intro hm; exact hno (.projOwner hm)
  | projRecv h1 _ ih =>
    cases hr <;> simp_all
    exact ih ‹_› (fun ho => hno (.projS ho))
  | appL h1 _ ih =>
    cases hr <;> simp_all
    exact ih ‹_› (fun ho => hno (.appF ho))
  | appR h1 _ ih =>
    cases hr <;> simp_all
    exact ih ‹_› (fun ho => hno (.appA ho))
  | lamDom h1 _ ih =>
    cases hr <;> simp_all
    exact ih ‹_› (fun ho => hno (.lamT ho))
  | lamBody h1 _ ih =>
    cases hr <;> simp_all
    exact ih ‹_› (fun ho => hno (.lamB ho))
  | piDom h1 _ ih =>
    cases hr <;> simp_all
    exact ih ‹_› (fun ho => hno (.piT ho))
  | piBody h1 _ ih =>
    cases hr <;> simp_all
    exact ih ‹_› (fun ho => hno (.piB ho))
  | letTy h1 _ ih =>
    cases hr <;> simp_all
    exact ih ‹_› (fun ho => hno (.letT ho))
  | letVal h1 _ ih =>
    cases hr <;> simp_all
    exact ih ‹_› (fun ho => hno (.letV ho))
  | letBody h1 _ ih =>
    cases hr <;> simp_all
    exact ih ‹_› (fun ho => hno (.letB ho))

/-- No string literal occurs in `e` (`CTermHasStr`) when `strOcc` holds and `¬ Occ`. -/
theorem not_ctermHasStr_of_noOcc {nodes : Nat → Option expr_ast.Node}
    {names : List U32} {natOcc strOcc : Prop} {e : U32} {r : RawTerm}
    (hr : RawTermDenotes nodes e r) (hno : ¬ Occ names natOcc strOcc r) (hstr : strOcc) :
    ¬ CTermHasStr (fun u => nodes u.val) e := by
  intro hs
  induction hs generalizing r with
  | str h1 =>
    cases hr with
    | strLit h2 => exact hno (.strLit hstr)
    | _ => simp_all
  | projRecv h1 _ ih =>
    cases hr with
    | proj h2 h => rw [h1] at h2; cases h2; exact ih h (fun ho => hno (.projS ho))
    | _ => simp_all
  | appL h1 _ ih =>
    cases hr with
    | app h2 h _ => rw [h1] at h2; cases h2; exact ih h (fun ho => hno (.appF ho))
    | _ => simp_all
  | appR h1 _ ih =>
    cases hr with
    | app h2 _ h => rw [h1] at h2; cases h2; exact ih h (fun ho => hno (.appA ho))
    | _ => simp_all
  | lamDom h1 _ ih =>
    cases hr with
    | lam h2 h _ => rw [h1] at h2; cases h2; exact ih h (fun ho => hno (.lamT ho))
    | _ => simp_all
  | lamBody h1 _ ih =>
    cases hr with
    | lam h2 _ h => rw [h1] at h2; cases h2; exact ih h (fun ho => hno (.lamB ho))
    | _ => simp_all
  | piDom h1 _ ih =>
    cases hr with
    | pi h2 h _ => rw [h1] at h2; cases h2; exact ih h (fun ho => hno (.piT ho))
    | _ => simp_all
  | piBody h1 _ ih =>
    cases hr with
    | pi h2 _ h => rw [h1] at h2; cases h2; exact ih h (fun ho => hno (.piB ho))
    | _ => simp_all
  | letTy h1 _ ih =>
    cases hr with
    | letE h2 h _ _ => rw [h1] at h2; cases h2; exact ih h (fun ho => hno (.letT ho))
    | _ => simp_all
  | letVal h1 _ ih =>
    cases hr with
    | letE h2 _ h _ => rw [h1] at h2; cases h2; exact ih h (fun ho => hno (.letV ho))
    | _ => simp_all
  | letBody h1 _ ih =>
    cases hr with
    | letE h2 _ _ h => rw [h1] at h2; cases h2; exact ih h (fun ho => hno (.letB ho))
    | _ => simp_all

/-- Every `CTermFrees` index in `e` corresponds to a `FreeIn` occurrence in its `RawTerm`. -/
theorem freeIn_of_ctermFrees {nodes : Nat → Option expr_ast.Node} {e : U32} {r : RawTerm} {i : Nat}
    (hr : RawTermDenotes nodes e r) (hf : CTermFrees (fun u => nodes u.val) e i) :
    ∃ j : U32, j.val = i ∧ FreeIn j r := by
  induction hf generalizing r with
  | free h1 =>
    cases hr with
    | free h2 => rw [h1] at h2; cases h2; exact ⟨_, rfl, rfl⟩
    | _ => simp_all
  | projRecv h1 _ ih =>
    cases hr with
    | proj h2 h => rw [h1] at h2; cases h2; obtain ⟨j, hj, hfr⟩ := ih h; exact ⟨j, hj, hfr⟩
    | _ => simp_all
  | appL h1 _ ih =>
    cases hr with
    | app h2 h _ => rw [h1] at h2; cases h2; obtain ⟨j, hj, hfr⟩ := ih h; exact ⟨j, hj, .inl hfr⟩
    | _ => simp_all
  | appR h1 _ ih =>
    cases hr with
    | app h2 _ h => rw [h1] at h2; cases h2; obtain ⟨j, hj, hfr⟩ := ih h; exact ⟨j, hj, .inr hfr⟩
    | _ => simp_all
  | lamDom h1 _ ih =>
    cases hr with
    | lam h2 h _ => rw [h1] at h2; cases h2; obtain ⟨j, hj, hfr⟩ := ih h; exact ⟨j, hj, .inl hfr⟩
    | _ => simp_all
  | lamBody h1 _ ih =>
    cases hr with
    | lam h2 _ h => rw [h1] at h2; cases h2; obtain ⟨j, hj, hfr⟩ := ih h; exact ⟨j, hj, .inr hfr⟩
    | _ => simp_all
  | piDom h1 _ ih =>
    cases hr with
    | pi h2 h _ => rw [h1] at h2; cases h2; obtain ⟨j, hj, hfr⟩ := ih h; exact ⟨j, hj, .inl hfr⟩
    | _ => simp_all
  | piBody h1 _ ih =>
    cases hr with
    | pi h2 _ h => rw [h1] at h2; cases h2; obtain ⟨j, hj, hfr⟩ := ih h; exact ⟨j, hj, .inr hfr⟩
    | _ => simp_all
  | letTy h1 _ ih =>
    cases hr with
    | letE h2 h _ _ => rw [h1] at h2; cases h2; obtain ⟨j, hj, hfr⟩ := ih h; exact ⟨j, hj, .inl hfr⟩
    | _ => simp_all
  | letVal h1 _ ih =>
    cases hr with
    | letE h2 _ h _ => rw [h1] at h2; cases h2; obtain ⟨j, hj, hfr⟩ := ih h; exact ⟨j, hj, .inr (.inl hfr)⟩
    | _ => simp_all
  | letBody h1 _ ih =>
    cases hr with
    | letE h2 _ _ h => rw [h1] at h2; cases h2; obtain ⟨j, hj, hfr⟩ := ih h; exact ⟨j, hj, .inr (.inr hfr)⟩
    | _ => simp_all

/-- Direct bridge from `HasOcc` (`¬ Occ`) and `Independent` (`¬ FreeIn`) to
`Stage1Bridge.CleanTerm`. -/
theorem cleanTerm_of_noOcc_noFreeIn {W₀ : World} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    {nodes : Nat → Option expr_ast.Node} (hnd : ∀ u : U32, W₀.node u = nodes u.val)
    {names : List U32} (hS : ∀ c, S_new c = true → c ∈ names)
    {natOcc strOcc : Prop} (hStrSafe : ¬ strOcc → StringKnownClean W₀ S_new)
    {e : U32} {r : RawTerm} (hr : RawTermDenotes nodes e r)
    (hno : ¬ Occ names natOcc strOcc r)
    (hfree : ∀ j : U32, FreeIn j r → F_ok j.val) :
    CleanTerm W₀ S_new F_ok e := by
  have hfn : W₀.node = fun u => nodes u.val := funext hnd
  rw [CleanTerm, hfn]
  refine ⟨fun c hc => ?_, fun i hi => ?_, fun hstr => ?_⟩
  · cases hsc : S_new c with
    | false => rfl
    | true => exact (ctermNames_not_mem_of_noOcc hr hno c hc (hS c hsc)).elim
  · obtain ⟨j, rfl, hfr⟩ := freeIn_of_ctermFrees hr hi
    exact hfree j hfr
  · by_cases hs : strOcc
    · exact (not_ctermHasStr_of_noOcc hr hno hs hstr).elim
    · exact hStrSafe hs

/-- A `RawTerm` with `r.maxBound ≤ d` satisfies `Avoids W e i` for every `i ≥ d`. -/
theorem avoids_of_maxBound {W : World} {nodes : Nat → Option expr_ast.Node}
    (hnd : ∀ u : U32, W.node u = nodes u.val) {e : U32} {r : RawTerm}
    (hr : RawTermDenotes nodes e r) :
    ∀ {d i : Nat}, r.maxBound ≤ d → d ≤ i → Avoids W e i := by
  induction hr with
  | bound hc =>
    intro d i hmb hle
    exact .bound (by rw [hnd]; exact hc) (by simp only [RawTerm.maxBound] at hmb; omega)
  | free hc => intro _ _ _ _; exact .free (by rw [hnd]; exact hc)
  | sort hc => intro _ _ _ _; exact .sort (by rw [hnd]; exact hc)
  | const hc => intro _ _ _ _; exact .const (by rw [hnd]; exact hc)
  | natLit hc => intro _ _ _ _; exact .nat (by rw [hnd]; exact hc)
  | strLit hc => intro _ _ _ _; exact .str (by rw [hnd]; exact hc)
  | app hc _ _ ihf iha =>
    intro d i hmb hle
    simp only [RawTerm.maxBound, Nat.max_le] at hmb
    exact .app (by rw [hnd]; exact hc) (ihf hmb.1 hle) (iha hmb.2 hle)
  | lam hc _ _ iht ihb =>
    intro d i hmb hle
    simp only [RawTerm.maxBound, Nat.max_le] at hmb
    exact .lam (by rw [hnd]; exact hc) (iht hmb.1 hle) (ihb (d := d + 1) (by omega) (by omega))
  | pi hc _ _ iht ihb =>
    intro d i hmb hle
    simp only [RawTerm.maxBound, Nat.max_le] at hmb
    exact .pi (by rw [hnd]; exact hc) (iht hmb.1 hle) (ihb (d := d + 1) (by omega) (by omega))
  | letE hc _ _ _ iht ihv ihb =>
    intro d i hmb hle
    simp only [RawTerm.maxBound, Nat.max_le] at hmb
    exact .letE (by rw [hnd]; exact hc) (iht hmb.1 hle) (ihv hmb.2.1 hle)
      (ihb (d := d + 1) (by omega) (by omega))
  | proj hc _ ihs =>
    intro d i hmb hle
    exact .proj (by rw [hnd]; exact hc) (ihs hmb hle)

/-- Converse: if `Avoids W e i` holds for all `i ≥ d`, then `r.maxBound ≤ d`. -/
theorem maxBound_le_of_avoids {W : World} {nodes : Nat → Option expr_ast.Node}
    (hnd : ∀ u : U32, W.node u = nodes u.val) {e : U32} {r : RawTerm}
    (hr : RawTermDenotes nodes e r) :
    ∀ {d : Nat}, (∀ i, d ≤ i → Avoids W e i) → r.maxBound ≤ d := by
  induction hr with
  | bound hc =>
    rename_i e idx
    intro d hav
    by_contra hlt
    have hge : d ≤ idx.val := by simp only [RawTerm.maxBound] at hlt; omega
    have h1 := hav idx.val hge
    cases h1 with
    | bound h1 hne =>
      rw [hnd] at h1; rw [hc] at h1; cases h1; exact hne rfl
    | _ => rw [hnd] at *; simp_all
  | free _ | sort _ | const _ | natLit _ | strLit _ =>
    intro _ _; exact Nat.zero_le _
  | app hc _ _ ihf iha =>
    intro d hav
    simp only [RawTerm.maxBound, Nat.max_le]
    refine ⟨ihf (fun i hi => ?_), iha (fun i hi => ?_)⟩
    · cases hav i hi with
      | app h1 hf _ => rw [hnd] at h1; rw [hc] at h1; cases h1; exact hf
      | _ => rw [hnd] at *; simp_all
    · cases hav i hi with
      | app h1 _ ha => rw [hnd] at h1; rw [hc] at h1; cases h1; exact ha
      | _ => rw [hnd] at *; simp_all
  | lam hc _ _ iht ihb =>
    intro d hav
    simp only [RawTerm.maxBound, Nat.max_le]
    refine ⟨iht (fun i hi => ?_), ?_⟩
    · cases hav i hi with
      | lam h1 ht _ => rw [hnd] at h1; rw [hc] at h1; cases h1; exact ht
      | _ => rw [hnd] at *; simp_all
    · have hb := ihb (d := d + 1) (fun i hi => by
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        cases hav j (by omega) with
        | lam h1 _ hb => rw [hnd] at h1; rw [hc] at h1; cases h1; exact hb
        | _ => rw [hnd] at *; simp_all)
      omega
  | pi hc _ _ iht ihb =>
    intro d hav
    simp only [RawTerm.maxBound, Nat.max_le]
    refine ⟨iht (fun i hi => ?_), ?_⟩
    · cases hav i hi with
      | pi h1 ht _ => rw [hnd] at h1; rw [hc] at h1; cases h1; exact ht
      | _ => rw [hnd] at *; simp_all
    · have hb := ihb (d := d + 1) (fun i hi => by
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        cases hav j (by omega) with
        | pi h1 _ hb => rw [hnd] at h1; rw [hc] at h1; cases h1; exact hb
        | _ => rw [hnd] at *; simp_all)
      omega
  | letE hc _ _ _ iht ihv ihb =>
    intro d hav
    simp only [RawTerm.maxBound, Nat.max_le]
    refine ⟨iht (fun i hi => ?_), ihv (fun i hi => ?_), ?_⟩
    · cases hav i hi with
      | letE h1 ht _ _ => rw [hnd] at h1; rw [hc] at h1; cases h1; exact ht
      | _ => rw [hnd] at *; simp_all
    · cases hav i hi with
      | letE h1 _ hv _ => rw [hnd] at h1; rw [hc] at h1; cases h1; exact hv
      | _ => rw [hnd] at *; simp_all
    · have hb := ihb (d := d + 1) (fun i hi => by
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        cases hav j (by omega) with
        | letE h1 _ _ hb => rw [hnd] at h1; rw [hc] at h1; cases h1; exact hb
        | _ => rw [hnd] at *; simp_all)
      omega
  | proj hc _ ihs =>
    intro d hav
    exact ihs (fun i hi => by
      cases hav i hi with
      | proj h1 hs => rw [hnd] at h1; rw [hc] at h1; cases h1; exact hs
      | _ => rw [hnd] at *; simp_all)

/-! #### Exact `ExprDenotes` & `ExprProjTeleOK` Invariance under RawTerm Equality, Opening, and Closing -/

private theorem rtd_bound_inv {nodes : Nat → Option expr_ast.Node} {e : U32} {k : Nat}
    (h : RawTermDenotes nodes e (.bound k)) :
    ∃ idx : U32, nodes e.val = some (.Bound idx) ∧ idx.val = k := by
  generalize hr : RawTerm.bound k = r at h
  cases h with
  | bound hc => cases hr; exact ⟨_, hc, rfl⟩
  | _ => cases hr

private theorem rtd_const_inv {nodes : Nat → Option expr_ast.Node} {e nm : U32} {ls : List U32}
    (h : RawTermDenotes nodes e (.const nm ls)) :
    ∃ us, nodes e.val = some (.Const nm us) ∧ Leap.EndStatement.UniverseArgs.toList us = ls := by
  generalize hr : RawTerm.const nm ls = r at h
  cases h with
  | const hc => cases hr; exact ⟨_, hc, rfl⟩
  | _ => cases hr

private theorem rtd_natLit_inv {nodes : Nat → Option expr_ast.Node} {e : U32} {k : Nat}
    (h : RawTermDenotes nodes e (.natLit k)) :
    ∃ n, nodes e.val = some (.Nat n) ∧ n.val = k := by
  generalize hr : RawTerm.natLit k = r at h
  cases h with
  | natLit hc => cases hr; exact ⟨_, hc, rfl⟩
  | _ => cases hr

private theorem exprProjTeleOK_proj_inv {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {ℓ n : Nat}
    {e owner idx s : U32} {s' : Expr ζ ℓ n}
    {occ : Occurrence} {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)}
    {hi : IsEmpty (Fin (ι.nindices sSort))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {ps_raw : Fin ι.nparams → Expr ζ ℓ n}
    {fieldIdx : Fin (ι.ctors sSort c).nfields ⊕ Fin (ι.ctors sSort c).nrecFields}
    {dec : IndBlockDecor E η}
    (hc : nodes e.val = some (.Proj owner idx s))
    (hres : B.resolve owner = some occ) (hco : B.coord occ = some (.ind η sSort))
    (hdec : B.indDecor η = some dec)
    (hpt : ExprProjTeleOK E B nodes e
      (Metalean.Checker.Value.canonicalProjTerm E η (Head.here.map pre.sigs)
        sSort c hi ls v ps_raw fieldIdx s')) :
    ExprProjTeleOK E B nodes s s' ∧
    PropProjTelescopeOK E (pre := pre) η sSort c hi ls dec idx.val := by
  generalize hX : Metalean.Checker.Value.canonicalProjTerm E η (Head.here.map pre.sigs)
    sSort c hi ls v ps_raw fieldIdx s' = X at hpt
  cases hpt with
  | proj hcp hres2 hco2 hdec2 huniq2 _ _ hps hptok =>
    rw [hc] at hcp; cases hcp
    rw [hres] at hres2; cases hres2
    rw [hco] at hco2; cases hco2
    rw [hdec] at hdec2; cases hdec2
    have hcEq := huniq2 c; subst hcEq
    have hhiEq := Subsingleton.elim ‹IsEmpty (Fin (ι.nindices sSort))› hi; subst hhiEq
    unfold Metalean.Checker.Value.canonicalProjTerm Metalean.Checker.Value.derivedProjTerm at hX
    injection hX with _ _ _ _ hls _ _ _ _ _ hsEq
    subst hls; subst hsEq
    exact ⟨hps, hptok⟩
  | _ => rw [hc] at *; simp_all

/-- Two handles denoting the exact same `RawTerm` share the exact same `ExprDenotes` and
`ExprProjTeleOK` derivations. -/
theorem exprDenotes_rawTerm_eq {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {m k' : Nat} {Ξ' : LocalTele ζ ps.length k' m} {φ' : U32 → Option (Var k')}
    {r0 : RawTerm} {x y : U32} {X : Expr ζ ps.length k'}
    (hx : RawTermDenotes nodes x r0) (hy : RawTermDenotes nodes y r0)
    (hdx : ExprDenotes E K B nodes levels ps hnodup Ξ' φ' x X)
    (hpx : ExprProjTeleOK E B nodes x X) :
    ExprDenotes E K B nodes levels ps hnodup Ξ' φ' y X ∧
    ExprProjTeleOK E B nodes y X := by
  induction hdx generalizing r0 y with
  | @bound n m Ξ φ e idx hlt hc =>
    cases hx with
    | bound hc' =>
      rw [hc] at hc'; cases hc'
      obtain ⟨idx2, hc2, hval⟩ := rtd_bound_inv hy
      have hidx : idx2 = idx := UScalar.eq_of_val_eq hval
      subst hidx
      exact ⟨.bound hlt hc2, .bound hc2⟩
    | _ => simp_all
  | free hc hfv =>
    cases hx with
    | free hc' =>
      rw [hc] at hc'; cases hc'
      cases hy with | free hc2 => exact ⟨.free hc2 hfv, .free hc2⟩
    | _ => simp_all
  | sort hc hu =>
    cases hx with
    | sort hc' =>
      rw [hc] at hc'; cases hc'
      cases hy with | sort hc2 => exact ⟨.sort hc2 hu, .sort hc2⟩
    | _ => simp_all
  | const hc hres hco hls hdt =>
    cases hx with
    | const hc' =>
      rw [hc] at hc'; cases hc'
      obtain ⟨us2, hc2, hus2⟩ := rtd_const_inv hy
      exact ⟨.const hc2 hres hco (by rwa [hus2]) hdt, .const hc2⟩
    | _ => simp_all
  | app hc _ _ ihf iha =>
    cases hx with
    | app hc' hxf hxa =>
      rw [hc] at hc'; cases hc'
      cases hpx with
      | app hcp hpf hpa =>
        rw [hc] at hcp; cases hcp
        cases hy with | app hc2 hyf hya =>
        obtain ⟨df, pf⟩ := ihf hxf hyf hpf
        obtain ⟨da, pa⟩ := iha hxa hya hpa
        exact ⟨.app hc2 df da, .app hc2 pf pa⟩
      | _ => simp_all
    | _ => simp_all
  | lam hc _ _ iht ihb =>
    cases hx with
    | lam hc' hxt hxb =>
      rw [hc] at hc'; cases hc'
      cases hpx with
      | lam hcp hpt' hpb =>
        rw [hc] at hcp; cases hcp
        cases hy with | lam hc2 hyt hyb =>
        obtain ⟨dt, pt⟩ := iht hxt hyt hpt'
        obtain ⟨db, pb⟩ := ihb hxb hyb hpb
        exact ⟨.lam hc2 dt db, .lam hc2 pt pb⟩
      | _ => simp_all
    | _ => simp_all
  | pi hc _ _ iht ihb =>
    cases hx with
    | pi hc' hxt hxb =>
      rw [hc] at hc'; cases hc'
      cases hpx with
      | pi hcp hpt' hpb =>
        rw [hc] at hcp; cases hcp
        cases hy with | pi hc2 hyt hyb =>
        obtain ⟨dt, pt⟩ := iht hxt hyt hpt'
        obtain ⟨db, pb⟩ := ihb hxb hyb hpb
        exact ⟨.pi hc2 dt db, .pi hc2 pt pb⟩
      | _ => simp_all
    | _ => simp_all
  | letE hc _ _ _ iht ihv ihb =>
    cases hx with
    | letE hc' hxt hxv hxb =>
      rw [hc] at hc'; cases hc'
      cases hpx with
      | letE hcp hpt' hpv hpb =>
        rw [hc] at hcp; cases hcp
        cases hy with | letE hc2 hyt hyv hyb =>
        obtain ⟨dt, pt⟩ := iht hxt hyt hpt'
        obtain ⟨dv, pv⟩ := ihv hxv hyv hpv
        obtain ⟨db, pb⟩ := ihb hxb hyb hpb
        exact ⟨.letE hc2 dt dv db, .letE hc2 pt pv pb⟩
      | _ => simp_all
    | _ => simp_all
  | natLit hc hlit =>
    cases hx with
    | natLit hc' =>
      rw [hc] at hc'; cases hc'
      obtain ⟨k2, hc2, hval⟩ := rtd_natLit_inv hy
      exact ⟨.natLit hc2 (by rwa [hval]), .natLit hc2⟩
    | _ => simp_all
  | strLit hc hlit =>
    cases hx with
    | strLit hc' =>
      rw [hc] at hc'; cases hc'
      cases hy with | strLit hc2 => exact ⟨.strLit hc2 hlit, .strLit hc2⟩
    | _ => simp_all
  | proj hc hres hco hdec huniq hlt hfi _ hsty hok hgp ihs =>
    cases hx with
    | proj hc' hxs =>
      rw [hc] at hc'; cases hc'
      obtain ⟨hps, hptok⟩ := exprProjTeleOK_proj_inv hc hres hco hdec hpx
      cases hy with | proj hc2 hys =>
      obtain ⟨ds, ps'⟩ := ihs hxs hys hps
      exact ⟨.proj hc2 hres hco hdec huniq hlt hfi ds hsty hok hgp,
        .proj hc2 hres hco hdec huniq hlt hfi ps' hptok⟩
    | _ => simp_all

/-- Extend a free-variable map `φ : U32 → Option (Var n)` by binding `xi` to the newest variable
slot `⟨n, _⟩` (while lifting all existing entries via `Fin.castSucc`). -/
def extendFree {n : Nat} (φ : U32 → Option (Var n)) (xi : U32) : U32 → Option (Var (n + 1)) :=
  fun fv => if fv = xi then some ⟨n, Nat.lt_succ_self n⟩ else liftFree φ fv

/-- Iterate `liftFree` `d` times. -/
def liftFreeN : {n : Nat} → (d : Nat) → (U32 → Option (Var n)) → (U32 → Option (Var (n + d)))
  | _, 0, φ => φ
  | _, d + 1, φ => liftFree (liftFreeN d φ)

theorem liftFreeN_apply {n : Nat} (d : Nat) (φ : U32 → Option (Var n)) (fv : U32) :
    liftFreeN d φ fv = (φ fv).map (fun v => ⟨v.val, by omega⟩) := by
  induction d with
  | zero =>
    simp only [liftFreeN]
    cases h : φ fv <;> simp
  | succ d ih =>
    simp only [liftFreeN, liftFree, ih, Option.map_map]
    cases h : φ fv <;> simp

/-- Variable-only `LocalTele` built directly from a `Metalean.Ctx ζ ℓ 0 n`. -/
def varTele {ζ : Sigs} {ℓ : Nat} : {n : Nat} → Metalean.Ctx ζ ℓ 0 n → LocalTele ζ ℓ n n
  | 0, .nil => .nil
  | _ + 1, .snoc Γ A => (varTele Γ).snocVar A

theorem varTele_letSubst {ζ : Sigs} {ℓ : Nat} :
    ∀ {n : Nat} (Γ : Metalean.Ctx ζ ℓ 0 n), (varTele Γ).letSubst = Subst.id
  | 0, .nil => by funext v; exact v.elim0
  | _ + 1, .snoc Γ A => by
    simp only [varTele, LocalTele.letSubst, varTele_letSubst Γ]
    funext v
    cases v using Fin.lastCases <;> simp [Subst.id, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom]

theorem varTele_toCtx {ζ : Sigs} {ℓ : Nat} :
    ∀ {n : Nat} (Γ : Metalean.Ctx ζ ℓ 0 n), (varTele Γ).toCtx = Γ
  | 0, .nil => rfl
  | _ + 1, .snoc Γ A => by
    simp only [varTele, LocalTele.toCtx, varTele_toCtx Γ, varTele_letSubst Γ, Expr.subst_id]

private theorem exprDenotes_substOne_free_aux {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {k : Nat} (φ₀ : U32 → Option (Var k)) (xi : U32) (hfresh : φ₀ xi = none) :
    ∀ {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ : U32 → Option (Var n)}
      {e : U32} {e' : Expr ζ ps.length n},
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e e' →
      ExprProjTeleOK E B nodes e e' →
      ∀ (d : Nat) (hn : n = k + 1 + d),
      (∀ fv, φ fv = (liftFreeN d (liftFree φ₀) fv).map (fun v => ⟨v.val, by omega⟩)) →
      ∀ {rb : RawTerm} {e2 : U32},
      RawTermDenotes nodes e rb →
      rb.maxBound ≤ d + 1 →
      RawTermDenotes nodes e2 (rb.substOne (.free xi) d) →
      ExprDenotes E K B nodes levels ps hnodup Ξ
        (fun fv => (liftFreeN d (extendFree φ₀ xi) fv).map (fun v => ⟨v.val, by omega⟩)) e2 e' ∧
      ExprProjTeleOK E B nodes e2 e' := by
  intro n m Ξ φ e e' hden
  induction hden with
  | @bound n m Ξ φ e idx hlt hc =>
    intro _ d hn _ rb e2 hrb hmb he2
    cases hrb with
    | bound hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.maxBound] at hmb
      simp only [RawTerm.substOne, RawTerm.substBlock] at he2
      by_cases hltD : idx.val < d
      · simp only [hltD, ↓reduceIte] at he2
        obtain ⟨idx2, hc2, hval⟩ := rtd_bound_inv he2
        have hidx : idx2 = idx := UScalar.eq_of_val_eq hval
        subst hidx
        exact ⟨.bound hlt hc2, .bound hc2⟩
      · have heqD : idx.val = d := by omega
        simp only [heqD, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, List.length_singleton,
          Nat.zero_lt_one, ↓reduceDIte, List.getElem_cons_zero, RawTerm.shift] at he2
        cases he2 with | free hc2 =>
        have hmap : (liftFreeN d (extendFree φ₀ xi) xi).map (fun v => (⟨v.val, by omega⟩ : Var n)) =
            some ⟨n - 1 - idx.val, by omega⟩ := by
          rw [liftFreeN_apply]
          simp only [extendFree, ↓reduceIte, Option.map_some]
          exact congrArg some (Fin.ext (by dsimp; omega))
        exact ⟨.free hc2 hmap, .free hc2⟩
    | _ => simp_all
  | @free n m Ξ φ e fv v hc hfv =>
    intro _ d hn hφ rb e2 hrb _ he2
    cases hrb with
    | free hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substOne, RawTerm.substBlock] at he2
      cases he2 with | free hc2 =>
      have hne : fv ≠ xi := by
        intro heq; subst heq
        rw [hφ fv, liftFreeN_apply] at hfv
        simp [liftFree, hfresh] at hfv
      have hfv' : (liftFreeN d (extendFree φ₀ xi) fv).map (fun v => ⟨v.val, by omega⟩) = some v := by
        rw [← hfv, hφ fv, liftFreeN_apply, liftFreeN_apply]
        simp [extendFree, hne]
      exact ⟨.free hc2 hfv', .free hc2⟩
    | _ => simp_all
  | @sort n m Ξ φ e l u hc hu =>
    intro _ d _ _ rb e2 hrb _ he2
    cases hrb with
    | sort hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substOne, RawTerm.substBlock] at he2
      cases he2 with | sort hc2 => exact ⟨.sort hc2 hu, .sort hc2⟩
    | _ => simp_all
  | @const n m Ξ φ e cname us ls occ rc t hc hres hco hls hdt =>
    intro _ d _ _ rb e2 hrb _ he2
    cases hrb with
    | const hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substOne, RawTerm.substBlock] at he2
      obtain ⟨us2, hc2, hus2⟩ := rtd_const_inv he2
      exact ⟨.const hc2 hres hco (by rwa [hus2]) hdt, .const hc2⟩
    | _ => simp_all
  | @app n m Ξ φ e f a f' a' hc _ _ ihf iha =>
    intro hpt d hn hφ rb e2 hrb hmb he2
    cases hrb with
    | app hc' hrf hra =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | app hcp hptf hpta =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.maxBound, Nat.max_le] at hmb
        simp only [RawTerm.substOne, RawTerm.substBlock] at he2
        cases he2 with | app hc2 hf2 ha2 =>
        obtain ⟨df, pf⟩ := ihf hptf d hn hφ hrf hmb.1 hf2
        obtain ⟨da, pa⟩ := iha hpta d hn hφ hra hmb.2 ha2
        exact ⟨.app hc2 df da, .app hc2 pf pa⟩
      | _ => simp_all
    | _ => simp_all
  | @lam n m Ξ φ e t b t' b' hc _ _ iht ihb =>
    intro hpt d hn hφ rb e2 hrb hmb he2
    cases hrb with
    | lam hc' hrt hrb' =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | lam hcp hptt hptb =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.maxBound, Nat.max_le] at hmb
        simp only [RawTerm.substOne, RawTerm.substBlock] at he2
        cases he2 with | lam hc2 ht2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hptt d hn hφ hrt hmb.1 ht2
        have hφ' : ∀ fv, liftFree φ fv = (liftFreeN (d + 1) (liftFree φ₀) fv).map (fun v => ⟨v.val, by omega⟩) := by
          intro fv; simp only [liftFree, hφ fv, liftFreeN, Option.map_map]
          cases liftFreeN d (liftFree φ₀) fv <;> rfl
        obtain ⟨db, pb⟩ := ihb hptb (d + 1) (by omega) hφ' hrb' (by omega) hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (extendFree φ₀ xi) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (extendFree φ₀ xi) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases h : liftFreeN d (extendFree φ₀ xi) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.lam hc2 dt db, .lam hc2 pt pb⟩
      | _ => simp_all
    | _ => simp_all
  | @pi n m Ξ φ e t b t' b' hc _ _ iht ihb =>
    intro hpt d hn hφ rb e2 hrb hmb he2
    cases hrb with
    | pi hc' hrt hrb' =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | pi hcp hptt hptb =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.maxBound, Nat.max_le] at hmb
        simp only [RawTerm.substOne, RawTerm.substBlock] at he2
        cases he2 with | pi hc2 ht2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hptt d hn hφ hrt hmb.1 ht2
        have hφ' : ∀ fv, liftFree φ fv = (liftFreeN (d + 1) (liftFree φ₀) fv).map (fun v => ⟨v.val, by omega⟩) := by
          intro fv; simp only [liftFree, hφ fv, liftFreeN, Option.map_map]
          cases h : liftFreeN d (liftFree φ₀) fv <;> rfl
        obtain ⟨db, pb⟩ := ihb hptb (d + 1) (by omega) hφ' hrb' (by omega) hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (extendFree φ₀ xi) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (extendFree φ₀ xi) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases h : liftFreeN d (extendFree φ₀ xi) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.pi hc2 dt db, .pi hc2 pt pb⟩
      | _ => simp_all
    | _ => simp_all
  | @letE n m Ξ φ e t v b t' v' b' hc _ _ _ iht ihv ihb =>
    intro hpt d hn hφ rb e2 hrb hmb he2
    cases hrb with
    | letE hc' hrt hrv hrb' =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | letE hcp hptt hptv hptb =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.maxBound, Nat.max_le] at hmb
        simp only [RawTerm.substOne, RawTerm.substBlock] at he2
        cases he2 with | letE hc2 ht2 hv2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hptt d hn hφ hrt hmb.1 ht2
        obtain ⟨dv, pv⟩ := ihv hptv d hn hφ hrv hmb.2.1 hv2
        have hφ' : ∀ fv, liftFree φ fv = (liftFreeN (d + 1) (liftFree φ₀) fv).map (fun v => ⟨v.val, by omega⟩) := by
          intro fv; simp only [liftFree, hφ fv, liftFreeN, Option.map_map]
          cases h : liftFreeN d (liftFree φ₀) fv <;> rfl
        obtain ⟨db, pb⟩ := ihb hptb (d + 1) (by omega) hφ' hrb' (by omega) hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (extendFree φ₀ xi) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (extendFree φ₀ xi) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases h : liftFreeN d (extendFree φ₀ xi) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.letE hc2 dt dv db, .letE hc2 pt pv pb⟩
      | _ => simp_all
    | _ => simp_all
  | @natLit n m Ξ φ e kn t hc hlit =>
    intro _ d _ _ rb e2 hrb _ he2
    cases hrb with
    | natLit hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substOne, RawTerm.substBlock] at he2
      obtain ⟨k2, hc2, hval⟩ := rtd_natLit_inv he2
      exact ⟨.natLit hc2 (by rwa [hval]), .natLit hc2⟩
    | _ => simp_all
  | @strLit n m Ξ φ e s t hc hlit =>
    intro _ d _ _ rb e2 hrb _ he2
    cases hrb with
    | strLit hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substOne, RawTerm.substBlock] at he2
      cases he2 with | strLit hc2 => exact ⟨.strLit hc2 hlit, .strLit hc2⟩
    | _ => simp_all
  | @proj ι η n m Ξ φ e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx dec
      hc hres hco hdec huniq hlt hfi _ hsty hok hgp ihs =>
    intro hpt d hn hφ rb e2 hrb hmb he2
    cases hrb with
    | proj hc' hrs =>
      rw [hc] at hc'; cases hc'
      obtain ⟨hpts, hptok⟩ := exprProjTeleOK_proj_inv hc hres hco hdec hpt
      simp only [RawTerm.maxBound] at hmb
      simp only [RawTerm.substOne, RawTerm.substBlock] at he2
      cases he2 with | proj hc2 hs2 =>
      obtain ⟨ds, ps'⟩ := ihs hpts d hn hφ hrs hmb hs2
      exact ⟨.proj hc2 hres hco hdec huniq hlt hfi ds hsty hok hgp,
        .proj hc2 hres hco hdec huniq hlt hfi ps' hptok⟩
    | _ => simp_all

/-- **Opening invariance (`RawTerm.substOne (.free xi) 0`):** substituting a fresh free variable
`xi` for `Bound 0` in the body `b` of a binder yields the **exact same** `Metalean.Expr` `b'`
under `extendFree φ xi` (preserving both `ExprDenotes` and `ExprProjTeleOK`). -/
theorem exprDenotes_substOne_free {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {k m : Nat} {Ξ : LocalTele ζ ps.length (k + 1) m} {φ : U32 → Option (Var k)}
    {b e2 : U32} {b' : Expr ζ ps.length (k + 1)} {rb : RawTerm} {xi : U32}
    (hfresh : φ xi = none)
    (hden : ExprDenotes E K B nodes levels ps hnodup Ξ (liftFree φ) b b')
    (hpt : ExprProjTeleOK E B nodes b b')
    (hrb : RawTermDenotes nodes b rb)
    (hmb : rb.maxBound ≤ 1)
    (he2 : RawTermDenotes nodes e2 (rb.substOne (.free xi) 0)) :
    ExprDenotes E K B nodes levels ps hnodup Ξ (extendFree φ xi) e2 b' ∧
    ExprProjTeleOK E B nodes e2 b' := by
  have h := exprDenotes_substOne_free_aux φ xi hfresh hden hpt 0 rfl
    (fun fv => by simp only [liftFreeN]; cases h : liftFree φ fv <;> simp) hrb hmb he2
  have heq : (fun fv => (liftFreeN 0 (extendFree φ xi) fv).map (fun v => (⟨v.val, by omega⟩ : Var (k + 1)))) =
      extendFree φ xi := by
    funext fv; simp only [liftFreeN]; cases h : extendFree φ xi fv <;> simp
  rw [heq] at h
  exact h

private theorem exprDenotes_close_free_aux {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {k : Nat} (φ₀ : U32 → Option (Var k)) (xi : U32) (hfresh : φ₀ xi = none) :
    ∀ {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ : U32 → Option (Var n)}
      {e : U32} {e' : Expr ζ ps.length n},
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e e' →
      ExprProjTeleOK E B nodes e e' →
      ∀ (d : Nat) (hn : n = k + 1 + d),
      (∀ fv, φ fv = (liftFreeN d (extendFree φ₀ xi) fv).map (fun v => ⟨v.val, by omega⟩)) →
      ∀ {rb : RawTerm} {eCl : U32},
      RawTermDenotes nodes e rb →
      RawTermDenotes nodes eCl (rb.close xi d) →
      ExprDenotes E K B nodes levels ps hnodup Ξ
        (fun fv => (liftFreeN d (liftFree φ₀) fv).map (fun v => ⟨v.val, by omega⟩)) eCl e' ∧
      ExprProjTeleOK E B nodes eCl e' := by
  intro n m Ξ φ e e' hden
  induction hden with
  | @bound n m Ξ φ e idx hlt hc =>
    intro _ d _ _ rb eCl hrb heCl
    cases hrb with
    | bound hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.close] at heCl
      obtain ⟨idx2, hc2, hval⟩ := rtd_bound_inv heCl
      have hidx : idx2 = idx := UScalar.eq_of_val_eq hval
      subst hidx
      exact ⟨.bound hlt hc2, .bound hc2⟩
    | _ => simp_all
  | @free n m Ξ φ e fv v hc hfv =>
    intro _ d hn hφ rb eCl hrb heCl
    cases hrb with
    | free hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.close] at heCl
      by_cases hxi : fv = xi
      · subst hxi
        simp only [↓reduceIte] at heCl
        obtain ⟨idx2, hc2, hval⟩ := rtd_bound_inv heCl
        rw [hφ fv, liftFreeN_apply] at hfv
        simp only [extendFree, ↓reduceIte, Option.map_some, Option.some.injEq] at hfv
        have hvEq : v = ⟨n - 1 - idx2.val, by omega⟩ := by
          rw [← hfv]; exact Fin.ext (by dsimp; omega)
        rw [hvEq]
        exact ⟨.bound (by omega) hc2, .bound hc2⟩
      · simp only [hxi, ↓reduceIte] at heCl
        cases heCl with | free hc2 =>
        have hfv' : (liftFreeN d (liftFree φ₀) fv).map (fun v => ⟨v.val, by omega⟩) = some v := by
          rw [← hfv, hφ fv, liftFreeN_apply, liftFreeN_apply]
          simp [extendFree, hxi]
        exact ⟨.free hc2 hfv', .free hc2⟩
    | _ => simp_all
  | @sort n m Ξ φ e l u hc hu =>
    intro _ d _ _ rb eCl hrb heCl
    cases hrb with
    | sort hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.close] at heCl
      cases heCl with | sort hc2 => exact ⟨.sort hc2 hu, .sort hc2⟩
    | _ => simp_all
  | @const n m Ξ φ e cname us ls occ rc t hc hres hco hls hdt =>
    intro _ d _ _ rb eCl hrb heCl
    cases hrb with
    | const hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.close] at heCl
      obtain ⟨us2, hc2, hus2⟩ := rtd_const_inv heCl
      exact ⟨.const hc2 hres hco (by rwa [hus2]) hdt, .const hc2⟩
    | _ => simp_all
  | @app n m Ξ φ e f a f' a' hc _ _ ihf iha =>
    intro hpt d hn hφ rb eCl hrb heCl
    cases hrb with
    | app hc' hrf hra =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | app hcp hptf hpta =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.close] at heCl
        cases heCl with | app hc2 hf2 ha2 =>
        obtain ⟨df, pf⟩ := ihf hptf d hn hφ hrf hf2
        obtain ⟨da, pa⟩ := iha hpta d hn hφ hra ha2
        exact ⟨.app hc2 df da, .app hc2 pf pa⟩
      | _ => simp_all
    | _ => simp_all
  | @lam n m Ξ φ e t b t' b' hc _ _ iht ihb =>
    intro hpt d hn hφ rb eCl hrb heCl
    cases hrb with
    | lam hc' hrt hrb' =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | lam hcp hptt hptb =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.close] at heCl
        cases heCl with | lam hc2 ht2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hptt d hn hφ hrt ht2
        have hφ' : ∀ fv, liftFree φ fv = (liftFreeN (d + 1) (extendFree φ₀ xi) fv).map (fun v => ⟨v.val, by omega⟩) := by
          intro fv; simp only [liftFree, hφ fv, liftFreeN, Option.map_map]
          cases liftFreeN d (extendFree φ₀ xi) fv <;> rfl
        obtain ⟨db, pb⟩ := ihb hptb (d + 1) (by omega) hφ' hrb' hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (liftFree φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (liftFree φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases h : liftFreeN d (liftFree φ₀) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.lam hc2 dt db, .lam hc2 pt pb⟩
      | _ => simp_all
    | _ => simp_all
  | @pi n m Ξ φ e t b t' b' hc _ _ iht ihb =>
    intro hpt d hn hφ rb eCl hrb heCl
    cases hrb with
    | pi hc' hrt hrb' =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | pi hcp hptt hptb =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.close] at heCl
        cases heCl with | pi hc2 ht2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hptt d hn hφ hrt ht2
        have hφ' : ∀ fv, liftFree φ fv = (liftFreeN (d + 1) (extendFree φ₀ xi) fv).map (fun v => ⟨v.val, by omega⟩) := by
          intro fv; simp only [liftFree, hφ fv, liftFreeN, Option.map_map]
          cases h : liftFreeN d (extendFree φ₀ xi) fv <;> rfl
        obtain ⟨db, pb⟩ := ihb hptb (d + 1) (by omega) hφ' hrb' hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (liftFree φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (liftFree φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases h : liftFreeN d (liftFree φ₀) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.pi hc2 dt db, .pi hc2 pt pb⟩
      | _ => simp_all
    | _ => simp_all
  | @letE n m Ξ φ e t v b t' v' b' hc _ _ _ iht ihv ihb =>
    intro hpt d hn hφ rb eCl hrb heCl
    cases hrb with
    | letE hc' hrt hrv hrb' =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | letE hcp hptt hptv hptb =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.close] at heCl
        cases heCl with | letE hc2 ht2 hv2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hptt d hn hφ hrt ht2
        obtain ⟨dv, pv⟩ := ihv hptv d hn hφ hrv hv2
        have hφ' : ∀ fv, liftFree φ fv = (liftFreeN (d + 1) (extendFree φ₀ xi) fv).map (fun v => ⟨v.val, by omega⟩) := by
          intro fv; simp only [liftFree, hφ fv, liftFreeN, Option.map_map]
          cases h : liftFreeN d (extendFree φ₀ xi) fv <;> rfl
        obtain ⟨db, pb⟩ := ihb hptb (d + 1) (by omega) hφ' hrb' hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (liftFree φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (liftFree φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases h : liftFreeN d (liftFree φ₀) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.letE hc2 dt dv db, .letE hc2 pt pv pb⟩
      | _ => simp_all
    | _ => simp_all
  | @natLit n m Ξ φ e kn t hc hlit =>
    intro _ d _ _ rb eCl hrb heCl
    cases hrb with
    | natLit hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.close] at heCl
      obtain ⟨k2, hc2, hval⟩ := rtd_natLit_inv heCl
      exact ⟨.natLit hc2 (by rwa [hval]), .natLit hc2⟩
    | _ => simp_all
  | @strLit n m Ξ φ e s t hc hlit =>
    intro _ d _ _ rb eCl hrb heCl
    cases hrb with
    | strLit hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.close] at heCl
      cases heCl with | strLit hc2 => exact ⟨.strLit hc2 hlit, .strLit hc2⟩
    | _ => simp_all
  | @proj ι η n m Ξ φ e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx dec
      hc hres hco hdec huniq hlt hfi _ hsty hok hgp ihs =>
    intro hpt d hn hφ rb eCl hrb heCl
    cases hrb with
    | proj hc' hrs =>
      rw [hc] at hc'; cases hc'
      obtain ⟨hpts, hptok⟩ := exprProjTeleOK_proj_inv hc hres hco hdec hpt
      simp only [RawTerm.close] at heCl
      cases heCl with | proj hc2 hs2 =>
      obtain ⟨ds, ps'⟩ := ihs hpts d hn hφ hrs hs2
      exact ⟨.proj hc2 hres hco hdec huniq hlt hfi ds hsty hok hgp,
        .proj hc2 hres hco hdec huniq hlt hfi ps' hptok⟩
    | _ => simp_all

/-- **Closing invariance (`RawTerm.close xi 0`):** abstracting free variable `xi` back to `Bound 0`
yields the **exact same** `Metalean.Expr` `b'` under `liftFree φ` (preserving both `ExprDenotes`
and `ExprProjTeleOK`). -/
theorem exprDenotes_close_free {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {k m : Nat} {Ξ : LocalTele ζ ps.length (k + 1) m} {φ : U32 → Option (Var k)}
    {b eCl : U32} {b' : Expr ζ ps.length (k + 1)} {rb : RawTerm} {xi : U32}
    (hfresh : φ xi = none)
    (hden : ExprDenotes E K B nodes levels ps hnodup Ξ (extendFree φ xi) b b')
    (hpt : ExprProjTeleOK E B nodes b b')
    (hrb : RawTermDenotes nodes b rb)
    (heCl : RawTermDenotes nodes eCl (rb.close xi 0)) :
    ExprDenotes E K B nodes levels ps hnodup Ξ (liftFree φ) eCl b' ∧
    ExprProjTeleOK E B nodes eCl b' := by
  have h := exprDenotes_close_free_aux φ xi hfresh hden hpt 0 rfl
    (fun fv => by simp only [liftFreeN]; cases h : extendFree φ xi fv <;> simp) hrb heCl
  have heq : (fun fv => (liftFreeN 0 (liftFree φ) fv).map (fun v => (⟨v.val, by omega⟩ : Var (k + 1)))) =
      liftFree φ := by
    funext fv; simp only [liftFreeN]; cases h : liftFree φ fv <;> simp
  rw [heq] at h
  exact h

/-- `RawTermDenotes` for `binderRaw true`/`binderRaw false` decomposes directly into a `.Lam`/`.Pi`
node whose domain and closed body denote `T` and `b.close xi 0`. -/
theorem exprDenotes_binderRaw_one {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {k m : Nat} {Ξ : LocalTele ζ ps.length k m} {φ : U32 → Option (Var k)}
    {lam : Bool} {e ty b : U32} {rT rb : RawTerm} {xi : U32}
    {A : Expr ζ ps.length k} {b' : Expr ζ ps.length (k + 1)}
    (hfresh : φ xi = none)
    (hTyR : RawTermDenotes nodes ty rT)
    (hTyD : ExprDenotes E K B nodes levels ps hnodup Ξ φ ty A)
    (hTyP : ExprProjTeleOK E B nodes ty A)
    (hBR : RawTermDenotes nodes b rb)
    (hBD : ExprDenotes E K B nodes levels ps hnodup (Ξ.snocVar A) (extendFree φ xi) b b')
    (hBP : ExprProjTeleOK E B nodes b b')
    (hE : RawTermDenotes nodes e (binderRaw lam rT (rb.close xi 0))) :
    ExprDenotes E K B nodes levels ps hnodup Ξ φ e (if lam then .lam A b' else .forallE A b') ∧
    ExprProjTeleOK E B nodes e (if lam then .lam A b' else .forallE A b') := by
  cases lam with
  | true =>
    simp only [binderRaw, ↓reduceIte] at hE ⊢
    cases hE with | lam hc hrt hrb =>
    obtain ⟨dA, pA⟩ := exprDenotes_rawTerm_eq hTyR hrt hTyD hTyP
    obtain ⟨dB, pB⟩ := exprDenotes_close_free hfresh hBD hBP hBR hrb
    exact ⟨.lam hc dA dB, .lam hc pA pB⟩
  | false =>
    simp only [binderRaw, Bool.false_eq_true, ↓reduceIte] at hE ⊢
    cases hE with | pi hc hrt hrb =>
    obtain ⟨dA, pA⟩ := exprDenotes_rawTerm_eq hTyR hrt hTyD hTyP
    obtain ⟨dB, pB⟩ := exprDenotes_close_free hfresh hBD hBP hBR hrb
    exact ⟨.pi hc dA dB, .pi hc pA pB⟩

/-! #### `GadgetsSound` & `Unannotates` Soundness -/

/-- Semantic soundness of gadget annotations (`outParam`, `semiOutParam`, `optParam`, `autoParam`
from `Gadgets::find`, `inductive.rs:370-395`): every unary gadget resolves to a constant
definitionally equal to `λ (α : Sort u), α`, and every binary gadget resolves to a constant
definitionally equal to `λ (α : Sort u) (_ : B), α`. -/
structure GadgetsSound (L : LogicalWorld) (unary binary : List (Option U32)) : Prop where
  unary_eq : ∀ n, some n ∈ unary →
    ∃ occ rc, L.B.resolve n = some occ ∧ L.B.coord occ = some rc ∧
      ∀ {ℓ m : Nat} (Γ : Metalean.Ctx L.ζ ℓ 0 m) (ls : List (Level ℓ))
        (t : Expr L.ζ ℓ 0) (A : Expr L.ζ ℓ m) (u : Level ℓ),
        denoteCoord L.E L.B rc ls = some t →
        (L.E[Γ] ⊢ .app t.wkClosed A : .sort u) →
        (L.E[Γ] ⊢ .app t.wkClosed A ≡ A : .sort u)
  binary_eq : ∀ n, some n ∈ binary →
    ∃ occ rc, L.B.resolve n = some occ ∧ L.B.coord occ = some rc ∧
      ∀ {ℓ m : Nat} (Γ : Metalean.Ctx L.ζ ℓ 0 m) (ls : List (Level ℓ))
        (t : Expr L.ζ ℓ 0) (A y : Expr L.ζ ℓ m) (u : Level ℓ),
        denoteCoord L.E L.B rc ls = some t →
        (L.E[Γ] ⊢ .app (.app t.wkClosed A) y : .sort u) →
        (L.E[Γ] ⊢ .app (.app t.wkClosed A) y ≡ A : .sort u)

/-- **Soundness of `inductive::unannotated` (`Unannotates`):** stripping leading canonical gadget
annotations from a typed expression `e` (denoting `A`) produces an expression `e'` denoting a type
`A'` definitionally equal to `A` at `.sort u` (preserving `ExprProjTeleOK`). -/
theorem unannotates_defeq {L : LogicalWorld} {unary binary : List (Option U32)}
    (hG : GadgetsSound L unary binary)
    {k n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    {Ξ : LocalTele L.ζ L.ps.length k n} {φ : U32 → Option (Var k)}
    {sub : Subst L.ζ L.ps.length k n}
    {r r' : RawTerm} (hun : Unannotates unary binary r r') :
    ∀ {e e' : U32} {A : Expr L.ζ L.ps.length k} {u : Level L.ps.length},
      RawTermDenotes L.nodes e r →
      RawTermDenotes L.nodes e' r' →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e A →
      ExprProjTeleOK L.E L.B L.nodes e A →
      (L.E[Γ] ⊢ A.subst sub : .sort u) →
      ∃ A' : Expr L.ζ L.ps.length k,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e' A' ∧
        ExprProjTeleOK L.E L.B L.nodes e' A' ∧
        (L.E[Γ] ⊢ A.subst sub ≡ A'.subst sub : .sort u) := by
  induction hun with
  | refl =>
    intro e e' A u hr hr' hden hpt hty
    obtain ⟨hden', hpt'⟩ := exprDenotes_rawTerm_eq hr hr' hden hpt
    exact ⟨A, hden', hpt', hty⟩
  | @unary nm us a r' hmem _ ih =>
    intro e e' A u hr hr' hden hpt hty
    cases hr with | app hce hrf hra =>
    cases hrf with | const hcf =>
    cases hden with
    | app hce' hdf hda =>
      rename_i f' a'
      rw [hce] at hce'; cases hce'
      cases hdf with
      | const hcf' hres hco hls hdt =>
        rename_i t0
        rw [hcf] at hcf'; cases hcf'
        cases hpt with
        | app hcp _ hpta =>
          rw [hce] at hcp; cases hcp
          obtain ⟨occ', rc', hres', hco', heq⟩ := hG.unary_eq nm hmem
          rw [hres] at hres'; cases hres'
          rw [hco] at hco'; cases hco'
          have hty' : L.E[Γ] ⊢ .app (t0.wkClosed (n := n)) (a'.subst sub) : .sort u := by
            simpa [Expr.subst, Expr.wkClosed_subst] using hty
          have hstep := heq Γ _ t0 (a'.subst sub) u hdt hty'
          obtain ⟨A', hden', hpt', hrest⟩ := ih hra hr' hda hpta hstep.right
          have hstep' : L.E[Γ] ⊢ (Expr.app (t0.wkClosed (n := k)) a').subst sub ≡ a'.subst sub : .sort u := by
            simpa [Expr.subst, Expr.wkClosed_subst] using hstep
          exact ⟨A', hden', hpt', hstep'.trans hrest⟩
        | _ => simp_all
      | _ => simp_all
    | _ => simp_all
  | @binary nm us x y r' hmem _ ih =>
    intro e e' A u hr hr' hden hpt hty
    cases hr with | app hce hrfa hry =>
    cases hrfa with | app hcfa hrf hrx =>
    cases hrf with | const hcf =>
    cases hden with
    | app hce' hdfa hdy =>
      rename_i fa' y'
      rw [hce] at hce'; cases hce'
      cases hdfa with
      | app hcfa' hdf hdx =>
        rename_i f' x'
        rw [hcfa] at hcfa'; cases hcfa'
        cases hdf with
        | const hcf' hres hco hls hdt =>
          rename_i t0
          rw [hcf] at hcf'; cases hcf'
          cases hpt with
          | app hcp hptfa _ =>
            rw [hce] at hcp; cases hcp
            cases hptfa with
            | app hcpfa _ hptx =>
              rw [hcfa] at hcpfa; cases hcpfa
              obtain ⟨occ', rc', hres', hco', heq⟩ := hG.binary_eq nm hmem
              rw [hres] at hres'; cases hres'
              rw [hco] at hco'; cases hco'
              have hty' : L.E[Γ] ⊢ .app (.app (t0.wkClosed (n := n)) (x'.subst sub)) (y'.subst sub) : .sort u := by
                simpa [Expr.subst, Expr.wkClosed_subst] using hty
              have hstep := heq Γ _ t0 (x'.subst sub) (y'.subst sub) u hdt hty'
              obtain ⟨A', hden', hpt', hrest⟩ := ih hrx hr' hdx hptx hstep.right
              have hstep' : L.E[Γ] ⊢ (Expr.app (Expr.app (t0.wkClosed (n := k)) x') y').subst sub ≡ x'.subst sub : .sort u := by
                simpa [Expr.subst, Expr.wkClosed_subst] using hstep
              exact ⟨A', hden', hpt', hstep'.trans hrest⟩
            | _ => simp_all
          | _ => simp_all
        | _ => simp_all
      | _ => simp_all
    | _ => simp_all

private def wkUnder1 {ζ : Sigs} {ℓ : Nat} (B : Expr ζ ℓ 1) : (n : Nat) → Expr ζ ℓ (n + 1)
  | 0 => B
  | n + 1 => (wkUnder1 B n).wkFrom n

private theorem wkClosed_lam_var0 {ζ : Sigs} {ℓ : Nat} (u0 : Level ℓ) :
    ∀ n : Nat, (Expr.lam (.sort u0) (.var ⟨0, Nat.zero_lt_one⟩) : Expr ζ ℓ 0).wkClosed (n := n) =
      .lam (.sort u0) (.var ⟨n, Nat.lt_succ_self n⟩)
  | 0 => rfl
  | n + 1 => by
    rw [Expr.wkClosed, wkClosed_lam_var0 u0 n]
    simp [Expr.wk, Expr.wkFrom, Expr.rename, Ren.lift, Fin.last]

private theorem wkClosed_forallE_sort {ζ : Sigs} {ℓ : Nat} (u0 u1 : Level ℓ) :
    ∀ n : Nat, (Expr.forallE (.sort u0) (.sort u1) : Expr ζ ℓ 0).wkClosed (n := n) =
      .forallE (.sort u0) (.sort u1)
  | 0 => rfl
  | n + 1 => by
    rw [Expr.wkClosed, wkClosed_forallE_sort u0 u1 n]
    simp [Expr.wk, Expr.wkFrom, Expr.rename]

private theorem wkClosed_bin_lam {ζ : Sigs} {ℓ : Nat} (u0 : Level ℓ) (B : Expr ζ ℓ 1) :
    ∀ n : Nat,
      (Expr.lam (.sort u0) (.lam B (.var ⟨0, by decide⟩)) : Expr ζ ℓ 0).wkClosed (n := n) =
        .lam (.sort u0) (.lam (wkUnder1 B n) (.var ⟨n, by omega⟩))
  | 0 => rfl
  | n + 1 => by
    rw [Expr.wkClosed, wkClosed_bin_lam u0 B n]
    simp only [Expr.wk, Expr.wkFrom, Expr.rename, wkUnder1]
    congr 1; congr 1
    · congr 1
      funext v
      cases v using Fin.lastCases <;> simp [Ren.lift, Ren.wkFrom]
    · congr 1
      apply Fin.ext
      simp [Ren.lift]

private theorem wkClosed_bin_pi {ζ : Sigs} {ℓ : Nat} (u0 : Level ℓ) (B : Expr ζ ℓ 1) :
    ∀ n : Nat,
      (Expr.forallE (.sort u0) (.forallE B (.sort u0)) : Expr ζ ℓ 0).wkClosed (n := n) =
        .forallE (.sort u0) (.forallE (wkUnder1 B n) (.sort u0))
  | 0 => rfl
  | n + 1 => by
    rw [Expr.wkClosed, wkClosed_bin_pi u0 B n]
    simp only [Expr.wk, Expr.wkFrom, Expr.rename, wkUnder1]
    congr 1; congr 1
    congr 1
    funext v
    cases v using Fin.lastCases <;> simp [Ren.lift, Ren.wkFrom]

/-- Canonical unary gadget (`λ (α : Sort u), α`) satisfies `GadgetsSound.unary_eq` via `Defeq.beta`. -/
theorem unary_gadget_beta {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ m : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 m} (hΓ : E[Γ] ⊢ ok)
    {t : Expr ζ ℓ 0} {u0 u : Level ℓ} {A : Expr ζ ℓ m}
    (htEq : E[.nil] ⊢ t ≡ .lam (.sort u0) (.var ⟨0, Nat.zero_lt_one⟩) :
      .forallE (.sort u0) (.sort u0))
    (happ : E[Γ] ⊢ .app t.wkClosed A : .sort u) :
    E[Γ] ⊢ .app t.wkClosed A ≡ A : .sort u := by
  obtain ⟨dom, cod, hf, hA, _⟩ := Defeq.app_inv happ
  have htEqΓ : E[Γ] ⊢ t.wkClosed ≡ .lam (.sort u0) (.var ⟨m, Nat.lt_succ_self m⟩) :
      .forallE (.sort u0) (.sort u0) := by
    have h := htEq.wkClosed (Γ := Γ)
    rwa [wkClosed_lam_var0, wkClosed_forallE_sort] at h
  have hpiEq : E[Γ] ⊢ .forallE dom cod ≡ .forallE (.sort u0) (.sort u0) typ :=
    Defeq.uniqTy hE hΓ hf htEqΓ.left
  have ⟨hdomEq, _⟩ := TypeEq.forallE_inj hE hΓ hpiEq
  have hAu0 : E[Γ] ⊢ A : .sort u0 := TypeEq.conv hdomEq hA
  have hsort : E[Γ] ⊢ .sort u0 : .sort (.succ u0) := .sortDF
  have hsort1 : E[Γ.snoc (.sort u0)] ⊢ .sort u0 : .sort (.succ u0) := .sortDF
  have hv0 : E[Γ.snoc (.sort u0)] ⊢ .var ⟨m, Nat.lt_succ_self m⟩ : .sort u0 := by
    have h := Defeq.var (E := E) (Γ := Γ.snoc (.sort u0)) (v := ⟨m, Nat.lt_succ_self m⟩)
      (by simpa [Metalean.Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename] using hsort1)
    simpa [Metalean.Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename] using h
  have hbeta : E[Γ] ⊢ .app (.lam (.sort u0) (.var ⟨m, Nat.lt_succ_self m⟩)) A ≡ A : .sort u0 := by
    have h := Defeq.beta hsort hsort1 hv0 hAu0
      (by simpa [Expr.inst, Expr.subst] using hsort)
      (by simpa [Expr.inst, Expr.subst, Subst.extend, Fin.snoc] using hAu0)
    simpa [Expr.inst, Expr.subst, Subst.extend, Fin.snoc] using h
  have happEq : E[Γ] ⊢ .app t.wkClosed A ≡ .app (.lam (.sort u0) (.var ⟨m, Nat.lt_succ_self m⟩)) A :
      .sort u0 := by
    have h := Defeq.appDF hsort hsort1 htEqΓ hAu0 (by simpa [Expr.inst, Expr.subst] using hsort)
    simpa [Expr.inst, Expr.subst] using h
  have hres0 : E[Γ] ⊢ .app t.wkClosed A ≡ A : .sort u0 := happEq.trans hbeta
  exact TypeEq.conv (Defeq.uniqTy hE hΓ hres0.left happ) hres0

/-- Canonical binary gadget (`λ (α : Sort u) (_ : B), α`) satisfies `GadgetsSound.binary_eq` via
two steps of `Defeq.beta`. -/
theorem binary_gadget_beta {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ m : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 m} (hΓ : E[Γ] ⊢ ok)
    {t : Expr ζ ℓ 0} {B : Expr ζ ℓ 1} {u0 u : Level ℓ} {A y : Expr ζ ℓ m}
    (htEq : E[.nil] ⊢ t ≡ .lam (.sort u0) (.lam B (.var ⟨0, by decide⟩)) :
      .forallE (.sort u0) (.forallE B (.sort u0)))
    (happ2 : E[Γ] ⊢ .app (.app t.wkClosed A) y : .sort u) :
    E[Γ] ⊢ .app (.app t.wkClosed A) y ≡ A : .sort u := by
  obtain ⟨dom2, cod2, hf1, hy, _⟩ := Defeq.app_inv happ2
  obtain ⟨dom1, cod1, hf0, hA, _⟩ := Defeq.app_inv hf1
  let Bm : Expr ζ ℓ (m + 1) := wkUnder1 B m
  have htEqΓ : E[Γ] ⊢ t.wkClosed ≡ .lam (.sort u0) (.lam Bm (.var ⟨m, by omega⟩)) :
      .forallE (.sort u0) (.forallE Bm (.sort u0)) := by
    have h := htEq.wkClosed (Γ := Γ)
    rwa [wkClosed_bin_lam, wkClosed_bin_pi] at h
  have hpi1 : E[Γ] ⊢ .forallE dom1 cod1 ≡ .forallE (.sort u0) (.forallE Bm (.sort u0)) typ :=
    Defeq.uniqTy hE hΓ hf0 htEqΓ.left
  have ⟨hdom1, _⟩ := TypeEq.forallE_inj hE hΓ hpi1
  have hAu0 : E[Γ] ⊢ A : .sort u0 := TypeEq.conv hdom1 hA
  have hsort0 : E[Γ] ⊢ .sort u0 : .sort (.succ u0) := .sortDF
  have hsort1 : E[Γ.snoc (.sort u0)] ⊢ .sort u0 : .sort (.succ u0) := .sortDF
  have hsort2 : E[(Γ.snoc (.sort u0)).snoc Bm] ⊢ .sort u0 : .sort (.succ u0) := .sortDF
  obtain ⟨_, hPiTy0⟩ := htEqΓ.left.regular
  obtain ⟨_, ⟨_, hPiBTy0⟩⟩ := Defeq.forallE_inv hPiTy0
  obtain ⟨⟨uB, hBTy⟩, _⟩ := Defeq.forallE_inv hPiBTy0
  have hPiBTy : E[Γ.snoc (.sort u0)] ⊢ .forallE Bm (.sort u0) : .sort (uB.imax (.succ u0)) :=
    .forallEDF hBTy hsort2 hsort2
  have hBTyA : E[Γ] ⊢ Bm.inst A : .sort uB := by
    simpa [Expr.inst] using hBTy.substitution (SubstWF.inst hΓ hAu0)
  have hPiBInst : E[Γ] ⊢ (Expr.forallE Bm (.sort u0)).inst A : .sort (uB.imax (.succ u0)) := by
    simpa [Expr.inst] using hPiBTy.substitution (SubstWF.inst hΓ hAu0)
  have hv0 : E[(Γ.snoc (.sort u0)).snoc Bm] ⊢ .var ⟨m, by omega⟩ : .sort u0 := by
    have h := Defeq.var (E := E) (Γ := (Γ.snoc (.sort u0)).snoc Bm) (v := ⟨m, by omega⟩)
      (by simpa [Metalean.Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename] using hsort2)
    simpa [Metalean.Ctx.get, Expr.wk, Expr.wkFrom, Expr.rename] using h
  have hlamBody : E[Γ.snoc (.sort u0)] ⊢ .lam Bm (.var ⟨m, by omega⟩) : .forallE Bm (.sort u0) :=
    .lamDF hBTy hsort2 hsort2 hv0 hv0
  have hsortB : E[Γ.snoc (Bm.inst A)] ⊢ .sort u0 : .sort (.succ u0) := .sortDF
  have hAwk : E[Γ.snoc (Bm.inst A)] ⊢ A.wk : .sort u0 :=
    hAu0.wk (Bm.inst A)
  have hlamBodyInst : E[Γ] ⊢ .lam (Bm.inst A) A.wk : .forallE (Bm.inst A) (.sort u0) :=
    .lamDF hBTyA hsortB hsortB hAwk hAwk
  have happ1Eq : E[Γ] ⊢ .app t.wkClosed A ≡ .app (.lam (.sort u0) (.lam Bm (.var ⟨m, by omega⟩))) A :
      .forallE (Bm.inst A) (.sort u0) := by
    have h := Defeq.appDF hsort0 hPiBTy htEqΓ hAu0 hPiBInst
    simpa [Expr.inst, Expr.subst] using h
  have hbodyInst : (Expr.lam Bm (.var ⟨m, by omega⟩)).inst A = .lam (Bm.inst A) A.wk := by
    simp only [Expr.inst, Expr.subst]
    congr 1
    simp [Subst.lift, Subst.extend, Fin.snoc, Expr.wk]
  have hbeta1 : E[Γ] ⊢ .app (.lam (.sort u0) (.lam Bm (.var ⟨m, by omega⟩))) A ≡
      .lam (Bm.inst A) A.wk : .forallE (Bm.inst A) (.sort u0) := by
    have h := Defeq.beta hsort0 hPiBTy hlamBody hAu0 hPiBInst
      (by rw [hbodyInst]; exact hlamBodyInst)
    rw [hbodyInst] at h
    simpa [Expr.inst, Expr.subst] using h
  have hf1Eq : E[Γ] ⊢ .app t.wkClosed A ≡ .lam (Bm.inst A) A.wk :
      .forallE (Bm.inst A) (.sort u0) := happ1Eq.trans hbeta1
  have hpi2 : E[Γ] ⊢ .forallE dom2 cod2 ≡ .forallE (Bm.inst A) (.sort u0) typ :=
    Defeq.uniqTy hE hΓ hf1 hf1Eq.left
  have ⟨hdom2, _⟩ := TypeEq.forallE_inj hE hΓ hpi2
  have hyB : E[Γ] ⊢ y : Bm.inst A := TypeEq.conv hdom2 hy
  have happ2Eq : E[Γ] ⊢ .app (.app t.wkClosed A) y ≡ .app (.lam (Bm.inst A) A.wk) y : .sort u0 := by
    have h := Defeq.appDF hBTyA hsortB hf1Eq hyB (by simpa [Expr.inst, Expr.subst] using hsort0)
    simpa [Expr.inst, Expr.subst] using h
  have hAinst : A.wk.inst y = A := by
    rw [Expr.wk, Expr.wkFrom, Expr.inst, Expr.rename_subst]
    have hsub : (Subst.id.extend y).precomp (Ren.wkFrom m) = Subst.id := by
      funext v; simp [Subst.precomp, Subst.extend, Ren.wkFrom, v.isLt, Subst.id]
    rw [hsub, Expr.subst_id]
  have hbeta2 : E[Γ] ⊢ .app (.lam (Bm.inst A) A.wk) y ≡ A : .sort u0 := by
    have h := Defeq.beta hBTyA hsortB hAwk hyB
      (by simpa [Expr.inst, Expr.subst] using hsort0)
      (by rw [hAinst]; exact hAu0)
    rw [hAinst] at h
    simpa [Expr.inst, Expr.subst] using h
  have hres0 : E[Γ] ⊢ .app (.app t.wkClosed A) y ≡ A : .sort u0 := happ2Eq.trans hbeta2
  exact TypeEq.conv (Defeq.uniqTy hE hΓ hres0.left happ2) hres0

/-! ### 2. `OpenedRun` → `LocalsOK` & `TeleSteps` / `FormerCert` → `E₀` `TeleWF` -/

/-- Substituting a free variable `.free xi` at de Bruijn depth `d` lowers `maxBound` by 1. -/
theorem maxBound_substOne_free (xi : U32) :
    ∀ (r : RawTerm) (d : Nat), r.maxBound ≤ d + 1 → (r.substOne (.free xi) d).maxBound ≤ d
  | .bound idx, d, hmb => by
    simp only [RawTerm.maxBound] at hmb
    simp only [RawTerm.substOne, RawTerm.substBlock]
    by_cases hlt : idx < d
    · simp only [hlt, ↓reduceIte, RawTerm.maxBound]; omega
    · have heq : idx = d := by omega
      subst heq
      simp [RawTerm.shift, RawTerm.maxBound]
  | .free _, _, _ => Nat.zero_le _
  | .sort _, _, _ => Nat.zero_le _
  | .const _ _, _, _ => Nat.zero_le _
  | .natLit _, _, _ => Nat.zero_le _
  | .strLit _, _, _ => Nat.zero_le _
  | .app f a, d, hmb => by
    simp only [RawTerm.maxBound, Nat.max_le] at hmb
    simp only [RawTerm.substOne, RawTerm.substBlock, RawTerm.maxBound, Nat.max_le]
    exact ⟨maxBound_substOne_free xi f d hmb.1, maxBound_substOne_free xi a d hmb.2⟩
  | .lam t b, d, hmb => by
    simp only [RawTerm.maxBound, Nat.max_le] at hmb
    have hb := maxBound_substOne_free xi b (d + 1) (by omega)
    simp only [RawTerm.substOne, RawTerm.substBlock] at hb ⊢
    simp only [RawTerm.maxBound, Nat.max_le]
    exact ⟨maxBound_substOne_free xi t d hmb.1, by omega⟩
  | .pi t b, d, hmb => by
    simp only [RawTerm.maxBound, Nat.max_le] at hmb
    have hb := maxBound_substOne_free xi b (d + 1) (by omega)
    simp only [RawTerm.substOne, RawTerm.substBlock] at hb ⊢
    simp only [RawTerm.maxBound, Nat.max_le]
    exact ⟨maxBound_substOne_free xi t d hmb.1, by omega⟩
  | .letE t v b, d, hmb => by
    simp only [RawTerm.maxBound, Nat.max_le] at hmb
    have hb := maxBound_substOne_free xi b (d + 1) (by omega)
    simp only [RawTerm.substOne, RawTerm.substBlock] at hb ⊢
    simp only [RawTerm.maxBound, Nat.max_le]
    exact ⟨maxBound_substOne_free xi t d hmb.1, maxBound_substOne_free xi v d hmb.2.1, by omega⟩
  | .proj _ _ s, d, hmb => by
    simp only [RawTerm.maxBound] at hmb
    simp only [RawTerm.substOne, RawTerm.substBlock, RawTerm.maxBound]
    exact maxBound_substOne_free xi s d hmb

/-- Filtering and masking a `LocalTable` to keep only locals whose indices satisfy `F_ok` (dropping
earlier recursive fields) produces a `LocalTableSubClosed` witness for
`Stage1Bridge.replays_strengthen_stage1`. -/
noncomputable def filterMaskLocalTable (W₀ : World) (S_new : U32 → Bool)
    (F_ok : Nat → Prop) [DecidablePred F_ok] (T : LocalTable) : LocalTable :=
  fun c lid =>
    match T c lid with
    | some l => if F_ok l.index then some (maskLocal W₀ S_new F_ok l) else none
    | none => none

theorem localTableSubClosed_of_filterMask {W₀ : World} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    [DecidablePred F_ok] {c : Nat} {T : LocalTable}
    (hcleanTy : ∀ lid l, T c lid = some l → F_ok l.index → CleanVal W₀ S_new F_ok l.ty)
    (hcleanVal : ∀ lid l e, T c lid = some l → F_ok l.index → l.value = some e →
      CleanTerm W₀ S_new F_ok e) :
    LocalTableSubClosed W₀ S_new F_ok c (filterMaskLocalTable W₀ S_new F_ok T) T where
  index_closed := fun lid l hl hfi => by simp [filterMaskLocalTable, hl, hfi]
  clean_ty := hcleanTy
  clean_val := hcleanVal

theorem freeMapAgrees_snocVar {ζ : Sigs} {ℓ n : Nat} {ρ : VarMap ζ ℓ n}
    {φ : U32 → Option (Var n)} {xi : U32}
    (hFree : FreeMapAgrees ρ.loc φ Subst.id) (hfresh : φ xi = none) :
    FreeMapAgrees (ρ.wk.extendLoc xi.val (.var (Fin.last n))).loc (extendFree φ xi) Subst.id := by
  refine ⟨fun fv v hfv => ?_, fun fv e he => ?_⟩
  · simp only [extendFree] at hfv
    by_cases hxi : fv = xi
    · subst hxi
      simp only [↓reduceIte, Option.some.injEq] at hfv
      subst hfv
      simp [VarMap.extendLoc, Subst.id, Fin.last]
    · simp only [hxi, ↓reduceIte, liftFree] at hfv
      cases hφ : φ fv with
      | none => rw [hφ] at hfv; cases hfv
      | some v0 =>
        rw [hφ] at hfv; cases hfv
        have hne : fv.val ≠ xi.val := fun h => hxi (UScalar.eq_of_val_eq h)
        have hloc := hFree.1 fv v0 hφ
        simp [VarMap.extendLoc, VarMap.wk, hne, hloc, Subst.id, Expr.wk, Expr.wkFrom,
          Expr.rename, Ren.wkFrom, v0.isLt]
  · simp only [VarMap.extendLoc, VarMap.wk] at he
    by_cases hxi : fv.val = xi.val
    · have hEq : fv = xi := UScalar.eq_of_val_eq hxi
      subst hEq
      simp only [↓reduceIte, Option.some.injEq] at he
      subst he
      exact ⟨Fin.last n, by simp [extendFree, Fin.last], rfl⟩
    · simp only [hxi, ↓reduceIte] at he
      cases hr : ρ.loc fv.val with
      | none => rw [hr] at he; cases he
      | some e0 =>
        rw [hr] at he; cases he
        obtain ⟨v0, hφv, he0⟩ := hFree.2 fv e0 hr
        have hne : fv ≠ xi := fun h => hxi (congrArg UScalar.val h)
        refine ⟨v0.castSucc, by simp [extendFree, hne, liftFree, hφv], ?_⟩
        simp [← he0, Subst.id, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, v0.isLt]

theorem rigidDomBelow_snocVar {ζ : Sigs} {ℓ n d : Nat} {ρ : VarMap ζ ℓ n}
    (hβ : RigidDomBelow ρ.rigid d) (xi : Nat) :
    RigidDomBelow (ρ.wk.extendLoc xi (.var (Fin.last n))).rigid d := fun k hne => by
  apply hβ k
  intro hnone
  apply hne
  simp [VarMap.extendLoc, VarMap.wk, hnone]

/-- Prepending a single well-typed domain `A` to a well-formed telescope `Δ_rest` over `Γ.snoc A`
yields a well-formed telescope `((.nil : Ctx ..).snoc A) ++ Δ_rest` over `Γ`. -/
theorem teleWF_cons {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat}
    {P : Level ℓ → Prop} {Γ : Metalean.Ctx ζ ℓ 0 n} {A : Expr ζ ℓ n} {uA : Level ℓ}
    {Δ_rest : Metalean.Ctx ζ ℓ (n + 1) m}
    (hPA : P uA) (hA : E[Γ] ⊢ A : .sort uA) (hrest : TeleWF E P (Γ.snoc A) Δ_rest) :
    TeleWF E P Γ (((.nil : Metalean.Ctx ζ ℓ n n).snoc A) ++ Δ_rest) := by
  induction Δ_rest with
  | nil => exact .snoc .nil ⟨uA, hPA, hA⟩
  | snoc Δ' B ih =>
    cases hrest with
    | snoc hΔ' hB =>
      obtain ⟨uB, hPB, hB⟩ := hB
      exact .snoc (ih hΔ') ⟨uB, hPB, by
        change E[Γ ++ (((.nil : Metalean.Ctx _ _ _ _).snoc A) ++ Δ')] ⊢ B : .sort uB
        rw [← Tele.append_assoc]; exact hB⟩

/-- `Tele.castEnd` preserves `TeleWF`. -/
theorem teleWF_castEnd {ζ : Sigs} {E : Env ζ} {ℓ n m m' : Nat} (h : m = m')
    {P : Level ℓ → Prop} {Γ : Metalean.Ctx ζ ℓ 0 n} {Δ : Metalean.Ctx ζ ℓ n m}
    (hwf : TeleWF E P Γ Δ) : TeleWF E P Γ (Δ.castEnd h) := by
  subst h; exact hwf

/-- `Ctx.pi` distributes over prepending a single binder `A`. -/
theorem ctx_pi_cons {ζ : Sigs} {ℓ n m : Nat} (A : Expr ζ ℓ n)
    (Δ_rest : Metalean.Ctx ζ ℓ (n + 1) m) (e : Expr ζ ℓ m) :
    (((.nil : Metalean.Ctx ζ ℓ n n).snoc A) ++ Δ_rest).pi e = .forallE A (Δ_rest.pi e) := by
  rw [Metalean.Ctx.pi, Tele.foldr_append]
  rfl

private theorem envTyped_id {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    Metalean.Checker.Value.EnvTyped E Γ Subst.id :=
  fun v => ⟨Γ.get v, hΓ.var v⟩

/-- Any `.infer .full σ e τ` derivation guarantees that `e` avoids every bound index `i` where
`σ.cell i = none` (in particular, for `σ = CEnv.empty`, `∀ i, Avoids W e i` unconditionally!). -/
theorem avoids_of_infer_full {W : World} {Δ : Ctx} {σ : CEnv} {e : U32} {τ : CVal}
    (h : Derives W Δ (.infer .full σ e τ)) :
    ∀ i, σ.cell i = none → Avoids W e i := by
  have hpush : ∀ (σ₀ : CEnv) (v : CVal) (i : Nat), σ₀.cell i = none →
      (σ₀.push v).cell (i + 1) = none := fun σ₀ v i h0 => by
    cases σ₀; simpa [CEnv.push, CEnv.cell, CEnv.cells] using h0
  generalize hf : Form.infer .full σ e τ = fm at h
  induction h generalizing σ e τ with
  | inferBound h1 h2 _ =>
    cases hf; intro i hnone
    exact .bound h1 fun heq => by subst heq; rw [h2] at hnone; cases hnone
  | inferFree h1 _ _ => cases hf; intro _ _; exact .free h1
  | inferSort h1 _ _ => cases hf; intro _ _; exact .sort h1
  | inferConst h1 _ _ _ _ _ => cases hf; intro _ _; exact .const h1
  | inferNat h1 _ _ => cases hf; intro _ _; exact .nat h1
  | inferStr h1 _ => cases hf; intro _ _; exact .str h1
  | appFullUses h1 _ _ _ _ _ _ _ _ _ ih1 _ _ ih4 _ _ _ _ =>
    cases hf; intro i hnone
    exact .app h1 (ih1 rfl i hnone) (ih4 rfl i hnone)
  | appFullAvoids h1 _ _ _ _ _ _ _ _ _ ih1 _ _ ih4 _ _ _ =>
    cases hf; intro i hnone
    exact .app h1 (ih1 rfl i hnone) (ih4 rfl i hnone)
  | appFullLamClosed h1 h2 _ _ _ _ _ _ _ _ _ _ ih1 _ _ ih4 ih5 _ _ =>
    cases hf; intro i hnone
    exact .app h1 (.lam h2 (ih1 rfl i hnone) (ih4 rfl (i + 1) (hpush _ _ i hnone))) (ih5 rfl i hnone)
  | inferAgree hagr hr hd ih =>
    rename_i σ' _ _
    cases hf; intro i hnone
    have hnone' : σ'.cell i = none := by
      cases hc : σ'.cell i with
      | none => rfl
      | some v => have hcontra := hr.2 i v hc; rw [hnone] at hcontra; cases hcontra
    exact ih rfl i hnone'
  | lamFull h1 _ _ _ _ _ _ _ _ ih1 _ _ ih4 =>
    cases hf; intro i hnone
    exact .lam h1 (ih1 rfl i hnone) (ih4 rfl (i + 1) (hpush _ _ i hnone))
  | inferPi h1 _ _ _ _ _ _ _ ih1 _ _ ih4 _ =>
    cases hf; intro i hnone
    exact .pi h1 (ih1 rfl i hnone) (ih4 rfl (i + 1) (hpush _ _ i hnone))
  | letFull h1 _ _ _ _ _ _ _ _ ih1 _ ih3 _ _ _ _ ih8 =>
    cases hf; intro i hnone
    exact .letE h1 (ih1 rfl i hnone) (ih3 rfl i hnone) (ih8 rfl (i + 1) (hpush _ _ i hnone))
  | inferProj h1 _ _ _ ih1 _ _ =>
    cases hf; intro i hnone
    exact .proj h1 (ih1 rfl i hnone)
  | _ => cases hf

theorem avoids_of_replays_infer_empty {W : World} {T : LocalTable} {Δ : Ctx} {e : U32} {τ : CVal}
    (h : Replays W T Δ (.infer .full CEnv.empty e τ)) :
    ∀ i, Avoids W e i := fun i =>
  avoids_of_infer_full h.derives_current i (by simp [CEnv.empty, CEnv.cell, CEnv.cells])

/-- **Telescope-walk soundness (`TeleSteps` → `Metalean.TeleWF` + `TypeEq`):**
given a well-typed starting expression `w` in `Γ` and a `TeleSteps W T Δ (arenaCell nodes) w xs tyF`
where each binder `(x_i, a_i)` binds a fresh local `xi` (with `LocalsOK` maintained across each
step), produces a well-formed `Metalean` telescope `Δ_out : Metalean.Ctx L.ζ L.ps.length n (n + xs.length)`
and a `TypeEq` between `w'` and `Δ_out.pi tyF'` (where `tyF'` is a well-formed type in `Γ ++ Δ_out`). -/
theorem teleSteps_to_teleWF {W : World} {g : GenContextC} {T : LocalTable} {Δ : Ctx}
    {nodes : verified_arena.Arena expr_ast.Node}
    (hkm : GenKnownMatch W g)
    (huns : Δ.unsafe_ = false)
    (L : LogicalWorld)
    (hnd : ∀ u : U32, W.node u = arenaCell nodes u.val)
    (hLnd : L.nodes = arenaCell nodes)
    (hLps : L.ps = Δ.params) (hLu : L.unsafe_ = false)
    {w tyF : U32} {xs : List (U32 × U32)}
    (hts : TeleSteps W T Δ (arenaCell nodes) w xs tyF) :
    ∀ {n d : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (φ : U32 → Option (Var n)) (w' : Expr L.ζ L.ps.length n) (uw : Level L.ps.length),
      L.E[Γ] ⊢ ok →
      RigidDomBelow ρ.rigid d →
      LocalsOK W L Γ ρ (T Δ.context) →
      FreeMapAgrees ρ.loc φ Subst.id →
      (∀ i, Avoids W w i) →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ w w' →
      ExprProjTeleOK L.E L.B L.nodes w w' →
      (L.E[Γ] ⊢ w' : .sort uw) →
      (∀ (e₁ e₂ : U32), WorldAgreesC W g (OpenPairNames W { Δ with locals := T Δ.context } e₁ e₂) L) →
      (∀ (k : Nat) (hk : k < xs.length),
        ∃ xi : U32, arenaCell nodes (xs[k]'hk).1.val = some (.Free xi) ∧
          φ xi = none ∧
          (∀ (j : Nat) (hj : j < k),
            ∀ xj, arenaCell nodes (xs[j]'(Nat.lt_trans hj hk)).1.val = some (.Free xj) → xj ≠ xi)) →
      (∀ (k : Nat) (Γk : Metalean.Ctx L.ζ L.ps.length 0 k) (ρk : VarMap L.ζ L.ps.length k)
        (Ak : Expr L.ζ L.ps.length k) (uk : Level L.ps.length) (xi : U32),
        (L.E[Γk] ⊢ Ak : .sort uk) →
        LocalsOK W L Γk ρk (T Δ.context) →
        LocalsOK W L (Γk.snoc Ak) (ρk.wk.extendLoc xi.val (.var (Fin.last k))) (T Δ.context)) →
      ∃ (Δ_out : Metalean.Ctx L.ζ L.ps.length n (n + xs.length))
        (φF : U32 → Option (Var (n + xs.length)))
        (ρF : VarMap L.ζ L.ps.length (n + xs.length))
        (tyF' : Expr L.ζ L.ps.length (n + xs.length)) (uF : Level L.ps.length),
        TeleWF L.E (fun _ => True) Γ Δ_out ∧
        RigidDomBelow ρF.rigid d ∧
        LocalsOK W L (Γ ++ Δ_out) ρF (T Δ.context) ∧
        FreeMapAgrees ρF.loc φF Subst.id ∧
        (∀ i, Avoids W tyF i) ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Γ ++ Δ_out)) φF tyF tyF' ∧
        ExprProjTeleOK L.E L.B L.nodes tyF tyF' ∧
        (L.E[Γ ++ Δ_out] ⊢ tyF' : .sort uF) ∧
        (L.E[Γ] ⊢ w' ≡ Δ_out.pi tyF' typ) := by
  induction hts with
  | stop _ _ =>
    intro n d Γ ρ φ w' uw _ hβ hLoc hFree hav hden hpt hty _ _ _
    exact ⟨.nil, φ, ρ, w', uw, .nil, hβ, hLoc, hFree, hav, hden, hpt, hty, TypeEq.ofDefEq hty⟩
  | @pi e a b x e2 e3 ef xs' rb rx hc hrb hrx he2 hwh hrest ih =>
    intro n d Γ ρ φ w' uw hΓ hβ hLoc hFree hav hden hpt hty hLpair hfreshList hstepLoc
    -- 1. Invert `ExprDenotes` and `ExprProjTeleOK` on `.Pi a b`.
    cases hden with
    | @pi _ _ _ _ _ _ _ A B hc' hAD hBD =>
      rw [hLnd, hc] at hc'; cases hc'
      cases hpt with
      | pi hcp hAP hBP =>
        rw [hLnd, hc] at hcp; cases hcp
        -- 2. Extract domain and codomain sorts via `Defeq.forallE_inv`.
        obtain ⟨⟨uA, hA⟩, ⟨uB, hB⟩⟩ := Defeq.forallE_inv hty
        have hΓA : L.E[Γ.snoc A] ⊢ ok := hΓ.snoc ⟨uA, hA⟩
        -- 3. Extract fresh free variable `xi` for `x`.
        obtain ⟨xi, hxiCell, hxiFresh, _⟩ := hfreshList 0 (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero] at hxiCell
        have hrxEq : rx = .free xi := RawTermDenotes.functional hrx (.free hxiCell)
        subst hrxEq
        -- 4. Open `b` at `.free xi` → `e2` denotes the exact same `B` under `extendFree φ xi`.
        have havB : ∀ i, 1 ≤ i → Avoids W b i := fun i hi => by
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          cases hav j with
          | pi h1 _ hb => rw [hnd, hc] at h1; cases h1; exact hb
          | bound h1 _ | free h1 | sort h1 | const h1 | nat h1 | str h1
          | app h1 _ _ | lam h1 _ _ | letE h1 _ _ _ | proj h1 _ =>
            rw [hnd, hc] at h1; cases h1
        have hmbB : rb.maxBound ≤ 1 := maxBound_le_of_avoids hnd hrb havB
        have hmbE2 : (rb.substOne (.free xi) 0).maxBound ≤ 0 := maxBound_substOne_free xi rb 0 hmbB
        have havE2 : ∀ i, Avoids W e2 i := fun i => avoids_of_maxBound hnd he2 hmbE2 (Nat.zero_le i)
        obtain ⟨hE2D, hE2P⟩ := exprDenotes_substOne_free hxiFresh hBD hBP
          (by rwa [hLnd]) hmbB (by rwa [hLnd])
        -- 5. Advance `ρ`, `φ`, `LocalsOK` to `Γ.snoc A`.
        let ρ1 := ρ.wk.extendLoc xi.val (.var (Fin.last n))
        let φ1 := extendFree φ xi
        have hβ1 : RigidDomBelow ρ1.rigid d := rigidDomBelow_snocVar hβ xi.val
        have hLoc1 : LocalsOK W L (Γ.snoc A) ρ1 (T Δ.context) := hstepLoc n Γ ρ A uA xi hA hLoc
        have hFree1 : FreeMapAgrees ρ1.loc φ1 Subst.id := freeMapAgrees_snocVar hFree hxiFresh
        -- 6. Step `e2 ↦ e3` via `whnfCert_sound` (either `e3 = e2` or `WhnfCert`).
        have hSubEq1 : SubstEquiv L.E (Γ.snoc A) Subst.id (varTele (Γ.snoc A)).letSubst := by
          rw [varTele_letSubst]
          exact fun _ => .inl rfl
        have hE3 : ∃ (e3' : Expr L.ζ L.ps.length (n + 1)) (u3 : Level L.ps.length),
            (∀ i, Avoids W e3 i) ∧
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Γ.snoc A)) φ1 e3 e3' ∧
            ExprProjTeleOK L.E L.B L.nodes e3 e3' ∧
            (L.E[Γ.snoc A] ⊢ e3' : .sort u3) ∧
            (L.E[Γ.snoc A] ⊢ B ≡ e3' typ) := by
          rcases hwh with rfl | hcert
          · exact ⟨B, uB, havE2, hE2D, hE2P, hB, TypeEq.ofDefEq hB⟩
          · have ⟨_, _, _, _, _, _, hce1, hce2, hcw1, _, _, _, _⟩ := hcert
            have havE3 : ∀ i, Avoids W e3 i := avoids_of_replays_infer_empty hcw1
            obtain ⟨lve, lvw, e2', e3', hE2D', _, hE3D, hE3P, hE2ty', hE3ty, hE23⟩ :=
              whnfCert_sound hkm hcert huns L (hLpair e2 e3) hLps hLu d (Γ.snoc A) ρ1
                (varTele (Γ.snoc A)) φ1 Subst.id hΓA
                (by rw [varTele_toCtx]; exact CtxEquiv.refl hΓA)
                hSubEq1 (envTyped_id hΓA) hβ1 hLoc1 hFree1 (fun i _ => havE2 i) (fun i _ => havE3 i)
            -- `e2'` and `B` both denote `e2`; `replays_infer_sort_sound` uniqueness equates them!
            have hE2Uniq :=
              (replays_infer_sort_sound hkm hce1 hce2 huns L
                ((hLpair e2 e3).of_sub (fun _ hc => by
                  rcases hc with hctx | hct
                  · exact .inl hctx
                  · exact .inr (.inl hct)))
                hLps hLu d (Γ.snoc A) ρ1 (varTele (Γ.snoc A)) φ1 Subst.id hΓA
                (by rw [varTele_toCtx]; exact CtxEquiv.refl hΓA)
                hSubEq1 (envTyped_id hΓA) hβ1 hLoc1 hFree1 (fun i _ => havE2 i))
            obtain ⟨lv0, e2₀, _, _, _, _, huniq0⟩ := hE2Uniq
            have hEq1 : L.E[Γ.snoc A] ⊢ e2₀ ≡ e2' : .sort lv0 := by
              simpa [Expr.subst_id] using huniq0 e2' hE2D'
            have hEq2 : L.E[Γ.snoc A] ⊢ e2₀ ≡ B : .sort lv0 := by
              simpa [Expr.subst_id] using huniq0 B hE2D
            have hBe2' : L.E[Γ.snoc A] ⊢ B ≡ e2' typ := TypeEq.ofDefEq (hEq2.symm.trans hEq1)
            have hE23' : L.E[Γ.snoc A] ⊢ e2' ≡ e3' typ := by simpa [Expr.subst_id] using hE23
            have hE3ty' : L.E[Γ.snoc A] ⊢ e3' : .sort lvw := by simpa [Expr.subst_id] using hE3ty
            exact ⟨e3', lvw, havE3, hE3D, hE3P, hE3ty', hBe2'.trans hE23'⟩
        obtain ⟨e3', u3, havE3, hE3D, hE3P, hE3ty, hBe3⟩ := hE3
        -- 7. Recurse on `hrest` in `Γ.snoc A`.
        have hfreshRest : ∀ (k : Nat) (hk : k < xs'.length),
            ∃ xk : U32, arenaCell nodes (xs'[k]'hk).1.val = some (.Free xk) ∧
              φ1 xk = none ∧
              (∀ (j : Nat) (hj : j < k),
                ∀ xj, arenaCell nodes (xs'[j]'(Nat.lt_trans hj hk)).1.val = some (.Free xj) → xj ≠ xk) := by
          intro k hk
          obtain ⟨xk, hcellk, hφk, hdisjk⟩ := hfreshList (k + 1) (Nat.succ_lt_succ hk)
          have hne0 : xi ≠ xk := hdisjk 0 (Nat.zero_lt_succ k) xi hxiCell
          refine ⟨xk, hcellk, ?_, fun j hj xj hxj => hdisjk (j + 1) (Nat.succ_lt_succ hj) xj hxj⟩
          simp [φ1, extendFree, Ne.symm hne0, liftFree, hφk]
        obtain ⟨Δ_rest, φF, ρF, tyF', uF, hTeleRest, hβF, hLocF, hFreeF, havF, hFden, hFpt, hFty, hE3pi⟩ :=
          ih (Γ.snoc A) ρ1 φ1 e3' u3 hΓA hβ1 hLoc1 hFree1 havE3 hE3D hE3P hE3ty hLpair hfreshRest hstepLoc
        -- 8. Prepend `A` to `Δ_rest` and transport along `n + 1 + xs'.length = n + (xs'.length + 1)`.
        let Δ_pre : Metalean.Ctx L.ζ L.ps.length n (n + 1 + xs'.length) :=
          ((.nil : Metalean.Ctx L.ζ L.ps.length n n).snoc A) ++ Δ_rest
        have hTelePre : TeleWF L.E (fun _ => True) Γ Δ_pre := teleWF_cons trivial hA hTeleRest
        have hPiPre : L.E[Γ] ⊢ .forallE A B ≡ Δ_pre.pi tyF' typ := by
          rw [ctx_pi_cons]
          exact TypeEq.forallE_cod hA (hBe3.trans hE3pi)
        have hAppPre : Γ ++ Δ_pre = Γ.snoc A ++ Δ_rest := by
          dsimp only [Δ_pre]; rw [← Tele.append_assoc]; rfl
        have hres : ∃ (Δ_out : Metalean.Ctx L.ζ L.ps.length n (n + 1 + xs'.length))
            (φF : U32 → Option (Var (n + 1 + xs'.length)))
            (ρF : VarMap L.ζ L.ps.length (n + 1 + xs'.length))
            (tyF' : Expr L.ζ L.ps.length (n + 1 + xs'.length)) (uF : Level L.ps.length),
            TeleWF L.E (fun _ => True) Γ Δ_out ∧
            RigidDomBelow ρF.rigid d ∧
            LocalsOK W L (Γ ++ Δ_out) ρF (T Δ.context) ∧
            FreeMapAgrees ρF.loc φF Subst.id ∧
            (∀ i, Avoids W ef i) ∧
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Γ ++ Δ_out)) φF ef tyF' ∧
            ExprProjTeleOK L.E L.B L.nodes ef tyF' ∧
            (L.E[Γ ++ Δ_out] ⊢ tyF' : .sort uF) ∧
            (L.E[Γ] ⊢ .forallE A B ≡ Δ_out.pi tyF' typ) :=
          ⟨Δ_pre, φF, ρF, tyF', uF, hTelePre, hβF, hAppPre ▸ hLocF, hFreeF, havF,
            hAppPre ▸ hFden, hFpt, hAppPre ▸ hFty, hPiPre⟩
        have hlenEq : n + 1 + xs'.length = n + (xs'.length + 1) := by omega
        exact hlenEq ▸ hres
      | const hcp | natLit hcp | strLit hcp => rw [hLnd, hc] at hcp; cases hcp
    | bound _ hc' | free hc' _ | sort hc' _ | const hc' _ _ _ _ | app hc' _ _ | lam hc' _ _
    | letE hc' _ _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
      rw [hLnd, hc] at hc'; cases hc'

/-! ### 2b. Telescope Splitting, Local-Only Strengthening, and `FormerCert` → `TeleWF` -/

/-- Helper to split a telescope `Δ : Ctx ζ ℓ 0 m` at `m = p + q`. -/
def splitTele0Aux {ζ : Sigs} {ℓ p : Nat} :
    {q m : Nat} → m = p + q → Metalean.Ctx ζ ℓ 0 m →
      Metalean.Ctx ζ ℓ 0 p × Metalean.Ctx ζ ℓ p (p + q)
  | 0, _, hm, Δ => (Δ.castEnd (by omega), .nil)
  | q + 1, _, hm, .nil => absurd hm (by omega)
  | q + 1, _, hm, .snoc Δ' B =>
    have h' : _ = p + q := Nat.succ.inj hm
    let p' := splitTele0Aux h' Δ'
    (p'.1, p'.2.snoc (h' ▸ B))

/-- Split a telescope `Δ : Ctx ζ ℓ 0 (p + q)` into its prefix `Δ₁ : Ctx ζ ℓ 0 p` and
suffix `Δ₂ : Ctx ζ ℓ p (p + q)`. -/
def splitTele0 {ζ : Sigs} {ℓ p q : Nat} (Δ : Metalean.Ctx ζ ℓ 0 (p + q)) :
    Metalean.Ctx ζ ℓ 0 p × Metalean.Ctx ζ ℓ p (p + q) :=
  splitTele0Aux rfl Δ

private theorem splitTele0Aux_append {ζ : Sigs} {ℓ p : Nat} :
    ∀ {q m : Nat} (hm : m = p + q) (Δ : Metalean.Ctx ζ ℓ 0 m),
      (splitTele0Aux hm Δ).1 ++ (splitTele0Aux hm Δ).2 = Δ.castEnd hm
  | 0, _, hm, Δ => by cases hm; rfl
  | q + 1, _, hm, .nil => absurd hm (by omega)
  | q + 1, _, hm, .snoc Δ' B => by
    have h' : _ = p + q := Nat.succ.inj hm
    subst h'
    simp only [splitTele0Aux]
    exact congrArg (fun d => Tele.snoc d B) (splitTele0Aux_append rfl Δ')

theorem splitTele0_append {ζ : Sigs} {ℓ p q : Nat} (Δ : Metalean.Ctx ζ ℓ 0 (p + q)) :
    (splitTele0 Δ).1 ++ (splitTele0 Δ).2 = Δ :=
  splitTele0Aux_append rfl Δ

theorem teleWF_ctxWF {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat} {P : Level ℓ → Prop}
    {Γ : Metalean.Ctx ζ ℓ 0 a} {Δ : Metalean.Ctx ζ ℓ a b}
    (hΓ : E[Γ] ⊢ ok) (hΔ : TeleWF E P Γ Δ) : E[Γ ++ Δ] ⊢ ok := by
  induction Δ with
  | nil => exact hΓ
  | snoc Δ' B ih =>
    cases hΔ with
    | snoc hpre hB =>
      obtain ⟨u, _, hBu⟩ := hB
      exact .snoc (ih hpre) ⟨u, hBu⟩

theorem typeEq_pi_cod {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat} {P : Level ℓ → Prop}
    {Γ : Metalean.Ctx ζ ℓ 0 a} {Δ : Metalean.Ctx ζ ℓ a b}
    {A B : Expr ζ ℓ b}
    (hΔ : TeleWF E P Γ Δ) (hAB : E[Γ ++ Δ] ⊢ A ≡ B typ) :
    E[Γ] ⊢ Δ.pi A ≡ Δ.pi B typ := by
  induction Δ with
  | nil => exact hAB
  | snoc Δ' T ih =>
    cases hΔ with
    | snoc hpre hT =>
      obtain ⟨uT, _, hTu⟩ := hT
      have hStep : E[Γ ++ Δ'] ⊢ .forallE T A ≡ .forallE T B typ := by
        induction hAB with
        | single h =>
          obtain ⟨u, hAB'⟩ := h
          exact .single ⟨uT.imax u, .forallEDF hTu hAB' hAB'⟩
        | tail _ h ih' =>
          obtain ⟨u, hBC⟩ := h
          exact ih'.trans (.single ⟨uT.imax u, .forallEDF hTu hBC hBC⟩)
      exact ih hpre hStep

theorem castEnd_pi_sort {ζ : Sigs} {ℓ a b b' : Nat} (h : b = b')
    (Δ : Metalean.Ctx ζ ℓ a b) (u : Level ℓ) :
    Metalean.Ctx.pi (.sort u) (Δ.castEnd h) = Δ.pi (.sort u) := by
  subst h; rfl

theorem teleWF_append_iff {ζ : Sigs} {E : Env ζ} {ℓ a b c : Nat}
    {P : Level ℓ → Prop} {Γ : Metalean.Ctx ζ ℓ 0 a}
    {Δ₁ : Metalean.Ctx ζ ℓ a b} {Δ₂ : Metalean.Ctx ζ ℓ b c} :
    TeleWF E P Γ (Δ₁ ++ Δ₂) ↔ TeleWF E P Γ Δ₁ ∧ TeleWF E P (Γ ++ Δ₁) Δ₂ := by
  induction Δ₂ with
  | nil => exact ⟨fun h => ⟨h, .nil⟩, fun ⟨h, _⟩ => h⟩
  | snoc Δ' B ih =>
    constructor
    · intro h
      cases h with
      | snoc hpre hB =>
        obtain ⟨h1, h2⟩ := ih.mp hpre
        obtain ⟨u, hPu, hBu⟩ := hB
        refine ⟨h1, .snoc h2 ⟨u, hPu, ?_⟩⟩
        change E[(Γ ++ Δ₁) ++ Δ'] ⊢ B : .sort u
        rwa [Tele.append_assoc]
    · rintro ⟨h1, h2⟩
      cases h2 with
      | snoc h2' hB =>
        obtain ⟨u, hPu, hBu⟩ := hB
        refine .snoc (ih.mpr ⟨h1, h2'⟩) ⟨u, hPu, ?_⟩
        change E[Γ ++ (Δ₁ ++ Δ')] ⊢ B : .sort u
        rwa [← Tele.append_assoc]

theorem ctx_pi_append {ζ : Sigs} {ℓ a b c : Nat}
    (Δ₁ : Metalean.Ctx ζ ℓ a b) (Δ₂ : Metalean.Ctx ζ ℓ b c) (e : Expr ζ ℓ c) :
    (Δ₁ ++ Δ₂).pi e = Δ₁.pi (Δ₂.pi e) := by
  simp only [Metalean.Ctx.pi, Tele.foldr_append]

/-- Reflexive `WorldSubClosed W W (fun _ => false)` for worlds whose installed declaration types
and bodies have no free variables (`CTermFrees`): lets `Stage1Bridge.derives_strengthen_stage1`
and `whnfCert_strengthen_stage1` drop unused/future checker locals from `T` in any world `W`. -/
theorem worldSubClosed_refl (W : World)
    (hTyNoFree : ∀ n d, W.decl n = some d → ∀ i, ¬ CTermFrees W.node d.ty i)
    (hDefNoFree : ∀ n d val hints, W.decl n = some d → d.Safe → d.kind = .Definition val hints →
      ∀ i, ¬ CTermFrees W.node val i)
    (hRecNoFree : ∀ n d np ni nm nmin rules k ind r, W.decl n = some d →
      d.kind = .Recursor np ni nm nmin rules k ind → r ∈ rules.val →
      ∀ i, ¬ CTermFrees W.node r.rhs i) :
    WorldSubClosed W W (fun _ => false) where
  node_eq := rfl
  srcLevel_eq := rfl
  level_eq := rfl
  known_eq := rfl
  natOp_eq := rfl
  authorized_eq := rfl
  decl_clean := fun _ _ => rfl
  decl_new := fun _ h => by cases h
  row_closed := fun _ _ _ _ _ => rfl
  decl_ty_clean := fun n d hd =>
    ⟨fun _ _ => rfl, fun i hi => (hTyNoFree n d hd i hi).elim,
      fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  decl_def_clean := fun n d val hints hd hs hk =>
    ⟨fun _ _ => rfl, fun i hi => (hDefNoFree n d val hints hd hs hk i hi).elim,
      fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  decl_rec_clean := fun n d np ni nm nmin rules k ind r hd hk hmem =>
    ⟨fun _ _ => rfl, fun i hi => (hRecNoFree n d np ni nm nmin rules k ind r hd hk hmem i hi).elim,
      fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- `LvlEval` transfers directly to `RawUnivEval` across any two level-arena maps that agree on all
`U32` handles. -/
theorem rawUnivEval_of_lvlEval {src₁ src₂ : Nat → Option level_ast.Univ}
    (heq : ∀ u : U32, src₁ u.val = src₂ u.val) {l : U32} {u : Lvl}
    (h : LvlEval src₁ l u) : RawUnivEval src₂ l u := by
  induction h with
  | zero hc => exact .zero (by rw [← heq]; exact hc)
  | param hc => exact .param (by rw [← heq]; exact hc)
  | succ hc _ ih => exact .succ (by rw [← heq]; exact hc) ih
  | max hc _ _ ih1 ih2 => exact .max (by rw [← heq]; exact hc) ih1 ih2
  | imax hc _ _ ih1 ih2 => exact .imax (by rw [← heq]; exact hc) ih1 ih2

/-- **`FormerCert` → `Metalean.TeleWF` + `TypeEq`:**
given a type former certificate `FormerCert W T Δ en params np ty (np + ni) ul` (in `L`, with
`LocalsOK` maintained across the `np + ni` opened binders), extracts:
- parameter telescope `Δ_params : Ctx L.ζ L.ps.length 0 np` (`TeleWF L.E`),
- index telescope `Δ_idx : Ctx L.ζ L.ps.length np (np + ni)` (`TeleWF L.E`),
- result sort level `lv : Level L.ps.length` with `LvlDenotes L.ps ul lv`,
- closed denotation `ty'` of `ty` with `L.E[.nil] ⊢ ty' ≡ (Δ_params ++ Δ_idx).pi (.sort lv) typ`. -/
theorem formerCert_to_teleWF {W : World} {g : GenContextC} {T : LocalTable} {Δ : Ctx}
    {en : nbe.Engine} {params : alloc.vec.Vec U32} {np ni : Nat} {ty : U32} {ul : Lvl}
    (hkm : GenKnownMatch W g)
    (huns : Δ.unsafe_ = false)
    (L : LogicalWorld)
    (hnd : ∀ u : U32, W.node u = arenaCell en.t.scope.nodes u.val)
    (hLnd : L.nodes = arenaCell en.t.scope.nodes)
    (hLps : L.ps = Δ.params) (hLu : L.unsafe_ = false)
    (hLsrc : ∀ u : U32, L.srcLevels u.val = arenaCell en.t.u.levels u.val)
    (hfc : FormerCert W T Δ en params np ty (np + ni) ul)
    (d : Nat)
    (hLoc0 : LocalsOK W L .nil VarMap.empty (T Δ.context))
    (hLpair : ∀ (e₁ e₂ : U32),
      WorldAgreesC W g (OpenPairNames W { Δ with locals := T Δ.context } e₁ e₂) L)
    (hxsFresh : ∀ w xs tyF,
      TeleSteps W T Δ (arenaCell en.t.scope.nodes) w xs tyF →
      xs.length = np + ni →
      (∀ k (hk : k < xs.length), BinderFact W T Δ en params np k (xs[k]'hk)) →
      ∀ (k : Nat) (hk : k < xs.length),
        ∃ xi : U32, arenaCell en.t.scope.nodes (xs[k]'hk).1.val = some (.Free xi) ∧
          (∀ (j : Nat) (hj : j < k),
            ∀ xj, arenaCell en.t.scope.nodes (xs[j]'(Nat.lt_trans hj hk)).1.val = some (.Free xj) →
              xj ≠ xi))
    (hstepLoc : ∀ (k : Nat) (Γk : Metalean.Ctx L.ζ L.ps.length 0 k) (ρk : VarMap L.ζ L.ps.length k)
      (Ak : Expr L.ζ L.ps.length k) (uk : Level L.ps.length) (xi : U32),
      (L.E[Γk] ⊢ Ak : .sort uk) →
      LocalsOK W L Γk ρk (T Δ.context) →
      LocalsOK W L (Γk.snoc Ak) (ρk.wk.extendLoc xi.val (.var (Fin.last k))) (T Δ.context)) :
    ∃ (Δ_params : Metalean.Ctx L.ζ L.ps.length 0 np)
      (Δ_idx : Metalean.Ctx L.ζ L.ps.length np (np + ni))
      (lv : Level L.ps.length) (ty' : Expr L.ζ L.ps.length 0),
      TeleWF L.E (fun _ => True) .nil Δ_params ∧
      TeleWF L.E (fun _ => True) Δ_params Δ_idx ∧
      LvlDenotes L.ps ul lv ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ty ty' ∧
      ExprProjTeleOK L.E L.B L.nodes ty ty' ∧
      (L.E[.nil] ⊢ ty' ≡ (Δ_params ++ Δ_idx).pi (.sort lv) typ) := by
  obtain ⟨τ, u, w, xs, tyF, s, l, hInf, hWh, hW, hTS, hLen, hS, hCs, hLv, hBfs⟩ := hfc
  have hNilOK : L.E[(.nil : Metalean.Ctx L.ζ L.ps.length 0 0)] ⊢ ok := .nil
  have hSub0 : SubstEquiv L.E .nil Subst.id (varTele (.nil : Metalean.Ctx L.ζ L.ps.length 0 0)).letSubst := by
    rw [varTele_letSubst]; exact fun _ => .inl rfl
  have hβ0 : RigidDomBelow (VarMap.empty : VarMap L.ζ L.ps.length 0).rigid d :=
    fun _ h => absurd rfl h
  have hFree0 : FreeMapAgrees (VarMap.empty : VarMap L.ζ L.ps.length 0).loc (fun _ => none) Subst.id :=
    ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  have havTy : ∀ i, Avoids W ty i := avoids_of_replays_infer_empty hInf
  -- 1. Soundness of `ty : Sort u` and `ty ↦ w`.
  have hW_step : ∃ (ty' w' : Expr L.ζ L.ps.length 0) (uw : Level L.ps.length),
      (∀ i, Avoids W w i) ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ty ty' ∧
      ExprProjTeleOK L.E L.B L.nodes ty ty' ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) w w' ∧
      ExprProjTeleOK L.E L.B L.nodes w w' ∧
      (L.E[.nil] ⊢ w' : .sort uw) ∧
      (L.E[.nil] ⊢ ty' ≡ w' typ) := by
    rcases hW with hwEq | hcert
    · subst hwEq
      obtain ⟨lv0, ty', _, hD, hP, hTy, _⟩ :=
        replays_infer_sort_sound hkm hInf hWh huns L
          ((hLpair w w).of_sub fun _ hc => by
            rcases hc with h1 | h2
            · exact .inl h1
            · exact .inr (.inl h2))
          hLps hLu d .nil VarMap.empty (varTele .nil) (fun _ => none) Subst.id hNilOK
          (CtxEquiv.refl hNilOK) hSub0 (envTyped_id hNilOK) hβ0 hLoc0 hFree0 (fun _ _ => havTy _)
      have hTy' : L.E[.nil] ⊢ ty' : .sort lv0 := by simpa [Expr.subst_id] using hTy
      exact ⟨ty', ty', lv0, havTy, hD, hP, hD, hP, hTy', TypeEq.ofDefEq hTy'⟩
    · have ⟨_, _, _, _, _, _, _, _, hcw1, _, _, _, _⟩ := hcert
      have havW : ∀ i, Avoids W w i := avoids_of_replays_infer_empty hcw1
      obtain ⟨_, lvw, ty', w', hTyD, hTyP, hWD, hWP, _, hWty, hTyW⟩ :=
        whnfCert_sound hkm hcert huns L (hLpair ty w) hLps hLu d .nil VarMap.empty
          (varTele .nil) (fun _ => none) Subst.id hNilOK (CtxEquiv.refl hNilOK) hSub0
          (envTyped_id hNilOK) hβ0 hLoc0 hFree0 (fun _ _ => havTy _) (fun _ _ => havW _)
      exact ⟨ty', w', lvw, havW, hTyD, hTyP, hWD, hWP,
        by simpa [Expr.subst_id] using hWty, by simpa [Expr.subst_id] using hTyW⟩
  obtain ⟨ty', w', uw, havW, hTyD, hTyP, hWD, hWP, hWty, hTyW⟩ := hW_step
  -- 2. Walk `TeleSteps` from `.nil` to `Δ_out` of length `xs.length = np + ni`.
  have hfresh0 : ∀ (k : Nat) (hk : k < xs.length),
      ∃ xi : U32, arenaCell en.t.scope.nodes (xs[k]'hk).1.val = some (.Free xi) ∧
        (fun _ => (none : Option (Var 0))) xi = none ∧
        (∀ (j : Nat) (hj : j < k),
          ∀ xj, arenaCell en.t.scope.nodes (xs[j]'(Nat.lt_trans hj hk)).1.val = some (.Free xj) →
            xj ≠ xi) := by
    intro k hk
    obtain ⟨xi, hcell, hdisj⟩ := hxsFresh w xs tyF hTS hLen hBfs k hk
    exact ⟨xi, hcell, rfl, hdisj⟩
  obtain ⟨Δ_out, φF, ρF, tyF', uF, hTeleOut, hβF, hLocF, hFreeF, havF, hFD, hFP, hFty, hWpi⟩ :=
    teleSteps_to_teleWF hkm huns L hnd hLnd hLps hLu hTS .nil VarMap.empty (fun _ => none) w' uw
      hNilOK hβ0 hLoc0 hFree0 havW hWD hWP hWty hLpair hfresh0 hstepLoc
  have hΓF : L.E[Δ_out] ⊢ ok := by
    have h0 : L.E[(.nil : Metalean.Ctx L.ζ L.ps.length 0 0) ++ Δ_out] ⊢ ok :=
      teleWF_ctxWF hNilOK hTeleOut
    simpa using h0
  have hFD' : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Δ_out) φF tyF tyF' := by
    simpa using hFD
  have hFty' : L.E[Δ_out] ⊢ tyF' : .sort uF := by simpa using hFty
  have hLocF' : LocalsOK W L Δ_out ρF (T Δ.context) := by simpa using hLocF
  have hSubF : SubstEquiv L.E Δ_out Subst.id (varTele Δ_out).letSubst := by
    rw [varTele_letSubst]; exact fun _ => .inl rfl
  -- 3. End reduction `tyF ↦ s` where `s` is `.Sort l` with `LvlEval l ul`.
  have hS_step : ∃ (lv : Level L.ps.length),
      LvlDenotes L.ps ul lv ∧ (L.E[Δ_out] ⊢ tyF' ≡ .sort lv typ) := by
    have hSortInv : ∀ (s' : Expr L.ζ L.ps.length (0 + xs.length)),
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Δ_out) φF s s' →
        ∃ lv : Level L.ps.length, s' = .sort lv ∧ LvlDenotes L.ps ul lv := by
      intro s' hSD
      cases hSD with
      | @sort _ _ _ _ _ l0 lv hcs' hlvD =>
        rw [hLnd, hCs] at hcs'; cases hcs'
        have hRaw : RawUnivEval L.srcLevels l ul :=
          rawUnivEval_of_lvlEval (fun u => (hLsrc u).symm) hLv
        exact ⟨lv, rfl, UnivDenotes_lvlDenotes hlvD hRaw⟩
      | bound _ hc' | free hc' _ | const hc' _ _ _ _ | app hc' _ _ | lam hc' _ _
      | pi hc' _ _ | letE hc' _ _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
        rw [hLnd, hCs] at hc'; cases hc'
    rcases hS with rfl | hcert
    · obtain ⟨lv, hEq, hDen⟩ := hSortInv tyF' hFD'
      subst hEq
      exact ⟨lv, hDen, TypeEq.ofDefEq hFty'⟩
    · have ⟨_, _, _, _, _, _, hce1, hce2, hcw1, _, _, _, _⟩ := hcert
      have havS : ∀ i, Avoids W s i := avoids_of_replays_infer_empty hcw1
      obtain ⟨_, _, tyF₁, s', hFD1, _, hSD, _, _, _, hEq1⟩ :=
        whnfCert_sound hkm hcert huns L (hLpair tyF s) hLps hLu d Δ_out ρF
          (varTele Δ_out) φF Subst.id hΓF (by rw [varTele_toCtx]; exact CtxEquiv.refl hΓF)
          hSubF (envTyped_id hΓF) hβF hLocF' hFreeF (fun _ _ => havF _) (fun _ _ => havS _)
      obtain ⟨lv, hSeq, hDen⟩ := hSortInv s' hSD
      subst hSeq
      obtain ⟨lv0, tyF₀, _, _, _, _, huniq0⟩ :=
        replays_infer_sort_sound hkm hce1 hce2 huns L
          ((hLpair tyF s).of_sub fun _ hc => by
            rcases hc with h1 | h2
            · exact .inl h1
            · exact .inr (.inl h2))
          hLps hLu d Δ_out ρF (varTele Δ_out) φF Subst.id hΓF
          (by rw [varTele_toCtx]; exact CtxEquiv.refl hΓF) hSubF (envTyped_id hΓF)
          hβF hLocF' hFreeF (fun _ _ => havF _)
      have hU1 : L.E[Δ_out] ⊢ tyF₀ ≡ tyF₁ : .sort lv0 := by simpa [Expr.subst_id] using huniq0 tyF₁ hFD1
      have hU2 : L.E[Δ_out] ⊢ tyF₀ ≡ tyF' : .sort lv0 := by simpa [Expr.subst_id] using huniq0 tyF' hFD'
      have hF1 : L.E[Δ_out] ⊢ tyF' ≡ tyF₁ typ := TypeEq.ofDefEq (hU2.symm.trans hU1)
      have hEq1' : L.E[Δ_out] ⊢ tyF₁ ≡ .sort lv typ := by simpa [Expr.subst_id] using hEq1
      exact ⟨lv, hDen, hF1.trans hEq1'⟩
  obtain ⟨lv, hLvDen, hFsort⟩ := hS_step
  -- 4. Combine `ty' ≡ w' ≡ Δ_out.pi tyF' ≡ Δ_out.pi (.sort lv)` and split `Δ_out` at `np`.
  have hPiSort : L.E[.nil] ⊢ Δ_out.pi tyF' ≡ Δ_out.pi (.sort lv) typ :=
    typeEq_pi_cod hTeleOut (by simpa using hFsort)
  have hTyPi : L.E[.nil] ⊢ ty' ≡ Δ_out.pi (.sort lv) typ := (hTyW.trans hWpi).trans hPiSort
  have hLen0 : 0 + xs.length = np + ni := by omega
  let Δ_cast : Metalean.Ctx L.ζ L.ps.length 0 (np + ni) := Δ_out.castEnd hLen0
  have hCastWF : TeleWF L.E (fun _ => True) .nil Δ_cast := teleWF_castEnd hLen0 hTeleOut
  have hCastPi : Δ_cast.pi (.sort lv) = Δ_out.pi (.sort lv) :=
    castEnd_pi_sort hLen0 Δ_out lv
  let Δ_params : Metalean.Ctx L.ζ L.ps.length 0 np := (splitTele0 Δ_cast).1
  let Δ_idx : Metalean.Ctx L.ζ L.ps.length np (np + ni) := (splitTele0 Δ_cast).2
  have hSplitEq : Δ_params ++ Δ_idx = Δ_cast := splitTele0_append Δ_cast
  have hSplitWF : TeleWF L.E (fun _ => True) .nil Δ_params ∧
      TeleWF L.E (fun _ => True) Δ_params Δ_idx := by
    have h := teleWF_append_iff.mp (hSplitEq.symm ▸ hCastWF)
    exact ⟨h.1, by simpa using h.2⟩
  refine ⟨Δ_params, Δ_idx, lv, ty', hSplitWF.1, hSplitWF.2, hLvDen, hTyD, hTyP, ?_⟩
  rwa [← hCastPi, ← hSplitEq] at hTyPi

/-! ### 3. `bindRaw` / `apps` Denotation & `FieldCert` Level Bridges -/

private theorem forall₂_append_singleton_inv {α β : Type _} {R : α → β → Prop}
    {xs : List α} {x : α} {ys : List β} {y : β}
    (h : List.Forall₂ R (xs ++ [x]) (ys ++ [y])) :
    List.Forall₂ R xs ys ∧ R x y := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      cases h with
      | cons hxy hnil => cases hnil; exact ⟨.nil, hxy⟩
    | cons y' ys' =>
      have hl := h.length_eq; simp at hl
  | cons x' xs' ih =>
    cases ys with
    | nil =>
      have hl := h.length_eq; simp at hl
    | cons y' ys' =>
      cases h with
      | cons hxy hrest =>
        obtain ⟨h1, h2⟩ := ih hrest
        exact ⟨.cons hxy h1, h2⟩

/-- Iterated `ExprDenotes.app` over `List.foldl .app head args`. -/
theorem exprDenotes_foldl_app {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {k m : Nat} {Ξ : LocalTele ζ ps.length k m} {φ : U32 → Option (Var k)}
    {args : List RawTerm} {argExprs : List (Expr ζ ps.length k)} :
    ∀ {e hd : U32} {rhd : RawTerm} {hd' : Expr ζ ps.length k},
      RawTermDenotes nodes hd rhd →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ hd hd' →
      ExprProjTeleOK E B nodes hd hd' →
      List.Forall₂ (fun r a' => ∃ a : U32, RawTermDenotes nodes a r ∧
        ExprDenotes E K B nodes levels ps hnodup Ξ φ a a' ∧ ExprProjTeleOK E B nodes a a')
        args argExprs →
      RawTermDenotes nodes e (args.foldl .app rhd) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (argExprs.foldl .app hd') ∧
      ExprProjTeleOK E B nodes e (argExprs.foldl .app hd') := by
  induction args using List.reverseRecOn generalizing argExprs with
  | nil =>
    intro e hd rhd hd' hRhd hDhd hPhd hArgs hE
    cases hArgs
    exact exprDenotes_rawTerm_eq hRhd hE hDhd hPhd
  | append_singleton rs r ih =>
    intro e hd rhd hd' hRhd hDhd hPhd hArgs hE
    have hlen : argExprs.length = rs.length + 1 := by
      have := hArgs.length_eq; simpa using this.symm
    obtain ⟨as', a', rfl⟩ : ∃ as' a', argExprs = as' ++ [a'] := by
      have hne : argExprs ≠ [] := by intro h; simp [h] at hlen
      exact ⟨argExprs.dropLast, argExprs.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    obtain ⟨hTail, a, hRa, hDa, hPa⟩ := forall₂_append_singleton_inv hArgs
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hE ⊢
    cases hE with
    | app hc hf ha =>
      obtain ⟨df, pf⟩ := ih hRhd hDhd hPhd hTail hf
      obtain ⟨da, pa⟩ := exprDenotes_rawTerm_eq hRa ha hDa hPa
      exact ⟨.app hc df da, .app hc pf pa⟩

/-- Close a stack of free variables `clos` (head = innermost binder at de Bruijn depth `d`,
tail = outer binders at depths `d + 1, d + 2, ...`). -/
def closeStack (r : RawTerm) : List U32 → Nat → RawTerm
  | [], _ => r
  | x :: xs, d => closeStack (r.close x d) xs (d + 1)

theorem closeStack_binderRaw (lam : Bool) (rT rb : RawTerm) :
    ∀ (clos : List U32) (d : Nat),
      closeStack (binderRaw lam rT rb) clos d =
        binderRaw lam (closeStack rT clos d) (closeStack rb clos (d + 1))
  | [], _ => rfl
  | x :: xs, d => by
    have h1 : (binderRaw lam rT rb).close x d = binderRaw lam (rT.close x d) (rb.close x (d + 1)) := by
      cases lam <;> rfl
    simp only [closeStack, h1]
    exact closeStack_binderRaw lam (rT.close x d) (rb.close x (d + 1)) xs (d + 1)

/-- Extend `φ` by a reversed stack `clos` (head = newest/innermost variable `⟨k + clos.length - 1, _⟩`,
tail = earlier variables), matching `closeStack`. -/
def extendFreeStack : {k : Nat} → (U32 → Option (Var k)) → (clos : List U32) →
    U32 → Option (Var (k + clos.length))
  | _, φ, [] => φ
  | _, φ, x :: xs => extendFree (extendFreeStack φ xs) x

/-- Multi-variable closing invariance (`closeStack`): abstracting a stack of fresh free variables
`clos` back into de Bruijn indices `0, 1, ..., clos.length - 1` yields the exact same
`Metalean.Expr` under `liftFreeN clos.length φ` (no intermediate arena handles required!). -/
private theorem exprDenotes_closeStack_aux {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {k : Nat} (φ₀ : U32 → Option (Var k)) (clos : List U32)
    (_hfresh : ∀ x ∈ clos, φ₀ x = none) (hndClos : clos.Nodup) :
    ∀ {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ : U32 → Option (Var n)}
      {e : U32} {e' : Expr ζ ps.length n},
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e e' →
      ExprProjTeleOK E B nodes e e' →
      ∀ (d : Nat) (hn : n = k + clos.length + d),
      (∀ fv, φ fv = (liftFreeN d (extendFreeStack φ₀ clos) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) →
      ∀ {rb : RawTerm} {eCl : U32},
      RawTermDenotes nodes e rb →
      RawTermDenotes nodes eCl (closeStack rb clos d) →
      ExprDenotes E K B nodes levels ps hnodup Ξ
        (fun fv => (liftFreeN d (liftFreeN clos.length φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) eCl e' ∧
      ExprProjTeleOK E B nodes eCl e' := by
  have hcloseBound : ∀ (idx : Nat) (cs : List U32) (d : Nat),
      closeStack (.bound idx) cs d = .bound idx := by
    intro idx cs; induction cs with
    | nil => intro _; rfl
    | cons x xs ih => intro d; exact ih (d + 1)
  have hcloseSort : ∀ (l : U32) (cs : List U32) (d : Nat),
      closeStack (.sort l) cs d = .sort l := by
    intro l cs; induction cs with
    | nil => intro _; rfl
    | cons x xs ih => intro d; exact ih (d + 1)
  have hcloseConst : ∀ (nm : U32) (us : List U32) (cs : List U32) (d : Nat),
      closeStack (.const nm us) cs d = .const nm us := by
    intro nm us cs; induction cs with
    | nil => intro _; rfl
    | cons x xs ih => intro d; exact ih (d + 1)
  have hcloseNat : ∀ (kn : Nat) (cs : List U32) (d : Nat),
      closeStack (.natLit kn) cs d = .natLit kn := by
    intro kn cs; induction cs with
    | nil => intro _; rfl
    | cons x xs ih => intro d; exact ih (d + 1)
  have hcloseStr : ∀ (s : String) (cs : List U32) (d : Nat),
      closeStack (.strLit s) cs d = .strLit s := by
    intro s cs; induction cs with
    | nil => intro _; rfl
    | cons x xs ih => intro d; exact ih (d + 1)
  have hcloseApp : ∀ (rf ra : RawTerm) (cs : List U32) (d : Nat),
      closeStack (.app rf ra) cs d = .app (closeStack rf cs d) (closeStack ra cs d) := by
    intro rf ra cs; induction cs generalizing rf ra with
    | nil => intro _; rfl
    | cons x xs ih => intro d; exact ih _ _ (d + 1)
  have hcloseLam : ∀ (rt rb : RawTerm) (cs : List U32) (d : Nat),
      closeStack (.lam rt rb) cs d = .lam (closeStack rt cs d) (closeStack rb cs (d + 1)) := by
    intro rt rb cs; induction cs generalizing rt rb with
    | nil => intro _; rfl
    | cons x xs ih => intro d; exact ih _ _ (d + 1)
  have hclosePi : ∀ (rt rb : RawTerm) (cs : List U32) (d : Nat),
      closeStack (.pi rt rb) cs d = .pi (closeStack rt cs d) (closeStack rb cs (d + 1)) := by
    intro rt rb cs; induction cs generalizing rt rb with
    | nil => intro _; rfl
    | cons x xs ih => intro d; exact ih _ _ (d + 1)
  have hcloseLet : ∀ (rt rv rb : RawTerm) (cs : List U32) (d : Nat),
      closeStack (.letE rt rv rb) cs d =
        .letE (closeStack rt cs d) (closeStack rv cs d) (closeStack rb cs (d + 1)) := by
    intro rt rv rb cs; induction cs generalizing rt rv rb with
    | nil => intro _; rfl
    | cons x xs ih => intro d; exact ih _ _ _ (d + 1)
  have hcloseProj : ∀ (o idx : U32) (rs : RawTerm) (cs : List U32) (d : Nat),
      closeStack (.proj o idx rs) cs d = .proj o idx (closeStack rs cs d) := by
    intro o idx rs cs; induction cs generalizing rs with
    | nil => intro _; rfl
    | cons x xs ih => intro d; exact ih _ (d + 1)
  have hcloseFree : ∀ (fv : U32) (cs : List U32) (d : Nat) (hnd : cs.Nodup),
      (∀ (j : Nat) (hj : j < cs.length), cs[j]'hj = fv → closeStack (.free fv) cs d = .bound (d + j)) ∧
      (fv ∉ cs → closeStack (.free fv) cs d = .free fv) := by
    intro fv cs; induction cs with
    | nil => intro d _; exact ⟨fun _ hj => absurd hj (by simp), fun _ => rfl⟩
    | cons x xs ih =>
      intro d hnd
      obtain ⟨hxmem, hndxs⟩ := List.nodup_cons.mp hnd
      refine ⟨fun j hj heq => ?_, fun hnot => ?_⟩
      · cases j with
        | zero =>
          simp only [List.getElem_cons_zero] at heq; subst heq
          simp only [closeStack, RawTerm.close, ↓reduceIte]
          rw [hcloseBound, Nat.add_zero]
        | succ j' =>
          simp only [List.getElem_cons_succ] at heq
          have hj' : j' < xs.length := by simpa using hj
          have hne : fv ≠ x := fun h => hxmem (h ▸ heq ▸ List.getElem_mem hj')
          simp only [closeStack, RawTerm.close, hne, ↓reduceIte]
          rw [(ih (d + 1) hndxs).1 j' hj' heq]
          congr 1; omega
      · have hne : fv ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
        have hnotxs : fv ∉ xs := fun h => hnot (List.mem_cons_of_mem _ h)
        simp only [closeStack, RawTerm.close, hne, ↓reduceIte]
        exact (ih (d + 1) hndxs).2 hnotxs
  have hextFree : ∀ (fv : U32) (cs : List U32) (hnd : cs.Nodup),
      (∀ (j : Nat) (hj : j < cs.length), cs[j]'hj = fv →
        extendFreeStack φ₀ cs fv = some ⟨k + cs.length - 1 - j, by omega⟩) ∧
      (fv ∉ cs →
        extendFreeStack φ₀ cs fv = liftFreeN cs.length φ₀ fv) := by
    intro fv cs; induction cs with
    | nil => intro _; exact ⟨fun _ hj => absurd hj (by simp), fun _ => rfl⟩
    | cons x xs ih =>
      intro hnd
      obtain ⟨hxmem, hndxs⟩ := List.nodup_cons.mp hnd
      refine ⟨fun j hj heq => ?_, fun hnot => ?_⟩
      · cases j with
        | zero =>
          simp only [List.getElem_cons_zero] at heq; subst heq
          simp only [extendFreeStack, extendFree, ↓reduceIte, Option.some.injEq]
          exact Fin.ext (by simp [List.length_cons])
        | succ j' =>
          simp only [List.getElem_cons_succ] at heq
          have hj' : j' < xs.length := by simpa using hj
          have hne : fv ≠ x := fun h => hxmem (h ▸ heq ▸ List.getElem_mem hj')
          simp only [extendFreeStack, extendFree, hne, ↓reduceIte, liftFree]
          rw [(ih hndxs).1 j' hj' heq, Option.map_some]
          exact congrArg some (Fin.ext (by dsimp; omega))
      · have hne : fv ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
        have hnotxs : fv ∉ xs := fun h => hnot (List.mem_cons_of_mem _ h)
        simp only [extendFreeStack, extendFree, hne, ↓reduceIte, liftFree]
        rw [(ih hndxs).2 hnotxs]; rfl
  intro n m Ξ φ e e' hden
  induction hden with
  | @bound n m Ξ φ e idx hlt hc =>
    intro _ d _ _ rb eCl hrb heCl
    cases hrb with
    | bound hc' =>
      rw [hc] at hc'; cases hc'
      rw [hcloseBound] at heCl
      obtain ⟨idx2, hc2, hval⟩ := rtd_bound_inv heCl
      have hidx : idx2 = idx := UScalar.eq_of_val_eq hval
      subst hidx
      exact ⟨.bound hlt hc2, .bound hc2⟩
    | free hc' | sort hc' | const hc' | app hc' _ _ | lam hc' _ _ | pi hc' _ _
    | letE hc' _ _ _ | natLit hc' | strLit hc' | proj hc' _ => rw [hc] at hc'; cases hc'
  | @free n m Ξ φ e fv v hc hfv =>
    intro _ d hn hφ rb eCl hrb heCl
    cases hrb with
    | free hc' =>
      rw [hc] at hc'; cases hc'
      by_cases hmem : fv ∈ clos
      · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
        rw [(hcloseFree fv clos d hndClos).1 j hj hget] at heCl
        obtain ⟨idx2, hc2, hval⟩ := rtd_bound_inv heCl
        rw [hφ fv, liftFreeN_apply, (hextFree fv clos hndClos).1 j hj hget] at hfv
        simp only [Option.map_some, Option.some.injEq] at hfv
        have hvEq : v = ⟨n - 1 - idx2.val, by omega⟩ := by
          cases hfv; exact Fin.ext (by dsimp; omega)
        rw [hvEq]
        exact ⟨.bound (by omega) hc2, .bound hc2⟩
      · rw [(hcloseFree fv clos d hndClos).2 hmem] at heCl
        cases heCl with | free hc2 =>
        rw [hφ fv, liftFreeN_apply, (hextFree fv clos hndClos).2 hmem, ← liftFreeN_apply] at hfv
        exact ⟨.free hc2 hfv, .free hc2⟩
    | bound hc' | sort hc' | const hc' | app hc' _ _ | lam hc' _ _ | pi hc' _ _
    | letE hc' _ _ _ | natLit hc' | strLit hc' | proj hc' _ => rw [hc] at hc'; cases hc'
  | @sort n m Ξ φ e l u hc hu =>
    intro _ d _ _ rb eCl hrb heCl
    cases hrb with
    | sort hc' =>
      rw [hc] at hc'; cases hc'
      rw [hcloseSort] at heCl
      cases heCl with | sort hc2 => exact ⟨.sort hc2 hu, .sort hc2⟩
    | bound hc' | free hc' | const hc' | app hc' _ _ | lam hc' _ _ | pi hc' _ _
    | letE hc' _ _ _ | natLit hc' | strLit hc' | proj hc' _ => rw [hc] at hc'; cases hc'
  | @const n m Ξ φ e cname us ls occ rc t hc hres hco hls hdt =>
    intro _ d _ _ rb eCl hrb heCl
    cases hrb with
    | const hc' =>
      rw [hc] at hc'; cases hc'
      rw [hcloseConst] at heCl
      obtain ⟨us2, hc2, hus2⟩ := rtd_const_inv heCl
      exact ⟨.const hc2 hres hco (by rwa [hus2]) hdt, .const hc2⟩
    | bound hc' | free hc' | sort hc' | app hc' _ _ | lam hc' _ _ | pi hc' _ _
    | letE hc' _ _ _ | natLit hc' | strLit hc' | proj hc' _ => rw [hc] at hc'; cases hc'
  | @app n m Ξ φ e f a f' a' hc _ _ ihf iha =>
    intro hpt d hn hφ rb eCl hrb heCl
    cases hrb with
    | app hc' hrf hra =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | app hcp hptf hpta =>
        rw [hc] at hcp; cases hcp
        rw [hcloseApp] at heCl
        cases heCl with | app hc2 hf2 ha2 =>
        obtain ⟨df, pf⟩ := ihf hptf d hn hφ hrf hf2
        obtain ⟨da, pa⟩ := iha hpta d hn hφ hra ha2
        exact ⟨.app hc2 df da, .app hc2 pf pa⟩
      | const hcp | natLit hcp | strLit hcp => rw [hc] at hcp; cases hcp
    | bound hc' | free hc' | sort hc' | const hc' | lam hc' _ _ | pi hc' _ _
    | letE hc' _ _ _ | natLit hc' | strLit hc' | proj hc' _ => rw [hc] at hc'; cases hc'
  | @lam n m Ξ φ e t b t' b' hc _ _ iht ihb =>
    intro hpt d hn hφ rb eCl hrb heCl
    cases hrb with
    | lam hc' hrt hrb' =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | lam hcp hptt hptb =>
        rw [hc] at hcp; cases hcp
        rw [hcloseLam] at heCl
        cases heCl with | lam hc2 ht2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hptt d hn hφ hrt ht2
        have hφ' : ∀ fv, liftFree φ fv =
            (liftFreeN (d + 1) (extendFreeStack φ₀ clos) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1))) := by
          intro fv; simp only [liftFree, hφ fv, liftFreeN, Option.map_map]
          cases h : liftFreeN d (extendFreeStack φ₀ clos) fv <;> rfl
        obtain ⟨db, pb⟩ := ihb hptb (d + 1) (by omega) hφ' hrb' hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (liftFreeN clos.length φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (liftFreeN clos.length φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases h : liftFreeN d (liftFreeN clos.length φ₀) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.lam hc2 dt db, .lam hc2 pt pb⟩
      | const hcp | natLit hcp | strLit hcp => rw [hc] at hcp; cases hcp
    | bound hc' | free hc' | sort hc' | const hc' | app hc' _ _ | pi hc' _ _
    | letE hc' _ _ _ | natLit hc' | strLit hc' | proj hc' _ => rw [hc] at hc'; cases hc'
  | @pi n m Ξ φ e t b t' b' hc _ _ iht ihb =>
    intro hpt d hn hφ rb eCl hrb heCl
    cases hrb with
    | pi hc' hrt hrb' =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | pi hcp hptt hptb =>
        rw [hc] at hcp; cases hcp
        rw [hclosePi] at heCl
        cases heCl with | pi hc2 ht2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hptt d hn hφ hrt ht2
        have hφ' : ∀ fv, liftFree φ fv =
            (liftFreeN (d + 1) (extendFreeStack φ₀ clos) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1))) := by
          intro fv; simp only [liftFree, hφ fv, liftFreeN, Option.map_map]
          cases h : liftFreeN d (extendFreeStack φ₀ clos) fv <;> rfl
        obtain ⟨db, pb⟩ := ihb hptb (d + 1) (by omega) hφ' hrb' hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (liftFreeN clos.length φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (liftFreeN clos.length φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases h : liftFreeN d (liftFreeN clos.length φ₀) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.pi hc2 dt db, .pi hc2 pt pb⟩
      | const hcp | natLit hcp | strLit hcp => rw [hc] at hcp; cases hcp
    | bound hc' | free hc' | sort hc' | const hc' | app hc' _ _ | lam hc' _ _
    | letE hc' _ _ _ | natLit hc' | strLit hc' | proj hc' _ => rw [hc] at hc'; cases hc'
  | @letE n m Ξ φ e t v b t' v' b' hc _ _ _ iht ihv ihb =>
    intro hpt d hn hφ rb eCl hrb heCl
    cases hrb with
    | letE hc' hrt hrv hrb' =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | letE hcp hptt hptv hptb =>
        rw [hc] at hcp; cases hcp
        rw [hcloseLet] at heCl
        cases heCl with | letE hc2 ht2 hv2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hptt d hn hφ hrt ht2
        obtain ⟨dv, pv⟩ := ihv hptv d hn hφ hrv hv2
        have hφ' : ∀ fv, liftFree φ fv =
            (liftFreeN (d + 1) (extendFreeStack φ₀ clos) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1))) := by
          intro fv; simp only [liftFree, hφ fv, liftFreeN, Option.map_map]
          cases h : liftFreeN d (extendFreeStack φ₀ clos) fv <;> rfl
        obtain ⟨db, pb⟩ := ihb hptb (d + 1) (by omega) hφ' hrb' hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (liftFreeN clos.length φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (liftFreeN clos.length φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases h : liftFreeN d (liftFreeN clos.length φ₀) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.letE hc2 dt dv db, .letE hc2 pt pv pb⟩
      | const hcp | natLit hcp | strLit hcp => rw [hc] at hcp; cases hcp
    | bound hc' | free hc' | sort hc' | const hc' | app hc' _ _ | lam hc' _ _ | pi hc' _ _
    | natLit hc' | strLit hc' | proj hc' _ => rw [hc] at hc'; cases hc'
  | @natLit n m Ξ φ e kn t hc hlit =>
    intro _ d _ _ rb eCl hrb heCl
    cases hrb with
    | natLit hc' =>
      rw [hc] at hc'; cases hc'
      rw [hcloseNat] at heCl
      obtain ⟨k2, hc2, hval⟩ := rtd_natLit_inv heCl
      exact ⟨.natLit hc2 (by rwa [hval]), .natLit hc2⟩
    | bound hc' | free hc' | sort hc' | const hc' | app hc' _ _ | lam hc' _ _ | pi hc' _ _
    | letE hc' _ _ _ | strLit hc' | proj hc' _ => rw [hc] at hc'; cases hc'
  | @strLit n m Ξ φ e s t hc hlit =>
    intro _ d _ _ rb eCl hrb heCl
    cases hrb with
    | strLit hc' =>
      rw [hc] at hc'; cases hc'
      rw [hcloseStr] at heCl
      cases heCl with | strLit hc2 => exact ⟨.strLit hc2 hlit, .strLit hc2⟩
    | bound hc' | free hc' | sort hc' | const hc' | app hc' _ _ | lam hc' _ _ | pi hc' _ _
    | letE hc' _ _ _ | natLit hc' | proj hc' _ => rw [hc] at hc'; cases hc'
  | @proj ι η n m Ξ φ e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx dec
      hc hres hco hdec huniq hlt hfi _ hsty hok hgp ihs =>
    intro hpt d hn hφ rb eCl hrb heCl
    cases hrb with
    | proj hc' hrs =>
      rw [hc] at hc'; cases hc'
      obtain ⟨hpts, hptok⟩ := exprProjTeleOK_proj_inv hc hres hco hdec hpt
      rw [hcloseProj] at heCl
      cases heCl with | proj hc2 hs2 =>
      obtain ⟨ds, ps'⟩ := ihs hpts d hn hφ hrs hs2
      exact ⟨.proj hc2 hres hco hdec huniq hlt hfi ds hsty hok hgp,
        .proj hc2 hres hco hdec huniq hlt hfi ps' hptok⟩
    | bound hc' | free hc' | sort hc' | const hc' | app hc' _ _ | lam hc' _ _
    | pi hc' _ _ | letE hc' _ _ _ | natLit hc' | strLit hc' => rw [hc] at hc'; cases hc'

/-- Multi-variable closing invariance (`closeStack`) at `d = 0`. -/
theorem exprDenotes_closeStack {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {k m : Nat} {φ : U32 → Option (Var k)} {clos : List U32}
    {Ξ : LocalTele ζ ps.length (k + clos.length) m}
    {b eCl : U32} {b' : Expr ζ ps.length (k + clos.length)} {rb : RawTerm}
    (hfresh : ∀ x ∈ clos, φ x = none) (hndClos : clos.Nodup)
    (hden : ExprDenotes E K B nodes levels ps hnodup Ξ (extendFreeStack φ clos) b b')
    (hpt : ExprProjTeleOK E B nodes b b')
    (hrb : RawTermDenotes nodes b rb)
    (heCl : RawTermDenotes nodes eCl (closeStack rb clos 0)) :
    ExprDenotes E K B nodes levels ps hnodup Ξ (liftFreeN clos.length φ) eCl b' ∧
    ExprProjTeleOK E B nodes eCl b' := by
  have h := exprDenotes_closeStack_aux φ clos hfresh hndClos hden hpt 0 rfl
    (fun fv => by simp only [liftFreeN]; cases h : extendFreeStack φ clos fv <;> simp) hrb heCl
  have heq : (fun fv => (liftFreeN 0 (liftFreeN clos.length φ) fv).map
      (fun v => (⟨v.val, by omega⟩ : Var (k + clos.length)))) = liftFreeN clos.length φ := by
    funext fv; simp only [liftFreeN]; cases h : liftFreeN clos.length φ fv <;> simp
  rw [heq] at h
  exact h

/-- Structural witness that a list of binder pairs `xs` (with fresh distinct free variables)
denotes a `Metalean` telescope `Δ` starting from `(Ξ, φ)` with already-stacked closed variables
`clos`. -/
inductive BindRawDenotes {ζ : Sigs} (E : Env ζ) (K : HeadRuleSet ζ)
    {pre : punitEnv.as ⟶ E.as} (B : BindingTable E pre)
    (nodes : Nat → Option expr_ast.Node) (levels : Nat → Option level_ast.Univ)
    (ps : List U32) (hnodup : ps.Nodup) {k : Nat} (φ₀ : U32 → Option (Var k)) :
    {m m' : Nat} → (clos : List U32) →
    LocalTele ζ ps.length (k + clos.length) m →
    List (U32 × RawTerm) →
    (clos' : List U32) →
    Metalean.Ctx ζ ps.length (k + clos.length) (k + clos'.length) →
    LocalTele ζ ps.length (k + clos'.length) m' → Prop where
  | nil {m : Nat} {clos : List U32} {Ξ : LocalTele ζ ps.length (k + clos.length) m} :
      BindRawDenotes E K B nodes levels ps hnodup φ₀ clos Ξ List.nil clos .nil Ξ
  | cons {m m' : Nat} {clos : List U32} {Ξ : LocalTele ζ ps.length (k + clos.length) m}
      {xi : U32} {rT : RawTerm} {ty : U32} {A : Expr ζ ps.length (k + clos.length)}
      {rest : List (U32 × RawTerm)} {clos' : List U32}
      {Δ_rest : Metalean.Ctx ζ ps.length (k + (xi :: clos).length) (k + clos'.length)}
      {Ξ' : LocalTele ζ ps.length (k + clos'.length) m'} :
      φ₀ xi = none → xi ∉ clos →
      RawTermDenotes nodes ty rT →
      ExprDenotes E K B nodes levels ps hnodup Ξ (extendFreeStack φ₀ clos) ty A →
      ExprProjTeleOK E B nodes ty A →
      BindRawDenotes E K B nodes levels ps hnodup φ₀ (xi :: clos) (Ξ.snocVar A) rest clos' Δ_rest Ξ' →
      BindRawDenotes E K B nodes levels ps hnodup φ₀ clos Ξ ((xi, rT) :: rest) clos'
        (((.nil : Metalean.Ctx ζ ps.length (k + clos.length) (k + clos.length)).snoc A) ++ Δ_rest)
        Ξ'

/-- **`bindRaw` Denotation Theorem (`BindRawDenotes` → `ExprDenotes` & `ExprProjTeleOK`):**
for any `lam : Bool` (`true` = `Δ.lam b'`, `false` = `Δ.pi b'`), closing a list of fresh free
variables `xs` over body `b` (`RawTermDenotes nodes e (closeStack (bindRaw lam xs rb) clos 0)`)
directly yields `ExprDenotes` and `ExprProjTeleOK` for `Δ.lam b'` / `Δ.pi b'` with NO intermediate
unclosed arena nodes needed! -/
theorem exprDenotes_bindRaw_stack {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {k : Nat} {φ₀ : U32 → Option (Var k)}
    (lam : Bool)
    {m m' : Nat} {clos clos' : List U32}
    {Ξ : LocalTele ζ ps.length (k + clos.length) m}
    {xs : List (U32 × RawTerm)}
    {Δ : Metalean.Ctx ζ ps.length (k + clos.length) (k + clos'.length)}
    {Ξ' : LocalTele ζ ps.length (k + clos'.length) m'}
    (hbind : BindRawDenotes E K B nodes levels ps hnodup φ₀ clos Ξ xs clos' Δ Ξ') :
    ∀ (_hfresh : ∀ x ∈ clos, φ₀ x = none) (_hndClos : clos.Nodup)
      {e b : U32} {rb : RawTerm} {b' : Expr ζ ps.length (k + clos'.length)},
      RawTermDenotes nodes b rb →
      ExprDenotes E K B nodes levels ps hnodup Ξ' (extendFreeStack φ₀ clos') b b' →
      ExprProjTeleOK E B nodes b b' →
      RawTermDenotes nodes e (closeStack (bindRaw lam xs rb) clos 0) →
      ExprDenotes E K B nodes levels ps hnodup Ξ (liftFreeN clos.length φ₀) e
        (if lam then Δ.lam b' else Δ.pi b') ∧
      ExprProjTeleOK E B nodes e (if lam then Δ.lam b' else Δ.pi b') := by
  induction hbind with
  | nil =>
    intro hfresh hndClos e b rb b' hBR hBD hBP hE
    cases lam <;> exact exprDenotes_closeStack hfresh hndClos hBD hBP hBR hE
  | @cons m m' clos Ξ xi rT ty A rest clos' Δ_rest Ξ' hxiFresh hxiNot hTyR hTyD hTyP hRest ih =>
    intro hfresh hndClos e b rb b' hBR hBD hBP hE
    have hfresh' : ∀ x ∈ xi :: clos, φ₀ x = none := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hxiFresh
      · exact hfresh x hx
    have hndClos' : (xi :: clos).Nodup := List.nodup_cons.mpr ⟨hxiNot, hndClos⟩
    rw [show bindRaw lam ((xi, rT) :: rest) rb = binderRaw lam rT ((bindRaw lam rest rb).close xi 0) from rfl] at hE
    rw [closeStack_binderRaw] at hE
    have hBodyStack : closeStack ((bindRaw lam rest rb).close xi 0) clos 1 =
        closeStack (bindRaw lam rest rb) (xi :: clos) 0 := rfl
    rw [hBodyStack] at hE
    cases lam with
    | true =>
      simp only [binderRaw, ↓reduceIte] at hE ⊢
      cases hE with | lam hc heT heB =>
      obtain ⟨dA, pA⟩ := exprDenotes_closeStack hfresh hndClos hTyD hTyP hTyR heT
      obtain ⟨dB, pB⟩ := ih hfresh' hndClos' hBR hBD hBP heB
      have hlamCons : (((.nil : Metalean.Ctx ζ ps.length (k + clos.length) (k + clos.length)).snoc A) ++ Δ_rest).lam b' =
          .lam A (Δ_rest.lam b') := by
        simp [Metalean.Ctx.lam, Tele.foldr_append]
      rw [hlamCons]
      exact ⟨.lam hc dA dB, .lam hc pA pB⟩
    | false =>
      simp only [binderRaw, Bool.false_eq_true, ↓reduceIte] at hE ⊢
      cases hE with | pi hc heT heB =>
      obtain ⟨dA, pA⟩ := exprDenotes_closeStack hfresh hndClos hTyD hTyP hTyR heT
      obtain ⟨dB, pB⟩ := ih hfresh' hndClos' hBR hBD hBP heB
      rw [ctx_pi_cons]
      exact ⟨.pi hc dA dB, .pi hc pA pB⟩

/-- Closed-context corollary of `exprDenotes_bindRaw_stack` (`clos = []`, `φ₀ = fun _ => none`):
directly decodes `RecursorRule.ruleRaw` / `MinorPremise` / `shapes` closed terms! -/
theorem exprDenotes_bindRaw_closed {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    (lam : Bool) {m' : Nat} {clos' : List U32}
    {xs : List (U32 × RawTerm)}
    {Δ : Metalean.Ctx ζ ps.length 0 (0 + clos'.length)}
    {Ξ' : LocalTele ζ ps.length (0 + clos'.length) m'}
    (hbind : BindRawDenotes E K B nodes levels ps hnodup (fun _ => none) List.nil .nil xs clos' Δ Ξ')
    {e b : U32} {rb : RawTerm} {b' : Expr ζ ps.length (0 + clos'.length)}
    (hBR : RawTermDenotes nodes b rb)
    (hBD : ExprDenotes E K B nodes levels ps hnodup Ξ' (extendFreeStack (fun _ => none) clos') b b')
    (hBP : ExprProjTeleOK E B nodes b b')
    (hE : RawTermDenotes nodes e (bindRaw lam xs rb)) :
    ExprDenotes E K B nodes levels ps hnodup .nil (fun _ => none) e
      (if lam then Δ.lam b' else Δ.pi b') ∧
    ExprProjTeleOK E B nodes e (if lam then Δ.lam b' else Δ.pi b') :=
  exprDenotes_bindRaw_stack lam hbind (fun _ h => by cases h) .nil hBR hBD hBP hE

/-- `FieldCert` level bound (`ul = Lvl.zero ∨ ∀ ρ, u ρ ≤ ul ρ`) translates directly to
`Metalean.Level` (`ul' = .zero ∨ u' ≤ ul'`). -/
theorem levelOK_of_fieldCert {ps : List U32} (hnd : ps.Nodup)
    {u ul : Lvl} {u' ul' : Level ps.length}
    (hu : LvlDenotes ps u u') (hul : LvlDenotes ps ul ul')
    (hbound : ul = Lvl.zero ∨ ∀ ρ, u ρ ≤ ul ρ) :
    ul' = .zero ∨ u' ≤ ul' := by
  have mkAssign : (ν : Param ps.length → Nat) →
      ∃ φ : U32 → Nat, ∀ i : Param ps.length, φ (ps[i.val]'i.isLt) = ν i := by
    intro ν
    classical
    refine ⟨fun nm => if h : ∃ i : Param ps.length, ps[i.val]'i.isLt = nm then ν h.choose else 0,
      fun i => ?_⟩
    have hex : ∃ j : Param ps.length, ps[j.val]'j.isLt = ps[i.val]'i.isLt := ⟨i, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hEq := hex.choose_spec
    have hij : hex.choose = i := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hEq)
    rw [hij]
  rcases hbound with rfl | hle
  · left
    apply Level.ext
    intro ν
    obtain ⟨φ, hφ⟩ := mkAssign ν
    have h := hul ν φ hφ
    simpa [Lvl.zero] using h.symm
  · right
    intro ν
    obtain ⟨φ, hφ⟩ := mkAssign ν
    rw [← hu ν φ hφ, ← hul ν φ hφ]
    exact hle φ

/-! ### 3b. Parameter-Telescope Unification & Inductive Block Admission Glue -/

private theorem typeEq_ctxEquiv_toRight {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Metalean.Ctx ζ ℓ 0 n} (hEq : CtxEquiv E Γ₁ Γ₂)
    {A B : Expr ζ ℓ n} (h : E[Γ₁] ⊢ A ≡ B typ) : E[Γ₂] ⊢ A ≡ B typ := by
  induction h with
  | single hd =>
    obtain ⟨u, hd⟩ := hd
    exact .single ⟨u, ctxEquiv_toRight hEq hd⟩
  | tail _ hd ih =>
    obtain ⟨u, hd⟩ := hd
    exact ih.trans (.single ⟨u, ctxEquiv_toRight hEq hd⟩)

private theorem typeEq_ctxEquiv_toLeft {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Metalean.Ctx ζ ℓ 0 n} (hEq : CtxEquiv E Γ₁ Γ₂)
    {A B : Expr ζ ℓ n} (h : E[Γ₂] ⊢ A ≡ B typ) : E[Γ₁] ⊢ A ≡ B typ := by
  induction h with
  | single hd =>
    obtain ⟨u, hd⟩ := hd
    exact .single ⟨u, ctxEquiv_toLeft hEq hd⟩
  | tail _ hd ih =>
    obtain ⟨u, hd⟩ := hd
    exact ih.trans (.single ⟨u, ctxEquiv_toLeft hEq hd⟩)

/-- Transport `TeleWF` across context equivalence `CtxEquiv E Γ₁ Γ₂`. -/
theorem teleWF_ctxEquiv_transport {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    {P : Level ℓ → Prop} {Γ₁ Γ₂ : Metalean.Ctx ζ ℓ 0 a} {Δ : Metalean.Ctx ζ ℓ a b}
    (hEq : CtxEquiv E Γ₁ Γ₂) (hΔ : TeleWF E P Γ₁ Δ) : TeleWF E P Γ₂ Δ := by
  have hAppEq : ∀ {c : Nat} (Δ' : Metalean.Ctx ζ ℓ a c),
      TeleWF E P Γ₁ Δ' → CtxEquiv E (Γ₁ ++ Δ') (Γ₂ ++ Δ') := by
    intro c Δ' hwf
    induction Δ' with
    | nil => exact hEq
    | snoc Δ₀ B ih =>
      cases hwf with
      | snoc hpre hB =>
        obtain ⟨u, _, hBu⟩ := hB
        exact .snoc (ih hpre) (TypeEq.ofDefEq hBu)
  induction Δ with
  | nil => exact .nil
  | snoc Δ' B ih =>
    cases hΔ with
    | snoc hpre hB =>
      obtain ⟨u, hPu, hBu⟩ := hB
      exact .snoc (ih hpre) ⟨u, hPu, ctxEquiv_toRight (hAppEq Δ' hpre) hBu⟩

/-- Convert a `BinderFact` reused-parameter witness `ParamCert W T Δ en a x` in an open frame
into a `Metalean` `TypeEq` between the binder domain `a'` and the reused parameter's type `T_x`. -/
theorem paramCert_to_typeEq {W : World} {g : GenContextC} {T : LocalTable} {Δ : Ctx}
    {en : nbe.Engine} {a x : U32}
    (hkm : GenKnownMatch W g)
    (hpc : ParamCert W T Δ en a x)
    (L : LogicalWorld)
    (d : Nat) {n k : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Ξ : LocalTele L.ζ L.ps.length k n) (φ : U32 → Option (Var k))
    (sub : Subst L.ζ L.ps.length k n)
    (hΓ : L.E[Γ] ⊢ ok)
    (hSubTy : Metalean.Checker.Value.EnvTyped L.E Γ sub)
    (hβ : RigidDomBelow ρ.rigid d)
    (hLoc : LocalsPartialOK W L Γ ρ (T Δ.context))
    (hFree : FreeMapSound ρ.loc φ sub)
    (havA : ∀ i, i < k → Avoids W a i)
    (a' : Expr L.ζ L.ps.length k) (lva : Level L.ps.length)
    (hdenA : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ a a')
    (hptA : ExprProjTeleOK L.E L.B L.nodes a a')
    (htyA : L.E[Γ] ⊢ a'.subst sub : .sort lva)
    (T_x : Expr L.ζ L.ps.length n)
    (hLocTy : ∀ (idx pt : U32) (o : Option U32),
      arenaCell en.t.scope.nodes x.val = some (.Free idx) →
      en.locals.val[idx.val]? = some (pt, o) →
      ∃ (lt' : Expr L.ζ L.ps.length k) (lvx : Level L.ps.length),
        (∀ i, i < k → Avoids W pt i) ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ pt lt' ∧
        ExprProjTeleOK L.E L.B L.nodes pt lt' ∧
        (L.E[Γ] ⊢ lt'.subst sub : .sort lvx) ∧
        (L.E[Γ] ⊢ lt'.subst sub ≡ T_x typ) ∧
        WorldAgreesC W g (OpenPairNames W { Δ with locals := T Δ.context } a pt) L) :
    L.E[Γ] ⊢ a'.subst sub ≡ T_x typ := by
  obtain ⟨idx, pt, o, va, vb, hcell, hget, hEvA, hEvB, hConv⟩ := hpc
  obtain ⟨lt', lvx, havLt, hdenLt, hptLt, htyLt, hLtTx, hLalt⟩ := hLocTy idx pt o hcell hget
  have ⟨hEqA, _⟩ := checker_defeq_sound hkm hEvA hEvB hConv L hLalt d Γ ρ Ξ φ sub a' lt'
    (.sort lva) (.sort lvx) hΓ hSubTy hβ hLoc hFree havA havLt hdenA hptA hdenLt hptLt htyA htyLt
  exact (TypeEq.ofDefEq hEqA).trans hLtTx

private theorem splitTele0_cast_eq {ζ : Sigs} {ℓ k q m₁ m₂ : Nat}
    (hm : m₁ = m₂) (h : m₂ = k + q) (T : Metalean.Ctx ζ ℓ 0 m₁) :
    (splitTele0Aux (p := k) (q := q) h (T.castEnd hm)).1 =
      (splitTele0Aux (p := k) (q := q) (hm.trans h) T).1 := by
  subst hm; rfl

private theorem splitTele0_snoc_lt {ζ : Sigs} {ℓ np k : Nat} (hk : k < np)
    (Δ' : Metalean.Ctx ζ ℓ 0 np) (A : Expr ζ ℓ np) :
    (splitTele0 (p := k) (q := np + 1 - k) ((Tele.snoc Δ' A).castEnd (by omega))).1 =
      (splitTele0 (p := k) (q := np - k) (Δ'.castEnd (by omega))).1 := by
  unfold splitTele0
  rw [splitTele0_cast_eq, splitTele0_cast_eq]
  have hq : np + 1 - k = (np - k) + 1 := by omega
  have hAux : ∀ {q₁ q₂ : Nat} (hq : q₁ = q₂ + 1) (h1 : np + 1 = k + q₁) (h2 : np = k + q₂),
      (splitTele0Aux (p := k) (q := q₁) h1 (Tele.snoc Δ' A)).1 =
        (splitTele0Aux (p := k) (q := q₂) h2 Δ').1 := by
    intro q₁ q₂ hq h1 h2; subst hq; rfl
  exact hAux hq (by omega) (by omega)

private theorem splitTele0_snoc_last {ζ : Sigs} {ℓ np : Nat}
    (Δ' : Metalean.Ctx ζ ℓ 0 np) (A : Expr ζ ℓ np) :
    (splitTele0 (p := np) (q := np + 1 - np) ((Tele.snoc Δ' A).castEnd (by omega))).1 = Δ' := by
  unfold splitTele0
  rw [splitTele0_cast_eq]
  have hAux : ∀ {q : Nat} (hq : q = 1) (h1 : np + 1 = np + q),
      (splitTele0Aux (p := np) (q := q) h1 (Tele.snoc Δ' A)).1 = Δ' := by
    intro q hq h1; subst hq; rfl
  exact hAux (by omega) (by omega)

/-- Build `CtxEquiv E Δ₁ Δ₀` from pointwise `TypeEq` along two well-formed `np`-binder parameter
telescopes (used to unify every mutual family `s > 0`'s parameter telescope with family `0`'s
shared `I.params`, transporting each family's index telescope onto `I.params`). -/
theorem ctxEquiv_of_pointwise_typeEq {ζ : Sigs} {E : Env ζ} {ℓ : Nat} :
    ∀ {np : Nat} (Δ₁ Δ₀ : Metalean.Ctx ζ ℓ 0 np),
      (∀ (k : Nat) (hk : k < np),
        ∀ (p₁ p₀ : Metalean.Ctx ζ ℓ 0 k) (A₁ A₀ : Expr ζ ℓ k),
          (splitTele0 (p := k) (q := np - k) (Δ₁.castEnd (by omega))).1 = p₁ →
          (splitTele0 (p := k) (q := np - k) (Δ₀.castEnd (by omega))).1 = p₀ →
          Metalean.Ctx.entry Δ₁ (Nat.zero_le k) hk = A₁ →
          Metalean.Ctx.entry Δ₀ (Nat.zero_le k) hk = A₀ →
          E[p₀] ⊢ A₁ ≡ A₀ typ) →
      CtxEquiv E Δ₁ Δ₀
  | 0, .nil, .nil, _ => .nil
  | np + 1, .snoc Δ₁' A₁, .snoc Δ₀' A₀, hpw => by
    have hpre : CtxEquiv E Δ₁' Δ₀' :=
      ctxEquiv_of_pointwise_typeEq Δ₁' Δ₀' fun k hk p₁ p₀ B₁ B₀ hp₁ hp₀ hB₁ hB₀ => by
        have hk' : k < np + 1 := Nat.lt_succ_of_lt hk
        have hstep := hpw k hk'
          (splitTele0 (p := k) (q := np + 1 - k) ((Tele.snoc Δ₁' A₁).castEnd (by omega))).1
          (splitTele0 (p := k) (q := np + 1 - k) ((Tele.snoc Δ₀' A₀).castEnd (by omega))).1
          (Metalean.Ctx.entry (Tele.snoc Δ₁' A₁) (Nat.zero_le k) hk')
          (Metalean.Ctx.entry (Tele.snoc Δ₀' A₀) (Nat.zero_le k) hk')
          rfl rfl rfl rfl
        have hEntrySnoc : ∀ (Δ' : Metalean.Ctx ζ ℓ 0 np) (A : Expr ζ ℓ np),
            Metalean.Ctx.entry (Tele.snoc Δ' A) (Nat.zero_le k) hk' =
              Metalean.Ctx.entry Δ' (Nat.zero_le k) hk := by
          intro Δ' A
          change (if h : k = np then _ else Metalean.Ctx.entry Δ' (Nat.zero_le k) hk) = _
          simp [Nat.ne_of_lt hk]
        rw [splitTele0_snoc_lt hk Δ₀' A₀, hp₀, hEntrySnoc Δ₁' A₁, hEntrySnoc Δ₀' A₀, hB₁, hB₀] at hstep
        exact hstep
    have hLast : E[Δ₀'] ⊢ A₁ ≡ A₀ typ := by
      have hstep := hpw np (Nat.lt_succ_self np)
        (splitTele0 (p := np) (q := np + 1 - np) ((Tele.snoc Δ₁' A₁).castEnd (by omega))).1
        (splitTele0 (p := np) (q := np + 1 - np) ((Tele.snoc Δ₀' A₀).castEnd (by omega))).1
        (Metalean.Ctx.entry (Tele.snoc Δ₁' A₁) (Nat.zero_le np) (Nat.lt_succ_self np))
        (Metalean.Ctx.entry (Tele.snoc Δ₀' A₀) (Nat.zero_le np) (Nat.lt_succ_self np))
        rfl rfl rfl rfl
      have hEntryLast : ∀ (Δ' : Metalean.Ctx ζ ℓ 0 np) (A : Expr ζ ℓ np),
          Metalean.Ctx.entry (Tele.snoc Δ' A) (Nat.zero_le np) (Nat.lt_succ_self np) = A := by
        intro Δ' A; unfold Metalean.Ctx.entry; simp
      rw [splitTele0_snoc_last Δ₀' A₀, hEntryLast Δ₁' A₁, hEntryLast Δ₀' A₀] at hstep
      exact hstep
    exact .snoc hpre (typeEq_ctxEquiv_toLeft hpre hLast)

/-! ### 4. General `Env.Prefix` Step-Lifting & `WorldAgreesC` Step Extensions -/

/-- Structural witness that `B₁` extends `B₀` along an environment prefix morphism
`stepPre : E₀.as ⟶ E₁.as`, preserving all existing resolutions, role coordinates, support
spellings, and inductive block decorations. -/
structure BindingTableExtends {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    (B₀ : BindingTable E₀ pre₀) (B₁ : BindingTable E₁ pre₁)
    (stepPre : E₀.as ⟶ E₁.as) : Prop where
  pre_sigs : pre₁.sigs = Sigs.Prefix.trans pre₀.sigs stepPre.sigs
  resolve_mono : ∀ n occ, B₀.resolve n = some occ → B₁.resolve n = some occ
  coord_mono : ∀ occ rc₀, B₀.coord occ = some rc₀ → B₁.coord occ = some (rc₀.map stepPre.sigs)
  support_mono : ∀ sp occ, B₀.support sp = some occ → B₁.support sp = some occ
  indDecor_mono : ∀ {ι : IndSig} (η : Head ζ₀ (.inductive ι)) (d : IndBlockDecor E₀ η),
    B₀.indDecor η = some d → B₁.indDecor (η.map stepPre.sigs) = some (d.map stepPre)

/-! #### 4a. HeadSpec, `denoteCoord`, `lit*`, `ExprDenotes`, `ExprProjTeleOK` Mapping -/

theorem indHeadSpec_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    (s : Fin ι.nsorts) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) :
    (indHeadSpec E₁ η s ls).map pre.sigs = indHeadSpec E₂ (η.map pre.sigs) s ls := by
  unfold HeadSpec.map indHeadSpec Inductive.argTele
  simp only [Ctx.map_instL, Ctx.map_append, Expr.map, Env.get_map pre, Entry.block_map,
    Inductive.map]

theorem ctorHeadSpec_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (p : Perm ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))
    (fields : Metalean.Ctx ζ₁ ℓ ι.nparams (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))) :
    (ctorHeadSpec E₁ η s c ls p fields).map pre.sigs =
      ctorHeadSpec E₂ (η.map pre.sigs) s c ls p (fields.map pre.sigs) := by
  unfold HeadSpec.map ctorHeadSpec
  simp only [Ctx.map_append, Ctx.map_instL, Expr.map, Ctor.targetIndex_map,
    Env.get_map pre, Entry.block_map, Inductive.map]

theorem allIhType_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ n : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (f : Fin (ι.allCtorNIhs s c)) :
    (Leap.EndStatement.allIhType E₁ η ls ps ms s c f).map pre.sigs =
      Leap.EndStatement.allIhType E₂ (η.map pre.sigs) ls
        (fun p => (ps p).map pre.sigs) (fun t => (ms t).map pre.sigs) s c f := by
  cases s with
  | inl s₀ =>
    simp only [Leap.EndStatement.allIhType, Ctor.ihType_map, Env.get_map pre, Entry.block_map,
      Inductive.map]
  | inr a =>
    simp only [Leap.EndStatement.allIhType, AuxCtor.ihType_map, Env.get_map pre, Entry.block_map,
      Inductive.map, AuxSort.map]

private theorem publicIhCoreIdx_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
    (d : IndBlockDecor E₁ η) (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (k : Fin (ι.allCtorNIhs s c)) :
    Leap.EndStatement.publicIhCoreIdx (d.map pre) s c k =
      Leap.EndStatement.publicIhCoreIdx d s c k := rfl

private theorem head_map_trans {ζ₁ ζ₂ ζ₃ : Sigs} {s : Sig}
    (p₁ : ζ₁ ⟶ ζ₂) (p₂ : ζ₂ ⟶ ζ₃) (η : Head ζ₁ s) :
    (η.map p₁).map p₂ = η.map (Sigs.Prefix.trans p₁ p₂) := by
  induction p₂ with
  | refl => rfl
  | step _ ih => exact congrArg Head.there ih

private theorem ctx_map_substN {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) {ℓ n m : Nat}
    (ps : Fin m → Expr ζ₁ ℓ n) (k : Nat) (Δ : Metalean.Ctx ζ₁ ℓ m (m + k)) :
    (Metalean.Ctx.substN ps k Δ).map pre =
      Metalean.Ctx.substN (fun p => (ps p).map pre) k (Δ.map pre) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases Δ with
    | snoc Δ' B =>
      simp only [Metalean.Ctx.substN, Metalean.Ctx.map, Tele.map]
      congr 1
      · exact ih Δ'
      · rw [Expr.map_subst]
        congr 1
        funext v
        cases v using Fin.addCases with
        | left p => simp [Subst.map, Expr.map_wkN]
        | right j => simp [Subst.map]

private theorem ctx_map_ofTypes {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) {ℓ n k : Nat}
    (ts : Fin k → Expr ζ₁ ℓ n) :
    (Metalean.Ctx.ofTypes ts).map pre = Metalean.Ctx.ofTypes (fun i => (ts i).map pre) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Metalean.Ctx.ofTypes, Metalean.Ctx.map, Tele.map]
    congr 1
    · exact ih (fun i => ts i.castSucc)
    · exact Expr.map_wkN pre _ _

theorem publicCaseTele_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ n : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (d : IndBlockDecor E₁ η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (Leap.EndStatement.publicCaseTele E₁ η ls ps ms d t c).map pre.sigs =
      Leap.EndStatement.publicCaseTele E₂ (η.map pre.sigs) ls
        (fun p => (ps p).map pre.sigs) (fun s => (ms s).map pre.sigs) (d.map pre) t c := by
  unfold Leap.EndStatement.publicCaseTele
  rw [Ctx.map_append, ctx_map_substN, Ctx.map_instL, ctx_map_ofTypes]
  congr 1
  congr 1
  funext k
  rw [Expr.map_subst, allIhType_map pre, publicIhCoreIdx_map]
  congr 1
  funext v
  simp only [Subst.map]
  split <;> rfl

private theorem auxCtorExpr_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ n : Nat} (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (fds : Fin (ι.allCtorNfields (.inr a) c) → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.allCtorNrecFields (.inr a) c) → Expr ζ₁ ℓ n) :
    let I₁ := (E₁.get η).block; let aux₁ := I₁.auxSorts a; let h₁ := aux₁.ctorArity_eq c
    let I₂ := (E₂.get (η.map pre.sigs)).block; let aux₂ := I₂.auxSorts a; let h₂ := aux₂.ctorArity_eq c
    (Expr.ctor aux₁.head aux₁.sort (c.cast aux₁.nctors_eq.symm)
      (I₁.auxLevels a ls) (I₁.auxParams η a ls ps)
      (fun f => fds (f.cast h₁.1)) (fun r => recFds (r.cast h₁.2))).map pre.sigs =
    Expr.ctor aux₂.head aux₂.sort (c.cast aux₂.nctors_eq.symm)
      (I₂.auxLevels a ls) (I₂.auxParams (η.map pre.sigs) a ls (fun p => (ps p).map pre.sigs))
      (fun f => (fds (f.cast h₂.1)).map pre.sigs) (fun r => (recFds (r.cast h₂.2)).map pre.sigs) := by
  have hblk : (E₂.get (η.map pre.sigs)).block = (E₁.get η).block.map pre.sigs := by
    rw [Env.get_map pre]; cases E₁.get η; rfl
  have hAux : ∀ (B₂ : Inductive ζ₂ ι), B₂ = (E₁.get η).block.map pre.sigs →
      let I₁ := (E₁.get η).block; let aux₁ := I₁.auxSorts a; let h₁ := aux₁.ctorArity_eq c
      let aux₂ := B₂.auxSorts a; let h₂ := aux₂.ctorArity_eq c
      (Expr.ctor aux₁.head aux₁.sort (c.cast aux₁.nctors_eq.symm)
        (I₁.auxLevels a ls) (I₁.auxParams η a ls ps)
        (fun f => fds (f.cast h₁.1)) (fun r => recFds (r.cast h₁.2))).map pre.sigs =
      Expr.ctor aux₂.head aux₂.sort (c.cast aux₂.nctors_eq.symm)
        (B₂.auxLevels a ls) (B₂.auxParams (η.map pre.sigs) a ls (fun p => (ps p).map pre.sigs))
        (fun f => (fds (f.cast h₂.1)).map pre.sigs) (fun r => (recFds (r.cast h₂.2)).map pre.sigs) := by
    intro B₂ hB₂; subst hB₂
    simp only [Expr.map, Inductive.auxParams_map]; rfl
  exact hAux (E₂.get (η.map pre.sigs)).block hblk

theorem publicCaseType_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ n : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) (ms : ι.SortIdx → Expr ζ₁ ℓ n)
    (d : IndBlockDecor E₁ η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (Leap.EndStatement.publicCaseType E₁ η ls ps ms d t c).map pre.sigs =
      Leap.EndStatement.publicCaseType E₂ (η.map pre.sigs) ls
        (fun p => (ps p).map pre.sigs) (fun s => (ms s).map pre.sigs) (d.map pre) t c := by
  unfold Leap.EndStatement.publicCaseType
  rw [Ctx.map_pi, publicCaseTele_map pre]
  congr 1
  simp only [Expr.map, Expr.map_apps, Expr.map_wkN, Env.allTargetIndex_map pre]
  congr 1
  cases t with
  | inl s₀ =>
    simp only [Expr.map, Expr.map_wkN]
    rfl
  | inr a =>
    have h := auxCtorExpr_map pre η a c ls
      (fun q => ((ps q).wkN (ι.allCtorArity (.inr a) c)).wkN (ι.allCtorNIhs (.inr a) c))
      (fun f => .var ⟨n + ((d.ctorPerm (.inr a) c).toLean ⟨f.val, by dsimp [IndSig.allCtorArity]; omega⟩).val,
        by have := ((d.ctorPerm (.inr a) c).toLean ⟨f.val, by dsimp [IndSig.allCtorArity]; omega⟩).isLt; omega⟩)
      (fun r => .var ⟨n + ((d.ctorPerm (.inr a) c).toLean ⟨ι.allCtorNfields (.inr a) c + r.val, by dsimp [IndSig.allCtorArity]; omega⟩).val,
        by have := ((d.ctorPerm (.inr a) c).toLean ⟨ι.allCtorNfields (.inr a) c + r.val, by dsimp [IndSig.allCtorArity]; omega⟩).isLt; omega⟩)
    simpa only [Expr.map_wkN, Expr.map, IndBlockDecor.map] using h

theorem publicPrimaryCaseBinders_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (d : IndBlockDecor E₁ η) :
    (Leap.EndStatement.publicPrimaryCaseBinders E₁ η ls d).map pre.sigs =
      Leap.EndStatement.publicPrimaryCaseBinders E₂ (η.map pre.sigs) ls (d.map pre) := by
  unfold Leap.EndStatement.publicPrimaryCaseBinders
  rw [ctx_map_ofTypes]
  congr 1
  funext tag
  rw [publicCaseType_map pre]
  congr 1
  funext t
  cases t <;> rfl

theorem publicAuxCaseBinders_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (d : IndBlockDecor E₁ η) :
    (Leap.EndStatement.publicAuxCaseBinders E₁ η ls d).map pre.sigs =
      Leap.EndStatement.publicAuxCaseBinders E₂ (η.map pre.sigs) ls (d.map pre) := by
  unfold Leap.EndStatement.publicAuxCaseBinders
  rw [ctx_map_ofTypes]
  congr 1
  funext tag
  rw [publicCaseType_map pre]
  congr 1
  funext t
  cases t <;> rfl

private theorem primaryMotiveBinders_map' {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) :
    (E₁.primaryMotiveBinders η ls l).map pre.sigs =
      E₂.primaryMotiveBinders (η.map pre.sigs) ls l := by
  unfold Env.primaryMotiveBinders
  rw [ctx_map_ofTypes]
  congr 1
  funext s₀
  exact E₁.allMotiveType_map pre η ls Expr.var l (.inl s₀)

private theorem auxMotiveBinders_map' {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) :
    (E₁.auxMotiveBinders η ls l).map pre.sigs =
      E₂.auxMotiveBinders (η.map pre.sigs) ls l := by
  unfold Env.auxMotiveBinders
  rw [ctx_map_ofTypes]
  congr 1
  funext a
  exact E₁.allMotiveType_map pre η ls _ l (.inr a)

theorem publicRecrTele_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (s : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E₁ η) :
    (Leap.EndStatement.publicRecrTele E₁ η s ls l d).map pre.sigs =
      Leap.EndStatement.publicRecrTele E₂ (η.map pre.sigs) s ls l (d.map pre) := by
  unfold Leap.EndStatement.publicRecrTele
  have hblk : (E₂.get (η.map pre.sigs)).block = (E₁.get η).block.map pre.sigs := by
    rw [Env.get_map pre]; cases E₁.get η; rfl
  simp only [Metalean.Ctx.map, Tele.map, Ctx.map_append, Ctx.map_instL,
    primaryMotiveBinders_map' pre, auxMotiveBinders_map' pre,
    publicPrimaryCaseBinders_map pre, publicAuxCaseBinders_map pre,
    Env.allIndexTele_map pre, hblk, Inductive.map, Inductive.sortType_map, Expr.map_wkN]
  rfl

theorem recrHeadSpecWithPerm_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (s : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E₁ η) :
    (Leap.EndStatement.recrHeadSpecWithPerm E₁ η s ls l d).map pre.sigs =
      Leap.EndStatement.recrHeadSpecWithPerm E₂ (η.map pre.sigs) s ls l (d.map pre) := by
  unfold HeadSpec.map Leap.EndStatement.recrHeadSpecWithPerm
  dsimp only
  rw [publicRecrTele_map pre]
  congr 1
  · simp only [Expr.map]
    congr 1
    funext t c
    rw [Ctx.map_lam, Env.allCaseTele_map pre, Expr.map_apps, Expr.map_apps]
    rfl
  · simp only [IndSig.recrBody, Inductive.motiveResult_map, Expr.map]

theorem quotHeadSpec_map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) (η : Head ζ₁ .quot) (kind : KQuotKind) {ℓ : Nat}
    (ls : List (Level ℓ)) {H : HeadSpec ζ₁ ℓ}
    (hH : quotHeadSpec E₁ η kind ls = some H) :
    quotHeadSpec E₂ (η.map pre.sigs) kind ls = some (H.map pre.sigs) := by
  cases kind with
  | type =>
    cases ls with
    | nil => cases hH
    | cons u rest =>
      cases rest with
      | cons _ _ => cases hH
      | nil =>
        simp only [quotHeadSpec, Option.some.injEq] at hH ⊢
        subst hH
        simp only [HeadSpec.map, Ctx.map, Tele.map, Quot.relType, Expr.map, Expr.wk, Expr.wkFrom, Expr.rename]
  | mk =>
    cases ls with
    | nil => cases hH
    | cons u rest =>
      cases rest with
      | cons _ _ => cases hH
      | nil =>
        simp only [quotHeadSpec, Option.some.injEq] at hH ⊢
        subst hH
        simp only [HeadSpec.map, Ctx.map, Tele.map, Quot.relType, Expr.map, Expr.wk, Expr.wkFrom, Expr.rename]
  | lift =>
    cases ls with
    | nil => cases hH
    | cons u rest =>
      cases rest with
      | nil => cases hH
      | cons v rest2 =>
        cases rest2 with
        | cons _ _ => cases hH
        | nil =>
          simp only [quotHeadSpec, Option.some.injEq] at hH ⊢
          subst hH
          have heqHead : (E₂.get (η.map pre.sigs)).eqHead = (E₁.get η).eqHead.map pre.sigs := by
            rw [Env.get_map pre]; cases E₁.get η; rfl
          have hempty : (fun i : Fin 0 => Expr.map pre.sigs (![] i : Expr ζ₁ ℓ (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1))) =
              (![] : Fin 0 → Expr ζ₂ ℓ (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) :=
            funext fun i => i.elim0
          simp only [HeadSpec.map, Ctx.map, Tele.map, Quot.relType, Quot.compatType,
            Quot.eqApp, Expr.appList, List.foldl, Expr.map, Expr.wk, Expr.wkFrom, Expr.rename,
            Expr.prop, heqHead, Fin.fun_vecCons, hempty]
  | ind =>
    cases ls with
    | nil => cases hH
    | cons u rest =>
      cases rest with
      | cons _ _ => cases hH
      | nil =>
        simp only [quotHeadSpec, Option.some.injEq] at hH ⊢
        subst hH
        simp only [HeadSpec.map, Ctx.map, Tele.map, Quot.relType, Quot.motiveType,
          Quot.minorType, Quot.minorQuotMk, Expr.map, Expr.wk, Expr.wkFrom, Expr.rename]

theorem denoteCoord_map_env {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    {B₀ : BindingTable E₀ pre₀} {B₁ : BindingTable E₁ pre₁}
    {stepPre : E₀.as ⟶ E₁.as} (hext : BindingTableExtends B₀ B₁ stepPre)
    {ℓ : Nat} {rc : RoleCoord (ζ := ζ₀)} {us : List (Level ℓ)} {t : Expr ζ₀ ℓ 0}
    (hden : denoteCoord E₀ B₀ rc us = some t) :
    denoteCoord E₁ B₁ (rc.map stepPre.sigs) us = some (t.map stepPre.sigs) := by
  cases rc with
  | const ck nl η =>
    simp only [denoteCoord, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨ls, hls, rfl⟩ := hden
    exact ⟨ls, hls, rfl⟩
  | ind η s =>
    simp only [denoteCoord, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨ls, hls, rfl⟩ := hden
    refine ⟨ls, hls, ?_⟩
    rw [← HeadSpec.term_map, indHeadSpec_map stepPre]
  | ctor η s c =>
    simp only [denoteCoord, RoleCoord.map, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hden ⊢
    obtain ⟨d, hd, ls, hls, rfl⟩ := hden
    refine ⟨d.map stepPre, hext.indDecor_mono η d hd, ls, hls, ?_⟩
    rw [← HeadSpec.term_map, ctorHeadSpec_map stepPre, Ctx.map_instL]
    rfl
  | @recr ι η s =>
    simp only [denoteCoord, RoleCoord.map, Bind.bind, Option.bind_eq_some_iff] at hden ⊢
    obtain ⟨d, hd, hrest⟩ := hden
    refine ⟨d.map stepPre, hext.indDecor_mono η d hd, ?_⟩
    change (if d.onlyProp then _ else _) = _ at hrest ⊢
    split at hrest
    · rename_i hop
      simp only [hop, ↓reduceIte, Option.bind_eq_some_iff, pure, Option.some.injEq] at hrest ⊢
      obtain ⟨ls, hls, rfl⟩ := hrest
      refine ⟨ls, hls, ?_⟩
      rw [← HeadSpec.term_map, recrHeadSpecWithPerm_map stepPre]
    · rename_i hop
      have hfalse : d.onlyProp = false := by cases h : d.onlyProp <;> simp_all
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
      cases us with
      | nil => cases hrest
      | cons l rest =>
        cases hls : Leap.EndStatement.listToFinFun rest ι.nlevels with
        | none => simp [hls] at hrest
        | some ls =>
          simp only [hls, Option.bind_some, pure, Option.some.injEq] at hrest ⊢
          rw [← hrest, ← HeadSpec.term_map, recrHeadSpecWithPerm_map stepPre]
  | quotTy η =>
    simp only [denoteCoord, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨H, hH, rfl⟩ := hden
    exact ⟨H.map stepPre.sigs, quotHeadSpec_map stepPre η .type us hH, HeadSpec.term_map _ _⟩
  | quotMk η =>
    simp only [denoteCoord, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨H, hH, rfl⟩ := hden
    exact ⟨H.map stepPre.sigs, quotHeadSpec_map stepPre η .mk us hH, HeadSpec.term_map _ _⟩
  | quotLift η =>
    simp only [denoteCoord, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨H, hH, rfl⟩ := hden
    exact ⟨H.map stepPre.sigs, quotHeadSpec_map stepPre η .lift us hH, HeadSpec.term_map _ _⟩
  | quotInd η =>
    simp only [denoteCoord, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨H, hH, rfl⟩ := hden
    exact ⟨H.map stepPre.sigs, quotHeadSpec_map stepPre η .ind us hH, HeadSpec.term_map _ _⟩

theorem litC_map_env {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    {B₀ : BindingTable E₀ pre₀} {B₁ : BindingTable E₁ pre₁}
    {stepPre : E₀.as ⟶ E₁.as} (hext : BindingTableExtends B₀ B₁ stepPre)
    {ℓ : Nat} {k : Lean.Name} {us : List (Level ℓ)} {t : Expr ζ₀ ℓ 0}
    (h : litC E₀ B₀ k us = some t) :
    litC E₁ B₁ k us = some (t.map stepPre.sigs) := by
  unfold litC at h ⊢
  cases h1 : B₀.support k with
  | none => simp [h1] at h
  | some occ =>
    cases h2 : B₀.coord occ with
    | none => simp [h1, h2] at h
    | some rc =>
      simp only [h1, h2, Option.bind_eq_bind, Option.bind_some] at h
      simp only [hext.support_mono k occ h1, hext.coord_mono occ rc h2, Option.bind_eq_bind, Option.bind_some]
      exact denoteCoord_map_env hext h

theorem litN_map_env {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    {B₀ : BindingTable E₀ pre₀} {B₁ : BindingTable E₁ pre₁}
    {stepPre : E₀.as ⟶ E₁.as} (hext : BindingTableExtends B₀ B₁ stepPre)
    {ℓ : Nat} : ∀ (k : Nat) {t : Expr ζ₀ ℓ 0},
      litN E₀ B₀ k = some t → litN E₁ B₁ k = some (t.map stepPre.sigs)
  | 0, _, h => litC_map_env hext h
  | k + 1, _, h => by
    simp only [litN, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨s, hs, n, hn, rfl⟩ := h
    exact ⟨s.map stepPre.sigs, litC_map_env hext hs, n.map stepPre.sigs, litN_map_env hext k hn, rfl⟩

theorem litL_map_env {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    {B₀ : BindingTable E₀ pre₀} {B₁ : BindingTable E₁ pre₁}
    {stepPre : E₀.as ⟶ E₁.as} (hext : BindingTableExtends B₀ B₁ stepPre)
    {ℓ : Nat} : ∀ (cs : List Char) {t : Expr ζ₀ ℓ 0},
      litL E₀ B₀ cs = some t → litL E₁ B₁ cs = some (t.map stepPre.sigs)
  | [], _, h => by
    simp only [litL, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨nil_, hnil, ch, hch, rfl⟩ := h
    exact ⟨nil_.map stepPre.sigs, litC_map_env hext hnil, ch.map stepPre.sigs, litC_map_env hext hch, rfl⟩
  | c :: cs, _, h => by
    simp only [litL, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨cons_, hcons, ch, hch, ofN, hofN, n, hn, tl, htl, rfl⟩ := h
    exact ⟨cons_.map stepPre.sigs, litC_map_env hext hcons, ch.map stepPre.sigs, litC_map_env hext hch,
      ofN.map stepPre.sigs, litC_map_env hext hofN, n.map stepPre.sigs, litN_map_env hext c.toNat hn,
      tl.map stepPre.sigs, litL_map_env hext cs htl, rfl⟩

theorem litS_map_env {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    {B₀ : BindingTable E₀ pre₀} {B₁ : BindingTable E₁ pre₁}
    {stepPre : E₀.as ⟶ E₁.as} (hext : BindingTableExtends B₀ B₁ stepPre)
    {ℓ : Nat} {s : String} {t : Expr ζ₀ ℓ 0}
    (h : litS E₀ B₀ s = some t) :
    litS E₁ B₁ s = some (t.map stepPre.sigs) := by
  simp only [litS, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
  obtain ⟨ofL, hofL, l, hl, rfl⟩ := h
  exact ⟨ofL.map stepPre.sigs, litC_map_env hext hofL, l.map stepPre.sigs, litL_map_env hext s.toList hl, rfl⟩

theorem publicRuleRedexCtx_map_env {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E₁ η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (Leap.EndStatement.publicRuleRedexCtx E₁ η ls l d t c).map pre.sigs =
      Leap.EndStatement.publicRuleRedexCtx E₂ (η.map pre.sigs) ls l (d.map pre) t c := by
  unfold Leap.EndStatement.publicRuleRedexCtx
  have hblk : (E₂.get (η.map pre.sigs)).block = (E₁.get η).block.map pre.sigs := by
    rw [Env.get_map pre]; cases E₁.get η; rfl
  simp only [Ctx.map_append, Ctx.map_instL, primaryMotiveBinders_map' pre,
    auxMotiveBinders_map' pre, publicPrimaryCaseBinders_map pre, publicAuxCaseBinders_map pre,
    ctx_map_substN, hblk, Inductive.map]
  rfl

theorem publicRuleRedexRet_map_env {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (d : IndBlockDecor E₁ η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (Leap.EndStatement.publicRuleRedexRet E₁ η ls d t c).map pre.sigs =
      Leap.EndStatement.publicRuleRedexRet E₂ (η.map pre.sigs) ls (d.map pre) t c := by
  unfold Leap.EndStatement.publicRuleRedexRet
  simp only [Expr.map, Expr.map_apps, Env.allTargetIndex_map pre]
  congr 1
  · cases t <;> rfl
  · cases t with
    | inl s₀ => rfl
    | inr a =>
      have h := auxCtorExpr_map (n := ι.casesEnd + ι.allCtorArity (.inr a) c) pre η a c ls
        (fun q => .var ⟨q.val, by dsimp only [IndSig.casesEnd, IndSig.motivesEnd]; have := q.isLt; omega⟩)
        (fun f => .var ⟨ι.casesEnd + ((d.ctorPerm (.inr a) c).toLean ⟨f.val, by dsimp only [IndSig.allCtorArity]; omega⟩).val,
          by have := ((d.ctorPerm (.inr a) c).toLean ⟨f.val, by dsimp only [IndSig.allCtorArity]; omega⟩).isLt; omega⟩)
        (fun r => .var ⟨ι.casesEnd + ((d.ctorPerm (.inr a) c).toLean ⟨ι.allCtorNfields (.inr a) c + r.val, by dsimp only [IndSig.allCtorArity]; omega⟩).val,
          by have := ((d.ctorPerm (.inr a) c).toLean ⟨ι.allCtorNfields (.inr a) c + r.val, by dsimp only [IndSig.allCtorArity]; omega⟩).isLt; omega⟩)
      simpa only [Expr.map, IndBlockDecor.map] using h

theorem publicRuleRedexPiType_map_env {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E₁ η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (Leap.EndStatement.publicRuleRedexPiType E₁ η ls l d t c).map pre.sigs =
      Leap.EndStatement.publicRuleRedexPiType E₂ (η.map pre.sigs) ls l (d.map pre) t c := by
  unfold Leap.EndStatement.publicRuleRedexPiType
  rw [Ctx.map_pi, publicRuleRedexCtx_map_env pre, publicRuleRedexRet_map_env pre]

theorem publicRuleSaturatedRedex_map_env {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E₁ η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    (Leap.EndStatement.publicRuleSaturatedRedex E₁ η ls l d t c).map pre.sigs =
      Leap.EndStatement.publicRuleSaturatedRedex E₂ (η.map pre.sigs) ls l (d.map pre) t c := by
  unfold Leap.EndStatement.publicRuleSaturatedRedex
  simp only [Expr.map, Expr.map_apps, Expr.map_wkClosed, ← HeadSpec.term_map,
    recrHeadSpecWithPerm_map pre, Env.allTargetIndex_map pre]
  congr 1
  cases t with
  | inl s₀ => rfl
  | inr a =>
    have h := auxCtorExpr_map (n := ι.casesEnd + ι.allCtorArity (.inr a) c) pre η a c ls
      (fun q => .var ⟨q.val, by dsimp only [IndSig.casesEnd, IndSig.motivesEnd]; have := q.isLt; omega⟩)
      (fun f => .var ⟨ι.casesEnd + ((d.ctorPerm (.inr a) c).toLean ⟨f.val, by dsimp only [IndSig.allCtorArity]; omega⟩).val,
        by have := ((d.ctorPerm (.inr a) c).toLean ⟨f.val, by dsimp only [IndSig.allCtorArity]; omega⟩).isLt; omega⟩)
      (fun r => .var ⟨ι.casesEnd + ((d.ctorPerm (.inr a) c).toLean ⟨ι.allCtorNfields (.inr a) c + r.val, by dsimp only [IndSig.allCtorArity]; omega⟩).val,
        by have := ((d.ctorPerm (.inr a) c).toLean ⟨ι.allCtorNfields (.inr a) c + r.val, by dsimp only [IndSig.allCtorArity]; omega⟩).isLt; omega⟩)
    simpa only [Expr.map, IndBlockDecor.map] using h

/-- Map a `LocalTele` along a signature prefix `pre : ζ₀ ⟶ ζ₁`. -/
def localTeleMap {ζ₀ ζ₁ : Sigs} (pre : ζ₀ ⟶ ζ₁) {ℓ : Nat} :
    {n m : Nat} → LocalTele ζ₀ ℓ n m → LocalTele ζ₁ ℓ n m
  | _, _, .nil => .nil
  | _, _, .snocVar Ξ A => (localTeleMap pre Ξ).snocVar (A.map pre)
  | _, _, .snocLet Ξ A v => (localTeleMap pre Ξ).snocLet (A.map pre) (v.map pre)

theorem localTeleMap_letSubst {ζ₀ ζ₁ : Sigs} (pre : ζ₀ ⟶ ζ₁) {ℓ n m : Nat}
    (Ξ : LocalTele ζ₀ ℓ n m) :
    (localTeleMap pre Ξ).letSubst = fun v => (Ξ.letSubst v).map pre := by
  induction Ξ with
  | nil => funext v; exact v.elim0
  | snocVar Ξ' _ ih =>
    funext v; cases v using Fin.lastCases with
    | last => simp [localTeleMap, LocalTele.letSubst, Subst.lift]
    | cast j =>
      simp only [localTeleMap, LocalTele.letSubst, Subst.lift, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
      rw [congrFun ih j, ← Expr.map_wk]
  | snocLet Ξ' _ v' ih =>
    funext v; cases v using Fin.lastCases with
    | last =>
      simp only [localTeleMap, LocalTele.letSubst, Subst.extend, Fin.snoc, Fin.val_last, Nat.lt_irrefl,
        ↓reduceDIte, cast_eq]
      rw [ih]
      exact (Expr.map_subst pre Ξ'.letSubst v').symm
    | cast j =>
      simp only [localTeleMap, LocalTele.letSubst, Subst.extend, Fin.snoc, Fin.val_castSucc, Fin.is_lt,
        ↓reduceDIte, cast_eq]
      exact congrFun ih j

theorem localTeleMap_toCtx {ζ₀ ζ₁ : Sigs} (pre : ζ₀ ⟶ ζ₁) {ℓ n m : Nat}
    (Ξ : LocalTele ζ₀ ℓ n m) :
    (localTeleMap pre Ξ).toCtx = Ξ.toCtx.map pre := by
  induction Ξ with
  | nil => rfl
  | snocVar Ξ A ih =>
    simp only [localTeleMap, LocalTele.toCtx, Metalean.Ctx.map, Tele.map]
    congr 1
    rw [Expr.map_subst, localTeleMap_letSubst]; rfl
  | snocLet _ _ _ ih => exact ih

private theorem tele_entry_map {ζ₀ ζ₁ : Sigs} (pre : ζ₀ ⟶ ζ₁) {ℓ a b p : Nat}
    (Δ : Metalean.Ctx ζ₀ ℓ a b) (hap : a ≤ p) (hpb : p < b) :
    Metalean.Ctx.entry (Δ.map pre) hap hpb = (Metalean.Ctx.entry Δ hap hpb).map pre := by
  induction Δ with
  | nil => omega
  | snoc Δ' B ih =>
    unfold Metalean.Ctx.entry
    simp only [Metalean.Ctx.map, Tele.map]
    split
    · rename_i heq; subst heq; rfl
    · exact ih (by omega)

theorem srcFieldUsed_map_iff {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    (stepPre : E₀.as ⟶ E₁.as) {ι : IndSig} {η : Head ζ₀ (.inductive ι)}
    (dec : IndBlockDecor E₀ η) (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort)) (j : Nat) :
    SrcFieldUsed (dec.map stepPre) sSort c j ↔ SrcFieldUsed dec sSort c j := by
  constructor <;> rintro ⟨k, hk, hjk, hm⟩
  · refine ⟨k, hk, hjk, ?_⟩
    simp only [IndBlockDecor.map] at hm
    rwa [tele_entry_map, Expr.mentions_map] at hm
  · refine ⟨k, hk, hjk, ?_⟩
    simp only [IndBlockDecor.map]
    rwa [tele_entry_map, Expr.mentions_map]

theorem propProjTelescopeOK_map_env {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    (stepPre : E₀.as ⟶ E₁.as) (hpre : pre₁.sigs = Sigs.Prefix.trans pre₀.sigs stepPre.sigs)
    {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {sSort : Fin ι.nsorts}
    {c : Fin (ι.nctors sSort)} {hi : IsEmpty (Fin (ι.nindices sSort))}
    {ℓ : Nat} {ls : Fin ι.nlevels → Level ℓ} {dec : IndBlockDecor E₀ η} {field : Nat}
    (hok : PropProjTelescopeOK E₀ (pre := pre₀) η sSort c hi ls dec field) :
    PropProjTelescopeOK E₁ (pre := pre₁) (η.map stepPre.sigs) sSort c hi ls (dec.map stepPre) field := by
  intro j hjf hjt hused
  obtain ⟨vj, hgp⟩ := hok j hjf hjt ((srcFieldUsed_map_iff stepPre dec sSort c j).mp hused)
  refine ⟨vj, ?_⟩
  have hgp' := hgp.map stepPre
  rw [head_map_trans, ← hpre] at hgp'
  exact hgp'

theorem univDenotes_mono {levels₀ levels₁ : Nat → Option level_ast.Univ}
    (hlev : ∀ l u, levels₀ l = some u → levels₁ l = some u)
    {ps : List U32} {hnodup : ps.Nodup} {l : U32} {u : Level ps.length}
    (h : Leap.EndStatement.UnivDenotes levels₀ ps hnodup l u) :
    Leap.EndStatement.UnivDenotes levels₁ ps hnodup l u := by
  obtain ⟨r, hr, rfl⟩ := h
  refine ⟨r, ?_, rfl⟩
  induction hr with
  | zero hc => exact .zero (hlev _ _ hc)
  | succ hc _ ih => exact .succ (hlev _ _ hc) ih
  | max hc _ _ ih1 ih2 => exact .max (hlev _ _ hc) ih1 ih2
  | imax hc _ _ ih1 ih2 => exact .imax (hlev _ _ hc) ih1 ih2
  | param hc hi => exact .param (hlev _ _ hc) hi

theorem exprDenotes_map_env {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    {B₀ : BindingTable E₀ pre₀} {B₁ : BindingTable E₁ pre₁}
    {stepPre : E₀.as ⟶ E₁.as} (hext : BindingTableExtends B₀ B₁ stepPre)
    {nodes₀ nodes₁ : Nat → Option expr_ast.Node}
    {levels₀ levels₁ : Nat → Option level_ast.Univ}
    (hnd : ∀ e nd, nodes₀ e = some nd → nodes₁ e = some nd)
    (hlev : ∀ l u, levels₀ l = some u → levels₁ l = some u)
    {ps : List U32} {hnodup : ps.Nodup} {n m : Nat}
    {Ξ : LocalTele ζ₀ ps.length n m} {φ : U32 → Option (Var n)}
    {e : U32} {e' : Expr ζ₀ ps.length n}
    (hden : ExprDenotes E₀ .all B₀ nodes₀ levels₀ ps hnodup Ξ φ e e') :
    ExprDenotes E₁ .all B₁ nodes₁ levels₁ ps hnodup (localTeleMap stepPre.sigs Ξ) φ e
      (e'.map stepPre.sigs) := by
  induction hden with
  | bound hlt hc => exact .bound hlt (hnd _ _ hc)
  | free hc hfv => exact .free (hnd _ _ hc) hfv
  | sort hc hu => exact .sort (hnd _ _ hc) (univDenotes_mono hlev hu)
  | const hc hres hco hls hdt =>
    rw [Expr.map_wkClosed]
    exact .const (hnd _ _ hc) (hext.resolve_mono _ _ hres) (hext.coord_mono _ _ hco)
      (hls.imp fun _ _ h => univDenotes_mono hlev h) (denoteCoord_map_env hext hdt)
  | app hc _ _ ihf iha => exact .app (hnd _ _ hc) ihf iha
  | lam hc _ _ iht ihb => exact .lam (hnd _ _ hc) iht ihb
  | pi hc _ _ iht ihb => exact .pi (hnd _ _ hc) iht ihb
  | letE hc _ _ _ iht ihv ihb => exact .letE (hnd _ _ hc) iht ihv ihb
  | natLit hc hlit =>
    rw [Expr.map_wkClosed]
    exact .natLit (hnd _ _ hc) (litN_map_env hext _ hlit)
  | strLit hc hlit =>
    rw [Expr.map_wkClosed]
    exact .strLit (hnd _ _ hc) (litS_map_env hext hlit)
  | @proj ι η n m Ξ φ e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx dec
      hc hres hco hdec huniq hlt hfi _ hsty _ hgp ihs =>
    rw [canonicalProjTerm_map stepPre, head_map_trans, ← hext.pre_sigs]
    have hsty' := hsty.map (K₂ := .all) stepPre (fun _ _ _ => trivial)
    rw [← localTeleMap_toCtx stepPre.sigs Ξ] at hsty'
    have hsubEq : (s'.subst Ξ.letSubst).map stepPre.sigs =
        (s'.map stepPre.sigs).subst (localTeleMap stepPre.sigs Ξ).letSubst := by
      rw [Expr.map_subst, localTeleMap_letSubst]; rfl
    have hpsEq : (Expr.ind η sSort ls (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim).map stepPre.sigs =
        .ind (η.map stepPre.sigs) sSort ls
          (fun p => ((ps_raw p).map stepPre.sigs).subst (localTeleMap stepPre.sigs Ξ).letSubst) hi.elim := by
      simp only [Expr.map]
      congr 1
      · funext p; rw [Expr.map_subst, localTeleMap_letSubst]; rfl
      · funext i; exact hi.elim i
    rw [hsubEq, hpsEq] at hsty'
    have hgp' := hgp.map stepPre
    rw [head_map_trans, ← hext.pre_sigs] at hgp'
    exact .proj (hnd _ _ hc) (hext.resolve_mono _ _ hres) (hext.coord_mono _ _ hco)
      (hext.indDecor_mono η dec hdec) huniq hlt hfi ihs hsty' (fun _ => trivial) hgp'

theorem exprProjTeleOK_map_env {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    {B₀ : BindingTable E₀ pre₀} {B₁ : BindingTable E₁ pre₁}
    {stepPre : E₀.as ⟶ E₁.as} (hext : BindingTableExtends B₀ B₁ stepPre)
    {nodes₀ nodes₁ : Nat → Option expr_ast.Node}
    (hnd : ∀ e nd, nodes₀ e = some nd → nodes₁ e = some nd)
    {ℓ n : Nat} {e : U32} {e' : Expr ζ₀ ℓ n}
    (hpt : ExprProjTeleOK E₀ B₀ nodes₀ e e') :
    ExprProjTeleOK E₁ B₁ nodes₁ e (e'.map stepPre.sigs) := by
  induction hpt with
  | bound hc => exact .bound (hnd _ _ hc)
  | free hc => exact .free (hnd _ _ hc)
  | sort hc => exact .sort (hnd _ _ hc)
  | const hc => exact .const (hnd _ _ hc)
  | natLit hc => exact .natLit (hnd _ _ hc)
  | strLit hc => exact .strLit (hnd _ _ hc)
  | app hc _ _ ihf iha => exact .app (hnd _ _ hc) ihf iha
  | lam hc _ _ iht ihb => exact .lam (hnd _ _ hc) iht ihb
  | pi hc _ _ iht ihb => exact .pi (hnd _ _ hc) iht ihb
  | letE hc _ _ _ iht ihv ihb => exact .letE (hnd _ _ hc) iht ihv ihb
  | @proj ι η ℓ n e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx dec
      hc hres hco hdec huniq hlt hfi _ hok ihs =>
    rw [canonicalProjTerm_map stepPre, head_map_trans, ← hext.pre_sigs]
    exact .proj (hnd _ _ hc) (hext.resolve_mono _ _ hres) (hext.coord_mono _ _ hco)
      (hext.indDecor_mono η dec hdec) huniq hlt hfi ihs
      (propProjTelescopeOK_map_env stepPre hext.pre_sigs hok)

private theorem rawUnivEval_mono {src₀ src₁ : Nat → Option level_ast.Univ}
    (hlev : ∀ l u, src₀ l = some u → src₁ l = some u) {l : U32} {u : Lvl}
    (h : RawUnivEval src₀ l u) : RawUnivEval src₁ l u := by
  induction h with
  | zero hc => exact .zero (hlev _ _ hc)
  | param hc => exact .param (hlev _ _ hc)
  | succ hc _ ih => exact .succ (hlev _ _ hc) ih
  | max hc _ _ ih1 ih2 => exact .max (hlev _ _ hc) ih1 ih2
  | imax hc _ _ ih1 ih2 => exact .imax (hlev _ _ hc) ih1 ih2

private theorem nodesAvoids_of_ext {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {nodes₀ nodes₁ : Nat → Option expr_ast.Node}
    (hnd : ∀ e nd, nodes₀ e = some nd → nodes₁ e = some nd)
    {ℓ n : Nat} {e : U32} {e' : Expr ζ ℓ n}
    (hpt : ExprProjTeleOK E B nodes₀ e e') :
    ∀ {k : Nat}, NodesAvoids nodes₁ e k → NodesAvoids nodes₀ e k := by
  induction hpt with
  | bound hc =>
    intro k hav; cases hav with
    | bound hc1 hne =>
      have := hnd _ _ hc; rw [hc1] at this; cases this
      exact .bound hc hne
    | free hc1 | sort hc1 | const hc1 | nat hc1 | str hc1
    | app hc1 _ _ | lam hc1 _ _ | pi hc1 _ _ | letE hc1 _ _ _ | proj hc1 _ =>
      have := hnd _ _ hc; rw [hc1] at this; cases this
  | free hc => intro _ _; exact .free hc
  | sort hc => intro _ _; exact .sort hc
  | const hc => intro _ _; exact .const hc
  | natLit hc => intro _ _; exact .nat hc
  | strLit hc => intro _ _; exact .str hc
  | app hc _ _ ih1 ih2 =>
    intro k hav; cases hav with
    | app hc1 h1 h2 =>
      have := hnd _ _ hc; rw [hc1] at this; cases this
      exact .app hc (ih1 h1) (ih2 h2)
    | bound hc1 _ | free hc1 | sort hc1 | const hc1 | nat hc1 | str hc1
    | lam hc1 _ _ | pi hc1 _ _ | letE hc1 _ _ _ | proj hc1 _ =>
      have := hnd _ _ hc; rw [hc1] at this; cases this
  | lam hc _ _ ih1 ih2 =>
    intro k hav; cases hav with
    | lam hc1 h1 h2 =>
      have := hnd _ _ hc; rw [hc1] at this; cases this
      exact .lam hc (ih1 h1) (ih2 h2)
    | bound hc1 _ | free hc1 | sort hc1 | const hc1 | nat hc1 | str hc1
    | app hc1 _ _ | pi hc1 _ _ | letE hc1 _ _ _ | proj hc1 _ =>
      have := hnd _ _ hc; rw [hc1] at this; cases this
  | pi hc _ _ ih1 ih2 =>
    intro k hav; cases hav with
    | pi hc1 h1 h2 =>
      have := hnd _ _ hc; rw [hc1] at this; cases this
      exact .pi hc (ih1 h1) (ih2 h2)
    | bound hc1 _ | free hc1 | sort hc1 | const hc1 | nat hc1 | str hc1
    | app hc1 _ _ | lam hc1 _ _ | letE hc1 _ _ _ | proj hc1 _ =>
      have := hnd _ _ hc; rw [hc1] at this; cases this
  | letE hc _ _ _ ih1 ih2 ih3 =>
    intro k hav; cases hav with
    | letE hc1 h1 h2 h3 =>
      have := hnd _ _ hc; rw [hc1] at this; cases this
      exact .letE hc (ih1 h1) (ih2 h2) (ih3 h3)
    | bound hc1 _ | free hc1 | sort hc1 | const hc1 | nat hc1 | str hc1
    | app hc1 _ _ | lam hc1 _ _ | pi hc1 _ _ | proj hc1 _ =>
      have := hnd _ _ hc; rw [hc1] at this; cases this
  | proj hc _ _ _ _ _ _ _ _ ih =>
    intro k hav; cases hav with
    | proj hc1 h1 =>
      have := hnd _ _ hc; rw [hc1] at this; cases this
      exact .proj hc (ih h1)
    | bound hc1 _ | free hc1 | sort hc1 | const hc1 | nat hc1 | str hc1
    | app hc1 _ _ | lam hc1 _ _ | pi hc1 _ _ | letE hc1 _ _ _ =>
      have := hnd _ _ hc; rw [hc1] at this; cases this

private theorem piBodyAt_of_ext {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {nodes₀ nodes₁ : Nat → Option expr_ast.Node}
    (hnd : ∀ e nd, nodes₀ e = some nd → nodes₁ e = some nd)
    {ℓ n : Nat} {e b : U32} : ∀ {k : Nat} {d : Expr ζ ℓ n},
      ExprProjTeleOK E B nodes₀ e d →
      PiBodyAt nodes₁ e k b →
      PiBodyAt nodes₀ e k b ∧ ∃ (n' : Nat) (b' : Expr ζ ℓ n'), ExprProjTeleOK E B nodes₀ b b'
  | 0, d, hpt, .zero hc => by
    cases hpt with
    | pi hc0 _ hptb =>
      have heq := hnd _ _ hc0; rw [hc] at heq; cases heq
      exact ⟨.zero hc0, _, _, hptb⟩
    | bound hc0 | free hc0 | sort hc0 | const hc0 | natLit hc0 | strLit hc0
    | app hc0 _ _ | lam hc0 _ _ | letE hc0 _ _ _ | proj hc0 _ _ _ _ _ _ _ _ =>
      have heq := hnd _ _ hc0; rw [hc] at heq; cases heq
  | k + 1, d, hpt, .succ hc hb => by
    cases hpt with
    | pi hc0 _ hptb =>
      have heq := hnd _ _ hc0
      rw [hc] at heq; cases heq
      obtain ⟨hpb0, n', b', hpt'⟩ := piBodyAt_of_ext hnd hptb hb
      exact ⟨.succ hc0 hpb0, n', b', hpt'⟩
    | bound hc0 | free hc0 | sort hc0 | const hc0 | natLit hc0 | strLit hc0
    | app hc0 _ _ | lam hc0 _ _ | letE hc0 _ _ _ | proj hc0 _ _ _ _ _ _ _ _ =>
      have heq := hnd _ _ hc0; rw [hc] at heq; cases heq

private theorem perm_teleMatch_map {ζ₀ ζ₁ : Sigs} (pre : ζ₀ ⟶ ζ₁) {ℓ a k : Nat}
    {p : Perm k} {Δ₁ Δ₂ : Metalean.Ctx ζ₀ ℓ a (a + k)}
    (hm : p.TeleMatch Δ₁ Δ₂) : p.TeleMatch (Δ₁.map pre) (Δ₂.map pre) := by
  intro j
  have hj := hm j
  rw [tele_entry_map, tele_entry_map, ← Expr.map_rename, ← Expr.map_rename, ← Expr.map_rename, hj]

/-- **Master `RowReadsAsC` Step-Lifting Theorem:** every existing declaration row reading in `L₀`
lifts automatically across an environment extension `stepPre : L₀.E.as ⟶ L₁.E.as`,
`BindingTableExtends`, and monotonic node/level arenas to `L₁`. -/
theorem rowReadsAsC_lift_step {L₀ L₁ : LogicalWorld}
    (stepPre : L₀.E.as ⟶ L₁.E.as)
    (hext : BindingTableExtends L₀.B L₁.B stepPre)
    (hnd : ∀ e nd, L₀.nodes e = some nd → L₁.nodes e = some nd)
    (hlev : ∀ l u, L₀.srcLevels l = some u → L₁.srcLevels l = some u)
    (hdecInj : ∀ {ι : IndSig} (η : Head L₀.ζ (.inductive ι)) (dec₁ : IndBlockDecor L₁.E (η.map stepPre.sigs)),
      L₁.B.indDecor (η.map stepPre.sigs) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map stepPre)
    {d : DeclInfo} {occ : Occurrence}
    (hr : RowReadsAsC L₀ d occ) :
    RowReadsAsC L₁ d occ := by
  obtain ⟨rc, hndp, ty₀, u, hco, htyD, htyP, htyTy, hdenAll, hdef, hind, hctor, hrec, hquot⟩ := hr
  refine ⟨rc.map stepPre.sigs, hndp, ty₀.map stepPre.sigs, u,
    hext.coord_mono occ rc hco,
    exprDenotes_map_env hext hnd hlev htyD,
    exprProjTeleOK_map_env hext hnd htyP,
    by simpa using htyTy.map stepPre,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Coordinate denotation typing
    intro ℓ ls hlen
    obtain ⟨t, hdt, hty⟩ := hdenAll ls hlen
    refine ⟨t.map stepPre.sigs, denoteCoord_map_env hext hdt, ?_⟩
    have hty' := hty.map stepPre
    rwa [Expr.map_instL] at hty'
  · -- Safe definition unfolding
    intro val hints hk hs
    obtain ⟨v₀, hvD, hvP, hvTy, hunf⟩ := hdef val hints hk hs
    refine ⟨v₀.map stepPre.sigs, exprDenotes_map_env hext hnd hlev hvD,
      exprProjTeleOK_map_env hext hnd hvP, by simpa using hvTy.map stepPre, ?_⟩
    intro ℓ ls hlen t
    dsimp only
    intro hdt
    obtain ⟨t₀, hdt₀, _⟩ := hdenAll ls hlen
    have hdt₁ := denoteCoord_map_env hext hdt₀
    rw [hdt] at hdt₁; cases hdt₁
    have hEq := (hunf ls hlen t₀ hdt₀).map stepPre
    rwa [Expr.map_instL, Expr.map_instL] at hEq
  · -- Inductive row
    intro np ni ctors rec refl nst all res idx hk
    obtain ⟨ι, η, sSort, dec, rfl, hdec, hnp, hni, hall, ⟨hct, hctors⟩, hnorec, htm, hnonprop,
      ⟨u_res, hEq, hraw, hlvD⟩⟩ := hind np ni ctors rec refl nst all res idx hk
    have hblk : (L₁.E.get (η.map stepPre.sigs)).block = (L₀.E.get η).block.map stepPre.sigs := by
      rw [Env.get_map stepPre]; cases L₀.E.get η; rfl
    refine ⟨ι, η.map stepPre.sigs, sSort, dec.map stepPre, rfl,
      hext.indDecor_mono η dec hdec, hnp, hni, hall, ⟨hct, ?_⟩, hnorec, ?_, ?_,
      ⟨u_res, hEq, rawUnivEval_mono hlev hraw, by simpa [hblk, Inductive.map] using hlvD⟩⟩
    · intro j hj
      obtain ⟨occC, hresC, hcoC⟩ := hctors j hj
      exact ⟨occC, hext.resolve_mono _ _ hresC, hext.coord_mono _ _ hcoC⟩
    · intro c
      have hm := perm_teleMatch_map stepPre.sigs (htm c)
      simpa [IndBlockDecor.map, hblk, Inductive.map, Ctor.map, Ctor.fieldTele_map, Tele.map_castEnd] using hm
    · intro hne0
      have hne0' : (L₀.E.get η).block.level ≠ .zero := by simpa [hblk, Inductive.map] using hne0
      obtain ⟨hord, hrecf⟩ := hnonprop hne0'
      refine ⟨fun s' c f => by simpa [hblk, Inductive.map, Ctor.map, Field.map] using hord s' c f,
        fun s' c r => ?_⟩
      obtain ⟨u_r, hty_r, hle_r⟩ := hrecf s' c r
      have hty_r' := hty_r.map stepPre
      refine ⟨u_r, ?_, by simpa [hblk, Inductive.map] using hle_r⟩
      rw [Metalean.Checker.Value.recFieldBaseType_map stepPre] at hty_r'
      simpa [hblk, Inductive.map, Ctor.map, Ctor.ordinaryTele_map, Ctx.map_append] using hty_r'
  · -- Constructor row
    intro ind np nf hk
    obtain ⟨ι, η, sSort, c, occInd, rfl, hresInd, hcoInd, hnp, hnf, hprop⟩ := hctor ind np nf hk
    have hblk : (L₁.E.get (η.map stepPre.sigs)).block = (L₀.E.get η).block.map stepPre.sigs := by
      rw [Env.get_map stepPre]; cases L₀.E.get η; rfl
    refine ⟨ι, η.map stepPre.sigs, sSort, c, occInd, rfl,
      hext.resolve_mono _ _ hresInd, hext.coord_mono _ _ hcoInd, hnp, hnf, ?_⟩
    intro hl0 huniq hi dec₁ hdec₁
    obtain ⟨dec₀, hdec₀, rfl⟩ := hdecInj η dec₁ hdec₁
    obtain ⟨hEq, htyEq, hnotav⟩ := hprop (by simpa [hblk, Inductive.map] using hl0) huniq hi dec₀ hdec₀
    refine ⟨hEq, ?_, ?_⟩
    · have hcast : ∀ {nl : Nat} (hE : ι.nlevels = nl) (e : Expr L₀.ζ ι.nlevels 0),
          (hE ▸ e : Expr L₀.ζ nl 0).map stepPre.sigs = hE ▸ (e.map stepPre.sigs) := by
        intro nl hE e; subst hE; rfl
      rw [htyEq, hcast hEq, Ctx.map_pi, Ctx.map_append]
      simp only [hblk, Inductive.map, IndBlockDecor.map, Expr.map]
      congr 1; congr 1; congr 1; funext i; exact hi.elim i
    · intro f hf b hpb hused hav1
      obtain ⟨hpb0, _, _, hptb⟩ := piBodyAt_of_ext hnd htyP hpb
      have hused0 := (srcFieldUsed_map_iff stepPre dec₀ sSort c f).mp hused
      exact hnotav f hf b hpb0 hused0 (nodesAvoids_of_ext hnd hptb hav1)
  · -- Recursor row
    intro np ni nm nmin rules k ind hk
    obtain ⟨ι, η, sSort, dec, occInd, hpsLen, rfl, hdec, hresInd, hcoInd, hnp, hni, hnm, hnmin,
      hkProp, hrules⟩ := hrec np ni nm nmin rules k ind hk
    have hblk : (L₁.E.get (η.map stepPre.sigs)).block = (L₀.E.get η).block.map stepPre.sigs := by
      rw [Env.get_map stepPre]; cases L₀.E.get η; rfl
    refine ⟨ι, η.map stepPre.sigs, sSort, dec.map stepPre, occInd, hpsLen, rfl,
      hext.indDecor_mono η dec hdec, hext.resolve_mono _ _ hresInd, ?_, hnp, hni, hnm, hnmin,
      by simpa [hblk, Inductive.map] using hkProp, ?_⟩
    · cases sSort with
      | inl s => exact hext.coord_mono _ _ hcoInd
      | inr a =>
        have hco' := hext.coord_mono _ _ hcoInd
        change L₁.B.coord occInd = some (.ind ((L₁.E.get (η.map stepPre.sigs)).block.auxSorts a).head
          ((L₁.E.get (η.map stepPre.sigs)).block.auxSorts a).sort)
        rw [hblk]; exact hco'
    · dsimp only
      intro r hr_mem
      obtain ⟨c, occC, rhs₀, hnf, hresC, hcoC, hrhsD, hrhsP, hrhsTy, hrhsEq⟩ := hrules r hr_mem
      refine ⟨c, occC, rhs₀.map stepPre.sigs, hnf, hext.resolve_mono _ _ hresC, ?_,
        exprDenotes_map_env hext hnd hlev hrhsD,
        exprProjTeleOK_map_env hext hnd hrhsP, ?_, ?_⟩
      · cases sSort with
        | inl s => exact hext.coord_mono _ _ hcoC
        | inr a =>
          obtain ⟨hcoC1, haux⟩ := hcoC
          have hcoC1' := hext.coord_mono _ _ hcoC1
          have hAuxLift : ∀ (B₁ : Inductive L₁.ζ ι),
              B₁ = (L₀.E.get η).block.map stepPre.sigs →
              let aux := B₁.auxSorts a
              let c_aux := c.cast aux.nctors_eq.symm
              L₁.B.coord occC = some (.ctor aux.head aux.sort c_aux) ∧
              ∀ dec_aux, L₁.B.indDecor aux.head = some dec_aux →
                (∀ (j : Fin (ι.allCtorArity (.inr a) c)),
                  (((dec.map stepPre).ctorPerm (.inr a) c).toMeta j).val =
                    ((dec_aux.ctorPerm (.inl aux.sort) c_aux).toMeta ⟨j.val, by
                      have hj := j.isLt; have h := aux.ctorArity_eq c
                      dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at hj h ⊢
                      omega⟩).val) ∧
                ((dec.map stepPre).srcFields (.inr a) c =
                  (Metalean.Ctx.substN (B₁.auxParams (η.map stepPre.sigs) a Level.param .var)
                    (aux.containerSig.allCtorArity (.inl aux.sort) c_aux)
                    ((dec_aux.srcFields (.inl aux.sort) c_aux){B₁.auxLevels a Level.param})).castEnd
                    (by
                      have h := aux.ctorArity_eq c
                      dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at h ⊢
                      omega)) := by
            intro B₁ hB₁; subst hB₁
            refine ⟨hcoC1', fun dec_aux₁ hdec_aux₁ => ?_⟩
            obtain ⟨dec_aux₀, hdec_aux₀, rfl⟩ := hdecInj ((L₀.E.get η).block.auxSorts a).head dec_aux₁ hdec_aux₁
            obtain ⟨hperm, hsrc⟩ := haux dec_aux₀ hdec_aux₀
            refine ⟨fun j => hperm j, ?_⟩
            simp only [IndBlockDecor.map, hsrc]
            rw [Metalean.Ctx.map, Tele.map_castEnd]
            congr 1
            change (Metalean.Ctx.substN _ _ _).map stepPre.sigs = _
            rw [ctx_map_substN, Ctx.map_instL]
            simp only [Inductive.auxParams_map]
            rfl
          exact hAuxLift (L₁.E.get (η.map stepPre.sigs)).block hblk
      · have hty' := hrhsTy.map stepPre
        rwa [publicRuleRedexPiType_map_env stepPre] at hty'
      · have hEq' := hrhsEq.map stepPre
        rw [publicRuleRedexCtx_map_env stepPre, publicRuleRedexRet_map_env stepPre,
          publicRuleSaturatedRedex_map_env stepPre, Expr.map_apps, Expr.map_wkClosed] at hEq'
        exact hEq'
  · -- Quot row
    intro q hk
    obtain ⟨η, h1, h2, h3, h4⟩ := hquot q hk
    exact ⟨η.map stepPre.sigs, fun h => by rw [h1 h]; rfl, fun h => by rw [h2 h]; rfl,
      fun h => by rw [h3 h]; rfl, fun h => by rw [h4 h]; rfl⟩

/-! #### 4b. New-Row `RowReadsAsC` Constructors & `WorldAgreesC` Step Extensions -/

/-- Lift `WorldAgreesC.reservedBuiltins` across an environment step when no previously-absent
reserved builtin (`Nat`, `Nat.zero`, `Nat.succ`, `Bool`, `String.ofList`) is newly introduced,
or handle newly introduced ones via explicit callbacks. -/
theorem reservedBuiltins_lift_step {W₀ W₁ : World} {g₀ g₁ : GenContextC} {K₀ : U32 → Prop}
    {L₀ L₁ : LogicalWorld}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (stepPre : L₀.E.as ⟶ L₁.E.as)
    (hext : BindingTableExtends L₀.B L₁.B stepPre)
    (hNatNew : ∀ n d, g₁.resolve `Nat = some n → W₁.decl n = some d → d.Safe →
      (g₀.resolve `Nat = some n ∧ ∃ d₀, W₀.decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ natT : Expr L₁.ζ 0 0,
        litC L₁.E L₁.B `Nat List.nil = some natT ∧
        (∀ k : Nat, ∃ t : Expr L₁.ζ 0 0, litN L₁.E L₁.B k = some t ∧ (L₁.E[.nil] ⊢ t : natT)))
    (hZeroNew : ∀ n d, g₁.resolve `Nat.zero = some n → W₁.decl n = some d → d.Safe →
      (g₀.resolve `Nat.zero = some n ∧ ∃ d₀, W₀.decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ t : Expr L₁.ζ 0 0, litC L₁.E L₁.B `Nat.zero List.nil = some t)
    (hSuccNew : ∀ n d, g₁.resolve `Nat.succ = some n → W₁.decl n = some d → d.Safe →
      (g₀.resolve `Nat.succ = some n ∧ ∃ d₀, W₀.decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ t : Expr L₁.ζ 0 0, litC L₁.E L₁.B `Nat.succ List.nil = some t)
    (hBoolNew : ∀ n d, g₁.resolve `Bool = some n → W₁.decl n = some d → d.Safe →
      (g₀.resolve `Bool = some n ∧ ∃ d₀, W₀.decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ boolT bt bf : Expr L₁.ζ 0 0,
        litC L₁.E L₁.B `Bool List.nil = some boolT ∧
        litC L₁.E L₁.B `Bool.true List.nil = some bt ∧
        litC L₁.E L₁.B `Bool.false List.nil = some bf ∧
        (L₁.E[.nil] ⊢ bt : boolT) ∧ (L₁.E[.nil] ⊢ bf : boolT))
    (hStrNew : ∀ ofL : Expr L₁.ζ 0 0,
      litC L₁.E L₁.B `String.ofList List.nil = some ofL →
      (∃ ofL₀ : Expr L₀.ζ 0 0, litC L₀.E L₀.B `String.ofList List.nil = some ofL₀ ∧
        ofL = ofL₀.map stepPre.sigs) ∨
      ∃ strT A : Expr L₁.ζ 0 0,
        litC L₁.E L₁.B `String List.nil = some strT ∧
        (L₁.E[.nil] ⊢ ofL : .forallE A strT.wk)) :
    (∀ n d, g₁.resolve `Nat = some n → W₁.decl n = some d → d.Safe →
      ∃ natT : Expr L₁.ζ 0 0,
        litC L₁.E L₁.B `Nat List.nil = some natT ∧
        (∀ k : Nat, ∃ t : Expr L₁.ζ 0 0,
          litN L₁.E L₁.B k = some t ∧ (L₁.E[.nil] ⊢ t : natT))) ∧
    (∀ n d, g₁.resolve `Nat.zero = some n → W₁.decl n = some d → d.Safe →
      ∃ t : Expr L₁.ζ 0 0, litC L₁.E L₁.B `Nat.zero List.nil = some t) ∧
    (∀ n d, g₁.resolve `Nat.succ = some n → W₁.decl n = some d → d.Safe →
      ∃ t : Expr L₁.ζ 0 0, litC L₁.E L₁.B `Nat.succ List.nil = some t) ∧
    (∀ n d, g₁.resolve `Bool = some n → W₁.decl n = some d → d.Safe →
      ∃ boolT bt bf : Expr L₁.ζ 0 0,
        litC L₁.E L₁.B `Bool List.nil = some boolT ∧
        litC L₁.E L₁.B `Bool.true List.nil = some bt ∧
        litC L₁.E L₁.B `Bool.false List.nil = some bf ∧
        (L₁.E[.nil] ⊢ bt : boolT) ∧ (L₁.E[.nil] ⊢ bf : boolT)) ∧
    (∀ ofL : Expr L₁.ζ 0 0,
      litC L₁.E L₁.B `String.ofList List.nil = some ofL →
      ∃ strT A : Expr L₁.ζ 0 0,
        litC L₁.E L₁.B `String List.nil = some strT ∧
        (L₁.E[.nil] ⊢ ofL : .forallE A strT.wk)) := by
  obtain ⟨rNat, rZero, rSucc, rBool, rStr⟩ := hL₀.reservedBuiltins
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n d hr hd hs
    rcases hNatNew n d hr hd hs with ⟨hr0, d0, hd0, hs0⟩ | hnew
    · obtain ⟨natT, hnat, hk⟩ := rNat n d0 hr0 hd0 hs0
      refine ⟨natT.map stepPre.sigs, litC_map_env hext hnat, fun k => ?_⟩
      obtain ⟨t, ht, hty⟩ := hk k
      exact ⟨t.map stepPre.sigs, litN_map_env hext k ht, hty.map stepPre⟩
    · exact hnew
  · intro n d hr hd hs
    rcases hZeroNew n d hr hd hs with ⟨hr0, d0, hd0, hs0⟩ | hnew
    · obtain ⟨t, ht⟩ := rZero n d0 hr0 hd0 hs0
      exact ⟨t.map stepPre.sigs, litC_map_env hext ht⟩
    · exact hnew
  · intro n d hr hd hs
    rcases hSuccNew n d hr hd hs with ⟨hr0, d0, hd0, hs0⟩ | hnew
    · obtain ⟨t, ht⟩ := rSucc n d0 hr0 hd0 hs0
      exact ⟨t.map stepPre.sigs, litC_map_env hext ht⟩
    · exact hnew
  · intro n d hr hd hs
    rcases hBoolNew n d hr hd hs with ⟨hr0, d0, hd0, hs0⟩ | hnew
    · obtain ⟨boolT, bt, bf, hb, hbt, hbf, htyT, htyF⟩ := rBool n d0 hr0 hd0 hs0
      exact ⟨boolT.map stepPre.sigs, bt.map stepPre.sigs, bf.map stepPre.sigs,
        litC_map_env hext hb, litC_map_env hext hbt, litC_map_env hext hbf,
        htyT.map stepPre, htyF.map stepPre⟩
    · exact hnew
  · intro ofL hofL
    rcases hStrNew ofL hofL with ⟨ofL0, hofL0, rfl⟩ | hnew
    · obtain ⟨strT, A, hstr, hty⟩ := rStr ofL0 hofL0
      refine ⟨strT.map stepPre.sigs, A.map stepPre.sigs, litC_map_env hext hstr, ?_⟩
      have hty' := hty.map stepPre
      simpa [Expr.map, Expr.map_wk] using hty'
    · exact hnew

/-- Lift `WorldAgreesC.nativeSound` across an environment step: existing authorized `NatOp`
definitions lift automatically via `denoteCoord_map_env`/`litN_map_env`/`Defeq.map`; only newly
authorized `NatOp` definitions need an equation (discharged e.g. by `nativeSound_of_all_natOpEq`). -/
theorem nativeSound_lift_step {W₀ W₁ : World} {g₀ : GenContextC} {K₀ : U32 → Prop}
    {L₀ L₁ : LogicalWorld}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (stepPre : L₀.E.as ⟶ L₁.E.as)
    (hext : BindingTableExtends L₀.B L₁.B stepPre)
    (hNatStep : ∀ cname op x y r occ rc,
      W₁.ClassIs cname .Definition → W₁.natOp cname = some op → W₁.authorized cname →
      NativeResult W₁ op x y r → L₁.B.resolve cname = some occ → L₁.B.coord occ = some rc →
      (∃ rc₀, W₀.ClassIs cname .Definition ∧ W₀.natOp cname = some op ∧ W₀.authorized cname ∧
        NativeResult W₀ op x y r ∧ L₀.B.resolve cname = some occ ∧ L₀.B.coord occ = some rc₀ ∧
        rc = rc₀.map stepPre.sigs) ∨
      ∃ (h' a' b' T r' : Expr L₁.ζ 0 0),
        denoteCoord L₁.E L₁.B rc List.nil = some h' ∧
        litN L₁.E L₁.B x = some a' ∧ litN L₁.E L₁.B y = some b' ∧
        (∀ z, r = .nat z → litN L₁.E L₁.B z = some r') ∧
        (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
          ∃ bocc brc, L₁.B.resolve bname = some bocc ∧ L₁.B.coord bocc = some brc ∧
            denoteCoord L₁.E L₁.B brc List.nil = some r') ∧
        (L₁.E[.nil] ⊢ .app (.app h' a') b' ≡ r' : T)) :
    ∀ cname op x y r occ rc,
      W₁.ClassIs cname .Definition → W₁.natOp cname = some op → W₁.authorized cname →
      NativeResult W₁ op x y r → L₁.B.resolve cname = some occ → L₁.B.coord occ = some rc →
      ∃ (h' a' b' T r' : Expr L₁.ζ 0 0),
        denoteCoord L₁.E L₁.B rc List.nil = some h' ∧
        litN L₁.E L₁.B x = some a' ∧ litN L₁.E L₁.B y = some b' ∧
        (∀ z, r = .nat z → litN L₁.E L₁.B z = some r') ∧
        (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
          ∃ bocc brc, L₁.B.resolve bname = some bocc ∧ L₁.B.coord bocc = some brc ∧
            denoteCoord L₁.E L₁.B brc List.nil = some r') ∧
        (L₁.E[.nil] ⊢ .app (.app h' a') b' ≡ r' : T) := by
  intro cname op x y r occ rc hcls hop hauth hres hresN hcoN
  rcases hNatStep cname op x y r occ rc hcls hop hauth hres hresN hcoN with
    ⟨rc₀, hcls0, hop0, hauth0, hres0, hresN0, hcoN0, rfl⟩ | hnew
  · obtain ⟨h', a', b', T, r', hh, ha, hb, hnat, hbool, heq⟩ :=
      hL₀.nativeSound cname op x y r occ rc₀ hcls0 hop0 hauth0 hres0 hresN0 hcoN0
    refine ⟨h'.map stepPre.sigs, a'.map stepPre.sigs, b'.map stepPre.sigs, T.map stepPre.sigs,
      r'.map stepPre.sigs, denoteCoord_map_env hext hh, litN_map_env hext x ha,
      litN_map_env hext y hb, fun z hz => litN_map_env hext z (hnat z hz), fun bn cls hr => ?_,
      heq.map stepPre⟩
    obtain ⟨bocc, brc, hbr, hbc, hbd⟩ := hbool bn cls hr
    exact ⟨bocc, brc.map stepPre.sigs, hext.resolve_mono _ _ hbr, hext.coord_mono _ _ hbc,
      denoteCoord_map_env hext hbd⟩
  · exact hnew

/-- **Master `WorldAgreesC` Step-Extension Theorem:** lifts `WorldAgreesC W₀ g₀ K₀ L₀` across an
environment prefix extension `stepPre : L₀.E.as ⟶ L₁.E.as`, `BindingTableExtends`, and monotonic
arenas; only newly resolved declarations need `RowReadsAsC L₁`, while all previously resolved rows
lift automatically via `rowReadsAsC_lift_step`. -/
theorem worldAgrees_extend_step {W₀ W₁ : World} {g₀ g₁ : GenContextC} {K₀ K₁ : U32 → Prop}
    {L₀ L₁ : LogicalWorld}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (stepPre : L₀.E.as ⟶ L₁.E.as)
    (hext : BindingTableExtends L₀.B L₁.B stepPre)
    (hnd : ∀ e nd, L₀.nodes e = some nd → L₁.nodes e = some nd)
    (hlev : ∀ l u, L₀.srcLevels l = some u → L₁.srcLevels l = some u)
    (hdecInj : ∀ {ι : IndSig} (η : Head L₀.ζ (.inductive ι)) (dec₁ : IndBlockDecor L₁.E (η.map stepPre.sigs)),
      L₁.B.indDecor (η.map stepPre.sigs) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map stepPre)
    (hDeclNew : ∀ n d occ, W₁.decl n = some d → L₁.B.resolve n = some occ →
      (W₀.decl n = some d ∧ L₀.B.resolve n = some occ) ∨ RowReadsAsC L₁ d occ)
    (hResolveSafe : ∀ n occ, L₁.B.resolve n = some occ → ∃ d, W₁.decl n = some d ∧ d.Safe)
    (hResolvesFoot : ∀ n d, CFootprint W₁ g₁ K₁ n → W₁.decl n = some d → d.Safe →
      ∃ occ, L₁.B.resolve n = some occ)
    (hSpellings : ∀ sp ∈ fixedSpellings,
      match g₁.resolve sp with
      | none => L₁.B.support sp = none
      | some n =>
        match W₁.decl n with
        | some d =>
          if d.unsafe_ = false ∧ d.partial_ = false then
            ∃ occ, L₁.B.resolve n = some occ ∧ L₁.B.support sp = some occ
          else L₁.B.support sp = none
        | none => L₁.B.support sp = none)
    (hKnown : GenKnownMatch W₁ g₁)
    (hNodesAgree : ∀ e nd, W₁.node e = some nd → L₁.nodes e.val = some nd)
    (hNodesAgreeInv : ∀ e nd, L₁.nodes e.val = some nd → W₁.node e = some nd)
    (hCtorKind : ∀ n d occ {ι} (η : Head L₁.ζ (.inductive ι)) (sSort : Fin ι.nsorts)
      (c : Fin (ι.nctors sSort)),
      W₁.decl n = some d → L₁.B.resolve n = some occ → L₁.B.coord occ = some (.ctor η sSort c) →
      ∃ ind np nf, d.kind = .Constructor ind np nf)
    (hSrcLevels : ∀ l u, W₁.srcLevel l = some u → L₁.srcLevels l.val = some u)
    (hLevels : ∀ l u, W₁.level l = some u → RawUnivEval L₁.srcLevels l u)
    (hReserved :
      (∀ n d, g₁.resolve `Nat = some n → W₁.decl n = some d → d.Safe →
        ∃ natT : Expr L₁.ζ 0 0,
          litC L₁.E L₁.B `Nat List.nil = some natT ∧
          (∀ k : Nat, ∃ t : Expr L₁.ζ 0 0, litN L₁.E L₁.B k = some t ∧ (L₁.E[.nil] ⊢ t : natT))) ∧
      (∀ n d, g₁.resolve `Nat.zero = some n → W₁.decl n = some d → d.Safe →
        ∃ t : Expr L₁.ζ 0 0, litC L₁.E L₁.B `Nat.zero List.nil = some t) ∧
      (∀ n d, g₁.resolve `Nat.succ = some n → W₁.decl n = some d → d.Safe →
        ∃ t : Expr L₁.ζ 0 0, litC L₁.E L₁.B `Nat.succ List.nil = some t) ∧
      (∀ n d, g₁.resolve `Bool = some n → W₁.decl n = some d → d.Safe →
        ∃ boolT bt bf : Expr L₁.ζ 0 0,
          litC L₁.E L₁.B `Bool List.nil = some boolT ∧
          litC L₁.E L₁.B `Bool.true List.nil = some bt ∧
          litC L₁.E L₁.B `Bool.false List.nil = some bf ∧
          (L₁.E[.nil] ⊢ bt : boolT) ∧ (L₁.E[.nil] ⊢ bf : boolT)) ∧
      (∀ ofL : Expr L₁.ζ 0 0,
        litC L₁.E L₁.B `String.ofList List.nil = some ofL →
        ∃ strT A : Expr L₁.ζ 0 0,
          litC L₁.E L₁.B `String List.nil = some strT ∧
          (L₁.E[.nil] ⊢ ofL : .forallE A strT.wk)))
    (hNative : ∀ cname op x y r occ rc,
      W₁.ClassIs cname .Definition → W₁.natOp cname = some op → W₁.authorized cname →
      NativeResult W₁ op x y r → L₁.B.resolve cname = some occ → L₁.B.coord occ = some rc →
      ∃ (h' a' b' T r' : Expr L₁.ζ 0 0),
        denoteCoord L₁.E L₁.B rc List.nil = some h' ∧
        litN L₁.E L₁.B x = some a' ∧ litN L₁.E L₁.B y = some b' ∧
        (∀ z, r = .nat z → litN L₁.E L₁.B z = some r') ∧
        (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
          ∃ bocc brc, L₁.B.resolve bname = some bocc ∧ L₁.B.coord bocc = some brc ∧
            denoteCoord L₁.E L₁.B brc List.nil = some r') ∧
        (L₁.E[.nil] ⊢ .app (.app h' a') b' ≡ r' : T))
    (hPropProj : ∀ {ι : IndSig} (η : Head L₁.ζ (.inductive ι)) (sSort : Fin ι.nsorts)
      (c : Fin (ι.nctors sSort)) (hi : IsEmpty (Fin (ι.nindices sSort)))
      {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
      (fieldIdx : Fin (ι.ctors sSort c).nfields ⊕ Fin (ι.ctors sSort c).nrecFields),
      (L₁.E.get η).block.level = .zero →
      (∀ c' : Fin (ι.nctors sSort), c' = c) →
      match fieldIdx with
      | .inl f =>
        (∀ (j : Fin (ι.ctors sSort c).nfields) (_ : j.val < f.val),
          (((L₁.E.get η).block.ctors sSort c).ordinary f).type.mentions ⟨ι.nparams + j.val, by omega⟩ = true →
          Metalean.Checker.Value.GenericProjOK L₁.E η (Head.here.map L₁.pre.sigs) sSort c hi ls
            ((((L₁.E.get η).block.ctors sSort c).ordinary j).level{ls}) (.inl j)) →
        L₁.E[(L₁.E.get η).block.params{ls}.snoc (.ind η sSort ls Subst.id hi.elim)] ⊢
          Metalean.Checker.Value.canonicalProjMotive L₁.E η (Head.here.map L₁.pre.sigs) sSort c hi ls Subst.id (.inl f) :
          .sort ((((L₁.E.get η).block.ctors sSort c).ordinary f).level{ls})
      | .inr r =>
        (∀ (j : Fin (ι.ctors sSort c).nfields),
          (Metalean.Checker.Value.recFieldBaseType L₁.E η sSort c r).mentions ⟨ι.nparams + j.val, by omega⟩ = true →
          Metalean.Checker.Value.GenericProjOK L₁.E η (Head.here.map L₁.pre.sigs) sSort c hi ls
            ((((L₁.E.get η).block.ctors sSort c).ordinary j).level{ls}) (.inl j)) →
        ∃ u_r : Level ℓ,
          L₁.E[(L₁.E.get η).block.params{ls}.snoc (.ind η sSort ls Subst.id hi.elim)] ⊢
            Metalean.Checker.Value.canonicalProjMotive L₁.E η (Head.here.map L₁.pre.sigs) sSort c hi ls Subst.id (.inr r) :
            .sort u_r) :
    WorldAgreesC W₁ g₁ K₁ L₁ where
  declSound := fun n d occ hd hres => by
    rcases hDeclNew n d occ hd hres with ⟨hd0, hres0⟩ | hnew
    · exact rowReadsAsC_lift_step stepPre hext hnd hlev hdecInj (hL₀.declSound n d occ hd0 hres0)
    · exact hnew
  resolveSafe := hResolveSafe
  resolvesSafeFoot := hResolvesFoot
  spellingsAgree := hSpellings
  knownMatch := hKnown
  nodesAgree := hNodesAgree
  nodesAgreeInv := hNodesAgreeInv
  ctorCoordKind := hCtorKind
  srcLevelsAgree := hSrcLevels
  levelsAgree := hLevels
  reservedBuiltins := hReserved
  nativeSound := hNative
  propProjMotiveOK := hPropProj

/-- `RowReadsAsC` for a newly admitted `Axiom` (or `Theorem` stored as `.Opaque`) at
`E₁ = E₀.snoc (.axiom ty₀)`, `rc = .const .axiom d.params.length .here`. -/
theorem rowReadsAsC_new_axiom {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {d : DeclInfo} {hnd : d.params.Nodup} {ty₀ : Expr ζ₀ d.params.length 0}
    {hE₁ : EnvWF (E₀.snoc (.axiom ty₀))} {pre₁ : punitEnv.as ⟶ (E₀.snoc (.axiom ty₀)).as}
    {B₁ : BindingTable (E₀.snoc (.axiom ty₀)) pre₁}
    {nodes₁ : Nat → Option expr_ast.Node} {srcLevels₁ : Nat → Option level_ast.Univ}
    {ps₁ : List U32} {hnodup₁ : ps₁.Nodup} {u₁ p₁ : Bool}
    {occ : Occurrence} {u : Level d.params.length}
    (hKind : d.kind = .Axiom ∨ d.kind = .Opaque)
    (hco : B₁.coord occ = some (.const .axiom d.params.length .here))
    (htyD : ExprDenotes (E₀.snoc (.axiom ty₀)) .all B₁ nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) d.ty
      (ty₀.map (.step .refl)))
    (htyP : ExprProjTeleOK (E₀.snoc (.axiom ty₀)) B₁ nodes₁ d.ty (ty₀.map (.step .refl)))
    (htyTy : (E₀.snoc (.axiom ty₀))[.nil] ⊢ ty₀.map (.step .refl) : .sort u) :
    RowReadsAsC (LogicalWorld.mk (ζ₀.snoc (.const .axiom d.params.length))
      (E₀.snoc (.axiom ty₀)) hE₁ pre₁ B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁) d occ := by
  refine ⟨.const .axiom d.params.length .here, hnd, ty₀.map (.step .refl), u,
    hco, htyD, htyP, htyTy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    dsimp only
    let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
    refine ⟨.const .here lsFun, ?_, ?_⟩
    · simp [denoteCoord, Leap.EndStatement.listToFinFun, hlen, lsFun]
    · have hinst := Defeq.instLevel lsFun htyTy
      simpa [Entry.constType, Entry.map, Env.get, Expr.wkClosed] using
        (Defeq.constDF (E := E₀.snoc (.axiom ty₀)) (Γ := .nil) (η := .here)
          (ls := lsFun) (l := u{lsFun})
          (by simpa [Entry.constType, Entry.map, Env.get, Expr.wkClosed] using hinst))
  · intro _ _ hk; rcases hKind with h | h <;> rw [h] at hk <;> cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; rcases hKind with h | h <;> rw [h] at hk <;> cases hk
  · intro _ _ _ hk; rcases hKind with h | h <;> rw [h] at hk <;> cases hk
  · intro _ _ _ _ _ _ _ hk; rcases hKind with h | h <;> rw [h] at hk <;> cases hk
  · intro _ hk; rcases hKind with h | h <;> rw [h] at hk <;> cases hk

/-- `RowReadsAsC` for a newly admitted `Opaque` declaration at
`E₁ = E₀.snoc (.opaque ty₀)`, `rc = .const .opaque d.params.length .here`. -/
theorem rowReadsAsC_new_opaque {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {d : DeclInfo} {hnd : d.params.Nodup} {ty₀ : Expr ζ₀ d.params.length 0}
    {hE₁ : EnvWF (E₀.snoc (.opaque ty₀))} {pre₁ : punitEnv.as ⟶ (E₀.snoc (.opaque ty₀)).as}
    {B₁ : BindingTable (E₀.snoc (.opaque ty₀)) pre₁}
    {nodes₁ : Nat → Option expr_ast.Node} {srcLevels₁ : Nat → Option level_ast.Univ}
    {ps₁ : List U32} {hnodup₁ : ps₁.Nodup} {u₁ p₁ : Bool}
    {occ : Occurrence} {u : Level d.params.length}
    (hKind : d.kind = .Opaque)
    (hco : B₁.coord occ = some (.const .opaque d.params.length .here))
    (htyD : ExprDenotes (E₀.snoc (.opaque ty₀)) .all B₁ nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) d.ty
      (ty₀.map (.step .refl)))
    (htyP : ExprProjTeleOK (E₀.snoc (.opaque ty₀)) B₁ nodes₁ d.ty (ty₀.map (.step .refl)))
    (htyTy : (E₀.snoc (.opaque ty₀))[.nil] ⊢ ty₀.map (.step .refl) : .sort u) :
    RowReadsAsC (LogicalWorld.mk (ζ₀.snoc (.const .opaque d.params.length))
      (E₀.snoc (.opaque ty₀)) hE₁ pre₁ B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁) d occ := by
  refine ⟨.const .opaque d.params.length .here, hnd, ty₀.map (.step .refl), u,
    hco, htyD, htyP, htyTy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    dsimp only
    let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
    refine ⟨.const .here lsFun, ?_, ?_⟩
    · simp [denoteCoord, Leap.EndStatement.listToFinFun, hlen, lsFun]
    · have hinst := Defeq.instLevel lsFun htyTy
      simpa [Entry.constType, Entry.map, Env.get, Expr.wkClosed] using
        (Defeq.constDF (E := E₀.snoc (.opaque ty₀)) (Γ := .nil) (η := .here)
          (ls := lsFun) (l := u{lsFun})
          (by simpa [Entry.constType, Entry.map, Env.get, Expr.wkClosed] using hinst))
  · intro _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ hk; rw [hKind] at hk; cases hk

/-- `RowReadsAsC` for a newly admitted safe `Definition` at
`E₁ = E₀.snoc (.def ty₀ v₀)`, `rc = .const .def d.params.length .here`, discharging both
constant typing (`Defeq.constDF`) and δ-unfolding (`Defeq.delta`). -/
theorem rowReadsAsC_new_def {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {d : DeclInfo} {hnd : d.params.Nodup}
    {val : U32} {hints}
    {ty₀ v₀ : Expr ζ₀ d.params.length 0}
    {hE₁ : EnvWF (E₀.snoc (.def ty₀ v₀))} {pre₁ : punitEnv.as ⟶ (E₀.snoc (.def ty₀ v₀)).as}
    {B₁ : BindingTable (E₀.snoc (.def ty₀ v₀)) pre₁}
    {nodes₁ : Nat → Option expr_ast.Node} {srcLevels₁ : Nat → Option level_ast.Univ}
    {ps₁ : List U32} {hnodup₁ : ps₁.Nodup} {u₁ p₁ : Bool}
    {occ : Occurrence} {u : Level d.params.length}
    (hKind : d.kind = .Definition val hints)
    (hco : B₁.coord occ = some (.const .def d.params.length .here))
    (htyD : ExprDenotes (E₀.snoc (.def ty₀ v₀)) .all B₁ nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) d.ty
      (ty₀.map (.step .refl)))
    (htyP : ExprProjTeleOK (E₀.snoc (.def ty₀ v₀)) B₁ nodes₁ d.ty (ty₀.map (.step .refl)))
    (htyTy : (E₀.snoc (.def ty₀ v₀))[.nil] ⊢ ty₀.map (.step .refl) : .sort u)
    (hvD : ExprDenotes (E₀.snoc (.def ty₀ v₀)) .all B₁ nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) val
      (v₀.map (.step .refl)))
    (hvP : ExprProjTeleOK (E₀.snoc (.def ty₀ v₀)) B₁ nodes₁ val (v₀.map (.step .refl)))
    (hvTy : (E₀.snoc (.def ty₀ v₀))[.nil] ⊢ v₀.map (.step .refl) : ty₀.map (.step .refl)) :
    RowReadsAsC (LogicalWorld.mk (ζ₀.snoc (.const .def d.params.length))
      (E₀.snoc (.def ty₀ v₀)) hE₁ pre₁ B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁) d occ := by
  refine ⟨.const .def d.params.length .here, hnd, ty₀.map (.step .refl), u,
    hco, htyD, htyP, htyTy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    dsimp only
    let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
    refine ⟨.const .here lsFun, ?_, ?_⟩
    · simp [denoteCoord, Leap.EndStatement.listToFinFun, hlen, lsFun]
    · have hinst := Defeq.instLevel lsFun htyTy
      simpa [Entry.constType, Entry.map, Env.get, Expr.wkClosed] using
        (Defeq.constDF (E := E₀.snoc (.def ty₀ v₀)) (Γ := .nil) (η := .here)
          (ls := lsFun) (l := u{lsFun})
          (by simpa [Entry.constType, Entry.map, Env.get, Expr.wkClosed] using hinst))
  · intro val' hints' hk _
    rw [hKind] at hk; cases hk
    refine ⟨v₀.map (.step .refl), hvD, hvP, hvTy, ?_⟩
    intro ℓ ls hlen t
    dsimp only
    let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
    intro hdt
    simp only [denoteCoord, Leap.EndStatement.listToFinFun, hlen, ↓reduceDIte,
      Option.map_some, Option.some.injEq] at hdt
    subst hdt
    have hinstTy := Defeq.instLevel lsFun htyTy
    have hinstV := Defeq.instLevel lsFun hvTy
    simpa [Entry.constType, Entry.defValue, Entry.map, Env.get, Expr.wkClosed] using
      (Defeq.delta (E := E₀.snoc (.def ty₀ v₀)) (Γ := .nil) (η := .here)
        (ls := lsFun) (u := u{lsFun})
        (by simpa [Entry.constType, Entry.map, Env.get, Expr.wkClosed] using hinstTy)
        (by simpa [Entry.constType, Entry.defValue, Entry.map, Env.get, Expr.wkClosed] using hinstV))
  · intro _ _ _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ hk; rw [hKind] at hk; cases hk

/-- `RowReadsAsC` for any newly admitted quotient primitive (`Quot`, `Quot.mk`, `Quot.lift`,
`Quot.ind`) at head `η : Head L₁.ζ .quot`, using `quotHeadSpec_wf` + `HeadSpec.term_hasType`. -/
theorem rowReadsAsC_new_quot {L₁ : LogicalWorld} {d : DeclInfo} {hnd : d.params.Nodup}
    {occ : Occurrence} {q : String} {η : Head L₁.ζ .quot} {rc : RoleCoord (ζ := L₁.ζ)}
    {ty₀ : Expr L₁.ζ d.params.length 0} {u : Level d.params.length}
    (hKind : d.kind = .Quot q)
    (hco : L₁.B.coord occ = some rc)
    (hqRole : (q = "type" → rc = .quotTy η) ∧ (q = "ctor" → rc = .quotMk η) ∧
      (q = "lift" → rc = .quotLift η) ∧ (q = "ind" → rc = .quotInd η))
    (hrcKind : ∃ qk : KQuotKind,
      (rc = .quotTy η ∧ qk = .type) ∨ (rc = .quotMk η ∧ qk = .mk) ∨
      (rc = .quotLift η ∧ qk = .lift) ∨ (rc = .quotInd η ∧ qk = .ind))
    (htyD : ExprDenotes L₁.E .all L₁.B L₁.nodes L₁.srcLevels d.params hnd .nil (fun _ => none) d.ty ty₀)
    (htyP : ExprProjTeleOK L₁.E L₁.B L₁.nodes d.ty ty₀)
    (htyTy : L₁.E[.nil] ⊢ ty₀ : .sort u)
    (hHeadTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = d.params.length) (qk : KQuotKind),
      ((rc = .quotTy η ∧ qk = .type) ∨ (rc = .quotMk η ∧ qk = .mk) ∨
       (rc = .quotLift η ∧ qk = .lift) ∨ (rc = .quotInd η ∧ qk = .ind)) →
      ∃ H : HeadSpec L₁.ζ ℓ,
        quotHeadSpec L₁.E η qk ls = some H ∧
        (L₁.E[.nil] ⊢ H.type ≡ ty₀{fun i : Param d.params.length => ls[i.val]'(by have := i.isLt; omega)} typ)) :
    RowReadsAsC L₁ d occ := by
  refine ⟨rc, hnd, ty₀, u, hco, htyD, htyP, htyTy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    dsimp only
    obtain ⟨qk, hqk⟩ := hrcKind
    obtain ⟨H, hH, hEq⟩ := hHeadTy ls hlen qk hqk
    have ⟨hTele, hBody⟩ := quotHeadSpec_wf L₁.hE hH
    have hTm : L₁.E[.nil] ⊢ H.term : H.type := by
      simpa [Expr.wkClosed] using H.term_hasType (Γ := .nil) hTele hBody
    refine ⟨H.term, ?_, TypeEq.conv hEq hTm⟩
    rcases hqk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [denoteCoord, hH]
  · intro _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro q' hk; rw [hKind] at hk; cases hk; exact ⟨η, hqRole⟩

/-- `RowReadsAsC` for a newly admitted primary inductive type former in `E₁ = E₀.snoc (.inductive I)`,
discharging coordinate typing directly from `admitted_ind_hasType`. -/
theorem rowReadsAsC_new_inductive {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {hE₁ : EnvWF (E₀.snoc (.inductive I))}
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as}
    {B₁ : BindingTable (E₀.snoc (.inductive I)) pre₁}
    {nodes₁ : Nat → Option expr_ast.Node} {srcLevels₁ : Nat → Option level_ast.Univ}
    {ps₁ : List U32} {hnodup₁ : ps₁.Nodup} {u₁ p₁ : Bool}
    {d : DeclInfo} {hnd : d.params.Nodup} {occ : Occurrence}
    {sSort : Fin ι.nsorts}
    {np ni : Usize} {ctors : alloc.vec.Vec U32} {rec refl : Bool} {nst : Usize}
    {all : alloc.vec.Vec U32} {res idx : U32}
    {ty₀ : Expr (ζ₀.snoc (.inductive ι)) d.params.length 0} {u : Level d.params.length}
    (hKind : d.kind = .Inductive np ni ctors rec refl nst all res idx)
    (hco : B₁.coord occ = some (.ind .here sSort))
    (hdec : ∃ dec : IndBlockDecor (E₀.snoc (.inductive I)) .here,
      B₁.indDecor .here = some dec ∧
      (∀ c : Fin (ι.nctors sSort),
        (dec.ctorPerm (.inl sSort) c).TeleMatch
          (((((E₀.snoc (.inductive I)).get .here).block.ctors sSort c).fieldTele
            ((E₀.snoc (.inductive I)).get .here).block .here Level.param .var).castEnd (Nat.add_assoc ..))
          (dec.srcFields (.inl sSort) c)))
    (hArity : np.val = ι.nparams ∧ ni.val = ι.nindices sSort ∧ all.val.length = ι.nsorts)
    (hCtors : ∃ hct : ctors.val.length = ι.nctors sSort,
      ∀ (j : Nat) (hj : j < ctors.val.length),
        ∃ occC, B₁.resolve (ctors.val[j]'hj) = some occC ∧
          B₁.coord occC = some (.ctor .here sSort ⟨j, hct ▸ hj⟩))
    (hNoRec : rec = false →
      ι.nnested = 0 ∧ ∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')), (ι.ctors s' c).nrecFields = 0)
    (hNonProp : ((E₀.snoc (.inductive I)).get .here).block.level ≠ .zero →
      (∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) (f : Fin (ι.ctors s' c).nfields),
        ((((E₀.snoc (.inductive I)).get .here).block.ctors s' c).ordinary f).level ≤
          ((E₀.snoc (.inductive I)).get .here).block.level) ∧
      (∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) (r : Fin (ι.ctors s' c).nrecFields),
        ∃ u_r : Level ι.nlevels,
          ((E₀.snoc (.inductive I))[((E₀.snoc (.inductive I)).get .here).block.params ++
            (((E₀.snoc (.inductive I)).get .here).block.ctors s' c).ordinaryTele] ⊢
              Metalean.Checker.Value.recFieldBaseType (E₀.snoc (.inductive I)) .here s' c r : .sort u_r) ∧
          u_r ≤ ((E₀.snoc (.inductive I)).get .here).block.level))
    (hResLvl : ∃ (u_res : Lvl) (hEq : ι.nlevels = d.params.length),
      RawUnivEval srcLevels₁ res u_res ∧
      LvlDenotes d.params u_res (hEq ▸ ((E₀.snoc (.inductive I)).get .here).block.level))
    (htyD : ExprDenotes (E₀.snoc (.inductive I)) .all B₁ nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) d.ty ty₀)
    (htyP : ExprProjTeleOK (E₀.snoc (.inductive I)) B₁ nodes₁ d.ty ty₀)
    (htyTy : (E₀.snoc (.inductive I))[.nil] ⊢ ty₀ : .sort u)
    (hTypeEq : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = d.params.length),
      let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
      ∃ hnl : ls.length = ι.nlevels,
        (E₀.snoc (.inductive I))[.nil] ⊢
          (indHeadSpec (E₀.snoc (.inductive I)) .here sSort (fun i => ls[i.val]'(by have := i.isLt; omega))).type ≡
          ty₀{lsFun} typ) :
    RowReadsAsC (LogicalWorld.mk (ζ₀.snoc (.inductive ι))
      (E₀.snoc (.inductive I)) hE₁ pre₁ B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁) d occ := by
  obtain ⟨dec, hdecSome, htm⟩ := hdec
  refine ⟨.ind .here sSort, hnd, ty₀, u, hco, htyD, htyP, htyTy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    dsimp only
    obtain ⟨hnl, hteq⟩ := hTypeEq ls hlen
    have hty := admitted_ind_hasType hE₁ (Γ := .nil) sSort (fun i => ls[i.val]'(by have := i.isLt; omega))
    simp only [Expr.wkClosed] at hty
    refine ⟨(indHeadSpec (E₀.snoc (.inductive I)) .here sSort (fun i => ls[i.val]'(by have := i.isLt; omega))).term, ?_,
      TypeEq.conv hteq hty⟩
    simp [denoteCoord, Leap.EndStatement.listToFinFun, hnl]
  · intro _ _ hk; rw [hKind] at hk; cases hk
  · intro np' ni' ctors' rec' refl' nst' all' res' idx' hk
    rw [hKind] at hk; cases hk
    exact ⟨ι, .here, sSort, dec, rfl, hdecSome, hArity.1, hArity.2.1, hArity.2.2,
      hCtors, hNoRec, htm, hNonProp, hResLvl⟩
  · intro _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ hk; rw [hKind] at hk; cases hk

/-- `RowReadsAsC` for a newly admitted primary constructor in `E₁ = E₀.snoc (.inductive I)`,
discharging coordinate typing directly from `admitted_ctor_hasType`. -/
theorem rowReadsAsC_new_constructor {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {hE₁ : EnvWF (E₀.snoc (.inductive I))}
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as}
    {B₁ : BindingTable (E₀.snoc (.inductive I)) pre₁}
    {nodes₁ : Nat → Option expr_ast.Node} {srcLevels₁ : Nat → Option level_ast.Univ}
    {ps₁ : List U32} {hnodup₁ : ps₁.Nodup} {u₁ p₁ : Bool}
    {d : DeclInfo} {hnd : d.params.Nodup} {occ occInd : Occurrence}
    {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)}
    {ind : U32} {np nf : Usize}
    {ty₀ : Expr (ζ₀.snoc (.inductive ι)) d.params.length 0} {u : Level d.params.length}
    (hKind : d.kind = .Constructor ind np nf)
    (hco : B₁.coord occ = some (.ctor .here sSort c))
    (hIndRes : B₁.resolve ind = some occInd)
    (hIndCo : B₁.coord occInd = some (.ind .here sSort))
    (hArity : np.val = ι.nparams ∧ nf.val = ι.allCtorArity (.inl sSort) c)
    (hDec : ∃ dec : IndBlockDecor (E₀.snoc (.inductive I)) .here,
      B₁.indDecor .here = some dec ∧
      (∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = d.params.length),
        let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
        ∃ hnl : ls.length = ι.nlevels,
          let lsI : Fin ι.nlevels → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
          ((E₀.snoc (.inductive I))[((E₀.snoc (.inductive I)).get .here).block.params{lsI} ++
            (dec.srcFields (.inl sSort) c){lsI}] ⊢ ok) ∧
          (dec.ctorPerm (.inl sSort) c).TeleMatch
            (((((E₀.snoc (.inductive I)).get .here).block.ctors sSort c).fieldTele
              ((E₀.snoc (.inductive I)).get .here).block .here lsI .var).castEnd (Nat.add_assoc ..))
            ((dec.srcFields (.inl sSort) c){lsI}) ∧
          ((E₀.snoc (.inductive I))[.nil] ⊢
            (ctorHeadSpec (E₀.snoc (.inductive I)) .here sSort c lsI
              (dec.ctorPerm (.inl sSort) c) ((dec.srcFields (.inl sSort) c){lsI})).type ≡
            ty₀{lsFun} typ)))
    (hPropCtor : ((E₀.snoc (.inductive I)).get .here).block.level = .zero →
      (∀ c' : Fin (ι.nctors sSort), c' = c) →
      (hi : IsEmpty (Fin (ι.nindices sSort))) →
      ∀ dec, B₁.indDecor .here = some dec →
        ∃ (hEq : ι.nlevels = d.params.length),
          let ret : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + ι.allCtorArity (.inl sSort) c) :=
            .ind .here sSort Level.param (fun p => .var ⟨p.val, by omega⟩) hi.elim
          ty₀ = hEq ▸ (((E₀.snoc (.inductive I)).get .here).block.params ++ dec.srcFields (.inl sSort) c).pi ret ∧
          ∀ (f : Nat) (_ : f < ι.allCtorArity (.inl sSort) c) (b : U32),
            PiBodyAt nodes₁ d.ty (ι.nparams + f) b →
            SrcFieldUsed dec sSort c f →
            ¬ NodesAvoids nodes₁ b 0)
    (htyD : ExprDenotes (E₀.snoc (.inductive I)) .all B₁ nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) d.ty ty₀)
    (htyP : ExprProjTeleOK (E₀.snoc (.inductive I)) B₁ nodes₁ d.ty ty₀)
    (htyTy : (E₀.snoc (.inductive I))[.nil] ⊢ ty₀ : .sort u) :
    RowReadsAsC (LogicalWorld.mk (ζ₀.snoc (.inductive ι))
      (E₀.snoc (.inductive I)) hE₁ pre₁ B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁) d occ := by
  obtain ⟨dec, hdecSome, hDecTy⟩ := hDec
  refine ⟨.ctor .here sSort c, hnd, ty₀, u, hco, htyD, htyP, htyTy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    dsimp only
    obtain ⟨hnl, hfieldsOK, hmatch, hteq⟩ := hDecTy ls hlen
    let lsI : Fin ι.nlevels → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
    have hty := admitted_ctor_hasType hE₁ (Γ := .nil) sSort c lsI
      (dec.ctorPerm (.inl sSort) c) ((dec.srcFields (.inl sSort) c){lsI})
      hfieldsOK hmatch
    simp only [Expr.wkClosed] at hty
    refine ⟨(ctorHeadSpec (E₀.snoc (.inductive I)) .here sSort c lsI
      (dec.ctorPerm (.inl sSort) c) ((dec.srcFields (.inl sSort) c){lsI})).term,
      ?_, TypeEq.conv hteq hty⟩
    simp [denoteCoord, hdecSome, Leap.EndStatement.listToFinFun, hnl, lsI]
  · intro _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro ind' np' nf' hk
    rw [hKind] at hk; cases hk
    exact ⟨ι, .here, sSort, c, occInd, rfl, hIndRes, hIndCo, hArity.1, hArity.2, hPropCtor⟩
  · intro _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ hk; rw [hKind] at hk; cases hk

/-- `RowReadsAsC` for a newly admitted recursor (primary or auxiliary sort `sSort`) in
`E₁ = E₀.snoc (.inductive I)`. -/
theorem rowReadsAsC_new_recursor {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {hE₁ : EnvWF (E₀.snoc (.inductive I))}
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as}
    {B₁ : BindingTable (E₀.snoc (.inductive I)) pre₁}
    {nodes₁ : Nat → Option expr_ast.Node} {srcLevels₁ : Nat → Option level_ast.Univ}
    {ps₁ : List U32} {hnodup₁ : ps₁.Nodup} {u₁ p₁ : Bool}
    {d : DeclInfo} {hnd : d.params.Nodup} {occ occInd : Occurrence}
    {sSort : ι.SortIdx} {dec : IndBlockDecor (E₀.snoc (.inductive I)) .here}
    {np ni nm nmin : Usize} {rules : alloc.vec.Vec env.Rule} {k : Bool} {ind : U32}
    {ty₀ : Expr (ζ₀.snoc (.inductive ι)) d.params.length 0} {u : Level d.params.length}
    (hKind : d.kind = .Recursor np ni nm nmin rules k ind)
    (hpsLen : d.params.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1))
    (hco : B₁.coord occ = some (.recr .here sSort))
    (hdecSome : B₁.indDecor .here = some dec)
    (hIndRes : B₁.resolve ind = some occInd)
    (hIndCo : match sSort with
      | .inl s => B₁.coord occInd = some (.ind .here s)
      | .inr a =>
        let aux := ((E₀.snoc (.inductive I)).get .here).block.auxSorts a
        B₁.coord occInd = some (.ind aux.head aux.sort))
    (hArity : np.val = ι.nparams ∧ ni.val = ι.allNindices sSort ∧
      nm.val = ι.nsorts + ι.nnested ∧ nmin.val = Fin.sum ι.nctors + Fin.sum ι.auxNctors)
    (hkProp : k = true →
      (∀ ν, ((E₀.snoc (.inductive I)).get .here).block.level.eval ν = 0) ∧
      ι.nsorts = 1 ∧ ι.nnested = 0 ∧
      ∃ (h0 : 0 < ι.nsorts), ι.nctors ⟨0, h0⟩ = 1 ∧
        ∃ (hc0 : 0 < ι.nctors ⟨0, h0⟩), ι.allCtorArity (.inl ⟨0, h0⟩) ⟨0, hc0⟩ = 0)
    (hRules :
      let E₁ := E₀.snoc (.inductive I)
      let ls : Fin ι.nlevels → Level d.params.length := fun j =>
        if hop : dec.onlyProp then .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
        else .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩
      let l : Level d.params.length :=
        if hop : dec.onlyProp then .zero else .param ⟨0, by simp [hop] at hpsLen; omega⟩
      ∀ r ∈ rules.val,
        ∃ (c : Fin (ι.allNctors sSort)) (occC : Occurrence)
          (rhs₀ : Expr (ζ₀.snoc (.inductive ι)) d.params.length 0),
          r.nfields.val = ι.allCtorArity sSort c ∧
          B₁.resolve r.ctor = some occC ∧
          (match sSort, c with
           | .inl s, c => B₁.coord occC = some (.ctor .here s c)
           | .inr a, c =>
             let aux := (E₁.get .here).block.auxSorts a
             let c_aux := c.cast aux.nctors_eq.symm
             B₁.coord occC = some (.ctor aux.head aux.sort c_aux) ∧
             ∀ dec_aux, B₁.indDecor aux.head = some dec_aux →
               (∀ (j : Fin (ι.allCtorArity (.inr a) c)),
                 ((dec.ctorPerm (.inr a) c).toMeta j).val =
                   ((dec_aux.ctorPerm (.inl aux.sort) c_aux).toMeta ⟨j.val, by
                     have hj := j.isLt; have h := aux.ctorArity_eq c
                     dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at hj h ⊢
                     omega⟩).val) ∧
               (dec.srcFields (.inr a) c =
                 (Metalean.Ctx.substN ((E₁.get .here).block.auxParams .here a Level.param .var)
                   (aux.containerSig.allCtorArity (.inl aux.sort) c_aux)
                   ((dec_aux.srcFields (.inl aux.sort) c_aux){(E₁.get .here).block.auxLevels a Level.param})).castEnd
                   (by
                     have h := aux.ctorArity_eq c
                     dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at h ⊢
                     omega))) ∧
          ExprDenotes E₁ .all B₁ nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) r.rhs rhs₀ ∧
          ExprProjTeleOK E₁ B₁ nodes₁ r.rhs rhs₀ ∧
          (E₁[.nil] ⊢ rhs₀ : Leap.EndStatement.publicRuleRedexPiType E₁ .here ls l dec sSort c) ∧
          (E₁[Leap.EndStatement.publicRuleRedexCtx E₁ .here ls l dec sSort c] ⊢
            rhs₀.wkClosed.apps (fun v => .var v) ≡
              Leap.EndStatement.publicRuleSaturatedRedex E₁ .here ls l dec sSort c :
            Leap.EndStatement.publicRuleRedexRet E₁ .here ls dec sSort c))
    (htyD : ExprDenotes (E₀.snoc (.inductive I)) .all B₁ nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) d.ty ty₀)
    (htyP : ExprProjTeleOK (E₀.snoc (.inductive I)) B₁ nodes₁ d.ty ty₀)
    (htyTy : (E₀.snoc (.inductive I))[.nil] ⊢ ty₀ : .sort u)
    (hRecTermTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = d.params.length),
      let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
      ∃ t : Expr (ζ₀.snoc (.inductive ι)) ℓ 0,
        denoteCoord (E₀.snoc (.inductive I)) B₁ (.recr .here sSort) ls = some t ∧
        ((E₀.snoc (.inductive I))[.nil] ⊢ t : ty₀{lsFun})) :
    RowReadsAsC (LogicalWorld.mk (ζ₀.snoc (.inductive ι))
      (E₀.snoc (.inductive I)) hE₁ pre₁ B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁) d occ := by
  refine ⟨.recr .here sSort, hnd, ty₀, u, hco, htyD, htyP, htyTy, hRecTermTy, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ hk; rw [hKind] at hk; cases hk
  · intro np' ni' nm' nmin' rules' k' ind' hk
    rw [hKind] at hk; cases hk
    refine ⟨ι, .here, sSort, dec, occInd, hpsLen, rfl, hdecSome, hIndRes, ?_,
      hArity.1, hArity.2.1, hArity.2.2.1, hArity.2.2.2, hkProp, ?_⟩
    · cases sSort <;> exact hIndCo
    · cases sSort <;> exact hRules
  · intro _ hk; rw [hKind] at hk; cases hk

#print axioms teleSteps_to_teleWF
#print axioms formerCert_to_teleWF
#print axioms exprDenotes_bindRaw_closed
#print axioms levelOK_of_fieldCert
#print axioms teleWF_ctxEquiv_transport
#print axioms paramCert_to_typeEq
#print axioms ctxEquiv_of_pointwise_typeEq
#print axioms denoteCoord_map_env
#print axioms exprDenotes_map_env
#print axioms exprProjTeleOK_map_env
#print axioms rowReadsAsC_lift_step
#print axioms reservedBuiltins_lift_step
#print axioms nativeSound_lift_step
#print axioms worldAgrees_extend_step
#print axioms rowReadsAsC_new_axiom
#print axioms rowReadsAsC_new_opaque
#print axioms rowReadsAsC_new_def
#print axioms rowReadsAsC_new_quot
#print axioms rowReadsAsC_new_inductive
#print axioms rowReadsAsC_new_constructor
#print axioms rowReadsAsC_new_recursor

end Layered.Check
