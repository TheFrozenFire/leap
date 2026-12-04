import Layered.Check.CtorRecFields
import Layered.Check.SuppliedRecs

/-!
# Recursor Rows Read After Admission

A block's recursor rows are generated after its formers and constructors, over the recursor's universe
parameters: the block's parameters with, unless the block eliminates only into `Prop`, the elimination level
in front. This module reads the generated rows in the world extended by the admitted inductive.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalTele ExprDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell UnivDenotes)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- A reading over the universe parameters `ps` reads over `n :: ps` with every parameter shifted past the new
front one. -/
theorem exprDenotes_levelShift {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {n0 : U32} (hnd : ps.Nodup) (hnd' : (n0 :: ps).Nodup)
    {k m : Nat} {Ξ : LocalTele ζ ps.length k m} {φ : U32 → Option (Var k)} {h : U32} {e : Expr ζ ps.length k}
    {raw : RawTerm} (hd : ExprDenotes E K B nodes levels ps hnd Ξ φ h e) (hr : RawTermDenotes nodes h raw)
    (hok : raw.LevelsOK (fun l => ∃ u, UnivDenotes levels ps hnd l u)) :
    ExprDenotes E K B nodes levels (n0 :: ps) hnd'
      (Ξ.instL (fun j : Param ps.length => Level.param j.succ)) φ h
      (e{fun j : Param ps.length => (Level.param j.succ : Level (n0 :: ps).length)}) := by
  have hshift : ∀ i : Fin ps.length, ∃ j : Fin (n0 :: ps).length, (n0 :: ps)[j] = ps[i] ∧
      (Level.param i.succ : Level (n0 :: ps).length) = Level.param j :=
    fun i => ⟨i.succ, by simp, rfl⟩
  have hup : ∀ l, (∃ u, UnivDenotes levels ps hnd l u) → ∃ u, UnivDenotes levels (n0 :: ps) hnd' l u := by
    rintro l ⟨_, r, hr', rfl⟩
    obtain ⟨r', hr'', _⟩ := rawUnivDenotes_rename (hqs := hnd') hshift hr'
    exact ⟨_, r', hr'', rfl⟩
  refine exprDenotes_rename (hnd₁ := hnd') (fun j => Level.param j.succ) (R := Eq) ?_ hd h raw raw hr hr
    (RawLvlMap.refl_of (fun _ _ => rfl) raw hok) (Layered.Terms.RawTerm.LevelsOK.mono hup raw hok)
  rintro l₁ l₂ u₂ rfl ⟨r, hr', rfl⟩ _
  obtain ⟨r', hr'', he⟩ := rawUnivDenotes_rename (hqs := hnd') hshift hr'
  exact ⟨r', hr'', he.symm⟩

#print axioms exprDenotes_levelShift

/-- Instantiating the outermost loose index after a block of closed arguments extends the block. -/
theorem substBlock_substOne_closed {vs : List RawTerm} {v : RawTerm} (hvs : ∀ x ∈ vs, x.maxBound = 0)
    (hv : v.maxBound = 0) : ∀ (r : RawTerm) (d : Nat),
    (r.substBlock vs (d + 1)).substBlock [v] d = r.substBlock (vs ++ [v]) d
  | .bound i, d => by
    have hcl : ∀ (x : RawTerm) (c a : Nat), x.maxBound = 0 → x.shift c a = x := fun x c a hx =>
      RawTerm.shift_of_maxBound_le (by omega)
    rcases Nat.lt_trichotomy i d with hlt | rfl | hgt
    · simp [RawTerm.substBlock, hlt, Nat.lt_succ_of_lt hlt]
    · simp [RawTerm.substBlock, hcl v 0 i hv]
    · by_cases hr : i - (d + 1) < vs.length
      · have hx := hvs _ (List.getElem_mem (show vs.length - 1 - (i - (d + 1)) < vs.length by omega))
        have hne : ¬ i < d + 1 := by omega
        simp only [RawTerm.substBlock, hne, ↓reduceIte, hr, ↓reduceDIte, hcl _ 0 (d + 1) hx]
        rw [RawTerm.substBlock_of_maxBound_le (by omega)]
        have hr' : i - d < (vs ++ [v]).length := by simp; omega
        simp only [show ¬ i < d by omega, ↓reduceIte, hr', ↓reduceDIte]
        rw [List.getElem_append_left (by simp; omega), hcl _ 0 d (hvs _ (List.getElem_mem _))]
        congr 1
        simp only [List.length_append, List.length_singleton]
        omega
      · simp only [RawTerm.substBlock, show ¬ i < d + 1 by omega, show ¬ i < d by omega, ↓reduceIte, hr,
          ↓reduceDIte, List.length_append, List.length_singleton]
        split_ifs
        all_goals first | omega | congr 1
  | .free _, _ | .sort _, _ | .const _ _, _ | .natLit _, _ | .strLit _, _ => rfl
  | .app f a, d => by
    simp only [RawTerm.substBlock, substBlock_substOne_closed hvs hv f d, substBlock_substOne_closed hvs hv a d]
  | .lam t b, d => by
    simp only [RawTerm.substBlock, substBlock_substOne_closed hvs hv t d, substBlock_substOne_closed hvs hv b (d + 1)]
  | .pi t b, d => by
    simp only [RawTerm.substBlock, substBlock_substOne_closed hvs hv t d, substBlock_substOne_closed hvs hv b (d + 1)]
  | .letE t v' b, d => by
    simp only [RawTerm.substBlock, substBlock_substOne_closed hvs hv t d, substBlock_substOne_closed hvs hv v' d,
      substBlock_substOne_closed hvs hv b (d + 1)]
  | .proj n i s, d => by
    simp only [RawTerm.substBlock, substBlock_substOne_closed hvs hv s d]

theorem substBlock_frees_append (R : RawTerm) (pre : List (U32 × RawTerm)) (q : U32 × RawTerm) (d : Nat) :
    (R.substBlock (pre.map fun q => RawTerm.free q.1) (d + 1)).substBlock [.free q.1] d =
      R.substBlock ((pre ++ [q]).map fun q => RawTerm.free q.1) d := by
  rw [substBlock_substOne_closed (fun x hx => by obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx; rfl) rfl R d]
  simp

/-- On a literal Π chain `R` instantiated at the locals `pre`, a `PiPeel` walk is syntactic: each step's Π node
is the current term, each local's type strips the gadget annotations off the chain's next domain instantiated
at the locals before it, and the walk ends at the chain's tail instantiated at all of them. -/
theorem PiPeel.literal {W : World} {T : LocalTable} {Δ : Ctx} {nodes : Nat → Option expr_ast.Node}
    {gs : Option inductive.Gadgets} {e e' : U32} {qs : List (U32 × RawTerm)}
    (h : PiPeel W T Δ nodes gs e qs e') :
    ∀ (R : RawTerm) (pre : List (U32 × RawTerm)),
      RawTermDenotes nodes e (R.substBlock (pre.map fun q => RawTerm.free q.1) 0) →
      (∀ k < qs.length, ∃ a b, rawPiPeel R k = some (.pi a b)) →
      (∀ (k : Nat) (hk : k < qs.length) (ra rb : RawTerm), rawPiPeel R k = some (.pi ra rb) →
        ∃ g, gs = some g ∧ Unannotates g.unary.val g.binary.val
          (ra.substBlock ((pre ++ qs.take k).map fun q => RawTerm.free q.1) 0) (qs[k]'hk).2) ∧
      ∃ R', rawPiPeel R qs.length = some R' ∧
        RawTermDenotes nodes e' (R'.substBlock ((pre ++ qs).map fun q => RawTerm.free q.1) 0) := by
  induction h with
  | nil =>
    intro R pre he _
    exact ⟨fun _ hk => absurd hk (by simp), R, by simp [rawPiPeel], by simpa using he⟩
  | @cons e w a b e1 e' ra rb q qs hw hc hra hun hrb he1 _ ih =>
    intro R pre he hlit
    obtain ⟨ra0, rb0, hR⟩ := hlit 0 (by simp)
    simp only [rawPiPeel, Option.some.injEq] at hR
    subst hR
    have hpi : RawTermDenotes nodes e (.pi (ra0.substBlock (pre.map fun q => RawTerm.free q.1) 0)
        (rb0.substBlock (pre.map fun q => RawTerm.free q.1) 1)) := by simpa [RawTerm.substBlock] using he
    cases hpi with
    | pi hc' hda hdb =>
      have hwe : w = e := by
        rcases hw with h | ⟨-, n, hn, hnp⟩
        · exact h
        · rw [hc'] at hn; cases hn; exact absurd rfl (hnp _ _)
      subst hwe
      rw [hc'] at hc
      cases hc
      have hraEq := RawTermDenotes.functional hra hda
      have hrbEq := RawTermDenotes.functional hrb hdb
      subst hraEq hrbEq
      have he1' : RawTermDenotes nodes e1 (rb0.substBlock ((pre ++ [q]).map fun q => RawTerm.free q.1) 0) := by
        rw [← substBlock_frees_append]; exact he1
      obtain ⟨hdom, R', hR', hfin⟩ := ih rb0 (pre ++ [q]) he1'
        (fun k hk => by simpa [rawPiPeel] using hlit (k + 1) (by simp; omega))
      refine ⟨fun k hk ra rb hk' => ?_, R', by simpa [rawPiPeel] using hR', by simpa using hfin⟩
      cases k with
      | zero =>
        simp only [rawPiPeel, Option.some.injEq, RawTerm.pi.injEq] at hk'
        obtain ⟨rfl, rfl⟩ := hk'
        simpa using hun
      | succ k =>
        obtain ⟨g, hg, hU⟩ := hdom k (by simp at hk; omega) ra rb (by simpa [rawPiPeel] using hk')
        exact ⟨g, hg, by simpa using hU⟩

#print axioms PiPeel.literal

end Layered.Check
