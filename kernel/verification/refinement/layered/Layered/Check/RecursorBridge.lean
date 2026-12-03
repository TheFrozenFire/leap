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

end Layered.Check
