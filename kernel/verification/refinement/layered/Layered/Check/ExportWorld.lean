import Layered.Check.ExportAdmission
import Layered.Check.DropRecs

/-!
# The World after Supplied Recursors

A block with supplied recursors ends with the rows of the same block with generated recursors, except that
every supplied recursor replaces the generated one of its name and the omitted recursors are gone. The
logical world of the generated block, with the omitted names dropped from its binding table, agrees with
the world the block leaves.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- Rows that agree at a name before a `foldl` of updates agree there after it. -/
theorem foldl_update_at_congr (ds : List env.Decl) {r r' : U32 → Option env.Decl} {n : U32} (h : r n = r' n) :
    ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r n =
      ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r' n := by
  induction ds generalizing r r' with
  | nil => exact h
  | cons x xs ih =>
    refine ih ?_
    by_cases hx : n = x.name
    · subst hx
      simp
    · simp only [Function.update_of_ne hx]
      exact h

/-- A `foldl` of updates with distinct names holds each written row at its name. -/
theorem foldl_update_nodup_get {r : U32 → Option env.Decl} :
    ∀ (ds : List env.Decl), (ds.map (·.name)).Nodup → ∀ d ∈ ds,
      ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r d.name =
        some d := by
  intro ds hnd d hd
  induction ds generalizing r with
  | nil => cases hd
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hd with rfl | hd
    · rw [List.foldl_cons, foldl_update_eq_of_forall_ne (·.name) (fun x => x) xs _ d.name
        (fun y hy he => hnd.1 (he ▸ List.mem_map_of_mem hy))]
      simp
    · exact ih hnd.2 hd

/-- The rows a block with supplied recursors ends with, against those of the same block with generated
recursors, name by name: an omitted name has no row, a supplied name has the supplied row where the generated
block has the generated recursor of its name, and every other name has the same row. -/
theorem export_rows_cases {R4 : U32 → Option env.Decl} {dsSup dsMeta decls : List env.Decl}
    {recs : List inductive.Rec} {omitted : List U32}
    (hSup : List.Forall₂ (SuppliedRow decls) recs dsSup) (hsupNodup : (recs.map (·.d.name)).Nodup)
    (hmeta : ∀ dm ∈ dsMeta, dm.name ∉ omitted ∧ ∀ a ∈ recs, dm.name ≠ a.d.name)
    (hR4 : ∀ g ∈ decls, R4 g.name = some g) (n : U32) :
    (n ∈ omitted ∧
      dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (fun n => if n ∈ omitted then none else
          dsSup.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R4 n) n
        = none) ∨
    (n ∉ omitted ∧
      ((∃ a ∈ recs, ∃ g ∈ decls, ∃ d, SuppliedRow decls a d ∧ g.name = a.d.name ∧ n = a.d.name ∧
          dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R4 n
            = some g ∧
          dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            (fun n => if n ∈ omitted then none else
              dsSup.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                R4 n) n = some d) ∨
       ((∀ a ∈ recs, a.d.name ≠ n) ∧
          dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            (fun n => if n ∈ omitted then none else
              dsSup.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                R4 n) n =
          dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R4 n))) := by
  have key : ∀ {l₁ : List inductive.Rec} {l₂ : List env.Decl}, List.Forall₂ (SuppliedRow decls) l₁ l₂ →
      l₂.map (·.name) = l₁.map (·.d.name) := by
    intro l₁ l₂ h
    induction h with
    | nil => rfl
    | cons hab _ ih =>
      obtain ⟨g, -, -, rfl⟩ := hab
      simp only [List.map_cons]
      exact congrArg _ ih
  have hsupNames : dsSup.map (·.name) = recs.map (·.d.name) := key hSup
  by_cases hom : n ∈ omitted
  · refine .inl ⟨hom, ?_⟩
    rw [foldl_update_eq_of_forall_ne (·.name) (fun x => x) dsMeta _ n
      (fun dm hdm he => (hmeta dm hdm).1 (he ▸ hom))]
    simp [hom]
  refine .inr ⟨hom, ?_⟩
  by_cases hsup : ∃ a ∈ recs, a.d.name = n
  · obtain ⟨a, ha, rfl⟩ := hsup
    obtain ⟨d, hd, hrow⟩ := forall₂_left_exists hSup a ha
    obtain ⟨g, hg, hgn, hde⟩ := hrow
    have hnm : ∀ dm ∈ dsMeta, dm.name ≠ a.d.name := fun dm hdm => (hmeta dm hdm).2 a ha
    refine .inl ⟨a, ha, g, hg, d, ⟨g, hg, hgn, hde⟩, hgn, rfl, ?_, ?_⟩
    · rw [foldl_update_eq_of_forall_ne (·.name) (fun x => x) dsMeta _ _ hnm, ← hgn]
      exact hR4 g hg
    · rw [foldl_update_eq_of_forall_ne (·.name) (fun x => x) dsMeta _ _ hnm]
      simp only [hom, ↓reduceIte]
      have hdn : d.name = a.d.name := by rw [hde]
      rw [← hdn]
      exact foldl_update_nodup_get dsSup (by rw [hsupNames]; exact hsupNodup) d hd
  · simp only [not_exists, not_and] at hsup
    refine .inr ⟨fun a ha => hsup a ha, foldl_update_at_congr dsMeta ?_⟩
    simp only [hom, ↓reduceIte]
    refine foldl_update_eq_of_forall_ne (·.name) (fun x => x) dsSup _ n (fun d hd he => ?_)
    have hm : d.name ∈ recs.map (·.d.name) := hsupNames ▸ List.mem_map_of_mem hd
    obtain ⟨a, ha, han⟩ := List.mem_map.mp hm
    exact hsup a ha (han.trans he)

#print axioms export_rows_cases
#print axioms foldl_update_nodup_get

end Layered.Check
