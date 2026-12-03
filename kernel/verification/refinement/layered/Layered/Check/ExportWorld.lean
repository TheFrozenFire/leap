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

/-- A supplied recursor's row against the generated recursor of its name: they are equally safe, of the
same class, and the supplied row reads, in the binding table without the omitted names, as the generated
row reads. -/
theorem export_supplied_row {L : LogicalWorld} {S : Lean.Name → Prop} {omitted : List U32}
    {decls : List env.Decl} {R4 : U32 → Option env.Decl} {T₀ : verified_arena.Arena expr_ast.Node}
    {t : term.Terms}
    {a : inductive.Rec} {gd d : env.Decl}
    (hLn : L.nodes = arenaCell t.scope.nodes) (hLs : L.srcLevels = arenaCell t.u.levels)
    (hN₀ : ArenaExtends T₀ t.scope.nodes)
    (hS : ∀ sp ∈ litSpellings, ¬ S sp) (hR4 : ∀ g ∈ decls, R4 g.name = some g)
    (hgd : gd ∈ decls) (hd : SuppliedRow decls a d) (hgn : gd.name = a.d.name)
    (hcert : SuppliedRecCert (arenaCell T₀) t decls a) (hrec : a.d.«partial» = false ∧ a.d.params.val.Nodup)
    (hgF : gd.«partial» = false ∧ ∀ np ni nm nmin rules k ind, gd.kind = .Recursor np ni nm nmin rules k ind →
      ind ∉ omitted ∧ ∀ r ∈ rules.val, r.ctor ∉ omitted)
    (havoid : (∀ raw, RawTermDenotes (arenaCell T₀) a.d.ty raw → ∀ c, ConstIn c raw → c ∉ omitted) ∧
      ∀ np ni nm nmin rules k ind, a.d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∀ raw,
        RawTermDenotes (arenaCell T₀) r.rhs raw → ∀ c, ConstIn c raw → c ∉ omitted)
    (hdec : (∃ raw, RawTermDenotes (arenaCell T₀) a.d.ty raw) ∧
      ∀ np ni nm nmin rules k ind, a.d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∃ raw,
        RawTermDenotes (arenaCell T₀) r.rhs raw) :
    ((declInfo d).Safe ↔ (declInfo gd).Safe) ∧ classOf (some (declInfo d)) = classOf (some (declInfo gd)) ∧
      ∀ occ, RowReadsAsC L (declInfo gd) occ → RowReadsAsC (L.drop (· ∈ omitted) S) (declInfo d) occ := by
  obtain ⟨val, hv, hname, hus, hlen, ap, ai, am, an, rules, ak, i3, er, i4, hka, hvk, hrl, hpairs, hty, hrules, hbr⟩ :=
    hcert
  have hvg : val = gd := by
    have h1 := hR4 val hv
    rw [hname, ← hgn, hR4 gd hgd] at h1
    exact (Option.some.inj h1).symm
  subst hvg
  obtain ⟨g', hg', hg'n, rfl⟩ := hd
  have hg'g : g' = val := by
    have h1 := hR4 g' hg'
    rw [hg'n, ← hgn, hR4 val hgd] at h1
    exact (Option.some.inj h1).symm
  subst hg'g
  have hkd : withInduct a.d.kind g'.kind = .Recursor ap ai am an rules ak i4 := by rw [hka, hvk]; rfl
  refine ⟨?_, ?_, fun occ hgR => ?_⟩
  · simp only [declInfo, DeclInfo.Safe, hus, hrec.1, hgF.1]
  · simp only [declInfo, classOf]
    rw [hkd, hvk]
  obtain ⟨hind, hctors⟩ := hgF.2 ap ai am an er ak i4 hvk
  obtain ⟨rcg, hndg, ty₀, u, hco, hden, hpt, htyp, hcoord, hdef, hindC, hctorC, hrecC, hquot⟩ := hgR
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrs⟩ := hrecC ap ai am an er ak i4 hvk
  dsimp only at hrs
  have hgR : RowReadsAsC L (declInfo g') occ :=
    ⟨rcg, hndg, ty₀, u, hco, hden, hpt, htyp, hcoord, hdef, hindC, hctorC, hrecC, hquot⟩
  have hmono : ∀ {e : U32} {raw : RawTerm}, RawTermDenotes (arenaCell T₀) e raw → RawTermDenotes L.nodes e raw :=
    fun hr => by rw [hLn]; exact hr.mono hN₀
  refine rowReadsAsC_supplied_drop (D := (· ∈ omitted)) hS hgR (by simpa [declInfo] using hlen.symm) hrec.2 ?_ ?_
  · obtain ⟨raw, hraw⟩ := hdec.1
    obtain ⟨rawg, hrg, hmap⟩ := hty raw hraw
    refine ⟨raw, rawg, hmono hraw, by rw [hLn]; exact hrg, by rw [hLs]; exact hmap, ?_, havoid.1 raw hraw⟩
    rcases hbr with ⟨heq, htyeq, -⟩ | hpw
    · have hr' : RawTermDenotes L.nodes g'.ty raw := by rw [hLn]; exact htyeq raw hraw
      have hlv := exprDenotes_levelsOK hden hr'
      rw [hLs] at hlv ⊢
      exact RawTerm.LevelsOK.mono (fun l ⟨u, hu⟩ => univDenotes_params_congr heq.symm hu) raw hlv
    · rw [hLs]
      exact (hpw hrec.2).1 raw hraw
  · refine ⟨ap, ai, am, an, rules, er, ak, i4, hkd, hvk, hind, List.forall₂_iff_zip.mpr ⟨hrl, fun {rs rg} hp => ?_⟩⟩
    have hrs_mem : rs ∈ rules.val := (List.of_mem_zip hp).1
    have hrg_mem : rg ∈ er.val := (List.of_mem_zip hp).2
    obtain ⟨hc, hnf⟩ := hpairs (rs, rg) hp
    obtain ⟨raw, hraw⟩ := hdec.2 ap ai am an rules ak i3 hka rs hrs_mem
    obtain ⟨rawg, hrg, hmap⟩ := hrules (rs, rg) hp raw hraw
    refine ⟨hc, hnf, by rw [hc]; exact hctors rg hrg_mem, raw, rawg, hmono hraw, by rw [hLn]; exact hrg,
      by rw [hLs]; exact hmap, ?_, havoid.2 ap ai am an rules ak i3 hka rs hrs_mem raw hraw⟩
    rcases hbr with ⟨heq, -, hreq⟩ | hpw
    · obtain ⟨_, _, _, _, _, _, hdenR, _⟩ := hrs rg hrg_mem
      have hr' : RawTermDenotes L.nodes rg.rhs raw := by rw [hLn]; exact hreq (rs, rg) hp raw hraw
      have hlv := exprDenotes_levelsOK hdenR hr'
      rw [hLs] at hlv ⊢
      exact RawTerm.LevelsOK.mono (fun l ⟨u, hu⟩ => univDenotes_params_congr heq.symm hu) raw hlv
    · rw [hLs]
      exact (hpw hrec.2).2 rs hrs_mem raw hraw

/-- Every name a supplied recursor's row mentions, the generated recursor of its name mentions in the same
place. -/
theorem export_supplied_edges {node : U32 → Option expr_ast.Node} {decls : List env.Decl}
    {R4 : U32 → Option env.Decl} {T₀ : verified_arena.Arena expr_ast.Node} {t : term.Terms}
    {a : inductive.Rec} {gd d : env.Decl}
    (hWn : ∀ e, node e = arenaCell t.scope.nodes e.val) (hN₀ : ArenaExtends T₀ t.scope.nodes)
    (hR4 : ∀ g ∈ decls, R4 g.name = some g) (hgd : gd ∈ decls) (hd : SuppliedRow decls a d)
    (hgn : gd.name = a.d.name) (hcert : SuppliedRecCert (arenaCell T₀) t decls a)
    (hdec : (∃ raw, RawTermDenotes (arenaCell T₀) a.d.ty raw) ∧
      ∀ np ni nm nmin rules k ind, a.d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∃ raw,
        RawTermDenotes (arenaCell T₀) r.rhs raw) :
    (∀ m, CTermNames node d.ty m → CTermNames node gd.ty m) ∧
    ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
      ∃ er : alloc.vec.Vec env.Rule, gd.kind = .Recursor np ni nm nmin er k ind ∧
        ∀ r ∈ rules.val, ∃ r' ∈ er.val, r'.ctor = r.ctor ∧ ∀ m, CTermNames node r.rhs m → CTermNames node r'.rhs m := by
  obtain ⟨val, hv, hname, -, -, ap, ai, am, an, rules, ak, i3, er, i4, hka, hvk, hrl, hpairs, hty, hrules, -⟩ :=
    hcert
  have hvg : val = gd := by
    have h1 := hR4 val hv
    rw [hname, ← hgn, hR4 gd hgd] at h1
    exact (Option.some.inj h1).symm
  subst hvg
  obtain ⟨g', hg', hg'n, rfl⟩ := hd
  have hg'g : g' = val := by
    have h1 := hR4 g' hg'
    rw [hg'n, ← hgn, hR4 val hgd] at h1
    exact (Option.some.inj h1).symm
  subst hg'g
  have hkd : withInduct a.d.kind g'.kind = .Recursor ap ai am an rules ak i4 := by rw [hka, hvk]; rfl
  have xfer : ∀ {e e' : U32} {raw rawg : RawTerm} {R : U32 → U32 → Prop}, RawTermDenotes (arenaCell T₀) e raw →
      RawTermDenotes (arenaCell t.scope.nodes) e' rawg → RawLvlMap R raw rawg →
      ∀ m, CTermNames node e m → CTermNames node e' m := fun hr hrg hmap m hm =>
    cTermNames_of_constIn hWn hrg ((rawLvlMap_constIn hmap m).mp (constIn_of_cTermNames hWn hm (hr.mono hN₀)))
  refine ⟨fun m hm => ?_, fun np ni nm nmin rules' k ind hk => ?_⟩
  · obtain ⟨raw, hraw⟩ := hdec.1
    obtain ⟨rawg, hrg, hmap⟩ := hty raw hraw
    exact xfer hraw hrg hmap m hm
  · have he : withInduct a.d.kind g'.kind = .Recursor np ni nm nmin rules' k ind := hk
    rw [hkd] at he
    cases he
    refine ⟨er, hvk, fun r hr => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have hj' : j < er.val.length := by rw [← hrl]; exact hj
    have hp : (rules.val[j], er.val[j]'hj') ∈ rules.val.zip er.val := by
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp; omega, by simp⟩
    obtain ⟨hc, -⟩ := hpairs _ hp
    refine ⟨er.val[j]'hj', List.getElem_mem _, hc.symm, fun m hm => ?_⟩
    obtain ⟨raw, hraw⟩ := hdec.2 ap ai am an rules ak i3 hka _ hr
    obtain ⟨rawg, hrg, hmap⟩ := hrules _ hp raw hraw
    exact xfer hraw hrg hmap m hm

#print axioms export_supplied_edges
#print axioms export_supplied_row
#print axioms export_rows_cases
#print axioms foldl_update_nodup_get

end Layered.Check
