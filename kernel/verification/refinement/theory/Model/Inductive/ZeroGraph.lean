module

public import Model.Inductive.CtorValid
public import Model.Inductive.RecRules

/-!
# The zero graph and the assembly of nested support (milestone 1c §5, `zero-graph.md`)

Facts about the registry and its groups (`group_of_entry`), the sibling map of a group
(`sibEntry`), the rank of a group (`groupRank`), and the head the zero check treats as matched
(`matchedHead`).
-/

@[expose] public section

namespace Model

open Metalean CategoryTheory Leap.EndStatement
open Leap.SessionTheory (SessionHead DExpr)

variable (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)

/-! ### 2. Facts about the registry and its groups -/

/-- The container of an entry, read off its group. -/
theorem group_of_entry (hprov : P.Provenance) (gp : GroupPartition P.rows syn.registry)
    (a : Fin syn.registry.length) :
    (gp.groupSibs (gp.groupOf a)).length = (bev.entry a).J.nsorts ∧
    gp.groupNested (gp.groupOf a) = (bev.entry a).J.nnested ∧
    ((bev.entry a).sort).val = (syn.registry[a]).key.containerSort := by
  obtain ⟨row, hrow, hnm, _, _, np, ni, cs, rec, refl, res, idx, hk, _, _⟩ := gp.entriesOK a
  have hcoord : P.ρ.coord row.name = some (.ind (bev.entry a).η (bev.entry a).sort) := by
    rw [hnm]; exact (bev.reads.2.2.2.2.2.1 a).1
  obtain ⟨rc, _, _, _, hrc, _, _, _, _, _, hform, _, _, _⟩ := P.denotes.reads row hrow
  obtain ⟨ι', η', s', dec, hrcEq, hdec, _⟩ := hform _ _ _ _ _ _ _ _ _ hk
  rw [hcoord, hrcEq] at hrc
  cases hrc
  obtain ⟨i⟩ := Pred.installed_of_indDecor hprov hdec
  have hnst := i.nested_count hrow hk hcoord
  obtain ⟨hlen, hsib⟩ := i.sibling_coords hrow hk hcoord
  refine ⟨hlen, hnst, ?_⟩
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp (gp.occ a)
  have h1 := hsib ⟨(syn.registry[a]).key.containerSort, hlen ▸ hlt⟩
  simp only [hget] at h1
  rw [← hnm, hcoord] at h1
  simp only [Option.some.injEq, RoleCoord.ind.injEq, heq_eq_eq, true_and] at h1
  exact congrArg Fin.val h1

/-! ### 3. The sibling map of a group and the rank -/

/-- The entry of `a`'s group at sibling sort `s₁`. -/
noncomputable def sibEntry (hprov : P.Provenance) (gp : GroupPartition P.rows syn.registry)
    (a : Fin syn.registry.length) (s₁ : Fin (bev.entry a).J.nsorts) : Fin syn.registry.length :=
  Classical.choose (gp.complete (gp.groupOf a)
    (s₁.cast (group_of_entry P b syn bev hprov gp a).1.symm))

theorem sibEntry_spec (hprov : P.Provenance) (gp : GroupPartition P.rows syn.registry)
    (a : Fin syn.registry.length) (s₁ : Fin (bev.entry a).J.nsorts) :
    gp.groupOf (sibEntry P b syn bev hprov gp a s₁) = gp.groupOf a ∧
      (syn.registry[sibEntry P b syn bev hprov gp a s₁]).key.containerSort = s₁.val :=
  Classical.choose_spec (gp.complete (gp.groupOf a)
    (s₁.cast (group_of_entry P b syn bev hprov gp a).1.symm))

/-- Two entries of one group at one container sort are the same entry. -/
theorem entry_eq_of_group_sort {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (gp : GroupPartition P.rows syn.registry) {e₁ e₂ : Fin syn.registry.length}
    (hg : gp.groupOf e₁ = gp.groupOf e₂)
    (hs : (syn.registry[e₁]).key.containerSort = (syn.registry[e₂]).key.containerSort) :
    e₁ = e₂ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hl₁, hp₁⟩ := gp.entriesOK e₁
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hl₂, hp₂⟩ := gp.entriesOK e₂
  have hocc : (syn.registry[e₁]).key.containerOcc = (syn.registry[e₂]).key.containerOcc := by
    have h₁ := gp.occ e₁
    have h₂ := gp.occ e₂
    rw [hg, hs, h₂] at h₁
    exact (Option.some.inj h₁).symm
  have hkey : (syn.registry[e₁]).key = (syn.registry[e₂]).key := by
    rw [hg] at hl₁ hp₁
    cases hk₁ : (syn.registry[e₁]).key
    cases hk₂ : (syn.registry[e₂]).key
    rw [hk₁, hk₂] at hocc hs
    rw [hk₁] at hl₁ hp₁
    rw [hk₂] at hl₂ hp₂
    simp only at hocc hs hl₁ hp₁ hl₂ hp₂
    rw [hocc, hs, hl₁, hl₂, hp₁, hp₂]
  have hnd := registry_keys_nodup hlay
  apply Fin.ext
  have h := (List.Nodup.getElem_inj_iff hnd (i := e₁.val) (j := e₂.val)
    (hi := by simp) (hj := by simp)).mp (by simpa using hkey)
  exact h

theorem sibEntry_self (hprov : P.Provenance) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (gp : GroupPartition P.rows syn.registry) (a : Fin syn.registry.length) :
    sibEntry P b syn bev hprov gp a (bev.entry a).sort = a := by
  obtain ⟨hg, hs⟩ := sibEntry_spec P b syn bev hprov gp a (bev.entry a).sort
  apply entry_eq_of_group_sort P b syn hlay gp hg
  rw [hs]
  exact (group_of_entry P b syn bev hprov gp a).2.2

/-- The rank of an entry: the position of its group. -/
def groupRank (gp : GroupPartition P.rows syn.registry) (pos : Fin gp.ngroups → Nat)
    (a : Fin syn.registry.length) : Nat :=
  pos (gp.groupOf a)

/-! ### 5. The matched head of the zero check -/

/-- The head the zero check treats as matched at one field. -/
def matchedHead (gp : GroupPartition P.rows syn.registry) (g : Fin gp.ngroups) {n : Nat}
    (famAux : Fin n → Fin syn.registry.length) (tDom bDom : DExpr SessionHead) :
    Option SessionHead :=
  match DExpr.peeledHead tDom, DExpr.peeledHead bDom with
  | some (.name sib), some (.priv a') =>
      if ∃ (ha' : a' < syn.registry.length), gp.groupOf ⟨a', ha'⟩ = g ∧
          (gp.groupSibs g)[(syn.registry[a']).key.containerSort]? = some sib
      then some (.priv a') else none
  | some (.priv τ), some (.priv a') =>
      if ∃ hτ : τ < n, (famAux ⟨τ, hτ⟩).val = a' then some (.priv a') else none
  | _, _ => none

end Model
