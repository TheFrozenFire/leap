module

public import Model.Inductive.BlockPred
public import Model.Inductive.ZeroIh
public import Model.Inductive.ZeroIhChild
public import Model.Inductive.ZeroRank
public import Model.Inductive.FlatSupport

/-!
# Block model-support assembly (`Model.Inductive.BlockSupport`)

Assembles `block_supported : BlockSupportedFn` from:
- `flat_setSupported` (`Model.Inductive.FlatSupport`) for flat blocks (`syn.registry = []`);
- `block_nestedSupported₀_of` (`Model.Inductive.ZeroRank`), `zero_ihChild`
  (`Model.Inductive.ZeroIhChild`), `recBacked_of_matched` (`Model.Inductive.ZeroIh`), and
  `backed_of_matched` for nested blocks (`syn.registry ≠ []`).
-/

@[expose] public section

namespace Model

open Metalean CategoryTheory Leap.EndStatement
open Leap.SessionTheory (SessionHead DExpr)

/-- Ordinary-child edge backing under a matched head on a nested container's auxiliary member. -/
theorem backed_of_matched
    (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (hprov : P.Provenance) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (gp : GroupPartition P.rows syn.registry) (pos : Fin gp.ngroups → Nat)
    (k₀ : Fin syn.registry.length)
    (i : InstalledBlock P (bev.entry k₀).η)
    (F : FamilyMap P b syn bev gp pos k₀ i)
    (famIdx : (nestedStates P b syn bev k₀).sig.SortIdx → Fin syn.registry.length)
    (hfam : ∀ s' : Fin (nestedStates P b syn bev k₀).sig.nsorts,
      famIdx (.inl s') = sibEntry P b syn bev hprov gp k₀ s')
    (hfam' : ∀ a₂ : Fin (nestedStates P b syn bev k₀).sig.nnested,
      famIdx (.inr a₂) = F.famAux (a₂.cast (installed_dims i).2))
    (a₁ : Fin (nestedStates P b syn bev k₀).sig.nnested)
    (c₁ : Fin ((nestedStates P b syn bev k₀).sig.auxNctors a₁))
    (hSk : StateEqNoRec P.E (blockOf P b syn bev)
      (nestedStates P b syn bev (famIdx (.inr a₁)))
      ((nestedStates P b syn bev k₀).fam (.inr a₁)))
    (fd : Fin ((nestedStates P b syn bev (famIdx (.inr a₁))).sig.ctors
      (nestedStates P b syn bev (famIdx (.inr a₁))).sort
      ((c₁.cast ((P.E.get (nestedStates P b syn bev k₀).head).block.auxSorts a₁).nctors_eq.symm).cast
        hSk.nctors_eq.symm)).nfields)
    (his : (nestedCtorValid hlay bev hprov (famIdx (.inr a₁))
      ((c₁.cast ((P.E.get (nestedStates P b syn bev k₀).head).block.auxSorts a₁).nctors_eq.symm).cast
        hSk.nctors_eq.symm)).isChild fd = true)
    (a' : Fin syn.registry.length)
    (htgt : ((nestedCtorValid hlay bev hprov (famIdx (.inr a₁))
      ((c₁.cast ((P.E.get (nestedStates P b syn bev k₀).head).block.auxSorts a₁).nctors_eq.symm).cast
        hSk.nctors_eq.symm)).ordChild fd his).target = .inr a')
    {tCt bCt tDom bDom : DExpr SessionHead}
    (htC : (i.syn.outss[i.b.types.length + a₁.val]?.bind (·[c₁.val]?)) = some tCt)
    (hbC : (syn.outss[b.types.length + (famIdx (.inr a₁)).val]?.bind (·[c₁.val]?)) = some bCt)
    (htD : DExpr.piDomainAt tCt
      (wr bev (famIdx (.inr a₁))
        ((c₁.cast ((P.E.get (nestedStates P b syn bev k₀).head).block.auxSorts a₁).nctors_eq.symm).cast
          hSk.nctors_eq.symm) fd).val = some tDom)
    (hbD : DExpr.piDomainAt bCt
      (wr bev (famIdx (.inr a₁))
        ((c₁.cast ((P.E.get (nestedStates P b syn bev k₀).head).block.auxSorts a₁).nctors_eq.symm).cast
          hSk.nctors_eq.symm) fd).val = some bDom)
    (hm : matchedHead P b syn gp (gp.groupOf k₀) F.famAux tDom bDom = some (.priv a'.val)) :
    NestedOrdEdgeBacked (nestedStates P b syn bev) (nestedStates P b syn bev k₀) famIdx a₁ c₁
      hSk
      ((nestedCtorValid hlay bev hprov (famIdx (.inr a₁))
        ((c₁.cast ((P.E.get (nestedStates P b syn bev k₀).head).block.auxSorts a₁).nctors_eq.symm).cast
          hSk.nctors_eq.symm)).ordChild fd his)
      a' htgt := by
  sorry

private theorem entry_installed_nonempty (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (hprov : P.Provenance) (gp : GroupPartition P.rows syn.registry)
    (k₀ : Fin syn.registry.length) : Nonempty (InstalledBlock P (bev.entry k₀).η) := by
  obtain ⟨row, hrow, hnm, _, _, np, ni, cs, rec, refl, res, idx, hk, _, _⟩ := gp.entriesOK k₀
  have hcoord : P.ρ.coord row.name = some (.ind (bev.entry k₀).η (bev.entry k₀).sort) := by
    rw [hnm]; exact (bev.reads.2.2.2.2.2.1 k₀).1
  obtain ⟨rc, _, _, _, hrc, _, _, _, _, _, hform, _, _, _⟩ := P.denotes.reads row hrow
  obtain ⟨ι', η', s', dec, hrcEq, hdec, _⟩ := hform _ _ _ _ _ _ _ _ _ hk
  rw [hcoord, hrcEq] at hrc
  cases hrc
  exact Pred.installed_of_indDecor hprov hdec

/-- Nested rank for a zero-capable block containing at least one nested container. -/
theorem zero_rank_nested (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (hprov : P.Provenance) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (hzero : ∃ φ, syn.resultLevel.eval φ = 0)
    (hnest : ∃ a : Fin syn.registry.length, 0 < (bev.entry a).J.nnested) :
    ∃ (famIdx : (k₀ : Fin syn.registry.length) → (nestedStates P b syn bev k₀).sig.SortIdx →
        Fin syn.registry.length) (rank : Fin syn.registry.length → Nat)
      (hstate : ∀ k₀ t, StateEqNoRec P.E (blockOf P b syn bev) (nestedStates P b syn bev (famIdx k₀ t))
        ((nestedStates P b syn bev k₀).fam t)),
      (∀ k₀, famIdx k₀ (.inl (nestedStates P b syn bev k₀).sort) = k₀) ∧
      ∀ k₀, NestedRankAt (nestedStates P b syn bev) (fun k => nestedStateValid₀ P b syn bev hlay hprov k)
        famIdx rank hstate k₀ := by
  obtain ⟨gp, pos, hFam⟩ := familyMap_of_layout P b syn bev hprov hlay hzero hnest
  let inst : ∀ k₀ : Fin syn.registry.length, InstalledBlock P (bev.entry k₀).η :=
    fun k₀ => Classical.choice (entry_installed_nonempty P b syn bev hprov gp k₀)
  let Fam : ∀ k₀, FamilyMap P b syn bev gp pos k₀ (inst k₀) :=
    fun k₀ => Classical.choice (hFam k₀ (inst k₀))
  let famIdx : (k₀ : Fin syn.registry.length) → (nestedStates P b syn bev k₀).sig.SortIdx →
      Fin syn.registry.length := fun k₀ t =>
    match t with
    | .inl s => sibEntry P b syn bev hprov gp k₀ s
    | .inr a₂ => (Fam k₀).famAux (a₂.cast (installed_dims (inst k₀)).2)
  let hstate : ∀ k₀ t, StateEqNoRec P.E (blockOf P b syn bev) (nestedStates P b syn bev (famIdx k₀ t))
      ((nestedStates P b syn bev k₀).fam t) := fun k₀ t => by
    cases t with
    | inl s => exact sibEntry_state P b syn bev hprov gp k₀ s
    | inr a₂ => exact famAux_state P b syn bev gp pos k₀ (inst k₀) (Fam k₀) a₂
  refine ⟨famIdx, fun k => pos (gp.groupOf k), hstate,
    fun k₀ => sibEntry_self P b syn bev hprov hlay gp k₀, ?_⟩
  exact zero_rank_nested_of P b syn bev hprov hlay gp pos inst Fam famIdx
    (fun _ _ => rfl) (fun _ _ => rfl) hstate
    (fun k₀ a₁ c₁ fd his a' htgt _ _ _ _ htC hbC htD hbD hm =>
      backed_of_matched P b syn bev hprov hlay gp pos k₀ (inst k₀) (Fam k₀) (famIdx k₀)
        (fun _ => rfl) (fun _ => rfl) a₁ c₁ (hstate k₀ (.inr a₁)) fd his a' htgt htC hbC htD hbD hm)
    (fun k₀ a₁ c₁ r_k _ _ _ _ htC hbC htD hbD hm =>
      recBacked_of_matched P b syn bev hprov hlay gp pos k₀ (inst k₀) (Fam k₀) (famIdx k₀)
        (fun _ => rfl) (fun _ => rfl) a₁ c₁ (hstate k₀ (.inr a₁)) r_k htC hbC htD hbD hm)

/-- Model support for every accepted safe inductive block (`stateful-layer-m1c.md` §1.2). -/
theorem block_supported : BlockSupportedFn := by
  intro P b syn rs hpos bev hprov
  by_cases hreg : syn.registry = []
  · exact flat_setSupported P b syn bev hreg
  · refine Or.inr ⟨(List.length_pos_of_ne_nil hreg).ne', ?_⟩
    exact block_nestedSupported₀_of P b syn bev hprov hpos
      (zero_ihChild P b syn bev hpos hprov)
      (zero_rank_nested P b syn bev hprov hpos)

end Model
