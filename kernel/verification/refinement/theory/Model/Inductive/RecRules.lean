module

public import Model.Inductive.Exports
public import Model.Inductive.RecFinal

/-!
# The role map and recursor rules of an installed block (milestone 1c §1.2, provenance.md §4)

`blockRoles_safe_shape` is the safe-step shape of co-signed Flag 2a-5 for the role map
`blockRoles` of a safe block.
-/

@[expose] public section

namespace Model

/-! ### The role map of a safe block -/

section RoleShape

open Metalean CategoryTheory Leap.EndStatement

theorem list_lookup_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (a, b) :: rest, k, v, h => by
    simp only [List.lookup] at h
    cases hk : (k == a) with
    | true =>
      simp only [hk, Option.some.injEq] at h
      have hka : k = a := beq_iff_eq.mp hk
      subst hka; subst h
      exact List.mem_cons_self
    | false =>
      simp only [hk] at h
      exact List.mem_cons_of_mem _ (list_lookup_mem h)

variable (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)

theorem mem_blockCoords_cases {n : Name}
    {rc : RoleCoord (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev)))}
    (h : (n, rc) ∈ blockCoords P b syn bev) :
    (∃ t ∈ b.types, n = t.sig.name ∨ ∃ c ∈ t.ctors, n = c.sig.name) ∨
      ∃ s : (blockSig P b syn bev).SortIdx, rc = .recr .here s := by
  dsimp only [blockCoords] at h
  simp only [List.mem_append, List.mem_flatMap, List.mem_ofFn, Prod.mk.injEq] at h
  rcases h with ((⟨s, h1, _⟩ | ⟨s, _, c, h1, _⟩) | ⟨s, _, h2⟩) | haux
  · exact Or.inl ⟨b.types[s], List.getElem_mem s.isLt, Or.inl h1.symm⟩
  · exact Or.inl ⟨b.types[s], List.getElem_mem s.isLt,
      Or.inr ⟨(b.types[s]).ctors[c], List.getElem_mem c.isLt, h1.symm⟩⟩
  · exact Or.inr ⟨_, h2.symm⟩
  · cases h0 : b.types[0]? with
    | none => rw [h0] at haux; cases haux
    | some t0 =>
      rw [h0] at haux
      obtain ⟨a, _, h2⟩ := by simpa [List.mem_ofFn, Prod.mk.injEq] using haux
      exact Or.inr ⟨_, h2.symm⟩

/-- Everything `extendBlock_safe_shape` states about the successor's signature, role map and rows,
for the role map `blockRoles` of a safe block. -/
theorem blockRoles_safe_shape {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    let ι := blockSig P b syn bev
    let ρ' := blockRoles P b syn bev
    Roles.Extends P.ρ ρ' (Env.Prefix.step .refl) ∧
    ι.nparams = b.params ∧
    (∃ d, ρ'.indDecor Head.here = some d) ∧
    (∃ hs : b.types.length = ι.nsorts,
      ∀ i : Fin b.types.length,
        let t := b.types[i]
        let s : Fin ι.nsorts := i.cast hs
        ρ'.coord t.sig.name = some (.ind Head.here s) ∧
        ι.nindices s = t.indices ∧
        ρ'.coord (.str t.sig.name "rec") = some (.recr Head.here (.inl s)) ∧
        (∃ r ∈ rs, r.name = t.sig.name ∧ r.params = t.sig.params ∧ r.type = t.sig.type ∧
          r.unsafeFlag = false ∧ r.partialFlag = false) ∧
        ∃ hc : t.ctors.length = ι.nctors s,
          ∀ j : Fin t.ctors.length,
            let c := t.ctors[j]
            ρ'.coord c.sig.name = some (.ctor Head.here s (j.cast hc)) ∧
            ι.allCtorArity (.inl s) (j.cast hc) = c.fields ∧
            ∃ r ∈ rs, r.name = c.sig.name ∧ r.params = c.sig.params ∧ r.type = c.sig.type ∧
              r.unsafeFlag = false ∧ r.partialFlag = false) ∧
    (∀ t₀, b.types.head? = some t₀ → ∀ a : Fin ι.nnested,
      ρ'.coord (.str t₀.sig.name s!"rec_{a.val + 1}") = some (.recr Head.here (.inr a))) ∧
    (∀ n rc, ρ'.coord n = some rc →
      (∃ rc₀, P.ρ.coord n = some rc₀ ∧ rc = rc₀.map (Sigs.Prefix.step .refl)) ∨
      (n ∈ rs.map (·.name) ∧
        ((∃ t ∈ b.types, n = t.sig.name ∨ ∃ c ∈ t.ctors, n = c.sig.name) ∨
         ∃ s : ι.SortIdx, rc = .recr Head.here s))) := by
  intro ι ρ'
  have hnames := blockRowNames_eq_rs_map hlay
  have hflags : ∀ r ∈ rs, r.unsafeFlag = false ∧ r.partialFlag = false := hlay.2.2.2.2.2.2.2.2.1
  have hformRs := hlay.2.2.2.2.2.2.2.2.2.2.1
  have hctorRs := hlay.2.2.2.2.2.2.2.2.2.2.2.1
  have hprimF := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpubOpen := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨blockRoles_extends P b syn bev, bev.np_eq, ⟨_, rfl⟩, ⟨rfl, fun i => ?_⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, rfl, fun j => ⟨?_, ?_, ?_⟩⟩
    · apply blockRoles_coord_of_mem P b syn bev hlay
      dsimp only [blockCoords]
      simp only [List.mem_append, List.mem_ofFn]
      exact Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))
    · change bev.fe.nidx (Fin.castAdd syn.registry.length i) = (b.types[i]).indices
      rw [bev.dims_idx]
      exact (hprimF i).1
    · apply blockRoles_coord_of_mem P b syn bev hlay
      dsimp only [blockCoords]
      simp only [List.mem_append, List.mem_ofFn]
      exact Or.inl (Or.inr ⟨i, rfl⟩)
    · obtain ⟨r, hr, hsig, _⟩ := hformRs i
      have hmem := List.mem_of_getElem? hr
      exact ⟨r, hmem, hsig.1.symm, hsig.2.1.symm, hsig.2.2.symm, hflags r hmem⟩
    · apply blockRoles_coord_of_mem P b syn bev hlay
      dsimp only [blockCoords]
      simp only [List.mem_append, List.mem_ofFn, List.mem_flatMap]
      exact Or.inl (Or.inl (Or.inr ⟨i, List.mem_finRange i, j, rfl⟩))
    · let ev := bev.ctor (Fin.castAdd syn.registry.length i) (j.cast (bev.dims_prim_ctors i))
      change ev.ordFields.length + ev.recFields.length = ((b.types[i]).ctors[j]).fields
      rw [ev.ordFields_add_recFields, ← bev.nf_eq i j, bev.dims_pub i j]
      exact ((hpubOpen i j).2.2.1).symm
    · have hic : (b.types[i], (b.types[i]).ctors[j]) ∈
          b.types.flatMap fun i => i.ctors.map (i, ·) := by
        simp only [List.mem_flatMap, List.mem_map]
        exact ⟨b.types[i], List.getElem_mem i.isLt, _, List.getElem_mem j.isLt, rfl⟩
      obtain ⟨r, hr, hsig, _⟩ := forall₂_mem_left hctorRs hic
      have hmem := List.mem_of_mem_drop (List.mem_of_mem_take hr)
      exact ⟨r, hmem, hsig.1.symm, hsig.2.1.symm, hsig.2.2.symm, hflags r hmem⟩
  · intro t₀ h0 a
    apply blockRoles_coord_of_mem P b syn bev hlay
    have h0' : b.types[0]? = some t₀ := by rw [← List.head?_eq_getElem?]; exact h0
    dsimp only [blockCoords]
    simp only [List.mem_append, h0', List.mem_ofFn]
    exact Or.inr ⟨a, rfl⟩
  · intro n rc hc
    cases hb : blockBind P b syn bev n with
    | none =>
      left
      simp only [ρ', blockRoles, Roles.snocInd, hb, Option.orElse] at hc
      obtain ⟨rc₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp hc
      exact ⟨rc₀, h₀, rfl⟩
    | some rc' =>
      have hc' : rc' = rc := by
        simp only [ρ', blockRoles, Roles.snocInd, hb, Option.orElse, Option.some.injEq] at hc
        exact hc
      subst hc'
      have hmem := list_lookup_mem hb
      right
      refine ⟨?_, mem_blockCoords_cases P b syn bev hmem⟩
      rw [hnames, ← blockCoords_map_fst P b syn bev]
      exact List.mem_map.mpr ⟨_, hmem, rfl⟩

end RoleShape

/-! ### The installed recursor row of a recursor coordinate -/

section RecursorRow

open Metalean CategoryTheory Leap.EndStatement

/-- The row at recursor position `j` of a safe block carries the recursor coordinate of member `j`. -/
theorem blockRoles_coord_recRow (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (j : Fin (memberCountT b syn.registry))
    {r : Row} (hr : rs[b.types.length + totalCtorsT b + j.val]? = some r) :
    (blockRoles P b syn bev).coord r.name =
      some (.recr .here (toSortIdx b.types.length syn.registry.length j)) := by
  have h0 : 0 < b.types.length := List.length_pos_of_ne_nil hlay.1
  have hn := congrArg (fun l => l[j.val]?) (blockLayoutPos_recNames hlay h0)
  simp only [List.getElem?_map, List.getElem?_drop, hr, Option.map_some] at hn
  by_cases hj : j.val < b.types.length
  · rw [List.getElem?_append_left (by simpa using hj), List.getElem?_ofFn, dif_pos hj] at hn
    rw [Option.some.inj hn]
    have ht : toSortIdx b.types.length syn.registry.length j = .inl ⟨j.val, hj⟩ := by
      simp [toSortIdx, hj]
    rw [ht]
    exact blockRoles_coord_primRec P b syn bev hlay ⟨j.val, hj⟩
  · have ha : j.val - b.types.length < syn.registry.length := by
      have := j.isLt; dsimp [memberCountT] at this; omega
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_ofFn] at hn
    simp only [List.length_ofFn] at hn
    rw [dif_pos ha] at hn
    rw [Option.some.inj hn]
    have ht : toSortIdx b.types.length syn.registry.length j = .inr ⟨j.val - b.types.length, ha⟩ := by
      simp [toSortIdx, hj]
    rw [ht]
    exact blockRoles_coord_auxRec P b syn bev hlay h0 ⟨j.val - b.types.length, ha⟩

end RecursorRow

end Model
