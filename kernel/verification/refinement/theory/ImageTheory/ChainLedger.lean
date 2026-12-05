module

public import ImageTheory.FileBuild

/-!
# The representative's ledger pairing from its chain (B1)

Along the representative's virtual chain each safe axiom is introduced by the predecessor of its
push and read at the push's axiom site, which is where the companions read it: the presentation's
and the terminal cut's ledgers are paired by the companions' axiom reads under the file's
relocation (`virtual_ledger`). With the identity ties of the source cut's ledger to its
presentation's and of the terminal cut's to the file base's (`LedgerTie`), the two pairings compose
to the read pairing of the source cut and the file base (`ledgerReads_of_chain`).
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory Metalean Metalean.Checker.Value Layered.Check

theorem _root_.Leap.ModuleTheory.AxiomReadsPlaced.trans {C : CaptureData Nat}
    {φ ψ : Placement → Placement} {ρ σ : Reloc} {a b c : ModuleAxiom}
    (f : AxiomReadsPlaced C φ ρ a b) (g : AxiomReadsPlaced C ψ σ b c) :
    AxiomReadsPlaced C (ψ ∘ φ) (σ.comp ρ) a c := by
  obtain ⟨fty, fps, ft, fr⟩ := f
  obtain ⟨gty, gps, gt, gr⟩ := g
  rw [fty] at gt gr
  refine ⟨by rw [gty, fty]; rfl, by rw [gps, fps, List.map_map]; rfl, ft.trans gt,
    fr.trans gr (fun _ h => ft.declOperand h) (fun _ h => ft.spelling h)⟩

/-- The safe axioms of two cuts at the same occurrences, read alike at their own introducers. -/
def LedgerTie (C : CaptureData Nat) (s t : ModuleCut Nat) : Prop :=
  (∀ a ∈ s.safeAxioms C, ∃ b ∈ t.safeAxioms C, b.occ = a.occ ∧ AxiomReadsPlaced C id Reloc.id a b) ∧
  (∀ b ∈ t.safeAxioms C, ∃ a ∈ s.safeAxioms C, b.occ = a.occ ∧ AxiomReadsPlaced C id Reloc.id a b)

theorem KindView.reloc_eq_axiomRow {ρ : Reloc} {k : KindView Nat} (h : KindView.reloc ρ k = .axiomRow) :
    k = .axiomRow := by
  cases k <;> simp_all [KindView.reloc]

/-- B1, the chain's ledgers: along a virtual chain whose companions relocate their member rows by the
file's `R`, the presentation's and the terminal cut's safe axioms are paired at placed occurrences,
each pair read at its introducers as placed. -/
theorem virtual_ledger {C : CaptureData Nat} {O : Origins Nat} {enc : Cells Nat → Cells Nat}
    {place : Placement → Placement} {R : Reloc} {σ v : ModuleCut Nat} (hv : VirtualOf id C enc place σ v)
    (reads : ∀ (σ₀ : ModuleCut Nat) (x : ModuleItem Nat) (v₀ : ModuleCut Nat) (y : ModuleItem Nat),
      VirtualOf id C enc place (σ₀.push x) (v₀.push y) → (σ₀.push x).IsPrefix σ →
      (v₀.push y).IsPrefix v → ItemReads C O place σ₀ x v₀ y)
    (relocR : ∀ σ₀ x v₀ y h p q, ∀ r ∈ x.rows id, (reads σ₀ x v₀ y h p q).reloc r = R) :
    (∀ a ∈ σ.safeAxioms C, ∃ a' ∈ v.safeAxioms C, a'.occ = place a.occ ∧ AxiomReadsPlaced C place R a a') ∧
    (∀ a' ∈ v.safeAxioms C, ∃ a ∈ σ.safeAxioms C, a'.occ = place a.occ ∧ AxiomReadsPlaced C place R a a') := by
  have push : ∀ {σ₀ v₀ : ModuleCut Nat} {x y : ModuleItem Nat}
      (hstep : VirtualOf id C enc place (σ₀.push x) (v₀.push y)) (pσ : (σ₀.push x).IsPrefix σ)
      (pv : (v₀.push y).IsPrefix v),
      ((∀ a ∈ σ₀.safeAxioms C, ∃ a' ∈ v₀.safeAxioms C, a'.occ = place a.occ ∧
          AxiomReadsPlaced C place R a a') ∧
        (∀ a' ∈ v₀.safeAxioms C, ∃ a ∈ σ₀.safeAxioms C, a'.occ = place a.occ ∧
          AxiomReadsPlaced C place R a a')) →
      ((∀ a ∈ (σ₀.push x).safeAxioms C, ∃ a' ∈ (v₀.push y).safeAxioms C, a'.occ = place a.occ ∧
          AxiomReadsPlaced C place R a a') ∧
        (∀ a' ∈ (v₀.push y).safeAxioms C, ∃ a ∈ (σ₀.push x).safeAxioms C, a'.occ = place a.occ ∧
          AxiomReadsPlaced C place R a a')) := by
    intro σ₀ v₀ x y hstep pσ pv ⟨ihf, ihb⟩
    let rd := reads σ₀ x v₀ y hstep pσ pv
    have hR := relocR σ₀ x v₀ y hstep pσ pv
    have pair : ∀ r ∈ x.rows id, r.safeRecord = true → r.row.kind = .axiomRow →
        ∀ r' ∈ y.rows id, r'.occ = place r.occ →
        AxiomReadsPlaced C place R ⟨r.occ, σ₀, r.row, axiomSite x⟩ ⟨r'.occ, v₀, r'.row, axiomSite y⟩ := by
      intro r hr hs hk r' hr' hocc
      have rel := rd.rel r hr r' hr' hocc
      obtain ⟨tree, refs⟩ := rd.axiomSites r hr hs hk r' hr' hocc
      rw [hR r hr] at rel tree refs
      exact ⟨rel.ty, rel.params, tree, refs⟩
    refine ⟨fun a ha => ?_, fun a' ha' => ?_⟩
    · rcases List.mem_append.mp ha with old | new
      · obtain ⟨a', ha', e⟩ := ihf a old
        exact ⟨a', List.mem_append_left _ ha', e⟩
      · obtain ⟨r, hr, hs, hk, rfl⟩ := mem_axiomsOf.mp new
        obtain ⟨r', hr', hocc, -, hsafe, -⟩ := rd.place.forward r hr
        have hk' : r'.row.kind = .axiomRow := by
          rw [(rd.rel r hr r' hr' hocc).kind, hk]; rfl
        exact ⟨_, List.mem_append_right _ (mem_axiomsOf.mpr ⟨r', hr', by rw [hsafe, hs], hk', rfl⟩),
          hocc, pair r hr hs hk r' hr' hocc⟩
    · rcases List.mem_append.mp ha' with old | new
      · obtain ⟨a, ha, e⟩ := ihb a' old
        exact ⟨a, List.mem_append_left _ ha, e⟩
      · obtain ⟨r', hr', hs', hk', rfl⟩ := mem_axiomsOf.mp new
        obtain ⟨r, hr, hocc, hsafe⟩ := rd.place.backward r' hr'
        have hk : r.row.kind = .axiomRow := by
          have := (rd.rel r hr r' hr' hocc).kind
          rw [hk'] at this
          exact KindView.reloc_eq_axiomRow this.symm
        have hs : r.safeRecord = true := by rw [← hsafe, hs']
        exact ⟨_, List.mem_append_right _ (mem_axiomsOf.mpr ⟨r, hr, hs, hk, rfl⟩), hocc,
          pair r hr hs hk r' hr' hocc⟩
  have aux : ∀ {σ' v'}, VirtualOf id C enc place σ' v' → σ'.IsPrefix σ → v'.IsPrefix v →
      (∀ a ∈ σ'.safeAxioms C, ∃ a' ∈ v'.safeAxioms C, a'.occ = place a.occ ∧
          AxiomReadsPlaced C place R a a') ∧
        (∀ a' ∈ v'.safeAxioms C, ∃ a ∈ σ'.safeAxioms C, a'.occ = place a.occ ∧
          AxiomReadsPlaced C place R a a') := by
    intro σ' v' hv'
    induction hv' with
    | root =>
      intro _ _
      exact ⟨fun a ha => (by simp [ModuleCut.safeAxioms] at ha),
        fun a ha => (by simp [ModuleCut.safeAxioms] at ha)⟩
    | submitted hpred a b c d e ih =>
      intro pσ pv; exact push (.submitted hpred a b c d e) pσ pv (ih pσ.of_push pv.of_push)
    | placed hpred a b c d e ih =>
      intro pσ pv; exact push (.placed hpred a b c d e) pσ pv (ih pσ.of_push pv.of_push)
    | replay hpred a b ih =>
      intro pσ pv; exact push (.replay hpred a b) pσ pv (ih pσ.of_push pv.of_push)
  exact aux hv (.refl σ) (.refl v)

/-- B1, the representative's read pairing: the source cut's ledger tied to its presentation's, the
chain's pairing, and the terminal cut's ledger tied to the file base's compose. -/
theorem ledgerReads_of_chain {C : CaptureData Nat} {place : Placement → Placement} {R : Reloc}
    {hS σ v h : ModuleCut Nat} (presTie : LedgerTie C hS σ)
    (chain : (∀ a ∈ σ.safeAxioms C, ∃ a' ∈ v.safeAxioms C, a'.occ = place a.occ ∧
        AxiomReadsPlaced C place R a a') ∧
      (∀ a' ∈ v.safeAxioms C, ∃ a ∈ σ.safeAxioms C, a'.occ = place a.occ ∧
        AxiomReadsPlaced C place R a a'))
    (baseTie : LedgerTie C v h) : LedgerReads C place R hS σ h where
  fwd a ha := by
    obtain ⟨ap, hap, hocc₁, r₁⟩ := presTie.1 a ha
    obtain ⟨a', ha', hocc₂, r₂⟩ := chain.1 ap hap
    obtain ⟨ah, hah, hocc₃, r₃⟩ := baseTie.1 a' ha'
    exact ⟨ah, hah, by rw [hocc₃, hocc₂, hocc₁], AxiomReadsPlaced.trans (AxiomReadsPlaced.trans r₁ r₂) r₃⟩
  bwd ah hah := by
    obtain ⟨a', ha', hocc₃, r₃⟩ := baseTie.2 ah hah
    obtain ⟨ap, hap, hocc₂, r₂⟩ := chain.2 a' ha'
    obtain ⟨a, ha, hocc₁, r₁⟩ := presTie.2 ap hap
    exact ⟨a, ha, by rw [hocc₃, hocc₂, hocc₁], AxiomReadsPlaced.trans (AxiomReadsPlaced.trans r₁ r₂) r₃⟩
  presented a ha := by
    obtain ⟨ap, hap, hocc, -⟩ := presTie.1 a ha
    exact ⟨ap, hap, hocc⟩

theorem mem_baseAxioms {C : CaptureData Nat} {h : ModuleCut Nat} {rs : List (PlacedRow Nat)}
    {a : ModuleAxiom} :
    a ∈ baseAxioms C h rs ↔ ∃ r ∈ rs, r.safeRecord = true ∧ r.row.kind = .axiomRow ∧
      a = ⟨r.occ, (C.baseAxiomSite h r.occ).1, r.row, (C.baseAxiomSite h r.occ).2⟩ := by
  unfold baseAxioms
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, ha⟩
    refine ⟨r, hr, ?_⟩
    cases hs : r.safeRecord
    · simp [hs] at ha
    · cases hk : r.row.kind <;> simp [hs, hk] at ha
      exact ⟨rfl, rfl, ha.symm⟩
  · rintro ⟨r, hr, hs, hk, rfl⟩
    exact ⟨r, hr, by simp [hs, hk]⟩

/-- A safe axiom of a cut is a safe axiom row of the cut, and a safe axiom row of a cut that begins at
a fresh input is the safe axiom of its item. -/
theorem safeAxioms_row {C : CaptureData Nat} :
    ∀ {t : ModuleCut Nat}, (∃ e, t.root = .fresh e) →
      (∀ a ∈ t.safeAxioms C, ∃ r ∈ t.rows id, r.safeRecord = true ∧ r.row.kind = .axiomRow ∧
        a.occ = r.occ ∧ a.row = r.row) ∧
      (∀ r ∈ t.rows id, r.safeRecord = true → r.row.kind = .axiomRow →
        ∃ a ∈ t.safeAxioms C, a.occ = r.occ ∧ a.row = r.row)
  | .fresh _, _ => ⟨fun a ha => by simp [ModuleCut.safeAxioms] at ha,
      fun r hr => by simp [ModuleCut.rows] at hr⟩
  | .fileBase .., ⟨_, h⟩ => by cases h
  | .thawBase .., ⟨_, h⟩ => by cases h
  | .push t x, root => by
    obtain ⟨ihA, ihR⟩ := safeAxioms_row (t := t) root
    refine ⟨fun a ha => ?_, fun r hr hs hk => ?_⟩
    · rcases List.mem_append.mp ha with old | new
      · obtain ⟨r, hr, e⟩ := ihA a old
        exact ⟨r, List.mem_append_left _ hr, e⟩
      · obtain ⟨r, hr, hs, hk, rfl⟩ := mem_axiomsOf.mp new
        exact ⟨r, List.mem_append_right _ hr, hs, hk, rfl, rfl⟩
    · rcases List.mem_append.mp hr with old | new
      · obtain ⟨a, ha, e⟩ := ihR r old hs hk
        exact ⟨a, List.mem_append_left _ ha, e⟩
      · exact ⟨_, List.mem_append_right _ (mem_axiomsOf.mpr ⟨r, new, hs, hk, rfl⟩), rfl, rfl⟩

theorem AxiomReadsPlaced.refl (C : CaptureData Nat) (a : ModuleAxiom) :
    AxiomReadsPlaced C id Reloc.id a a :=
  ⟨rfl, by simp, (rowPlaced_id _ a.row).trees _ (List.mem_cons_self ..), ⟨fun _ h => h, fun _ h => h⟩⟩

/-- B1, the base-ledger tie: a file base whose rows agree with the terminal virtual cut's, and whose
recorded introducer and site at each of the terminal cut's safe axioms are that axiom's own, has the
terminal cut's ledger. -/
theorem ledgerTie_of_baseSite {C : CaptureData Nat} {v : ModuleCut Nat} {e a : Nat}
    {rs : List (PlacedRow Nat)} (rooted : ∃ e, v.root = .fresh e)
    (rows : RowsAgree id v (.fileBase e a rs))
    (site : ∀ ax ∈ v.safeAxioms C, C.baseAxiomSite (.fileBase e a rs) ax.occ = (ax.intro, ax.site)) :
    LedgerTie C v (.fileBase e a rs) := by
  obtain ⟨toRow, ofRow⟩ := safeAxioms_row (C := C) rooted
  refine ⟨fun ax hax => ?_, fun b hb => ?_⟩
  · obtain ⟨r, hr, hs, hk, hocc, hrow⟩ := toRow ax hax
    obtain ⟨rh, hrh, hocch, hrowh, hsafeh⟩ :=
      RowsAgree.face (index := id) (RowsAgree.symm (index := id) rows) hr
    have hb : (⟨rh.occ, (C.baseAxiomSite (.fileBase e a rs) rh.occ).1, rh.row,
        (C.baseAxiomSite (.fileBase e a rs) rh.occ).2⟩ : ModuleAxiom) = ax := by
      rw [hocch, ← hocc, site ax hax, hrowh, ← hrow]
    refine ⟨_, mem_baseAxioms.mpr ⟨rh, hrh, by rw [hsafeh, hs], by rw [hrowh, hk], rfl⟩, ?_, ?_⟩
    · rw [hb]
    · rw [hb]; exact AxiomReadsPlaced.refl C ax
  · obtain ⟨rh, hrh, hs, hk, rfl⟩ := mem_baseAxioms.mp hb
    obtain ⟨r, hr, hocc, hrow, hsafe⟩ := RowsAgree.face (index := id) rows hrh
    obtain ⟨ax, hax, haocc, harow⟩ := ofRow r hr (by rw [hsafe, hs]) (by rw [hrow, hk])
    have hb : (⟨rh.occ, (C.baseAxiomSite (.fileBase e a rs) rh.occ).1, rh.row,
        (C.baseAxiomSite (.fileBase e a rs) rh.occ).2⟩ : ModuleAxiom) = ax := by
      rw [← hocc, ← haocc, site ax hax, ← hrow, ← harow]
    refine ⟨ax, hax, by rw [hb], ?_⟩
    rw [hb]; exact AxiomReadsPlaced.refl C ax

end Leap.ImageTheory
