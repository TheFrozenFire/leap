module

public import ImageTheory.Representative

/-!
# The representative's file placement from its chain (B1)

The rows, uses and quotient captures of a file placement, read at the full cuts, from the companions
of the representative's virtual chain: each source row goes to its placed row with the file's one
relocation `R`, its installed references move from the introducing push to the full cuts (source
locality down, monotonicity of scope up), and its quotient capture is the companion's.
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory Metalean Metalean.Checker.Value Layered.Check

/-- Source locality of a presentation: for each item pushed at a prefix, the installed captures of
its rows resolve the operands and support the spellings those rows use only at placements in scope
at the introducing push. -/
def SourceLocal (C : CaptureData Nat) (σ : ModuleCut Nat) : Prop :=
  ∀ (σ₀ : ModuleCut Nat) (x : ModuleItem Nat), (σ₀.push x).IsPrefix σ → ∀ r ∈ x.rows id, ∀ site,
    RowReadSite.InRow r.row site →
    (∀ n, RowOperand r n → ∀ p, resolveAt (C.capture r.occ (.installed site)) n = some p →
      inScopeAt id C (σ₀.push x) r.occ (.installed site) p) ∧
    (∀ k, RowSpelling r k → ∀ p, supportAt (C.capture r.occ (.installed site)) k = some p →
      inScopeAt id C (σ₀.push x) r.occ (.installed site) p)

theorem resolveAt_capAt_down {C : CaptureData Nat} {s t : ModuleCut Nat} (sub : Sub s t)
    {o : Placement} {site : ReadSite Nat} {n : Nat} {p : Placement}
    (loc : ∀ q, resolveAt (C.capture o site) n = some q → inScopeAt id C s o site q)
    (h : resolveAt (capAt id C t o site) n = some p) : resolveAt (capAt id C s o site) n = some p := by
  unfold capAt at h ⊢
  rw [resolveAt_restrict] at h ⊢
  cases hq : resolveAt (C.capture o site) n with
  | none => rw [hq] at h; cases h
  | some q =>
    rw [hq] at h
    have hk : inScopeAt id C s o site q = true := loc q hq
    simp only [Option.filter_some, hk, ↓reduceIte]
    simp only [Option.filter_some] at h
    split at h <;> simp_all

theorem supportAt_capAt_down {C : CaptureData Nat} {s t : ModuleCut Nat} (sub : Sub s t)
    {o : Placement} {site : ReadSite Nat} {k : Lean.Name} {p : Placement}
    (loc : ∀ q, supportAt (C.capture o site) k = some q → inScopeAt id C s o site q)
    (h : supportAt (capAt id C t o site) k = some p) : supportAt (capAt id C s o site) k = some p := by
  unfold capAt at h ⊢
  rw [supportAt_restrict] at h ⊢
  cases hq : supportAt (C.capture o site) k with
  | none => rw [hq] at h; cases h
  | some q =>
    rw [hq] at h
    have hk : inScopeAt id C s o site q = true := loc q hq
    simp only [Option.filter_some, hk, ↓reduceIte]
    simp only [Option.filter_some] at h
    split at h <;> simp_all

/-- Placed references at an introducing push and its image hold at any larger cuts, given the
source's locality on the used operands and spellings. -/
theorem RefsPlacedAt.lift {C : CaptureData Nat} {φ : Placement → Placement} {ρ : Reloc}
    {s s' t t' : ModuleCut Nat} (subS : Sub s s') (subT : Sub t t') {o o' : Placement}
    {site site' : ReadSite Nat} {ops : Nat → Prop} {spells : Lean.Name → Prop}
    (locR : ∀ n, ops n → ∀ q, resolveAt (C.capture o site) n = some q → inScopeAt id C s o site q)
    (locS : ∀ k, spells k → ∀ q, supportAt (C.capture o site) k = some q → inScopeAt id C s o site q)
    (h : RefsPlacedAt φ ρ (capAt id C s o site) (capAt id C t o' site') ops spells) :
    RefsPlacedAt φ ρ (capAt id C s' o site) (capAt id C t' o' site') ops spells where
  resolve hn hr := resolveAt_capAt_mono subT (h.resolve hn (resolveAt_capAt_down subS (locR _ hn) hr))
  support hs hr := supportAt_capAt_mono subT (h.support hs (supportAt_capAt_down subS (locS _ hs) hr))

/-- Along a virtual chain whose companions relocate their member rows by the file's `R`, each source
row has its placed row in the virtual cut: same safety, placed under `R`, its installed references
placed between the full cuts, and its quotient capture placed. -/
theorem virtual_forward {C : CaptureData Nat} {O : Origins Nat} {enc : Cells Nat → Cells Nat}
    {place : Placement → Placement} {R : Reloc} {σ v : ModuleCut Nat} (hv : VirtualOf id C enc place σ v)
    (reads : ∀ (σ₀ : ModuleCut Nat) (x : ModuleItem Nat) (v₀ : ModuleCut Nat) (y : ModuleItem Nat),
      VirtualOf id C enc place (σ₀.push x) (v₀.push y) → (σ₀.push x).IsPrefix σ →
      (v₀.push y).IsPrefix v → ItemReads C O place σ₀ x v₀ y)
    (relocR : ∀ σ₀ x v₀ y h p q, ∀ r ∈ x.rows id, (reads σ₀ x v₀ y h p q).reloc r = R)
    (loc : SourceLocal C σ) :
    ∀ r ∈ σ.rows id, ∃ r' ∈ v.rows id, r'.occ = place r.occ ∧ r'.safeRecord = r.safeRecord ∧
      RowPlaced r.cells r'.cells R r.row r'.row ∧
      (∀ site, RowReadSite.InRow r.row site →
        RefsPlacedAt place R (capAt id C σ r.occ (.installed site))
          (capAt id C v r'.occ (.installed (RowReadSite.reloc R site))) (RowOperand r) (RowSpelling r)) ∧
      (∀ tag, r.row.kind = .quotient tag → CapturePlaced C place r.occ (place r.occ)) := by
  have push : ∀ {σ₀ v₀ : ModuleCut Nat} {x y : ModuleItem Nat}
      (hstep : VirtualOf id C enc place (σ₀.push x) (v₀.push y)) (pσ : (σ₀.push x).IsPrefix σ)
      (pv : (v₀.push y).IsPrefix v),
      (∀ r ∈ σ₀.rows id, ∃ r' ∈ v₀.rows id, r'.occ = place r.occ ∧ r'.safeRecord = r.safeRecord ∧
        RowPlaced r.cells r'.cells R r.row r'.row ∧
        (∀ site, RowReadSite.InRow r.row site →
          RefsPlacedAt place R (capAt id C σ r.occ (.installed site))
            (capAt id C v r'.occ (.installed (RowReadSite.reloc R site))) (RowOperand r) (RowSpelling r)) ∧
        (∀ tag, r.row.kind = .quotient tag → CapturePlaced C place r.occ (place r.occ))) →
      ∀ r ∈ (σ₀.push x).rows id, ∃ r' ∈ (v₀.push y).rows id, r'.occ = place r.occ ∧
        r'.safeRecord = r.safeRecord ∧ RowPlaced r.cells r'.cells R r.row r'.row ∧
        (∀ site, RowReadSite.InRow r.row site →
          RefsPlacedAt place R (capAt id C σ r.occ (.installed site))
            (capAt id C v r'.occ (.installed (RowReadSite.reloc R site))) (RowOperand r) (RowSpelling r)) ∧
        (∀ tag, r.row.kind = .quotient tag → CapturePlaced C place r.occ (place r.occ)) := by
    intro σ₀ v₀ x y hstep pσ pv ih r hr
    rcases List.mem_append.mp hr with old | new
    · obtain ⟨r', hr', e⟩ := ih r old
      exact ⟨r', List.mem_append_left _ hr', e⟩
    · let rd := reads σ₀ x v₀ y hstep pσ pv
      have hR := relocR σ₀ x v₀ y hstep pσ pv r new
      obtain ⟨r', hr', hocc, -, hsafe, -⟩ := rd.place.forward r new
      refine ⟨r', List.mem_append_right _ hr', hocc, hsafe, ?_, fun site hsite => ?_,
        fun tag hk => rd.capPlaced r new tag hk⟩
      · have := rd.rel r new r' hr' hocc
        rw [hR] at this
        exact this
      · have h := rd.refs r new r' hr' hocc site hsite
        rw [hR] at h
        obtain ⟨locR, locS⟩ := loc σ₀ x pσ r new site hsite
        exact RefsPlacedAt.lift pσ.sub pv.sub locR locS h
  have aux : ∀ {σ' v'}, VirtualOf id C enc place σ' v' → σ'.IsPrefix σ → v'.IsPrefix v →
      ∀ r ∈ σ'.rows id, ∃ r' ∈ v'.rows id, r'.occ = place r.occ ∧ r'.safeRecord = r.safeRecord ∧
        RowPlaced r.cells r'.cells R r.row r'.row ∧
        (∀ site, RowReadSite.InRow r.row site →
          RefsPlacedAt place R (capAt id C σ r.occ (.installed site))
            (capAt id C v r'.occ (.installed (RowReadSite.reloc R site))) (RowOperand r) (RowSpelling r)) ∧
        (∀ tag, r.row.kind = .quotient tag → CapturePlaced C place r.occ (place r.occ)) := by
    intro σ' v' hv'
    induction hv' with
    | root => intro _ _ r hr; cases hr
    | submitted hpred a b c d e ih =>
      intro pσ pv; exact push (.submitted hpred a b c d e) pσ pv (ih pσ.of_push pv.of_push)
    | placed hpred a b c d e ih =>
      intro pσ pv; exact push (.placed hpred a b c d e) pσ pv (ih pσ.of_push pv.of_push)
    | replay hpred a b ih =>
      intro pσ pv; exact push (.replay hpred a b) pσ pv (ih pσ.of_push pv.of_push)
  exact aux hv (.refl σ) (.refl v)

end Leap.ImageTheory
