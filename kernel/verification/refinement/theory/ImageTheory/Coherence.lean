module

public import ImageTheory.Chain
public import ImageTheory.Inverse

/-!
# Coherence at initial bases (B4, base cases)

A morphism out of a thaw base is a morphism out of its producer, whose world it is. A morphism out of
a file base is a morphism out of the representative's presentation composed with the inverse of the
placement's world morphism (B1b): the placement's head map is onto the base's heads, and every bound
placement of the base is the placement of exactly one row of the source.
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory Metalean Metalean.Checker.Value Layered.Check

open Classical in
/-- The inverse of a file placement on the base's rows: the source row placed at each base row. -/
noncomputable def FilePlacement.back {C : CaptureData Nat} {O : Origins Nat} {D : TDiagramM}
    {hS pres h : ModuleCut Nat} {Ws W : TWorld} (p : FilePlacement C O D hS pres h Ws W)
    (o : Placement) : Placement :=
  if e : ∃ r ∈ hS.rows id, p.place r.occ = o then e.choose.occ else o

theorem FilePlacement.back_place {C : CaptureData Nat} {O : Origins Nat} {D : TDiagramM}
    {hS pres h : ModuleCut Nat} {Ws W : TWorld} (p : FilePlacement C O D hS pres h Ws W)
    {r : PlacedRow Nat} (hr : r ∈ hS.rows id) : p.back (p.place r.occ) = r.occ := by
  have e : ∃ r' ∈ hS.rows id, p.place r'.occ = p.place r.occ := ⟨r, hr, rfl⟩
  unfold FilePlacement.back
  rw [dite_eq_left_of_eq_true (eq_true e)]
  exact p.injective (List.mem_map_of_mem e.choose_spec.1) (List.mem_map_of_mem hr) e.choose_spec.2

/-- B1b at a file base: the placement's world morphism has an inverse over `back`. -/
theorem FilePlacement.inverse {C : CaptureData Nat} {O : Origins Nat} {D : TDiagramM}
    {hS pres h : ModuleCut Nat} {Ws W : TWorld} (p : FilePlacement C O D hS pres h Ws W)
    (cat : CatOKM h W) : Nonempty (WMor W Ws p.back) := by
  refine ⟨wmorInverse p.map p.ontoHeads p.back fun o rc hc => ?_⟩
  have ho := cat.occ hc
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp ho
  obtain ⟨r, hr, hocc⟩ := p.onto r' hr'
  rw [hocc, p.back_place hr]
  have roles := p.roles r hr
  rw [← hocc, hc] at roles
  obtain ⟨rc₀, h₀, -⟩ := Option.map_eq_some_iff.mp roles.symm
  exact ⟨⟨rc₀, h₀⟩, rfl⟩

/-- B4 at a thaw base: a morphism out of its producer is one out of the thaw. -/
theorem thaw_base_wmor {C : CaptureData Nat} {O : Origins Nat} {sel : ImageSelection} {D : TDiagramM}
    {e t f i : Nat} {rs : List (PlacedRow Nat)} (hh : D.inDom (.thawBase e t f i rs))
    (base : ImageBase C O sel D (.thawBase e t f i rs) hh) {Wt : TWorld} {φ : Placement → Placement}
    (m : ∀ hw : D.inDom (sel.producer (.thawBase e t f i rs)), WMor (D.world _ hw) Wt φ) :
    Nonempty (WMor (D.world _ hh) Wt φ) := by
  obtain ⟨hw, hworld, -, -⟩ := base
  rw [hworld]
  exact ⟨m hw⟩

/-- B4 at a file base: a morphism out of the representative's presentation, composed with the
inverse of its placement, is one out of the file base. -/
theorem file_base_wmor {C : CaptureData Nat} {O : Origins Nat} {D : TDiagramM}
    {e a : Nat} {rs : List (PlacedRow Nat)} (hh : D.inDom (.fileBase e a rs))
    (cat : CatOKM (.fileBase e a rs) (D.world _ hh)) {rep : SourceNode} (hhP : D.inDom rep.presentation)
    (p : FilePlacement C O D rep.cut rep.presentation (.fileBase e a rs) (D.world _ hhP) (D.world _ hh))
    {Wt : TWorld} {φ : Placement → Placement} (n : WMor (D.world _ hhP) Wt φ) :
    Nonempty (WMor (D.world _ hh) Wt (φ ∘ p.back)) := by
  obtain ⟨inv⟩ := p.inverse cat
  exact ⟨n.comp inv⟩

/-- B4: in an invariant diagram whose initial bases take the image base case, from every cut, whatever
its base, into every cut that begins at a fresh input, a morphism over each origin embedding. By
strong induction on the rank of the cut's base and, at one rank, on the cut: a fresh base is the
private seed, a thaw goes to its producer (earlier in the rank), a file base goes through the
inverse of the representative's placement to its presentation (C1, which begins at a fresh input),
and a pushed item is C1's step. -/
theorem coherence_image {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {sel : ImageSelection}
    {D : TDiagramM} (inv : Inv fullInd C O (ImageBase C O sel) D) (hc : Coherent D O) :
    ∀ (n : Nat) (u : ModuleCut Nat), sel.rank u.root ≤ n → ∀ (hu : D.inDom u) (t : ModuleCut Nat)
      (ht : D.inDom t) {e' : Nat}, t.root = .fresh e' → ∀ φ, OriginEmbedding id O u t φ →
      Nonempty (WMor (D.world u hu) (D.world t ht) φ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro u
  induction u with
  | fresh e =>
    intro _ hu t ht _ _ φ _
    rw [inv.fresh e hu]
    exact ⟨WMor.fromFresh (hc.cat t ht) φ⟩
  | fileBase e a rs =>
    intro _ hu t ht e' troot φ oe
    have base : ImageBase C O sel D (.fileBase e a rs) hu := (inv.«ok» _ hu).1.1
    obtain ⟨placed, ⟨rep, rest, hnodes, hhP, p, -, -⟩, -⟩ := base
    obtain ⟨-, -, -, rowsP, -⟩ := placed rep (by rw [hnodes]; exact List.mem_cons_self ..)
    obtain ⟨eP, rootP⟩ := p.chain.rooted
    have oeP : OriginEmbedding id O rep.presentation t (φ ∘ p.place) := by
      intro o ho
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ((rowsP.occ id o).mp ho)
      obtain ⟨r', hr', hocc, -, -⟩ := p.records r hr
      obtain ⟨hmem, horg⟩ := oe (p.place r.occ) (hocc ▸ List.mem_map_of_mem hr')
      exact ⟨hmem, horg.trans (p.origin r hr)⟩
    obtain ⟨nP⟩ := coherence hc inv.fresh rep.presentation hhP rootP t ht troot _ oeP
    obtain ⟨m⟩ := file_base_wmor hu (inv.«ok» _ hu).1.2.2.1 hhP p nP
    refine ⟨m.congr fun o rc hco => ?_⟩
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp (((inv.«ok» _ hu).1.2.2.1).occ hco)
    obtain ⟨r, hr, hocc⟩ := p.onto r' hr'
    simp only [Function.comp, hocc, p.back_place hr]
  | thawBase e t' f i rs =>
    intro hrank hu t ht e' troot φ oe
    have base : ImageBase C O sel D (.thawBase e t' f i rs) hu := (inv.«ok» _ hu).1.1
    obtain ⟨hw, hworld, rows, -, rankLt⟩ := base
    have oeW : OriginEmbedding id O (sel.producer (.thawBase e t' f i rs)) t φ := by
      intro o ho
      exact oe o (by rw [rows] at ho; exact ho)
    rw [hworld]
    exact ihn _ (lt_of_lt_of_le rankLt hrank) _ le_rfl hw t ht troot φ oeW
  | push u₀ y ih =>
    intro hrank hu t ht e' troot φ oe
    obtain ⟨n₀⟩ := ih hrank (D.closed hu) t ht troot φ (oe.mono (fun _ h => occ_push_left h) (fun _ h => h))
    exact coherence_step hc hu ht oe n₀ fun h₁ r hr p hp horg =>
      home_reach hc ht troot _ h₁ hr hp horg

end Leap.ImageTheory
