module

public import ModuleTheory.Coupling
public import ModuleTheory.Catalogue

/-!
# Cuts with the same rows

Image theory B1a (`cut_ext`): the module catalogue, coupling, quotient uniqueness and origin
injectivity read a cut only through which rows it has (with their placements, cells, flags and
captures, the captures being a function of the placement). Two cuts with the same rows satisfy
them alike; their item structure is not read.
-/

@[expose] public section

namespace Leap.ImageTheory

open Metalean Leap.SessionTheory Leap.ModuleTheory

variable {H : Type} (index : H → Nat) (C : CaptureData H)

theorem capAt_ext {h h' : ModuleCut H} (hr : ∀ r, r ∈ h.rows index ↔ r ∈ h'.rows index)
    (o : Placement) (site : ReadSite H) : capAt index C h o site = capAt index C h' o site := by
  have hocc : ∀ p, ((h.rows index).map (·.occ)).contains p = ((h'.rows index).map (·.occ)).contains p := by
    intro p
    rw [Bool.eq_iff_iff]
    simp only [List.contains_iff_mem, List.mem_map, hr]
  unfold capAt
  congr 1
  funext p
  simp only [inScopeAt, hocc p]

theorem quotCaptures_mem {h h' : ModuleCut H} (hr : ∀ r, r ∈ h.rows index ↔ r ∈ h'.rows index)
    (c : QuotCapture) : c ∈ h.quotCaptures index C ↔ c ∈ h'.quotCaptures index C := by
  simp only [ModuleCut.quotCaptures, List.mem_filterMap, hr]

theorem quotGroups_ext {l l' : List QuotCapture} (hm : ∀ c, c ∈ l ↔ c ∈ l') (W : TWorld) :
    QuotGroups l W ↔ QuotGroups l' W := by
  simp only [QuotGroups, hm]

theorem quotUnique_ext {l l' : List QuotCapture} (hm : ∀ c, c ∈ l ↔ c ∈ l') :
    QuotUnique l ↔ QuotUnique l' := by
  simp only [QuotUnique, hm]

theorem quotKind_ext {l l' : List QuotCapture} (hm : ∀ c, c ∈ l ↔ c ∈ l') (W : TWorld) :
    ModuleTheory.quotKind l W ↔ ModuleTheory.quotKind l' W := by
  simp only [ModuleTheory.quotKind, hm]

theorem rowReadsAt_ext {h h' : ModuleCut H} (hr : ∀ r, r ∈ h.rows index ↔ r ∈ h'.rows index)
    (W : TWorld) (wf : EnvWF W.E) (r : PlacedRow H) :
    RowReadsAt index C h W wf r ↔ RowReadsAt index C h' W wf r := by
  have hcap := funext fun o => funext fun site => capAt_ext index C hr o site
  unfold RowReadsAt
  rw [hcap]

/-- A read site other than an installed field. -/
def NotInstalled : ReadSite H → Prop
  | .installed _ => False
  | _ => True

/-- B1a, forward: a cut with the same rows is coupled in `W` when every read site it demands
beyond its installed fields is demanded by the source cut too, or is reserved directly. -/
theorem cutSemM_transfer {h h' : ModuleCut H} (hr : ∀ r, r ∈ h.rows index ↔ r ∈ h'.rows index)
    {W : TWorld}
    (hcov : ∀ o site, NotInstalled site → C.entryDemand h' o site →
      C.entryDemand h o site ∨ Reserved W (TWorld.chkAt W (capAt index C h' o site)))
    (S : CutSemM index C h W) : CutSemM index C h' W := by
  have hq := quotCaptures_mem index C hr
  refine ⟨fun wf r hm hs => (rowReadsAt_ext index C hr W wf r).mp (S.rows wf r ((hr r).mpr hm) hs),
    fun r ι η s c hm hc => S.ctorKind r η s c ((hr r).mpr hm) hc,
    (quotGroups_ext hq W).mp S.quotGroups, (quotKind_ext hq W).mp S.quotKind,
    fun o site hdem => ?_, S.propProj⟩
  by_cases hi : ∃ f, site = .installed f
  · obtain ⟨f, rfl⟩ := hi
    obtain ⟨r, hm, ho, hs⟩ := hdem
    exact capAt_ext index C hr o _ ▸ S.reserved o _ ⟨r, (hr r).mpr hm, ho, hs⟩
  · have hn : NotInstalled site := by
      cases site <;> simp_all [NotInstalled]
    have hdem' : C.entryDemand h' o site := by
      cases site <;> simp_all [Demanded]
    rcases hcov o site hn hdem' with hsrc | hres
    · have hsrc' : Demanded index C h o site := by
        cases site <;> simp_all [Demanded]
      exact capAt_ext index C hr o site ▸ S.reserved o site hsrc'
    · exact hres

/-- B1a, symmetric: cuts with the same rows whose read sites beyond installed fields are demanded
alike are coupled alike. -/
theorem cutSemM_ext {h h' : ModuleCut H} (hr : ∀ r, r ∈ h.rows index ↔ r ∈ h'.rows index)
    (hd : ∀ o site, NotInstalled site → (C.entryDemand h o site ↔ C.entryDemand h' o site))
    (W : TWorld) : CutSemM index C h W ↔ CutSemM index C h' W :=
  ⟨cutSemM_transfer index C hr fun o site hn hdem => .inl ((hd o site hn).mpr hdem),
    cutSemM_transfer index C (fun r => (hr r).symm) fun o site hn hdem => .inl ((hd o site hn).mp hdem)⟩

/-- B1a for quotient uniqueness. -/
theorem quotUniqueAt_ext {h h' : ModuleCut H} (hr : ∀ r, r ∈ h.rows index ↔ r ∈ h'.rows index) :
    QuotUniqueAt index C h ↔ QuotUniqueAt index C h' :=
  quotUnique_ext (quotCaptures_mem index C hr)

/-- B1a for origin injectivity. -/
theorem orgInj_ext (O : Origins H) {h h' : ModuleCut H}
    (hr : ∀ r, r ∈ h.rows index ↔ r ∈ h'.rows index) : OrgInj index O h ↔ OrgInj index O h' := by
  have hs : {o | o ∈ (h.rows index).map (·.occ)} = {o | o ∈ (h'.rows index).map (·.occ)} := by
    ext o; simp only [Set.mem_ofPred_eq, List.mem_map, hr]
  unfold OrgInj
  rw [hs]

/-- B1a for the module catalogue. -/
theorem catOKM_ext {h h' : ModuleCut Nat} (hr : ∀ r, r ∈ h.rows id ↔ r ∈ h'.rows id) (W : TWorld) :
    CatOKM h W ↔ CatOKM h' W := by
  have hs : ∀ o, o ∈ h.safeOccs id ↔ o ∈ h'.safeOccs id := by
    intro o; simp only [ModuleCut.safeOccs, List.mem_map, List.mem_filter, hr]
  exact ⟨fun ⟨d, r⟩ => ⟨fun o => (d o).trans (hs o), r⟩,
    fun ⟨d, r⟩ => ⟨fun o => (d o).trans (hs o).symm, r⟩⟩

end Leap.ImageTheory
