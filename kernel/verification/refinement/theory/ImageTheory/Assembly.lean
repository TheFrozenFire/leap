module

public import ImageTheory.Compose
public import ImageTheory.Coherence
public import ModuleTheory.FirstRow

/-!
# The transport hypotheses at a virtual push (B1)

From a virtual push's selected evidence read from its origin's home (`PushEvidence.fromHome`) and the
facts of an invariant diagram, the hypotheses of R and of B1d at the push: the home's facts from its
well-formedness and the invariant, the morphism from the home's predecessor from coherence (B4), the
target's facts from its well-formedness and quotient uniqueness, and the item reads and record leg
from the evidence. The reserved sites of the
target and the target's block step are the two bridges the statement names.
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory Leap.EndStatement Metalean Metalean.Checker.Value Layered.Check

/-- A placement of a pushed item into a pushed item, whose new rows all stand at placed rows of the
source item, places the earlier cut into the earlier cut. -/
theorem embed_pred {O : Origins Nat} {s₀ s : ModuleCut Nat} {x₀ x : ModuleItem Nat}
    {φ : Placement → Placement} (embed : OriginEmbedding id O (s₀.push x₀) (s.push x) φ)
    (backward : ∀ r' ∈ x.rows id, ∃ r ∈ x₀.rows id, r'.occ = φ r.occ ∧ r'.safeRecord = r.safeRecord)
    (inj : OrgInj id O (s₀.push x₀)) (nodup : (((s₀.push x₀).rows id).map (·.occ)).Nodup) :
    OriginEmbedding id O s₀ s φ := by
  intro o ho
  have ho' : o ∈ ((s₀.push x₀).rows id).map (·.occ) := occ_push_left ho
  obtain ⟨hm, horg⟩ := embed o ho'
  refine ⟨?_, horg⟩
  rw [ModuleCut.rows, List.map_append] at hm
  rcases List.mem_append.mp hm with h | h
  · exact h
  · exfalso
    obtain ⟨r', hr', hocc'⟩ := List.mem_map.mp h
    obtain ⟨r, hr, hocc, -⟩ := backward r' hr'
    have hrin : r.occ ∈ ((s₀.push x₀).rows id).map (·.occ) := occ_push_right (List.mem_map_of_mem hr)
    have same : o = r.occ := inj ho' hrin
      (horg.symm.trans ((congrArg O.org (hocc'.symm.trans hocc)).trans (embed r.occ hrin).2))
    rw [ModuleCut.rows, List.map_append] at nodup
    exact (List.nodup_append.mp nodup).2.2 o ho r.occ (List.mem_map_of_mem hr) same

/-- The reserved sites of a virtual push, the first bridge of B1: for every placement of the push
from its origin's home with its morphism from the home's predecessor, the transported coupling's
reserved sites. -/
def ReservedBridge (D : TDiagramM) (C : CaptureData Nat) (O : Origins Nat) (v₀ : ModuleCut Nat)
    (y : ModuleItem Nat) (ht₀ : D.inDom v₀) : Prop :=
  ∀ (h₀ : D.inDom (O.home₀ (O.orgRec y))) (h₁ : D.inDom (O.home₁ (O.orgRec y))) (φ : Placement → Placement)
    (m : WMor (D.world _ h₀) (D.world v₀ ht₀) φ),
    OriginEmbedding id O (O.home₁ (O.orgRec y)) (v₀.push y) φ →
    ∀ (exts : (D.world _ h₀).E.as ⟶ (D.world _ h₁).E.as)
      (addeds : List (Placement × RoleCoord (ζ := (D.world _ h₁).ζ))) (Wt₁ : TWorld)
      (extt : (D.world v₀ ht₀).E.as ⟶ Wt₁.E.as) (m₁ : WMor (D.world _ h₁) Wt₁ φ),
      BindingsExtendT (D.world _ h₀) (D.world _ h₁) exts addeds → ExtAt m exts addeds Wt₁ extt m₁ →
      ∀ o site, Demanded id C (v₀.push y) o site →
      (Demanded id C v₀ o site ∧ ∀ k ∈ ModuleTheory.reservedNames,
      (TWorld.chkAt Wt₁ (capAt id C (v₀.push y) o site)).support k =
      (TWorld.chkAt (D.world v₀ ht₀) (capAt id C v₀ o site)).support k) ∨
      (∃ o₀ site₀, Demanded id C (O.home₁ (O.orgRec y)) o₀ site₀ ∧ ∀ k ∈ ModuleTheory.reservedNames,
      (TWorld.chkAt Wt₁ (capAt id C (v₀.push y) o site)).support k =
      ((TWorld.chkAt (D.world _ h₁) (capAt id C (O.home₁ (O.orgRec y)) o₀ site₀)).support k).map φ) ∨
      Reserved Wt₁ (TWorld.chkAt Wt₁ (capAt id C (v₀.push y) o site))

/-- The block step at a virtual push, the second bridge of B1: for every placement of the push from its
origin's home with its morphism from the home's predecessor, and every safe block record retained at
the home with a retained counterpart in the push, the home's block step transported to the push. -/
def BlockBridge (fullInd : Bool) (C : CaptureData Nat) (O : Origins Nat) (D : TDiagramM)
    (v₀ : ModuleCut Nat) (y : ModuleItem Nat) (ht₀ : D.inDom v₀) : Prop :=
  ∀ (h₀ : D.inDom (O.home₀ (O.orgRec y))) (h₁ : D.inDom (O.home₁ (O.orgRec y))) (φ : Placement → Placement)
    (m : WMor (D.world _ h₀) (D.world v₀ ht₀) φ) q occ sites keep q' occ' sites' (ρ : Reloc),
    RetainedAt (O.homeItem (O.orgRec y)) q occ sites keep → RetainedAt y q' occ' sites' keep →
    ∀ (exts : (D.world _ h₀).E.as ⟶ (D.world _ h₁).E.as)
      (addeds : List (Placement × RoleCoord (ζ := (D.world _ h₁).ζ))),
      BindingsExtendT (D.world _ h₀) (D.world _ h₁) exts addeds →
      ∀ params types, q.submittedSafe = true → q.submitted = .block params types →
        StepBlockC id fullInd (moduleBlockReads C (O.home₀ (O.orgRec y)) (O.home₁ (O.orgRec y)) occ
          q.before params types (D.world _ h₀) (D.world _ h₁)) q.before q.after q.rows params types →
        ∃ Wt₁, Ext m exts addeds Wt₁ ∧ EnvWF Wt₁.E ∧
          StepBlockC id fullInd (moduleBlockReads C v₀ (v₀.push y) occ' q'.before params
            (types.map (SubmittedFormer.reloc ρ)) (D.world v₀ ht₀) Wt₁)
            q'.before q'.after q'.rows params (types.map (SubmittedFormer.reloc ρ))

/-- B1, the transport hypotheses at a virtual push: from the push's selected evidence, the origin
embedding of the source push into it, the home's and the target's well-formedness, the target's
quotient uniqueness, and the two bridges, the hypotheses of R and, on the record-consuming route, the
record target of B1d. -/
theorem transport_virtual {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {sel : ImageSelection}
    {D : TDiagramM} (inv : Inv fullInd C O (ImageBase C O sel) D) (hc : Coherent D O)
    {place : Placement → Placement} {σ₀ v₀ : ModuleCut Nat} {x y : ModuleItem Nat}
    (ht₀ : D.inDom v₀) (hx : D.inDom (σ₀.push x))
    (ev : PushEvidence fullInd C O D place σ₀ x v₀ y)
    (oeV : OriginEmbedding id O (σ₀.push x) (v₀.push y) place)
    (wfH : CutWF id C (O.home₁ (O.orgRec y))) (wfT : CutWF id C (v₀.push y))
    (quotUnique : QuotUniqueAt id C (v₀.push y))
    (reserved : ReservedBridge D C O v₀ y ht₀) (block : BlockBridge fullInd C O D v₀ y ht₀) :
    ∃ ready : TransportReady D C O v₀ y ht₀,
      (∀ b, y = .replay b → C.qualifiedReplay b = true) →
        RecordTargetPlaced fullInd C O D y ht₀ ready.h₀ ready.h₁ ready.m := by
  have origin := ev.companion.origin
  have certified := ev.certified
  have params := ev.companion.params
  obtain ⟨φ, embed, ⟨reads⟩, rec⟩ := ev.fromHome oeV
  obtain ⟨h₀x, h₁x, -⟩ := hc.home σ₀ x hx
  have h₀ : D.inDom (O.home₀ (O.orgRec y)) := by rw [origin]; exact h₀x
  have h₁ : D.inDom (O.home₁ (O.orgRec y)) := by rw [origin]; exact h₁x
  have wfH' : CutWF id C ((O.home₀ (O.orgRec y)).push (O.homeItem (O.orgRec y))) := wfH
  have oe₀ : OriginEmbedding id O (O.home₀ (O.orgRec y)) v₀ φ :=
    embed_pred embed reads.place.backward (inv.orgInj _ h₁) wfH'.rowsWF.1
  obtain ⟨m⟩ := coherence_image inv hc _ _ le_rfl h₀ v₀ ht₀ φ oe₀
  have catT₀ : CatOKM v₀ (D.world v₀ ht₀) := (inv.«ok» v₀ ht₀).1.2.2.1
  refine ⟨⟨h₀, h₁, (by rw [origin]; exact certified), φ, m, embed, reads.place, wfH'.rowsWF, wfT.rowsWF,
    wfH'.quotMatch, quotUnique, wfT.quotMatch,
    fun q occ sites keep hret sig k hs hq => memberRow_of_wf wfH' hret hs hq, reads.capPlaced,
    fun r hr => wfH'.cells r (List.mem_append_right _ hr), wfT.cells, params, reads.reloc, reads.rel,
    reads.refs, reads.axiomSites, reserved h₀ h₁ φ m embed⟩, fun consumes => ?_⟩
  obtain ⟨q, occ, sites, keep, ops, ⟨hret, step, bind⟩, qy, occy, sitesy, ρ, hrety, leg⟩ :=
    rec consumes h₀ h₁
  obtain ⟨ls, ld, lf, lo, lsig, lval, lq⟩ := leg
  refine ⟨q, occ, sites, keep, hret, step, qy, occy, sitesy, ρ, hrety, ls, ld, lf, lo, ?_, lsig, lval,
    fun hs sig k hq => ⟨(lq hs sig k hq).1, ops, bind hs sig k hq, (lq hs sig k hq).2⟩,
    fun exts addeds hb => block h₀ h₁ φ m q occ sites keep qy occy sitesy ρ hret hrety exts addeds hb⟩
  intro hs sig hsig
  obtain ⟨r₀, hr₀, hocc₀⟩ := firstRow_of_wf wfH' hret hs hsig
  obtain ⟨r', hr', hocc', -⟩ := reads.place.forward r₀ hr₀
  cases hco : (D.world v₀ ht₀).coord (φ (occ 0)) with
  | none => rfl
  | some rc =>
    exfalso
    have hin := catT₀.occ hco
    have nd := wfT.rowsWF.1
    rw [ModuleCut.rows, List.map_append] at nd
    exact (List.nodup_append.mp nd).2.2 _ hin _ (List.mem_map_of_mem hr') (by rw [hocc', hocc₀])

end Leap.ImageTheory
