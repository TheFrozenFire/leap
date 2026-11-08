import Proof.Nbe.StructuralNames
import Proof.Nbe.Evaluation
import Proof.Nbe.NeedsBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxHeartbeats 2000000

/-- A successful declaration view returns the world's declaration with the same kind. -/
theorem StructuralWorldMatches.string_decl {W names self view n d} (hm : StructuralWorldMatches W names self)
    (hv : nbe.Engine.view self = ok view) (hd : nbe.View.decl view n = ok (.Ok d)) :
    ∃ di, W.decl n = some di ∧ di.kind = d.kind := by
  cases Result.ok_injective hv
  replace hd := view_decl_get hd
  unfold env.Environment.get at hd
  obtain ⟨decls, hdecls, hd⟩ := bind_eq_ok hd
  simp only [lift, alloc.sync.Arc.deref] at hdecls
  cases Result.ok_injective hdecls
  obtain ⟨raw, hraw, hd⟩ := bind_eq_ok hd
  change Spec.lookupDecl self.env n = ok raw at hraw
  rcases hm.decls n with ⟨d', di, hr, hdi, hread⟩ | ⟨hr, hnone⟩
  · rw [hr] at hraw
    cases Result.ok_injective hraw
    obtain ⟨mapped, hmap, hd⟩ := bind_eq_ok hd
    simp [core.option.Option.map,
      alloc.sync.AsRefArcT.as_ref.Insts.CoreOpsFunctionFnOnceTupleShared0ArcShared0T.call_once] at hmap
    subst mapped
    have he : d' = d := by simpa [core.option.Option.ok_or_else] using hd
    subst d'
    exact ⟨di, hdi, hread.kind⟩
  · rw [hr] at hraw
    cases Result.ok_injective hraw
    obtain ⟨mapped, hmap, hd⟩ := bind_eq_ok hd
    have he : mapped = none := by simpa [core.option.Option.map] using hmap.symm
    subst mapped
    unfold core.option.Option.ok_or_else at hd
    obtain ⟨err, he, hd⟩ := bind_eq_ok hd
    cases Result.ok_injective hd

/-- A successful known-name lookup is the world's declared known constant. -/
theorem StructuralWorldMatches.string_known {W names self view opt what n}
    (hm : StructuralWorldMatches W names self) (hv : nbe.Engine.view self = ok view)
    (h : nbe.View.impl.known view opt what = ok (.Ok n)) : W.Known opt n := by
  unfold nbe.View.impl.known at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases opt with
  | none =>
    unfold core.option.Option.ok_or_else at hr
    obtain ⟨err, he, hr⟩ := bind_eq_ok hr
    cases Result.ok_injective hr
    obtain ⟨err', he', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  | some declName =>
    have hr' : r = .Ok declName := by simpa [core.option.Option.ok_or_else] using (Result.ok_injective hr).symm
    subst r
    obtain ⟨decl, hd, h⟩ := bind_eq_ok h
    cases decl with
    | Err err => cases Result.ok_injective h
    | Ok d =>
      cases Result.ok_injective h
      obtain ⟨di, hdi, hk⟩ := hm.string_decl hv hd
      exact ⟨rfl, by rw [hdi]; rfl⟩

/-- Looking up string constructors is read-only, and every successful name is known and declared. -/
theorem string_parts_spec {W names self out} (hm : StructuralWorldMatches W names self)
    (h : nbe.Engine.string_parts self = ok out) : out.2 = self ∧
    ∀ ch ni co cn ol, out.1 = .Ok (ch, ni, co, cn, ol) →
      W.Known W.known.char_ ch ∧ W.Known W.known.list_nil ni ∧
      W.Known W.known.list_cons co ∧ W.Known W.known.char_of_nat cn ∧
      W.Known W.known.string_of_list ol := by
  unfold nbe.Engine.string_parts at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
  cases r0 with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨rfl, fun _ _ _ _ _ he => by cases he⟩
  | Ok n0 =>
      obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
      cases r1 with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨rfl, fun _ _ _ _ _ he => by cases he⟩
      | Ok n1 =>
        obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        cases r2 with
        | Err err =>
          cases Result.ok_injective h
          exact ⟨rfl, fun _ _ _ _ _ he => by cases he⟩
        | Ok n2 =>
          obtain ⟨r3, hr3, h⟩ := bind_eq_ok h
          cases r3 with
          | Err err =>
            cases Result.ok_injective h
            exact ⟨rfl, fun _ _ _ _ _ he => by cases he⟩
          | Ok n3 =>
            obtain ⟨r4, hr4, h⟩ := bind_eq_ok h
            cases r4 with
            | Err err =>
              cases Result.ok_injective h
              exact ⟨rfl, fun _ _ _ _ _ he => by cases he⟩
            | Ok n4 =>
              cases Result.ok_injective h
              refine ⟨rfl, ?_⟩
              intro ch ni co cn ol he
              cases he
              rw [hm.known]
              exact ⟨hm.string_known hv hr0, hm.string_known hv1 hr1,
                hm.string_known hv1 hr2, hm.string_known hv1 hr3, hm.string_known hv1 hr4⟩

/-- A closed represented handle keeps its code, bound and usability as the store grows. -/
def ClosedHandle.grow {G G' R R' o v} (h : ClosedHandle G R o v)
    (hg : GhostExtends G G' R) (hx : StoreExtends R R') : ClosedHandle G' R' o v :=
  ⟨h.code, h.reads.mono hx, h.closed, by rw [hg.valOrigin h.reads]; exact h.origin⟩

/-- String-list construction state replays in the same scope after local-table growth. -/
def StringBuildState.grow {W check G G' Δ Δ' R R' o ch co cn li pa suffix}
    (h : StringBuildState W check G Δ R o ch co cn li pa suffix)
    (hg : GhostExtends G G' R) (hf : FrameGrows Δ Δ') (hx : StoreExtends R R') :
    StringBuildState W check G' Δ' R' o ch co cn li pa suffix where
  charName := h.charName
  consName := h.consName
  ofNatName := h.ofNatName
  knownChar := h.knownChar
  knownCons := h.knownCons
  knownOfNat := h.knownOfNat
  charVal := h.charVal.grow hg hx
  consVal := h.consVal.grow hg hx
  ofNatVal := h.ofNatVal.grow hg hx
  listVal := h.listVal.grow hg hx
  partialVal := h.partialVal.grow hg hx
  namedChar := h.namedChar
  namedCons := h.namedCons
  namedOfNat := h.namedOfNat
  consApply := by
    intro Δ'' hc ho hp hs
    exact (h.consApply.grow hg.locals) Δ'' hc ho
      (hp.trans hf.extends_.params) (hs.trans hf.scope)
  built := by
    intro Δ'' hc ho hp hs
    exact (h.built.grow hg.locals) Δ'' hc ho
      (hp.trans hf.extends_.params) (hs.trans hf.scope)

/-- Application of closed handles returns a closed handle and replayable application evidence. -/
theorem closed_apply {W names fs} (ih : CoreSpec W names fs)
    {G Δ self f a out o} (hinv : Inv W G Δ names self)
    (hf : ClosedHandle G (Rd.ofEngine names self) o f)
    (ha : ClosedHandle G (Rd.ofEngine names self) o a) (ho : o.Allows Δ)
    (hcall : Proof.Core.apply fs self f a = ok out) :
    EnginePost W names G Δ self out (fun Δ' G' R r =>
      ∃ hr : ClosedHandle G' R o r,
        AtOrigin G' o Δ' fun Δ'' => Derives W Δ'' (.apply hf.code ha.code hr.code)) := by
  have horigin : (G.pairOrigin f a).Refines o := LocalOrigin.Refines.join hf.origin ha.origin
  obtain ⟨G', Δ', hg, hframe, hi, hs, hq⟩ :=
    ih.apply self f a out hcall G Δ hf.code ha.code hinv hf.reads ha.reads
      (hf.closed _) (ha.closed _) (hf.origin _ ho) (ha.origin _ ho)
  refine ⟨G', Δ', hg, hframe, hi, hs, fun r hr => ?_⟩
  obtain ⟨b, hb, hsc, hu, hat⟩ := hq r hr
  exact ⟨⟨b, hb, fun k => hsc k ⟨hf.closed k, ha.closed k⟩, hu.trans horigin⟩,
    hat.restrict horigin⟩

/-- Naming a constant gives a closed handle usable at the caller's origin. -/
theorem named_closed {W names} (hnamed : NeedsBE.NamedSpec W names)
    {self n levels v self' G Δ us o} (hinv : Inv W G Δ names self)
    (hnm : ∃ nm, Spec.CNameReads self.env n nm)
    (hlevels : List.Forall₂ (Rd.ofEngine names self).LvlReads levels.val us)
    (hcall : nbe.Engine.named self n levels = ok (v, self')) :
    EnginePost W names G Δ self (.Ok v, self') (fun _ G' R r =>
      ∃ hr : ClosedHandle G' R o r, W.Named n us hr.code) := by
  obtain ⟨G', Δ', hg, hf, hi, hs, hq⟩ := hnamed _ _ _ _ _ hcall G Δ us hinv hnm hlevels
  refine ⟨G', Δ', hg, hf, hi, hs, fun r he => ?_⟩
  obtain ⟨a, ha, hc, ho, hn⟩ := hq r he
  exact ⟨⟨a, ha, hc, by rw [ho]; exact .independent _⟩, hn⟩

end Kernel.Proof.Nbe
