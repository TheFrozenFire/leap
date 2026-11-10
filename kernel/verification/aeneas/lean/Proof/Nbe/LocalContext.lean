import Proof.Nbe.Cache

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! ## Frames with more locals -/

/-- Frames with the same universe parameters whose local declarations persist.
Binder depth and checking scope do not affect a derivation. -/
structure FrameExtends (Δ Δ' : Ctx) : Prop where
  params : Δ'.params = Δ.params
  locals : ∀ i l, Δ.locals i = some l → Δ'.locals i = some l

theorem FrameExtends.refl (Δ : Ctx) : FrameExtends Δ Δ := ⟨rfl, fun _ _ h => h⟩

theorem FrameExtends.rescope {Δ Δ' : Ctx} (h : FrameExtends Δ Δ') (ps sc) :
    FrameExtends (Δ.rescope ps sc) (Δ'.rescope ps sc) := ⟨rfl, h.locals⟩

theorem FrameExtends.allows {Δ Δ' : Ctx} (h : FrameExtends Δ Δ') {u} (hu : Δ.Allows u) :
    Δ'.Allows u := by simpa only [Ctx.Allows, h.params] using hu

theorem FrameExtends.allowsIf {Δ Δ' : Ctx} (h : FrameExtends Δ Δ') {g : Grade} {u}
    (hu : g = .full → Δ.Allows u) : g = .full → Δ'.Allows u := fun hg => h.allows (hu hg)

theorem FrameExtends.checksIf {Δ Δ' : Ctx} (h : FrameExtends Δ Δ') {g : Grade} {d : DeclInfo}
    {us : List Lvl} (hu : g = .full → d.Safe ∧ ∀ u ∈ us, Δ.Allows u) :
    g = .full → d.Safe ∧ ∀ u ∈ us, Δ'.Allows u :=
  fun hg => ⟨(hu hg).1, fun u hm => h.allows ((hu hg).2 u hm)⟩

/-- Successful computations retain their exact result when existing locals are
preserved, at the same universe parameters. -/
theorem Derives.locals_mono {W Δ f} (h : Derives W Δ f) :
    ∀ {Δ'}, FrameExtends Δ Δ' → Derives W Δ' f := by
  induction h
  all_goals
    intro Δ' hx
    apply_case_rule Derives
  all_goals
    first
    | assumption
    | apply_hyp_to hx
    | apply_hyp_to (hx.rescope _ _)
    | exact hx.locals _ _ ‹_›
    | exact hx.allowsIf ‹_›
    | exact hx.checksIf ‹_›
    | exact hx.allows ‹_›
    | (intro hc; apply_hyp_to hc hx)

/-- Frames whose local declarations persist, at any universe parameters. -/
def LocalsExtend (Δ Δ' : Ctx) : Prop := ∀ i l, Δ.locals i = some l → Δ'.locals i = some l

/-- A judgment that does not consult the universe parameters in scope: every
form except full-grade typing and checked string literals. -/
def Form.Unscoped : Form → Prop
  | .infer g .. | .vtype g .. | .spine g .. | .headTy g .. | .stringType g .. => g = .io
  | .strList check .. => check = false
  | _ => True

theorem LocalsExtend.rescope {Δ Δ' : Ctx} (h : LocalsExtend Δ Δ') (ps sc) :
    FrameExtends (Δ.rescope ps sc) (Δ'.rescope ps sc) := ⟨rfl, h⟩

/-- A judgment that does not consult the universe parameters in scope holds in
every frame whose locals extend the frame's, at any depth, scope and universe
parameters. Its full-grade checks were run in some checking scope and keep it. -/
theorem Derives.unscoped {W Δ f} (h : Derives W Δ f) :
    f.Unscoped → ∀ {Δ'}, LocalsExtend Δ Δ' → Derives W Δ' f := by
  induction h
  all_goals
    intro hu Δ' hx
    apply_case_rule Derives
  all_goals
    first
    | assumption
    | apply_hyp_to hu hx
    | apply_hyp_to trivial hx
    | apply_hyp_to rfl hx
    | (exfalso; simp [Form.Unscoped] at hu; done)
    | exact Derives.locals_mono ‹Derives W (Ctx.rescope _ _ _) _› (hx.rescope _ _)
    | exact hx _ _ ‹_›
    | (intro h; apply_hyp_to h trivial hx)
    | (intro h; simp only [Form.Unscoped] at hu; simp [h] at hu)

/-- A local table grows: every created local persists. -/
def LocalTable.Grows (T T' : LocalTable) : Prop := ∀ c i l, T c i = some l → T' c i = some l

/-- The current frame of a smaller table under a frame of a larger one. -/
def Ctx.restrictTo (Δ : Ctx) (T : LocalTable) : Ctx := { Δ with locals := T Δ.context }

/-- Evidence for the frames of a local table holds for the frames of every
larger table: a frame of the larger table has more locals than the frame of
the smaller one with the same identity. -/
theorem Evidence.grow {W T T' origin f} (hT : LocalTable.Grows T T') (h : Evidence W T origin f) :
    Evidence W T' origin f := by
  intro Δ hc ho
  have hd := h (Δ.restrictTo T) rfl (by cases origin <;> exact ho)
  refine hd.locals_mono ⟨rfl, fun i l hl => ?_⟩
  rw [hc]; exact hT _ _ _ hl

/-- Unordered conversion evidence persists when local tables grow. -/
theorem ConversionEvidence.grow {W T T' o a b} (h : ConversionEvidence W T o a b)
    (hT : LocalTable.Grows T T') : ConversionEvidence W T' o a b := by
  intro Δ hc ho
  have hd := h (Δ.restrictTo T) rfl (by cases o <;> exact ho)
  have hx : FrameExtends (Δ.restrictTo T) Δ := by
    refine ⟨rfl, fun i l hl => ?_⟩
    rw [hc]
    exact hT _ _ _ hl
  exact hd.imp (fun hh => hh.locals_mono hx) (fun hh => hh.locals_mono hx)

theorem ScopedEvidence.grow {W G G' origin stamp f} (hs : ∀ s ps, G.scopes s = some ps → G'.scopes s = some ps)
    (hT : LocalTable.Grows G.locals G'.locals) (h : ScopedEvidence W G origin stamp f) :
    ScopedEvidence W G' origin stamp f := by
  obtain ⟨ps, hp, hf⟩ := h
  refine ⟨ps, hs _ _ hp, fun Δ hc hps hsc ho => ?_⟩
  have hd := hf (Δ.restrictTo G.locals) rfl hps hsc (by cases origin <;> exact ho)
  refine hd.locals_mono ⟨rfl, fun i l hl => ?_⟩
  rw [hc]; exact hT _ _ _ hl

theorem InferEvidence.grow {W G G' origin stamp σ e τ}
    (hs : ∀ s ps, G.scopes s = some ps → G'.scopes s = some ps)
    (hT : LocalTable.Grows G.locals G'.locals) (h : InferEvidence W G origin stamp σ e τ) :
    InferEvidence W G' origin stamp σ e τ :=
  ⟨fun z => (h.1 z).grow hT, fun z => (h.2.1 z).grow hT, fun z a => (h.2.2 z a).grow hs hT⟩

/-- A derivation of an unscoped judgment in a current frame is evidence for
every current frame of its local context. -/
theorem Evidence.of_current {W T Δ f} (h : Derives W Δ f) (hu : f.Unscoped) (hc : Δ.Current T) :
    Evidence W T (.dependent Δ.context) f := by
  intro Δ' hc' ho
  refine h.unscoped hu fun i l hl => ?_
  have ho : Δ'.context = Δ.context := ho
  rw [hc', ho, ← hc]; exact hl

/-- Restricting to the frames of a more restrictive origin preserves evidence. -/
theorem Evidence.restrict {W T a b f} (ho : a.Refines b) (h : Evidence W T a f) : Evidence W T b f :=
  fun Δ hc hΔ => h Δ hc (ho Δ hΔ)

/-- Restricting an unordered comparison's origin preserves its actual direction. -/
theorem ConversionEvidence.restrict {W T a b x y} (h : ConversionEvidence W T a x y)
    (ho : a.Refines b) : ConversionEvidence W T b x y :=
  fun Δ hc hΔ => h Δ hc (ho Δ hΔ)

theorem ScopedEvidence.restrict {W G a b stamp f} (ho : a.Refines b)
    (h : ScopedEvidence W G a stamp f) : ScopedEvidence W G b stamp f := by
  obtain ⟨ps, hp, hf⟩ := h
  exact ⟨ps, hp, fun Δ hc hps hsc hΔ => hf Δ hc hps hsc (ho Δ hΔ)⟩

theorem InferEvidence.restrict {W G a b stamp σ e τ} (ho : a.Refines b)
    (h : InferEvidence W G a stamp σ e τ) :
    InferEvidence W G b stamp σ e τ :=
  ⟨fun z => (h.1 z).restrict ho, fun z => (h.2.1 z).restrict ho,
    fun hz ha => (h.2.2 hz ha).restrict ho⟩

/-- Frame extension preserves the actual derivation of a tag-variant check. -/
theorem VariantVTypeD.locals_mono {W frame frame' grade subject type}
    (checked : VariantVTypeD W frame grade subject type) (growth : FrameExtends frame frame') :
    VariantVTypeD W frame' grade subject type := by
  obtain ⟨actual, related, derived⟩ := checked
  exact ⟨actual, related, derived.locals_mono growth⟩

/-- Variant value-type memos replay when a local table grows. -/
theorem ValueTypingEvidence.grow {W T T' origin grade subject type}
    (growth : LocalTable.Grows T T') (checked : ValueTypingEvidence W T origin grade subject type) :
    ValueTypingEvidence W T' origin grade subject type := by
  intro frame current allowed
  have retained := checked (frame.restrictTo T) rfl (by cases origin <;> exact allowed)
  apply retained.locals_mono
  refine ⟨rfl, fun index declaration present => ?_⟩
  rw [current]
  exact growth _ _ _ present

/-- Scoped variant checks retain their original scope when ghost locals and issued scopes grow. -/
theorem ScopedValueTypingEvidence.grow {W} {G G' : Ghost} {origin stamp subject type}
    (scopes : ∀ scope parameters, G.scopes scope = some parameters → G'.scopes scope = some parameters)
    (growth : LocalTable.Grows G.locals G'.locals)
    (checked : ScopedValueTypingEvidence W G.locals G.scopes origin stamp subject type) :
    ScopedValueTypingEvidence W G'.locals G'.scopes origin stamp subject type := by
  obtain ⟨parameters, present, checked⟩ := checked
  refine ⟨parameters, scopes _ _ present, fun frame current params scope allowed => ?_⟩
  have retained := checked (frame.restrictTo G.locals) rfl params scope (by cases origin <;> exact allowed)
  apply retained.locals_mono
  refine ⟨rfl, fun index declaration present => ?_⟩
  rw [current]
  exact growth _ _ _ present

end Kernel.Proof.Nbe
