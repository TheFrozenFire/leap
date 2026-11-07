import Proof.Nbe.Cache

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

theorem LocalContext.Extends.refl (c : LocalContext) : c.Extends c :=
  ⟨rfl, fun _ _ h => h⟩

theorem LocalContext.Extends.trans {a b c : LocalContext}
    (hab : a.Extends b) (hbc : b.Extends c) : a.Extends c :=
  ⟨hbc.1.trans hab.1, fun i l h => hbc.2 i l (hab.2 i l h)⟩

@[simp] theorem LocalOrigin.allows_rescope (o : LocalOrigin) (Δ : Ctx) (ps sc) :
    o.Allows (Δ.rescope ps sc) ↔ o.Allows Δ := by cases o <;> rfl

theorem LocalOrigin.allows_creation (Δ : Ctx) :
    (LocalOrigin.dependent Δ.localContext).Allows Δ := LocalContext.Extends.refl _

/-- A reading may be used only where all of its dependent parts may be used. -/
def LocalOrigin.Refines (part whole : LocalOrigin) : Prop :=
  ∀ Δ, whole.Allows Δ → part.Allows Δ

theorem LocalOrigin.Refines.refl (o : LocalOrigin) : o.Refines o := fun _ h => h

theorem LocalOrigin.Refines.trans {a b c : LocalOrigin}
    (hab : a.Refines b) (hbc : b.Refines c) : a.Refines c := fun Δ h => hab Δ (hbc Δ h)

/-- A dependent part and its whole have one context identity. -/
theorem LocalOrigin.Refines.context {a b : LocalContext}
    (h : (LocalOrigin.dependent a).Refines (.dependent b)) : a.id = b.id := by
  have hb := h ⟨0, [], 0, b.locals, b.id⟩ (LocalContext.Extends.refl _)
  exact hb.1.symm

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
    | (intro h; simp only [Form.Unscoped] at hu; simp [h] at hu)

/-- A dependent evaluation certificate is obtained from an execution in its
creation context: evaluation observes locals but not rigid depth or scope. -/
theorem EvalEvidence.of_dependent {W Δ σ e a} (h : EvalD W Δ σ e a) :
    EvalEvidence W (.dependent Δ.localContext) σ e a :=
  fun _ ho => h.unscoped trivial ho.2

/-- Restricting frames to a later local-context snapshot preserves evidence. -/
theorem Evidence.restrict {W a b f} (ho : a.Refines b) (h : Evidence W a f) : Evidence W b f :=
  fun Δ hΔ => h Δ (ho Δ hΔ)

theorem ScopedEvidence.restrict {W scopes a b stamp f} (ho : a.Refines b)
    (h : ScopedEvidence W scopes a stamp f) : ScopedEvidence W scopes b stamp f := by
  obtain ⟨ps, hp, hf⟩ := h
  exact ⟨ps, hp, fun Δ hps hsc hΔ => hf Δ hps hsc (ho Δ hΔ)⟩

theorem InferEvidence.restrict {W scopes a b stamp σ e τ} (ho : a.Refines b)
    (h : InferEvidence W scopes a stamp σ e τ) :
    InferEvidence W scopes b stamp σ e τ :=
  ⟨fun z => (h.1 z).restrict ho, fun z => (h.2.1 z).restrict ho,
    fun hz ha => (h.2.2 hz ha).restrict ho⟩

theorem EvalEvidence.restrict {W a b σ e v} (ho : a.Refines b)
    (h : EvalEvidence W a σ e v) : EvalEvidence W b σ e v := Evidence.restrict ho h

theorem TypeEvidence.restrict {W a b v τ} (ho : a.Refines b)
    (h : TypeEvidence W a v τ) : TypeEvidence W b v τ := Evidence.restrict ho h

theorem DomainEvidence.restrict {W a b v D} (ho : a.Refines b)
    (h : DomainEvidence W a v D) : DomainEvidence W b v D := Evidence.restrict ho h

end Kernel.Proof.Nbe
