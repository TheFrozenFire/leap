import Proof.Nbe.Cache

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

theorem LocalContext.Extends.refl (c : LocalContext) : c.Extends c :=
  ⟨rfl, fun _ _ h => h⟩

theorem LocalContext.Extends.trans {a b c : LocalContext}
    (hab : a.Extends b) (hbc : b.Extends c) : a.Extends c :=
  ⟨hbc.1.trans hab.1, fun i l h => hbc.2 i l (hab.2 i l h)⟩

@[simp] theorem LocalOrigin.allows_under (o : LocalOrigin) (Δ : Ctx) :
    o.Allows Δ.under ↔ o.Allows Δ := by cases o <;> rfl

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

/-- Appending locals preserves successful evaluation with its exact result code. -/
theorem Evals.locals_mono {W Δ f} (h : Evals W Δ f) {Δ' : Ctx}
    (hl : ∀ i l, Δ.locals i = some l → Δ'.locals i = some l) : Evals W Δ' f := by
  induction h with
  | bound hn hv => exact .bound hn hv
  | free hn hc => exact .free hn (hl _ _ hc)
  | sort hn hu => exact .sort hn hu
  | const hn hu => exact .const hn hu
  | nat hn hk => exact .nat hn hk
  | str hn => exact .str hn
  | lam hn ha => exact .lam hn ha
  | pi hn ha => exact .pi hn ha
  | app hn _ _ _ ihf iha ihr => exact .app hn ihf iha ihr
  | letE hn _ _ ihv ihb => exact .letE hn ihv ihb
  | proj hn _ _ ihs ihp => exact .proj hn ihs ihp
  | beta _ ih => exact .beta ih
  | succLit hn => exact .succLit hn
  | neutralApp hs => exact .neutralApp hs
  | ctorProj hd hc hp hr => exact .ctorProj hd hc hp hr
  | neutralProj hs => exact .neutralProj hs

/-- A dependent evaluation certificate is obtained from an execution in its
creation context: evaluation observes locals but not rigid depth or scope. -/
theorem EvalEvidence.of_dependent {W Δ σ e a} (h : EvalD W Δ σ e a) :
    EvalEvidence W (.dependent Δ.localContext) σ e a :=
  fun _ ho _ => h.locals_mono ho.2

/-- Restricting frames to a later local-context snapshot preserves evidence. -/
theorem InferEvidence.restrict {W scopes a b stamp σ e τ} (ho : a.Refines b)
    (h : InferEvidence W scopes a stamp σ e τ) :
    InferEvidence W scopes b stamp σ e τ := by
  refine ⟨fun z Δ hΔ hb => h.1 z Δ (ho Δ hΔ) hb,
    fun z Δ hΔ hb => h.2.1 z Δ (ho Δ hΔ) hb, fun hz ha => ?_⟩
  obtain ⟨ps, hp, hf⟩ := h.2.2 hz ha
  exact ⟨ps, hp, fun Δ hps hsc hΔ hb => hf Δ hps hsc (ho Δ hΔ) hb⟩

theorem EvalEvidence.restrict {W a b σ e v} (ho : a.Refines b)
    (h : EvalEvidence W a σ e v) : EvalEvidence W b σ e v :=
  fun Δ hΔ hb => h Δ (ho Δ hΔ) hb

theorem TypeEvidence.restrict {W a b v τ} (ho : a.Refines b)
    (h : TypeEvidence W a v τ) : TypeEvidence W b v τ :=
  fun Δ hΔ hb => h Δ (ho Δ hΔ) hb

theorem DomainEvidence.restrict {W a b v D} (ho : a.Refines b)
    (h : DomainEvidence W a v D) : DomainEvidence W b v D :=
  fun Δ hΔ hb => h Δ (ho Δ hΔ) hb

/-- Frames at the same rigid depth with the same universe parameters, whose
local declarations persist. Checking scopes do not affect a derivation. -/
structure FrameExtends (Δ Δ' : Ctx) : Prop where
  depth : Δ'.depth = Δ.depth
  params : Δ'.params = Δ.params
  locals : ∀ i l, Δ.locals i = some l → Δ'.locals i = some l

theorem FrameExtends.under {Δ Δ' : Ctx} (h : FrameExtends Δ Δ') :
    FrameExtends Δ.under Δ'.under :=
  ⟨congrArg (· + 1) h.depth, h.params, h.locals⟩

theorem FrameExtends.rescope {Δ Δ' : Ctx} (h : FrameExtends Δ Δ') (ps sc) :
    FrameExtends (Δ.rescope ps sc) (Δ'.rescope ps sc) := ⟨h.depth, rfl, h.locals⟩

theorem FrameExtends.fresh {Δ Δ' : Ctx} (h : FrameExtends Δ Δ') (d) :
    Δ'.fresh d = Δ.fresh d := by simp only [Ctx.fresh, h.depth]

theorem FrameExtends.allows {Δ Δ' : Ctx} (h : FrameExtends Δ Δ') {u} (hu : Δ.Allows u) :
    Δ'.Allows u := by simpa only [Ctx.Allows, h.params] using hu

theorem FrameExtends.headTy {W Δ Δ' g h τ} (hx : FrameExtends Δ Δ')
    (ht : HeadTy W Δ g h τ) : HeadTy W Δ' g h τ := by
  cases h with
  | rigid => exact ht
  | loc => exact ht
  | const n us c =>
    obtain ⟨d, hd, hl, hg, he⟩ := ht
    exact ⟨d, hd, hl, fun h => ⟨(hg h).1, fun u hu => hx.allows ((hg h).2 u hu)⟩,
      he.locals_mono hx.locals⟩

theorem FrameExtends.piDom {W Δ Δ' P D} (hx : FrameExtends Δ Δ')
    (h : PiDom W Δ P D) : PiDom W Δ' P D := by
  cases P <;> simp only [PiDom] at h ⊢
  · exact h.locals_mono hx.locals
  · exact h

theorem FrameExtends.binder {W Δ Δ' σ a P A} (hx : FrameExtends Δ Δ')
    (h : (PiUses W P ∧ EvalD W Δ σ a A) ∨ (PiAvoids W P ∧ A = .unused)) :
    (PiUses W P ∧ EvalD W Δ' σ a A) ∨ (PiAvoids W P ∧ A = .unused) :=
  h.imp (fun h => ⟨h.1, h.2.locals_mono hx.locals⟩) id

/-- Successful typing computations retain their exact result when existing
locals are preserved, at the same rigid depth and universe parameters. -/
theorem Derives.locals_mono {W Δ f} (h : Derives W Δ f) :
    ∀ {Δ'}, FrameExtends Δ Δ' → Derives W Δ' f := by
  induction h with
  | bound hn hc _ ih => intro Δ' hx; exact .bound hn hc (ih hx)
  | free hn hl _ ih => intro Δ' hx; exact .free hn (hx.locals _ _ hl) (ih hx)
  | sort hn hl hg => intro Δ' hx; exact .sort hn hl (fun h => hx.allows (hg h))
  | const hn ha ht => intro Δ' hx; exact .const hn ha (hx.headTy ht)
  | natLit hn hk => intro Δ' _; exact .natLit hn hk
  | strLit hn hk hg => intro Δ' _; exact .strLit hn hk hg
  | appIO hn _ hw hp hb _ iht ihi =>
    intro Δ' hx; exact .appIO hn (iht hx) hw hp (hx.binder hb) (ihi hx)
  | appFull hn _ hw hp hd _ hcv hb _ iht iha ihi =>
    intro Δ' hx
    exact .appFull hn (iht hx) hw hp (hx.piDom hd) (iha hx) hcv (hx.binder hb) (ihi hx)
  | lamIO hn hd ha => intro Δ' hx; exact .lamIO hn (hd.locals_mono hx.locals) ha
  | lamFull hn _ hs hd _ ha ihd ihb =>
    intro Δ' hx
    exact .lamFull hn (ihd hx) hs (hd.locals_mono hx.locals)
      (by simpa only [hx.fresh] using ihb hx.under) ha
  | pi hn _ hs hd _ hs' ihd ihb =>
    intro Δ' hx
    exact .pi hn (ihd hx) hs (hd.locals_mono hx.locals)
      (by simpa only [hx.fresh] using ihb hx.under) hs'
  | letIO hn hv _ ih => intro Δ' hx; exact .letIO hn (hv.locals_mono hx.locals) (ih hx)
  | letFull hn _ hs _ ht hcv hv _ iht ihv ihb =>
    intro Δ' hx
    exact .letFull hn (iht hx) hs (ihv hx) (ht.locals_mono hx.locals) hcv
      (hv.locals_mono hx.locals) (ihb hx)
  | proj hn _ hv hp ih => intro Δ' hx; exact .proj hn (ih hx) (hv.locals_mono hx.locals) hp
  | ioOfFull _ ih => intro Δ' hx; exact .ioOfFull (ih (hx.rescope _ _))
  | vSortIO => intro Δ' _; exact .vSortIO
  | vSortFull h => intro Δ' hx; exact .vSortFull (hx.allows h)
  | vNat hk => intro Δ' _; exact .vNat hk
  | vStr hk hg => intro Δ' _; exact .vStr hk hg
  | vLamIO hd => intro Δ' hx; exact .vLamIO (hd.locals_mono hx.locals)
  | vLamFull _ hs hd _ ihd ihb =>
    intro Δ' hx
    exact .vLamFull (ihd hx) hs (hd.locals_mono hx.locals)
      (by simpa only [hx.fresh] using ihb hx.under)
  | vPiIO hp _ ih => intro Δ' hx; exact .vPiIO hp (ih hx)
  | vPiFull _ hs hd _ hs' ihd ihb =>
    intro Δ' hx
    exact .vPiFull (ihd hx) hs (hd.locals_mono hx.locals)
      (by simpa only [hx.fresh] using ihb hx.under) hs'
  | vLamTypeFull _ hs _ _ hs' ihd ihi ihb =>
    intro Δ' hx
    exact .vLamTypeFull (ihd hx) hs (by simpa only [hx.fresh] using ihi hx.under)
      (ihb hx.under) hs'
  | vNeutral ht _ ih => intro Δ' hx; exact .vNeutral (hx.headTy ht) (ih hx)
  | spineNil => intro Δ' _; exact .spineNil
  | spineAppIO hw hp _ _ ihi ihs =>
    intro Δ' hx; exact .spineAppIO hw hp (ihi hx) (ihs hx)
  | spineAppFull hw hp hd _ hcv _ _ iha ihi ihs =>
    intro Δ' hx; exact .spineAppFull hw hp (hx.piDom hd) (iha hx) hcv (ihi hx) (ihs hx)
  | spineProj hp _ ih => intro Δ' hx; exact .spineProj hp (ih hx)
  | instPi he => intro Δ' hx; exact .instPi (he.locals_mono hx.locals)
  | instLamType _ ih => intro Δ' hx; exact .instLamType (ih hx)
  | levelSort hw => intro Δ' _; exact .levelSort hw
  | levelPi hw hp hd _ _ _ ihd ihi ihb =>
    intro Δ' hx
    exact .levelPi hw hp (hx.piDom hd) (ihd hx)
      (by simpa only [hx.fresh] using ihi hx.under) (ihb hx.under)
  | levelNeutral hw _ hs ih => intro Δ' hx; exact .levelNeutral hw (ih hx) hs

end Kernel.Proof.Nbe
