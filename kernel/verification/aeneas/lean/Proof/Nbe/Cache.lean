import Proof.Nbe.Reads
import Proof.Nbe.Judgments

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! ## Scoping of codes -/

mutual

/-- Every rigid variable of a value has depth below `k`. -/
def CVal.Below (k : Nat) : CVal → Prop
  | .neutral h es => h.Below k ∧ CElim.BelowAll k es
  | .lam _ σ _ | .pi _ σ _ => σ.Below k
  | .lamType d σ _ => d.Below k ∧ σ.Below k
  | .sort _ | .nat _ | .str _ | .unused => True

def CHead.Below (k : Nat) : CHead → Prop
  | .rigid l ty => l < k ∧ ty.Below k
  | .loc _ _ ty _ => ty.Below k
  | .const .. => True

def CElim.BelowAll (k : Nat) : List CElim → Prop
  | [] => True
  | .app a :: es => a.Below k ∧ CElim.BelowAll k es
  | .proj .. :: es => CElim.BelowAll k es

def CEnv.Below (k : Nat) : CEnv → Prop
  | .mk _ cells => CEnv.BelowCells k cells

def CEnv.BelowCells (k : Nat) : List (Option CVal) → Prop
  | [] => True
  | none :: cs => CEnv.BelowCells k cs
  | some a :: cs => a.Below k ∧ CEnv.BelowCells k cs

end

/-! ## Compatible declaration worlds -/

/-- The direct subterms of a term node. -/
def nodeChildren : expr_ast.Node → List Std.U32
  | .App f a => [f, a]
  | .Lam d b | .Pi d b => [d, b]
  | .Let t v b => [t, v, b]
  | .Proj _ _ s => [s]
  | _ => []

/-- The subterms of stored terms are stored. -/
def World.Closed (W : World) : Prop :=
  ∀ e n, W.node e = some n → ∀ c ∈ nodeChildren n, (W.node c).isSome

/-- A later declaration world: the frozen terms, levels and declarations
persist, the known constants and evaluation classes are unchanged, and every
reduction, conversion and checking fact persists. -/
structure WorldExtends (W W' : World) : Prop where
  node : ∀ e n, W.node e = some n → W'.node e = some n
  level : ∀ j u, W.level j = some u → W'.level j = some u
  decl : ∀ n d, W.decl n = some d → W'.decl n = some d
  cls : W'.cls = W.cls
  nat : W'.nat = W.nat
  natSucc : W'.natSucc = W.natSucc
  string : W'.string = W.string
  whnf : ∀ a b, W.whnf a b → W'.whnf a b
  conv : ∀ a b, W.conv a b → W'.conv a b
  projType : ∀ g s t n i r, W.projType g s t n i r → W'.projType g s t n i r
  strChecked : ∀ e, W.strChecked e → W'.strChecked e

namespace WorldExtends

variable {W W' : World}

theorem mapM_mono {f f' : Std.U32 → Option Lvl} (hf : ∀ j u, f j = some u → f' j = some u) :
    ∀ {l : List Std.U32} {r}, l.mapM f = some r → l.mapM f' = some r
  | [], r, h => h
  | j :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨u, hu, rs, hrs, rfl⟩ := h
    exact ⟨u, hf j u hu, rs, mapM_mono hf hrs, rfl⟩

theorem args (hx : WorldExtends W W') {us ls} (h : W.args us = some ls) : W'.args us = some ls :=
  mapM_mono hx.level h

theorem mentions (hx : WorldExtends W W') {e i} (h : Mentions W e i) : Mentions W' e i := by
  induction h with
  | bound hn => exact .bound (hx.node _ _ hn)
  | appF hn _ ih => exact .appF (hx.node _ _ hn) ih
  | appA hn _ ih => exact .appA (hx.node _ _ hn) ih
  | lamD hn _ ih => exact .lamD (hx.node _ _ hn) ih
  | lamB hn _ ih => exact .lamB (hx.node _ _ hn) ih
  | piD hn _ ih => exact .piD (hx.node _ _ hn) ih
  | piB hn _ ih => exact .piB (hx.node _ _ hn) ih
  | letT hn _ ih => exact .letT (hx.node _ _ hn) ih
  | letV hn _ ih => exact .letV (hx.node _ _ hn) ih
  | letB hn _ ih => exact .letB (hx.node _ _ hn) ih
  | proj hn _ ih => exact .proj (hx.node _ _ hn) ih

/-- A stored term of a closed world mentions in a later world only what it mentioned. -/
theorem mentions_back (hx : WorldExtends W W') (hc : W.Closed) {e i} (h : Mentions W' e i)
    (he : (W.node e).isSome) : Mentions W e i := by
  induction h with
  | bound hn =>
    obtain ⟨n, hn'⟩ := Option.isSome_iff_exists.mp he
    rw [hx.node _ _ hn'] at hn; cases hn; exact .bound hn'
  | appF hn _ ih | appA hn _ ih | lamD hn _ ih | lamB hn _ ih | piD hn _ ih | piB hn _ ih
  | letT hn _ ih | letV hn _ ih | letB hn _ ih | proj hn _ ih =>
    obtain ⟨n, hn'⟩ := Option.isSome_iff_exists.mp he
    rw [hx.node _ _ hn'] at hn; cases hn
    first
    | exact .appF hn' (ih (hc _ _ hn' _ (by simp [nodeChildren])))
    | exact .appA hn' (ih (hc _ _ hn' _ (by simp [nodeChildren])))
    | exact .lamD hn' (ih (hc _ _ hn' _ (by simp [nodeChildren])))
    | exact .lamB hn' (ih (hc _ _ hn' _ (by simp [nodeChildren])))
    | exact .piD hn' (ih (hc _ _ hn' _ (by simp [nodeChildren])))
    | exact .piB hn' (ih (hc _ _ hn' _ (by simp [nodeChildren])))
    | exact .letT hn' (ih (hc _ _ hn' _ (by simp [nodeChildren])))
    | exact .letV hn' (ih (hc _ _ hn' _ (by simp [nodeChildren])))
    | exact .letB hn' (ih (hc _ _ hn' _ (by simp [nodeChildren])))
    | exact .proj hn' (ih (hc _ _ hn' _ (by simp [nodeChildren])))

theorem avoids (hx : WorldExtends W W') {e i} (h : Avoids W e i) : Avoids W' e i := by
  induction h with
  | bound hn hj => exact .bound (hx.node _ _ hn) hj
  | free hn => exact .free (hx.node _ _ hn)
  | sort hn => exact .sort (hx.node _ _ hn)
  | const hn => exact .const (hx.node _ _ hn)
  | nat hn => exact .nat (hx.node _ _ hn)
  | str hn => exact .str (hx.node _ _ hn)
  | app hn _ _ ih ih' => exact .app (hx.node _ _ hn) ih ih'
  | lam hn _ _ ih ih' => exact .lam (hx.node _ _ hn) ih ih'
  | pi hn _ _ ih ih' => exact .pi (hx.node _ _ hn) ih ih'
  | letE hn _ _ _ ih ih' ih'' => exact .letE (hx.node _ _ hn) ih ih' ih''
  | proj hn _ ih => exact .proj (hx.node _ _ hn) ih

theorem agree (hx : WorldExtends W W') (hc : W.Closed) {e σ σ'} (h : Agree W e σ σ')
    (he : (W.node e).isSome) : Agree W' e σ σ' :=
  ⟨h.1, fun i hi => h.2 i (hx.mentions_back hc hi he)⟩

/-- Successful evaluation persists into a later declaration world. -/
theorem evals (hx : WorldExtends W W') (hc : W.Closed) {Δ f} (h : Evals W Δ f) :
    Evals W' Δ f := by
  induction h with
  | bound hn hv => exact .bound (hx.node _ _ hn) hv
  | free hn hl => exact .free (hx.node _ _ hn) hl
  | sort hn hl => exact .sort (hx.node _ _ hn) (hx.level _ _ hl)
  | const hn ha => rw [← hx.cls]; exact .const (hx.node _ _ hn) (hx.args ha)
  | nat hn hk => exact .nat (hx.node _ _ hn) hk
  | str hn => exact .str (hx.node _ _ hn)
  | lam hn ha => exact .lam (hx.node _ _ hn) (hx.agree hc ha (by rw [hn]; rfl))
  | pi hn ha => exact .pi (hx.node _ _ hn) (hx.agree hc ha (by rw [hn]; rfl))
  | app hn _ _ _ ihf iha ihr => exact .app (hx.node _ _ hn) ihf iha ihr
  | letE hn _ _ ihv ihb => exact .letE (hx.node _ _ hn) ihv ihb
  | proj hn _ _ ihs ihp => exact .proj (hx.node _ _ hn) ihs ihp
  | beta _ ih => exact .beta ih
  | succLit hn => exact .succLit (hx.natSucc ▸ hn)
  | neutralApp hs =>
    refine .neutralApp fun h => hs ?_
    obtain ⟨n, us, k, hn, rest⟩ := h
    exact ⟨n, us, k, hx.natSucc ▸ hn, rest⟩
  | ctorProj hd hc' hp hr => exact .ctorProj (hx.decl _ _ hd) hc' hp hr
  | neutralProj hs =>
    refine .neutralProj ?_
    rcases hs with h | h | ⟨c, us, d, rfl, hd, hf⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨c, us, d, rfl, hx.decl _ _ hd, hf⟩)

theorem headTy (hx : WorldExtends W W') (hc : W.Closed) {Δ g h τ} (ht : HeadTy W Δ g h τ) :
    HeadTy W' Δ g h τ := by
  cases h with
  | rigid => exact ht
  | loc => exact ht
  | const n us c =>
    obtain ⟨d, hd, hl, hg, he⟩ := ht
    exact ⟨d, hx.decl _ _ hd, hl, hg, hx.evals hc he⟩

theorem piDom (hx : WorldExtends W W') (hc : W.Closed) {Δ P D} (h : PiDom W Δ P D) :
    PiDom W' Δ P D := by
  cases P <;> simp only [PiDom] at h ⊢
  · exact hx.evals hc h
  · exact h

theorem piUses (hx : WorldExtends W W') {P} (h : PiUses W P) : PiUses W' P := by
  cases P <;> simp only [PiUses] at h ⊢ <;> exact hx.mentions h

theorem piAvoids (hx : WorldExtends W W') {P} (h : PiAvoids W P) : PiAvoids W' P := by
  cases P <;> simp only [PiAvoids] at h ⊢ <;> exact hx.avoids h

theorem binder (hx : WorldExtends W W') (hc : W.Closed) {Δ σ a P A}
    (h : (PiUses W P ∧ EvalD W Δ σ a A) ∨ (PiAvoids W P ∧ A = .unused)) :
    (PiUses W' P ∧ EvalD W' Δ σ a A) ∨ (PiAvoids W' P ∧ A = .unused) :=
  h.imp (fun h => ⟨hx.piUses h.1, hx.evals hc h.2⟩) (fun h => ⟨hx.piAvoids h.1, h.2⟩)

theorem natTy_eq (hx : WorldExtends W W') : W.natTy = W'.natTy := by
  funext n; simp only [World.natTy, hx.cls]

/-- Successful typing derivations persist into a later declaration world. -/
theorem derives (hx : WorldExtends W W') (hc : W.Closed) {Δ f} (h : Derives W Δ f) :
    Derives W' Δ f := by
  have ev := fun {Δ f} (h : Evals W Δ f) => hx.evals hc h
  induction h with
  | bound hn hc' _ ih => exact .bound (hx.node _ _ hn) hc' ih
  | free hn hl _ ih => exact .free (hx.node _ _ hn) hl ih
  | sort hn hl hg => exact .sort (hx.node _ _ hn) (hx.level _ _ hl) hg
  | const hn ha ht =>
    refine .const (hx.node _ _ hn) (hx.args ha) ?_
    rw [hx.cls]; exact hx.headTy hc ht
  | natLit hn hk => rw [hx.natTy_eq]; exact .natLit (hx.node _ _ hn) (hx.nat ▸ hk)
  | strLit hn hk hg =>
    rw [hx.natTy_eq]
    exact .strLit (hx.node _ _ hn) (hx.string ▸ hk) (fun g => hx.strChecked _ (hg g))
  | appIO hn _ hw hp hb _ iht ihi =>
    exact .appIO (hx.node _ _ hn) iht (hx.whnf _ _ hw) hp (hx.binder hc hb) ihi
  | appFull hn _ hw hp hd _ hcv hb _ iht iha ihi =>
    exact .appFull (hx.node _ _ hn) iht (hx.whnf _ _ hw) hp (hx.piDom hc hd) iha
      (hx.conv _ _ hcv) (hx.binder hc hb) ihi
  | lamIO hn hd ha =>
    exact .lamIO (hx.node _ _ hn) (ev hd) (hx.agree hc ha (by rw [hn]; rfl))
  | lamFull hn _ hs hd _ ha ihd ihb =>
    exact .lamFull (hx.node _ _ hn) ihd (hx.whnf _ _ hs) (ev hd) ihb
      (hx.agree hc ha (by rw [hn]; rfl))
  | pi hn _ hs hd _ hs' ihd ihb =>
    exact .pi (hx.node _ _ hn) ihd (hx.whnf _ _ hs) (ev hd) ihb (hx.whnf _ _ hs')
  | letIO hn hv _ ih => exact .letIO (hx.node _ _ hn) (ev hv) ih
  | letFull hn _ hs _ ht hcv hv _ iht ihv ihb =>
    exact .letFull (hx.node _ _ hn) iht (hx.whnf _ _ hs) ihv (ev ht) (hx.conv _ _ hcv) (ev hv) ihb
  | proj hn _ hv hp ih => exact .proj (hx.node _ _ hn) ih (ev hv) (hx.projType _ _ _ _ _ _ hp)
  | ioOfFull _ ih => exact .ioOfFull ih
  | vSortIO => exact .vSortIO
  | vSortFull h => exact .vSortFull h
  | vNat hk => rw [hx.natTy_eq]; exact .vNat (hx.nat ▸ hk)
  | vStr hk hg =>
    rw [hx.natTy_eq]
    exact .vStr (hx.string ▸ hk) (fun g => hx.strChecked _ (hg g))
  | vLamIO hd => exact .vLamIO (ev hd)
  | vLamFull _ hs hd _ ihd ihb => exact .vLamFull ihd (hx.whnf _ _ hs) (ev hd) ihb
  | vPiIO hp _ ih => exact .vPiIO hp ih
  | vPiFull _ hs hd _ hs' ihd ihb =>
    exact .vPiFull ihd (hx.whnf _ _ hs) (ev hd) ihb (hx.whnf _ _ hs')
  | vLamTypeFull _ hs _ _ hs' ihd ihi ihb =>
    exact .vLamTypeFull ihd (hx.whnf _ _ hs) ihi ihb (hx.whnf _ _ hs')
  | vNeutral ht _ ih => exact .vNeutral (hx.headTy hc ht) ih
  | spineNil => exact .spineNil
  | spineAppIO hw hp _ _ ihi ihs => exact .spineAppIO (hx.whnf _ _ hw) hp ihi ihs
  | spineAppFull hw hp hd _ hcv _ _ iha ihi ihs =>
    exact .spineAppFull (hx.whnf _ _ hw) hp (hx.piDom hc hd) iha (hx.conv _ _ hcv) ihi ihs
  | spineProj hp _ ih => exact .spineProj (hx.projType _ _ _ _ _ _ hp) ih
  | instPi he => exact .instPi (ev he)
  | instLamType _ ih => exact .instLamType ih
  | levelSort hw => exact .levelSort (hx.whnf _ _ hw)
  | levelPi hw hp hd _ _ _ ihd ihi ihb =>
    exact .levelPi (hx.whnf _ _ hw) hp (hx.piDom hc hd) ihd ihi ihb
  | levelNeutral hw _ hs ih => exact .levelNeutral (hx.whnf _ _ hw) ih (hx.whnf _ _ hs)

end WorldExtends

/-! ## Cache evidence -/

/-- The scope identities the store has issued, with their universe parameters. -/
abbrev Scopes := Nat → Option (List ConLeche.Name)

/-- The checking scope of terms whose checks no declaration context affects. -/
def anyScope : Nat := nbe.ANY_SCOPE.val

/-- A cached evaluation replays in every compatible frame, at any rigid depth
fresh for the captured cells. -/
def EvalEvidence (W : World) (origin : LocalOrigin) (σ : CEnv) (e : Std.U32)
    (a : CVal) : Prop :=
  ∀ Δ : Ctx, origin.Allows Δ → σ.Below Δ.depth → EvalD W Δ σ e a

/-- A cached value type replays in every compatible frame. -/
def TypeEvidence (W : World) (origin : LocalOrigin) (a τ : CVal) : Prop :=
  ∀ Δ : Ctx, origin.Allows Δ → a.Below Δ.depth → VTypeD W Δ .io a τ

/-- A binder's cached domain is computed from its source domain, or is the
stored domain of a delayed lambda type. -/
def DomainD (W : World) (Δ : Ctx) : CVal → CVal → Prop
  | .lam d σ _, D | .pi d σ _, D => EvalD W Δ σ d D
  | .lamType d _ _, D => D = d
  | _, _ => False

/-- A domain memo replays in every compatible frame. -/
def DomainEvidence (W : World) (origin : LocalOrigin) (a D : CVal) : Prop :=
  ∀ Δ : Ctx, origin.Allows Δ → a.Below Δ.depth → DomainD W Δ a D

/-- An unchecked entry certifies infer-only inference in compatible frames;
an `ANY_SCOPE` entry full inference in every checking scope of those frames;
another checked entry full inference in its recorded checking scope. -/
def InferEvidence (W : World) (scopes : Scopes) (origin : LocalOrigin) (stamp : Nat)
    (σ : CEnv) (e : Std.U32) (τ : CVal) : Prop :=
  (stamp = 0 → ∀ Δ : Ctx, origin.Allows Δ → σ.Below Δ.depth → InferD W Δ .io σ e τ) ∧
  (stamp = anyScope → ∀ Δ : Ctx, origin.Allows Δ → σ.Below Δ.depth → InferD W Δ .full σ e τ) ∧
  (stamp ≠ 0 → stamp ≠ anyScope → ∃ ps, scopes stamp = some ps ∧
    ∀ Δ : Ctx, Δ.params = ps → Δ.scope = stamp → origin.Allows Δ → σ.Below Δ.depth →
      InferD W Δ .full σ e τ)

/-- A stored pair of an open-addressing table. -/
def TableHas {α : Type} (t : table.Table α) (k : Std.U64) (x : α) : Prop :=
  (k, x) ∈ t.slots.val ∧ k ≠ table.EMPTY

/-- The insertion-time local-context snapshots of cache entries and domain
memos. These are ghost records indexed by the runtime keys. A memo forced
from an older closure records the locals present when the memo is written. -/
structure CacheOrigins where
  infer : Std.U64 → LocalOrigin
  eval : Std.U64 → LocalOrigin
  types : nbe.V → LocalOrigin
  domains : nbe.V → LocalOrigin

/-- The inference, evaluation, value-type and domain caches hold replayable
evidence: their keys and results read as codes with cache-free derivations
in every frame compatible with the insertion-time local context. -/
structure CacheOK (W : World) (scopes : Scopes) (origins : CacheOrigins) (R : Rd) : Prop where
  types : ∀ v t, Kernel.Model.FiniteMap.lookup R.s.types.contents v = some t →
    ∃ a τ, ReadsVal R v a ∧ ReadsVal R t τ ∧ TypeEvidence W (origins.types v) a τ
  infer : ∀ (k : Std.U64) (t : nbe.V) (stamp : Std.U32), TableHas R.s.infer k (t, stamp) →
    ∃ (env : nbe.EnvId) (e : Std.U32) (σ : CEnv) (τ : CVal), k.val = env.val * 2 ^ 32 + e.val ∧
      EnvRep R env σ ∧ ReadsVal R t τ ∧ InferEvidence W scopes (origins.infer k) stamp.val σ e τ
  eval : ∀ (k : Std.U64) (v : nbe.V), TableHas R.s.eval k v →
    ∃ (env : nbe.EnvId) (e : Std.U32) (σ : CEnv) (a : CVal),
      k.val = env.val * 2 ^ 32 + e.val ∧ EnvRep R env σ ∧ ReadsVal R v a ∧
      EvalEvidence W (origins.eval k) σ e a
  domains : ∀ (v : nbe.V) (slot : nbe.Slot), R.s.vals.val[v.val]? = some slot →
    slot.dom ≠ nbe.NONE → ∃ a D, ReadsVal R v a ∧ ReadsVal R slot.dom D ∧
      DomainEvidence W (origins.domains v) a D

/-- Every compatible frame can use a checked entry for infer-only inference
by forgetting its checks. Rescoping preserves its local context. -/
theorem InferEvidence.io {W scopes origin stamp σ e τ}
    (h : InferEvidence W scopes origin stamp σ e τ)
    (Δ : Ctx) (ho : origin.Allows Δ) (hb : σ.Below Δ.depth) : InferD W Δ .io σ e τ := by
  obtain ⟨h0, hany, hs⟩ := h
  by_cases z : stamp = 0
  · exact h0 z Δ ho hb
  by_cases a : stamp = anyScope
  · exact .ioOfFull (ps := Δ.params) (sc := Δ.scope) (hany a _ ho hb)
  · obtain ⟨ps, _, hf⟩ := hs z a
    have ho' : origin.Allows (Δ.rescope ps stamp) := by cases origin <;> exact ho
    exact .ioOfFull (hf (Δ.rescope ps stamp) rfl rfl ho' hb)

theorem InferEvidence.replay {W W' scopes origin stamp σ e τ}
    (hx : WorldExtends W W') (hc : W.Closed)
    (h : InferEvidence W scopes origin stamp σ e τ) :
    InferEvidence W' scopes origin stamp σ e τ := by
  obtain ⟨h0, hany, hs⟩ := h
  refine ⟨fun z Δ ho hb => hx.derives hc (h0 z Δ ho hb),
    fun a Δ ho hb => hx.derives hc (hany a Δ ho hb), fun z a => ?_⟩
  obtain ⟨ps, hps, hf⟩ := hs z a
  exact ⟨ps, hps, fun Δ hp hsc ho hb => hx.derives hc (hf Δ hp hsc ho hb)⟩

/-- Cache entries retain their exact readings and compatible-frame derivations
in a later declaration world. -/
theorem CacheOK.replay {W W' scopes origins R} (hx : WorldExtends W W') (hc : W.Closed)
    (h : CacheOK W scopes origins R) : CacheOK W' scopes origins R := by
  refine ⟨fun v t ht => ?_, fun k t stamp ht => ?_, fun k v ht => ?_, fun v slot hs hd => ?_⟩
  · obtain ⟨a, τ, ha, hτ, hd⟩ := h.types v t ht
    exact ⟨a, τ, ha, hτ, fun Δ ho hb => hx.derives hc (hd Δ ho hb)⟩
  · obtain ⟨env, e, σ, τ, hk, he, hτ, hev⟩ := h.infer k t stamp ht
    exact ⟨env, e, σ, τ, hk, he, hτ, hev.replay hx hc⟩
  · obtain ⟨env, e, σ, a, hk, he, ha, hev⟩ := h.eval k v ht
    exact ⟨env, e, σ, a, hk, he, ha, fun Δ ho hb => hx.evals hc (hev Δ ho hb)⟩
  · obtain ⟨a, D, ha, hD, hev⟩ := h.domains v slot hs hd
    refine ⟨a, D, ha, hD, fun Δ ho hb => ?_⟩
    have hd := hev Δ ho hb
    cases a <;> simp only [DomainD] at hd ⊢
    · exact hx.evals hc hd
    · exact hx.evals hc hd
    · exact hd

end Kernel.Proof.Nbe
