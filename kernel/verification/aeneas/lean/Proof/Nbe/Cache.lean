import Proof.Nbe.Reads
import Proof.Nbe.Judgments
import Proof.Nbe.VariantTyping
import Proof.Nbe.Rebuild
import Proof.Levels.Invariant

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! ## Scoping of codes -/

mutual

/-- Every rigid variable of a value has level below `k`. -/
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

mutual

/-- A value whose rigid variables lie below `k` is fresh for every level from `k` on. -/
theorem CVal.Below.fresh {k j : Nat} (hj : k ≤ j) : ∀ {a : CVal}, a.Below k → a.Fresh j
  | .neutral _ _, ⟨hh, hs⟩ => ⟨CHead.Below.fresh hj hh, CElim.BelowAll.fresh hj hs⟩
  | .lam _ _ _, h => CEnv.Below.fresh hj h
  | .pi _ _ _, h => CEnv.Below.fresh hj h
  | .lamType _ _ _, ⟨hd, hσ⟩ => ⟨CVal.Below.fresh hj hd, CEnv.Below.fresh hj hσ⟩
  | .sort _, _ | .nat _, _ | .str _, _ | .unused, _ => trivial

theorem CHead.Below.fresh {k j : Nat} (hj : k ≤ j) : ∀ {h : CHead}, h.Below k → h.Fresh j
  | .rigid _ _, ⟨hl, hty⟩ => ⟨by omega, CVal.Below.fresh hj hty⟩
  | .loc _ _ _ _, h => CVal.Below.fresh hj h
  | .const .., _ => trivial

theorem CElim.BelowAll.fresh {k j : Nat} (hj : k ≤ j) : ∀ {es : List CElim},
    CElim.BelowAll k es → CElim.FreshAll j es
  | [], _ => trivial
  | .app _ :: _, ⟨ha, hs⟩ => ⟨CVal.Below.fresh hj ha, CElim.BelowAll.fresh hj hs⟩
  | .proj .. :: es, h => CElim.BelowAll.fresh (es := es) hj h

theorem CEnv.Below.fresh {k j : Nat} (hj : k ≤ j) : ∀ {σ : CEnv}, σ.Below k → σ.Fresh j
  | .mk _ _, h => CEnv.BelowCells.fresh hj h

theorem CEnv.BelowCells.fresh {k j : Nat} (hj : k ≤ j) : ∀ {cs : List (Option CVal)},
    CEnv.BelowCells k cs → CEnv.FreshCells j cs
  | [], _ => trivial
  | none :: cs, h => CEnv.BelowCells.fresh (cs := cs) hj h
  | some _ :: _, ⟨ha, hs⟩ => ⟨CVal.Below.fresh hj ha, CEnv.BelowCells.fresh hj hs⟩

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
persist, the known constants and native operations are unchanged, and native
authorization persists. A constant may become declared; its recorded class
from before stays a fitting class. -/
structure WorldExtends (W W' : World) : Prop where
  node : ∀ e n, W.node e = some n → W'.node e = some n
  level : ∀ j u, W.level j = some u → W'.level j = some u
  decl : ∀ n d, W.decl n = some d → W'.decl n = some d
  known : W'.known = W.known
  natOp : W'.natOp = W.natOp
  authorized : ∀ n, W.authorized n → W'.authorized n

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

theorem cls (hx : WorldExtends W W') {n d} (h : W.decl n = some d) : W'.cls n = W.cls n := by
  simp only [World.cls, h, hx.decl _ _ h]

theorem classFits (hx : WorldExtends W W') {n c} (h : W.ClassFits n c) : W'.ClassFits n c := by
  rcases h with h | h
  · rcases hd : W.decl n with _ | d
    · right; rw [h]; simp [World.cls, hd, classOf]
    · left; rw [h, hx.cls hd]
  · exact Or.inr h

theorem tagVariant (hx : WorldExtends W W') {a a'} (h : TagVariant W.ClassFits a a') :
    TagVariant W'.ClassFits a a' :=
  TagRel.mono (fun _ _ => hx.classFits) h

theorem classIs (hx : WorldExtends W W') {n c} (h : W.ClassIs n c) : W'.ClassIs n c := by
  obtain ⟨h, hc⟩ := h
  rcases hd : W.decl n with _ | d
  · simp [World.cls, hd, classOf] at h; exact absurd h.symm hc
  · exact ⟨(hx.cls hd).trans h, hc⟩

theorem known' (hx : WorldExtends W W') {k n} (h : W.Known k n) : W'.Known k n := by
  obtain ⟨hk, hd⟩ := h
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hd
  exact ⟨hk, by rw [hx.decl _ _ hd]; rfl⟩

theorem named (hx : WorldExtends W W') {n us v} (h : W.Named n us v) : W'.Named n us v := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, hx.classFits hc, rfl⟩

theorem natCtor (hx : WorldExtends W W') {k c} (h : NatCtor W k c) : NatCtor W' k c := by
  cases k with
  | zero =>
    obtain ⟨z, hz, hn⟩ := h
    exact ⟨z, by rw [hx.known]; exact hx.known' hz, hx.named hn⟩
  | succ k =>
    obtain ⟨s, cl, hs, hc, rfl⟩ := h
    exact ⟨s, cl, by rw [hx.known]; exact hx.known' hs, hx.classFits hc, rfl⟩

theorem nativeResult (hx : WorldExtends W W') {op a b r} (h : NativeResult W op a b r) :
    NativeResult W' op a b r := by
  cases op <;> try exact h
  all_goals
    obtain ⟨k, hk, hn⟩ := h
    exact ⟨k, by rw [hx.known]; exact hx.known' hk, hx.named hn⟩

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

theorem agree_node (hx : WorldExtends W W') (hc : W.Closed) {e σ σ' n} (h : Agree W e σ σ')
    (he : W.node e = some n) : Agree W' e σ σ' :=
  hx.agree hc h (by rw [he]; rfl)

theorem sameClosure (hx : WorldExtends W W') (hc : W.Closed) {x y} (h : SameClosure W x y) :
    SameClosure W' x y := by
  obtain ⟨d, b, σ, σ', hxy, hd, hb, hs, hmd, hmb⟩ := h
  obtain ⟨nd, hnd⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨nb, hnb⟩ := Option.isSome_iff_exists.mp hb
  exact ⟨d, b, σ, σ', hxy, by rw [hx.node _ _ hnd]; rfl, by rw [hx.node _ _ hnb]; rfl, hs,
    fun i hi => hmd i (hx.mentions_back hc hi hd), fun i hi => hmb i (hx.mentions_back hc hi hb)⟩

theorem lamsTo (hx : WorldExtends W W') {e k b} (h : LamsTo W e k b) : LamsTo W' e k b := by
  induction h with
  | zero => exact .zero
  | succ hn _ ih => exact .succ (hx.node _ _ hn) ih

theorem pisTo (hx : WorldExtends W W') {e k b} (h : PisTo W e k b) : PisTo W' e k b := by
  induction h with
  | zero => exact .zero
  | succ hn _ ih => exact .succ (hx.node _ _ hn) ih

theorem absentArg (hx : WorldExtends W W') {n i} (h : AbsentArg W n i) : AbsentArg W' n i := by
  obtain ⟨d, value, hints, k, body, t, dom, rest, hd, hk, hs, hl, hi, ha, hp, ht, hr⟩ := h
  exact ⟨d, value, hints, k, body, t, dom, rest, hx.decl _ _ hd, hk, hs, hx.lamsTo hl, hi,
    hx.avoids ha, hx.pisTo hp, hx.node _ _ ht, hx.avoids hr⟩

theorem nonrecStructure (hx : WorldExtends W W') {n} (h : NonrecStructure W n) : NonrecStructure W' n := by
  obtain ⟨d, np, ctors, all, hd, hk, hl⟩ := h
  exact ⟨d, np, ctors, all, hx.decl _ _ hd, hk, hl⟩

theorem variableMask (hx : WorldExtends W W') {e m} (h : VariableMask W e m) :
    VariableMask W' e m := by
  induction h <;> first
    | exact .bound (hx.node _ _ ‹_›)
    | exact .free (hx.node _ _ ‹_›)
    | exact .sort (hx.node _ _ ‹_›)
    | exact .const (hx.node _ _ ‹_›)
    | exact .nat (hx.node _ _ ‹_›)
    | exact .str (hx.node _ _ ‹_›)
    | exact .app (hx.node _ _ ‹_›) ‹_› ‹_›
    | exact .lam (hx.node _ _ ‹_›) ‹_› ‹_›
    | exact .pi (hx.node _ _ ‹_›) ‹_› ‹_›
    | exact .letE (hx.node _ _ ‹_›) ‹_› ‹_› ‹_›
    | exact .proj (hx.node _ _ ‹_›) ‹_›

theorem piUses (hx : WorldExtends W W') {P} (h : PiUses W P) : PiUses W' P := by
  cases P <;> simp only [PiUses] at h ⊢
  all_goals obtain ⟨m, hm, hs | hu⟩ := h
  all_goals first
    | exact ⟨m, hx.variableMask hm, .inl hs⟩
    | exact ⟨m, hx.variableMask hm, .inr (hx.mentions hu)⟩

theorem piAvoids (hx : WorldExtends W W') {P} (h : PiAvoids W P) : PiAvoids W' P := by
  cases P <;> simp only [PiAvoids] at h ⊢ <;> exact hx.avoids h

theorem projStuck (hx : WorldExtends W W') {h es n i} (hs : ProjStuck W h es n i) :
    ProjStuck W' h es n i := by
  rcases hs with h | h | ⟨c, us, d, rfl, hd, hf⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨c, us, d, rfl, hx.decl _ _ hd, hf⟩)

theorem notSuccLit (hx : WorldExtends W W') {h es a} (hs : ¬ SuccLit W h es a) :
    ¬ SuccLit W' h es a := by
  simpa only [SuccLit, hx.known] using hs

theorem natPred_eq (hx : WorldExtends W W') : natPred W' = natPred W := by
  funext v; unfold natPred; rw [hx.known]

theorem natZero (hx : WorldExtends W W') {v} (h : NatZero W v) : NatZero W' v := by
  unfold NatZero at *; rw [hx.known]; exact h

theorem natOp' (hx : WorldExtends W W') {n op} (h : W.natOp n = some op) : W'.natOp n = some op := by
  rw [hx.natOp]; exact h

theorem nat_succ (hx : WorldExtends W W') {n} (h : W.known.nat_succ = some n) :
    W'.known.nat_succ = some n := by rw [hx.known]; exact h

theorem nat_zero (hx : WorldExtends W W') {n} (h : W.known.nat_zero = some n) :
    W'.known.nat_zero = some n := by rw [hx.known]; exact h

/-- Successful computations persist into a later declaration world. -/
theorem derives (hx : WorldExtends W W') (hc : W.Closed) {Δ f} (h : Derives W Δ f) :
    Derives W' Δ f := by
  induction h
  all_goals
    apply_case_rule Derives
  all_goals
    first
    | assumption
    | exact hx.node _ _ ‹_›
    | exact hx.decl _ _ ‹_›
    | exact hx.level _ _ ‹_›
    | exact hx.args ‹_›
    | exact hx.classFits ‹_›
    | exact hx.classIs ‹_›
    | exact hx.named ‹_›
    | exact hx.natCtor ‹_›
    | exact hx.nativeResult ‹_›
    | exact hx.natOp' ‹_›
    | exact hx.authorized _ ‹_›
    | exact hx.agree_node hc ‹_› ‹_›
    | exact hx.sameClosure hc ‹_›
    | exact hx.absentArg ‹_›
    | exact hx.nonrecStructure ‹_›
    | exact hx.piUses ‹_›
    | exact hx.piAvoids ‹_›
    | exact hx.projStuck ‹_›
    | exact hx.notSuccLit ‹_›
    | exact hx.natZero ‹_›
    | exact hx.nat_succ ‹_›
    | exact hx.nat_zero ‹_›
    | rwa [hx.natPred_eq]
    | exact hx.tagVariant ‹_›
    | (rw [hx.known]; exact hx.known' ‹_›)

end WorldExtends

/-! ## Local origins -/

/-- A reading may be used wherever another may: `a.Refines b` when every frame
that can use `b` can use `a`. -/
def LocalOrigin.Refines (a b : LocalOrigin) : Prop := ∀ Δ, b.Allows Δ → a.Allows Δ

theorem LocalOrigin.Refines.refl (o : LocalOrigin) : o.Refines o := fun _ h => h

theorem LocalOrigin.Refines.trans {a b c : LocalOrigin}
    (hab : a.Refines b) (hbc : b.Refines c) : a.Refines c := fun Δ h => hab Δ (hbc Δ h)

theorem LocalOrigin.Refines.independent (o : LocalOrigin) : LocalOrigin.independent.Refines o :=
  fun _ _ => trivial

/-- The origin of a reading built from two others: dependent on a context if
either part is. Parts of one reading always share their context. -/
def LocalOrigin.join : LocalOrigin → LocalOrigin → LocalOrigin
  | .independent, o => o
  | .dependent c, _ => .dependent c

@[simp] theorem LocalOrigin.allows_rescope (o : LocalOrigin) (Δ : Ctx) (ps sc) :
    o.Allows (Δ.rescope ps sc) ↔ o.Allows Δ := by cases o <;> rfl

theorem LocalOrigin.join_allows {a b : LocalOrigin} {Δ : Ctx} (ha : a.Allows Δ) (hb : b.Allows Δ) :
    (a.join b).Allows Δ := by
  cases a <;> simpa [LocalOrigin.join] using (by assumption)

theorem LocalOrigin.Refines.join_left (a b : LocalOrigin) : a.Refines (a.join b) := by
  intro Δ h; cases a with
  | independent => trivial
  | dependent c => exact h

/-- The right part of a join is usable wherever the join is, when both parts
are usable in some common frame. -/
theorem LocalOrigin.Refines.join_right {a b : LocalOrigin} {Δ : Ctx} (ha : a.Allows Δ)
    (hb : b.Allows Δ) : b.Refines (a.join b) := by
  intro Δ' h
  cases a with
  | independent => exact h
  | dependent c =>
    cases b with
    | independent => trivial
    | dependent c' =>
      have ha : Δ.context = c := ha
      have hb : Δ.context = c' := hb
      have h : Δ'.context = c := h
      exact h.trans (ha.symm.trans hb)

theorem LocalOrigin.Refines.join {a b o : LocalOrigin} (ha : a.Refines o) (hb : b.Refines o) :
    (a.join b).Refines o := by
  intro Δ h; exact LocalOrigin.join_allows (ha Δ h) (hb Δ h)

/-! ## Ghost state -/

/-- The scope identities the store has issued, with their universe parameters. -/
abbrev Scopes := Nat → Option (List ConLeche.Name)

/-- The local origin of every store handle: values, environments and spines.
A handle keeps its origin for its lifetime. -/
structure Handles where
  val : nbe.V → LocalOrigin
  env : nbe.EnvId → LocalOrigin
  spine : Std.U32 → LocalOrigin

/-- The ghost state the evaluator's invariant is relative to: the scopes the
store has issued, the locals each local context has created, and the origins
of the store's handles. Cache entries and memo fields have the origin of the
handles they are keyed by. -/
structure Ghost where
  scopes : Scopes
  locals : LocalTable
  handles : Handles

/-- A later ghost state of store `R`: issued scopes and created locals persist,
and every handle of `R` keeps its origin. -/
structure GhostExtends (G G' : Ghost) (R : Rd) : Prop where
  scopes : ∀ s ps, G.scopes s = some ps → G'.scopes s = some ps
  locals : ∀ c i l, G.locals c i = some l → G'.locals c i = some l
  vals : ∀ v x, R.slotVal v = some x → G'.handles.val v = G.handles.val v
  envs : ∀ e x, R.envAt e = some x → G'.handles.env e = G.handles.env e
  spines : ∀ (sp : Std.U32) x, R.s.spines.val[sp.val]? = some x →
    G'.handles.spine sp = G.handles.spine sp

theorem GhostExtends.refl (G : Ghost) (R : Rd) : GhostExtends G G R :=
  ⟨fun _ _ h => h, fun _ _ _ h => h, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem GhostExtends.trans {G G' G'' : Ghost} {R R' : Rd} (h : GhostExtends G G' R)
    (h' : GhostExtends G' G'' R') (hx : StoreExtends R R') : GhostExtends G G'' R :=
  ⟨fun s ps hs => h'.scopes s ps (h.scopes s ps hs),
    fun c i l hl => h'.locals c i l (h.locals c i l hl),
    fun v x hv => (h'.vals v x (hx.vals v x hv)).trans (h.vals v x hv),
    fun e x he => (h'.envs e x (hx.envs e x he)).trans (h.envs e x he),
    fun sp x hs => (h'.spines sp x (hx.spines _ x hs)).trans (h.spines sp x hs)⟩

/-! ## Cache evidence -/

/-- The checking scope of terms whose checks no declaration context affects. -/
def anyScope : Nat := nbe.ANY_SCOPE.val

/-- A cached judgment replays in every current frame its origin allows, at
every binder depth. -/
def Evidence (W : World) (T : LocalTable) (origin : LocalOrigin) (f : Form) : Prop :=
  ∀ Δ : Ctx, Δ.Current T → origin.Allows Δ → Derives W Δ f

/-- An unordered conversion entry retains a derivation in either orientation
in every current frame its key's origin allows. -/
def ConversionEvidence (W : World) (T : LocalTable) (origin : LocalOrigin) (a b : CVal) : Prop :=
  ∀ Δ : Ctx, Δ.Current T → origin.Allows Δ → ConvD W Δ a b ∨ ConvD W Δ b a

/-- An oriented derivation supplies unordered conversion evidence. -/
theorem Evidence.conversion {W T o a b} (h : Evidence W T o (.conv a b)) :
    ConversionEvidence W T o a b := fun Δ hc ho => .inl (h Δ hc ho)

/-- A judgment checked in scope `stamp` replays in the current frames of that
scope its origin allows, whose universe parameters are the scope's. -/
def ScopedEvidence (W : World) (G : Ghost) (origin : LocalOrigin) (stamp : Nat) (f : Form) :
    Prop :=
  ∃ ps, G.scopes stamp = some ps ∧
    ∀ Δ : Ctx, Δ.Current G.locals → Δ.params = ps → Δ.scope = stamp → origin.Allows Δ →
      Derives W Δ f

/-- A cached evaluation replays in every current frame its origin allows. -/
abbrev EvalEvidence (W : World) (T : LocalTable) (origin : LocalOrigin) (σ : CEnv) (e : Std.U32)
    (a : CVal) : Prop := Evidence W T origin (.eval σ e a)

/-- A cached value type replays in every current frame its origin allows. -/
abbrev TypeEvidence (W : World) (T : LocalTable) (origin : LocalOrigin) (a τ : CVal) : Prop :=
  ValueTypingEvidence W T origin .io a τ

/-- A domain memo replays in every current frame its origin allows. -/
abbrev DomainEvidence (W : World) (T : LocalTable) (origin : LocalOrigin) (a D : CVal) : Prop :=
  Evidence W T origin (.dom a D)

/-- An unchecked entry certifies infer-only inference; an `ANY_SCOPE` entry
full inference in every checking scope; another checked entry full inference
in its recorded checking scope. -/
def InferEvidence (W : World) (G : Ghost) (origin : LocalOrigin) (stamp : Nat)
    (σ : CEnv) (e : Std.U32) (τ : CVal) : Prop :=
  (stamp = 0 → Evidence W G.locals origin (.infer .io σ e τ)) ∧
  (stamp = anyScope → Evidence W G.locals origin (.infer .full σ e τ)) ∧
  (stamp ≠ 0 → stamp ≠ anyScope → ScopedEvidence W G origin stamp (.infer .full σ e τ))

/-- A stored pair of an open-addressing table. -/
def TableHas {α : Type} (t : table.Table α) (k : Std.U64) (x : α) : Prop :=
  (k, x) ∈ t.slots.val ∧ k ≠ table.EMPTY

/-- The value of a store slot's memo field when it is set. -/
def Memo (m : Std.U32) : Option nbe.V := if m = nbe.NONE then none else some m

/-- A result is scoped by its key: below every rigid level the key is below. -/
def ScopedBy (key : Nat → Prop) (r : CVal) : Prop := ∀ k, key k → r.Below k

/-- A cached result handle is usable wherever its key's handles are. -/
def UsableBy (key r : LocalOrigin) : Prop := r.Refines key

/-- A cached result that holds in every frame. -/
def Closed (a : CVal) : Prop := ∀ k, a.Below k

/-- The store's caches hold replayable evidence: every entry a reader returns
from reads as codes with a cache-free derivation, valid in every current frame
its key's origin allows, and a result handle usable wherever the key is.
Covered: inference, evaluation, value types, binder domains, weak head normal
forms and head reducts, conversion verdicts, checked types per scope, the
proposition test, constant types, definition values and recursor rules, leaf
evaluation of constants and sorts, constant inference, literal values, checked
string literals, level equivalence, the native gate, signature bits, and the
interning tables (sorts, numerals, rigid variables, constant heads, neutral
applications and projections, environment frames, pruned environments,
universe substitutions and level lists). Conversion failure, structural
difference (`unequal`, `incongruent`) and static non-proofs assert nothing:
their readers only refuse. -/
structure CacheOK (W : World) (G : Ghost) (R : Rd) : Prop where
  types : ∀ v t, Kernel.Model.FiniteMap.lookup R.s.types.contents v = some t →
    ∃ a τ, ReadsVal R v a ∧ ReadsVal R t τ ∧ ScopedBy a.Below τ ∧
      UsableBy (G.handles.val v) (G.handles.val t) ∧
      TypeEvidence W G.locals (G.handles.val v) a τ
  infer : ∀ (k : Std.U64) (t : nbe.V) (stamp : Std.U32), TableHas R.s.infer k (t, stamp) →
    ∃ (env : nbe.EnvId) (e : Std.U32) (σ : CEnv) (τ : CVal), k.val = env.val * 2 ^ 32 + e.val ∧
      EnvRep R env σ ∧ ReadsVal R t τ ∧ ScopedBy σ.Below τ ∧
      UsableBy (G.handles.env env) (G.handles.val t) ∧
      InferEvidence W G (G.handles.env env) stamp.val σ e τ
  eval : ∀ (k : Std.U64) (v : nbe.V), TableHas R.s.eval k v →
    ∃ (env : nbe.EnvId) (e : Std.U32) (σ : CEnv) (a : CVal),
      k.val = env.val * 2 ^ 32 + e.val ∧ EnvRep R env σ ∧ ReadsVal R v a ∧ ScopedBy σ.Below a ∧
      UsableBy (G.handles.env env) (G.handles.val v) ∧
      EvalEvidence W G.locals (G.handles.env env) σ e a
  domains : ∀ (v : nbe.V) (slot : nbe.Slot), R.s.vals.val[v.val]? = some slot →
    slot.dom ≠ nbe.NONE → ∃ a D, ReadsVal R v a ∧ ReadsVal R slot.dom D ∧ ScopedBy a.Below D ∧
      UsableBy (G.handles.val v) (G.handles.val slot.dom) ∧
      DomainEvidence W G.locals (G.handles.val v) a D
  whnf : ∀ (v : nbe.V) (slot : nbe.Slot) (r : nbe.V), R.s.vals.val[v.val]? = some slot →
    Memo slot.whnf = some r → ∃ a b, ReadsVal R v a ∧ ReadsVal R r b ∧ ScopedBy a.Below b ∧
      UsableBy (G.handles.val v) (G.handles.val r) ∧
      Evidence W G.locals (G.handles.val v) (.whnf a b)
  red : ∀ (v : nbe.V) (slot : nbe.Slot) (r : nbe.V), R.s.vals.val[v.val]? = some slot →
    Memo slot.red = some r → r.val ≠ U32.max - 1 → ∃ a b, ReadsVal R v a ∧ ReadsVal R r b ∧
      ScopedBy a.Below b ∧ UsableBy (G.handles.val v) (G.handles.val r) ∧
      Evidence W G.locals (G.handles.val v) (.step a b)
  equal : ∀ (i : Nat) (hi : i < 2) (k : Std.U64), TableHas (R.s.equal.val[i]'(by simpa using hi)) k () →
    ∃ (x y : nbe.V) (a b : CVal), (k.val = x.val * 2 ^ 32 + y.val ∨ k.val = y.val * 2 ^ 32 + x.val) ∧
      ReadsVal R x a ∧ ReadsVal R y b ∧
      ConversionEvidence W G.locals ((G.handles.val x).join (G.handles.val y)) a b
  checked : ∀ (k : Std.U64) (t : nbe.V), TableHas R.s.checked k t →
    ∃ (v : nbe.V) (scope : Std.U32) (a τ : CVal), k.val = v.val * 2 ^ 32 + scope.val ∧
      ReadsVal R v a ∧ ReadsVal R t τ ∧ ScopedBy a.Below τ ∧
      UsableBy (G.handles.val v) (G.handles.val t) ∧
      ScopedValueTypingEvidence W G.locals G.scopes (G.handles.val v) scope.val a τ
  props : ∀ (v : nbe.V) (b : Bool), Kernel.Model.FiniteMap.lookup R.s.props.contents v = some b →
    ∃ a, ReadsVal R v a ∧ Evidence W G.locals (G.handles.val v) (.isProp a b)
  constTypes : ∀ (n : Std.U32) (l : nbe.List) (t : nbe.V),
    Kernel.Model.FiniteMap.lookup R.s.const_types.contents (n, l) = some t →
    ∃ us τ, R.LvlsReads l us ∧ ReadsVal R t τ ∧ Closed τ ∧ G.handles.val t = .independent ∧
      Evidence W G.locals .independent (.constType n us τ)
  unfolded : ∀ (n : Std.U32) (l : nbe.List) (t : nbe.V),
    Kernel.Model.FiniteMap.lookup R.s.unfolded.contents (n, l) = some t →
    ∃ us d value hints a, R.LvlsReads l us ∧ ReadsVal R t a ∧ Closed a ∧ W.decl n = some d ∧
      d.kind = .Definition value hints ∧ d.Safe ∧ d.params.length = us.length ∧
      G.handles.val t = .independent ∧
      Evidence W G.locals .independent (.eval (CEnv.root d.params us) value a)
  rules : ∀ (recursor rhs : Std.U32) (l : Std.U32) (t : nbe.V),
    Kernel.Model.FiniteMap.lookup R.s.rules.contents (recursor, rhs, l) = some t →
    ∃ d np ni nm nmin rs k induct us a, W.decl recursor = some d ∧
      d.kind = .Recursor np ni nm nmin rs k induct ∧ (∃ r ∈ rs.val, r.rhs = rhs) ∧
      R.LvlsReads l us ∧ d.params.length = us.length ∧ ReadsVal R t a ∧ Closed a ∧
      G.handles.val t = .independent ∧
      Evidence W G.locals .independent (.eval (CEnv.root d.params us) rhs a)
  native : ∀ n, Kernel.Model.FiniteMap.lookup R.s.native.contents n = some true → W.authorized n
  signatures : ∀ n (sig : nbe.Signature) (i : Nat),
    Kernel.Model.FiniteMap.lookup R.s.signatures.contents n = some sig → i < 64 →
    (sig.argument_props.val.testBit i = true → Evidence W G.locals .independent (.sigArg n i)) ∧
    (sig.absent.val.testBit i = true → AbsentArg W n i)
  consts : ∀ (k : Std.U64) (v : nbe.V), TableHas R.s.consts k v →
    ∃ (subst e : Std.U32) (f : Assign → Assign) (a : CVal), k.val = subst.val * 2 ^ 32 + e.val ∧
      R.SubstReads subst f ∧ ReadsVal R v a ∧ Closed a ∧ G.handles.val v = .independent ∧
      ∀ σ : CEnv, σ.subst = f → Evidence W G.locals .independent (.eval σ e a)
  literals : ∀ (e : Std.U32) (v : nbe.V), Kernel.Model.FiniteMap.lookup R.s.literals.contents e = some v →
    ∃ a, ReadsVal R v a ∧ Closed a ∧ G.handles.val v = .independent ∧
      ∀ σ : CEnv, Evidence W G.locals .independent (.eval σ e a)
  constInfer : ∀ (k : Std.U64) (t : nbe.V) (l : nbe.List) (checked : Std.U32),
    TableHas R.s.const_infer k (t, l, checked) →
    ∃ (subst e n : Std.U32) (tus : expr_ast.universe_args.UniverseArgs) (ls : List Lvl)
      (f : Assign → Assign) (τ : CVal),
      k.val = subst.val * 2 ^ 32 + e.val ∧ R.SubstReads subst f ∧ W.node e = some (.Const n tus) ∧
      W.args tus = some ls ∧ R.LvlsReads l (ls.map fun u φ => u (f φ)) ∧ ReadsVal R t τ ∧
      Closed τ ∧ G.handles.val t = .independent ∧
      Evidence W G.locals .independent (.constType n (ls.map fun u φ => u (f φ)) τ) ∧
      ∀ σ : CEnv, σ.subst = f → InferEvidence W G .independent checked.val σ e τ
  stringTypes : ∀ (e scope : Std.U32) (t : nbe.V),
    Kernel.Model.FiniteMap.lookup R.s.string_types.contents (e, scope) = some t →
    ∃ n, W.Known W.known.string n ∧ ∀ τ, W.Named n [] τ →
      ScopedEvidence W G .independent scope.val (.stringType .full (.str e) τ)
  levelEqs : Levels.LevelEqCacheWF R.names R.s.u.levels R.s.level_eqs
  scopes : ∀ (ps : alloc.vec.Vec Std.U32) (u p : Bool) (s : Std.U32),
    Kernel.Model.FiniteMap.lookup R.s.scopes.contents (ps, u, p) = some s →
    ∃ cps, List.Forall₂ (fun p n => ∃ ln, Spec.NameReads R.names p ln ∧
      n = ConLeche.Name.ofLeanName ln) ps.val cps ∧ G.scopes s.val = some cps
  sorts : ∀ (l : Std.U32) (v : nbe.V), Kernel.Model.FiniteMap.lookup R.s.sorts.contents l = some v →
    ∃ u, R.LvlReads l u ∧ ReadsVal R v (.sort u) ∧ G.handles.val v = .independent
  natIds : ∀ (b : num_bigint.biguint.BigUint) (v : nbe.V),
    Kernel.Model.FiniteMap.lookup R.s.nat_ids.contents b = some v →
    ∃ k, Spec.NatReads b k ∧ ReadsVal R v (.nat k) ∧ G.handles.val v = .independent
  vars : ∀ (k : Std.U64) (v : nbe.V), TableHas R.s.vars k v →
    ∃ (level : Std.U32) (ty : nbe.V) (τ : CVal), k.val = level.val * 2 ^ 32 + ty.val ∧
      ReadsVal R ty τ ∧ ReadsVal R v (.neutral (.rigid level.val τ) []) ∧
      UsableBy (G.handles.val ty) (G.handles.val v)
  heads : ∀ (k : Std.U64) (v : nbe.V), TableHas R.s.heads k v →
    ∃ (n : Std.U32) (l : nbe.List) (us : List Lvl) (c : nbe.Class), k.val = n.val * 2 ^ 32 + l.val ∧ R.LvlsReads l us ∧
      ReadsVal R v (.neutral (.const n us c) []) ∧ G.handles.val v = .independent
  apps : ∀ (k : Std.U64) (v : nbe.V), TableHas R.s.apps k v →
    ∃ (f a : nbe.V) (h : CHead) (es : List CElim) (ca : CVal), k.val = f.val * 2 ^ 32 + a.val ∧ ReadsVal R f (.neutral h es) ∧
      ReadsVal R a ca ∧ ReadsVal R v (.neutral h (es ++ [.app ca])) ∧
      UsableBy ((G.handles.val f).join (G.handles.val a)) (G.handles.val v)
  projApps : ∀ (f : nbe.V) (elim : nbe.Elim) (v : nbe.V),
    Kernel.Model.FiniteMap.lookup R.s.proj_apps.contents (f, elim) = some v →
    ∃ h es ce, ReadsVal R f (.neutral h es) ∧ Reads R .elim elim ce ∧
      ReadsVal R v (.neutral h (es ++ [ce])) ∧ UsableBy (G.handles.val f) (G.handles.val v)
  extended : ∀ (k : Std.U64) (e : nbe.EnvId), TableHas R.s.extended k e →
    ∃ (parent : nbe.EnvId) (value : nbe.V), k.val = parent.val * 2 ^ 32 + value.val ∧
      (R.envAt parent).isSome ∧ (R.slotVal value).isSome ∧ (R.envAt e).isSome ∧
      UsableBy ((G.handles.env parent).join (G.handles.val value)) (G.handles.env e)
  frameIds : ∀ (h : Std.U64) (f : nbe.EnvId), TableHas R.s.frame_ids h f →
    ∃ node fr σ, R.envAt f = some node ∧ node.frame ≠ nbe.NONE ∧
      R.s.frames.val[node.frame.val]? = some fr ∧ EnvRep R f σ ∧
      (∀ i v, i < node.len.val → fr.mask.val.testBit i → frameValue R.s fr i = some v →
        (R.slotVal v).isSome) ∧
      ∀ Δ, (∀ i v, i < node.len.val → fr.mask.val.testBit i → frameValue R.s fr i = some v →
        (G.handles.val v).Allows Δ) → (G.handles.env f).Allows Δ
  pruned : ∀ (e : nbe.EnvId) (node : nbe.EnvNode), R.s.envs.val[e.val]? = some node →
    node.pruned ≠ nbe.ROOT → ∃ σ σ', EnvRep R e σ ∧ EnvRep R node.pruned σ' ∧
      σ'.subst = σ.subst ∧ (∀ i, σ'.cell i = if node.pruned_mask.val.testBit i then σ.cell i else none) ∧
      UsableBy (G.handles.env e) (G.handles.env node.pruned)
  substIds : ∀ (n : Std.U32) (l : nbe.List) (s : Std.U32),
    Kernel.Model.FiniteMap.lookup R.s.subst_ids.contents (n, l) = some s →
    ∃ sb d us, R.s.substs.val[s.val]? = some sb ∧ W.decl n = some d ∧ R.LvlsReads l us ∧
      EnvRep R sb.root (.mk (if d.params.length = us.length then substOf d.params us else id) []) ∧
      G.handles.env sb.root = .independent
  substLevels : ∀ (s l r : Std.U32),
    Kernel.Model.FiniteMap.lookup R.s.subst_levels.contents (s, l) = some r →
    ∃ f u, R.SubstReads s f ∧ R.LvlReads l u ∧ R.LvlReads r fun φ => u (f φ)
  substLists : ∀ (s : Std.U32) (l r : nbe.List),
    Kernel.Model.FiniteMap.lookup R.s.subst_lists.contents (s, l) = some r →
    ∃ f us, R.SubstReads s f ∧ R.LvlsReads l us ∧ R.LvlsReads r (us.map fun u φ => u (f φ))
  imported : ∀ (l r : Std.U32), Kernel.Model.FiniteMap.lookup R.s.imported.contents l = some r →
    ∃ u, W.level l = some u ∧ R.LvlReads r u
  constLists : ∀ (e : Std.U32) (l : nbe.List),
    Kernel.Model.FiniteMap.lookup R.s.const_lists.contents e = some l →
    ∃ n tus ls, W.node e = some (.Const n tus) ∧ W.args tus = some ls ∧ R.LvlsReads l ls
  listIds : ∀ (b : Slice Std.U32) (l : nbe.List),
    Kernel.Model.FiniteMap.lookup R.s.list_ids.contents b = some l → R.s.lists.val[l.val]? = some b
  localIds : ∀ (c i ty : Std.U32) (value : Option Std.U32) (v : nbe.V),
    Kernel.Model.FiniteMap.lookup R.s.local_ids.contents (c, i, ty, value) = some v →
    (R.slotVal v).isSome ∧ (G.handles.val v = .independent ∨ G.handles.val v = .dependent c.val)

/-- Every current frame its origin allows can use a checked entry for
infer-only inference by forgetting its checks. Rescoping keeps the frame's
local context. -/
theorem InferEvidence.io {W G origin stamp σ e τ}
    (h : InferEvidence W G origin stamp σ e τ)
    (Δ : Ctx) (hc : Δ.Current G.locals) (ho : origin.Allows Δ) : InferD W Δ .io σ e τ := by
  obtain ⟨h0, hany, hs⟩ := h
  by_cases z : stamp = 0
  · exact h0 z Δ hc ho
  by_cases a : stamp = anyScope
  · exact .ioOfFull (ps := Δ.params) (sc := Δ.scope) (hany a _ hc ho)
  · obtain ⟨ps, _, hf⟩ := hs z a
    have ho' : origin.Allows (Δ.rescope ps stamp) := by cases origin <;> exact ho
    exact .ioOfFull (hf (Δ.rescope ps stamp) hc rfl rfl ho')

theorem Evidence.replay {W W' T origin f} (hx : WorldExtends W W') (hc : W.Closed)
    (h : Evidence W T origin f) : Evidence W' T origin f :=
  fun Δ hΔ ho => hx.derives hc (h Δ hΔ ho)

/-- Either orientation of cached conversion replays in a later world. -/
theorem ConversionEvidence.replay {W W' T o a b} (hx : WorldExtends W W') (hc : W.Closed)
    (h : ConversionEvidence W T o a b) : ConversionEvidence W' T o a b := by
  intro Δ hΔ ho
  exact (h Δ hΔ ho).imp (hx.derives hc) (hx.derives hc)

theorem ScopedEvidence.replay {W W' G origin stamp f} (hx : WorldExtends W W')
    (hc : W.Closed) (h : ScopedEvidence W G origin stamp f) :
    ScopedEvidence W' G origin stamp f := by
  obtain ⟨ps, hps, hf⟩ := h
  exact ⟨ps, hps, fun Δ hΔ hp hsc ho => hx.derives hc (hf Δ hΔ hp hsc ho)⟩

theorem InferEvidence.replay {W W' G origin stamp σ e τ}
    (hx : WorldExtends W W') (hc : W.Closed)
    (h : InferEvidence W G origin stamp σ e τ) :
    InferEvidence W' G origin stamp σ e τ :=
  ⟨fun z => (h.1 z).replay hx hc, fun a => (h.2.1 a).replay hx hc,
    fun z a => (h.2.2 z a).replay hx hc⟩

/-- A variant check replays its actual derivation and both fitting endpoint tags. -/
theorem VariantVTypeD.replay {W W' frame grade subject type}
    (growth : WorldExtends W W') (closed : W.Closed)
    (checked : VariantVTypeD W frame grade subject type) :
    VariantVTypeD W' frame grade subject type := by
  obtain ⟨actual, related, derived⟩ := checked
  exact ⟨actual, related.mono (fun _ _ fitting => growth.classFits fitting), growth.derives closed derived⟩

/-- Memoized variant typing persists through declaration-world extension. -/
theorem ValueTypingEvidence.replay {W W' T origin grade subject type}
    (growth : WorldExtends W W') (closed : W.Closed)
    (checked : ValueTypingEvidence W T origin grade subject type) :
    ValueTypingEvidence W' T origin grade subject type :=
  fun frame current allowed => (checked frame current allowed).replay growth closed

/-- Scoped memoized variant typing retains its scope and actual checking witness in a later world. -/
theorem ScopedValueTypingEvidence.replay {W W' locals scopes origin stamp subject type}
    (growth : WorldExtends W W') (closed : W.Closed)
    (checked : ScopedValueTypingEvidence W locals scopes origin stamp subject type) :
    ScopedValueTypingEvidence W' locals scopes origin stamp subject type := by
  obtain ⟨parameters, present, checked⟩ := checked
  exact ⟨parameters, present, fun frame current params scope allowed =>
    (checked frame current params scope allowed).replay growth closed⟩

/-- Cache entries retain their exact readings and derivations in a later
declaration world. -/
theorem CacheOK.replay {W W' G R} (hx : WorldExtends W W') (hc : W.Closed)
    (h : CacheOK W G R) : CacheOK W' G R where
  types v t ht := by
    obtain ⟨a, τ, ha, hτ, hs, hu, hd⟩ := h.types v t ht
    exact ⟨a, τ, ha, hτ, hs, hu, hd.replay hx hc⟩
  infer k t stamp ht := by
    obtain ⟨env, e, σ, τ, hk, he, hτ, hs, hu, hev⟩ := h.infer k t stamp ht
    exact ⟨env, e, σ, τ, hk, he, hτ, hs, hu, hev.replay hx hc⟩
  eval k v ht := by
    obtain ⟨env, e, σ, a, hk, he, ha, hs, hu, hev⟩ := h.eval k v ht
    exact ⟨env, e, σ, a, hk, he, ha, hs, hu, hev.replay hx hc⟩
  domains v slot hs hd := by
    obtain ⟨a, D, ha, hD, hsc, hu, hev⟩ := h.domains v slot hs hd
    exact ⟨a, D, ha, hD, hsc, hu, hev.replay hx hc⟩
  whnf v slot r hs hm := by
    obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := h.whnf v slot r hs hm
    exact ⟨a, b, ha, hb, hsc, hu, hev.replay hx hc⟩
  red v slot r hs hm hst := by
    obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := h.red v slot r hs hm hst
    exact ⟨a, b, ha, hb, hsc, hu, hev.replay hx hc⟩
  equal i hi k hk := by
    obtain ⟨x, y, a, b, hkey, ha, hb, hev⟩ := h.equal i hi k hk
    exact ⟨x, y, a, b, hkey, ha, hb, hev.replay hx hc⟩
  checked k t hk := by
    obtain ⟨v, sc, a, τ, hkey, ha, hτ, hs, hu, hev⟩ := h.checked k t hk
    exact ⟨v, sc, a, τ, hkey, ha, hτ, hs, hu, hev.replay hx hc⟩
  props v b hp := by
    obtain ⟨a, ha, hev⟩ := h.props v b hp
    exact ⟨a, ha, hev.replay hx hc⟩
  constTypes n l t ht := by
    obtain ⟨us, τ, hus, hτ, hs, hi, hev⟩ := h.constTypes n l t ht
    exact ⟨us, τ, hus, hτ, hs, hi, hev.replay hx hc⟩
  unfolded n l t ht := by
    obtain ⟨us, d, value, hints, a, hus, ha, hb, hd, hk, hs, hl, hi, hev⟩ := h.unfolded n l t ht
    exact ⟨us, d, value, hints, a, hus, ha, hb, hx.decl _ _ hd, hk, hs, hl, hi, hev.replay hx hc⟩
  rules recursor rhs l t ht := by
    obtain ⟨d, np, ni, nm, nmin, rs, k, induct, us, a, hd, hk, hr, hus, hl, ha, hb, hi, hev⟩ :=
      h.rules recursor rhs l t ht
    exact ⟨d, np, ni, nm, nmin, rs, k, induct, us, a, hx.decl _ _ hd, hk, hr, hus, hl, ha, hb,
      hi, hev.replay hx hc⟩
  native n hn := hx.authorized n (h.native n hn)
  signatures n sig i hs hi :=
    ⟨fun hb => ((h.signatures n sig i hs hi).1 hb).replay hx hc,
      fun hb => hx.absentArg ((h.signatures n sig i hs hi).2 hb)⟩
  consts k v hk := by
    obtain ⟨subst, e, f, a, hkey, hf, ha, hb, hi, hev⟩ := h.consts k v hk
    exact ⟨subst, e, f, a, hkey, hf, ha, hb, hi, fun σ hσ => (hev σ hσ).replay hx hc⟩
  literals e v hl := by
    obtain ⟨a, ha, hb, hi, hev⟩ := h.literals e v hl
    exact ⟨a, ha, hb, hi, fun σ => (hev σ).replay hx hc⟩
  constInfer k t l checked hk := by
    obtain ⟨subst, e, n, tus, ls, f, τ, hkey, hf, hn, hargs, hl, hτ, hb, hi, hct, hev⟩ :=
      h.constInfer k t l checked hk
    exact ⟨subst, e, n, tus, ls, f, τ, hkey, hf, hx.node _ _ hn, hx.args hargs, hl, hτ, hb, hi,
      hct.replay hx hc, fun σ hσ => (hev σ hσ).replay hx hc⟩
  stringTypes e scope t hs := by
    obtain ⟨n, hn, hev⟩ := h.stringTypes e scope t hs
    refine ⟨n, by rw [hx.known]; exact hx.known' hn, fun τ hτ => ?_⟩
    obtain ⟨c, hcf, rfl⟩ := hτ
    rcases hcf with hcf | hcf
    · obtain ⟨-, hd⟩ := hn
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hd
      exact (hev _ ⟨c, Or.inl (hcf.trans (hx.cls hd)), rfl⟩).replay hx hc
    · exact (hev _ ⟨c, Or.inr hcf, rfl⟩).replay hx hc
  levelEqs := h.levelEqs
  scopes := h.scopes
  sorts := h.sorts
  natIds := h.natIds
  vars := h.vars
  heads := h.heads
  apps := h.apps
  projApps := h.projApps
  extended := h.extended
  frameIds := h.frameIds
  pruned := h.pruned
  substIds l n s hs := by
    obtain ⟨sb, d, us, hsb, hd, hus, hr, hi⟩ := h.substIds l n s hs
    exact ⟨sb, d, us, hsb, hx.decl _ _ hd, hus, hr, hi⟩
  substLevels := h.substLevels
  substLists := h.substLists
  imported l r hl := by
    obtain ⟨u, hu, hr⟩ := h.imported l r hl
    exact ⟨u, hx.level _ _ hu, hr⟩
  constLists e l hl := by
    obtain ⟨n, tus, ls, hn, ha, hr⟩ := h.constLists e l hl
    exact ⟨n, tus, ls, hx.node _ _ hn, hx.args ha, hr⟩
  listIds := h.listIds
  localIds := h.localIds

end Kernel.Proof.Nbe
