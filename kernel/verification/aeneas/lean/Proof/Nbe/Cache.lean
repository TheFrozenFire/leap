import Proof.Nbe.Reads
import Proof.Nbe.Judgments
import Proof.Nbe.Rebuild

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

theorem piUses (hx : WorldExtends W W') {P} (h : PiUses W P) : PiUses W' P := by
  cases P <;> simp only [PiUses] at h ⊢ <;> exact hx.mentions h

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
    | (rw [hx.known]; exact hx.known' ‹_›)

end WorldExtends

/-! ## Cache evidence -/

/-- The scope identities the store has issued, with their universe parameters. -/
abbrev Scopes := Nat → Option (List ConLeche.Name)

/-- The checking scope of terms whose checks no declaration context affects. -/
def anyScope : Nat := nbe.ANY_SCOPE.val

/-- A cached judgment replays in every frame compatible with its origin, at
every binder depth. -/
def Evidence (W : World) (origin : LocalOrigin) (f : Form) : Prop :=
  ∀ Δ : Ctx, origin.Allows Δ → Derives W Δ f

/-- A judgment checked in scope `stamp` replays in the compatible frames of that
scope, whose universe parameters are the scope's. -/
def ScopedEvidence (W : World) (scopes : Scopes) (origin : LocalOrigin) (stamp : Nat)
    (f : Form) : Prop :=
  ∃ ps, scopes stamp = some ps ∧
    ∀ Δ : Ctx, Δ.params = ps → Δ.scope = stamp → origin.Allows Δ → Derives W Δ f

/-- A cached evaluation replays in every compatible frame. -/
abbrev EvalEvidence (W : World) (origin : LocalOrigin) (σ : CEnv) (e : Std.U32) (a : CVal) :
    Prop := Evidence W origin (.eval σ e a)

/-- A cached value type replays in every compatible frame. -/
abbrev TypeEvidence (W : World) (origin : LocalOrigin) (a τ : CVal) : Prop :=
  Evidence W origin (.vtype .io a τ)

/-- A domain memo replays in every compatible frame. -/
abbrev DomainEvidence (W : World) (origin : LocalOrigin) (a D : CVal) : Prop :=
  Evidence W origin (.dom a D)

/-- An unchecked entry certifies infer-only inference in compatible frames;
an `ANY_SCOPE` entry full inference in every checking scope of those frames;
another checked entry full inference in its recorded checking scope. -/
def InferEvidence (W : World) (scopes : Scopes) (origin : LocalOrigin) (stamp : Nat)
    (σ : CEnv) (e : Std.U32) (τ : CVal) : Prop :=
  (stamp = 0 → Evidence W origin (.infer .io σ e τ)) ∧
  (stamp = anyScope → Evidence W origin (.infer .full σ e τ)) ∧
  (stamp ≠ 0 → stamp ≠ anyScope → ScopedEvidence W scopes origin stamp (.infer .full σ e τ))

/-- A stored pair of an open-addressing table. -/
def TableHas {α : Type} (t : table.Table α) (k : Std.U64) (x : α) : Prop :=
  (k, x) ∈ t.slots.val ∧ k ≠ table.EMPTY

/-- The value of a store slot's memo field when it is set. -/
def Memo (m : Std.U32) : Option nbe.V := if m = nbe.NONE then none else some m

/-- The insertion-time local-context snapshots of cache entries and memos. These
are ghost records indexed by the runtime keys. A memo forced from an older
closure records the locals present when the memo is written. -/
structure CacheOrigins where
  infer : Std.U64 → LocalOrigin
  eval : Std.U64 → LocalOrigin
  types : nbe.V → LocalOrigin
  domains : nbe.V → LocalOrigin
  whnf : nbe.V → LocalOrigin
  red : nbe.V → LocalOrigin
  equal : Nat → Std.U64 → LocalOrigin
  checked : Std.U64 → LocalOrigin
  props : nbe.V → LocalOrigin

/-- A result is scoped by its key: below every rigid level the key is below. -/
def ScopedBy (key : Nat → Prop) (r : CVal) : Prop := ∀ k, key k → r.Below k

/-- The caches hold replayable evidence: their keys and results read as codes
with cache-free derivations in every frame compatible with the insertion-time
local context, and results scoped by their keys. The inference, evaluation, value-type and domain caches; the
weak head normal form and head reduct memos; the conversion tables; checked
types per scope; the proposition test; constant types, definition values and
recursor rules; leaf evaluation and constant inference; checked string
literals; the native gate; and the proof arguments of signatures. -/
structure CacheOK (W : World) (scopes : Scopes) (origins : CacheOrigins) (R : Rd) : Prop where
  types : ∀ v t, Kernel.Model.FiniteMap.lookup R.s.types.contents v = some t →
    ∃ a τ, ReadsVal R v a ∧ ReadsVal R t τ ∧ ScopedBy a.Below τ ∧
      TypeEvidence W (origins.types v) a τ
  infer : ∀ (k : Std.U64) (t : nbe.V) (stamp : Std.U32), TableHas R.s.infer k (t, stamp) →
    ∃ (env : nbe.EnvId) (e : Std.U32) (σ : CEnv) (τ : CVal), k.val = env.val * 2 ^ 32 + e.val ∧
      EnvRep R env σ ∧ ReadsVal R t τ ∧ ScopedBy σ.Below τ ∧
      InferEvidence W scopes (origins.infer k) stamp.val σ e τ
  eval : ∀ (k : Std.U64) (v : nbe.V), TableHas R.s.eval k v →
    ∃ (env : nbe.EnvId) (e : Std.U32) (σ : CEnv) (a : CVal),
      k.val = env.val * 2 ^ 32 + e.val ∧ EnvRep R env σ ∧ ReadsVal R v a ∧ ScopedBy σ.Below a ∧
      EvalEvidence W (origins.eval k) σ e a
  domains : ∀ (v : nbe.V) (slot : nbe.Slot), R.s.vals.val[v.val]? = some slot →
    slot.dom ≠ nbe.NONE → ∃ a D, ReadsVal R v a ∧ ReadsVal R slot.dom D ∧ ScopedBy a.Below D ∧
      DomainEvidence W (origins.domains v) a D
  whnf : ∀ (v : nbe.V) (slot : nbe.Slot) (r : nbe.V), R.s.vals.val[v.val]? = some slot →
    Memo slot.whnf = some r → ∃ a b, ReadsVal R v a ∧ ReadsVal R r b ∧ ScopedBy a.Below b ∧
      Evidence W (origins.whnf v) (.whnf a b)
  red : ∀ (v : nbe.V) (slot : nbe.Slot) (r : nbe.V), R.s.vals.val[v.val]? = some slot →
    Memo slot.red = some r → r.val ≠ U32.max - 1 → ∃ a b, ReadsVal R v a ∧ ReadsVal R r b ∧
      ScopedBy a.Below b ∧ Evidence W (origins.red v) (.step a b)
  equal : ∀ (i : Nat) (hi : i < 2) (k : Std.U64), TableHas (R.s.equal.val[i]'(by simpa using hi)) k () →
    ∃ (x y : nbe.V) (a b : CVal), (k.val = x.val * 2 ^ 32 + y.val ∨ k.val = y.val * 2 ^ 32 + x.val) ∧
      ReadsVal R x a ∧ ReadsVal R y b ∧ Evidence W (origins.equal i k) (.conv a b)
  checked : ∀ (k : Std.U64) (t : nbe.V), TableHas R.s.checked k t →
    ∃ (v : nbe.V) (scope : Std.U32) (a τ : CVal), k.val = v.val * 2 ^ 32 + scope.val ∧
      ReadsVal R v a ∧ ReadsVal R t τ ∧ ScopedBy a.Below τ ∧
      ScopedEvidence W scopes (origins.checked k) scope.val (.vtype .full a τ)
  props : ∀ (v : nbe.V) (b : Bool), Kernel.Model.FiniteMap.lookup R.s.props.contents v = some b →
    ∃ a, ReadsVal R v a ∧ Evidence W (origins.props v) (.isProp a b)
  constTypes : ∀ (n : Std.U32) (l : nbe.List) (t : nbe.V),
    Kernel.Model.FiniteMap.lookup R.s.const_types.contents (n, l) = some t →
    ∃ us τ, R.LvlsReads l us ∧ ReadsVal R t τ ∧ (∀ k, τ.Below k) ∧
      Evidence W .independent (.constType n us τ)
  unfolded : ∀ (n : Std.U32) (l : nbe.List) (t : nbe.V),
    Kernel.Model.FiniteMap.lookup R.s.unfolded.contents (n, l) = some t →
    ∃ us d value hints a, R.LvlsReads l us ∧ ReadsVal R t a ∧ (∀ k, a.Below k) ∧ W.decl n = some d ∧
      d.kind = .Definition value hints ∧ d.Safe ∧ d.params.length = us.length ∧
      Evidence W .independent (.eval (CEnv.root d.params us) value a)
  rules : ∀ (rhs : Std.U32) (l : Std.U32) (t : nbe.V),
    Kernel.Model.FiniteMap.lookup R.s.rules.contents (rhs, l) = some t →
    ∃ n d np ni nm nmin rs k induct us a, W.decl n = some d ∧
      d.kind = .Recursor np ni nm nmin rs k induct ∧ (∃ r ∈ rs.val, r.rhs = rhs) ∧
      R.LvlsReads l us ∧ d.params.length = us.length ∧ ReadsVal R t a ∧ (∀ k, a.Below k) ∧
      Evidence W .independent (.eval (CEnv.root d.params us) rhs a)
  native : ∀ n, Kernel.Model.FiniteMap.lookup R.s.native.contents n = some true → W.authorized n
  signatures : ∀ n (sig : nbe.Signature) (i : Nat),
    Kernel.Model.FiniteMap.lookup R.s.signatures.contents n = some sig → i < 64 →
    sig.argument_props.val.testBit i = true → Evidence W .independent (.sigArg n i)

/-- Every compatible frame can use a checked entry for infer-only inference
by forgetting its checks. Rescoping preserves its local context. -/
theorem InferEvidence.io {W scopes origin stamp σ e τ}
    (h : InferEvidence W scopes origin stamp σ e τ)
    (Δ : Ctx) (ho : origin.Allows Δ) : InferD W Δ .io σ e τ := by
  obtain ⟨h0, hany, hs⟩ := h
  by_cases z : stamp = 0
  · exact h0 z Δ ho
  by_cases a : stamp = anyScope
  · exact .ioOfFull (ps := Δ.params) (sc := Δ.scope) (hany a _ ho)
  · obtain ⟨ps, _, hf⟩ := hs z a
    have ho' : origin.Allows (Δ.rescope ps stamp) := by cases origin <;> exact ho
    exact .ioOfFull (hf (Δ.rescope ps stamp) rfl rfl ho')

theorem Evidence.replay {W W' origin f} (hx : WorldExtends W W') (hc : W.Closed)
    (h : Evidence W origin f) : Evidence W' origin f :=
  fun Δ ho => hx.derives hc (h Δ ho)

theorem ScopedEvidence.replay {W W' scopes origin stamp f} (hx : WorldExtends W W')
    (hc : W.Closed) (h : ScopedEvidence W scopes origin stamp f) :
    ScopedEvidence W' scopes origin stamp f := by
  obtain ⟨ps, hps, hf⟩ := h
  exact ⟨ps, hps, fun Δ hp hsc ho => hx.derives hc (hf Δ hp hsc ho)⟩

theorem InferEvidence.replay {W W' scopes origin stamp σ e τ}
    (hx : WorldExtends W W') (hc : W.Closed)
    (h : InferEvidence W scopes origin stamp σ e τ) :
    InferEvidence W' scopes origin stamp σ e τ :=
  ⟨fun z => (h.1 z).replay hx hc, fun a => (h.2.1 a).replay hx hc,
    fun z a => (h.2.2 z a).replay hx hc⟩

/-- Cache entries retain their exact readings and compatible-frame derivations
in a later declaration world. -/
theorem CacheOK.replay {W W' scopes origins R} (hx : WorldExtends W W') (hc : W.Closed)
    (h : CacheOK W scopes origins R) : CacheOK W' scopes origins R where
  types v t ht := by
    obtain ⟨a, τ, ha, hτ, hs, hd⟩ := h.types v t ht
    exact ⟨a, τ, ha, hτ, hs, hd.replay hx hc⟩
  infer k t stamp ht := by
    obtain ⟨env, e, σ, τ, hk, he, hτ, hs, hev⟩ := h.infer k t stamp ht
    exact ⟨env, e, σ, τ, hk, he, hτ, hs, hev.replay hx hc⟩
  eval k v ht := by
    obtain ⟨env, e, σ, a, hk, he, ha, hs, hev⟩ := h.eval k v ht
    exact ⟨env, e, σ, a, hk, he, ha, hs, hev.replay hx hc⟩
  domains v slot hs hd := by
    obtain ⟨a, D, ha, hD, hsc, hev⟩ := h.domains v slot hs hd
    exact ⟨a, D, ha, hD, hsc, hev.replay hx hc⟩
  whnf v slot r hs hm := by
    obtain ⟨a, b, ha, hb, hsc, hev⟩ := h.whnf v slot r hs hm
    exact ⟨a, b, ha, hb, hsc, hev.replay hx hc⟩
  red v slot r hs hm hst := by
    obtain ⟨a, b, ha, hb, hsc, hev⟩ := h.red v slot r hs hm hst
    exact ⟨a, b, ha, hb, hsc, hev.replay hx hc⟩
  equal i hi k hk := by
    obtain ⟨x, y, a, b, hkey, ha, hb, hev⟩ := h.equal i hi k hk
    exact ⟨x, y, a, b, hkey, ha, hb, hev.replay hx hc⟩
  checked k t hk := by
    obtain ⟨v, sc, a, τ, hkey, ha, hτ, hs, hev⟩ := h.checked k t hk
    exact ⟨v, sc, a, τ, hkey, ha, hτ, hs, hev.replay hx hc⟩
  props v b hp := by
    obtain ⟨a, ha, hev⟩ := h.props v b hp
    exact ⟨a, ha, hev.replay hx hc⟩
  constTypes n l t ht := by
    obtain ⟨us, τ, hus, hτ, hs, hev⟩ := h.constTypes n l t ht
    exact ⟨us, τ, hus, hτ, hs, hev.replay hx hc⟩
  unfolded n l t ht := by
    obtain ⟨us, d, value, hints, a, hus, ha, hb, hd, hk, hs, hl, hev⟩ := h.unfolded n l t ht
    exact ⟨us, d, value, hints, a, hus, ha, hb, hx.decl _ _ hd, hk, hs, hl, hev.replay hx hc⟩
  rules rhs l t ht := by
    obtain ⟨n, d, np, ni, nm, nmin, rs, k, induct, us, a, hd, hk, hr, hus, hl, ha, hb, hev⟩ :=
      h.rules rhs l t ht
    exact ⟨n, d, np, ni, nm, nmin, rs, k, induct, us, a, hx.decl _ _ hd, hk, hr, hus, hl, ha, hb,
      hev.replay hx hc⟩
  native n hn := hx.authorized n (h.native n hn)
  signatures n sig i hs hi hb := (h.signatures n sig i hs hi hb).replay hx hc

end Kernel.Proof.Nbe
