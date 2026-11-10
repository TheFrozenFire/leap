import Proof.Nbe.Issuance
import Proof.Nbe.Lookup
import Proof.Nbe.TermScope
import Proof.Nbe.UniverseSupport
import Proof.Nbe.EvaluationCodeBE
import Proof.Nbe.PrefixCodeBE
import Proof.Nbe.DomainPrefixInv
import Proof.Nbe.StringCodeBE
import Proof.Nbe.Use
import Proof.Nbe.VariantEvidence
import Proof.Nbe.TagVariantSupport
import Proof.Nbe.TermStore
import Proof.Nbe.TermRootDefs
import Proof.Nbe.SpineMetadata
import Proof.Nbe.RootEnv
import Proof.Nbe.TableClearable
import Proof.Nbe.Readback
import Proof.Terms.StoreInvariant

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint Lean.Order

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option synthInstance.maxSize 1000000000000000
set_option maxSynthPendingDepth 256
set_option maxHeartbeats 2000000

/-! ## The evaluator's invariant -/

/-- The engine's term view is the world's frozen term storage. -/
def TermsMatch (W : World) (self : nbe.Engine) : Prop :=
  ∀ view e n, nbe.Engine.view self = ok view → nbe.View.node view e = ok n → W.node e = some n

/-- Every occupied source universe handle has a reading and its exact world interpretation. -/
def LevelsComplete (W : World) (en : nbe.Engine) : Prop :=
  ∀ j node, (Spec.arenaData en.t.u.levels)[j.val]? = some node →
    ∃ u, Spec.LevelReads en.env.name_keys en.t.u.levels j u ∧
      W.level j = some (fun φ => ConLeche.Level.eval φ u)

/-- A stored declaration reads as a declaration record: the same type term,
kind and flags, and its universe parameters as structural names. -/
structure DeclInfoReads (e : env.Environment) (d : env.Decl) (di : DeclInfo) : Prop where
  ty : di.ty = d.ty
  kind : di.kind = d.kind
  unsafe_ : di.unsafe_ = d.unsafe_
  partial_ : di.partial_ = d.partial
  params : List.Forall₂ (Spec.CNameReads e) d.params.val di.params

/-- Declared constructors structurally named `Nat.zero` and `Nat.succ` are the
world's known Nat constructors. -/
def NatConstructorCompleteness (W : World) (e : env.Environment) : Prop :=
  ∀ n d parent params fields, W.decl n = some d →
    d.kind = .Constructor parent params fields →
    (Spec.CNameReads e n ConLeche.natZeroName → W.Known W.known.nat_zero n) ∧
    (Spec.CNameReads e n ConLeche.natSuccName → W.Known W.known.nat_succ n)

/-- The world is the engine's: its term storage and environment, its frozen term
view, term universe levels, the declaration lookup of the environment with its
installer invariant, the known constants, which include every declared
constructor named `Nat.zero` or `Nat.succ`, the native operations constant names
identify, and the native gate. A call keeping its world keeps the engine's term
storage and environment. -/
structure StructuralWorldMatches (W : World) (names : verified_arena.Arena env.NameKey)
    (en : nbe.Engine) : Prop where
  nameKeys : names = en.env.name_keys
  terms : TermsMatch W en
  levels : ∀ j u, W.level j = some u → ∃ u', Spec.LevelReads names en.t.u.levels j u' ∧
    u = fun φ => ConLeche.Level.eval φ u'
  decls : ∀ n, (∃ d di, Spec.lookupDecl en.env n = ok (some d) ∧ W.decl n = some di ∧
      DeclInfoReads en.env d di) ∨ (Spec.lookupDecl en.env n = ok none ∧ W.decl n = none)
  installer : ∃ image, Spec.InstallerInvariant en.t en.env image
  known : W.known = en.known
  natOp : ∀ n s, (Spec.arenaData en.env.names)[n.val]? = some s →
    nbe.nat_op (alloc.sync.Arc.deref s) = ok (W.natOp n)
  authorized : ∀ n, native.authorized en.t en.env n = ok true → W.authorized n
  levelsComplete : LevelsComplete W en
  natConstructors : NatConstructorCompleteness W en.env
  storage : en.t = W.terms
  environment : en.env = W.environment
  /-- Installed constructor field counts fit the runtime projection representation. -/
  constructorFields : ∀ handle declaration,
    Spec.lookupDecl en.env handle = ok (some declaration) →
    ∀ parent params fields, declaration.kind = .Constructor parent params fields → fields.val ≤ U32.max
  /-- Installed declaration syntax has local closure and support in its own universe parameters. -/
  declarationUniverses : DeclarationUniverseSupport W

/-- A declared constant's handle has the structural name read by its declaration. -/
theorem StructuralWorldMatches.declName {W names en n di} (world : StructuralWorldMatches W names en)
    (declared : W.decl n = some di) : ∃ nm, Spec.CNameReads en.env n nm := by
  rcases world.decls n with ⟨d, info, lookup, _, _⟩ | ⟨lookup, absent⟩
  · obtain ⟨image, installer⟩ := world.installer
    have reading := installer.reading
    cases reading with
    | image coverage slots =>
      obtain ⟨slot, _, read⟩ := Spec.forall₂_mem_left slots (List.mem_range.mpr (coverage n d lookup))
      cases read with
      | missing bound missing =>
        have eq : U32.ofNat n.val bound = n := UScalar.eq_of_val_eq rfl
        rw [eq, lookup] at missing
        cases Result.ok_injective missing
      | present bound found read =>
        have eq : U32.ofNat n.val bound = n := UScalar.eq_of_val_eq rfl
        rw [eq, lookup] at found
        cases Result.ok_injective found
        exact ⟨_, installer.lookup.keys n d lookup ▸ read.name⟩
  · rw [declared] at absent
    cases absent

/-- The engine's checking frame: its binder depth, checking scope and universe
parameters, local context, and term-level locals. Each local of the frame is the
store's local for the engine's local of that index, of the type its term
evaluates to, and that type mentions no rigid variable (`Engine::local`
evaluates it under `ROOT`, and term-level locals are created outside every
binder); every local the store created in the current context is one. -/
structure FrameMatches (W : World) (names : verified_arena.Arena env.NameKey) (Δ : Ctx)
    (en : nbe.Engine) : Prop where
  depth : Δ.depth = en.d.val
  scope : Δ.scope = en.scope.val
  params : List.Forall₂ (Spec.CNameReads en.env) en.params.val Δ.params
  context : Δ.context = en.s.context.val
  locals : ∀ i l, Δ.locals i = some l → ∃ info term, en.locals.val[i]? = some (term, l.value) ∧
    en.s.locals.val[l.id]? = some info ∧ info.index.val = i ∧ info.value = l.value ∧
    ReadsVal (Rd.ofEngine names en) info.ty l.ty ∧ EvalD W Δ (.mk id []) term l.ty
  rigidFree : ∀ i l, Δ.locals i = some l → l.ty.Below 0
  created : ∀ (i : Std.U32) ty value v,
    Kernel.Model.FiniteMap.lookup en.s.local_ids.contents (en.s.context, i, ty, value) = some v →
    ∃ l, Δ.locals i.val = some l ∧ ReadsVal (Rd.ofEngine names en) v (l.code i.val)
  termLocals : Δ.termLocals = en.locals.val
  recorded : ∀ (i : U32) l, Δ.locals i.val = some l →
    ∃ ty v, en.locals.val[i.val]? = some (ty, l.value) ∧
      Kernel.Model.FiniteMap.lookup en.s.local_ids.contents (en.s.context, i, ty, l.value) = some v

/-- Every value, environment, spine and level-list identity of the store is
below `STUCK`, the bound `nbe.id` enforces on allocation, so no packed table key
built from one is the empty-slot marker. -/
structure StoreBounds (s : nbe.Store) : Prop where
  vals : s.vals.val.length ≤ U32.max - 1
  envs : s.envs.val.length ≤ U32.max - 1
  spines : s.spines.val.length ≤ U32.max - 1
  lists : s.lists.val.length ≤ U32.max - 1

/-- Store facts outside the caches: the extension table, constant-head classes
that fit the world, spine metadata, the identity root environment, universe
storage, and allocation bounds. -/
structure StoreInv (W : World) (R : Rd) : Prop where
  extended : ExtendedOK R
  classes : ∀ v n l c sp, R.slotVal v = some (.Neutral (.Const n l c) sp) → W.ClassFits n c
  emptySpine : (R.s.spines.val[0]?).isSome
  rootEnv : EnvRep R nbe.ROOT (.mk id [])
  /-- The initialized level-list zero is empty. -/
  emptyLevels : R.LvlsReads 0#u32 []
  spines : SpineMetadata R.s.spines
  /-- Canonical zero and readable, topologically ordered universe storage.
  Preservation is supplied by the constructor and substitution specifications in `Proof/Levels`. -/
  universes : Levels.UniversesWF R.names R.s.u
  /-- A string value retains a frozen string-literal term. -/
  strings : ∀ v e, R.slotVal v = some (.Str e) → ∃ s, W.node e = some (.Str s)
  bounds : StoreBounds R.s
  /-- Framed environments have occupied frame records and selected captured slots. -/
  frameStorage : FrameStorage R

/-- The identity root environment, in Reduction's representation vocabulary. -/
theorem StoreInv.root {W R} (h : StoreInv W R) : RootEnv R := h.rootEnv

/-- The evaluator's invariant in frame `Δ`: the frame, current for the ghost
local table and with its positive checking scope below `ANY_SCOPE`, issued at its universe parameters; the
world agreeing with the engine; the store facts; the context-tagged cache
evidence; and coherent handle origins. -/
structure Inv (W : World) (G : Ghost) (Δ : Ctx) (names : verified_arena.Arena env.NameKey)
    (en : nbe.Engine) : Prop where
  frame : FrameMatches W names Δ en
  current : Δ.Current G.locals
  scope : G.scopes Δ.scope = some Δ.params ∧ 0 < Δ.scope ∧ Δ.scope < anyScope
  world : StructuralWorldMatches W names en
  store : StoreInv W (Rd.ofEngine names en)
  cache : CacheOK W G (Rd.ofEngine names en)
  handles : HandlesOK W G.handles (Rd.ofEngine names en)
  termScopes : FrameTermScopes W G Δ (Rd.ofEngine names en)
  prefixes : StorePrefixInv W (Rd.ofEngine names en)
  termStore : TermViewWF W en
  /-- Every stored closure, local definition and frame declaration references occupied source syntax. -/
  termRoots : TermRoots W (Rd.ofEngine names en) Δ
  /-- Zero occupied-slot counters exclude stored entries in every table reset reads. -/
  clearable : StoreClearable en.s
  /-- Replayed memos preserve every local declaration prefix containing their immutable keys. -/
  memoPrefixes : MemoPrefixes W (Rd.ofEngine names en)
  /-- Every recorded local context has rigid-free local types. -/
  localFresh : ∀ c i l, G.locals c i = some l → l.ty.Below 0

/-- The domain projection of the invariant's memo-prefix certificates. -/
theorem Inv.domainPrefixes {W G Δ names en} (h : Inv W G Δ names en) :
    DomainPrefixes W (Rd.ofEngine names en) := h.memoPrefixes.domains

/-- Every current frame of the ghost table has rigid-free local types. -/
theorem Inv.rigidFree_of_current {W G Δ names en} (hi : Inv W G Δ names en)
    {δ : Ctx} (hc : δ.Current G.locals) : ∀ i l, δ.locals i = some l → l.ty.Below 0 := by
  intro i l hl
  rw [hc] at hl
  exact hi.localFresh _ _ _ hl

/-- A constant node's structural name is present in the engine's environment. -/
theorem Inv.constName {W G Δ names en e n us} (inv : Inv W G Δ names en)
    (node : W.node e = some (.Const n us)) : ∃ nm, Spec.CNameReads en.env n nm := by
  obtain ⟨assignment, valid, _, _, source, _⟩ := inv.termStore
  have stored := source e _ node
  obtain ⟨expr, read⟩ := valid.reads e _ stored
  obtain ⟨actual, raw, read⟩ := Terms.exprReads_node read
  rw [stored] at raw
  cases raw
  cases read with
  | const hn _ => exact ⟨_, ⟨_, hn, rfl⟩⟩

/-- A projection node's structural name is present in the engine's environment. -/
theorem Inv.projName {W G Δ names en e n i a} (inv : Inv W G Δ names en)
    (node : W.node e = some (.Proj n i a)) : ∃ nm, Spec.CNameReads en.env n nm := by
  obtain ⟨assignment, valid, _, _, source, _⟩ := inv.termStore
  have stored := source e _ node
  obtain ⟨expr, read⟩ := valid.reads e _ stored
  obtain ⟨actual, raw, read⟩ := Terms.exprReads_node read
  rw [stored] at raw
  cases raw
  cases read with
  | proj hn _ => exact ⟨_, ⟨_, hn, rfl⟩⟩

/-- A frame after a call: the same depth, scope and local context, with more locals. -/
structure FrameGrows (Δ Δ' : Ctx) : Prop where
  depth : Δ'.depth = Δ.depth
  scope : Δ'.scope = Δ.scope
  context : Δ'.context = Δ.context
  extends_ : FrameExtends Δ Δ'
  termLocals : Δ'.termLocals = Δ.termLocals

theorem FrameGrows.refl (Δ : Ctx) : FrameGrows Δ Δ := ⟨rfl, rfl, rfl, FrameExtends.refl Δ, rfl⟩

theorem FrameGrows.trans {Δ Δ' Δ'' : Ctx} (h : FrameGrows Δ Δ') (h' : FrameGrows Δ' Δ'') :
    FrameGrows Δ Δ'' :=
  ⟨h'.depth.trans h.depth, h'.scope.trans h.scope, h'.context.trans h.context,
    ⟨h'.extends_.params.trans h.extends_.params,
      fun i l hl => h'.extends_.locals i l (h.extends_.locals i l hl)⟩,
    h'.termLocals.trans h.termLocals⟩

/-! ## Contract shapes -/

/-- What an engine call returning `out` establishes from an engine `self`
satisfying the invariant in frame `Δ`, on Rust error as on success: the
invariant for an extended ghost state, in which every existing handle keeps its
origin, and a grown frame, and append-only growth of the store; a returned
value moreover satisfies `Q` in the grown frame. -/
def EnginePost (W : World) (names : verified_arena.Arena env.NameKey) (G : Ghost) (Δ : Ctx)
    (self : nbe.Engine) {α : Type} (out : core.result.Result α nbe.Failure × nbe.Engine)
    (Q : Ctx → Ghost → Rd → α → Prop) : Prop :=
  ∃ G' Δ', GhostExtends G G' (Rd.ofEngine names self) ∧ FrameGrows Δ Δ' ∧
    Inv W G' Δ' names out.2 ∧ EngineExtends G G' (Rd.ofEngine names self) (Rd.ofEngine names out.2) ∧
    ∀ v, out.1 = .Ok v → Q Δ' G' (Rd.ofEngine names out.2) v

/-- A returned value reads as a code scoped by the inputs, usable wherever the
inputs' origin `o` is, and related to them by `rel` in every current frame `o`
allows at the call's checking scope, so that a caller may record it as cache
evidence for its key. -/
def ValOut (key : Nat → Prop) (o : LocalOrigin) (rel : Ctx → CVal → Prop) (Δ' : Ctx) (G' : Ghost)
    (R : Rd) (v : nbe.V) : Prop :=
  ∃ b, ReadsVal R v b ∧ ScopedBy key b ∧ UsableBy o (G'.handles.val v) ∧
    AtOrigin G' o Δ' fun Δ'' => rel Δ'' b

/-- The origin of evaluating or inferring term `e` under environment `env`. -/
noncomputable def Ghost.termOrigin (G : Ghost) (W : World) (Δ : Ctx) (env : nbe.EnvId)
    (e : Std.U32) : LocalOrigin :=
  (G.handles.env env).join (Nbe.termOrigin W Δ e)

/-- The origin of a pair of values. -/
def Ghost.pairOrigin (G : Ghost) (v w : nbe.V) : LocalOrigin :=
  (G.handles.val v).join (G.handles.val w)

/-- The contract of an evaluator entry point: from a usable environment reading
as `σ`, scoped below the binder depth, a returned value is an evaluation of the
term. -/
def EvalSemantics (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.EnvId → Std.U32 →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ (self : nbe.Engine) env e out, f self env e = ok out →
    ∀ G Δ σ, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ → σ.Below Δ.depth →
      G.UsableEnv Δ env → TermScoped W Δ.termLocals.length e →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut σ.Below (G.termOrigin W Δ env e) (fun Δ'' a => EvalD W Δ'' σ e a) Δ' G')

/-- Evaluation preserves the prefix of all term-level locals reachable from its roots.
The store prefix invariant records this property for local types and evaluation memos. -/
def EvalFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.EnvId → Std.U32 →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ (self : nbe.Engine) env e out, f self env e = ok out →
    ∀ G Δ σ, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      σ.Below Δ.depth → G.UsableEnv Δ env → TermScoped W Δ.termLocals.length e →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → TermScoped W n e → σ.LocalPrefix W n →
      LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2) ∧
        ∀ v, out.1 = .Ok v → PrefixValReads W n (Rd.ofEngine names out.2) v

/-- Evaluation supplies both its judgment and its local-creation footprint. -/
def EvalContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.EnvId → Std.U32 →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  EvalSemantics W names f ∧ EvalFootprintContract W names f

/-- The footprint and prefix invariant of a normal value result, including Rust errors. -/
def PrefixPost (W : World) (names : verified_arena.Arena env.NameKey) (n : Nat)
    (self : nbe.Engine) (out : core.result.Result nbe.V nbe.Failure × nbe.Engine) : Prop :=
  LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2) ∧
    ∀ v, out.1 = .Ok v → PrefixValReads W n (Rd.ofEngine names out.2) v

/-- Lambda consumption preserves the bound of its captured environment and residual body. -/
def PrefixLamPost (W : World) (names : verified_arena.Arena env.NameKey) (n : Nat)
    (self : nbe.Engine)
    (out : core.result.Result (nbe.EnvId × U32 × Usize) nbe.Failure × nbe.Engine) : Prop :=
  LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2) ∧
    ∀ r, out.1 = .Ok r → PrefixEnvReads W n (Rd.ofEngine names out.2) r.1 ∧ TermScoped W n r.2.1

/-- A unary evaluation helper preserves the prefix of its input code. -/
def ValFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self v out, f self v = ok out → ∀ G Δ a,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a → a.Below Δ.depth → G.UsableVal Δ v →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n → PrefixPost W names n self out

/-- Binary evaluation preserves the common prefix of both operands. -/
def Val2FootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.V → Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self v w out, f self v w = ok out → ∀ G Δ a b,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a → ReadsVal (Rd.ofEngine names self) w b →
    a.Below Δ.depth → b.Below Δ.depth → G.UsableVal Δ v → G.UsableVal Δ w →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n → b.LocalPrefix W n →
      PrefixPost W names n self out

/-- Projection preserves the prefix of the projected value. -/
def ProjectFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → U32 → U32 → Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self v decl field out, f self v decl field = ok out → ∀ G Δ a,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a → a.Below Δ.depth → G.UsableVal Δ v →
    (∃ nm, Spec.CNameReads self.env decl nm) →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n → PrefixPost W names n self out

/-- Lazy local lookup returns the current context's stored local at the requested index. -/
def LocalSemantics (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → U32 → Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self i out, f self i = ok out → ∀ G Δ, Inv W G Δ names self →
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut (fun _ => True) (.dependent Δ.context)
        (fun Δ'' a => ∃ l, Δ''.locals i.val = some l ∧ a = l.code i.val) Δ' G')

/-- Lazy local creation changes only its own index and locals reachable from its type. -/
def LocalFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → U32 → Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self i out, f self i = ok out → ∀ G Δ, Inv W G Δ names self →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → i.val < n → PrefixPost W names n self out

/-- The contract of inference: the grade is full when checking. -/
def InferContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → Bool → nbe.EnvId → Std.U32 →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ (self : nbe.Engine) check env e out, f self check env e = ok out →
    ∀ G Δ σ, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ → σ.Below Δ.depth →
      G.UsableEnv Δ env → TermScoped W Δ.termLocals.length e →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut σ.Below (G.termOrigin W Δ env e)
          (fun Δ'' τ => InferD W Δ'' (if check then .full else .io) σ e τ) Δ' G')

/-- The contract of an operation on one usable value, relating its code to the result's. -/
def ValContract (W : World) (names : verified_arena.Arena env.NameKey)
    (rel : Ctx → CVal → CVal → Prop)
    (f : nbe.Engine → nbe.V → Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) :
    Prop :=
  ∀ (self : nbe.Engine) v out, f self v = ok out →
    ∀ G Δ a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a → a.Below Δ.depth →
      G.UsableVal Δ v →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut a.Below (G.handles.val v) (fun Δ'' b => rel Δ'' a b) Δ' G')

/-- Unary evaluation with an origin-independent result and evidence. -/
def IndependentValContract (W : World) (names : verified_arena.Arena env.NameKey)
    (rel : Ctx → CVal → CVal → Prop)
    (f : nbe.Engine → nbe.V → Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self v out, f self v = ok out → ∀ G Δ a,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a → a.Below Δ.depth → G.UsableVal Δ v →
    EnginePost W names G Δ self out
      (fun Δ' G' => ValOut a.Below .independent (fun Δ'' b => rel Δ'' a b) Δ' G')

/-- The contract of an operation on two usable values. -/
def Val2Contract (W : World) (names : verified_arena.Arena env.NameKey)
    (rel : Ctx → CVal → CVal → CVal → Prop)
    (f : nbe.Engine → nbe.V → nbe.V →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) :
    Prop :=
  ∀ (self : nbe.Engine) v w out, f self v w = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a →
      ReadsVal (Rd.ofEngine names self) w b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ v → G.UsableVal Δ w →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut (fun k => a.Below k ∧ b.Below k) (G.pairOrigin v w)
          (fun Δ'' c => rel Δ'' a b c) Δ' G')

/-- A positive spine comparison derives conversion under its matching-head premise. -/
def SpineContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.V → Result (core.result.Result Bool nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self x y out, f self x y = ok out →
    ∀ G Δ hx ex hy ey, Inv W G Δ names self →
      ReadsVal (Rd.ofEngine names self) x (.neutral hx ex) →
      ReadsVal (Rd.ofEngine names self) y (.neutral hy ey) →
      (CVal.neutral hx ex).Below Δ.depth → (CVal.neutral hy ey).Below Δ.depth →
      G.UsableVal Δ x → G.UsableVal Δ y → SameHead hx hy →
      EnginePost W names G Δ self out (fun d g _ b => b = true →
        AtOrigin g (G.pairOrigin x y) d fun d' => ConvD W d' (.neutral hx ex) (.neutral hy ey) ∨ ConvD W d' (.neutral hy ey) (.neutral hx ex))

/-- The contract of conversion: a positive verdict is a conversion derivation. -/
def ConvContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.V →
      Result (core.result.Result Bool nbe.Failure × nbe.Engine)) :
    Prop :=
  ∀ (self : nbe.Engine) v w out, f self v w = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a →
      ReadsVal (Rd.ofEngine names self) w b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ v → G.UsableVal Δ w →
      EnginePost W names G Δ self out fun Δ' G' _ r =>
        r = true → AtOrigin G' (G.pairOrigin v w) Δ' fun Δ'' => ConvD W Δ'' a b ∨ ConvD W Δ'' b a

/-- Conversion of a successor pair implies conversion of the original pair,
even after the local table grows. -/
def ConvTransfer (W : World) (T : LocalTable) (o : LocalOrigin) (a b a' b' : CVal) : Prop :=
  ∀ T', LocalTable.Grows T T' → ∀ Δ, Δ.Current T' → o.Allows Δ →
    (ConvD W Δ a' b' ∨ ConvD W Δ b' a') → ConvD W Δ a b ∨ ConvD W Δ b a

/-- A conversion step either certifies its positive verdict, or supplies a
scoped, usable successor pair with a persistent conversion continuation. -/
def ConvStepOut (W : World) (key : Nat → Prop) (o : LocalOrigin) (a b : CVal)
    (Δ : Ctx) (G : Ghost) (R : Rd) : nbe.Step → Prop
  | .Done verdict => verdict = true → AtOrigin G o Δ fun Δ'' => ConvD W Δ'' a b ∨ ConvD W Δ'' b a
  | .Next x y => ∃ a' b', ReadsVal R x a' ∧ ReadsVal R y b' ∧
      ScopedBy key a' ∧ ScopedBy key b' ∧
      UsableBy o (G.handles.val x) ∧ UsableBy o (G.handles.val y) ∧
      ConvTransfer W G.locals o a b a' b'

/-- A conversion transition preserves the evaluator invariant and certifies
both final verdicts and the continuation represented by a successor pair. -/
def ConvStepContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.V →
      Result (core.result.Result nbe.Step nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self x y out, f self x y = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x a →
      ReadsVal (Rd.ofEngine names self) y b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ x → G.UsableVal Δ y →
      EnginePost W names G Δ self out
        (ConvStepOut W (fun d => a.Below d ∧ b.Below d) (G.pairOrigin x y) a b)

/-- Budgeted congruence certifies every positive result and preserves the evaluator. -/
def CongruentContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.V → U32 →
      Result (core.result.Result Bool nbe.Failure × nbe.Engine × U32)) : Prop :=
  ∀ self x y budget out, f self x y budget = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x a →
      ReadsVal (Rd.ofEngine names self) y b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ x → G.UsableVal Δ y →
      EnginePost W names G Δ self (out.1, out.2.1) (fun Δ' G' _ result => result = true →
        AtOrigin G' (G.pairOrigin x y) Δ' fun Δ'' => Derives W Δ'' (.cong a b) ∨ Derives W Δ'' (.cong b a))

/-- The congruence continuation applies or instantiates its two captured
binders at one argument, and compares the resulting codes. -/
def CongruentClosureContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine.congruent_step.closure → (nbe.Engine × nbe.V) →
      Result (core.result.Result Bool nbe.Failure × nbe.Engine × nbe.Engine.congruent_step.closure)) : Prop :=
  ∀ useApply p q budget self x out, f (useApply, p, q, budget) (self, x) = ok out →
    ∀ G Δ P Q a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p P →
      ReadsVal (Rd.ofEngine names self) q Q → ReadsVal (Rd.ofEngine names self) x a →
      P.Below Δ.depth → Q.Below Δ.depth → a.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ q → G.UsableVal Δ x →
      EnginePost W names G Δ self (out.1, out.2.1) (fun Δ' G' _ result => result = true →
        AtOrigin G' ((G.pairOrigin p q).join (G.handles.val x)) Δ' fun Δ'' =>
          ∃ B C, Derives W Δ'' (if useApply then .apply P a B else .inst P a B) ∧
            Derives W Δ'' (if useApply then .apply Q a C else .inst Q a C) ∧
            (Derives W Δ'' (.cong B C) ∨ Derives W Δ'' (.cong C B)))

/-- The congruence binder compares bodies at the rigid variable at the caller's
 depth and restores that depth on every return. -/
def UnderCongruentContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.Engine.congruent_step.closure →
      Result (core.result.Result Bool nbe.Failure × nbe.Engine × nbe.Engine.congruent_step.closure)) : Prop :=
  ∀ self dom useApply p q budget out, f self dom (useApply, p, q, budget) = ok out →
    ∀ G Δ P Q D, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p P →
      ReadsVal (Rd.ofEngine names self) q Q → ReadsVal (Rd.ofEngine names self) dom D →
      P.Below Δ.depth → Q.Below Δ.depth → D.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ q → G.UsableVal Δ dom →
      EnginePost W names G Δ self (out.1, out.2.1) (fun Δ' G' _ result => result = true →
        AtOrigin G' ((G.pairOrigin p q).join (G.handles.val dom)) Δ' fun Δ'' =>
          ∃ B C, Derives W Δ'' (if useApply then .apply P (.rigidVar Δ.depth D) B else .inst P (.rigidVar Δ.depth D) B) ∧
            Derives W Δ'' (if useApply then .apply Q (.rigidVar Δ.depth D) C else .inst Q (.rigidVar Δ.depth D) C) ∧
            (Derives W Δ'' (.cong B C) ∨ Derives W Δ'' (.cong C B)))

/-- A comparison-cache entry with conversion evidence at its pair's origin. -/
def ConversionKey (W : World) (G : Ghost) (R : Rd) (key : U64) : Prop :=
  ∃ x y a b, (key.val = x.val * 2 ^ 32 + y.val ∨ key.val = y.val * 2 ^ 32 + x.val) ∧
    ReadsVal R x a ∧ ReadsVal R y b ∧ ConversionEvidence W G.locals (G.pairOrigin x y) a b

/-- Every visited cache key is justified by its own pair's conversion. -/
def ConversionBatch (W : World) (G : Ghost) (R : Rd) (keys : List U64) : Prop :=
  ∀ key ∈ keys, ConversionKey W G R key

/-- Conversion of the current pair justifies every comparison awaiting a verdict. -/
def PendingConversions (W : World) (G : Ghost) (R : Rd) (o : LocalOrigin)
    (a b : CVal) (keys : List U64) : Prop :=
  ∀ G' R', GhostExtends G G' R → StoreExtends R R' →
    ConversionEvidence W G'.locals o a b → ConversionBatch W G' R' keys

/-- A runtime spine comparison pair, with its argument position. -/
abbrev SpinePair := U32 × nbe.Elim × nbe.Elim

/-- Elimination pairs read as codes with scope bounds and usable arguments. -/
def ElimPairsIn (R : Rd) (G : Ghost) (key : Nat → Prop) (o : LocalOrigin)
    (pairs : List SpinePair) (codes : List (CElim × CElim)) : Prop :=
  List.Forall₂ (fun p c => Reads R .elim p.2.1 c.1 ∧ Reads R .elim p.2.2 c.2 ∧
    (∀ k, key k → CElim.BelowAll k [c.1]) ∧ (∀ k, key k → CElim.BelowAll k [c.2]) ∧
    (∀ v, p.2.1 = .App v → UsableBy o (G.handles.val v)) ∧
    (∀ v, p.2.2 = .App v → UsableBy o (G.handles.val v))) pairs codes

/-- A positive elimination comparison converts arguments and matches projections. -/
def ElimPairD (W : World) (Δ : Ctx) : CElim × CElim → Prop
  | (.app a, .app b) => ConvD W Δ a b ∨ ConvD W Δ b a
  | (.proj n i, .proj m j) => n = m ∧ i = j
  | _ => False

/-- Every remaining elimination pair has a positive comparison. -/
def ElimPairsD (W : World) (Δ : Ctx) : List (CElim × CElim) → Prop
  | [] => True
  | c :: cs => ElimPairD W Δ c ∧ ElimPairsD W Δ cs

/-- The contract of the proposition test: either verdict is derived. -/
def PropContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → Result (core.result.Result Bool nbe.Failure × nbe.Engine)) :
    Prop :=
  ∀ (self : nbe.Engine) v out, f self v = ok out →
    ∀ G Δ a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a → a.Below Δ.depth →
      G.UsableVal Δ v →
      EnginePost W names G Δ self out fun Δ' G' _ r =>
        AtOrigin G' (G.handles.val v) Δ' fun Δ'' => Derives W Δ'' (.isProp a r)

/-- The contract of one head reduction step: a reduct is derived; no reduct promises nothing. -/
def StepContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V →
      Result (core.result.Result (Option nbe.V) nbe.Failure × nbe.Engine)) : Prop :=
  ∀ (self : nbe.Engine) v out, f self v = ok out →
    ∀ G Δ a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a → a.Below Δ.depth →
      G.UsableVal Δ v →
      EnginePost W names G Δ self out fun Δ' G' R o =>
        ∀ r, o = some r →
          ValOut a.Below (G.handles.val v) (fun Δ'' b => Derives W Δ'' (.step a b)) Δ' G' R r

/-- An optional reduct of one usable value, with evidence at that value's origin. -/
def OptionalValContract (W : World) (names : verified_arena.Arena env.NameKey)
    (rel : Ctx → CVal → CVal → Prop)
    (f : nbe.Engine → nbe.V →
      Result (core.result.Result (Option nbe.V) nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self v out, f self v = ok out →
    ∀ G Δ a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a →
      a.Below Δ.depth → G.UsableVal Δ v →
      EnginePost W names G Δ self out (fun d g R opt => ∀ r, opt = some r →
        ValOut a.Below (G.handles.val v) (fun d' b => rel d' a b) d g R r)

/-- A constant-headed helper derives a step at its source handle's origin. -/
def ConstStepContract (W : World) (names : verified_arena.Arena env.NameKey)
    (classes : nbe.Class → Prop)
    (f : nbe.Engine → Std.U32 → nbe.List → Std.U32 →
      Result (core.result.Result (Option nbe.V) nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self n levels sp out, f self n levels sp = ok out →
    ∀ G Δ v us cls es, Inv W G Δ names self → classes cls →
      (Rd.ofEngine names self).slotVal v = some (.Neutral (.Const n levels cls) sp) →
      ReadsVal (Rd.ofEngine names self) v (.neutral (.const n us cls) es) →
      (CVal.neutral (.const n us cls) es).Below Δ.depth → G.UsableVal Δ v →
      EnginePost W names G Δ self out fun d g R opt => ∀ r, opt = some r →
        ValOut (CVal.neutral (.const n us cls) es).Below (G.handles.val v)
          (fun d' b => Derives W d' (.step (.neutral (.const n us cls) es) b)) d g R r

/-- The unfolding helper retains the handle used to key its step memo. -/
def UnfoldContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → Std.U32 → nbe.List → Std.U32 →
      Result (core.result.Result (Option nbe.V) nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self v n levels sp out, f self v n levels sp = ok out →
    ∀ G Δ us es, Inv W G Δ names self →
      (Rd.ofEngine names self).slotVal v = some (.Neutral (.Const n levels .Definition) sp) →
      ReadsVal (Rd.ofEngine names self) v (.neutral (.const n us .Definition) es) →
      (CVal.neutral (.const n us .Definition) es).Below Δ.depth → G.UsableVal Δ v →
      EnginePost W names G Δ self out fun d g R opt => ∀ r, opt = some r →
        ValOut (CVal.neutral (.const n us .Definition) es).Below (G.handles.val v)
          (fun d' b => Derives W d' (.step (.neutral (.const n us .Definition) es) b)) d g R r

/-- The step callback reads the same head and spine as its source handle. -/
def StepClosureContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine.step.closure → nbe.Engine →
      Result (core.result.Result (Option nbe.V) nbe.Failure × nbe.Engine)) : Prop :=
  ∀ head sp v self out, f (head, sp, v) self = ok out →
    ∀ G Δ a, Inv W G Δ names self →
      (Rd.ofEngine names self).slotVal v = some (.Neutral head sp) →
      ReadsVal (Rd.ofEngine names self) v a → a.Below Δ.depth → G.UsableVal Δ v →
      EnginePost W names G Δ self out fun d g R opt => ∀ r, opt = some r →
        ValOut a.Below (G.handles.val v) (fun d' b => Derives W d' (.step a b)) d g R r

/-- Evaluation of a safe definition body at matching universe arguments. -/
def DefinitionD (W : World) (Δ : Ctx) (n : Std.U32) (us : List Lvl) (a : CVal) : Prop :=
  ∃ d value hints, W.decl n = some d ∧ d.kind = .Definition value hints ∧ d.Safe ∧
    d.params.length = us.length ∧ EvalD W Δ (CEnv.root d.params us) value a

/-- Definition bodies and their memo entries are independent of local contexts. -/
def DefinitionContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → Std.U32 → nbe.List →
      Result (core.result.Result (Option nbe.V) nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self n levels out, f self n levels = ok out →
    ∀ G Δ us, Inv W G Δ names self → (Rd.ofEngine names self).LvlsReads levels us →
      EnginePost W names G Δ self out fun d g R opt => ∀ r, opt = some r →
        ValOut (fun _ => True) .independent (fun d' a => DefinitionD W d' n us a) d g R r

/-- Native arithmetic derives a definition-class step at its represented source's origin. -/
def NativeArithmeticContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → Std.U32 → Std.U32 →
      Result (core.result.Result (Option nbe.V) nbe.Failure × nbe.Engine)) : Prop :=
  ConstStepContract W names (fun cls => cls = .Definition) (fun self n _ sp => f self n sp)

/-- The contract of projection evaluation. -/
def ProjectContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → Std.U32 → Std.U32 →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ (self : nbe.Engine) v n i out, f self v n i = ok out →
    ∀ G Δ a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a → a.Below Δ.depth →
      G.UsableVal Δ v → (∃ nm, Spec.CNameReads self.env n nm) →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut a.Below (G.handles.val v)
          (fun Δ'' b => Derives W Δ'' (.project a n i.val b)) Δ' G')

/-- The contract of an operation returning a universe level of its value. -/
def LevelContract (W : World) (names : verified_arena.Arena env.NameKey)
    (rel : Ctx → CVal → Lvl → Prop)
    (f : nbe.Engine → nbe.V → Result (core.result.Result Std.U32 nbe.Failure × nbe.Engine)) :
    Prop :=
  ∀ (self : nbe.Engine) v out, f self v = ok out →
    ∀ G Δ a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a → a.Below Δ.depth →
      G.UsableVal Δ v →
      EnginePost W names G Δ self out fun Δ' G' R l =>
        ∃ u, R.LvlReads l u ∧ AtOrigin G' (G.handles.val v) Δ' fun Δ'' => rel Δ'' a u

/-- The contract of projection typing: the grade is full when checking. -/
def ProjTypeContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.V → Std.U32 → Std.U32 → Bool →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ (self : nbe.Engine) s st n i check out, f self s st n i check = ok out →
    ∀ G Δ a T, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) s a →
      ReadsVal (Rd.ofEngine names self) st T → a.Below Δ.depth → T.Below Δ.depth →
      G.UsableVal Δ s → G.UsableVal Δ st →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut (fun k => a.Below k ∧ T.Below k) (G.pairOrigin s st) (fun Δ'' τ =>
          ProjTypeD W Δ'' (if check then .full else .io) a T n i.val τ) Δ' G')

/-- The contract of a constant's type at universe arguments: an independent result. -/
def ConstTypeContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → Std.U32 → nbe.List →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ (self : nbe.Engine) n l out, f self n l = ok out →
    ∀ G Δ us, Inv W G Δ names self → (Rd.ofEngine names self).LvlsReads l us →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut (fun _ => True) .independent
          (fun Δ'' T => Derives W Δ'' (.constType n us T)) Δ' G')

/-- The contract of a string literal's type: the grade is full when checking. -/
def StringTypeContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → Bool →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ (self : nbe.Engine) v check out, f self v check = ok out →
    ∀ G Δ e, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v (.str e) → (CVal.str e).Below Δ.depth →
      G.UsableVal Δ v →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut (CVal.str e).Below (G.handles.val v)
          (fun Δ'' τ => Derives W Δ'' (.stringType (if check then .full else .io) (.str e) τ)) Δ' G')

/-- The contract of reading a value as a numeral. -/
def AsNatContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V →
      Result (core.result.Result (Option num_bigint.biguint.BigUint) nbe.Failure ×
        nbe.Engine)) :
    Prop :=
  ∀ (self : nbe.Engine) v out, f self v = ok out →
    ∀ G Δ a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a → a.Below Δ.depth →
      G.UsableVal Δ v →
      EnginePost W names G Δ self out fun Δ' G' _ o =>
        ∀ b, o = some b → ∃ k, Spec.NatReads b k ∧
          AtOrigin G' (G.handles.val v) Δ' fun Δ'' => Derives W Δ'' (.asNat a k)

/-- Numeral recognition with the number of constructor successors already traversed. -/
def AsNatLoopContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.V → nbe.Engine → Std.U64 →
      Result (core.result.Result (Option num_bigint.biguint.BigUint) nbe.Failure × nbe.Engine)) : Prop :=
  ∀ v self succs out, f v self succs = ok out →
    ∀ G Δ a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a → a.Below Δ.depth →
      G.UsableVal Δ v →
      EnginePost W names G Δ self out fun Δ' G' _ o =>
        ∀ b, o = some b → ∃ k, Spec.NatReads b (k + succs.val) ∧
          AtOrigin G' (G.handles.val v) Δ' fun Δ'' => Derives W Δ'' (.asNat a k)

/-- Stored arguments with codes, scope bounds and origins under one input key. -/
def ArgsIn (R : Rd) (G : Ghost) (key : Nat → Prop) (o : LocalOrigin)
    (vs : List nbe.V) (codes : List CVal) : Prop :=
  List.Forall₂ (fun v a => ReadsVal R v a ∧ ScopedBy key a ∧
    UsableBy o (G.handles.val v)) vs codes

/-- Telescope instantiation followed by the weak-head domain of its next binder. -/
def MajorTailD (W : World) (Δ : Ctx) (T : CVal) (args : List CVal) (D : CVal) : Prop :=
  ∃ R P, Derives W Δ (.instMany T args R) ∧ WhnfD W Δ R P ∧ IsPi P ∧
    Derives W Δ (.dom P D)

/-- The major-premise loop consumes its remaining arguments and returns the next domain. -/
def MajorLoopContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : core.slice.iter.Iter nbe.V → nbe.Engine → Std.U32 → nbe.List → nbe.V →
      Result (Sum (core.result.Result nbe.V nbe.Failure × nbe.Engine)
        (core.result.Result nbe.V nbe.Failure × nbe.Engine))) : Prop :=
  ∀ iter self n levels ty out, f iter self n levels ty = ok out →
    ∀ G Δ T args key o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) ty T →
      ScopedBy key T → UsableBy o (G.handles.val ty) → key Δ.depth → o.Allows Δ →
      ArgsIn (Rd.ofEngine names self) G key o (iter.slice.val.drop iter.i) args →
      EnginePost W names G Δ self (match out with | .inl p | .inr p => p)
        (fun d g => ValOut key o (fun d' D => MajorTailD W d' T args D) d g)

/-- The major premise of a constant applied to a prefix of its arguments. -/
def MajorContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → Std.U32 → nbe.List → Slice nbe.V →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self n levels pre out, f self n levels pre = ok out →
    ∀ G Δ us args key o, Inv W G Δ names self →
      (Rd.ofEngine names self).LvlsReads levels us → key Δ.depth → o.Allows Δ →
      ArgsIn (Rd.ofEngine names self) G key o pre.val args →
      EnginePost W names G Δ self out
        (fun d g => ValOut key o (fun d' D => Derives W d' (.majorPremise n us args D)) d g)

/-- Same-family comparison certifies the input types at their common origin. -/
def SameFamilyContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.V →
      Result (core.result.Result Bool nbe.Failure × nbe.Engine)) :
    Prop :=
  ∀ (self : nbe.Engine) v w out, f self v w = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a →
      ReadsVal (Rd.ofEngine names self) w b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ v → G.UsableVal Δ w →
      EnginePost W names G Δ self out fun Δ' G' _ r =>
        r = true → AtOrigin G' (G.pairOrigin v w) Δ' fun Δ'' => Derives W Δ'' (.sameFamily a b)

/-- Pairwise comparison of the remaining arguments in a same-family test. -/
def SameFamilyLoopContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : core.iter.adapters.zip.Zip (core.slice.iter.Iter nbe.V) (core.slice.iter.Iter nbe.V) →
      nbe.Engine → nbe.V → nbe.V → nbe.V → nbe.V →
      Std.U32 → nbe.List → Std.U32 → Std.U32 → nbe.List → Std.U32 →
      smallvec.SmallVec (Array nbe.V 8#usize) nbe.V →
      smallvec.SmallVec (Array nbe.V 8#usize) nbe.V → Slice nbe.V → Slice nbe.V →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment →
      Result (Sum nbe.Engine (core.result.Result Bool nbe.Failure × nbe.Engine))) : Prop :=
  ∀ iter self actual expected actual1 expected1 an al asp en el esp aa ea s s1 s2 s3 e s4 s5 e1 s6 s7 e2 out, f iter self actual expected actual1 expected1 an al asp en el esp aa ea s s1 s2 s3 e s4 s5 e1 s6 s7 e2 = ok out →
    ∀ G Δ xs ys key o, Inv W G Δ names self → key Δ.depth → o.Allows Δ →
      ArgsIn (Rd.ofEngine names self) G key o (iter.fst.slice.val.drop iter.fst.i) xs →
      ArgsIn (Rd.ofEngine names self) G key o (iter.snd.slice.val.drop iter.snd.i) ys →
      xs.length = ys.length →
      EnginePost W names G Δ self
        (match out with | .inl en => (.Ok true, en) | .inr p => p)
        (fun d g _ b => b = true → AtOrigin g o d fun d' => Derives W d' (.convArgs xs ys))

/-- A positive test on a value establishes its judgment at the input origin. -/
def BoolValContract (W : World) (names : verified_arena.Arena env.NameKey)
    (rel : Ctx → CVal → Prop)
    (f : nbe.Engine → nbe.V → Result (core.result.Result Bool nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self v out, f self v = ok out →
    ∀ G Δ a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a →
      a.Below Δ.depth → G.UsableVal Δ v →
      EnginePost W names G Δ self out
        (fun d g _ b => b = true → AtOrigin g (G.handles.val v) d fun d' => rel d' a)

/-- The fields closure instantiates one binder and tests the remaining fields. -/
def FieldsClosureContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.V → (nbe.Engine × nbe.V) →
      Result (core.result.Result Bool nbe.Failure × nbe.Engine)) : Prop :=
  ∀ P self x out, f P (self, x) = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) P a →
      ReadsVal (Rd.ofEngine names self) x b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ P → G.UsableVal Δ x →
      EnginePost W names G Δ self out (fun d g _ r => r = true →
        AtOrigin g (G.pairOrigin P x) d fun d' =>
          ∃ B, InstD W d' a b B ∧ Derives W d' (.fieldsProofs B))

/-- The proof-only test certifies the application arguments of its stored spine. -/
def ProofOnlyContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → Std.U32 → nbe.List → Std.U32 →
      Result (core.result.Result Bool nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self induct levels sp out, f self induct levels sp = ok out →
    ∀ G Δ us es (key : Nat → Prop) (o : LocalOrigin), Inv W G Δ names self →
      (Rd.ofEngine names self).LvlsReads levels us → Reads (Rd.ofEngine names self) .spine sp es →
      (∀ k, key k → CElim.BelowAll k es) → (G.handles.spine sp).Refines o →
      key Δ.depth → o.Allows Δ →
      EnginePost W names G Δ self out (fun d g _ b => b = true →
        AtOrigin g o d fun d' => ∃ args, appArgs es = some args ∧ Derives W d' (.proofOnly induct us args))

/-- Instantiating a constructor's parameters and testing its remaining fields. -/
def ProofOnlyLoopContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : core.slice.iter.Iter nbe.V → nbe.Engine → Std.U32 → nbe.List → Std.U32 →
      Std.Usize → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 →
      Std.Usize → Std.Usize → Bool → Bool → Std.Usize → alloc.vec.Vec Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → nbe.V →
      smallvec.SmallVec (Array nbe.V 8#usize) nbe.V → Slice nbe.V →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment → env.Environment →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment →
      Result (Sum (core.result.Result Bool nbe.Failure × nbe.Engine)
        (core.result.Result Bool nbe.Failure × nbe.Engine))) : Prop :=
  ∀ iter self induct ls sp params ctors i v i1 params1 i2 b reflexive nested v1 b1 b2 identity ty type_args s s1 s2 e e1 s3 s4 e2 out,
    f iter self induct ls sp params ctors i v i1 params1 i2 b reflexive nested v1 b1 b2 identity ty type_args s s1 s2 e e1 s3 s4 e2 = ok out →
    ∀ G Δ T args key o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) ty T →
      ScopedBy key T → UsableBy o (G.handles.val ty) → key Δ.depth → o.Allows Δ →
      ArgsIn (Rd.ofEngine names self) G key o (iter.slice.val.drop iter.i) args →
      EnginePost W names G Δ self (match out with | .inl p | .inr p => p)
        (fun d g _ b => b = true → AtOrigin g o d fun d' =>
          ∃ B, Derives W d' (.instMany T args B) ∧ Derives W d' (.fieldsProofs B))

/-- Structure eta either retains the major or expands a non-constructor major. -/
def StructureEtaContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → Std.U32 → nbe.V →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self induct major out, f self induct major = ok out →
    ∀ G Δ m, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) major m →
      m.Below Δ.depth → G.UsableVal Δ major → ¬ IsCtorV m →
      EnginePost W names G Δ self out (fun d g =>
        ValOut m.Below (G.handles.val major) (fun d' r => Derives W d' (.iotaEta induct m r)) d g)

/-- The structure-eta loop projects and applies the remaining fields. -/
def StructureEtaLoopContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : core.ops.range.Range Std.Usize →
      nbe.Engine →
      Std.U32 →
      nbe.V →
      nbe.V →
      nbe.V →
      Std.U32 →
      nbe.List →
      Std.U32 →
      Std.Usize →
      alloc.vec.Vec Std.U32 →
      Std.U32 →
      alloc.vec.Vec Std.U32 →
      Std.U32 →
      Std.Usize →
      Std.Usize →
      Bool →
      Bool →
      Std.Usize →
      alloc.vec.Vec Std.U32 →
      Bool →
      Bool →
      Option (alloc.sync.Arc env.Identity) →
      Std.U32 →
      Std.Usize →
      smallvec.SmallVec (Array nbe.V 8#usize) nbe.V →
      nbe.V →
      nbe.V →
      env.Environment →
      Slice expr_ast.Node →
      Slice scope_backend.Meta →
      env.Environment →
      Slice expr_ast.Node →
      Slice scope_backend.Meta →
      env.Environment →
      Slice expr_ast.Node →
      Slice scope_backend.Meta →
      env.Environment →
      Slice expr_ast.Node →
      Slice scope_backend.Meta →
      env.Environment →
      Slice expr_ast.Node →
      Slice scope_backend.Meta →
      env.Environment →
      Result (Sum (nbe.V × nbe.Engine) (core.result.Result nbe.V nbe.Failure × nbe.Engine))) : Prop :=
  ∀ (iter : core.ops.range.Range Std.Usize) (self : nbe.Engine)
  (induct : Std.U32) (major : nbe.V) (ty : nbe.V) (ty1 : nbe.V) (i : Std.U32)
  (ls : nbe.List) (sp : Std.U32) (params : Std.Usize)
  (ctors : alloc.vec.Vec Std.U32) (i1 : Std.U32) (v : alloc.vec.Vec Std.U32)
  (i2 : Std.U32) (params1 : Std.Usize) (i3 : Std.Usize) (b : Bool) (reflexive : Bool) (nested : Std.Usize)
  (v1 : alloc.vec.Vec Std.U32) (b1 : Bool) (b2 : Bool) (identity : Option (alloc.sync.Arc env.Identity)) (ctor : Std.U32)
  (fields : Std.Usize)
  (type_args : smallvec.SmallVec (Array nbe.V 8#usize) nbe.V) (c : nbe.V)
  (r : nbe.V) (e : env.Environment) (s : Slice expr_ast.Node)
  (s1 : Slice scope_backend.Meta) (e1 : env.Environment)
  (s2 : Slice expr_ast.Node) (s3 : Slice scope_backend.Meta)
  (e2 : env.Environment) (s4 : Slice expr_ast.Node)
  (s5 : Slice scope_backend.Meta) (e3 : env.Environment)
  (s6 : Slice expr_ast.Node) (s7 : Slice scope_backend.Meta)
  (e4 : env.Environment) (s8 : Slice expr_ast.Node)
  (s9 : Slice scope_backend.Meta) (e5 : env.Environment) out,
    f iter self induct major ty ty1 i ls sp params ctors i1 v i2 params1 i3 b reflexive nested v1 b1 b2 identity ctor fields type_args c r e s s1 e1 s2 s3 e2 s4 s5 e3 s6 s7 e4 s8 s9 e5 = ok out →
    ∀ G Δ m acc key o, Inv W G Δ names self →
      ReadsVal (Rd.ofEngine names self) major m → ReadsVal (Rd.ofEngine names self) r acc →
      ScopedBy key m → ScopedBy key acc → UsableBy o (G.handles.val major) →
      UsableBy o (G.handles.val r) → key Δ.depth → o.Allows Δ → iter.start.val ≤ iter.end.val → iter.end.val ≤ U32.max + 1 →
      (∃ nm, Spec.CNameReads self.env induct nm) →
      EnginePost W names G Δ self
        (match out with | .inl (v, en) => (.Ok v, en) | .inr p => p)
        (fun d g => ValOut key o
          (fun d' res => Derives W d' (.etaFields m induct iter.start.val iter.end.val acc res)) d g)

/-- The contract of a binder's domain. -/
def DomainContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) :
    Prop := ValContract W names (fun Δ a D => Derives W Δ (.dom a D)) f

/-- A usable neutral head returns its type at the requested checking grade. -/
def HeadTypeContractBT (W : World) (names : verified_arena.Arena env.NameKey) (g : Grade)
    (f : nbe.Engine → nbe.Head → Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self h out, f self h = ok out → ∀ G Δ ch v,
    Inv W G Δ names self → Reads (Rd.ofEngine names self) .head h ch →
    (CVal.neutral ch []).Below Δ.depth → HeadOrigins G.handles (Rd.ofEngine names self) v h →
    G.UsableVal Δ v →
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut (CVal.neutral ch []).Below (G.handles.val v)
        (fun Δ'' τ => Derives W Δ'' (.headTy g ch τ)) Δ' G')

/-- A binder closure infers the captured body and reads a sort from its type. -/
def InferLevelContractBT (W : World) (names : verified_arena.Arena env.NameKey) (check : Bool)
    (f : nbe.Engine → nbe.EnvId → Std.U32 → nbe.V →
      Result (core.result.Result Std.U32 nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self env body a out, f self env body a = ok out →
    ∀ G Δ σ ca, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      ReadsVal (Rd.ofEngine names self) a ca → σ.Below Δ.depth → ca.Below Δ.depth →
      G.UsableEnv Δ env → G.UsableVal Δ a →
      TermScoped W Δ.termLocals.length body →
      EnginePost W names G Δ self out (fun Δ' G' R l =>
        ∃ u, R.LvlReads l u ∧ AtOrigin G'
          (((G.handles.env env).join (G.handles.val a)).join (termOrigin W Δ body)) Δ'
          fun Δ'' => ∃ T, InferD W Δ'' (if check then .full else .io) (σ.push ca) body T ∧
            WhnfD W Δ'' T (.sort u))

/-- Typing a neutral's head and complete spine types the represented neutral. -/
def SpineTypeContractBT (W : World) (names : verified_arena.Arena env.NameKey) (check : Bool)
    (f : nbe.Engine → nbe.Head → Std.U32 →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self h sp out, f self h sp = ok out → ∀ G Δ v ch es,
    Inv W G Δ names self →
    (Rd.ofEngine names self).slotVal v = some (.Neutral h sp) →
    Reads (Rd.ofEngine names self) .head h ch → Reads (Rd.ofEngine names self) .spine sp es →
    (CVal.neutral ch es).Below Δ.depth → G.UsableVal Δ v →
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut (CVal.neutral ch es).Below (G.handles.val v)
        (fun Δ'' τ => VariantVTypeD W Δ'' (if check then .full else .io) (.neutral ch es) τ) Δ' G')

/-- Applying a suspended Π returns its body under the extended environment. -/
def ApplyTermContractBT (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.EnvId → Std.U32 → nbe.V →
      Result (core.result.Result nbe.Ty nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self env b a out, f self env b a = ok out → ∀ G Δ σ ca,
    Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
    ReadsVal (Rd.ofEngine names self) a ca → σ.Below Δ.depth → ca.Below Δ.depth →
    G.UsableEnv Δ env → G.UsableVal Δ a →
    EnginePost W names G Δ self out (fun _ G' R ty =>
      ∃ inner, ty = .Term inner b ∧ EnvRep R inner (σ.push ca) ∧
        (G'.handles.env inner).Refines ((G.handles.env env).join (G.handles.val a)))

/-- A Π view retains either a suspended syntactic Π or its materialized value. -/
inductive PiReadsBT (R : Rd) : nbe.Pi → CVal → Prop
  | term {env d b σ} : EnvRep R env σ → PiReadsBT R (.Term env d b) (.pi d σ b)
  | closure {v env d b σ} : R.slotVal v = some (.Pi d env b) → EnvRep R env σ →
      PiReadsBT R (.Closure v env b) (.pi d σ b)
  | value {v P} : ReadsVal R v P → IsPi P → PiReadsBT R (.Value v) P

/-- The handles retained by a Π view determine its local origin. -/
def piOriginBT (G : Ghost) : nbe.Pi → LocalOrigin
  | .Term env .. => G.handles.env env
  | .Closure v .. | .Value v => G.handles.val v

/-- Captured Π terms retain any dependency on term-level locals. -/
def PiCapturesBT (W : World) (o : LocalOrigin) : CVal → Prop
  | .pi dom _ body => HasFree W dom ∨ HasFree W body → o ≠ .independent
  | .lamType _ _ body => HasFree W body → o ≠ .independent
  | _ => True

/-- Syntactic Π views retain the local bound of both captured terms. -/
def PiTermScopedBT (W : World) (Δ : Ctx) : nbe.Pi → Prop
  | .Term _ d b => TermScoped W Δ.termLocals.length d ∧ TermScoped W Δ.termLocals.length b
  | _ => True

/-- A Π view is scoped, usable, and carries the requested weak-head evidence. -/
def PiOutBT (W : World) (key : Nat → Prop) (o : LocalOrigin) (rel : Ctx → CVal → Prop)
    (Δ : Ctx) (G : Ghost) (R : Rd) (p : nbe.Pi) : Prop :=
  ∃ P, PiReadsBT R p P ∧ ScopedBy key P ∧ (piOriginBT G p).Refines o ∧
    (AtOrigin G o Δ fun Δ'' => rel Δ'' P) ∧ PiCapturesBT W o P ∧ PiTermScopedBT W Δ p

/-- Viewing a materialized type as a Π returns a weak-head Π view. -/
def TyPiValueContractBT (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → Result (core.result.Result nbe.Pi nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self v out, f self v = ok out → ∀ G Δ a, Inv W G Δ names self →
    ReadsVal (Rd.ofEngine names self) v a → a.Below Δ.depth → G.UsableVal Δ v →
    EnginePost W names G Δ self out (fun Δ' G' =>
      PiOutBT W a.Below (G.handles.val v) (fun Δ'' P => WhnfD W Δ'' a P) Δ' G')

/-- Viewing a suspended type as a Π retains its evaluation and weak-head evidence. -/
def TyPiTermContractBT (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.EnvId → Std.U32 →
      Result (core.result.Result nbe.Pi nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self env e out, f self env e = ok out → ∀ G Δ σ, Inv W G Δ names self →
    EnvRep (Rd.ofEngine names self) env σ → σ.Below Δ.depth → G.UsableEnv Δ env → TermScoped W Δ.termLocals.length e →
    EnginePost W names G Δ self out (fun Δ' G' =>
      PiOutBT W σ.Below (G.termOrigin W Δ env e)
        (fun Δ'' P => ∃ A, EvalD W Δ'' σ e A ∧ WhnfD W Δ'' A P) Δ' G')

/-- A materialized type or the captured term whose evaluation materializes it. -/
inductive TyCodeBT where
  | value (A : CVal)
  | term (σ : CEnv) (e : Std.U32)

/-- Materialization reads a value directly or evaluates a suspended term. -/
def MaterializesBT (W : World) (Δ : Ctx) : TyCodeBT → CVal → Prop
  | .value A, B => B = A
  | .term σ e, B => EvalD W Δ σ e B

/-- A runtime type retains its code, scoping and captured-term origin. -/
inductive TyRepBT (W : World) (G : Ghost) (Δ : Ctx) (R : Rd)
    (key : Nat → Prop) (o : LocalOrigin) : nbe.Ty → TyCodeBT → Prop
  | value {v A} : ReadsVal R v A → ScopedBy key A → (G.handles.val v).Refines o →
      TyRepBT W G Δ R key o (.Value v) (.value A)
  | term {env e σ} : EnvRep R env σ → (∀ k, key k → σ.Below k) →
      (G.termOrigin W Δ env e).Refines o → TermScoped W Δ.termLocals.length e → TyRepBT W G Δ R key o (.Term env e) (.term σ e)

/-- Instantiation either returns a value or suspends an ordinary Π body. -/
inductive InstResultBT (W : World) (Δ : Ctx) : CVal → CVal → TyCodeBT → Prop
  | value {P a T} : InstD W Δ P a T → InstResultBT W Δ P a (.value T)
  | term {dom σ body a} : InstResultBT W Δ (.pi dom σ body) a (.term (σ.push a) body)

/-- The checked arguments of one spine application. -/
def SpineArgBT (W : World) (Δ : Ctx) (g : Grade) (P a : CVal) : Prop :=
  g = .full → ∃ D ta, Derives W Δ (.dom P D) ∧ VTypeD W Δ .full a ta ∧ (ConvD W Δ D ta ∨ ConvD W Δ ta D)

/-- A typed neutral prefix retains all checks performed before its suspended
or materialized final type. -/
inductive SpineTrailBT (W : World) (Δ : Ctx) (g : Grade) (h : CHead) :
    List CElim → TyCodeBT → Prop
  | start {T} : Derives W Δ (.headTy g h T) → SpineTrailBT W Δ g h [] (.value T)
  | app {done tc T P a result} : SpineTrailBT W Δ g h done tc →
      MaterializesBT W Δ tc T → WhnfD W Δ T P → IsPi P → SpineArgBT W Δ g P a →
      InstResultBT W Δ P a result → SpineTrailBT W Δ g h (done ++ [.app a]) result
  | proj {done tc T n i T'} : SpineTrailBT W Δ g h done tc → MaterializesBT W Δ tc T →
      ProjTypeD W Δ g (.neutral h done) T n i T' →
      SpineTrailBT W Δ g h (done ++ [.proj n i]) (.value T')

/-- Elimination handles are usable wherever the enclosing neutral is usable. -/
def ElimUseBT (G : Ghost) (o : LocalOrigin) : nbe.Elim → Prop
  | .App a => (G.handles.val a).Refines o
  | .Proj .. => True

/-- The optional prefix value represents the eliminations already traversed. -/
def CurRepBT (R : Rd) (G : Ghost) (o : LocalOrigin) (h : CHead) (done : List CElim) :
    Option nbe.V → Prop
  | none => True
  | some c => ReadsVal R c (.neutral h done) ∧ (G.handles.val c).Refines o

/-- Both generated loop exits return the same evaluator result. -/
def loopResultBT {α : Type} : Sum α α → α
  | .inl a | .inr a => a

/-- The spine loop consumes its remaining eliminations, retaining the checked
prefix and the exact materialization of a suspended type. -/
def SpineLoopContractBT (W : World) (names : verified_arena.Arena env.NameKey)
    (f : smallvec.IntoIter (Array nbe.Elim 8#usize) nbe.Elim → nbe.Engine → nbe.Head → Std.U32 →
      Bool → nbe.V → Option nbe.V → nbe.Ty → Slice expr_ast.Node → Slice scope_backend.Meta →
      env.Environment → env.Environment → Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment →
      Result (Sum (core.result.Result nbe.V nbe.Failure × nbe.Engine)
        (core.result.Result nbe.V nbe.Failure × nbe.Engine))) : Prop :=
  ∀ iter self h sp check t cur ty s s1 e e1 s2 s3 e2 out,
    f iter self h sp check t cur ty s s1 e e1 s2 s3 e2 = ok out →
    ∀ G Δ v ch es done rest tc {source}, Inv W G Δ names self →
      ReadsVal (Rd.ofEngine names self) v source →
      (CVal.neutral ch es).Below Δ.depth → G.UsableVal Δ v → es = done ++ rest →
      List.Forall₂ (fun x ce => Reads (Rd.ofEngine names self) .elim x ce ∧ ElimUseBT G (G.handles.val v) x)
        iter.remaining rest →
      TyRepBT W G Δ (Rd.ofEngine names self) (CVal.neutral ch es).Below (G.handles.val v) ty tc →
      CurRepBT (Rd.ofEngine names self) G (G.handles.val v) ch done cur →
      AtOrigin G (G.handles.val v) Δ (fun Δ'' => SpineTrailBT W Δ'' (if check then .full else .io) ch done tc) →
      EnginePost W names G Δ self (loopResultBT out) (fun Δ' G' =>
        ValOut (CVal.neutral ch es).Below (G.handles.val v)
          (fun Δ'' T => VTypeD W Δ'' (if check then .full else .io) (.neutral ch es) T) Δ' G')


/-- Exact checks of represented values retain a fitting tag-variant witness. -/
theorem ValContract.variant {W names grade f}
    (checked : ValContract W names (fun frame subject type => VTypeD W frame grade subject type) f) :
    ValContract W names (fun frame subject type => VariantVTypeD W frame grade subject type) f := by
  intro self value out call G frame subject inv reading below usable
  obtain ⟨G', frame', ghost, growth, inv', store, result⟩ :=
    checked self value out call G frame subject inv reading below usable
  refine ⟨G', frame', ghost, growth, inv', store, fun handle returned => ?_⟩
  obtain ⟨type, readType, typeScope, origin, typed⟩ := result handle returned
  exact ⟨type, readType, typeScope, origin, typed.mono fun _ h =>
    h.variant (reading.tagsFit inv.store.classes)⟩

/-- Value-typing consumers recover their exact subject by the judgment's variant rule. -/
theorem ValContract.exact {W names grade f}
    (checked : ValContract W names (fun frame subject type => VariantVTypeD W frame grade subject type) f) :
    ValContract W names (fun frame subject type => VTypeD W frame grade subject type) f := by
  intro self value out call G frame subject inv reading below usable
  obtain ⟨G', frame', ghost, growth, inv', store, result⟩ :=
    checked self value out call G frame subject inv reading below usable
  refine ⟨G', frame', ghost, growth, inv', store, fun handle returned => ?_⟩
  obtain ⟨type, readType, typeScope, origin, typed⟩ := result handle returned
  exact ⟨type, readType, typeScope, origin, typed.mono fun _ h => h.exact⟩

/-- Spine-entry contracts retain the actual checked variant of their represented subject. -/
theorem SpineTypeContractBT.variant {W names check f}
    (checked : ∀ self h sp out, f self h sp = ok out → ∀ G frame value head spine,
      Inv W G frame names self → (Rd.ofEngine names self).slotVal value = some (.Neutral h sp) →
      Reads (Rd.ofEngine names self) .head h head → Reads (Rd.ofEngine names self) .spine sp spine →
      (CVal.neutral head spine).Below frame.depth → G.UsableVal frame value →
      EnginePost W names G frame self out (fun frame' G' =>
        ValOut (CVal.neutral head spine).Below (G.handles.val value)
          (fun current type => VTypeD W current (if check then .full else .io) (.neutral head spine) type) frame' G')) :
    SpineTypeContractBT W names check f := by
  intro self h sp out call G frame value head spine inv stored readHead readSpine below usable
  obtain ⟨G', frame', ghost, growth, inv', store, result⟩ :=
    checked self h sp out call G frame value head spine inv stored readHead readSpine below usable
  refine ⟨G', frame', ghost, growth, inv', store, fun handle returned => ?_⟩
  obtain ⟨type, readType, typeScope, origin, typed⟩ := result handle returned
  exact ⟨type, readType, typeScope, origin, typed.mono fun _ h =>
    h.variant (ReadsVal.tagsFit inv.store.classes (.neutral stored readHead readSpine))⟩

/-- Exact spine-entry consumers use the retained witness through `vtypeVariant`. -/
theorem SpineTypeContractBT.exact {W names check f} (checked : SpineTypeContractBT W names check f) :
    ∀ self h sp out, f self h sp = ok out → ∀ G frame value head spine,
      Inv W G frame names self → (Rd.ofEngine names self).slotVal value = some (.Neutral h sp) →
      Reads (Rd.ofEngine names self) .head h head → Reads (Rd.ofEngine names self) .spine sp spine →
      (CVal.neutral head spine).Below frame.depth → G.UsableVal frame value →
      EnginePost W names G frame self out (fun frame' G' =>
        ValOut (CVal.neutral head spine).Below (G.handles.val value)
          (fun current type => VTypeD W current (if check then .full else .io) (.neutral head spine) type) frame' G') := by
  intro self h sp out call G frame value head spine inv stored readHead readSpine below usable
  obtain ⟨G', frame', ghost, growth, inv', store, result⟩ :=
    checked self h sp out call G frame value head spine inv stored readHead readSpine below usable
  refine ⟨G', frame', ghost, growth, inv', store, fun handle returned => ?_⟩
  obtain ⟨type, readType, typeScope, origin, typed⟩ := result handle returned
  exact ⟨type, readType, typeScope, origin, typed.mono fun _ h => h.exact⟩


/-- Materializing a constructor's remaining field telescope supplies the traversed
fields, its final Π view, the projected domain, and the Prop restriction. -/
def ProjectionFieldsBT (W : World) (Δ : Ctx) (S : CVal) (n : Std.U32) (prop : Bool)
    (f i : Nat) (tc : TyCodeBT) (D : CVal) : Prop :=
  ∃ T U P, MaterializesBT W Δ tc T ∧ Derives W Δ (.projFields S n prop f i T U) ∧
    WhnfD W Δ U P ∧ IsPi P ∧ Derives W Δ (.dom P D) ∧ Derives W Δ (.propGuard prop D)

/-- Constructor parameter instantiation precedes projection-field traversal. -/
def ProjectionParamsBT (W : World) (Δ : Ctx) (S : CVal) (n : Std.U32) (prop : Bool)
    (args : List CVal) (i : Nat) (tc : TyCodeBT) (D : CVal) : Prop :=
  ∃ T U, MaterializesBT W Δ tc T ∧ Derives W Δ (.instMany T args U) ∧
    ProjectionFieldsBT W Δ S n prop 0 i (.value U) D

/-- Projection loops return either a Rust result or their successful domain handle. -/
def projectionLoopResultBT : Sum (core.result.Result nbe.V nbe.Failure × nbe.Engine)
    (nbe.V × nbe.Engine) → core.result.Result nbe.V nbe.Failure × nbe.Engine
  | .inl out => out
  | .inr (v, en) => (.Ok v, en)

/-- Field traversal preserves the suspended constructor telescope. -/
def ProjectionFieldsContractBT (W : World) (names : verified_arena.Arena env.NameKey)
    (f : (iter : core.ops.range.Range Std.U32) →
      (self : nbe.Engine) →
      (s : nbe.V) →
      (st : nbe.V) →
      (n : Std.U32) →
      (i : Std.U32) →
      (check1 : Bool) →
      (st1 : nbe.V) →
      (sn : Std.U32) →
      (ls : nbe.List) →
      (sp : Std.U32) →
      (params : Std.Usize) →
      (indices : Std.Usize) →
      (ctors : alloc.vec.Vec Std.U32) →
      (i1 : Std.U32) →
      (v : alloc.vec.Vec Std.U32) →
      (i2 : Std.U32) →
      (params1 : Std.Usize) →
      (indices1 : Std.Usize) →
      (b : Bool) →
      (reflexive : Bool) →
      (nested : Std.Usize) →
      (v1 : alloc.vec.Vec Std.U32) →
      (b1 : Bool) →
      (b2 : Bool) →
      (identity : Option (alloc.sync.Arc env.Identity)) →
      (prop : Bool) →
      (ty : nbe.Ty) →
      (type_args : smallvec.SmallVec (Array nbe.V 8#usize) nbe.V) →
      (s1 : Slice expr_ast.Node) →
      (s2 : Slice scope_backend.Meta) →
      (e : env.Environment) →
      (s3 : Slice expr_ast.Node) →
      (s4 : Slice scope_backend.Meta) →
      (e1 : env.Environment) →
      (s5 : Slice expr_ast.Node) →
      (s6 : Slice scope_backend.Meta) →
      (e2 : env.Environment) →
      (s7 : Slice expr_ast.Node) →
      (s8 : Slice scope_backend.Meta) →
      (e3 : env.Environment) →
      (s9 : Slice expr_ast.Node) →
      (s10 : Slice scope_backend.Meta) →
      (e4 : env.Environment) →
      Result (_root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)
    (nbe.V × nbe.Engine))) : Prop :=
  ∀ iter self s st n i check1 st1 sn ls sp params indices ctors i1 v i2 params1 indices1 b reflexive nested v1 b1 b2 identity prop ty type_args s1 s2 e s3 s4 e1 s5 s6 e2 s7 s8 e3 s9 s10 e4 out,
    f iter self s st n i check1 st1 sn ls sp params indices ctors i1 v i2 params1 indices1 b reflexive nested v1 b1 b2 identity prop ty type_args s1 s2 e s3 s4 e1 s5 s6 e2 s7 s8 e3 s9 s10 e4 = ok out →
    ∀ G Δ S key o tc, Inv W G Δ names self →
      ReadsVal (Rd.ofEngine names self) s S → ScopedBy key S → (G.handles.val s).Refines o →
      key Δ.depth → o.Allows Δ →
      TyRepBT W G Δ (Rd.ofEngine names self) key o ty tc →
      iter.end = i → iter.start.val ≤ i.val →
      (∃ nm, Spec.CNameReads self.env n nm) →
      EnginePost W names G Δ self (projectionLoopResultBT out) (fun Δ' G' =>
        ValOut key o (fun Δ'' D => ProjectionFieldsBT W Δ'' S n prop iter.start.val i.val tc D) Δ' G')

/-- Parameter traversal preserves the suspended constructor telescope. -/
def ProjectionParamsContractBT (W : World) (names : verified_arena.Arena env.NameKey)
    (f : (iter : core.slice.iter.Iter nbe.V) →
      (self : nbe.Engine) →
      (s : nbe.V) →
      (st : nbe.V) →
      (n : Std.U32) →
      (i : Std.U32) →
      (check1 : Bool) →
      (st1 : nbe.V) →
      (sn : Std.U32) →
      (ls : nbe.List) →
      (sp : Std.U32) →
      (params : Std.Usize) →
      (indices : Std.Usize) →
      (ctors : alloc.vec.Vec Std.U32) →
      (i1 : Std.U32) →
      (v : alloc.vec.Vec Std.U32) →
      (i2 : Std.U32) →
      (params1 : Std.Usize) →
      (indices1 : Std.Usize) →
      (b : Bool) →
      (reflexive : Bool) →
      (nested : Std.Usize) →
      (v1 : alloc.vec.Vec Std.U32) →
      (b1 : Bool) →
      (b2 : Bool) →
      (identity : Option (alloc.sync.Arc env.Identity)) →
      (prop : Bool) →
      (ty : nbe.Ty) →
      (type_args : smallvec.SmallVec (Array nbe.V 8#usize) nbe.V) →
      (s1 : Slice nbe.V) →
      (s2 : Slice expr_ast.Node) →
      (s3 : Slice scope_backend.Meta) →
      (e : env.Environment) →
      (s4 : Slice expr_ast.Node) →
      (s5 : Slice scope_backend.Meta) →
      (e1 : env.Environment) →
      (s6 : Slice expr_ast.Node) →
      (s7 : Slice scope_backend.Meta) →
      (e2 : env.Environment) →
      (s8 : Slice expr_ast.Node) →
      (s9 : Slice scope_backend.Meta) →
      (e3 : env.Environment) →
      Result (_root_.Sum ((core.result.Result nbe.V nbe.Failure) × nbe.Engine)
    (nbe.V × nbe.Engine))) : Prop :=
  ∀ iter self s st n i check1 st1 sn ls sp params indices ctors i1 v i2 params1 indices1 b reflexive nested v1 b1 b2 identity prop ty type_args s1 s2 s3 e s4 s5 e1 s6 s7 e2 s8 s9 e3 out,
    f iter self s st n i check1 st1 sn ls sp params indices ctors i1 v i2 params1 indices1 b reflexive nested v1 b1 b2 identity prop ty type_args s1 s2 s3 e s4 s5 e1 s6 s7 e2 s8 s9 e3 = ok out →
    ∀ G Δ S key o tc As, Inv W G Δ names self →
      ReadsVal (Rd.ofEngine names self) s S → ScopedBy key S → (G.handles.val s).Refines o →
      key Δ.depth → o.Allows Δ →
      TyRepBT W G Δ (Rd.ofEngine names self) key o ty tc →
      List.Forall₂ (fun a A => ReadsVal (Rd.ofEngine names self) a A ∧
        ScopedBy key A ∧ (G.handles.val a).Refines o) (iter.slice.val.drop iter.i) As →
      (∃ nm, Spec.CNameReads self.env n nm) →
      EnginePost W names G Δ self (projectionLoopResultBT out) (fun Δ' G' =>
        ValOut key o (fun Δ'' D => ProjectionParamsBT W Δ'' S n prop As i.val tc D) Δ' G')

/-- Inference through the remaining application arguments, retaining suspended bodies. -/
inductive InferAppsBT (W : World) (Δ : Ctx) (g : Grade) (σ : CEnv) :
    TyCodeBT → List Std.U32 → CVal → Prop
  | done {tc T} : MaterializesBT W Δ tc T → InferAppsBT W Δ g σ tc [] T
  | uses {tc a args T P D ta A result R} : MaterializesBT W Δ tc T →
      WhnfD W Δ T P → IsPi P → PiUses W P →
      (g = .full → Derives W Δ (.dom P D) ∧ InferD W Δ .full σ a ta ∧ (ConvD W Δ D ta ∨ ConvD W Δ ta D)) →
      EvalD W Δ σ a A → InstResultBT W Δ P A result →
      InferAppsBT W Δ g σ result args R → InferAppsBT W Δ g σ tc (a :: args) R
  | avoids {tc a args T P D ta result R} : MaterializesBT W Δ tc T →
      WhnfD W Δ T P → IsPi P → PiAvoids W P →
      (g = .full → Derives W Δ (.dom P D) ∧ InferD W Δ .full σ a ta ∧ (ConvD W Δ D ta ∨ ConvD W Δ ta D)) →
      InstResultBT W Δ P .unused result → InferAppsBT W Δ g σ result args R →
      InferAppsBT W Δ g σ tc (a :: args) R

/-- Either return of the application loop has the same Rust result type. -/
def inferLoopResultBT {α : Type} : Sum α α → α
  | .inl out => out
  | .inr out => out

/-- Application traversal retains its pending type and the unconsumed arguments. -/
def InferLoopContractBT (W : World) (names : verified_arena.Arena env.NameKey)
    (f : core.iter.adapters.rev.Rev (core.slice.iter.Iter Std.U32) → nbe.Engine → Bool →
      nbe.EnvId → Std.U32 → Std.U32 → Slice Std.U32 → nbe.Ty → env.Environment →
      Result (Sum (core.result.Result nbe.V nbe.Failure × nbe.Engine)
        (core.result.Result nbe.V nbe.Failure × nbe.Engine))) : Prop :=
  ∀ iter self check env e head args ty prior out,
    f iter self check env e head args ty prior = ok out →
    ∀ G Δ σ key o tc, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      (∀ k, key k → σ.Below k) → (G.handles.env env).Refines o →
      key Δ.depth → o.Allows Δ → TyRepBT W G Δ (Rd.ofEngine names self) key o ty tc →
      (∀ a ∈ (iter.iter.slice.val.drop iter.iter.i).reverse, (termOrigin W Δ a).Refines o) →
      (∀ a ∈ (iter.iter.slice.val.drop iter.iter.i).reverse, TermScoped W Δ.termLocals.length a) →
      EnginePost W names G Δ self (inferLoopResultBT out) (fun Δ' G' =>
        ValOut key o (fun Δ'' T => InferAppsBT W Δ'' (if check then .full else .io) σ tc
          (iter.iter.slice.val.drop iter.iter.i).reverse T) Δ' G')

/-- Checking an application argument supplies its inferred type and domain conversion. -/
def CheckArgumentContractBT (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → Std.U32 → nbe.EnvId → Std.U32 → nbe.V →
      Result (core.result.Result Unit nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self e env a dom out, f self e env a dom = ok out → ∀ G Δ σ D,
    Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
    ReadsVal (Rd.ofEngine names self) dom D → σ.Below Δ.depth → D.Below Δ.depth →
    G.UsableEnv Δ env → G.UsableVal Δ dom → TermScoped W Δ.termLocals.length a →
    EnginePost W names G Δ self out (fun Δ' G' _ _ =>
      AtOrigin G' ((G.termOrigin W Δ env a).join (G.handles.val dom)) Δ' fun Δ'' =>
        ∃ ta, InferD W Δ'' .full σ a ta ∧ (ConvD W Δ'' D ta ∨ ConvD W Δ'' ta D))
/-- Every term-level local of the engine has a type in the assignment `locals`. -/
def CoversLocals (en : nbe.Engine) (locals : U32 → Option ConLeche.Expr) : Prop :=
  ∀ i : U32, i.val < en.locals.val.length → (locals i).isSome

/-- What a read-back call returning `out` establishes from an engine `self`
satisfying the invariant, on Rust error as on success: a world `W'` extending `W`
by the appended term nodes and levels, the environment and term-level locals
kept, the term arenas appended to, the term-store well-formedness and invariant
of every assignment typing the engine's locals kept, and the evaluator's postcondition in `W'`, a
returned term satisfying `Q W'`. -/
def QuotePost {α : Type} (W : World) (names : verified_arena.Arena env.NameKey) (G : Ghost)
    (Δ : Ctx) (self : nbe.Engine) (out : core.result.Result α nbe.Failure × nbe.Engine)
    (Q : World → Ctx → Ghost → Rd → α → Prop) : Prop :=
  ∃ W', TermsWorldExtends W W' self.t out.2.t self.env ∧ ReadbackStorage self out.2 ∧
    (∀ locals, CoversLocals self locals → Terms.TermsWF self.t self.env locals →
      Terms.TermsWF out.2.t out.2.env locals) ∧
    (∀ locals, CoversLocals self locals → Terms.StoreInvariant self.t self.env locals →
      Terms.StoreInvariant out.2.t out.2.env locals) ∧
    EnginePost W' names G Δ self out (Q W')

/-- The read-back of a value: a usable value reading as `a` below the binder
depth, in an engine whose term-level locals read as `context`, reads back to a
term that reads as the constructor-directed read-back of `a` in the extended
world. -/
def QuoteContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → Result (core.result.Result Std.U32 nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self v out, f self v = ok out → ∀ G Δ a context, Inv W G Δ names self →
    ReadsVal (Rd.ofEngine names self) v a → a.Below Δ.depth → G.UsableVal Δ v →
    Spec.LocalContextReads self.t self.env self.locals.val context →
    QuotePost W names G Δ self out (fun W' Δ' _ _ e => ∃ expr,
      Spec.ExprReads out.2.t out.2.env (Spec.localTypes context) e expr ∧
      CodeReadback W' out.2.t out.2.env (Spec.localTypes context) Δ' a expr)

/-- A binder's body at its bound variable: a lambda applied to it, a Π type or
lambda type instantiated at it. -/
def BinderBody (W : World) (Δ : Ctx) : CVal → CVal → CVal → Prop
  | .lam d σ b, x, B => Derives W Δ (.apply (.lam d σ b) x B)
  | P, x, B => InstD W Δ P x B

/-- The binder callback of read-back: in a frame one binder deeper, with the
bound variable `x` a rigid variable at the outer depth, the body of the binder
`c` at `x` reads back to the read-back of that body. -/
def QuoteBinderContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.V → nbe.Engine × nbe.V → Result (core.result.Result Std.U32 nbe.Failure × nbe.Engine)) :
    Prop :=
  ∀ c self x out, f c (self, x) = ok out → ∀ G Δ P k D context, Inv W G Δ names self →
    Δ.depth = k + 1 → ReadsVal (Rd.ofEngine names self) c P →
    ReadsVal (Rd.ofEngine names self) x (.rigidVar k D) → P.Below k → D.Below k →
    ((∃ d σ b, P = .lam d σ b) ∨ (∃ d σ b, P = .pi d σ b) ∨ (∃ d σ b, P = .lamType d σ b)) →
    G.UsableVal Δ c → G.UsableVal Δ x →
    Spec.LocalContextReads self.t self.env self.locals.val context →
    QuotePost W names G Δ self out (fun W' Δ' _ _ e => ∃ B expr, BinderBody W' Δ' P (.rigidVar k D) B ∧
      Spec.ExprReads out.2.t out.2.env (Spec.localTypes context) e expr ∧
      CodeReadback W' out.2.t out.2.env (Spec.localTypes context) Δ' B expr)

/-- Both exits of the spine loop of read-back as one result. -/
def quoteLoopResult : Sum (nbe.Engine × Std.U32) (core.result.Result Std.U32 nbe.Failure × nbe.Engine) →
    core.result.Result Std.U32 nbe.Failure × nbe.Engine
  | .inl (en, e) => (.Ok e, en)
  | .inr out => out

/-- The spine loop of read-back: from a term reading as `H`, the remaining usable
eliminations, reading as `es` below the binder depth, are read back onto it. -/
def QuoteLoopContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : smallvec.IntoIter (Array nbe.Elim 8#usize) nbe.Elim → nbe.Engine → Std.U32 →
      Result (Sum (nbe.Engine × Std.U32) (core.result.Result Std.U32 nbe.Failure × nbe.Engine))) : Prop :=
  ∀ iter self e out, f iter self e = ok out → ∀ G Δ es H context, Inv W G Δ names self →
    List.Forall₂ (Reads (Rd.ofEngine names self) .elim) iter.remaining es →
    CElim.BelowAll Δ.depth es → (∀ a, nbe.Elim.App a ∈ iter.remaining → G.UsableVal Δ a) →
    Spec.LocalContextReads self.t self.env self.locals.val context →
    Spec.ExprReads self.t self.env (Spec.localTypes context) e H →
    QuotePost W names G Δ self (quoteLoopResult out) (fun W' Δ' _ _ e' => ∃ expr,
      Spec.ExprReads (quoteLoopResult out).2.t (quoteLoopResult out).2.env (Spec.localTypes context) e' expr ∧
      SpineReadback W' (quoteLoopResult out).2.t (quoteLoopResult out).2.env (Spec.localTypes context) Δ' H es expr)

/-- The weak-head loop returns a derived reduction result or a Rust error. -/
def WhnfLoopContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → Std.U32 → nbe.V → Std.U32 → env.Environment →
      Result (Sum (nbe.Engine × nbe.V) (core.result.Result nbe.V nbe.Failure × nbe.Engine))) : Prop :=
  ∀ (self : nbe.Engine) i cur i1 env out,
    f self i cur i1 env = ok out →
    ∀ G Δ a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) cur a →
      a.Below Δ.depth → G.UsableVal Δ cur →
      EnginePost W names G Δ self
        (match out with | .inl (en, v) => (.Ok v, en) | .inr out => out)
        (fun Δ' G' => ValOut a.Below (G.handles.val cur)
          (fun Δ'' b => WhnfD W Δ'' a b) Δ' G')

/-! ## The contracts of the shared fixed point

Each function of the 116-function block has its own contract, `True` where it
promises nothing yet. `CoreSpec` is their conjunction, so that body cases are
proved separately under it for the recursive calls. -/


/-- Constant typing creates no term-level locals and returns a type inside every local prefix. -/
def ConstTypeFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → U32 → nbe.List →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self constant levels out, f self constant levels = ok out → ∀ G Δ us,
    Inv W G Δ names self → (Rd.ofEngine names self).LvlsReads levels us →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → PrefixPost W names n self out

/-- Head typing preserves the prefix of the represented head, including its stored local type. -/
def HeadTypeFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.Head → Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self head out, f self head = ok out → ∀ G Δ code v,
    Inv W G Δ names self → Reads (Rd.ofEngine names self) .head head code →
    (CVal.neutral code []).Below Δ.depth → HeadOrigins G.handles (Rd.ofEngine names self) v head →
    G.UsableVal Δ v → ∀ n, StorePrefixInv W (Rd.ofEngine names self) →
    code.LocalPrefix W n → PrefixPost W names n self out

/-- Materializing a type preserves its value or suspended source's local prefix. -/
def TyValueFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.Ty →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ValFootprintContract W names (fun self v => f self (.Value v)) ∧
  EvalFootprintContract W names (fun self env e => f self (.Term env e))

/-- A syntactic or materialized binder domain stays within its source's prefix. -/
def PiDomainFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.Pi →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  (∀ b, EvalFootprintContract W names (fun self env d => f self (.Term env d b))) ∧
  (∀ env b, ValFootprintContract W names (fun self p => f self (.Closure p env b))) ∧
  ValFootprintContract W names (fun self p => f self (.Value p))

/-- A helper's state stays inside its input prefix on success and Rust error. -/
def ScalarFootprintContract {α : Type} (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → Result (core.result.Result α nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self v out, f self v = ok out → ∀ G Δ a,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a →
    a.Below Δ.depth → G.UsableVal Δ v → ∀ n,
    StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n →
    LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2)

namespace Contract

def under01Boolcongruent_stepclosure (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  UnderCongruentContract W names (Proof.Core.under01Boolcongruent_stepclosure fs)
def congruent_step_closure_call_once (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  CongruentClosureContract W names
    (Proof.Core.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFailure.call_once fs)
def instantiate (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   Val2Contract W names (fun Δ a b c => InstD W Δ a b c) (Proof.Core.instantiate fs)
def infer (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   InferContract W names (Proof.Core.infer fs)
def infer_closure_call_once (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  InferContract W names (fun self check env e =>
    Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once fs (check, env, e) self)
def infer_compound (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   InferContract W names (Proof.Core.infer_compound fs)
def projection_type (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   ProjTypeContract W names (Proof.Core.projection_type fs)
def projection_type_loop0 (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop := ProjectionParamsContractBT W names (Proof.Core.projection_type_loop0 fs)
def pi_apply (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  (∀ d, ApplyTermContractBT W names (fun self env b a => Proof.Core.pi_apply fs self (.Term env d b) a)) ∧
  (∀ p, ApplyTermContractBT W names (fun self env b a => Proof.Core.pi_apply fs self (.Closure p env b) a)) ∧
  (∀ self p a out, Proof.Core.pi_apply fs self (.Value p) a = ok out →
    ∀ G Δ cp ca, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p cp →
      ReadsVal (Rd.ofEngine names self) a ca → cp.Below Δ.depth → ca.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ a →
      EnginePost W names G Δ self out (fun Δ' G' R ty =>
        ∃ v, ty = .Value v ∧ ValOut (fun k => cp.Below k ∧ ca.Below k) (G.pairOrigin p a)
          (fun Δ'' τ => InstD W Δ'' cp ca τ) Δ' G' R v))
def ty_pi (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  TyPiValueContractBT W names (fun self v => Proof.Core.ty_pi fs self (.Value v)) ∧
  TyPiTermContractBT W names (fun self env e => Proof.Core.ty_pi fs self (.Term env e))
def whnf (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   ValContract W names (fun Δ a b => WhnfD W Δ a b) (Proof.Core.whnf fs)
def whnf_loop (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop := WhnfLoopContract W names (Proof.Core.whnf_loop fs)
def step (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   StepContract W names (Proof.Core.step fs)
def step_closure_call_once (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  StepClosureContract W names (Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once fs)
def quot (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  ConstStepContract W names (fun cls => cls = .QuotLift ∨ cls = .QuotInd) (Proof.Core.quot fs)
def apply_elims (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ (self : nbe.Engine) f (elims : Slice nbe.Elim) out,
    Proof.Core.apply_elims fs self f elims = ok out →
    ∀ G Δ a es o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) f a →
      List.Forall₂ ((Reads (Rd.ofEngine names self) .elim)) elims.val es →
      a.Below Δ.depth → CElim.BelowAll Δ.depth es → o.Allows Δ →
      (G.handles.val f).Refines o →
      (∀ v, nbe.Elim.App v ∈ elims.val → (G.handles.val v).Refines o) →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut (fun k => a.Below k ∧ CElim.BelowAll k es) o
          (fun Δ'' r => Derives W Δ'' (.applyElims a es r)) Δ' G')
def apply_elims_loop (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ (iter : core.slice.iter.Iter nbe.Elim) (self : nbe.Engine) f
      (args : smallvec.SmallVec (Array nbe.V 8#usize) nbe.V) out,
    Proof.Core.apply_elims_loop fs iter self f args = ok out →
    ∀ G Δ a xs es o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) f a →
      List.Forall₂ (ReadsVal (Rd.ofEngine names self)) args.data.val xs →
      List.Forall₂ ((Reads (Rd.ofEngine names self) .elim)) (iter.slice.val.drop iter.i) es →
      a.Below Δ.depth → (∀ a ∈ xs, a.Below Δ.depth) → CElim.BelowAll Δ.depth es → o.Allows Δ →
      (G.handles.val f).Refines o → (∀ v ∈ args.data.val, (G.handles.val v).Refines o) →
      (∀ v, nbe.Elim.App v ∈ iter.slice.val.drop iter.i → (G.handles.val v).Refines o) →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut (fun k => a.Below k ∧ (∀ a ∈ xs, a.Below k) ∧ CElim.BelowAll k es) o
          (fun Δ'' r => Derives W Δ'' (.applyElims a (appElims xs ++ es) r)) Δ' G')
def project (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   ProjectContract W names (Proof.Core.project fs)
def string_constructor (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   ValContract W names (fun Δ a b => Derives W Δ (.strCtor a b)) (Proof.Core.string_constructor fs)
def apply (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   Val2Contract W names (fun Δ a b c => Derives W Δ (.apply a b c)) (Proof.Core.apply fs)
def eval (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   EvalContract W names (Proof.Core.eval fs)
def eval_leaf (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   EvalContract W names (Proof.Core.eval_leaf fs)
def «local» (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  LocalSemantics W names (Proof.Core.«local» fs) ∧
    LocalFootprintContract W names (Proof.Core.«local» fs)
def eval_memo (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   EvalContract W names (Proof.Core.eval_memo fs)
def eval_memo_closure_1_call_once (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  EvalContract W names (fun self env e => Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs (env, e) self)
def eval_compound (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   EvalContract W names (Proof.Core.eval_compound fs)
def eval_let (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ (self : nbe.Engine) env value body out,
    Proof.Core.eval_let fs self env value body = ok out →
    ∀ G Δ σ e ty, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      σ.Below Δ.depth → G.UsableEnv Δ env → TermScoped W Δ.termLocals.length e →
      W.node e = some (.Let ty value body) →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut σ.Below (G.termOrigin W Δ env e)
          (fun Δ'' a => EvalD W Δ'' σ e a) Δ' G')
def eval_let_loop (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ (value : Std.U32) (self : nbe.Engine) env body out,
    Proof.Core.eval_let_loop fs value self env body = ok out →
    ∀ G Δ σ e ty, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      σ.Below Δ.depth → G.UsableEnv Δ env → TermScoped W Δ.termLocals.length e →
      W.node e = some (.Let ty value body) →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut σ.Below (G.termOrigin W Δ env e)
          (fun Δ'' a => EvalD W Δ'' σ e a) Δ' G')
def eval_app (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  EvalContract W names (Proof.Core.eval_app fs)
def eval_app_loop (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ (self : nbe.Engine) env e head (args : Slice U32) f i out,
    Proof.Core.eval_app_loop fs self env e head args f i = ok out →
    ∀ G Δ σ a, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      ReadsVal (Rd.ofEngine names self) f a → σ.Below Δ.depth → a.Below Δ.depth →
      G.UsableEnv Δ env → G.UsableVal Δ f → i.val ≤ args.val.length →
      (∀ e ∈ args.val, TermScoped W Δ.termLocals.length e) →
      EnginePost W names G Δ self (appLoopResult out)
        (fun Δ' G' => ValOut (fun k => σ.Below k ∧ a.Below k)
          (appOrigin G W Δ env f args.val)
          (fun Δ'' r => AppTermsD W Δ'' σ args.val i.val a r) Δ' G')
def eval_lam_args (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ (self : nbe.Engine) env (args : Slice U32) i lenv body out,
    Proof.Core.eval_lam_args fs self env args i lenv body = ok out →
    ∀ G Δ σ τ, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      EnvRep (Rd.ofEngine names self) lenv τ → σ.Below Δ.depth → τ.Below Δ.depth →
      G.UsableEnv Δ env → G.UsableEnv Δ lenv → i.val ≤ args.val.length →
      TermScoped W Δ.termLocals.length body → (∀ e ∈ args.val, TermScoped W Δ.termLocals.length e) →
      EnginePost W names G Δ self out
        (LamArgsOut W σ τ (lamArgsOrigin G W Δ env lenv args.val body) args.val body i.val)
def eval_lam_args_loop (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ (args : Slice U32) (self : nbe.Engine) env i lenv body out,
    Proof.Core.eval_lam_args_loop fs args self env i lenv body = ok out →
    ∀ G Δ σ τ, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      EnvRep (Rd.ofEngine names self) lenv τ → σ.Below Δ.depth → τ.Below Δ.depth →
      G.UsableEnv Δ env → G.UsableEnv Δ lenv → i.val ≤ args.val.length →
      TermScoped W Δ.termLocals.length body → (∀ e ∈ args.val, TermScoped W Δ.termLocals.length e) →
      EnginePost W names G Δ self out
        (LamArgsOut W σ τ (lamArgsOrigin G W Δ env lenv args.val body) args.val body i.val)
def eval_memo_closure_call_once (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  EvalContract W names (fun self env e =>
    Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once
      fs (env, e) self)
def string_list (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ check, IndependentValContract W names (StringListRel W check) (fun self s => Proof.Core.string_list fs self s check)
def string_list_loop (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ (iter : core.iter.adapters.rev.Rev core.str.iter.Chars) (self : nbe.Engine)
  (s : nbe.V) (check1 : Bool) (e : Std.U32) (text : alloc.sync.Arc String)
  (char_ : Std.U32) (nil : Std.U32) (cons : Std.U32) (of_nat : Std.U32)
  (char_ty : nbe.V) (nil1 : nbe.V) (cons1 : nbe.V) (of_nat1 : nbe.V)
  (list : nbe.V) (cons2 : nbe.V) (s1 : Str) (s2 : String)
  (a : Array Std.U32 0#usize) (a1 : Array Std.U32 1#usize)
  (a2 : Array Std.U32 1#usize) (a3 : Array Std.U32 0#usize)
  (e1 : env.Environment) (s3 : Slice expr_ast.Node)
  (s4 : Slice scope_backend.Meta) (e2 : env.Environment)
  (s5 : Slice expr_ast.Node) (s6 : Slice scope_backend.Meta)
  (e3 : env.Environment) (s7 : Slice expr_ast.Node)
  (s8 : Slice scope_backend.Meta) (e4 : env.Environment)
  (s9 : Slice expr_ast.Node) (s10 : Slice scope_backend.Meta)
  (e5 : env.Environment) (s11 : Slice expr_ast.Node)
  (s12 : Slice scope_backend.Meta) (e6 : env.Environment)
  (s13 : Slice expr_ast.Node) (s14 : Slice scope_backend.Meta)
  (e7 : env.Environment) out,
    Proof.Core.string_list_loop fs iter self s check1 e text char_ nil cons of_nat
      char_ty nil1 cons1 of_nat1 list cons2 s1 s2 a a1 a2 a3 e1 s3 s4 e2 s5 s6 e3 s7 s8
      e4 s9 s10 e5 s11 s12 e6 s13 s14 e7 = ok out →
    ∀ G Δ o chars suffix, Inv W G Δ names self → o.Allows Δ → RevCharsRead iter chars →
      StringBuildState W check1 G Δ (Rd.ofEngine names self) o char_ty cons1 of_nat1 list cons2 suffix →
      EnginePost W names G Δ self (stringLoopResult out) (fun Δ' G' R v =>
        ∃ hr : ClosedHandle G' R o v,
          AtOrigin G' o Δ' fun Δ'' => Derives W Δ'' (.strList check1 (chars.reverse ++ suffix) hr.code))
def checked_type (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   ValContract W names (fun Δ a b => VariantVTypeD W Δ .full a b) (Proof.Core.checked_type fs)
def checked_type_closure_call_once (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ValContract W names (fun Δ a b => VariantVTypeD W Δ .full a b)
    (fun self v => Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFailure.call_once fs v self)

def string_type (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   StringTypeContract W names (Proof.Core.string_type fs)
def conv_types (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   ConvContract W names (Proof.Core.conv_types fs)
def conv (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   ConvContract W names (Proof.Core.conv fs)
def conv_loop0 (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ self x y curX curY visited eager env out,
    Proof.Core.conv_loop0 fs self x y curX curY visited eager env = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) curX a →
      ReadsVal (Rd.ofEngine names self) curY b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ curX → G.UsableVal Δ curY →
      PendingConversions W G (Rd.ofEngine names self) (G.pairOrigin curX curY) a b visited.data.val →
      EnginePost W names G Δ self
        (match out with | .inl t => (.Ok t.2.2.2.2, t.1) | .inr p => p)
        (fun Δ' G' R result =>
          (result = true → AtOrigin G' (G.pairOrigin curX curY) Δ' fun Δ'' => ConvD W Δ'' a b ∨ ConvD W Δ'' b a) ∧
          ∀ en u v keys verdict, out = .inl (en, u, v, keys, verdict) → verdict = true →
            ConversionBatch W G' R keys.data.val)
def conv_closure_call_once (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ConvStepContract W names (fun self x y =>
    Proof.Core.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFailure.call_once fs (x, y) self)
def conv_step (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ConvStepContract W names (Proof.Core.conv_step fs)
def conv_cold (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ConvStepContract W names (Proof.Core.conv_cold fs)
/-- Unit-type conversion compares the inferred types after recognizing a unit structure. -/
def conv_unit (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ConvContract W names (Proof.Core.conv_unit fs)
def value_type (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   ValContract W names (fun Δ a b => VariantVTypeD W Δ .io a b) (Proof.Core.value_type fs)
def type_level (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   LevelContract W names (fun Δ a u => Derives W Δ (.level a u)) (Proof.Core.type_level fs)
def type_level_closure_call_once (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  LevelContract W names (fun Δ a u => Derives W Δ (.level a u))
    (fun self v => Proof.Core.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once fs v self)
def type_level_closure_closure_call_once (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  ∀ self p a out,
    Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once
      fs p (self, a) = ok out →
    ∀ G Δ cp ca, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p cp →
      ReadsVal (Rd.ofEngine names self) a ca → cp.Below Δ.depth → ca.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ a →
      EnginePost W names G Δ self out (fun Δ' G' R l =>
        ∃ u, R.LvlReads l u ∧ AtOrigin G' (G.pairOrigin p a) Δ' fun Δ'' =>
          ∃ B, InstD W Δ'' cp ca B ∧ Derives W Δ'' (.level B u))
def lam_domain (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   DomainContract W names (Proof.Core.lam_domain fs)
def sort_level_semantics (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   LevelContract W names (fun Δ a u => WhnfD W Δ a (.sort u)) (Proof.Core.sort_level fs)

def sort_level (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  sort_level_semantics W names fs ∧ ScalarFootprintContract W names (Proof.Core.sort_level fs)

def value_type_closure_call_once (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  SpineTypeContractBT W names false (fun self h sp =>
    Proof.Core.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once
      fs (h, sp) self)
def spine_type (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ check, SpineTypeContractBT W names check (fun self h sp => Proof.Core.spine_type fs self h sp check)
def spine_type_loop (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop := SpineLoopContractBT W names (Proof.Core.spine_type_loop fs)

def pi_domain_semantics (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  (∀ b, EvalContract W names (fun self env d => Proof.Core.pi_domain fs self (.Term env d b))) ∧
  (∀ env b, DomainContract W names
    (fun self p => Proof.Core.pi_domain fs self (.Closure p env b))) ∧
  DomainContract W names (fun self p => Proof.Core.pi_domain fs self (.Value p))

def pi_domain (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  pi_domain_semantics W names fs ∧ PiDomainFootprintContract W names (Proof.Core.pi_domain fs)

def ty_value_semantics (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ValContract W names (fun _ a b => b = a)
    (fun self v => Proof.Core.ty_value fs self (.Value v)) ∧
  EvalContract W names (fun self env e => Proof.Core.ty_value fs self (.Term env e))

def ty_value (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ty_value_semantics W names fs ∧ TyValueFootprintContract W names (Proof.Core.ty_value fs)

def head_type_semantics (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  HeadTypeContractBT W names .io (Proof.Core.head_type fs)

def head_type (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  head_type_semantics W names fs ∧ HeadTypeFootprintContract W names (Proof.Core.head_type fs)

def const_type_semantics (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   ConstTypeContract W names (Proof.Core.const_type fs)

def const_type (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  const_type_semantics W names fs ∧ ConstTypeFootprintContract W names (Proof.Core.const_type fs)

def checked_head_type_semantics (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  HeadTypeContractBT W names .full (Proof.Core.checked_head_type fs)

def checked_head_type (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  checked_head_type_semantics W names fs ∧ HeadTypeFootprintContract W names (Proof.Core.checked_head_type fs)

def conv_structure_eta (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ self x y out, Proof.Core.conv_structure_eta fs self x y = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x a →
      ReadsVal (Rd.ofEngine names self) y b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ x → G.UsableVal Δ y →
      EnginePost W names G Δ self out (fun Δ' G' _ r =>
        r = true → AtOrigin G' (G.pairOrigin x y) Δ' fun Δ'' => Derives W Δ'' (.etaConv a b))
def conv_structure_eta_loop (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ iter self x y c sp induct params fields tx ty args e s s1 e1 s2 s3 e2 s4 s5 e3 out,
    Proof.Core.conv_structure_eta_loop fs iter self x y c sp induct params fields tx ty args e
      s s1 e1 s2 s3 e2 s4 s5 e3 = ok out →
    ∀ G Δ X vs key o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x X →
      ScopedBy key X → UsableBy o (G.handles.val x) → key Δ.depth → o.Allows Δ →
      ArgsIn (Rd.ofEngine names self) G key o args.data.val vs →
      iter.end = fields → vs.length = params.val + fields.val → fields.val ≤ U32.max →
      (∃ nm, Spec.CNameReads self.env induct nm) →
      EnginePost W names G Δ self
        (match out with | .inl en => (.Ok true, en) | .inr p => p)
        (fun Δ' G' _ result => result = true → AtOrigin G' o Δ' fun Δ'' =>
          Derives W Δ'' (.etaConvFields X induct iter.start.val
            (vs.drop (params.val + iter.start.val))))
/-- Conversion of two lambdas compares domains and fully checked bodies. -/
def conv_lambdas (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ self x y out, Proof.Core.conv_lambdas fs self x y = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x a →
      ReadsVal (Rd.ofEngine names self) y b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ x → G.UsableVal Δ y → IsLam a → IsLam b →
      EnginePost W names G Δ self out (fun Δ' G' _ r =>
        r = true → AtOrigin G' (G.pairOrigin x y) Δ' fun Δ'' => ConvD W Δ'' a b)
/-- Lambda continuations compare applied bodies with the full body-type check. -/
def conv_lambdas_closure_call_once (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ p q self x out,
    Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once fs
      (p, q) (self, x) = ok out →
    ∀ G Δ P Q a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p P →
      ReadsVal (Rd.ofEngine names self) q Q → ReadsVal (Rd.ofEngine names self) x a →
      P.Below Δ.depth → Q.Below Δ.depth → a.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ q → G.UsableVal Δ x → IsLam P → IsLam Q →
      EnginePost W names G Δ self out (fun Δ' G' _ r => r = true →
        AtOrigin G' ((G.pairOrigin p q).join (G.handles.val x)) Δ' fun Δ'' =>
          ∃ B C, Derives W Δ'' (.apply P a B) ∧ Derives W Δ'' (.apply Q a C) ∧
            Derives W Δ'' (.lamBodies P Q a B C) ∧ (ConvD W Δ'' B C ∨ ConvD W Δ'' C B))
/-- A lambda's body type is inferred at full grade under its captured
  environment extended by the supplied argument. -/
def body_type (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  Val2Contract W names (fun Δ a v τ => match a with
    | .lam _ σ b => InferD W Δ .full (σ.push v) b τ
    | _ => False) (Proof.Core.body_type fs)
/-- Eta conversion of a lambda and a neutral certifies both directions. -/
def conv_eta (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ self x y out, Proof.Core.conv_eta fs self x y = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x a →
      ReadsVal (Rd.ofEngine names self) y b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ x → G.UsableVal Δ y → IsLam a → b.IsNeutral →
      EnginePost W names G Δ self out (fun Δ' G' _ r => r = true →
        AtOrigin G' (G.pairOrigin x y) Δ' fun Δ'' => ConvD W Δ'' a b ∧ ConvD W Δ'' b a)
/-- Eta continuations compare fully checked applied bodies. -/
def conv_eta_closure_call_once (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ p q self x out,
    Proof.Core.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once fs
      (p, q) (self, x) = ok out →
    ∀ G Δ d σ body Q a, Inv W G Δ names self →
      ReadsVal (Rd.ofEngine names self) p (.lam d σ body) →
      ReadsVal (Rd.ofEngine names self) q Q → ReadsVal (Rd.ofEngine names self) x a →
      (CVal.lam d σ body).Below Δ.depth → Q.Below Δ.depth → a.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ q → G.UsableVal Δ x →
      EnginePost W names G Δ self out (fun Δ' G' _ r => r = true →
        AtOrigin G' ((G.pairOrigin p q).join (G.handles.val x)) Δ' fun Δ'' =>
          ∃ B C TL TC ps sc, Derives W Δ'' (.apply (.lam d σ body) a B) ∧
            Derives W Δ'' (.apply Q a C) ∧
            InferD W (Δ''.rescope ps sc) .full (σ.push a) body TL ∧
            VTypeD W (Δ''.rescope ps sc) .full C TC ∧
            (ConvD W Δ'' TL TC ∨ ConvD W Δ'' TC TL) ∧ (ConvD W Δ'' B C ∨ ConvD W Δ'' C B))
/-- The proof-irrelevance probe derives conversion whenever it returns
  `some true`, and preserves the invariant on every return. -/
def proof_irrelevant (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ self v w out, Proof.Core.proof_irrelevant fs self v w = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a →
      ReadsVal (Rd.ofEngine names self) w b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ v → G.UsableVal Δ w →
      EnginePost W names G Δ self out (fun Δ' G' _ r =>
        r = some true → AtOrigin G' (G.pairOrigin v w) Δ' fun Δ'' => ConvD W Δ'' a b)
def is_prop_type (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   PropContract W names (Proof.Core.is_prop_type fs)
def is_prop_type_closure_call_once (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  PropContract W names (fun self v =>
    Proof.Core.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFailure.call_once fs v self)
def is_prop_type_closure_closure_call_once (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  ∀ self p a out,
    Proof.Core.is_prop_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once
      fs p (self, a) = ok out →
    ∀ G Δ cp ca, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p cp →
      ReadsVal (Rd.ofEngine names self) a ca → cp.Below Δ.depth → ca.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ a →
      EnginePost W names G Δ self out (fun Δ' G' _ b =>
        AtOrigin G' (G.pairOrigin p a) Δ' fun Δ'' =>
          ∃ B, InstD W Δ'' cp ca B ∧ Derives W Δ'' (.isProp B b))
def static_proof (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ self v out, Proof.Core.static_proof fs self v = ok out →
    ∀ G Δ, Inv W G Δ names self →
      EnginePost W names G Δ self (.Ok out.1, out.2) (fun _ _ _ _ => True)
/-- Returned signature masks certify the arguments conversion may skip. -/
def signature (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ self n out, Proof.Core.signature fs self n = ok out →
    ∀ G Δ, Inv W G Δ names self →
      EnginePost W names G Δ self (.Ok out.1, out.2) (fun _ G' _ sig =>
        ∀ i, i < 64 →
          (sig.argument_props.val.testBit i = true →
            Evidence W G'.locals .independent (.sigArg n i)) ∧
          (sig.absent.val.testBit i = true → AbsentArg W n i))
/-- A declared signature certifies its proof-argument mask, including the
  invariant on an error return. -/
def declared_signature (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ self n out, Proof.Core.declared_signature fs self n = ok out →
    ∀ G Δ, Inv W G Δ names self →
      EnginePost W names G Δ self out (fun _ G' _ sig =>
        ∀ i, i < 64 → sig.argument_props.val.testBit i = true →
          Evidence W G'.locals .independent (.sigArg n i))
/-- Telescope masks certify proof arguments at their absolute argument index. -/
def telescope_signature (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ self t k out, Proof.Core.telescope_signature fs self t k = ok out →
    ∀ G Δ T, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) t T →
      T.Below Δ.depth → G.UsableVal Δ t →
      EnginePost W names G Δ self out (fun _ G' _ sig =>
        ∀ i, i < 64 → sig.argument_props.val.testBit i = true →
          Evidence W G'.locals (G.handles.val t) (.teleArg T k.val i))
/-- A telescope continuation instantiates the binder before scanning its tail. -/
def telescope_signature_closure_call_once (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  ∀ p k self x out,
    Proof.Core.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFailure.call_once fs (p, k) (self, x) = ok out →
    ∀ G Δ P a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p P →
      ReadsVal (Rd.ofEngine names self) x a → P.Below Δ.depth → a.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ x →
      EnginePost W names G Δ self out (fun _ G' _ sig =>
        ∀ i, i < 64 → sig.argument_props.val.testBit i = true →
          ∀ Δ'', Δ''.Current G'.locals → (G.pairOrigin p x).Allows Δ'' →
            ∃ B, InstD W Δ'' P a B ∧ Derives W Δ'' (.teleArg B (k.val + 1) i))
def conv_delta (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  ConvStepContract W names (Proof.Core.conv_delta fs)
def conv_spines (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  SpineContract W names (Proof.Core.conv_spines fs)
def conv_spines_loop1 (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ iter self x y sx sy ignored pairs sx1 sy1 slice env nodes metadata env1 out,
    Proof.Core.conv_spines_loop1 fs iter self x y sx sy ignored pairs sx1 sy1 slice env nodes metadata env1 = ok out →
    ∀ G Δ codes key o, Inv W G Δ names self → key Δ.depth → o.Allows Δ →
      ElimPairsIn (Rd.ofEngine names self) G key o
        (iter.iter.slice.val.drop iter.iter.i).reverse codes →
      EnginePost W names G Δ self
        (match out with | .inl en => (.Ok true, en) | .inr p => p)
        (fun Δ' G' _ result => result = true → AtOrigin G' o Δ' fun Δ'' => ElimPairsD W Δ'' codes)
def probe_spines (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  SpineContract W names (Proof.Core.probe_spines fs)
def probe_spines_loop1 (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ iter self x y sx sy ignored pairs sx1 sy1 decided slice env nodes metadata env1 out,
    Proof.Core.probe_spines_loop1 fs iter self x y sx sy ignored pairs sx1 sy1 decided slice env nodes metadata env1 = ok out →
    ∀ G Δ codes key o, Inv W G Δ names self → key Δ.depth → o.Allows Δ →
      ElimPairsIn (Rd.ofEngine names self) G key o
        (iter.iter.slice.val.drop iter.iter.i).reverse codes →
      EnginePost W names G Δ self
        (match out with | .inl p => (.Ok p.1, p.2) | .inr p => p)
        (fun Δ' G' _ result => result = true → decided = true ∧
          AtOrigin G' o Δ' fun Δ'' => ElimPairsD W Δ'' codes)
def congruent (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  CongruentContract W names (Proof.Core.congruent fs)
def congruent_step (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  CongruentContract W names (Proof.Core.congruent_step fs)
def congruent_step_loop (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ self x y budget h sx h1 sy sx1 sy1 sx2 sy2 e1 s s1 e2 out,
    Proof.Core.congruent_step_loop fs self x y budget h sx h1 sy sx1 sy1 sx2 sy2 e1 s s1 e2 = ok out →
    ∀ G Δ xs ys o, Inv W G Δ names self → Reads (Rd.ofEngine names self) .spine sx2 xs →
      Reads (Rd.ofEngine names self) .spine sy2 ys → xs.length = ys.length →
      CElim.BelowAll Δ.depth xs → CElim.BelowAll Δ.depth ys →
      UsableBy o (G.handles.spine sx2) → UsableBy o (G.handles.spine sy2) → o.Allows Δ →
      EnginePost W names G Δ self
        (match out with | .inl t => (t.1, t.2.1) | .inr p => (.Ok true, p.1))
        (fun Δ' G' _ result => result = true → AtOrigin G' o Δ' fun Δ'' => Derives W Δ'' (.congElims xs ys))
/-- Conversion of two Π codes compares their domains and codomains. -/
def conv_pis (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ self x y out, Proof.Core.conv_pis fs self x y = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x a →
      ReadsVal (Rd.ofEngine names self) y b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ x → G.UsableVal Δ y → IsPi a → IsPi b →
      EnginePost W names G Δ self out (fun Δ' G' _ r =>
        r = true → AtOrigin G' (G.pairOrigin x y) Δ' fun Δ'' => ConvD W Δ'' a b)
/-- A Π comparison continuation compares both instantiated codomains. -/
def conv_pis_closure_call_once (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ p q self x out,
    Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once fs
      (p, q) (self, x) = ok out →
    ∀ G Δ P Q a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p P →
      ReadsVal (Rd.ofEngine names self) q Q → ReadsVal (Rd.ofEngine names self) x a →
      P.Below Δ.depth → Q.Below Δ.depth → a.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ q → G.UsableVal Δ x →
      EnginePost W names G Δ self out (fun Δ' G' _ r => r = true →
        AtOrigin G' ((G.pairOrigin p q).join (G.handles.val x)) Δ' fun Δ'' =>
          ∃ B C, InstD W Δ'' P a B ∧ InstD W Δ'' Q a C ∧ (ConvD W Δ'' B C ∨ ConvD W Δ'' C B))
def checked_type_closure_closure_2_call_once (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  ∀ self p a out,
    Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once
      fs p (self, a) = ok out →
    ∀ G Δ cp ca, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p cp →
      ReadsVal (Rd.ofEngine names self) a ca → cp.Below Δ.depth → ca.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ a →
      EnginePost W names G Δ self out (fun Δ' G' R l =>
        ∃ u, R.LvlReads l u ∧ AtOrigin G' (G.pairOrigin p a) Δ' fun Δ'' =>
          ∃ B, InstD W Δ'' cp ca B ∧ ∃ T, VTypeD W Δ'' .full B T ∧ WhnfD W Δ'' T (.sort u))
def checked_type_closure_closure_1_call_once (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  InferLevelContractBT W names true (fun self env body a =>
    Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Failure.call_once
      fs (env, body) (self, a))
def checked_type_closure_closure_call_once (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ self env body a out,
    Proof.Core.checked_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once
      fs (env, body) (self, a) = ok out →
    ∀ G Δ σ ca, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      ReadsVal (Rd.ofEngine names self) a ca → σ.Below Δ.depth → ca.Below Δ.depth →
      G.UsableEnv Δ env → G.UsableVal Δ a → TermScoped W Δ.termLocals.length body →
      EnginePost W names G Δ self out (fun Δ' G' =>
        ValOut (fun k => σ.Below k ∧ ca.Below k)
          (((G.handles.env env).join (G.handles.val a)).join (termOrigin W Δ body))
          (fun Δ'' τ => InferD W Δ'' .full (σ.push ca) body τ) Δ' G')
def apply_many (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ (self : nbe.Engine) f (args : Slice nbe.V) out,
    Proof.Core.apply_many fs self f args = ok out →
    ∀ G Δ a xs o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) f a →
      List.Forall₂ (ReadsVal (Rd.ofEngine names self)) args.val xs →
      a.Below Δ.depth → (∀ a ∈ xs, a.Below Δ.depth) → o.Allows Δ →
      (G.handles.val f).Refines o → (∀ v ∈ args.val, (G.handles.val v).Refines o) →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut (fun k => a.Below k ∧ ∀ a ∈ xs, a.Below k) o
          (fun Δ'' r => Derives W Δ'' (.applyElims a (appElims xs) r)) Δ' G')
def apply_many_loop (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ (args : Slice nbe.V) (self : nbe.Engine) f i out,
    Proof.Core.apply_many_loop fs args self f i = ok out →
    ∀ G Δ a xs o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) f a →
      List.Forall₂ (ReadsVal (Rd.ofEngine names self)) args.val xs →
      a.Below Δ.depth → (∀ a ∈ xs, a.Below Δ.depth) → o.Allows Δ →
      (G.handles.val f).Refines o → (∀ v ∈ args.val, (G.handles.val v).Refines o) →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut (fun k => a.Below k ∧ ∀ a ∈ xs, a.Below k) o
          (fun Δ'' r => Derives W Δ'' (.applyElims a (appElims (xs.drop i.val)) r)) Δ' G')
def same_family_instance (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  SameFamilyContract W names (Proof.Core.same_family_instance fs)
def same_family_instance_loop (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  SameFamilyLoopContract W names (Proof.Core.same_family_instance_loop fs)
def major_premise (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  MajorContract W names (Proof.Core.major_premise fs)
def major_premise_loop (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  MajorLoopContract W names (Proof.Core.major_premise_loop fs)
def iota (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  ConstStepContract W names (fun cls => cls = .Recursor) (Proof.Core.iota fs)
def structure_eta (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  StructureEtaContract W names (Proof.Core.structure_eta fs)
def structure_eta_loop (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  StructureEtaLoopContract W names (Proof.Core.structure_eta_loop fs)
def proof_only_structure (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  ProofOnlyContract W names (Proof.Core.proof_only_structure fs)
def proof_only_structure_loop (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  ProofOnlyLoopContract W names (Proof.Core.proof_only_structure_loop fs)
def fields_are_proofs (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  BoolValContract W names (fun d T => Derives W d (.fieldsProofs T)) (Proof.Core.fields_are_proofs fs)
def fields_are_proofs_closure_call_once (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  FieldsClosureContract W names (Proof.Core.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once fs)
def k_constructor (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  ∀ induct params, OptionalValContract W names
    (fun d m c => Derives W d (.kCtor induct params.val m c))
    (fun en v => Proof.Core.k_constructor fs en induct params v)
def unfold (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  UnfoldContract W names (Proof.Core.unfold fs)
def definition (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  DefinitionContract W names (Proof.Core.definition fs)
def native_arithmetic (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  NativeArithmeticContract W names (Proof.Core.native_arithmetic fs)
def as_nat (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   AsNatContract W names (Proof.Core.as_nat fs)
def as_nat_loop (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop := AsNatLoopContract W names (Proof.Core.as_nat_loop fs)
def projection_type_loop0_loop0 (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop := ProjectionFieldsContractBT W names (Proof.Core.projection_type_loop0_loop0 fs)
def infer_compound_closure_1_call_once (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  ∀ check, InferLevelContractBT W names check (fun self env body a =>
    Proof.Core.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Failure.call_once
      fs (env, check, body) (self, a))
def infer_compound_closure_call_once (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ self env body a out,
    Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once
      fs (env, body) (self, a) = ok out →
    ∀ G Δ σ ca, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      ReadsVal (Rd.ofEngine names self) a ca → σ.Below Δ.depth → ca.Below Δ.depth →
      G.UsableEnv Δ env → G.UsableVal Δ a → TermScoped W Δ.termLocals.length body →
      EnginePost W names G Δ self out (fun Δ' G' =>
        ValOut (fun k => σ.Below k ∧ ca.Below k)
          (((G.handles.env env).join (G.handles.val a)).join (termOrigin W Δ body))
          (fun Δ'' τ => InferD W Δ'' .full (σ.push ca) body τ) Δ' G')
def infer_compound_loop (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop := InferLoopContractBT W names (Proof.Core.infer_compound_loop fs)
def check_argument (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop := CheckArgumentContractBT W names (Proof.Core.check_argument fs)

def eval_let_footprint (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ (self : nbe.Engine) env value body out,
    Proof.Core.eval_let fs self env value body = ok out →
    ∀ G Δ σ e ty, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      σ.Below Δ.depth → G.UsableEnv Δ env → TermScoped W Δ.termLocals.length e →
      W.node e = some (.Let ty value body) →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → TermScoped W n e → σ.LocalPrefix W n →
      PrefixPost W names n self out

def eval_let_loop_footprint (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ (value : Std.U32) (self : nbe.Engine) env body out,
    Proof.Core.eval_let_loop fs value self env body = ok out →
    ∀ G Δ σ e ty, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      σ.Below Δ.depth → G.UsableEnv Δ env → TermScoped W Δ.termLocals.length e →
      W.node e = some (.Let ty value body) →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → TermScoped W n e → σ.LocalPrefix W n →
      PrefixPost W names n self out

def eval_app_loop_footprint (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ (self : nbe.Engine) env e head (args : Slice U32) f i out,
    Proof.Core.eval_app_loop fs self env e head args f i = ok out →
    ∀ G Δ σ a, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      ReadsVal (Rd.ofEngine names self) f a → σ.Below Δ.depth → a.Below Δ.depth →
      G.UsableEnv Δ env → G.UsableVal Δ f → i.val ≤ args.val.length →
      (∀ e ∈ args.val, TermScoped W Δ.termLocals.length e) →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → σ.LocalPrefix W n → a.LocalPrefix W n → (∀ e ∈ args.val, TermScoped W n e) →
      PrefixPost W names n self (appLoopResult out)

def eval_lam_args_footprint (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ (self : nbe.Engine) env (args : Slice U32) i lenv body out,
    Proof.Core.eval_lam_args fs self env args i lenv body = ok out →
    ∀ G Δ σ τ, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      EnvRep (Rd.ofEngine names self) lenv τ → σ.Below Δ.depth → τ.Below Δ.depth →
      G.UsableEnv Δ env → G.UsableEnv Δ lenv → i.val ≤ args.val.length →
      TermScoped W Δ.termLocals.length body → (∀ e ∈ args.val, TermScoped W Δ.termLocals.length e) →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → σ.LocalPrefix W n → τ.LocalPrefix W n → TermScoped W n body → (∀ e ∈ args.val, TermScoped W n e) →
      PrefixLamPost W names n self out

def eval_lam_args_loop_footprint (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ (args : Slice U32) (self : nbe.Engine) env i lenv body out,
    Proof.Core.eval_lam_args_loop fs args self env i lenv body = ok out →
    ∀ G Δ σ τ, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      EnvRep (Rd.ofEngine names self) lenv τ → σ.Below Δ.depth → τ.Below Δ.depth →
      G.UsableEnv Δ env → G.UsableEnv Δ lenv → i.val ≤ args.val.length →
      TermScoped W Δ.termLocals.length body → (∀ e ∈ args.val, TermScoped W Δ.termLocals.length e) →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → σ.LocalPrefix W n → τ.LocalPrefix W n → TermScoped W n body → (∀ e ∈ args.val, TermScoped W n e) →
      PrefixLamPost W names n self out

def apply_many_footprint (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ (self : nbe.Engine) f (args : Slice nbe.V) out,
    Proof.Core.apply_many fs self f args = ok out →
    ∀ G Δ a xs o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) f a →
      List.Forall₂ (ReadsVal (Rd.ofEngine names self)) args.val xs →
      a.Below Δ.depth → (∀ a ∈ xs, a.Below Δ.depth) → o.Allows Δ →
      (G.handles.val f).Refines o → (∀ v ∈ args.val, (G.handles.val v).Refines o) →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n → (∀ a ∈ xs, a.LocalPrefix W n) →
      PrefixPost W names n self out

def apply_many_loop_footprint (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ (args : Slice nbe.V) (self : nbe.Engine) f i out,
    Proof.Core.apply_many_loop fs args self f i = ok out →
    ∀ G Δ a xs o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) f a →
      List.Forall₂ (ReadsVal (Rd.ofEngine names self)) args.val xs →
      a.Below Δ.depth → (∀ a ∈ xs, a.Below Δ.depth) → o.Allows Δ →
      (G.handles.val f).Refines o → (∀ v ∈ args.val, (G.handles.val v).Refines o) →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n → (∀ a ∈ xs, a.LocalPrefix W n) →
      PrefixPost W names n self out

def apply_elims_footprint (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ (self : nbe.Engine) f (elims : Slice nbe.Elim) out,
    Proof.Core.apply_elims fs self f elims = ok out →
    ∀ G Δ a es o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) f a →
      List.Forall₂ ((Reads (Rd.ofEngine names self) .elim)) elims.val es →
      a.Below Δ.depth → CElim.BelowAll Δ.depth es → o.Allows Δ →
      (G.handles.val f).Refines o →
      (∀ v, nbe.Elim.App v ∈ elims.val → (G.handles.val v).Refines o) →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n → CElim.LocalPrefixAll W n es →
      PrefixPost W names n self out

def apply_elims_loop_footprint (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ (iter : core.slice.iter.Iter nbe.Elim) (self : nbe.Engine) f
      (args : smallvec.SmallVec (Array nbe.V 8#usize) nbe.V) out,
    Proof.Core.apply_elims_loop fs iter self f args = ok out →
    ∀ G Δ a xs es o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) f a →
      List.Forall₂ (ReadsVal (Rd.ofEngine names self)) args.data.val xs →
      List.Forall₂ ((Reads (Rd.ofEngine names self) .elim)) (iter.slice.val.drop iter.i) es →
      a.Below Δ.depth → (∀ a ∈ xs, a.Below Δ.depth) → CElim.BelowAll Δ.depth es → o.Allows Δ →
      (G.handles.val f).Refines o → (∀ v ∈ args.data.val, (G.handles.val v).Refines o) →
      (∀ v, nbe.Elim.App v ∈ iter.slice.val.drop iter.i → (G.handles.val v).Refines o) →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n → (∀ a ∈ xs, a.LocalPrefix W n) → CElim.LocalPrefixAll W n es →
      PrefixPost W names n self out

def string_list_loop_footprint (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ (iter : core.iter.adapters.rev.Rev core.str.iter.Chars) (self : nbe.Engine)
  (s : nbe.V) (check1 : Bool) (e : Std.U32) (text : alloc.sync.Arc String)
  (char_ : Std.U32) (nil : Std.U32) (cons : Std.U32) (of_nat : Std.U32)
  (char_ty : nbe.V) (nil1 : nbe.V) (cons1 : nbe.V) (of_nat1 : nbe.V)
  (list : nbe.V) (cons2 : nbe.V) (s1 : Str) (s2 : String)
  (a : Array Std.U32 0#usize) (a1 : Array Std.U32 1#usize)
  (a2 : Array Std.U32 1#usize) (a3 : Array Std.U32 0#usize)
  (e1 : env.Environment) (s3 : Slice expr_ast.Node)
  (s4 : Slice scope_backend.Meta) (e2 : env.Environment)
  (s5 : Slice expr_ast.Node) (s6 : Slice scope_backend.Meta)
  (e3 : env.Environment) (s7 : Slice expr_ast.Node)
  (s8 : Slice scope_backend.Meta) (e4 : env.Environment)
  (s9 : Slice expr_ast.Node) (s10 : Slice scope_backend.Meta)
  (e5 : env.Environment) (s11 : Slice expr_ast.Node)
  (s12 : Slice scope_backend.Meta) (e6 : env.Environment)
  (s13 : Slice expr_ast.Node) (s14 : Slice scope_backend.Meta)
  (e7 : env.Environment) out,
    Proof.Core.string_list_loop fs iter self s check1 e text char_ nil cons of_nat
      char_ty nil1 cons1 of_nat1 list cons2 s1 s2 a a1 a2 a3 e1 s3 s4 e2 s5 s6 e3 s7 s8
      e4 s9 s10 e5 s11 s12 e6 s13 s14 e7 = ok out →
    ∀ G Δ o chars suffix, Inv W G Δ names self → o.Allows Δ → RevCharsRead iter chars →
      StringBuildState W check1 G Δ (Rd.ofEngine names self) o char_ty cons1 of_nat1 list cons2 suffix →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → (∀ v ∈ [char_ty, cons1, of_nat1, list, cons2], PrefixValReads W n (Rd.ofEngine names self) v) →
      PrefixPost W names n self (stringLoopResult out)

def apply_footprint (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  Val2FootprintContract W names (Proof.Core.apply fs)

def project_footprint (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ProjectFootprintContract W names (Proof.Core.project fs)

def string_constructor_footprint (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ValFootprintContract W names (Proof.Core.string_constructor fs)

def string_list_footprint (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ check, ValFootprintContract W names (fun self s => Proof.Core.string_list fs self s check)

def lam_domain_footprint (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ValFootprintContract W names (Proof.Core.lam_domain fs)

end Contract

/-- The simultaneous specification of the shared fixed point: every function's contract. -/
def CoreSpec (W : World) (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) :
    Prop :=
  Contract.under01Boolcongruent_stepclosure W names fs ∧
    Contract.congruent_step_closure_call_once W names fs ∧ Contract.instantiate W names fs ∧
    Contract.infer W names fs ∧ Contract.infer_closure_call_once W names fs ∧
    Contract.infer_compound W names fs ∧ Contract.projection_type W names fs ∧
    Contract.projection_type_loop0 W names fs ∧ Contract.pi_apply W names fs ∧
    Contract.ty_pi W names fs ∧ Contract.whnf W names fs ∧ Contract.whnf_loop W names fs ∧
    Contract.step W names fs ∧ Contract.step_closure_call_once W names fs ∧
    Contract.quot W names fs ∧ Contract.apply_elims W names fs ∧
    Contract.apply_elims_loop W names fs ∧ Contract.project W names fs ∧
    Contract.string_constructor W names fs ∧ Contract.apply W names fs ∧
    Contract.eval W names fs ∧ Contract.eval_leaf W names fs ∧ Contract.«local» W names fs ∧
    Contract.eval_memo W names fs ∧ Contract.eval_memo_closure_1_call_once W names fs ∧
    Contract.eval_compound W names fs ∧ Contract.eval_let W names fs ∧
    Contract.eval_let_loop W names fs ∧ Contract.eval_app W names fs ∧
    Contract.eval_app_loop W names fs ∧ Contract.eval_lam_args W names fs ∧
    Contract.eval_lam_args_loop W names fs ∧ Contract.eval_memo_closure_call_once W names fs ∧
    Contract.string_list W names fs ∧ Contract.string_list_loop W names fs ∧
    Contract.checked_type W names fs ∧ Contract.checked_type_closure_call_once W names fs ∧
    Contract.string_type W names fs ∧ Contract.conv_types W names fs ∧ Contract.conv W names fs ∧
    Contract.conv_loop0 W names fs ∧ Contract.conv_closure_call_once W names fs ∧
    Contract.conv_step W names fs ∧ Contract.conv_cold W names fs ∧
    Contract.conv_unit W names fs ∧ Contract.value_type W names fs ∧
    Contract.type_level W names fs ∧ Contract.type_level_closure_call_once W names fs ∧
    Contract.type_level_closure_closure_call_once W names fs ∧ Contract.lam_domain W names fs ∧
    Contract.sort_level W names fs ∧ Contract.value_type_closure_call_once W names fs ∧
    Contract.spine_type W names fs ∧ Contract.spine_type_loop W names fs ∧
    Contract.pi_domain W names fs ∧ Contract.ty_value W names fs ∧
    Contract.head_type W names fs ∧ Contract.const_type W names fs ∧
    Contract.checked_head_type W names fs ∧ Contract.conv_structure_eta W names fs ∧
    Contract.conv_structure_eta_loop W names fs ∧ Contract.conv_lambdas W names fs ∧
    Contract.conv_lambdas_closure_call_once W names fs ∧ Contract.body_type W names fs ∧
    Contract.conv_eta W names fs ∧ Contract.conv_eta_closure_call_once W names fs ∧
    Contract.proof_irrelevant W names fs ∧ Contract.is_prop_type W names fs ∧
    Contract.is_prop_type_closure_call_once W names fs ∧
    Contract.is_prop_type_closure_closure_call_once W names fs ∧
    Contract.static_proof W names fs ∧ Contract.signature W names fs ∧
    Contract.declared_signature W names fs ∧ Contract.telescope_signature W names fs ∧
    Contract.telescope_signature_closure_call_once W names fs ∧ Contract.conv_delta W names fs ∧
    Contract.conv_spines W names fs ∧ Contract.conv_spines_loop1 W names fs ∧
    Contract.probe_spines W names fs ∧ Contract.probe_spines_loop1 W names fs ∧
    Contract.congruent W names fs ∧ Contract.congruent_step W names fs ∧
    Contract.congruent_step_loop W names fs ∧ Contract.conv_pis W names fs ∧
    Contract.conv_pis_closure_call_once W names fs ∧
    Contract.checked_type_closure_closure_2_call_once W names fs ∧
    Contract.checked_type_closure_closure_1_call_once W names fs ∧
    Contract.checked_type_closure_closure_call_once W names fs ∧ Contract.apply_many W names fs ∧
    Contract.apply_many_loop W names fs ∧ Contract.same_family_instance W names fs ∧
    Contract.same_family_instance_loop W names fs ∧ Contract.major_premise W names fs ∧
    Contract.major_premise_loop W names fs ∧ Contract.iota W names fs ∧
    Contract.structure_eta W names fs ∧ Contract.structure_eta_loop W names fs ∧
    Contract.proof_only_structure W names fs ∧ Contract.proof_only_structure_loop W names fs ∧
    Contract.fields_are_proofs W names fs ∧
    Contract.fields_are_proofs_closure_call_once W names fs ∧ Contract.k_constructor W names fs ∧
    Contract.unfold W names fs ∧ Contract.definition W names fs ∧
    Contract.native_arithmetic W names fs ∧ Contract.as_nat W names fs ∧
    Contract.as_nat_loop W names fs ∧ Contract.projection_type_loop0_loop0 W names fs ∧
    Contract.infer_compound_closure_1_call_once W names fs ∧
    Contract.infer_compound_closure_call_once W names fs ∧
    Contract.infer_compound_loop W names fs ∧ Contract.check_argument W names fs ∧
    Contract.eval_let_footprint W names fs ∧
    Contract.eval_let_loop_footprint W names fs ∧
    Contract.eval_app_loop_footprint W names fs ∧
    Contract.eval_lam_args_footprint W names fs ∧
    Contract.eval_lam_args_loop_footprint W names fs ∧
    Contract.apply_many_footprint W names fs ∧
    Contract.apply_many_loop_footprint W names fs ∧
    Contract.apply_elims_footprint W names fs ∧
    Contract.apply_elims_loop_footprint W names fs ∧
    Contract.string_list_loop_footprint W names fs ∧
    Contract.apply_footprint W names fs ∧
    Contract.project_footprint W names fs ∧
    Contract.string_constructor_footprint W names fs ∧
    Contract.string_list_footprint W names fs ∧
    Contract.lam_domain_footprint W names fs

/-- The store-view suffix of string iteration has the pointwise computation order. -/
noncomputable local instance stringListLoopTailOrder : CCPO (env.Environment →
    Slice expr_ast.Node →
    Slice scope_backend.Meta →
    env.Environment →
    Slice expr_ast.Node →
    Slice scope_backend.Meta →
    env.Environment →
    Slice expr_ast.Node →
    Slice scope_backend.Meta →
    env.Environment →
    Slice expr_ast.Node →
    Slice scope_backend.Meta →
    env.Environment →
    Slice expr_ast.Node →
    Slice scope_backend.Meta →
    env.Environment →
    Slice expr_ast.Node →
    Slice scope_backend.Meta →
    env.Environment →
    Result (_root_.Sum (nbe.V × nbe.Engine) (core.result.Result nbe.V nbe.Failure × nbe.Engine))) :=
  by
    repeat' refine @Lean.Order.instCCPOPi _ _ (fun _ => ?_)
    infer_instance

set_option synthInstance.maxSize 1000000000000000 in
theorem coreSpec_admissible (W : World) (names : verified_arena.Arena env.NameKey) :
    admissible (CoreSpec W names) := by
  unfold CoreSpec
  apply admissible_and
  · exact Proof.Core.under01Boolcongruent_stepclosure.admissible (UnderCongruentContract W names)
      (by unfold UnderCongruentContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolFailure.call_once.admissible
      (CongruentClosureContract W names)
      (by unfold CongruentClosureContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.instantiate.admissible
      (Val2Contract W names (fun Δ a b c => InstD W Δ a b c))
      (by unfold Val2Contract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.infer.admissible (InferContract W names)
      (by unfold InferContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVFailure.call_once.admissible
      (fun f => InferContract W names (fun self check env e => f (check, env, e) self))
      (by unfold InferContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.infer_compound.admissible (InferContract W names)
      (by unfold InferContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.projection_type.admissible (ProjTypeContract W names)
      (by unfold ProjTypeContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.projection_type_loop0.admissible (ProjectionParamsContractBT W names)
      (by unfold ProjectionParamsContractBT; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.pi_apply.admissible
      (fun f => (∀ d, ApplyTermContractBT W names (fun self env b a => f self (.Term env d b) a)) ∧
        (∀ p, ApplyTermContractBT W names (fun self env b a => f self (.Closure p env b) a)) ∧
        (∀ self p a out, f self (.Value p) a = ok out →
          ∀ G Δ cp ca, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p cp →
            ReadsVal (Rd.ofEngine names self) a ca → cp.Below Δ.depth → ca.Below Δ.depth →
            G.UsableVal Δ p → G.UsableVal Δ a →
            EnginePost W names G Δ self out (fun Δ' G' R ty =>
              ∃ v, ty = .Value v ∧ ValOut (fun k => cp.Below k ∧ ca.Below k) (G.pairOrigin p a)
                (fun Δ'' τ => InstD W Δ'' cp ca τ) Δ' G' R v)))
      (by
        apply admissible_and
        · unfold ApplyTermContractBT; admissible_ok_imp
        apply admissible_and
        · unfold ApplyTermContractBT; admissible_ok_imp
        admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.ty_pi.admissible
      (fun f => TyPiValueContractBT W names (fun self v => f self (.Value v)) ∧
        TyPiTermContractBT W names (fun self env e => f self (.Term env e)))
      (by
        apply admissible_and
        · unfold TyPiValueContractBT; admissible_ok_imp
        · unfold TyPiTermContractBT; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.whnf.admissible
      (ValContract W names (fun Δ a b => WhnfD W Δ a b))
      (by unfold ValContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.whnf_loop.admissible (WhnfLoopContract W names)
      (by unfold WhnfLoopContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.step.admissible (StepContract W names)
      (by unfold StepContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVFailure.call_once.admissible (StepClosureContract W names)
      (by unfold StepClosureContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.quot.admissible (ConstStepContract W names (fun cls => cls = .QuotLift ∨ cls = .QuotInd))
      (by unfold ConstStepContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.apply_elims.admissible
      (fun fn => ∀ (self : nbe.Engine) f (elims : Slice nbe.Elim) out,
    fn self f elims = ok out →
    ∀ G Δ a es o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) f a →
      List.Forall₂ ((Reads (Rd.ofEngine names self) .elim)) elims.val es →
      a.Below Δ.depth → CElim.BelowAll Δ.depth es → o.Allows Δ →
      (G.handles.val f).Refines o →
      (∀ v, nbe.Elim.App v ∈ elims.val → (G.handles.val v).Refines o) →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut (fun k => a.Below k ∧ CElim.BelowAll k es) o
          (fun Δ'' r => Derives W Δ'' (.applyElims a es r)) Δ' G'))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.apply_elims_loop.admissible
      (fun fn => ∀ (iter : core.slice.iter.Iter nbe.Elim) (self : nbe.Engine) f
      (args : smallvec.SmallVec (Array nbe.V 8#usize) nbe.V) out,
    fn iter self f args = ok out →
    ∀ G Δ a xs es o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) f a →
      List.Forall₂ (ReadsVal (Rd.ofEngine names self)) args.data.val xs →
      List.Forall₂ ((Reads (Rd.ofEngine names self) .elim)) (iter.slice.val.drop iter.i) es →
      a.Below Δ.depth → (∀ a ∈ xs, a.Below Δ.depth) → CElim.BelowAll Δ.depth es → o.Allows Δ →
      (G.handles.val f).Refines o → (∀ v ∈ args.data.val, (G.handles.val v).Refines o) →
      (∀ v, nbe.Elim.App v ∈ iter.slice.val.drop iter.i → (G.handles.val v).Refines o) →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut (fun k => a.Below k ∧ (∀ a ∈ xs, a.Below k) ∧ CElim.BelowAll k es) o
          (fun Δ'' r => Derives W Δ'' (.applyElims a (appElims xs ++ es) r)) Δ' G'))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.project.admissible (ProjectContract W names)
      (by unfold ProjectContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.string_constructor.admissible
      (ValContract W names (fun Δ a b => Derives W Δ (.strCtor a b)))
      (by unfold ValContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.apply.admissible
      (Val2Contract W names (fun Δ a b c => Derives W Δ (.apply a b c)))
      (by unfold Val2Contract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.eval.admissible (EvalContract W names)
      (by
        unfold EvalContract
        apply admissible_and
        · unfold EvalSemantics; admissible_ok_imp
        · unfold EvalFootprintContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.eval_leaf.admissible (EvalContract W names)
      (by
        unfold EvalContract
        apply admissible_and
        · unfold EvalSemantics; admissible_ok_imp
        · unfold EvalFootprintContract; admissible_ok_imp)
  apply admissible_and
  · apply admissible_and
    · exact Proof.Core.«local».admissible (LocalSemantics W names)
        (by unfold LocalSemantics; admissible_ok_imp)
    · exact Proof.Core.«local».admissible (LocalFootprintContract W names)
        (by unfold LocalFootprintContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.eval_memo.admissible (EvalContract W names)
      (by
        unfold EvalContract
        apply admissible_and
        · unfold EvalSemantics; admissible_ok_imp
        · unfold EvalFootprintContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once.admissible
      (fun f => EvalContract W names (fun self env e => f (env, e) self))
      (by
        unfold EvalContract
        apply admissible_and
        · unfold EvalSemantics; admissible_ok_imp
        · unfold EvalFootprintContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.eval_compound.admissible (EvalContract W names)
      (by
        unfold EvalContract
        apply admissible_and
        · unfold EvalSemantics; admissible_ok_imp
        · unfold EvalFootprintContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.eval_let.admissible
      (fun f => ∀ (self : nbe.Engine) env value body out,
          f self env value body = ok out →
          ∀ G Δ σ e ty, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
            σ.Below Δ.depth → G.UsableEnv Δ env → TermScoped W Δ.termLocals.length e →
      W.node e = some (.Let ty value body) →
            EnginePost W names G Δ self out
              (fun Δ' G' => ValOut σ.Below (G.termOrigin W Δ env e)
                (fun Δ'' a => EvalD W Δ'' σ e a) Δ' G'))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.eval_let_loop.admissible
      (fun f => ∀ (value : Std.U32) (self : nbe.Engine) env body out,
          f value self env body = ok out →
          ∀ G Δ σ e ty, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
            σ.Below Δ.depth → G.UsableEnv Δ env → TermScoped W Δ.termLocals.length e →
      W.node e = some (.Let ty value body) →
            EnginePost W names G Δ self out
              (fun Δ' G' => ValOut σ.Below (G.termOrigin W Δ env e)
                (fun Δ'' a => EvalD W Δ'' σ e a) Δ' G'))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.eval_app.admissible (EvalContract W names)
      (by
        unfold EvalContract
        apply admissible_and
        · unfold EvalSemantics; admissible_ok_imp
        · unfold EvalFootprintContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.eval_app_loop.admissible
      (fun f => ∀ (self : nbe.Engine) env e head (args : Slice U32) v i out,
    f self env e head args v i = ok out →
    ∀ G Δ σ a, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      ReadsVal (Rd.ofEngine names self) v a → σ.Below Δ.depth → a.Below Δ.depth →
      G.UsableEnv Δ env → G.UsableVal Δ v → i.val ≤ args.val.length →
      (∀ e ∈ args.val, TermScoped W Δ.termLocals.length e) →
      EnginePost W names G Δ self (appLoopResult out)
        (fun Δ' G' => ValOut (fun k => σ.Below k ∧ a.Below k)
          (appOrigin G W Δ env v args.val)
          (fun Δ'' r => AppTermsD W Δ'' σ args.val i.val a r) Δ' G'))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.eval_lam_args.admissible
      (fun f => ∀ (self : nbe.Engine) env (args : Slice U32) i lenv body out,
    f self env args i lenv body = ok out →
    ∀ G Δ σ τ, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      EnvRep (Rd.ofEngine names self) lenv τ → σ.Below Δ.depth → τ.Below Δ.depth →
      G.UsableEnv Δ env → G.UsableEnv Δ lenv → i.val ≤ args.val.length →
      TermScoped W Δ.termLocals.length body → (∀ e ∈ args.val, TermScoped W Δ.termLocals.length e) →
      EnginePost W names G Δ self out
        (LamArgsOut W σ τ (lamArgsOrigin G W Δ env lenv args.val body) args.val body i.val))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.eval_lam_args_loop.admissible
      (fun f => ∀ (args : Slice U32) (self : nbe.Engine) env i lenv body out,
    f args self env i lenv body = ok out →
    ∀ G Δ σ τ, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      EnvRep (Rd.ofEngine names self) lenv τ → σ.Below Δ.depth → τ.Below Δ.depth →
      G.UsableEnv Δ env → G.UsableEnv Δ lenv → i.val ≤ args.val.length →
      TermScoped W Δ.termLocals.length body → (∀ e ∈ args.val, TermScoped W Δ.termLocals.length e) →
      EnginePost W names G Δ self out
        (LamArgsOut W σ τ (lamArgsOrigin G W Δ env lenv args.val body) args.val body i.val))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once.admissible
      (fun f => EvalContract W names (fun self env e => f (env, e) self))
      (by
        unfold EvalContract
        apply admissible_and
        · unfold EvalSemantics; admissible_ok_imp
        · unfold EvalFootprintContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.string_list.admissible
      (fun fn => ∀ check, IndependentValContract W names (StringListRel W check) (fun self s => fn self s check))
      (by
        apply admissible_pi
        intro check
        unfold IndependentValContract
        admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.string_list_loop.admissible
      (fun fn =>
  ∀ (iter : core.iter.adapters.rev.Rev core.str.iter.Chars) (self : nbe.Engine)
  (s : nbe.V) (check1 : Bool) (e : Std.U32) (text : alloc.sync.Arc String)
  (char_ : Std.U32) (nil : Std.U32) (cons : Std.U32) (of_nat : Std.U32)
  (char_ty : nbe.V) (nil1 : nbe.V) (cons1 : nbe.V) (of_nat1 : nbe.V)
  (list : nbe.V) (cons2 : nbe.V) (s1 : Str) (s2 : String)
  (a : Array Std.U32 0#usize) (a1 : Array Std.U32 1#usize)
  (a2 : Array Std.U32 1#usize) (a3 : Array Std.U32 0#usize)
  (e1 : env.Environment) (s3 : Slice expr_ast.Node)
  (s4 : Slice scope_backend.Meta) (e2 : env.Environment)
  (s5 : Slice expr_ast.Node) (s6 : Slice scope_backend.Meta)
  (e3 : env.Environment) (s7 : Slice expr_ast.Node)
  (s8 : Slice scope_backend.Meta) (e4 : env.Environment)
  (s9 : Slice expr_ast.Node) (s10 : Slice scope_backend.Meta)
  (e5 : env.Environment) (s11 : Slice expr_ast.Node)
  (s12 : Slice scope_backend.Meta) (e6 : env.Environment)
  (s13 : Slice expr_ast.Node) (s14 : Slice scope_backend.Meta)
  (e7 : env.Environment) out,
    fn iter self s check1 e text char_ nil cons of_nat
      char_ty nil1 cons1 of_nat1 list cons2 s1 s2 a a1 a2 a3 e1 s3 s4 e2 s5 s6 e3 s7 s8
      e4 s9 s10 e5 s11 s12 e6 s13 s14 e7 = ok out →
    ∀ G Δ o chars suffix, Inv W G Δ names self → o.Allows Δ → RevCharsRead iter chars →
      StringBuildState W check1 G Δ (Rd.ofEngine names self) o char_ty cons1 of_nat1 list cons2 suffix →
      EnginePost W names G Δ self (stringLoopResult out) (fun Δ' G' R v =>
        ∃ hr : ClosedHandle G' R o v,
          AtOrigin G' o Δ' fun Δ'' => Derives W Δ'' (.strList check1 (chars.reverse ++ suffix) hr.code))) (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.checked_type.admissible
      (ValContract W names (fun Δ a b => VariantVTypeD W Δ .full a b))
      (by unfold ValContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVFailure.call_once.admissible
      (fun f => ValContract W names (fun Δ a b => VariantVTypeD W Δ .full a b) (fun self v => f v self))
      (by unfold ValContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.string_type.admissible (StringTypeContract W names)
      (by unfold StringTypeContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.conv_types.admissible (ConvContract W names)
      (by unfold ConvContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.conv.admissible (ConvContract W names)
      (by unfold ConvContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.conv_loop0.admissible
      (fun f =>
  ∀ self x y curX curY visited eager env out,
    f self x y curX curY visited eager env = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) curX a →
      ReadsVal (Rd.ofEngine names self) curY b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ curX → G.UsableVal Δ curY →
      PendingConversions W G (Rd.ofEngine names self) (G.pairOrigin curX curY) a b visited.data.val →
      EnginePost W names G Δ self
        (match out with | .inl t => (.Ok t.2.2.2.2, t.1) | .inr p => p)
        (fun Δ' G' R result =>
          (result = true → AtOrigin G' (G.pairOrigin curX curY) Δ' fun Δ'' => ConvD W Δ'' a b ∨ ConvD W Δ'' b a) ∧
          ∀ en u v keys verdict, out = .inl (en, u, v, keys, verdict) → verdict = true →
            ConversionBatch W G' R keys.data.val))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFailure.call_once.admissible
      (fun f => ConvStepContract W names (fun self x y => f (x, y) self))
      (by unfold ConvStepContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.conv_step.admissible (ConvStepContract W names)
      (by unfold ConvStepContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.conv_cold.admissible (ConvStepContract W names)
      (by unfold ConvStepContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.conv_unit.admissible (ConvContract W names)
      (by unfold ConvContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.value_type.admissible
      (ValContract W names (fun Δ a b => VariantVTypeD W Δ .io a b))
      (by unfold ValContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.type_level.admissible
      (LevelContract W names (fun Δ a u => Derives W Δ (.level a u)))
      (by unfold LevelContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once.admissible
      (fun f => LevelContract W names (fun Δ a u => Derives W Δ (.level a u)) (fun self v => f v self))
      (by unfold LevelContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once.admissible
      (fun f => ∀ self p a out, f p (self, a) = ok out →
        ∀ G Δ cp ca, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p cp →
          ReadsVal (Rd.ofEngine names self) a ca → cp.Below Δ.depth → ca.Below Δ.depth →
          G.UsableVal Δ p → G.UsableVal Δ a →
          EnginePost W names G Δ self out (fun Δ' G' R l =>
            ∃ u, R.LvlReads l u ∧ AtOrigin G' (G.pairOrigin p a) Δ' fun Δ'' =>
              ∃ B, InstD W Δ'' cp ca B ∧ Derives W Δ'' (.level B u)))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.lam_domain.admissible (DomainContract W names)
      (by unfold DomainContract ValContract; admissible_ok_imp)
  apply admissible_and
  · apply admissible_and
    · exact Proof.Core.sort_level.admissible
        (LevelContract W names (fun Δ a u => WhnfD W Δ a (.sort u)))
        (by unfold LevelContract; admissible_ok_imp)
    · exact Proof.Core.sort_level.admissible (ScalarFootprintContract W names)
        (by unfold ScalarFootprintContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once.admissible
      (fun f => SpineTypeContractBT W names false (fun self h sp => f (h, sp) self))
      (by unfold SpineTypeContractBT; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.spine_type.admissible
      (fun f => ∀ check, SpineTypeContractBT W names check (fun self h sp => f self h sp check))
      (by unfold SpineTypeContractBT; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.spine_type_loop.admissible (SpineLoopContractBT W names)
      (by unfold SpineLoopContractBT; admissible_ok_imp)
  apply admissible_and
  · apply admissible_and
    · exact Proof.Core.pi_domain.admissible
        (fun f => (∀ b, EvalContract W names (fun self env d => f self (.Term env d b))) ∧
          (∀ env b, DomainContract W names (fun self p => f self (.Closure p env b))) ∧
          DomainContract W names (fun self p => f self (.Value p)))
        (by
          apply admissible_and
          · apply admissible_pi; intro b
            unfold EvalContract
            apply admissible_and
            · unfold EvalSemantics; admissible_ok_imp
            · unfold EvalFootprintContract; admissible_ok_imp
          · apply admissible_and
            · apply admissible_pi; intro env; apply admissible_pi; intro b
              unfold DomainContract ValContract; admissible_ok_imp
            · unfold DomainContract ValContract; admissible_ok_imp)
    · exact Proof.Core.pi_domain.admissible
        (fun fn => (∀ b, EvalFootprintContract W names (fun self env d => fn self (.Term env d b))) ∧
          (∀ env b, ValFootprintContract W names (fun self p => fn self (.Closure p env b))) ∧
          ValFootprintContract W names (fun self p => fn self (.Value p)))
        (by
          apply admissible_and
          · apply admissible_pi; intro b
            unfold EvalFootprintContract; admissible_ok_imp
          apply admissible_and
          · apply admissible_pi; intro env; apply admissible_pi; intro b
            unfold ValFootprintContract; admissible_ok_imp
          · unfold ValFootprintContract; admissible_ok_imp)
  apply admissible_and
  · apply admissible_and
    · exact Proof.Core.ty_value.admissible
        (fun f => ValContract W names (fun _ a b => b = a) (fun self v => f self (.Value v)) ∧
          EvalContract W names (fun self env e => f self (.Term env e)))
        (by
          apply admissible_and
          · unfold ValContract; admissible_ok_imp
          · unfold EvalContract
            apply admissible_and
            · unfold EvalSemantics; admissible_ok_imp
            · unfold EvalFootprintContract; admissible_ok_imp)
    · exact Proof.Core.ty_value.admissible
        (fun fn => ValFootprintContract W names (fun self v => fn self (.Value v)) ∧
          EvalFootprintContract W names (fun self env e => fn self (.Term env e)))
        (by
          apply admissible_and
          · unfold ValFootprintContract; admissible_ok_imp
          · unfold EvalFootprintContract; admissible_ok_imp)
  apply admissible_and
  · apply admissible_and
    · exact Proof.Core.head_type.admissible (HeadTypeContractBT W names .io)
        (by unfold HeadTypeContractBT; admissible_ok_imp)
    · exact Proof.Core.head_type.admissible (HeadTypeFootprintContract W names)
        (by unfold HeadTypeFootprintContract; admissible_ok_imp)
  apply admissible_and
  · apply admissible_and
    · exact Proof.Core.const_type.admissible (ConstTypeContract W names)
        (by unfold ConstTypeContract; admissible_ok_imp)
    · exact Proof.Core.const_type.admissible (ConstTypeFootprintContract W names)
        (by unfold ConstTypeFootprintContract; admissible_ok_imp)
  apply admissible_and
  · apply admissible_and
    · exact Proof.Core.checked_head_type.admissible (HeadTypeContractBT W names .full)
        (by unfold HeadTypeContractBT; admissible_ok_imp)
    · exact Proof.Core.checked_head_type.admissible (HeadTypeFootprintContract W names)
        (by unfold HeadTypeFootprintContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.conv_structure_eta.admissible
      (fun f =>
  ∀ self x y out, f self x y = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x a →
      ReadsVal (Rd.ofEngine names self) y b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ x → G.UsableVal Δ y →
      EnginePost W names G Δ self out (fun Δ' G' _ r =>
        r = true → AtOrigin G' (G.pairOrigin x y) Δ' fun Δ'' => Derives W Δ'' (.etaConv a b)))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.conv_structure_eta_loop.admissible
      (fun f =>
  ∀ iter self x y c sp induct params fields tx ty args e s s1 e1 s2 s3 e2 s4 s5 e3 out,
    f iter self x y c sp induct params fields tx ty args e
      s s1 e1 s2 s3 e2 s4 s5 e3 = ok out →
    ∀ G Δ X vs key o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x X →
      ScopedBy key X → UsableBy o (G.handles.val x) → key Δ.depth → o.Allows Δ →
      ArgsIn (Rd.ofEngine names self) G key o args.data.val vs →
      iter.end = fields → vs.length = params.val + fields.val → fields.val ≤ U32.max →
      (∃ nm, Spec.CNameReads self.env induct nm) →
      EnginePost W names G Δ self
        (match out with | .inl en => (.Ok true, en) | .inr p => p)
        (fun Δ' G' _ result => result = true → AtOrigin G' o Δ' fun Δ'' =>
          Derives W Δ'' (.etaConvFields X induct iter.start.val
            (vs.drop (params.val + iter.start.val)))))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.conv_lambdas.admissible
      (fun f =>
  ∀ self x y out, f self x y = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x a →
      ReadsVal (Rd.ofEngine names self) y b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ x → G.UsableVal Δ y → IsLam a → IsLam b →
      EnginePost W names G Δ self out (fun Δ' G' _ r =>
        r = true → AtOrigin G' (G.pairOrigin x y) Δ' fun Δ'' => ConvD W Δ'' a b))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once.admissible
      (fun f =>
  ∀ p q self x out,
    f
      (p, q) (self, x) = ok out →
    ∀ G Δ P Q a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p P →
      ReadsVal (Rd.ofEngine names self) q Q → ReadsVal (Rd.ofEngine names self) x a →
      P.Below Δ.depth → Q.Below Δ.depth → a.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ q → G.UsableVal Δ x → IsLam P → IsLam Q →
      EnginePost W names G Δ self out (fun Δ' G' _ r => r = true →
        AtOrigin G' ((G.pairOrigin p q).join (G.handles.val x)) Δ' fun Δ'' =>
          ∃ B C, Derives W Δ'' (.apply P a B) ∧ Derives W Δ'' (.apply Q a C) ∧
            Derives W Δ'' (.lamBodies P Q a B C) ∧ (ConvD W Δ'' B C ∨ ConvD W Δ'' C B)))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.body_type.admissible
      (Val2Contract W names (fun Δ a v τ => match a with
        | .lam _ σ b => InferD W Δ .full (σ.push v) b τ
        | _ => False))
      (by unfold Val2Contract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.conv_eta.admissible
      (fun f =>
  ∀ self x y out, f self x y = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x a →
      ReadsVal (Rd.ofEngine names self) y b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ x → G.UsableVal Δ y → IsLam a → b.IsNeutral →
      EnginePost W names G Δ self out (fun Δ' G' _ r => r = true →
        AtOrigin G' (G.pairOrigin x y) Δ' fun Δ'' => ConvD W Δ'' a b ∧ ConvD W Δ'' b a))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once.admissible
      (fun f =>
  ∀ p q self x out,
    f
      (p, q) (self, x) = ok out →
    ∀ G Δ d σ body Q a, Inv W G Δ names self →
      ReadsVal (Rd.ofEngine names self) p (.lam d σ body) →
      ReadsVal (Rd.ofEngine names self) q Q → ReadsVal (Rd.ofEngine names self) x a →
      (CVal.lam d σ body).Below Δ.depth → Q.Below Δ.depth → a.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ q → G.UsableVal Δ x →
      EnginePost W names G Δ self out (fun Δ' G' _ r => r = true →
        AtOrigin G' ((G.pairOrigin p q).join (G.handles.val x)) Δ' fun Δ'' =>
          ∃ B C TL TC ps sc, Derives W Δ'' (.apply (.lam d σ body) a B) ∧
            Derives W Δ'' (.apply Q a C) ∧
            InferD W (Δ''.rescope ps sc) .full (σ.push a) body TL ∧
            VTypeD W (Δ''.rescope ps sc) .full C TC ∧
            (ConvD W Δ'' TL TC ∨ ConvD W Δ'' TC TL) ∧ (ConvD W Δ'' B C ∨ ConvD W Δ'' C B)))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.proof_irrelevant.admissible
      (fun f => ∀ self v w out, f self v w = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a →
      ReadsVal (Rd.ofEngine names self) w b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ v → G.UsableVal Δ w →
      EnginePost W names G Δ self out (fun Δ' G' _ r =>
        r = some true → AtOrigin G' (G.pairOrigin v w) Δ' fun Δ'' => ConvD W Δ'' a b))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.is_prop_type.admissible (PropContract W names)
      (by unfold PropContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolFailure.call_once.admissible
      (fun f => PropContract W names (fun self v => f v self))
      (by unfold PropContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.is_prop_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once.admissible
      (fun f => ∀ self p a out, f p (self, a) = ok out →
        ∀ G Δ cp ca, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p cp →
          ReadsVal (Rd.ofEngine names self) a ca → cp.Below Δ.depth → ca.Below Δ.depth →
          G.UsableVal Δ p → G.UsableVal Δ a →
          EnginePost W names G Δ self out (fun Δ' G' _ b =>
            AtOrigin G' (G.pairOrigin p a) Δ' fun Δ'' =>
              ∃ B, InstD W Δ'' cp ca B ∧ Derives W Δ'' (.isProp B b)))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.static_proof.admissible
      (fun f => ∀ self v out, f self v = ok out →
        ∀ G Δ, Inv W G Δ names self →
          EnginePost W names G Δ self (.Ok out.1, out.2) (fun _ _ _ _ => True))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.signature.admissible
      (fun f => ∀ self n out, f self n = ok out →
        ∀ G Δ, Inv W G Δ names self →
          EnginePost W names G Δ self (.Ok out.1, out.2) (fun _ G' _ sig =>
            ∀ i, i < 64 →
              (sig.argument_props.val.testBit i = true →
                Evidence W G'.locals .independent (.sigArg n i)) ∧
              (sig.absent.val.testBit i = true → AbsentArg W n i)))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.declared_signature.admissible
      (fun f => ∀ self n out, f self n = ok out →
    ∀ G Δ, Inv W G Δ names self →
      EnginePost W names G Δ self out (fun _ G' _ sig =>
        ∀ i, i < 64 → sig.argument_props.val.testBit i = true →
          Evidence W G'.locals .independent (.sigArg n i)))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.telescope_signature.admissible
      (fun f => ∀ self t k out, f self t k = ok out →
    ∀ G Δ T, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) t T →
      T.Below Δ.depth → G.UsableVal Δ t →
      EnginePost W names G Δ self out (fun _ G' _ sig =>
        ∀ i, i < 64 → sig.argument_props.val.testBit i = true →
          Evidence W G'.locals (G.handles.val t) (.teleArg T k.val i)))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFailure.call_once.admissible
      (fun f =>
  ∀ p k self x out,
    f (p, k) (self, x) = ok out →
    ∀ G Δ P a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p P →
      ReadsVal (Rd.ofEngine names self) x a → P.Below Δ.depth → a.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ x →
      EnginePost W names G Δ self out (fun _ G' _ sig =>
        ∀ i, i < 64 → sig.argument_props.val.testBit i = true →
          ∀ Δ'', Δ''.Current G'.locals → (G.pairOrigin p x).Allows Δ'' →
            ∃ B, InstD W Δ'' P a B ∧ Derives W Δ'' (.teleArg B (k.val + 1) i)))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.conv_delta.admissible (ConvStepContract W names)
      (by unfold ConvStepContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.conv_spines.admissible (SpineContract W names)
      (by unfold SpineContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.conv_spines_loop1.admissible
      (fun f =>
        ∀ iter self x y sx sy ignored pairs sx1 sy1 slice env nodes metadata env1 out,
          f iter self x y sx sy ignored pairs sx1 sy1 slice env nodes metadata env1 = ok out →
          ∀ G Δ codes key o, Inv W G Δ names self → key Δ.depth → o.Allows Δ →
            ElimPairsIn (Rd.ofEngine names self) G key o
              (iter.iter.slice.val.drop iter.iter.i).reverse codes →
            EnginePost W names G Δ self
              (match out with | .inl en => (.Ok true, en) | .inr p => p)
              (fun Δ' G' _ result => result = true → AtOrigin G' o Δ' fun Δ'' => ElimPairsD W Δ'' codes))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.probe_spines.admissible (SpineContract W names)
      (by unfold SpineContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.probe_spines_loop1.admissible
      (fun f =>
        ∀ iter self x y sx sy ignored pairs sx1 sy1 decided slice env nodes metadata env1 out,
          f iter self x y sx sy ignored pairs sx1 sy1 decided slice env nodes metadata env1 = ok out →
          ∀ G Δ codes key o, Inv W G Δ names self → key Δ.depth → o.Allows Δ →
            ElimPairsIn (Rd.ofEngine names self) G key o
              (iter.iter.slice.val.drop iter.iter.i).reverse codes →
            EnginePost W names G Δ self
              (match out with | .inl p => (.Ok p.1, p.2) | .inr p => p)
              (fun Δ' G' _ result => result = true → decided = true ∧
                AtOrigin G' o Δ' fun Δ'' => ElimPairsD W Δ'' codes))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.congruent.admissible (CongruentContract W names)
      (by unfold CongruentContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.congruent_step.admissible (CongruentContract W names)
      (by unfold CongruentContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.congruent_step_loop.admissible
      (fun f =>
  ∀ self x y budget h sx h1 sy sx1 sy1 sx2 sy2 e1 s s1 e2 out,
    f self x y budget h sx h1 sy sx1 sy1 sx2 sy2 e1 s s1 e2 = ok out →
    ∀ G Δ xs ys o, Inv W G Δ names self → Reads (Rd.ofEngine names self) .spine sx2 xs →
      Reads (Rd.ofEngine names self) .spine sy2 ys → xs.length = ys.length →
      CElim.BelowAll Δ.depth xs → CElim.BelowAll Δ.depth ys →
      UsableBy o (G.handles.spine sx2) → UsableBy o (G.handles.spine sy2) → o.Allows Δ →
      EnginePost W names G Δ self
        (match out with | .inl t => (t.1, t.2.1) | .inr p => (.Ok true, p.1))
        (fun Δ' G' _ result => result = true → AtOrigin G' o Δ' fun Δ'' => Derives W Δ'' (.congElims xs ys)))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.conv_pis.admissible
      (fun f =>
  ∀ self x y out, f self x y = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x a →
      ReadsVal (Rd.ofEngine names self) y b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ x → G.UsableVal Δ y → IsPi a → IsPi b →
      EnginePost W names G Δ self out (fun Δ' G' _ r =>
        r = true → AtOrigin G' (G.pairOrigin x y) Δ' fun Δ'' => ConvD W Δ'' a b))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once.admissible
      (fun f =>
  ∀ p q self x out,
    f
      (p, q) (self, x) = ok out →
    ∀ G Δ P Q a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p P →
      ReadsVal (Rd.ofEngine names self) q Q → ReadsVal (Rd.ofEngine names self) x a →
      P.Below Δ.depth → Q.Below Δ.depth → a.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ q → G.UsableVal Δ x →
      EnginePost W names G Δ self out (fun Δ' G' _ r => r = true →
        AtOrigin G' ((G.pairOrigin p q).join (G.handles.val x)) Δ' fun Δ'' =>
          ∃ B C, InstD W Δ'' P a B ∧ InstD W Δ'' Q a C ∧ (ConvD W Δ'' B C ∨ ConvD W Δ'' C B)))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once.admissible
      (fun f => ∀ self p a out, f p (self, a) = ok out →
        ∀ G Δ cp ca, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p cp →
          ReadsVal (Rd.ofEngine names self) a ca → cp.Below Δ.depth → ca.Below Δ.depth →
          G.UsableVal Δ p → G.UsableVal Δ a →
          EnginePost W names G Δ self out (fun Δ' G' R l =>
            ∃ u, R.LvlReads l u ∧ AtOrigin G' (G.pairOrigin p a) Δ' fun Δ'' =>
              ∃ B, InstD W Δ'' cp ca B ∧ ∃ T, VTypeD W Δ'' .full B T ∧ WhnfD W Δ'' T (.sort u)))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Failure.call_once.admissible
      (fun f => InferLevelContractBT W names true (fun self env body a => f (env, body) (self, a)))
      (by unfold InferLevelContractBT; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.checked_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once.admissible
      (fun f => ∀ self env body a out, f (env, body) (self, a) = ok out →
        ∀ G Δ σ ca, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
          ReadsVal (Rd.ofEngine names self) a ca → σ.Below Δ.depth → ca.Below Δ.depth →
          G.UsableEnv Δ env → G.UsableVal Δ a → TermScoped W Δ.termLocals.length body →
          EnginePost W names G Δ self out (fun Δ' G' =>
            ValOut (fun k => σ.Below k ∧ ca.Below k)
              (((G.handles.env env).join (G.handles.val a)).join (termOrigin W Δ body))
              (fun Δ'' τ => InferD W Δ'' .full (σ.push ca) body τ) Δ' G'))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.apply_many.admissible
      (fun fn => ∀ (self : nbe.Engine) f (args : Slice nbe.V) out,
    fn self f args = ok out →
    ∀ G Δ a xs o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) f a →
      List.Forall₂ (ReadsVal (Rd.ofEngine names self)) args.val xs →
      a.Below Δ.depth → (∀ a ∈ xs, a.Below Δ.depth) → o.Allows Δ →
      (G.handles.val f).Refines o → (∀ v ∈ args.val, (G.handles.val v).Refines o) →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut (fun k => a.Below k ∧ ∀ a ∈ xs, a.Below k) o
          (fun Δ'' r => Derives W Δ'' (.applyElims a (appElims xs) r)) Δ' G'))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.apply_many_loop.admissible
      (fun fn => ∀ (args : Slice nbe.V) (self : nbe.Engine) f i out,
    fn args self f i = ok out →
    ∀ G Δ a xs o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) f a →
      List.Forall₂ (ReadsVal (Rd.ofEngine names self)) args.val xs →
      a.Below Δ.depth → (∀ a ∈ xs, a.Below Δ.depth) → o.Allows Δ →
      (G.handles.val f).Refines o → (∀ v ∈ args.val, (G.handles.val v).Refines o) →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut (fun k => a.Below k ∧ ∀ a ∈ xs, a.Below k) o
          (fun Δ'' r => Derives W Δ'' (.applyElims a (appElims (xs.drop i.val)) r)) Δ' G'))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.same_family_instance.admissible (SameFamilyContract W names)
      (by unfold SameFamilyContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.same_family_instance_loop.admissible (SameFamilyLoopContract W names)
      (by unfold SameFamilyLoopContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.major_premise.admissible (MajorContract W names)
      (by unfold MajorContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.major_premise_loop.admissible (MajorLoopContract W names)
      (by unfold MajorLoopContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.iota.admissible (ConstStepContract W names (fun cls => cls = .Recursor))
      (by unfold ConstStepContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.structure_eta.admissible (StructureEtaContract W names)
      (by unfold StructureEtaContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.structure_eta_loop.admissible (StructureEtaLoopContract W names)
      (by unfold StructureEtaLoopContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.proof_only_structure.admissible (ProofOnlyContract W names)
      (by unfold ProofOnlyContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.proof_only_structure_loop.admissible (ProofOnlyLoopContract W names)
      (by unfold ProofOnlyLoopContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.fields_are_proofs.admissible
      (BoolValContract W names (fun d T => Derives W d (.fieldsProofs T)))
      (by unfold BoolValContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once.admissible (FieldsClosureContract W names)
      (by unfold FieldsClosureContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.k_constructor.admissible (fun f => ∀ induct params,
      OptionalValContract W names (fun d m c => Derives W d (.kCtor induct params.val m c))
        (fun en v => f en induct params v))
      (by unfold OptionalValContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.unfold.admissible (UnfoldContract W names)
      (by unfold UnfoldContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.definition.admissible (DefinitionContract W names)
      (by unfold DefinitionContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.native_arithmetic.admissible (NativeArithmeticContract W names)
      (by unfold NativeArithmeticContract ConstStepContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.as_nat.admissible (AsNatContract W names)
      (by unfold AsNatContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.as_nat_loop.admissible (AsNatLoopContract W names)
      (by unfold AsNatLoopContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.projection_type_loop0_loop0.admissible (ProjectionFieldsContractBT W names)
      (by unfold ProjectionFieldsContractBT; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Failure.call_once.admissible
      (fun f => ∀ check, InferLevelContractBT W names check
        (fun self env body a => f (env, check, body) (self, a)))
      (by unfold InferLevelContractBT; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once.admissible
      (fun f => ∀ self env body a out, f (env, body) (self, a) = ok out →
        ∀ G Δ σ ca, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
          ReadsVal (Rd.ofEngine names self) a ca → σ.Below Δ.depth → ca.Below Δ.depth →
          G.UsableEnv Δ env → G.UsableVal Δ a → TermScoped W Δ.termLocals.length body →
          EnginePost W names G Δ self out (fun Δ' G' =>
            ValOut (fun k => σ.Below k ∧ ca.Below k)
              (((G.handles.env env).join (G.handles.val a)).join (termOrigin W Δ body))
              (fun Δ'' τ => InferD W Δ'' .full (σ.push ca) body τ) Δ' G'))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.infer_compound_loop.admissible (InferLoopContractBT W names)
      (by unfold InferLoopContractBT; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.check_argument.admissible (CheckArgumentContractBT W names)
      (by unfold CheckArgumentContractBT; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.eval_let.admissible
      (fun fn => ∀ (self : nbe.Engine) env value body out,
    fn self env value body = ok out →
    ∀ G Δ σ e ty, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      σ.Below Δ.depth → G.UsableEnv Δ env → TermScoped W Δ.termLocals.length e →
      W.node e = some (.Let ty value body) →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → TermScoped W n e → σ.LocalPrefix W n →
      PrefixPost W names n self out)
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.eval_let_loop.admissible
      (fun fn => ∀ (value : Std.U32) (self : nbe.Engine) env body out,
    fn value self env body = ok out →
    ∀ G Δ σ e ty, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      σ.Below Δ.depth → G.UsableEnv Δ env → TermScoped W Δ.termLocals.length e →
      W.node e = some (.Let ty value body) →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → TermScoped W n e → σ.LocalPrefix W n →
      PrefixPost W names n self out)
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.eval_app_loop.admissible
      (fun fn => ∀ (self : nbe.Engine) env e head (args : Slice U32) f i out,
    fn self env e head args f i = ok out →
    ∀ G Δ σ a, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      ReadsVal (Rd.ofEngine names self) f a → σ.Below Δ.depth → a.Below Δ.depth →
      G.UsableEnv Δ env → G.UsableVal Δ f → i.val ≤ args.val.length →
      (∀ e ∈ args.val, TermScoped W Δ.termLocals.length e) →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → σ.LocalPrefix W n → a.LocalPrefix W n → (∀ e ∈ args.val, TermScoped W n e) →
      PrefixPost W names n self (appLoopResult out))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.eval_lam_args.admissible
      (fun fn => ∀ (self : nbe.Engine) env (args : Slice U32) i lenv body out,
    fn self env args i lenv body = ok out →
    ∀ G Δ σ τ, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      EnvRep (Rd.ofEngine names self) lenv τ → σ.Below Δ.depth → τ.Below Δ.depth →
      G.UsableEnv Δ env → G.UsableEnv Δ lenv → i.val ≤ args.val.length →
      TermScoped W Δ.termLocals.length body → (∀ e ∈ args.val, TermScoped W Δ.termLocals.length e) →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → σ.LocalPrefix W n → τ.LocalPrefix W n → TermScoped W n body → (∀ e ∈ args.val, TermScoped W n e) →
      PrefixLamPost W names n self out)
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.eval_lam_args_loop.admissible
      (fun fn => ∀ (args : Slice U32) (self : nbe.Engine) env i lenv body out,
    fn args self env i lenv body = ok out →
    ∀ G Δ σ τ, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      EnvRep (Rd.ofEngine names self) lenv τ → σ.Below Δ.depth → τ.Below Δ.depth →
      G.UsableEnv Δ env → G.UsableEnv Δ lenv → i.val ≤ args.val.length →
      TermScoped W Δ.termLocals.length body → (∀ e ∈ args.val, TermScoped W Δ.termLocals.length e) →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → σ.LocalPrefix W n → τ.LocalPrefix W n → TermScoped W n body → (∀ e ∈ args.val, TermScoped W n e) →
      PrefixLamPost W names n self out)
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.apply_many.admissible
      (fun fn => ∀ (self : nbe.Engine) f (args : Slice nbe.V) out,
    fn self f args = ok out →
    ∀ G Δ a xs o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) f a →
      List.Forall₂ (ReadsVal (Rd.ofEngine names self)) args.val xs →
      a.Below Δ.depth → (∀ a ∈ xs, a.Below Δ.depth) → o.Allows Δ →
      (G.handles.val f).Refines o → (∀ v ∈ args.val, (G.handles.val v).Refines o) →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n → (∀ a ∈ xs, a.LocalPrefix W n) →
      PrefixPost W names n self out)
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.apply_many_loop.admissible
      (fun fn => ∀ (args : Slice nbe.V) (self : nbe.Engine) f i out,
    fn args self f i = ok out →
    ∀ G Δ a xs o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) f a →
      List.Forall₂ (ReadsVal (Rd.ofEngine names self)) args.val xs →
      a.Below Δ.depth → (∀ a ∈ xs, a.Below Δ.depth) → o.Allows Δ →
      (G.handles.val f).Refines o → (∀ v ∈ args.val, (G.handles.val v).Refines o) →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n → (∀ a ∈ xs, a.LocalPrefix W n) →
      PrefixPost W names n self out)
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.apply_elims.admissible
      (fun fn => ∀ (self : nbe.Engine) f (elims : Slice nbe.Elim) out,
    fn self f elims = ok out →
    ∀ G Δ a es o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) f a →
      List.Forall₂ ((Reads (Rd.ofEngine names self) .elim)) elims.val es →
      a.Below Δ.depth → CElim.BelowAll Δ.depth es → o.Allows Δ →
      (G.handles.val f).Refines o →
      (∀ v, nbe.Elim.App v ∈ elims.val → (G.handles.val v).Refines o) →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n → CElim.LocalPrefixAll W n es →
      PrefixPost W names n self out)
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.apply_elims_loop.admissible
      (fun fn => ∀ (iter : core.slice.iter.Iter nbe.Elim) (self : nbe.Engine) f
      (args : smallvec.SmallVec (Array nbe.V 8#usize) nbe.V) out,
    fn iter self f args = ok out →
    ∀ G Δ a xs es o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) f a →
      List.Forall₂ (ReadsVal (Rd.ofEngine names self)) args.data.val xs →
      List.Forall₂ ((Reads (Rd.ofEngine names self) .elim)) (iter.slice.val.drop iter.i) es →
      a.Below Δ.depth → (∀ a ∈ xs, a.Below Δ.depth) → CElim.BelowAll Δ.depth es → o.Allows Δ →
      (G.handles.val f).Refines o → (∀ v ∈ args.data.val, (G.handles.val v).Refines o) →
      (∀ v, nbe.Elim.App v ∈ iter.slice.val.drop iter.i → (G.handles.val v).Refines o) →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n → (∀ a ∈ xs, a.LocalPrefix W n) → CElim.LocalPrefixAll W n es →
      PrefixPost W names n self out)
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.string_list_loop.admissible
      (fun fn => ∀ (iter : core.iter.adapters.rev.Rev core.str.iter.Chars) (self : nbe.Engine)
  (s : nbe.V) (check1 : Bool) (e : Std.U32) (text : alloc.sync.Arc String)
  (char_ : Std.U32) (nil : Std.U32) (cons : Std.U32) (of_nat : Std.U32)
  (char_ty : nbe.V) (nil1 : nbe.V) (cons1 : nbe.V) (of_nat1 : nbe.V)
  (list : nbe.V) (cons2 : nbe.V) (s1 : Str) (s2 : String)
  (a : Array Std.U32 0#usize) (a1 : Array Std.U32 1#usize)
  (a2 : Array Std.U32 1#usize) (a3 : Array Std.U32 0#usize)
  (e1 : env.Environment) (s3 : Slice expr_ast.Node)
  (s4 : Slice scope_backend.Meta) (e2 : env.Environment)
  (s5 : Slice expr_ast.Node) (s6 : Slice scope_backend.Meta)
  (e3 : env.Environment) (s7 : Slice expr_ast.Node)
  (s8 : Slice scope_backend.Meta) (e4 : env.Environment)
  (s9 : Slice expr_ast.Node) (s10 : Slice scope_backend.Meta)
  (e5 : env.Environment) (s11 : Slice expr_ast.Node)
  (s12 : Slice scope_backend.Meta) (e6 : env.Environment)
  (s13 : Slice expr_ast.Node) (s14 : Slice scope_backend.Meta)
  (e7 : env.Environment) out,
    fn iter self s check1 e text char_ nil cons of_nat
      char_ty nil1 cons1 of_nat1 list cons2 s1 s2 a a1 a2 a3 e1 s3 s4 e2 s5 s6 e3 s7 s8
      e4 s9 s10 e5 s11 s12 e6 s13 s14 e7 = ok out →
    ∀ G Δ o chars suffix, Inv W G Δ names self → o.Allows Δ → RevCharsRead iter chars →
      StringBuildState W check1 G Δ (Rd.ofEngine names self) o char_ty cons1 of_nat1 list cons2 suffix →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → (∀ v ∈ [char_ty, cons1, of_nat1, list, cons2], PrefixValReads W n (Rd.ofEngine names self) v) →
      PrefixPost W names n self (stringLoopResult out))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.apply.admissible
      (fun fn => Val2FootprintContract W names fn)
      (by unfold Val2FootprintContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.project.admissible
      (fun fn => ProjectFootprintContract W names fn)
      (by unfold ProjectFootprintContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.string_constructor.admissible
      (fun fn => ValFootprintContract W names fn)
      (by unfold ValFootprintContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.string_list.admissible
      (fun fn => ∀ check, ValFootprintContract W names (fun self s => fn self s check))
      (by unfold ValFootprintContract; intro chain hchain; apply admissible_pi; intro check; admissible_ok_imp)
  exact Proof.Core.lam_domain.admissible (ValFootprintContract W names)
      (by unfold ValFootprintContract; admissible_ok_imp)


/-! ## The contracts of `CoreSpec` -/

namespace CoreSpec

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {W : World} {names : verified_arena.Arena env.NameKey} {fs : Proof.Core.Functions}

theorem under01Boolcongruent_stepclosure (h : CoreSpec W names fs) :
    Contract.under01Boolcongruent_stepclosure W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem congruent_step_closure_call_once (h : CoreSpec W names fs) :
    Contract.congruent_step_closure_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem instantiate (h : CoreSpec W names fs) : Contract.instantiate W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem infer (h : CoreSpec W names fs) : Contract.infer W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem infer_closure_call_once (h : CoreSpec W names fs) :
    Contract.infer_closure_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem infer_compound (h : CoreSpec W names fs) : Contract.infer_compound W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem projection_type (h : CoreSpec W names fs) : Contract.projection_type W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem projection_type_loop0 (h : CoreSpec W names fs) :
    Contract.projection_type_loop0 W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem pi_apply (h : CoreSpec W names fs) : Contract.pi_apply W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem ty_pi (h : CoreSpec W names fs) : Contract.ty_pi W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem whnf (h : CoreSpec W names fs) : Contract.whnf W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem whnf_loop (h : CoreSpec W names fs) : Contract.whnf_loop W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem step (h : CoreSpec W names fs) : Contract.step W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem step_closure_call_once (h : CoreSpec W names fs) :
    Contract.step_closure_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem quot (h : CoreSpec W names fs) : Contract.quot W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem apply_elims (h : CoreSpec W names fs) : Contract.apply_elims W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem apply_elims_loop (h : CoreSpec W names fs) : Contract.apply_elims_loop W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem project (h : CoreSpec W names fs) : Contract.project W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem string_constructor (h : CoreSpec W names fs) : Contract.string_constructor W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem apply (h : CoreSpec W names fs) : Contract.apply W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem eval_contract (h : CoreSpec W names fs) : Contract.eval W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

theorem eval (h : CoreSpec W names fs) :
    EvalSemantics W names (Proof.Core.eval fs) :=
  h.eval_contract.1

theorem eval_footprint (h : CoreSpec W names fs) :
    EvalFootprintContract W names (Proof.Core.eval fs) :=
  h.eval_contract.2
theorem eval_leaf_contract (h : CoreSpec W names fs) : Contract.eval_leaf W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

theorem eval_leaf (h : CoreSpec W names fs) :
    EvalSemantics W names (Proof.Core.eval_leaf fs) :=
  h.eval_leaf_contract.1

theorem eval_leaf_footprint (h : CoreSpec W names fs) :
    EvalFootprintContract W names (Proof.Core.eval_leaf fs) :=
  h.eval_leaf_contract.2
theorem local_contract (h : CoreSpec W names fs) : Contract.«local» W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

theorem «local» (h : CoreSpec W names fs) : LocalSemantics W names (Proof.Core.«local» fs) :=
  h.local_contract.1

theorem local_footprint (h : CoreSpec W names fs) :
    LocalFootprintContract W names (Proof.Core.«local» fs) := h.local_contract.2

theorem eval_memo_contract (h : CoreSpec W names fs) : Contract.eval_memo W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

theorem eval_memo (h : CoreSpec W names fs) :
    EvalSemantics W names (Proof.Core.eval_memo fs) :=
  h.eval_memo_contract.1

theorem eval_memo_footprint (h : CoreSpec W names fs) :
    EvalFootprintContract W names (Proof.Core.eval_memo fs) :=
  h.eval_memo_contract.2
theorem eval_memo_closure_1_call_once_contract (h : CoreSpec W names fs) :
    Contract.eval_memo_closure_1_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

theorem eval_memo_closure_1_call_once (h : CoreSpec W names fs) :
    EvalSemantics W names (fun self env e => Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs (env, e) self) :=
  h.eval_memo_closure_1_call_once_contract.1

theorem eval_memo_closure_1_call_once_footprint (h : CoreSpec W names fs) :
    EvalFootprintContract W names (fun self env e => Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs (env, e) self) :=
  h.eval_memo_closure_1_call_once_contract.2
theorem eval_compound_contract (h : CoreSpec W names fs) : Contract.eval_compound W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

theorem eval_compound (h : CoreSpec W names fs) :
    EvalSemantics W names (Proof.Core.eval_compound fs) :=
  h.eval_compound_contract.1

theorem eval_compound_footprint (h : CoreSpec W names fs) :
    EvalFootprintContract W names (Proof.Core.eval_compound fs) :=
  h.eval_compound_contract.2
theorem eval_let (h : CoreSpec W names fs) : Contract.eval_let W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem eval_let_loop (h : CoreSpec W names fs) : Contract.eval_let_loop W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem eval_app_contract (h : CoreSpec W names fs) : Contract.eval_app W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

theorem eval_app (h : CoreSpec W names fs) :
    EvalSemantics W names (Proof.Core.eval_app fs) :=
  h.eval_app_contract.1

theorem eval_app_footprint (h : CoreSpec W names fs) :
    EvalFootprintContract W names (Proof.Core.eval_app fs) :=
  h.eval_app_contract.2
theorem eval_app_loop (h : CoreSpec W names fs) : Contract.eval_app_loop W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem eval_lam_args (h : CoreSpec W names fs) : Contract.eval_lam_args W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem eval_lam_args_loop (h : CoreSpec W names fs) : Contract.eval_lam_args_loop W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem eval_memo_closure_call_once_contract (h : CoreSpec W names fs) :
    Contract.eval_memo_closure_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

theorem eval_memo_closure_call_once (h : CoreSpec W names fs) :
    EvalSemantics W names (fun self env e => Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs (env, e) self) :=
  h.eval_memo_closure_call_once_contract.1

theorem eval_memo_closure_call_once_footprint (h : CoreSpec W names fs) :
    EvalFootprintContract W names (fun self env e => Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs (env, e) self) :=
  h.eval_memo_closure_call_once_contract.2
theorem string_list_independent (h : CoreSpec W names fs) : Contract.string_list W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
/-- Origin-independent string construction supplies evidence at every usable input origin. -/
theorem string_list (h : CoreSpec W names fs) :
    ∀ check, ValContract W names (StringListRel W check) (fun self s => Proof.Core.string_list fs self s check) := by
  intro check self v out call G Δ a hi read bound usable
  obtain ⟨G', Δ', hg, hf, hinv, hx, hq⟩ :=
    h.string_list_independent check self v out call G Δ a hi read bound usable
  refine ⟨G', Δ', hg, hf, hinv, hx, fun v hv => ?_⟩
  obtain ⟨b, hb, hsc, hu, hd⟩ := hq v hv
  exact ⟨b, hb, hsc, hu.trans (LocalOrigin.Refines.independent _),
    hd.restrict (LocalOrigin.Refines.independent _)⟩

theorem string_list_loop (h : CoreSpec W names fs) : Contract.string_list_loop W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem checked_type (h : CoreSpec W names fs) : Contract.checked_type W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem checked_type_closure_call_once (h : CoreSpec W names fs) :
    Contract.checked_type_closure_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem string_type (h : CoreSpec W names fs) : Contract.string_type W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem conv_types (h : CoreSpec W names fs) : Contract.conv_types W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem conv (h : CoreSpec W names fs) : Contract.conv W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem conv_loop0 (h : CoreSpec W names fs) : Contract.conv_loop0 W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem conv_closure_call_once (h : CoreSpec W names fs) :
    Contract.conv_closure_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem conv_step (h : CoreSpec W names fs) : Contract.conv_step W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem conv_cold (h : CoreSpec W names fs) : Contract.conv_cold W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem conv_unit (h : CoreSpec W names fs) : Contract.conv_unit W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem value_type (h : CoreSpec W names fs) : Contract.value_type W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem type_level (h : CoreSpec W names fs) : Contract.type_level W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem type_level_closure_call_once (h : CoreSpec W names fs) :
    Contract.type_level_closure_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem type_level_closure_closure_call_once (h : CoreSpec W names fs) :
    Contract.type_level_closure_closure_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem lam_domain (h : CoreSpec W names fs) : Contract.lam_domain W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem sort_level_contract (h : CoreSpec W names fs) : Contract.sort_level W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem sort_level (h : CoreSpec W names fs) : Contract.sort_level_semantics W names fs :=
  h.sort_level_contract.1
theorem sort_level_footprint (h : CoreSpec W names fs) :
    ScalarFootprintContract W names (Proof.Core.sort_level fs) := h.sort_level_contract.2

theorem value_type_closure_call_once (h : CoreSpec W names fs) :
    Contract.value_type_closure_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem spine_type (h : CoreSpec W names fs) : Contract.spine_type W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem spine_type_loop (h : CoreSpec W names fs) : Contract.spine_type_loop W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem pi_domain_contract (h : CoreSpec W names fs) : Contract.pi_domain W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem pi_domain (h : CoreSpec W names fs) : Contract.pi_domain_semantics W names fs :=
  h.pi_domain_contract.1
theorem pi_domain_footprint (h : CoreSpec W names fs) :
    PiDomainFootprintContract W names (Proof.Core.pi_domain fs) := h.pi_domain_contract.2

theorem ty_value_contract (h : CoreSpec W names fs) : Contract.ty_value W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem ty_value (h : CoreSpec W names fs) : Contract.ty_value_semantics W names fs :=
  h.ty_value_contract.1
theorem ty_value_footprint (h : CoreSpec W names fs) :
    TyValueFootprintContract W names (Proof.Core.ty_value fs) := h.ty_value_contract.2

theorem head_type_contract (h : CoreSpec W names fs) : Contract.head_type W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem head_type (h : CoreSpec W names fs) : Contract.head_type_semantics W names fs :=
  h.head_type_contract.1
theorem head_type_footprint (h : CoreSpec W names fs) :
    HeadTypeFootprintContract W names (Proof.Core.head_type fs) := h.head_type_contract.2

theorem const_type_contract (h : CoreSpec W names fs) : Contract.const_type W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem const_type (h : CoreSpec W names fs) : Contract.const_type_semantics W names fs :=
  h.const_type_contract.1
theorem const_type_footprint (h : CoreSpec W names fs) :
    ConstTypeFootprintContract W names (Proof.Core.const_type fs) := h.const_type_contract.2

theorem checked_head_type_contract (h : CoreSpec W names fs) : Contract.checked_head_type W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem checked_head_type (h : CoreSpec W names fs) : Contract.checked_head_type_semantics W names fs :=
  h.checked_head_type_contract.1
theorem checked_head_type_footprint (h : CoreSpec W names fs) :
    HeadTypeFootprintContract W names (Proof.Core.checked_head_type fs) := h.checked_head_type_contract.2

theorem conv_structure_eta (h : CoreSpec W names fs) : Contract.conv_structure_eta W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem conv_structure_eta_loop (h : CoreSpec W names fs) :
    Contract.conv_structure_eta_loop W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem conv_lambdas (h : CoreSpec W names fs) : Contract.conv_lambdas W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem conv_lambdas_closure_call_once (h : CoreSpec W names fs) :
    Contract.conv_lambdas_closure_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem body_type (h : CoreSpec W names fs) : Contract.body_type W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem conv_eta (h : CoreSpec W names fs) : Contract.conv_eta W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem conv_eta_closure_call_once (h : CoreSpec W names fs) :
    Contract.conv_eta_closure_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem proof_irrelevant (h : CoreSpec W names fs) : Contract.proof_irrelevant W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem is_prop_type (h : CoreSpec W names fs) : Contract.is_prop_type W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem is_prop_type_closure_call_once (h : CoreSpec W names fs) :
    Contract.is_prop_type_closure_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem is_prop_type_closure_closure_call_once (h : CoreSpec W names fs) :
    Contract.is_prop_type_closure_closure_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem static_proof (h : CoreSpec W names fs) : Contract.static_proof W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem signature (h : CoreSpec W names fs) : Contract.signature W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem declared_signature (h : CoreSpec W names fs) : Contract.declared_signature W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem telescope_signature (h : CoreSpec W names fs) :
    Contract.telescope_signature W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem telescope_signature_closure_call_once (h : CoreSpec W names fs) :
    Contract.telescope_signature_closure_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem conv_delta (h : CoreSpec W names fs) : Contract.conv_delta W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem conv_spines (h : CoreSpec W names fs) : Contract.conv_spines W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem conv_spines_loop1 (h : CoreSpec W names fs) : Contract.conv_spines_loop1 W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem probe_spines (h : CoreSpec W names fs) : Contract.probe_spines W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem probe_spines_loop1 (h : CoreSpec W names fs) : Contract.probe_spines_loop1 W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem congruent (h : CoreSpec W names fs) : Contract.congruent W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem congruent_step (h : CoreSpec W names fs) : Contract.congruent_step W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem congruent_step_loop (h : CoreSpec W names fs) :
    Contract.congruent_step_loop W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem conv_pis (h : CoreSpec W names fs) : Contract.conv_pis W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem conv_pis_closure_call_once (h : CoreSpec W names fs) :
    Contract.conv_pis_closure_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem checked_type_closure_closure_2_call_once (h : CoreSpec W names fs) :
    Contract.checked_type_closure_closure_2_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem checked_type_closure_closure_1_call_once (h : CoreSpec W names fs) :
    Contract.checked_type_closure_closure_1_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem checked_type_closure_closure_call_once (h : CoreSpec W names fs) :
    Contract.checked_type_closure_closure_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem apply_many (h : CoreSpec W names fs) : Contract.apply_many W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem apply_many_loop (h : CoreSpec W names fs) : Contract.apply_many_loop W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem same_family_instance (h : CoreSpec W names fs) :
    Contract.same_family_instance W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem same_family_instance_loop (h : CoreSpec W names fs) :
    Contract.same_family_instance_loop W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem major_premise (h : CoreSpec W names fs) : Contract.major_premise W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem major_premise_loop (h : CoreSpec W names fs) : Contract.major_premise_loop W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem iota (h : CoreSpec W names fs) : Contract.iota W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem structure_eta (h : CoreSpec W names fs) : Contract.structure_eta W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem structure_eta_loop (h : CoreSpec W names fs) : Contract.structure_eta_loop W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem proof_only_structure (h : CoreSpec W names fs) :
    Contract.proof_only_structure W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem proof_only_structure_loop (h : CoreSpec W names fs) :
    Contract.proof_only_structure_loop W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem fields_are_proofs (h : CoreSpec W names fs) : Contract.fields_are_proofs W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem fields_are_proofs_closure_call_once (h : CoreSpec W names fs) :
    Contract.fields_are_proofs_closure_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem k_constructor (h : CoreSpec W names fs) : Contract.k_constructor W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem unfold (h : CoreSpec W names fs) : Contract.unfold W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem definition (h : CoreSpec W names fs) : Contract.definition W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem native_arithmetic (h : CoreSpec W names fs) : Contract.native_arithmetic W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem as_nat (h : CoreSpec W names fs) : Contract.as_nat W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem as_nat_loop (h : CoreSpec W names fs) : Contract.as_nat_loop W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem projection_type_loop0_loop0 (h : CoreSpec W names fs) :
    Contract.projection_type_loop0_loop0 W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem infer_compound_closure_1_call_once (h : CoreSpec W names fs) :
    Contract.infer_compound_closure_1_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem infer_compound_closure_call_once (h : CoreSpec W names fs) :
    Contract.infer_compound_closure_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem infer_compound_loop (h : CoreSpec W names fs) :
    Contract.infer_compound_loop W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem check_argument (h : CoreSpec W names fs) : Contract.check_argument W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

theorem eval_let_footprint (h : CoreSpec W names fs) :
    Contract.eval_let_footprint W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

theorem eval_let_loop_footprint (h : CoreSpec W names fs) :
    Contract.eval_let_loop_footprint W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

theorem eval_app_loop_footprint (h : CoreSpec W names fs) :
    Contract.eval_app_loop_footprint W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

theorem eval_lam_args_footprint (h : CoreSpec W names fs) :
    Contract.eval_lam_args_footprint W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

theorem eval_lam_args_loop_footprint (h : CoreSpec W names fs) :
    Contract.eval_lam_args_loop_footprint W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

theorem apply_many_footprint (h : CoreSpec W names fs) :
    Contract.apply_many_footprint W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

theorem apply_many_loop_footprint (h : CoreSpec W names fs) :
    Contract.apply_many_loop_footprint W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

theorem apply_elims_footprint (h : CoreSpec W names fs) :
    Contract.apply_elims_footprint W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

theorem apply_elims_loop_footprint (h : CoreSpec W names fs) :
    Contract.apply_elims_loop_footprint W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

theorem string_list_loop_footprint (h : CoreSpec W names fs) :
    Contract.string_list_loop_footprint W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

theorem apply_footprint (h : CoreSpec W names fs) :
    Contract.apply_footprint W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

theorem project_footprint (h : CoreSpec W names fs) :
    Contract.project_footprint W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

theorem string_constructor_footprint (h : CoreSpec W names fs) :
    Contract.string_constructor_footprint W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

theorem string_list_footprint (h : CoreSpec W names fs) :
    Contract.string_list_footprint W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

theorem lam_domain_footprint (h : CoreSpec W names fs) :
    Contract.lam_domain_footprint W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

end CoreSpec

end Kernel.Proof.Nbe
