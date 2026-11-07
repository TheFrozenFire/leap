import Proof.Nbe.Lookup
import Proof.Nbe.Use
import Proof.Nbe.SpineMetadata
import Proof.Nbe.RootEnv

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint Lean.Order

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-! ## The evaluator's invariant -/

/-- The engine's term view is the world's frozen term storage. -/
def TermsMatch (W : World) (self : nbe.Engine) : Prop :=
  ∀ view e n, nbe.Engine.view self = ok view → nbe.View.node view e = ok n → W.node e = some n

/-- A stored declaration reads as a declaration record: the same type term,
kind and flags, and its universe parameters as structural names. -/
structure DeclInfoReads (e : env.Environment) (d : env.Decl) (di : DeclInfo) : Prop where
  ty : di.ty = d.ty
  kind : di.kind = d.kind
  unsafe_ : di.unsafe_ = d.unsafe_
  partial_ : di.partial_ = d.partial
  params : List.Forall₂ (Spec.CNameReads e) d.params.val di.params

/-- The world is the engine's: its frozen term view, term universe levels, the
declaration lookup of the environment with its installer invariant, the known
constants, the native operations constant names identify, and the native gate. -/
structure WorldMatches (W : World) (names : verified_arena.Arena env.NameKey)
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

/-- Store facts outside the caches: the extension table, constant-head classes
that fit the world, spine metadata, and the identity root environment. -/
structure StoreInv (W : World) (R : Rd) : Prop where
  extended : ExtendedOK R
  classes : ∀ v n l c sp, R.slotVal v = some (.Neutral (.Const n l c) sp) → W.ClassFits n c
  spines : SpineMetadata R.s.spines
  root : RootEnv R

/-- The evaluator's invariant in frame `Δ`: the frame, current for the ghost
local table and with its checking scope issued at its universe parameters; the
world agreeing with the engine; the store facts; the context-tagged cache
evidence; and coherent handle origins. -/
structure Inv (W : World) (G : Ghost) (Δ : Ctx) (names : verified_arena.Arena env.NameKey)
    (en : nbe.Engine) : Prop where
  frame : FrameMatches W names Δ en
  current : Δ.Current G.locals
  scope : G.scopes Δ.scope = some Δ.params
  world : WorldMatches W names en
  store : StoreInv W (Rd.ofEngine names en)
  cache : CacheOK W G (Rd.ofEngine names en)
  handles : HandlesOK W G.handles (Rd.ofEngine names en)

/-- A frame after a call: the same depth, scope and local context, with more locals. -/
structure FrameGrows (Δ Δ' : Ctx) : Prop where
  depth : Δ'.depth = Δ.depth
  scope : Δ'.scope = Δ.scope
  context : Δ'.context = Δ.context
  extends_ : FrameExtends Δ Δ'

theorem FrameGrows.refl (Δ : Ctx) : FrameGrows Δ Δ := ⟨rfl, rfl, rfl, FrameExtends.refl Δ⟩

theorem FrameGrows.trans {Δ Δ' Δ'' : Ctx} (h : FrameGrows Δ Δ') (h' : FrameGrows Δ' Δ'') :
    FrameGrows Δ Δ'' :=
  ⟨h'.depth.trans h.depth, h'.scope.trans h.scope, h'.context.trans h.context,
    ⟨h'.extends_.params.trans h.extends_.params,
      fun i l hl => h'.extends_.locals i l (h.extends_.locals i l hl)⟩⟩

/-! ## Contract shapes -/

/-- What an engine call returning `out` establishes from an engine `self`
satisfying the invariant in frame `Δ`, on Rust error as on success: the
invariant for an extended ghost state, in which every existing handle keeps its
origin, and a grown frame, and append-only growth of the store; a returned
value moreover satisfies `Q` in the grown frame. -/
def EnginePost (W : World) (names : verified_arena.Arena env.NameKey) (G : Ghost) (Δ : Ctx)
    (self : nbe.Engine) {α : Type} (out : core.result.Result α error_ast.Error × nbe.Engine)
    (Q : Ctx → Ghost → Rd → α → Prop) : Prop :=
  ∃ G' Δ', GhostExtends G G' (Rd.ofEngine names self) ∧ FrameGrows Δ Δ' ∧
    Inv W G' Δ' names out.2 ∧ StoreExtends (Rd.ofEngine names self) (Rd.ofEngine names out.2) ∧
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
def EvalContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.EnvId → Std.U32 →
      Result (core.result.Result nbe.V error_ast.Error × nbe.Engine)) : Prop :=
  ∀ (self : nbe.Engine) env e out, f self env e = ok out →
    ∀ G Δ σ, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ → σ.Below Δ.depth →
      G.UsableEnv Δ env →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut σ.Below (G.termOrigin W Δ env e) (fun Δ'' a => EvalD W Δ'' σ e a) Δ' G')

/-- The contract of inference: the grade is full when checking. -/
def InferContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → Bool → nbe.EnvId → Std.U32 →
      Result (core.result.Result nbe.V error_ast.Error × nbe.Engine)) : Prop :=
  ∀ (self : nbe.Engine) check env e out, f self check env e = ok out →
    ∀ G Δ σ, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ → σ.Below Δ.depth →
      G.UsableEnv Δ env →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut σ.Below (G.termOrigin W Δ env e)
          (fun Δ'' τ => InferD W Δ'' (if check then .full else .io) σ e τ) Δ' G')

/-- The contract of an operation on one usable value, relating its code to the result's. -/
def ValContract (W : World) (names : verified_arena.Arena env.NameKey)
    (rel : Ctx → CVal → CVal → Prop)
    (f : nbe.Engine → nbe.V → Result (core.result.Result nbe.V error_ast.Error × nbe.Engine)) :
    Prop :=
  ∀ (self : nbe.Engine) v out, f self v = ok out →
    ∀ G Δ a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a → a.Below Δ.depth →
      G.UsableVal Δ v →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut a.Below (G.handles.val v) (fun Δ'' b => rel Δ'' a b) Δ' G')

/-- The contract of an operation on two usable values. -/
def Val2Contract (W : World) (names : verified_arena.Arena env.NameKey)
    (rel : Ctx → CVal → CVal → CVal → Prop)
    (f : nbe.Engine → nbe.V → nbe.V →
      Result (core.result.Result nbe.V error_ast.Error × nbe.Engine)) :
    Prop :=
  ∀ (self : nbe.Engine) v w out, f self v w = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a →
      ReadsVal (Rd.ofEngine names self) w b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ v → G.UsableVal Δ w →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut (fun k => a.Below k ∧ b.Below k) (G.pairOrigin v w)
          (fun Δ'' c => rel Δ'' a b c) Δ' G')

/-- The contract of conversion: a positive verdict is a conversion derivation. -/
def ConvContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.V →
      Result (core.result.Result Bool error_ast.Error × nbe.Engine)) :
    Prop :=
  ∀ (self : nbe.Engine) v w out, f self v w = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a →
      ReadsVal (Rd.ofEngine names self) w b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ v → G.UsableVal Δ w →
      EnginePost W names G Δ self out fun Δ' G' _ r =>
        r = true → AtOrigin G' (G.pairOrigin v w) Δ' fun Δ'' => ConvD W Δ'' a b

/-- The contract of the proposition test: either verdict is derived. -/
def PropContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → Result (core.result.Result Bool error_ast.Error × nbe.Engine)) :
    Prop :=
  ∀ (self : nbe.Engine) v out, f self v = ok out →
    ∀ G Δ a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a → a.Below Δ.depth →
      G.UsableVal Δ v →
      EnginePost W names G Δ self out fun Δ' G' _ r =>
        AtOrigin G' (G.handles.val v) Δ' fun Δ'' => Derives W Δ'' (.isProp a r)

/-- The contract of one head reduction step: a reduct is derived; no reduct promises nothing. -/
def StepContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V →
      Result (core.result.Result (Option nbe.V) error_ast.Error × nbe.Engine)) : Prop :=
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
      Result (core.result.Result (Option nbe.V) error_ast.Error × nbe.Engine)) : Prop :=
  ∀ self v out, f self v = ok out →
    ∀ G Δ a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a →
      a.Below Δ.depth → G.UsableVal Δ v →
      EnginePost W names G Δ self out (fun d g R opt => ∀ r, opt = some r →
        ValOut a.Below (G.handles.val v) (fun d' b => rel d' a b) d g R r)

/-- A constant-headed helper derives a step at its source handle's origin. -/
def ConstStepContract (W : World) (names : verified_arena.Arena env.NameKey)
    (classes : nbe.Class → Prop)
    (f : nbe.Engine → Std.U32 → nbe.List → Std.U32 →
      Result (core.result.Result (Option nbe.V) error_ast.Error × nbe.Engine)) : Prop :=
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
      Result (core.result.Result (Option nbe.V) error_ast.Error × nbe.Engine)) : Prop :=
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
      Result (core.result.Result (Option nbe.V) error_ast.Error × nbe.Engine)) : Prop :=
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
      Result (core.result.Result (Option nbe.V) error_ast.Error × nbe.Engine)) : Prop :=
  ∀ self n levels out, f self n levels = ok out →
    ∀ G Δ us, Inv W G Δ names self → (Rd.ofEngine names self).LvlsReads levels us →
      EnginePost W names G Δ self out fun d g R opt => ∀ r, opt = some r →
        ValOut (fun _ => True) .independent (fun d' a => DefinitionD W d' n us a) d g R r

/-- Native arithmetic derives a definition-class step at its represented source's origin. -/
def NativeArithmeticContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → Std.U32 → Std.U32 →
      Result (core.result.Result (Option nbe.V) error_ast.Error × nbe.Engine)) : Prop :=
  ConstStepContract W names (fun cls => cls = .Definition) (fun self n _ sp => f self n sp)

/-- The contract of projection evaluation. -/
def ProjectContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → Std.U32 → Std.U32 →
      Result (core.result.Result nbe.V error_ast.Error × nbe.Engine)) : Prop :=
  ∀ (self : nbe.Engine) v n i out, f self v n i = ok out →
    ∀ G Δ a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a → a.Below Δ.depth →
      G.UsableVal Δ v →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut a.Below (G.handles.val v)
          (fun Δ'' b => Derives W Δ'' (.project a n i.val b)) Δ' G')

/-- The contract of an operation returning a universe level of its value. -/
def LevelContract (W : World) (names : verified_arena.Arena env.NameKey)
    (rel : Ctx → CVal → Lvl → Prop)
    (f : nbe.Engine → nbe.V → Result (core.result.Result Std.U32 error_ast.Error × nbe.Engine)) :
    Prop :=
  ∀ (self : nbe.Engine) v out, f self v = ok out →
    ∀ G Δ a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a → a.Below Δ.depth →
      G.UsableVal Δ v →
      EnginePost W names G Δ self out fun Δ' G' R l =>
        ∃ u, R.LvlReads l u ∧ AtOrigin G' (G.handles.val v) Δ' fun Δ'' => rel Δ'' a u

/-- The contract of projection typing: the grade is full when checking. -/
def ProjTypeContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.V → Std.U32 → Std.U32 → Bool →
      Result (core.result.Result nbe.V error_ast.Error × nbe.Engine)) : Prop :=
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
      Result (core.result.Result nbe.V error_ast.Error × nbe.Engine)) : Prop :=
  ∀ (self : nbe.Engine) n l out, f self n l = ok out →
    ∀ G Δ us, Inv W G Δ names self → (Rd.ofEngine names self).LvlsReads l us →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut (fun _ => True) .independent
          (fun Δ'' T => Derives W Δ'' (.constType n us T)) Δ' G')

/-- The contract of a string literal's type: the grade is full when checking. -/
def StringTypeContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → Bool →
      Result (core.result.Result nbe.V error_ast.Error × nbe.Engine)) : Prop :=
  ∀ (self : nbe.Engine) v check out, f self v check = ok out →
    ∀ G Δ a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a → a.Below Δ.depth →
      G.UsableVal Δ v →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut a.Below (G.handles.val v)
          (fun Δ'' τ => Derives W Δ'' (.stringType (if check then .full else .io) a τ)) Δ' G')

/-- The contract of reading a value as a numeral. -/
def AsNatContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V →
      Result (core.result.Result (Option num_bigint.biguint.BigUint) error_ast.Error ×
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
      Result (core.result.Result (Option num_bigint.biguint.BigUint) error_ast.Error × nbe.Engine)) : Prop :=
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
      Result (Sum (core.result.Result nbe.V error_ast.Error × nbe.Engine)
        (core.result.Result nbe.V error_ast.Error × nbe.Engine))) : Prop :=
  ∀ iter self n levels ty out, f iter self n levels ty = ok out →
    ∀ G Δ T args key o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) ty T →
      ScopedBy key T → UsableBy o (G.handles.val ty) → key Δ.depth → o.Allows Δ →
      ArgsIn (Rd.ofEngine names self) G key o (iter.slice.val.drop iter.i) args →
      EnginePost W names G Δ self (match out with | .inl p | .inr p => p)
        (fun d g => ValOut key o (fun d' D => MajorTailD W d' T args D) d g)

/-- The major premise of a constant applied to a prefix of its arguments. -/
def MajorContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → Std.U32 → nbe.List → Slice nbe.V →
      Result (core.result.Result nbe.V error_ast.Error × nbe.Engine)) : Prop :=
  ∀ self n levels pre out, f self n levels pre = ok out →
    ∀ G Δ us args key o, Inv W G Δ names self →
      (Rd.ofEngine names self).LvlsReads levels us → key Δ.depth → o.Allows Δ →
      ArgsIn (Rd.ofEngine names self) G key o pre.val args →
      EnginePost W names G Δ self out
        (fun d g => ValOut key o (fun d' D => Derives W d' (.majorPremise n us args D)) d g)

/-- Same-family comparison certifies the input types at their common origin. -/
def SameFamilyContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.V →
      Result (core.result.Result Bool error_ast.Error × nbe.Engine)) :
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
      Result (Sum nbe.Engine (core.result.Result Bool error_ast.Error × nbe.Engine))) : Prop :=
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
    (f : nbe.Engine → nbe.V → Result (core.result.Result Bool error_ast.Error × nbe.Engine)) : Prop :=
  ∀ self v out, f self v = ok out →
    ∀ G Δ a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a →
      a.Below Δ.depth → G.UsableVal Δ v →
      EnginePost W names G Δ self out
        (fun d g _ b => b = true → AtOrigin g (G.handles.val v) d fun d' => rel d' a)

/-- The fields closure instantiates one binder and tests the remaining fields. -/
def FieldsClosureContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.V → (nbe.Engine × nbe.V) →
      Result (core.result.Result Bool error_ast.Error × nbe.Engine)) : Prop :=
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
      Result (core.result.Result Bool error_ast.Error × nbe.Engine)) : Prop :=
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
      Std.Usize → Std.Usize → Bool → alloc.vec.Vec Std.U32 → Bool → Bool → nbe.V →
      smallvec.SmallVec (Array nbe.V 8#usize) nbe.V → Slice nbe.V →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment → env.Environment →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment →
      Result (Sum (core.result.Result Bool error_ast.Error × nbe.Engine)
        (core.result.Result Bool error_ast.Error × nbe.Engine))) : Prop :=
  ∀ iter self induct ls sp params ctors i v i1 params1 i2 b v1 b1 b2 ty type_args s s1 s2 e e1 s3 s4 e2 out,
    f iter self induct ls sp params ctors i v i1 params1 i2 b v1 b1 b2 ty type_args s s1 s2 e e1 s3 s4 e2 = ok out →
    ∀ G Δ T args key o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) ty T →
      ScopedBy key T → UsableBy o (G.handles.val ty) → key Δ.depth → o.Allows Δ →
      ArgsIn (Rd.ofEngine names self) G key o (iter.slice.val.drop iter.i) args →
      EnginePost W names G Δ self (match out with | .inl p | .inr p => p)
        (fun d g _ b => b = true → AtOrigin g o d fun d' =>
          ∃ B, Derives W d' (.instMany T args B) ∧ Derives W d' (.fieldsProofs B))

/-- Structure eta either retains the major or expands a non-constructor major. -/
def StructureEtaContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → Std.U32 → nbe.V →
      Result (core.result.Result nbe.V error_ast.Error × nbe.Engine)) : Prop :=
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
      alloc.vec.Vec Std.U32 →
      Bool →
      Bool →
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
      Result (Sum (nbe.V × nbe.Engine) (core.result.Result nbe.V error_ast.Error × nbe.Engine))) : Prop :=
  ∀ (iter : core.ops.range.Range Std.Usize) (self : nbe.Engine)
  (induct : Std.U32) (major : nbe.V) (ty : nbe.V) (ty1 : nbe.V) (i : Std.U32)
  (ls : nbe.List) (sp : Std.U32) (params : Std.Usize)
  (ctors : alloc.vec.Vec Std.U32) (i1 : Std.U32) (v : alloc.vec.Vec Std.U32)
  (i2 : Std.U32) (params1 : Std.Usize) (i3 : Std.Usize) (b : Bool)
  (v1 : alloc.vec.Vec Std.U32) (b1 : Bool) (b2 : Bool) (ctor : Std.U32)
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
    f iter self induct major ty ty1 i ls sp params ctors i1 v i2 params1 i3 b v1 b1 b2 ctor fields type_args c r e s s1 e1 s2 s3 e2 s4 s5 e3 s6 s7 e4 s8 s9 e5 = ok out →
    ∀ G Δ m acc key o, Inv W G Δ names self →
      ReadsVal (Rd.ofEngine names self) major m → ReadsVal (Rd.ofEngine names self) r acc →
      ScopedBy key m → ScopedBy key acc → UsableBy o (G.handles.val major) →
      UsableBy o (G.handles.val r) → key Δ.depth → o.Allows Δ → iter.start.val ≤ iter.end.val → iter.end.val ≤ U32.max + 1 →
      EnginePost W names G Δ self
        (match out with | .inl (v, en) => (.Ok v, en) | .inr p => p)
        (fun d g => ValOut key o
          (fun d' res => Derives W d' (.etaFields m induct iter.start.val iter.end.val acc res)) d g)

/-- The contract of a binder's domain. -/
def DomainContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → Result (core.result.Result nbe.V error_ast.Error × nbe.Engine)) :
    Prop := ValContract W names (fun Δ a D => Derives W Δ (.dom a D)) f

/-- The weak-head loop returns a derived reduction result or a Rust error. -/
def WhnfLoopContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → Std.U32 → nbe.V → Std.U32 → env.Environment →
      Result (Sum (nbe.Engine × nbe.V) (core.result.Result nbe.V error_ast.Error × nbe.Engine))) : Prop :=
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


namespace Contract

def under01Boolcongruent_stepclosure (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def congruent_step_closure_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def instantiate (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   Val2Contract W names (fun Δ a b c => InstD W Δ a b c) (Proof.Core.instantiate fs)
def infer (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   InferContract W names (Proof.Core.infer fs)
def infer_closure_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def infer_compound (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   InferContract W names (Proof.Core.infer_compound fs)
def projection_type (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   ProjTypeContract W names (Proof.Core.projection_type fs)
def projection_type_loop0 (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def pi_apply (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def ty_pi (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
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
  StepClosureContract W names (Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVError.call_once fs)
def quot (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  ConstStepContract W names (fun cls => cls = .QuotLift ∨ cls = .QuotInd) (Proof.Core.quot fs)
def apply_elims (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def apply_elims_loop (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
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
def «local» (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def eval_memo (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   EvalContract W names (Proof.Core.eval_memo fs)
def eval_memo_closure_1_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def eval_compound (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   EvalContract W names (Proof.Core.eval_compound fs)
def eval_let (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def eval_let_loop (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def eval_app (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def eval_app_loop (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def eval_lam_args (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def eval_lam_args_loop (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def eval_memo_closure_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def string_list (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def string_list_loop (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def checked_type (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   ValContract W names (fun Δ a b => VTypeD W Δ .full a b) (Proof.Core.checked_type fs)
def checked_type_closure_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def string_type (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   StringTypeContract W names (Proof.Core.string_type fs)
def conv_types (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   ConvContract W names (Proof.Core.conv_types fs)
def conv (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   ConvContract W names (Proof.Core.conv fs)
def conv_loop0 (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def conv_closure_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def conv_step (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def conv_cold (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def conv_unit (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def value_type (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   ValContract W names (fun Δ a b => VTypeD W Δ .io a b) (Proof.Core.value_type fs)
def type_level (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   LevelContract W names (fun Δ a u => Derives W Δ (.level a u)) (Proof.Core.type_level fs)
def type_level_closure_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def type_level_closure_closure_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def lam_domain (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   DomainContract W names (Proof.Core.lam_domain fs)
def sort_level (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   LevelContract W names (fun Δ a u => WhnfD W Δ a (.sort u)) (Proof.Core.sort_level fs)
def value_type_closure_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def spine_type (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def spine_type_loop (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def pi_domain (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def ty_value (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def head_type (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def const_type (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   ConstTypeContract W names (Proof.Core.const_type fs)
def checked_head_type (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def conv_structure_eta (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def conv_structure_eta_loop (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def conv_lambdas (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def conv_lambdas_closure_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def body_type (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def conv_eta (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def conv_eta_closure_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def proof_irrelevant (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def is_prop_type (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   PropContract W names (Proof.Core.is_prop_type fs)
def is_prop_type_closure_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def is_prop_type_closure_closure_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def static_proof (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def signature (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def declared_signature (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def telescope_signature (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def telescope_signature_closure_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def conv_delta (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def conv_spines (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def conv_spines_loop1 (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def probe_spines (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def probe_spines_loop1 (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def congruent (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def congruent_step (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def congruent_step_loop (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def conv_pis (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def conv_pis_closure_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def checked_type_closure_closure_2_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def checked_type_closure_closure_1_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def checked_type_closure_closure_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def apply_many (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def apply_many_loop (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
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
  FieldsClosureContract W names (Proof.Core.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolError.call_once fs)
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
def projection_type_loop0_loop0 (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def infer_compound_closure_1_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def infer_compound_closure_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def infer_compound_loop (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def check_argument (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def quote (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def quote_closure_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def quote_closure_closure_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def quote_closure_call_once_loop1 (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True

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
    Contract.quote W names fs ∧ Contract.quote_closure_call_once W names fs ∧
    Contract.quote_closure_closure_call_once W names fs ∧
    Contract.quote_closure_call_once_loop1 W names fs

set_option synthInstance.maxSize 1000000000000000000 in
theorem coreSpec_admissible (W : World) (names : verified_arena.Arena env.NameKey) :
    admissible (CoreSpec W names) := by
  unfold CoreSpec
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact Proof.Core.instantiate.admissible
      (Val2Contract W names (fun Δ a b c => InstD W Δ a b c))
      (by unfold Val2Contract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.infer.admissible (InferContract W names)
      (by unfold InferContract; admissible_ok_imp)
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact Proof.Core.infer_compound.admissible (InferContract W names)
      (by unfold InferContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.projection_type.admissible (ProjTypeContract W names)
      (by unfold ProjTypeContract; admissible_ok_imp)
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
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
  · exact Proof.Core.step.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultOptionVError.call_once.admissible (StepClosureContract W names)
      (by unfold StepClosureContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.quot.admissible (ConstStepContract W names (fun cls => cls = .QuotLift ∨ cls = .QuotInd))
      (by unfold ConstStepContract; admissible_ok_imp)
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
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
      (by unfold EvalContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.eval_leaf.admissible (EvalContract W names)
      (by unfold EvalContract; admissible_ok_imp)
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact Proof.Core.eval_memo.admissible (EvalContract W names)
      (by unfold EvalContract; admissible_ok_imp)
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact Proof.Core.eval_compound.admissible (EvalContract W names)
      (by unfold EvalContract; admissible_ok_imp)
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact Proof.Core.checked_type.admissible
      (ValContract W names (fun Δ a b => VTypeD W Δ .full a b))
      (by unfold ValContract; admissible_ok_imp)
  apply admissible_and
  · exact admissible_const_true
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
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact Proof.Core.value_type.admissible
      (ValContract W names (fun Δ a b => VTypeD W Δ .io a b))
      (by unfold ValContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.type_level.admissible
      (LevelContract W names (fun Δ a u => Derives W Δ (.level a u)))
      (by unfold LevelContract; admissible_ok_imp)
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact Proof.Core.lam_domain.admissible (DomainContract W names)
      (by unfold DomainContract ValContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.sort_level.admissible
      (LevelContract W names (fun Δ a u => WhnfD W Δ a (.sort u)))
      (by unfold LevelContract; admissible_ok_imp)
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact Proof.Core.const_type.admissible (ConstTypeContract W names)
      (by unfold ConstTypeContract; admissible_ok_imp)
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact Proof.Core.is_prop_type.admissible (PropContract W names)
      (by unfold PropContract; admissible_ok_imp)
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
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
  · exact Proof.Core.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolError.call_once.admissible (FieldsClosureContract W names)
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
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  exact admissible_const_true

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
theorem eval (h : CoreSpec W names fs) : Contract.eval W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem eval_leaf (h : CoreSpec W names fs) : Contract.eval_leaf W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem «local» (h : CoreSpec W names fs) : Contract.«local» W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem eval_memo (h : CoreSpec W names fs) : Contract.eval_memo W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem eval_memo_closure_1_call_once (h : CoreSpec W names fs) :
    Contract.eval_memo_closure_1_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem eval_compound (h : CoreSpec W names fs) : Contract.eval_compound W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem eval_let (h : CoreSpec W names fs) : Contract.eval_let W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem eval_let_loop (h : CoreSpec W names fs) : Contract.eval_let_loop W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem eval_app (h : CoreSpec W names fs) : Contract.eval_app W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem eval_app_loop (h : CoreSpec W names fs) : Contract.eval_app_loop W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem eval_lam_args (h : CoreSpec W names fs) : Contract.eval_lam_args W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem eval_lam_args_loop (h : CoreSpec W names fs) : Contract.eval_lam_args_loop W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem eval_memo_closure_call_once (h : CoreSpec W names fs) :
    Contract.eval_memo_closure_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem string_list (h : CoreSpec W names fs) : Contract.string_list W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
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
theorem sort_level (h : CoreSpec W names fs) : Contract.sort_level W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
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
theorem pi_domain (h : CoreSpec W names fs) : Contract.pi_domain W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem ty_value (h : CoreSpec W names fs) : Contract.ty_value W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem head_type (h : CoreSpec W names fs) : Contract.head_type W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem const_type (h : CoreSpec W names fs) : Contract.const_type W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem checked_head_type (h : CoreSpec W names fs) : Contract.checked_head_type W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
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
theorem quote (h : CoreSpec W names fs) : Contract.quote W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem quote_closure_call_once (h : CoreSpec W names fs) :
    Contract.quote_closure_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem quote_closure_closure_call_once (h : CoreSpec W names fs) :
    Contract.quote_closure_closure_call_once W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)
theorem quote_closure_call_once_loop1 (h : CoreSpec W names fs) :
    Contract.quote_closure_call_once_loop1 W names fs := by
  unfold CoreSpec at h
  repeat' (first | exact h.1 | exact h | replace h := h.2)

end CoreSpec

end Kernel.Proof.Nbe
