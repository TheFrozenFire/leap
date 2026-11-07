import Proof.Nbe.Lookup
import Proof.Nbe.TermScope
import Proof.Nbe.EvaluationCodeBE
import Proof.Nbe.PrefixCodeBE
import Proof.Nbe.StringCodeBE
import Proof.Nbe.Use
import Proof.Nbe.SpineMetadata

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
  levelsComplete : LevelsComplete W en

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

/-- Store facts outside the caches: the extension table, constant-head classes
that fit the world, and spine length and projection metadata. -/
structure StoreInv (W : World) (R : Rd) : Prop where
  extended : ExtendedOK R
  classes : ∀ v n l c sp, R.slotVal v = some (.Neutral (.Const n l c) sp) → W.ClassFits n c
  emptySpine : (R.s.spines.val[0]?).isSome
  rootEnv : EnvRep R nbe.ROOT (.mk id [])
  spines : SpineMetadata R.s.spines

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
  termScopes : FrameTermScopes W G Δ (Rd.ofEngine names en)
  prefixes : StorePrefixInv W (Rd.ofEngine names en)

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
def EvalSemantics (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.EnvId → Std.U32 →
      Result (core.result.Result nbe.V error_ast.Error × nbe.Engine)) : Prop :=
  ∀ (self : nbe.Engine) env e out, f self env e = ok out →
    ∀ G Δ σ, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ → σ.Below Δ.depth →
      G.UsableEnv Δ env → TermScoped W Δ.termLocals.length e →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut σ.Below (G.termOrigin W Δ env e) (fun Δ'' a => EvalD W Δ'' σ e a) Δ' G')

/-- Evaluation preserves the prefix of all term-level locals reachable from its roots.
The store prefix invariant records this property for local types and evaluation memos. -/
def EvalFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.EnvId → Std.U32 →
      Result (core.result.Result nbe.V error_ast.Error × nbe.Engine)) : Prop :=
  ∀ (self : nbe.Engine) env e out, f self env e = ok out →
    ∀ G Δ σ, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      σ.Below Δ.depth → G.UsableEnv Δ env → TermScoped W Δ.termLocals.length e →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → TermScoped W n e → σ.LocalPrefix W n →
      LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2) ∧
        ∀ v, out.1 = .Ok v → PrefixValReads W n (Rd.ofEngine names out.2) v

/-- Evaluation supplies both its judgment and its local-creation footprint. -/
def EvalContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.EnvId → Std.U32 →
      Result (core.result.Result nbe.V error_ast.Error × nbe.Engine)) : Prop :=
  EvalSemantics W names f ∧ EvalFootprintContract W names f

/-- The footprint and prefix invariant of a normal value result, including Rust errors. -/
def PrefixPost (W : World) (names : verified_arena.Arena env.NameKey) (n : Nat)
    (self : nbe.Engine) (out : core.result.Result nbe.V error_ast.Error × nbe.Engine) : Prop :=
  LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2) ∧
    ∀ v, out.1 = .Ok v → PrefixValReads W n (Rd.ofEngine names out.2) v

/-- Lambda consumption preserves the bound of its captured environment and residual body. -/
def PrefixLamPost (W : World) (names : verified_arena.Arena env.NameKey) (n : Nat)
    (self : nbe.Engine)
    (out : core.result.Result (nbe.EnvId × U32 × Usize) error_ast.Error × nbe.Engine) : Prop :=
  LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2) ∧
    ∀ r, out.1 = .Ok r → PrefixEnvReads W n (Rd.ofEngine names out.2) r.1 ∧ TermScoped W n r.2.1

/-- A unary evaluation helper preserves the prefix of its input code. -/
def ValFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → Result (core.result.Result nbe.V error_ast.Error × nbe.Engine)) : Prop :=
  ∀ self v out, f self v = ok out → ∀ G Δ a,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a → a.Below Δ.depth → G.UsableVal Δ v →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n → PrefixPost W names n self out

/-- Binary evaluation preserves the common prefix of both operands. -/
def Val2FootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.V → Result (core.result.Result nbe.V error_ast.Error × nbe.Engine)) : Prop :=
  ∀ self v w out, f self v w = ok out → ∀ G Δ a b,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a → ReadsVal (Rd.ofEngine names self) w b →
    a.Below Δ.depth → b.Below Δ.depth → G.UsableVal Δ v → G.UsableVal Δ w →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n → b.LocalPrefix W n →
      PrefixPost W names n self out

/-- Projection preserves the prefix of the projected value. -/
def ProjectFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → U32 → U32 → Result (core.result.Result nbe.V error_ast.Error × nbe.Engine)) : Prop :=
  ∀ self v decl field out, f self v decl field = ok out → ∀ G Δ a,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a → a.Below Δ.depth → G.UsableVal Δ v →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n → PrefixPost W names n self out

/-- Lazy local lookup returns the current context's stored local at the requested index. -/
def LocalSemantics (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → U32 → Result (core.result.Result nbe.V error_ast.Error × nbe.Engine)) : Prop :=
  ∀ self i out, f self i = ok out → ∀ G Δ, Inv W G Δ names self →
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut (fun _ => True) (.dependent Δ.context)
        (fun Δ'' a => ∃ l, Δ''.locals i.val = some l ∧ a = l.code i.val) Δ' G')

/-- Lazy local creation changes only its own index and locals reachable from its type. -/
def LocalFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → U32 → Result (core.result.Result nbe.V error_ast.Error × nbe.Engine)) : Prop :=
  ∀ self i out, f self i = ok out → ∀ G Δ, Inv W G Δ names self →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → i.val < n → PrefixPost W names n self out

/-- The contract of inference: the grade is full when checking. -/
def InferContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → Bool → nbe.EnvId → Std.U32 →
      Result (core.result.Result nbe.V error_ast.Error × nbe.Engine)) : Prop :=
  ∀ (self : nbe.Engine) check env e out, f self check env e = ok out →
    ∀ G Δ σ, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ → σ.Below Δ.depth →
      G.UsableEnv Δ env → TermScoped W Δ.termLocals.length e →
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
def step_closure_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def quot (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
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
  EvalContract W names (fun self env e => Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVError.call_once fs (env, e) self)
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
    Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVError.call_once
      fs (env, e) self)
def string_list (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ check, ValContract W names (StringListRel W check) (fun self s => Proof.Core.string_list fs self s check)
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
def same_family_instance (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def same_family_instance_loop (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  SameFamilyLoopContract W names (Proof.Core.same_family_instance_loop fs)
def major_premise (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  MajorContract W names (Proof.Core.major_premise fs)
def major_premise_loop (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  MajorLoopContract W names (Proof.Core.major_premise_loop fs)
def iota (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def structure_eta (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def structure_eta_loop (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def proof_only_structure (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def proof_only_structure_loop (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  ProofOnlyLoopContract W names (Proof.Core.proof_only_structure_loop fs)
def fields_are_proofs (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  BoolValContract W names (fun d T => Derives W d (.fieldsProofs T)) (Proof.Core.fields_are_proofs fs)
def fields_are_proofs_closure_call_once (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  FieldsClosureContract W names (Proof.Core.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolError.call_once fs)
def k_constructor (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def unfold (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def definition (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def native_arithmetic (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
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
    Contract.quote_closure_call_once_loop1 W names fs ∧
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
    Contract.string_list_footprint W names fs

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
    Result (_root_.Sum (nbe.V × nbe.Engine) (core.result.Result nbe.V error_ast.Error × nbe.Engine))) :=
  by
    repeat' refine @Lean.Order.instCCPOPi _ _ (fun _ => ?_)
    infer_instance

set_option synthInstance.maxSize 1000000000 in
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
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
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
  · exact Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVError.call_once.admissible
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
  · exact Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVError.call_once.admissible
      (fun f => EvalContract W names (fun self env e => f (env, e) self))
      (by
        unfold EvalContract
        apply admissible_and
        · unfold EvalSemantics; admissible_ok_imp
        · unfold EvalFootprintContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.string_list.admissible
      (fun fn => ∀ check, ValContract W names (StringListRel W check) (fun self s => fn self s check))
      (by
        apply admissible_pi
        intro check
        unfold ValContract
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
  · exact admissible_const_true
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
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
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
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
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
  apply admissible_and
  · exact admissible_const_true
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
  exact Proof.Core.string_list.admissible
      (fun fn => ∀ check, ValFootprintContract W names (fun self s => fn self s check))
      (by unfold ValFootprintContract; intro chain hchain; apply admissible_pi; intro check; admissible_ok_imp)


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
    EvalSemantics W names (fun self env e => Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVError.call_once fs (env, e) self) :=
  h.eval_memo_closure_1_call_once_contract.1

theorem eval_memo_closure_1_call_once_footprint (h : CoreSpec W names fs) :
    EvalFootprintContract W names (fun self env e => Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVError.call_once fs (env, e) self) :=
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
    EvalSemantics W names (fun self env e => Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVError.call_once fs (env, e) self) :=
  h.eval_memo_closure_call_once_contract.1

theorem eval_memo_closure_call_once_footprint (h : CoreSpec W names fs) :
    EvalFootprintContract W names (fun self env e => Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVError.call_once fs (env, e) self) :=
  h.eval_memo_closure_call_once_contract.2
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

end CoreSpec

end Kernel.Proof.Nbe
