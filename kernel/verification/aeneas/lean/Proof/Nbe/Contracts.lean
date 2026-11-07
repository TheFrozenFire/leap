import Proof.Nbe.Lookup
import Proof.Nbe.Use

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint Lean.Order

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1000000000000000
set_option maxSynthPendingDepth 128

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
evaluates to; every local the store created in the current context is one. -/
structure FrameMatches (W : World) (names : verified_arena.Arena env.NameKey) (Δ : Ctx)
    (en : nbe.Engine) : Prop where
  depth : Δ.depth = en.d.val
  scope : Δ.scope = en.scope.val
  params : List.Forall₂ (Spec.CNameReads en.env) en.params.val Δ.params
  context : Δ.context = en.s.context.val
  locals : ∀ i l, Δ.locals i = some l → ∃ info term, en.locals.val[i]? = some (term, l.value) ∧
    en.s.locals.val[l.id]? = some info ∧ info.index.val = i ∧ info.value = l.value ∧
    ReadsVal (Rd.ofEngine names en) info.ty l.ty ∧ EvalD W Δ (.mk id []) term l.ty
  created : ∀ (i : Std.U32) ty value v,
    Kernel.Model.FiniteMap.lookup en.s.local_ids.contents (en.s.context, i, ty, value) = some v →
    ∃ l, Δ.locals i.val = some l ∧ ReadsVal (Rd.ofEngine names en) v (l.code i.val)

/-- Store facts outside the caches: the extension table, and the classes of
constant heads, which fit the world. -/
structure StoreInv (W : World) (R : Rd) : Prop where
  extended : ExtendedOK R
  classes : ∀ v n l c sp, R.slotVal v = some (.Neutral (.Const n l c) sp) → W.ClassFits n c

/-- The evaluator's invariant in frame `Δ`: the frame, current for the ghost
local table and with its positive checking scope below `ANY_SCOPE`, issued at its universe parameters; the
world agreeing with the engine; the store facts; the context-tagged cache
evidence; and coherent handle origins. -/
structure Inv (W : World) (G : Ghost) (Δ : Ctx) (names : verified_arena.Arena env.NameKey)
    (en : nbe.Engine) : Prop where
  frame : FrameMatches W names Δ en
  current : Δ.Current G.locals
  scope : G.scopes Δ.scope = some Δ.params ∧ 0 < Δ.scope ∧ Δ.scope < anyScope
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
    ∀ G Δ e, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v (.str e) → (CVal.str e).Below Δ.depth →
      G.UsableVal Δ v →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut (CVal.str e).Below (G.handles.val v)
          (fun Δ'' τ => Derives W Δ'' (.stringType (if check then .full else .io) (.str e) τ)) Δ' G')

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

/-- The contract of a binder's domain. -/
def DomainContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → Result (core.result.Result nbe.V error_ast.Error × nbe.Engine)) :
    Prop := ValContract W names (fun Δ a D => Derives W Δ (.dom a D)) f

/-- A usable neutral head returns its type at the requested checking grade. -/
def HeadTypeContractBT (W : World) (names : verified_arena.Arena env.NameKey) (g : Grade)
    (f : nbe.Engine → nbe.Head → Result (core.result.Result nbe.V error_ast.Error × nbe.Engine)) : Prop :=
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
      Result (core.result.Result Std.U32 error_ast.Error × nbe.Engine)) : Prop :=
  ∀ self env body a out, f self env body a = ok out →
    ∀ G Δ σ ca, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      ReadsVal (Rd.ofEngine names self) a ca → σ.Below Δ.depth → ca.Below Δ.depth →
      G.UsableEnv Δ env → G.UsableVal Δ a →
      EnginePost W names G Δ self out (fun Δ' G' R l =>
        ∃ u, R.LvlReads l u ∧ AtOrigin G'
          (((G.handles.env env).join (G.handles.val a)).join (termOrigin W Δ body)) Δ'
          fun Δ'' => ∃ T, InferD W Δ'' (if check then .full else .io) (σ.push ca) body T ∧
            WhnfD W Δ'' T (.sort u))

/-- Typing a neutral's head and complete spine types the represented neutral. -/
def SpineTypeContractBT (W : World) (names : verified_arena.Arena env.NameKey) (check : Bool)
    (f : nbe.Engine → nbe.Head → Std.U32 →
      Result (core.result.Result nbe.V error_ast.Error × nbe.Engine)) : Prop :=
  ∀ self h sp out, f self h sp = ok out → ∀ G Δ v ch es,
    Inv W G Δ names self →
    (Rd.ofEngine names self).slotVal v = some (.Neutral h sp) →
    Reads (Rd.ofEngine names self) .head h ch → Reads (Rd.ofEngine names self) .spine sp es →
    (CVal.neutral ch es).Below Δ.depth → G.UsableVal Δ v →
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut (CVal.neutral ch es).Below (G.handles.val v)
        (fun Δ'' τ => VTypeD W Δ'' (if check then .full else .io) (.neutral ch es) τ) Δ' G')

/-- Applying a suspended Π returns its body under the extended environment. -/
def ApplyTermContractBT (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.EnvId → Std.U32 → nbe.V →
      Result (core.result.Result nbe.Ty error_ast.Error × nbe.Engine)) : Prop :=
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

/-- A Π view is scoped, usable, and carries the requested weak-head evidence. -/
def PiOutBT (W : World) (key : Nat → Prop) (o : LocalOrigin) (rel : Ctx → CVal → Prop)
    (Δ : Ctx) (G : Ghost) (R : Rd) (p : nbe.Pi) : Prop :=
  ∃ P, PiReadsBT R p P ∧ ScopedBy key P ∧ (piOriginBT G p).Refines o ∧
    (AtOrigin G o Δ fun Δ'' => rel Δ'' P) ∧ PiCapturesBT W o P

/-- Viewing a materialized type as a Π returns a weak-head Π view. -/
def TyPiValueContractBT (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → Result (core.result.Result nbe.Pi error_ast.Error × nbe.Engine)) : Prop :=
  ∀ self v out, f self v = ok out → ∀ G Δ a, Inv W G Δ names self →
    ReadsVal (Rd.ofEngine names self) v a → a.Below Δ.depth → G.UsableVal Δ v →
    EnginePost W names G Δ self out (fun Δ' G' =>
      PiOutBT W a.Below (G.handles.val v) (fun Δ'' P => WhnfD W Δ'' a P) Δ' G')

/-- Viewing a suspended type as a Π retains its evaluation and weak-head evidence. -/
def TyPiTermContractBT (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.EnvId → Std.U32 →
      Result (core.result.Result nbe.Pi error_ast.Error × nbe.Engine)) : Prop :=
  ∀ self env e out, f self env e = ok out → ∀ G Δ σ, Inv W G Δ names self →
    EnvRep (Rd.ofEngine names self) env σ → σ.Below Δ.depth → G.UsableEnv Δ env →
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
      (G.termOrigin W Δ env e).Refines o → TyRepBT W G Δ R key o (.Term env e) (.term σ e)

/-- Instantiation either returns a value or suspends an ordinary Π body. -/
inductive InstResultBT (W : World) (Δ : Ctx) : CVal → CVal → TyCodeBT → Prop
  | value {P a T} : InstD W Δ P a T → InstResultBT W Δ P a (.value T)
  | term {dom σ body a} : InstResultBT W Δ (.pi dom σ body) a (.term (σ.push a) body)

/-- The checked arguments of one spine application. -/
def SpineArgBT (W : World) (Δ : Ctx) (g : Grade) (P a : CVal) : Prop :=
  g = .full → ∃ D ta, Derives W Δ (.dom P D) ∧ VTypeD W Δ .full a ta ∧ ConvD W Δ D ta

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
      Result (Sum (core.result.Result nbe.V error_ast.Error × nbe.Engine)
        (core.result.Result nbe.V error_ast.Error × nbe.Engine))) : Prop :=
  ∀ iter self h sp check t cur ty s s1 e e1 s2 s3 e2 out,
    f iter self h sp check t cur ty s s1 e e1 s2 s3 e2 = ok out →
    ∀ G Δ v ch es done rest tc, Inv W G Δ names self →
      ReadsVal (Rd.ofEngine names self) v (.neutral ch es) →
      (CVal.neutral ch es).Below Δ.depth → G.UsableVal Δ v → es = done ++ rest →
      List.Forall₂ (fun x ce => Reads (Rd.ofEngine names self) .elim x ce ∧ ElimUseBT G (G.handles.val v) x)
        iter.remaining rest →
      TyRepBT W G Δ (Rd.ofEngine names self) (CVal.neutral ch es).Below (G.handles.val v) ty tc →
      CurRepBT (Rd.ofEngine names self) G (G.handles.val v) ch done cur →
      AtOrigin G (G.handles.val v) Δ (fun Δ'' => SpineTrailBT W Δ'' (if check then .full else .io) ch done tc) →
      EnginePost W names G Δ self (loopResultBT out) (fun Δ' G' =>
        ValOut (CVal.neutral ch es).Below (G.handles.val v)
          (fun Δ'' T => VTypeD W Δ'' (if check then .full else .io) (.neutral ch es) T) Δ' G')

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
def projectionLoopResultBT : Sum (core.result.Result nbe.V error_ast.Error × nbe.Engine)
    (nbe.V × nbe.Engine) → core.result.Result nbe.V error_ast.Error × nbe.Engine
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
      (v1 : alloc.vec.Vec Std.U32) →
      (b1 : Bool) →
      (b2 : Bool) →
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
      Result (_root_.Sum ((core.result.Result nbe.V error_ast.Error) × nbe.Engine)
    (nbe.V × nbe.Engine))) : Prop :=
  ∀ iter self s st n i check1 st1 sn ls sp params indices ctors i1 v i2 params1 indices1 b v1 b1 b2 prop ty type_args s1 s2 e s3 s4 e1 s5 s6 e2 s7 s8 e3 s9 s10 e4 out,
    f iter self s st n i check1 st1 sn ls sp params indices ctors i1 v i2 params1 indices1 b v1 b1 b2 prop ty type_args s1 s2 e s3 s4 e1 s5 s6 e2 s7 s8 e3 s9 s10 e4 = ok out →
    ∀ G Δ S key o tc, Inv W G Δ names self →
      ReadsVal (Rd.ofEngine names self) s S → ScopedBy key S → (G.handles.val s).Refines o →
      key Δ.depth → o.Allows Δ →
      TyRepBT W G Δ (Rd.ofEngine names self) key o ty tc →
      iter.end = i → iter.start.val ≤ i.val →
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
      (v1 : alloc.vec.Vec Std.U32) →
      (b1 : Bool) →
      (b2 : Bool) →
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
      Result (_root_.Sum ((core.result.Result nbe.V error_ast.Error) × nbe.Engine)
    (nbe.V × nbe.Engine))) : Prop :=
  ∀ iter self s st n i check1 st1 sn ls sp params indices ctors i1 v i2 params1 indices1 b v1 b1 b2 prop ty type_args s1 s2 s3 e s4 s5 e1 s6 s7 e2 s8 s9 e3 out,
    f iter self s st n i check1 st1 sn ls sp params indices ctors i1 v i2 params1 indices1 b v1 b1 b2 prop ty type_args s1 s2 s3 e s4 s5 e1 s6 s7 e2 s8 s9 e3 = ok out →
    ∀ G Δ S key o tc As, Inv W G Δ names self →
      ReadsVal (Rd.ofEngine names self) s S → ScopedBy key S → (G.handles.val s).Refines o →
      key Δ.depth → o.Allows Δ →
      TyRepBT W G Δ (Rd.ofEngine names self) key o ty tc →
      List.Forall₂ (fun a A => ReadsVal (Rd.ofEngine names self) a A ∧
        ScopedBy key A ∧ (G.handles.val a).Refines o) (iter.slice.val.drop iter.i) As →
      EnginePost W names G Δ self (projectionLoopResultBT out) (fun Δ' G' =>
        ValOut key o (fun Δ'' D => ProjectionParamsBT W Δ'' S n prop As i.val tc D) Δ' G')

/-- Inference through the remaining application arguments, retaining suspended bodies. -/
inductive InferAppsBT (W : World) (Δ : Ctx) (g : Grade) (σ : CEnv) :
    TyCodeBT → List Std.U32 → CVal → Prop
  | done {tc T} : MaterializesBT W Δ tc T → InferAppsBT W Δ g σ tc [] T
  | uses {tc a args T P D ta A result R} : MaterializesBT W Δ tc T →
      WhnfD W Δ T P → IsPi P → PiUses W P →
      (g = .full → Derives W Δ (.dom P D) ∧ InferD W Δ .full σ a ta ∧ ConvD W Δ D ta) →
      EvalD W Δ σ a A → InstResultBT W Δ P A result →
      InferAppsBT W Δ g σ result args R → InferAppsBT W Δ g σ tc (a :: args) R
  | avoids {tc a args T P D ta result R} : MaterializesBT W Δ tc T →
      WhnfD W Δ T P → IsPi P → PiAvoids W P →
      (g = .full → Derives W Δ (.dom P D) ∧ InferD W Δ .full σ a ta ∧ ConvD W Δ D ta) →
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
      Result (Sum (core.result.Result nbe.V error_ast.Error × nbe.Engine)
        (core.result.Result nbe.V error_ast.Error × nbe.Engine))) : Prop :=
  ∀ iter self check env e head args ty prior out,
    f iter self check env e head args ty prior = ok out →
    ∀ G Δ σ key o tc, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      (∀ k, key k → σ.Below k) → (G.handles.env env).Refines o →
      key Δ.depth → o.Allows Δ → TyRepBT W G Δ (Rd.ofEngine names self) key o ty tc →
      (∀ a ∈ (iter.iter.slice.val.drop iter.iter.i).reverse, (termOrigin W Δ a).Refines o) →
      EnginePost W names G Δ self (inferLoopResultBT out) (fun Δ' G' =>
        ValOut key o (fun Δ'' T => InferAppsBT W Δ'' (if check then .full else .io) σ tc
          (iter.iter.slice.val.drop iter.iter.i).reverse T) Δ' G')

/-- Checking an application argument supplies its inferred type and domain conversion. -/
def CheckArgumentContractBT (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → Std.U32 → nbe.EnvId → Std.U32 → nbe.V →
      Result (core.result.Result Unit error_ast.Error × nbe.Engine)) : Prop :=
  ∀ self e env a dom out, f self e env a dom = ok out → ∀ G Δ σ D,
    Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
    ReadsVal (Rd.ofEngine names self) dom D → σ.Below Δ.depth → D.Below Δ.depth →
    G.UsableEnv Δ env → G.UsableVal Δ dom →
    EnginePost W names G Δ self out (fun Δ' G' _ _ =>
      AtOrigin G' ((G.termOrigin W Δ env a).join (G.handles.val dom)) Δ' fun Δ'' =>
        ∃ ta, InferD W Δ'' .full σ a ta ∧ ConvD W Δ'' D ta)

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
def infer_closure_call_once (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  InferContract W names (fun self check env e =>
    Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVError.call_once fs (check, env, e) self)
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
def whnf_loop (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def step (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   StepContract W names (Proof.Core.step fs)
def step_closure_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def quot (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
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
def checked_type_closure_call_once (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ValContract W names (fun Δ a b => VTypeD W Δ .full a b)
    (fun self v => Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVError.call_once fs v self)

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
def type_level_closure_call_once (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  LevelContract W names (fun Δ a u => Derives W Δ (.level a u))
    (fun self v => Proof.Core.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Error.call_once fs v self)
def type_level_closure_closure_call_once (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  ∀ self p a out,
    Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Error.call_once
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
def sort_level (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   LevelContract W names (fun Δ a u => WhnfD W Δ a (.sort u)) (Proof.Core.sort_level fs)
def value_type_closure_call_once (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  SpineTypeContractBT W names false (fun self h sp =>
    Proof.Core.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVError.call_once
      fs (h, sp) self)
def spine_type (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ check, SpineTypeContractBT W names check (fun self h sp => Proof.Core.spine_type fs self h sp check)
def spine_type_loop (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop := SpineLoopContractBT W names (Proof.Core.spine_type_loop fs)

def pi_domain (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  (∀ b, EvalContract W names (fun self env d => Proof.Core.pi_domain fs self (.Term env d b))) ∧
  (∀ env b, DomainContract W names
    (fun self p => Proof.Core.pi_domain fs self (.Closure p env b))) ∧
  DomainContract W names (fun self p => Proof.Core.pi_domain fs self (.Value p))
def ty_value (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ValContract W names (fun _ a b => b = a)
    (fun self v => Proof.Core.ty_value fs self (.Value v)) ∧
  EvalContract W names (fun self env e => Proof.Core.ty_value fs self (.Term env e))
def head_type (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  HeadTypeContractBT W names .io (Proof.Core.head_type fs)
def const_type (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
   ConstTypeContract W names (Proof.Core.const_type fs)
def checked_head_type (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  HeadTypeContractBT W names .full (Proof.Core.checked_head_type fs)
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
def is_prop_type_closure_call_once (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  PropContract W names (fun self v =>
    Proof.Core.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolError.call_once fs v self)
def is_prop_type_closure_closure_call_once (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  ∀ self p a out,
    Proof.Core.is_prop_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolError.call_once
      fs p (self, a) = ok out →
    ∀ G Δ cp ca, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p cp →
      ReadsVal (Rd.ofEngine names self) a ca → cp.Below Δ.depth → ca.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ a →
      EnginePost W names G Δ self out (fun Δ' G' _ b =>
        AtOrigin G' (G.pairOrigin p a) Δ' fun Δ'' =>
          ∃ B, InstD W Δ'' cp ca B ∧ Derives W Δ'' (.isProp B b))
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
def checked_type_closure_closure_2_call_once (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  ∀ self p a out,
    Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Error.call_once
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
    Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Error.call_once
      fs (env, body) (self, a))
def checked_type_closure_closure_call_once (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ self env body a out,
    Proof.Core.checked_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVError.call_once
      fs (env, body) (self, a) = ok out →
    ∀ G Δ σ ca, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      ReadsVal (Rd.ofEngine names self) a ca → σ.Below Δ.depth → ca.Below Δ.depth →
      G.UsableEnv Δ env → G.UsableVal Δ a →
      EnginePost W names G Δ self out (fun Δ' G' =>
        ValOut (fun k => σ.Below k ∧ ca.Below k)
          (((G.handles.env env).join (G.handles.val a)).join (termOrigin W Δ body))
          (fun Δ'' τ => InferD W Δ'' .full (σ.push ca) body τ) Δ' G')
def apply_many (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def apply_many_loop (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def same_family_instance (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def same_family_instance_loop (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def major_premise (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def major_premise_loop (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def iota (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def structure_eta (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def structure_eta_loop (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def proof_only_structure (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def proof_only_structure_loop (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def fields_are_proofs (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def fields_are_proofs_closure_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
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
def as_nat_loop (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def projection_type_loop0_loop0 (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop := ProjectionFieldsContractBT W names (Proof.Core.projection_type_loop0_loop0 fs)
def infer_compound_closure_1_call_once (W : World)
    (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions) : Prop :=
  ∀ check, InferLevelContractBT W names check (fun self env body a =>
    Proof.Core.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Error.call_once
      fs (env, check, body) (self, a))
def infer_compound_closure_call_once (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ self env body a out,
    Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVError.call_once
      fs (env, body) (self, a) = ok out →
    ∀ G Δ σ ca, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      ReadsVal (Rd.ofEngine names self) a ca → σ.Below Δ.depth → ca.Below Δ.depth →
      G.UsableEnv Δ env → G.UsableVal Δ a →
      EnginePost W names G Δ self out (fun Δ' G' =>
        ValOut (fun k => σ.Below k ∧ ca.Below k)
          (((G.handles.env env).join (G.handles.val a)).join (termOrigin W Δ body))
          (fun Δ'' τ => InferD W Δ'' .full (σ.push ca) body τ) Δ' G')
def infer_compound_loop (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop := InferLoopContractBT W names (Proof.Core.infer_compound_loop fs)
def check_argument (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop := CheckArgumentContractBT W names (Proof.Core.check_argument fs)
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
  · exact Proof.Core.infer.closure.Insts.CoreOpsFunctionFnOnceTupleMut5EngineResultVError.call_once.admissible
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
  · exact admissible_const_true
  apply admissible_and
  · exact Proof.Core.step.admissible (StepContract W names)
      (by unfold StepContract; admissible_ok_imp)
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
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
  · exact Proof.Core.checked_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultVError.call_once.admissible
      (fun f => ValContract W names (fun Δ a b => VTypeD W Δ .full a b) (fun self v => f v self))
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
  · exact Proof.Core.type_level.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Error.call_once.admissible
      (fun f => LevelContract W names (fun Δ a u => Derives W Δ (.level a u)) (fun self v => f v self))
      (by unfold LevelContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Error.call_once.admissible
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
  · exact Proof.Core.sort_level.admissible
      (LevelContract W names (fun Δ a u => WhnfD W Δ a (.sort u)))
      (by unfold LevelContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVError.call_once.admissible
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
  · exact Proof.Core.pi_domain.admissible
      (fun f => (∀ b, EvalContract W names (fun self env d => f self (.Term env d b))) ∧
        (∀ env b, DomainContract W names (fun self p => f self (.Closure p env b))) ∧
        DomainContract W names (fun self p => f self (.Value p)))
      (by
        apply admissible_and
        · apply admissible_pi; intro b; unfold EvalContract; admissible_ok_imp
        · apply admissible_and
          · apply admissible_pi; intro env; apply admissible_pi; intro b
            unfold DomainContract ValContract; admissible_ok_imp
          · unfold DomainContract ValContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.ty_value.admissible
      (fun f => ValContract W names (fun _ a b => b = a) (fun self v => f self (.Value v)) ∧
        EvalContract W names (fun self env e => f self (.Term env e)))
      (by
        apply admissible_and
        · unfold ValContract; admissible_ok_imp
        · unfold EvalContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.head_type.admissible (HeadTypeContractBT W names .io)
      (by unfold HeadTypeContractBT; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.const_type.admissible (ConstTypeContract W names)
      (by unfold ConstTypeContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.checked_head_type.admissible (HeadTypeContractBT W names .full)
      (by unfold HeadTypeContractBT; admissible_ok_imp)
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
  · exact Proof.Core.is_prop_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultBoolError.call_once.admissible
      (fun f => PropContract W names (fun self v => f v self))
      (by unfold PropContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.is_prop_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolError.call_once.admissible
      (fun f => ∀ self p a out, f p (self, a) = ok out →
        ∀ G Δ cp ca, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p cp →
          ReadsVal (Rd.ofEngine names self) a ca → cp.Below Δ.depth → ca.Below Δ.depth →
          G.UsableVal Δ p → G.UsableVal Δ a →
          EnginePost W names G Δ self out (fun Δ' G' _ b =>
            AtOrigin G' (G.pairOrigin p a) Δ' fun Δ'' =>
              ∃ B, InstD W Δ'' cp ca B ∧ Derives W Δ'' (.isProp B b)))
      (by admissible_ok_imp)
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
  · exact Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Error.call_once.admissible
      (fun f => ∀ self p a out, f p (self, a) = ok out →
        ∀ G Δ cp ca, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p cp →
          ReadsVal (Rd.ofEngine names self) a ca → cp.Below Δ.depth → ca.Below Δ.depth →
          G.UsableVal Δ p → G.UsableVal Δ a →
          EnginePost W names G Δ self out (fun Δ' G' R l =>
            ∃ u, R.LvlReads l u ∧ AtOrigin G' (G.pairOrigin p a) Δ' fun Δ'' =>
              ∃ B, InstD W Δ'' cp ca B ∧ ∃ T, VTypeD W Δ'' .full B T ∧ WhnfD W Δ'' T (.sort u)))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Error.call_once.admissible
      (fun f => InferLevelContractBT W names true (fun self env body a => f (env, body) (self, a)))
      (by unfold InferLevelContractBT; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.checked_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVError.call_once.admissible
      (fun f => ∀ self env body a out, f (env, body) (self, a) = ok out →
        ∀ G Δ σ ca, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
          ReadsVal (Rd.ofEngine names self) a ca → σ.Below Δ.depth → ca.Below Δ.depth →
          G.UsableEnv Δ env → G.UsableVal Δ a →
          EnginePost W names G Δ self out (fun Δ' G' =>
            ValOut (fun k => σ.Below k ∧ ca.Below k)
              (((G.handles.env env).join (G.handles.val a)).join (termOrigin W Δ body))
              (fun Δ'' τ => InferD W Δ'' .full (σ.push ca) body τ) Δ' G'))
      (by admissible_ok_imp)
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
  · exact Proof.Core.as_nat.admissible (AsNatContract W names)
      (by unfold AsNatContract; admissible_ok_imp)
  apply admissible_and
  · exact admissible_const_true
  apply admissible_and
  · exact Proof.Core.projection_type_loop0_loop0.admissible (ProjectionFieldsContractBT W names)
      (by unfold ProjectionFieldsContractBT; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Error.call_once.admissible
      (fun f => ∀ check, InferLevelContractBT W names check
        (fun self env body a => f (env, check, body) (self, a)))
      (by unfold InferLevelContractBT; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVError.call_once.admissible
      (fun f => ∀ self env body a out, f (env, body) (self, a) = ok out →
        ∀ G Δ σ ca, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
          ReadsVal (Rd.ofEngine names self) a ca → σ.Below Δ.depth → ca.Below Δ.depth →
          G.UsableEnv Δ env → G.UsableVal Δ a →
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
