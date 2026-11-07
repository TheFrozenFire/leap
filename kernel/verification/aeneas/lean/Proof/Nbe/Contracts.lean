import Proof.Nbe.Lookup
import Proof.Nbe.Use
import Proof.Nbe.TermStore
import Proof.Nbe.SpineMetadata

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
that fit the world, spine metadata, and the universe-store invariant. -/
structure StoreInv (W : World) (R : Rd) : Prop where
  extended : ExtendedOK R
  classes : ∀ v n l c sp, R.slotVal v = some (.Neutral (.Const n l c) sp) → W.ClassFits n c
  spines : SpineMetadata R.s.spines
  /-- Canonical zero and readable, topologically ordered universe storage.
  Preservation is supplied by the constructor and substitution specifications in `Proof/Levels`. -/
  universes : Levels.UniversesWF R.names R.s.u
  /-- A string value retains a frozen string-literal term. -/
  strings : ∀ v e, R.slotVal v = some (.Str e) → ∃ s, W.node e = some (.Str s)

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
  termStore : TermViewWF W en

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

/-- A positive spine comparison derives conversion under its matching-head premise. -/
def SpineContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.V → Result (core.result.Result Bool error_ast.Error × nbe.Engine)) : Prop :=
  ∀ self x y out, f self x y = ok out →
    ∀ G Δ hx ex hy ey, Inv W G Δ names self →
      ReadsVal (Rd.ofEngine names self) x (.neutral hx ex) →
      ReadsVal (Rd.ofEngine names self) y (.neutral hy ey) →
      (CVal.neutral hx ex).Below Δ.depth → (CVal.neutral hy ey).Below Δ.depth →
      G.UsableVal Δ x → G.UsableVal Δ y → SameHead hx hy →
      EnginePost W names G Δ self out (fun d g _ b => b = true →
        AtOrigin g (G.pairOrigin x y) d fun d' => ConvD W d' (.neutral hx ex) (.neutral hy ey))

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

/-- Conversion of a successor pair implies conversion of the original pair,
even after the local table grows. -/
def ConvTransfer (W : World) (T : LocalTable) (o : LocalOrigin) (a b a' b' : CVal) : Prop :=
  ∀ T', LocalTable.Grows T T' → ∀ Δ, Δ.Current T' → o.Allows Δ →
    ConvD W Δ a' b' → ConvD W Δ a b

/-- A conversion step either certifies its positive verdict, or supplies a
scoped, usable successor pair with a persistent conversion continuation. -/
def ConvStepOut (W : World) (key : Nat → Prop) (o : LocalOrigin) (a b : CVal)
    (Δ : Ctx) (G : Ghost) (R : Rd) : nbe.Step → Prop
  | .Done verdict => verdict = true → AtOrigin G o Δ fun Δ'' => ConvD W Δ'' a b
  | .Next x y => ∃ a' b', ReadsVal R x a' ∧ ReadsVal R y b' ∧
      ScopedBy key a' ∧ ScopedBy key b' ∧
      UsableBy o (G.handles.val x) ∧ UsableBy o (G.handles.val y) ∧
      ConvTransfer W G.locals o a b a' b'

/-- A conversion transition preserves the evaluator invariant and certifies
both final verdicts and the continuation represented by a successor pair. -/
def ConvStepContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.V →
      Result (core.result.Result nbe.Step error_ast.Error × nbe.Engine)) : Prop :=
  ∀ self x y out, f self x y = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x a →
      ReadsVal (Rd.ofEngine names self) y b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ x → G.UsableVal Δ y →
      EnginePost W names G Δ self out
        (ConvStepOut W (fun d => a.Below d ∧ b.Below d) (G.pairOrigin x y) a b)

/-- Budgeted congruence certifies every positive result and preserves the evaluator. -/
def CongruentContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.V → U32 →
      Result (core.result.Result Bool error_ast.Error × nbe.Engine × U32)) : Prop :=
  ∀ self x y budget out, f self x y budget = ok out →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x a →
      ReadsVal (Rd.ofEngine names self) y b → a.Below Δ.depth → b.Below Δ.depth →
      G.UsableVal Δ x → G.UsableVal Δ y →
      EnginePost W names G Δ self (out.1, out.2.1) (fun Δ' G' _ result => result = true →
        AtOrigin G' (G.pairOrigin x y) Δ' fun Δ'' => Derives W Δ'' (.cong a b))

/-- The congruence continuation applies or instantiates its two captured
binders at one argument, and compares the resulting codes. -/
def CongruentClosureContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine.congruent_step.closure → (nbe.Engine × nbe.V) →
      Result (core.result.Result Bool error_ast.Error × nbe.Engine × nbe.Engine.congruent_step.closure)) : Prop :=
  ∀ useApply p q budget self x out, f (useApply, p, q, budget) (self, x) = ok out →
    ∀ G Δ P Q a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p P →
      ReadsVal (Rd.ofEngine names self) q Q → ReadsVal (Rd.ofEngine names self) x a →
      P.Below Δ.depth → Q.Below Δ.depth → a.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ q → G.UsableVal Δ x →
      EnginePost W names G Δ self (out.1, out.2.1) (fun Δ' G' _ result => result = true →
        AtOrigin G' ((G.pairOrigin p q).join (G.handles.val x)) Δ' fun Δ'' =>
          ∃ B C, Derives W Δ'' (if useApply then .apply P a B else .inst P a B) ∧
            Derives W Δ'' (if useApply then .apply Q a C else .inst Q a C) ∧
            Derives W Δ'' (.cong B C))

/-- The congruence binder compares bodies at the rigid variable at the caller's
 depth and restores that depth on every return. -/
def UnderCongruentContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.Engine.congruent_step.closure →
      Result (core.result.Result Bool error_ast.Error × nbe.Engine × nbe.Engine.congruent_step.closure)) : Prop :=
  ∀ self dom useApply p q budget out, f self dom (useApply, p, q, budget) = ok out →
    ∀ G Δ P Q D, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p P →
      ReadsVal (Rd.ofEngine names self) q Q → ReadsVal (Rd.ofEngine names self) dom D →
      P.Below Δ.depth → Q.Below Δ.depth → D.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ q → G.UsableVal Δ dom →
      EnginePost W names G Δ self (out.1, out.2.1) (fun Δ' G' _ result => result = true →
        AtOrigin G' ((G.pairOrigin p q).join (G.handles.val dom)) Δ' fun Δ'' =>
          ∃ B C, Derives W Δ'' (if useApply then .apply P (.rigidVar Δ.depth D) B else .inst P (.rigidVar Δ.depth D) B) ∧
            Derives W Δ'' (if useApply then .apply Q (.rigidVar Δ.depth D) C else .inst Q (.rigidVar Δ.depth D) C) ∧
            Derives W Δ'' (.cong B C))

/-- A comparison-cache entry with conversion evidence at its pair's origin. -/
def ConversionKey (W : World) (G : Ghost) (R : Rd) (key : U64) : Prop :=
  ∃ x y a b, (key.val = x.val * 2 ^ 32 + y.val ∨ key.val = y.val * 2 ^ 32 + x.val) ∧
    ReadsVal R x a ∧ ReadsVal R y b ∧ Evidence W G.locals (G.pairOrigin x y) (.conv a b)

/-- Every visited cache key is justified by its own pair's conversion. -/
def ConversionBatch (W : World) (G : Ghost) (R : Rd) (keys : List U64) : Prop :=
  ∀ key ∈ keys, ConversionKey W G R key

/-- Conversion of the current pair justifies every comparison awaiting a verdict. -/
def PendingConversions (W : World) (G : Ghost) (R : Rd) (o : LocalOrigin)
    (a b : CVal) (keys : List U64) : Prop :=
  ∀ G' R', GhostExtends G G' R → StoreExtends R R' →
    Evidence W G'.locals o (.conv a b) → ConversionBatch W G' R' keys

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
  | (.app a, .app b) => ConvD W Δ a b
  | (.proj n i, .proj m j) => n = m ∧ i = j
  | _ => False

/-- Every remaining elimination pair has a positive comparison. -/
def ElimPairsD (W : World) (Δ : Ctx) : List (CElim × CElim) → Prop
  | [] => True
  | c :: cs => ElimPairD W Δ c ∧ ElimPairsD W Δ cs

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

def under01Boolcongruent_stepclosure (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  UnderCongruentContract W names (Proof.Core.under01Boolcongruent_stepclosure fs)
def congruent_step_closure_call_once (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  CongruentClosureContract W names
    (Proof.Core.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolError.call_once fs)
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
          (result = true → AtOrigin G' (G.pairOrigin curX curY) Δ' fun Δ'' => ConvD W Δ'' a b) ∧
          ∀ en u v keys verdict, out = .inl (en, u, v, keys, verdict) → verdict = true →
            ConversionBatch W G' R keys.data.val)
def conv_closure_call_once (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ConvStepContract W names (fun self x y =>
    Proof.Core.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepError.call_once fs (x, y) self)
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
    Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolError.call_once fs
      (p, q) (self, x) = ok out →
    ∀ G Δ P Q a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p P →
      ReadsVal (Rd.ofEngine names self) q Q → ReadsVal (Rd.ofEngine names self) x a →
      P.Below Δ.depth → Q.Below Δ.depth → a.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ q → G.UsableVal Δ x → IsLam P → IsLam Q →
      EnginePost W names G Δ self out (fun Δ' G' _ r => r = true →
        AtOrigin G' ((G.pairOrigin p q).join (G.handles.val x)) Δ' fun Δ'' =>
          ∃ B C, Derives W Δ'' (.apply P a B) ∧ Derives W Δ'' (.apply Q a C) ∧
            Derives W Δ'' (.lamBodies P Q a B C) ∧ ConvD W Δ'' B C)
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
    Proof.Core.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolError.call_once fs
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
            ConvD W Δ'' TL TC ∧ ConvD W Δ'' B C)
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
def is_prop_type_closure_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
def is_prop_type_closure_closure_call_once (_W : World)
    (_names : verified_arena.Arena env.NameKey) (_fs : Proof.Core.Functions) : Prop := True
/-- Static proof hints only refuse conversion; callers need preservation of
  the invariant, rather than evidence for a positive hint. -/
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
    Proof.Core.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureError.call_once fs (p, k) (self, x) = ok out →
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
    Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolError.call_once fs
      (p, q) (self, x) = ok out →
    ∀ G Δ P Q a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p P →
      ReadsVal (Rd.ofEngine names self) q Q → ReadsVal (Rd.ofEngine names self) x a →
      P.Below Δ.depth → Q.Below Δ.depth → a.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ q → G.UsableVal Δ x →
      EnginePost W names G Δ self out (fun Δ' G' _ r => r = true →
        AtOrigin G' ((G.pairOrigin p q).join (G.handles.val x)) Δ' fun Δ'' =>
          ∃ B C, InstD W Δ'' P a B ∧ InstD W Δ'' Q a C ∧ ConvD W Δ'' B C)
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

set_option synthInstance.maxSize 1000000000 in
theorem coreSpec_admissible (W : World) (names : verified_arena.Arena env.NameKey) :
    admissible (CoreSpec W names) := by
  unfold CoreSpec
  apply admissible_and
  · exact Proof.Core.under01Boolcongruent_stepclosure.admissible (UnderCongruentContract W names)
      (by unfold UnderCongruentContract; admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolError.call_once.admissible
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
          (result = true → AtOrigin G' (G.pairOrigin curX curY) Δ' fun Δ'' => ConvD W Δ'' a b) ∧
          ∀ en u v keys verdict, out = .inl (en, u, v, keys, verdict) → verdict = true →
            ConversionBatch W G' R keys.data.val))
      (by admissible_ok_imp)
  apply admissible_and
  · exact Proof.Core.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepError.call_once.admissible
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
  · exact Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolError.call_once.admissible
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
            Derives W Δ'' (.lamBodies P Q a B C) ∧ ConvD W Δ'' B C))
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
  · exact Proof.Core.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolError.call_once.admissible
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
            ConvD W Δ'' TL TC ∧ ConvD W Δ'' B C))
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
  · exact admissible_const_true
  apply admissible_and
  · exact admissible_const_true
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
  · exact Proof.Core.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureError.call_once.admissible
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
  · exact Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolError.call_once.admissible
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
          ∃ B C, InstD W Δ'' P a B ∧ InstD W Δ'' Q a C ∧ ConvD W Δ'' B C))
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
