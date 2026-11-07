import Proof.Nbe.Code
import Proof.Nbe.IORel

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- What a declaration contributes to evaluation and inference. -/
structure DeclInfo where
  params : List ConLeche.Name
  ty : Std.U32
  /-- Neither unsafe nor partial. -/
  safe : Bool
  /-- For a constructor: its inductive type and parameter count. -/
  ctor : Option (Std.U32 × Nat)

/-- A declaration world: the frozen term storage, declaration lookups, the
known constants, and the judgments other packages specify: weak head
normalization, conversion of types, projection typing, and the full check
of a string literal's constructor form. -/
structure World where
  node : Std.U32 → Option expr_ast.Node
  level : Std.U32 → Option Lvl
  decl : Std.U32 → Option DeclInfo
  cls : Std.U32 → nbe.Class
  nat : Option Std.U32
  natSucc : Option Std.U32
  string : Option Std.U32
  whnf : CVal → CVal → Prop
  conv : CVal → CVal → Prop
  projType : Grade → CVal → CVal → Std.U32 → Nat → CVal → Prop
  strChecked : Std.U32 → Prop

namespace World

/-- A constant term's universe arguments. -/
def args (W : World) (us : expr_ast.universe_args.UniverseArgs) : Option (List Lvl) :=
  (Spec.universeIds us).mapM W.level

/-- The type of natural number literals, as a value. -/
def natTy (W : World) (n : Std.U32) : CVal := .neutral (.const n [] (W.cls n)) []

end World

/-- A term-level local: the store's local and its recorded type and value. -/
structure LocalCode where
  id : Nat
  ty : CVal
  value : Option Std.U32

/-- The local `index` as a value. -/
def LocalCode.code (l : LocalCode) (index : Nat) : CVal :=
  .neutral (.loc l.id index l.ty l.value) []

/-- The checking frame: the depth of the next fresh variable, the universe
parameters in scope and the identity of that checking scope, and the
term-level locals. -/
structure Ctx where
  depth : Nat
  params : List ConLeche.Name
  scope : Nat
  locals : Nat → Option LocalCode
  context : Nat

/-- The local context in which a dependent value is created. Its typed
local declarations persist when more locals are appended. -/
structure LocalContext where
  id : Nat
  locals : Nat → Option LocalCode

/-- The local-context snapshot of a checking frame. -/
def Ctx.localContext (Δ : Ctx) : LocalContext := ⟨Δ.context, Δ.locals⟩

/-- A local context has the same identity and preserves every local already
declared in the earlier context. -/
def LocalContext.Extends (c c' : LocalContext) : Prop :=
  c'.id = c.id ∧ ∀ i l, c.locals i = some l → c'.locals i = some l

/-- The origin of a reading: independent of term-level locals, or dependent
on one creation-time local context. Origins belong to value identities,
so identical structural codes may have different origins. -/
inductive LocalOrigin where
  | independent
  | dependent (creation : LocalContext)

/-- A frame can use an independent reading in every context and a dependent
reading only in an extension of its creation-time local context. -/
def LocalOrigin.Allows : LocalOrigin → Ctx → Prop
  | .independent, _ => True
  | .dependent c, Δ => c.Extends Δ.localContext

/-- The frame under one more binder. -/
def Ctx.under (Δ : Ctx) : Ctx := { Δ with depth := Δ.depth + 1 }

/-- The fresh variable a binder of domain `d` introduces in frame `Δ`. -/
def Ctx.fresh (Δ : Ctx) (d : CVal) : CVal := CVal.rigidVar Δ.depth d

/-- The frame with another checking scope. -/
def Ctx.rescope (Δ : Ctx) (params : List ConLeche.Name) (scope : Nat) : Ctx :=
  { Δ with params, scope }

/-- A level depends only on the universe parameters in scope. -/
def Ctx.Allows (Δ : Ctx) (u : Lvl) : Prop :=
  ∀ φ ψ : Assign, (∀ p ∈ Δ.params, φ p = ψ p) → u φ = u ψ

def Lvl.succ (u : Lvl) : Lvl := fun φ => u φ + 1

def Lvl.imax (u v : Lvl) : Lvl := fun φ => if v φ = 0 then 0 else max (u φ) (v φ)

/-- A level read under a captured environment's substitution. -/
def Lvl.under (σ : CEnv) (u : Lvl) : Lvl := fun φ => u (σ.subst φ)

/-- Term `e` mentions de Bruijn index `i`. -/
inductive Mentions (W : World) : Std.U32 → Nat → Prop
  | bound {e i} : W.node e = some (.Bound i) → Mentions W e i.val
  | appF {e f a i} : W.node e = some (.App f a) → Mentions W f i → Mentions W e i
  | appA {e f a i} : W.node e = some (.App f a) → Mentions W a i → Mentions W e i
  | lamD {e d b i} : W.node e = some (.Lam d b) → Mentions W d i → Mentions W e i
  | lamB {e d b i} : W.node e = some (.Lam d b) → Mentions W b (i + 1) → Mentions W e i
  | piD {e d b i} : W.node e = some (.Pi d b) → Mentions W d i → Mentions W e i
  | piB {e d b i} : W.node e = some (.Pi d b) → Mentions W b (i + 1) → Mentions W e i
  | letT {e t v b i} : W.node e = some (.Let t v b) → Mentions W t i → Mentions W e i
  | letV {e t v b i} : W.node e = some (.Let t v b) → Mentions W v i → Mentions W e i
  | letB {e t v b i} : W.node e = some (.Let t v b) → Mentions W b (i + 1) → Mentions W e i
  | proj {e n f s i} : W.node e = some (.Proj n f s) → Mentions W s i → Mentions W e i

/-- Term `e` is stored and does not mention index `i`. -/
inductive Avoids (W : World) : Std.U32 → Nat → Prop
  | bound {e j i} : W.node e = some (.Bound j) → j.val ≠ i → Avoids W e i
  | free {e j i} : W.node e = some (.Free j) → Avoids W e i
  | sort {e l i} : W.node e = some (.Sort l) → Avoids W e i
  | const {e n us i} : W.node e = some (.Const n us) → Avoids W e i
  | nat {e b i} : W.node e = some (.Nat b) → Avoids W e i
  | str {e s i} : W.node e = some (.Str s) → Avoids W e i
  | app {e f a i} : W.node e = some (.App f a) → Avoids W f i → Avoids W a i → Avoids W e i
  | lam {e d b i} : W.node e = some (.Lam d b) → Avoids W d i → Avoids W b (i + 1) →
      Avoids W e i
  | pi {e d b i} : W.node e = some (.Pi d b) → Avoids W d i → Avoids W b (i + 1) →
      Avoids W e i
  | letE {e t v b i} : W.node e = some (.Let t v b) → Avoids W t i → Avoids W v i →
      Avoids W b (i + 1) → Avoids W e i
  | proj {e n f s i} : W.node e = some (.Proj n f s) → Avoids W s i → Avoids W e i

/-- Two captured environments agree on what term `e` can observe: the
substitution and every index it mentions. -/
def Agree (W : World) (e : Std.U32) (σ σ' : CEnv) : Prop :=
  σ.subst = σ'.subst ∧ ∀ i, Mentions W e i → σ.cell i = σ'.cell i

/-- A spine whose eliminations are all applications. -/
def NoProj (es : List CElim) : Prop := ∀ e ∈ es, ∃ a, e = .app a

/-- The successor constructor applied to a literal, which evaluation computes. -/
def SuccLit (W : World) (h : CHead) (es : List CElim) (a : CVal) : Prop :=
  ∃ n us k, W.natSucc = some n ∧ h = .const n us .Constructor ∧ es = [] ∧ a = .nat k

/-- A projection evaluation leaves neutral: the head is no constructor, the
spine already projects, or the declared constructor does not fit. -/
def ProjStuck (W : World) (h : CHead) (es : List CElim) (n : Std.U32) (i : Nat) : Prop :=
  (∀ c us, h ≠ .const c us .Constructor) ∨ ¬ NoProj es ∨
  ∃ c us d, h = .const c us .Constructor ∧ W.decl c = some d ∧
    ∀ n' p, d.ctor = some (n', p) → n' ≠ n ∨ es.length ≤ p + i

/-- Evaluation judgments: of a term under a captured environment, of an
application, and of a projection. -/
inductive EForm where
  | eval (σ : CEnv) (e : Std.U32) (v : CVal)
  | apply (f a r : CVal)
  | project (s : CVal) (n : Std.U32) (i : Nat) (r : CVal)

/-- Successful evaluation. A closure captures any environment agreeing with
the current one on the term's support; the kernel captures the pruned one. -/
inductive Evals (W : World) (Δ : Ctx) : EForm → Prop
  | bound {σ e i v} : W.node e = some (.Bound i) → σ.cell i.val = some v →
      Evals W Δ (.eval σ e v)
  | free {σ e i l} : W.node e = some (.Free i) → Δ.locals i.val = some l →
      Evals W Δ (.eval σ e (l.code i.val))
  | sort {σ e j u} : W.node e = some (.Sort j) → W.level j = some u →
      Evals W Δ (.eval σ e (.sort (u.under σ)))
  | const {σ e n us ls} : W.node e = some (.Const n us) → W.args us = some ls →
      Evals W Δ (.eval σ e (.neutral (.const n (ls.map (·.under σ)) (W.cls n)) []))
  | nat {σ e b k} : W.node e = some (.Nat b) → Spec.NatReads (alloc.sync.Arc.deref b) k →
      Evals W Δ (.eval σ e (.nat k))
  | str {σ e s} : W.node e = some (.Str s) → Evals W Δ (.eval σ e (.str e))
  | lam {σ σ' e d b} : W.node e = some (.Lam d b) → Agree W e σ σ' →
      Evals W Δ (.eval σ e (.lam d σ' b))
  | pi {σ σ' e d b} : W.node e = some (.Pi d b) → Agree W e σ σ' →
      Evals W Δ (.eval σ e (.pi d σ' b))
  | app {σ e f a F A R} : W.node e = some (.App f a) → Evals W Δ (.eval σ f F) →
      Evals W Δ (.eval σ a A) → Evals W Δ (.apply F A R) → Evals W Δ (.eval σ e R)
  | letE {σ e t v b x r} : W.node e = some (.Let t v b) → Evals W Δ (.eval σ v x) →
      Evals W Δ (.eval (σ.push x) b r) → Evals W Δ (.eval σ e r)
  | proj {σ e n i s S R} : W.node e = some (.Proj n i s) → Evals W Δ (.eval σ s S) →
      Evals W Δ (.project S n i.val R) → Evals W Δ (.eval σ e R)
  | beta {d σ b a r} : Evals W Δ (.eval (σ.push a) b r) → Evals W Δ (.apply (.lam d σ b) a r)
  | succLit {n us k} : W.natSucc = some n →
      Evals W Δ (.apply (.neutral (.const n us .Constructor) []) (.nat k) (.nat (k + 1)))
  | neutralApp {h es a} : ¬ SuccLit W h es a →
      Evals W Δ (.apply (.neutral h es) a (.neutral h (es ++ [.app a])))
  | ctorProj {c us es n i d p r} : W.decl c = some d → d.ctor = some (n, p) → NoProj es →
      es[p + i]? = some (.app r) →
      Evals W Δ (.project (.neutral (.const c us .Constructor) es) n i r)
  | neutralProj {h es n i} : ProjStuck W h es n i →
      Evals W Δ (.project (.neutral h es) n i (.neutral h (es ++ [.proj n i])))

abbrev EvalD (W : World) (Δ : Ctx) (σ : CEnv) (e : Std.U32) (v : CVal) : Prop :=
  Evals W Δ (.eval σ e v)

/-- A value is a Π or a lambda's type. -/
def IsPi : CVal → Prop
  | .pi .. | .lamType .. => True
  | _ => False

/-- The domain of a Π view: a Π evaluates its domain term, a lambda's type stores its domain. -/
def PiDom (W : World) (Δ : Ctx) : CVal → CVal → Prop
  | .pi d σ _, D => EvalD W Δ σ d D
  | .lamType d _ _, D => D = d
  | _, _ => False

/-- The body of a Π view mentions its bound variable. -/
def PiUses (W : World) : CVal → Prop
  | .pi _ _ b | .lamType _ _ b => Mentions W b 0
  | _ => False

/-- The body of a Π view does not mention its bound variable. -/
def PiAvoids (W : World) : CVal → Prop
  | .pi _ _ b | .lamType _ _ b => Avoids W b 0
  | _ => False

/-- A type's weak head normal form is a sort. -/
def SortOf (W : World) (T : CVal) (u : Lvl) : Prop := W.whnf T (.sort u)

/-- A neutral value extended by one elimination. -/
def CVal.snoc : CVal → CElim → CVal
  | .neutral h es, e => .neutral h (es ++ [e])
  | v, _ => v

/-- The type of a head: a variable's or local's recorded type, or a constant's
evaluated declared type; full grade also checks the constant's use. -/
def HeadTy (W : World) (Δ : Ctx) (g : Grade) : CHead → CVal → Prop
  | .rigid _ ty, τ => τ = ty
  | .loc _ _ ty _, τ => τ = ty
  | .const n us _, τ => ∃ d, W.decl n = some d ∧ d.params.length = us.length ∧
      (g = .full → d.safe = true ∧ ∀ u ∈ us, Δ.Allows u) ∧
      EvalD W Δ (CEnv.root d.params us) d.ty τ

/-- Typing judgments, cache-free: inference of a term, the type of a value,
instantiation of a Π view, typing along a neutral spine, and the universe
level of a type. -/
inductive DForm where
  | infer (g : Grade) (σ : CEnv) (e : Std.U32) (τ : CVal)
  | vtype (g : Grade) (v τ : CVal)
  | inst (p a τ : CVal)
  | spine (g : Grade) (c T : CVal) (es : List CElim) (τ : CVal)
  | level (T : CVal) (u : Lvl)

/-- Successful typing computations. Each rule is one branch of the kernel's
inference; none consults a cache. Infer-only inference of a lambda does not
inspect its body: it returns the suspended body inference, which an actual
instantiation runs with the actual argument. Infer-only inference may return
a fully checked result, of any checking scope, as the kernel's inference
cache serves checked entries to infer-only lookups. -/
inductive Derives (W : World) : Ctx → DForm → Prop
  | bound {Δ g σ e i a τ} : W.node e = some (.Bound i) → σ.cell i.val = some a →
      Derives W Δ (.vtype g a τ) → Derives W Δ (.infer g σ e τ)
  | free {Δ g σ e i l τ} : W.node e = some (.Free i) → Δ.locals i.val = some l →
      Derives W Δ (.vtype .io (l.code i.val) τ) → Derives W Δ (.infer g σ e τ)
  | sort {Δ g σ e j u} : W.node e = some (.Sort j) → W.level j = some u →
      (g = .full → Δ.Allows (u.under σ)) →
      Derives W Δ (.infer g σ e (.sort (u.under σ).succ))
  | const {Δ g σ e n us ls τ} : W.node e = some (.Const n us) → W.args us = some ls →
      HeadTy W Δ g (.const n (ls.map (·.under σ)) (W.cls n)) τ → Derives W Δ (.infer g σ e τ)
  | natLit {Δ g σ e b n} : W.node e = some (.Nat b) → W.nat = some n →
      Derives W Δ (.infer g σ e (W.natTy n))
  | strLit {Δ g σ e s n} : W.node e = some (.Str s) → W.string = some n →
      (g = .full → W.strChecked e) → Derives W Δ (.infer g σ e (W.natTy n))
  | appIO {Δ σ e f a T P A τ} : W.node e = some (.App f a) →
      Derives W Δ (.infer .io σ f T) → W.whnf T P → IsPi P →
      ((PiUses W P ∧ EvalD W Δ σ a A) ∨ (PiAvoids W P ∧ A = .unused)) →
      Derives W Δ (.inst P A τ) → Derives W Δ (.infer .io σ e τ)
  | appFull {Δ σ e f a T P D ta A τ} : W.node e = some (.App f a) →
      Derives W Δ (.infer .full σ f T) → W.whnf T P → IsPi P → PiDom W Δ P D →
      Derives W Δ (.infer .full σ a ta) → W.conv D ta →
      ((PiUses W P ∧ EvalD W Δ σ a A) ∨ (PiAvoids W P ∧ A = .unused)) →
      Derives W Δ (.inst P A τ) → Derives W Δ (.infer .full σ e τ)
  | lamIO {Δ σ σ' e dom body d} : W.node e = some (.Lam dom body) →
      EvalD W Δ σ dom d → Agree W e σ σ' → Derives W Δ (.infer .io σ e (.lamType d σ' body))
  | lamFull {Δ σ σ' e dom body dt u d bt} : W.node e = some (.Lam dom body) →
      Derives W Δ (.infer .full σ dom dt) → SortOf W dt u → EvalD W Δ σ dom d →
      Derives W Δ.under (.infer .full (σ.push (Δ.fresh d)) body bt) → Agree W e σ σ' →
      Derives W Δ (.infer .full σ e (.lamType d σ' body))
  | pi {Δ g σ e dom body dt u1 d bt u2} : W.node e = some (.Pi dom body) →
      Derives W Δ (.infer g σ dom dt) → SortOf W dt u1 → EvalD W Δ σ dom d →
      Derives W Δ.under (.infer g (σ.push (Δ.fresh d)) body bt) → SortOf W bt u2 →
      Derives W Δ (.infer g σ e (.sort (u1.imax u2)))
  | letIO {Δ σ e t v b x τ} : W.node e = some (.Let t v b) → EvalD W Δ σ v x →
      Derives W Δ (.infer .io (σ.push x) b τ) → Derives W Δ (.infer .io σ e τ)
  | letFull {Δ σ e t v b tt u vt tv x τ} : W.node e = some (.Let t v b) →
      Derives W Δ (.infer .full σ t tt) → SortOf W tt u → Derives W Δ (.infer .full σ v vt) →
      EvalD W Δ σ t tv → W.conv tv vt → EvalD W Δ σ v x →
      Derives W Δ (.infer .full (σ.push x) b τ) → Derives W Δ (.infer .full σ e τ)
  | proj {Δ g σ e n i s st sv τ} : W.node e = some (.Proj n i s) →
      Derives W Δ (.infer g σ s st) → EvalD W Δ σ s sv → W.projType g sv st n i.val τ →
      Derives W Δ (.infer g σ e τ)
  | ioOfFull {Δ σ e τ ps sc} : Derives W (Δ.rescope ps sc) (.infer .full σ e τ) →
      Derives W Δ (.infer .io σ e τ)
  | vSortIO {Δ u} : Derives W Δ (.vtype .io (.sort u) (.sort u.succ))
  | vSortFull {Δ u} : Δ.Allows u → Derives W Δ (.vtype .full (.sort u) (.sort u.succ))
  | vNat {Δ g k n} : W.nat = some n → Derives W Δ (.vtype g (.nat k) (W.natTy n))
  | vStr {Δ g e n} : W.string = some n → (g = .full → W.strChecked e) →
      Derives W Δ (.vtype g (.str e) (W.natTy n))
  | vLamIO {Δ d σ b D} : EvalD W Δ σ d D → Derives W Δ (.vtype .io (.lam d σ b) (.lamType D σ b))
  | vLamFull {Δ d σ b dt u D bt} : Derives W Δ (.infer .full σ d dt) → SortOf W dt u →
      EvalD W Δ σ d D → Derives W Δ.under (.infer .full (σ.push (Δ.fresh D)) b bt) →
      Derives W Δ (.vtype .full (.lam d σ b) (.lamType D σ b))
  | vPiIO {Δ v u} : IsPi v → Derives W Δ (.level v u) → Derives W Δ (.vtype .io v (.sort u))
  | vPiFull {Δ d σ b dt u1 D bt u2} : Derives W Δ (.infer .full σ d dt) → SortOf W dt u1 →
      EvalD W Δ σ d D → Derives W Δ.under (.infer .full (σ.push (Δ.fresh D)) b bt) →
      SortOf W bt u2 → Derives W Δ (.vtype .full (.pi d σ b) (.sort (u1.imax u2)))
  | vLamTypeFull {Δ d σ b dt u1 B bt u2} : Derives W Δ (.vtype .full d dt) → SortOf W dt u1 →
      Derives W Δ.under (.inst (.lamType d σ b) (Δ.fresh d) B) →
      Derives W Δ.under (.vtype .full B bt) → SortOf W bt u2 →
      Derives W Δ (.vtype .full (.lamType d σ b) (.sort (u1.imax u2)))
  | vNeutral {Δ g h es T τ} : HeadTy W Δ g h T →
      Derives W Δ (.spine g (.neutral h []) T es τ) → Derives W Δ (.vtype g (.neutral h es) τ)
  | spineNil {Δ g c T} : Derives W Δ (.spine g c T [] T)
  | spineAppIO {Δ c T P a T' es τ} : W.whnf T P → IsPi P → Derives W Δ (.inst P a T') →
      Derives W Δ (.spine .io (c.snoc (.app a)) T' es τ) →
      Derives W Δ (.spine .io c T (.app a :: es) τ)
  | spineAppFull {Δ c T P D a ta T' es τ} : W.whnf T P → IsPi P → PiDom W Δ P D →
      Derives W Δ (.vtype .full a ta) → W.conv D ta → Derives W Δ (.inst P a T') →
      Derives W Δ (.spine .full (c.snoc (.app a)) T' es τ) →
      Derives W Δ (.spine .full c T (.app a :: es) τ)
  | spineProj {Δ g c T n i T' es τ} : W.projType g c T n i T' →
      Derives W Δ (.spine g (c.snoc (.proj n i)) T' es τ) →
      Derives W Δ (.spine g c T (.proj n i :: es) τ)
  | instPi {Δ d σ b a τ} : EvalD W Δ (σ.push a) b τ → Derives W Δ (.inst (.pi d σ b) a τ)
  | instLamType {Δ d σ b a τ} : Derives W Δ (.infer .io (σ.push a) b τ) →
      Derives W Δ (.inst (.lamType d σ b) a τ)
  | levelSort {Δ T u} : W.whnf T (.sort u) → Derives W Δ (.level T u.succ)
  | levelPi {Δ T P D u1 B u2} : W.whnf T P → IsPi P → PiDom W Δ P D →
      Derives W Δ (.level D u1) → Derives W Δ.under (.inst P (Δ.fresh D) B) →
      Derives W Δ.under (.level B u2) → Derives W Δ (.level T (u1.imax u2))
  | levelNeutral {Δ T h es S u} : W.whnf T (.neutral h es) →
      Derives W Δ (.vtype .io (.neutral h es) S) → SortOf W S u → Derives W Δ (.level T u)

abbrev InferD (W : World) (Δ : Ctx) (g : Grade) (σ : CEnv) (e : Std.U32) (τ : CVal) : Prop :=
  Derives W Δ (.infer g σ e τ)

abbrev VTypeD (W : World) (Δ : Ctx) (g : Grade) (v τ : CVal) : Prop :=
  Derives W Δ (.vtype g v τ)

abbrev InstD (W : World) (Δ : Ctx) (p a τ : CVal) : Prop :=
  Derives W Δ (.inst p a τ)

end Kernel.Proof.Nbe
