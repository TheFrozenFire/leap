import Proof.Nbe.Code
import Proof.Nbe.TagVariant
import Proof.Nbe.IORel
import Proof.Terms.Mask

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! ## Declaration worlds -/

/-- A stored declaration as the evaluation, reduction and typing rules read it:
its universe parameters as structural names, its type term, its kind with all
package metadata (definition body and hints; inductive parameter, index and
constructor lists; constructor parent, parameter and field counts; recursor
counts, rules, K flag and parent; quotient kind), and its safety flags. -/
structure DeclInfo where
  params : List ConLeche.Name
  ty : Std.U32
  kind : env.Kind
  unsafe_ : Bool
  partial_ : Bool

/-- Neither unsafe nor partial. -/
def DeclInfo.Safe (d : DeclInfo) : Prop := d.unsafe_ = false ∧ d.partial_ = false

/-- The evaluation class of a declaration lookup, as the kernel's `class` computes it. -/
def classOf : Option DeclInfo → nbe.Class
  | some d => match d.kind with
    | .Definition .. => .Definition
    | .Inductive .. => .Inductive
    | .Constructor .. => .Constructor
    | .Recursor .. => .Recursor
    | .Quot k => if k = "lift" then .QuotLift else if k = "ind" then .QuotInd
        else if k = "ctor" then .QuotMk else .Opaque
    | _ => .Opaque
  | none => .Opaque

/-- A declaration world: the frozen term storage, its universe levels, the
declaration lookup, the engine's known constants, the native operation a
constant's name identifies, and the native gate. `authorized` is abstract: the
installer relates it to the kernel's `native::authorized`, and the native
package proves the semantic fact it licenses. `terms` and `environment` are the
engine's term storage and declaration environment the world is read from; the
judgments read only the other fields. -/
structure World where
  node : Std.U32 → Option expr_ast.Node
  level : Std.U32 → Option Lvl
  decl : Std.U32 → Option DeclInfo
  known : nbe.Known
  natOp : Std.U32 → Option nbe.NatOp
  authorized : Std.U32 → Prop
  terms : term.Terms
  environment : env.Environment

namespace World

/-- The current evaluation class of a constant. -/
def cls (W : World) (n : Std.U32) : nbe.Class := classOf (W.decl n)

/-- A recorded class fits the world: it is the constant's current class, or
the class of a constant evaluated before its declaration. A recorded class
only gates reductions; it never changes a code's meaning. -/
def ClassFits (W : World) (n : Std.U32) (c : nbe.Class) : Prop := c = W.cls n ∨ c = .Opaque

/-- A constant term's universe arguments. -/
def args (W : World) (us : expr_ast.universe_args.UniverseArgs) : Option (List Lvl) :=
  (Spec.universeIds us).mapM W.level

/-- A known constant that is declared, as the kernel's `known` requires. -/
def Known (W : World) (k : Option Std.U32) (n : Std.U32) : Prop := k = some n ∧ (W.decl n).isSome

/-- The class gate of a reduction: the constant's current class, which enables reduction. -/
def ClassIs (W : World) (n : Std.U32) (c : nbe.Class) : Prop := W.cls n = c ∧ c ≠ .Opaque

/-- Constant `n` at universe arguments `us` as a value, with a fitting class. -/
def Named (W : World) (n : Std.U32) (us : List Lvl) (v : CVal) : Prop :=
  ∃ c, W.ClassFits n c ∧ v = .neutral (.const n us c) []

end World

/-- The zero universe level. -/
def Lvl.zero : Lvl := fun _ => 0

/-- A level positive at every assignment. -/
def Lvl.Positive (u : Lvl) : Prop := ∀ φ, 0 < u φ

/-- A declaration's own universe parameters as levels. -/
def paramLevels (ps : List ConLeche.Name) : List Lvl := ps.map fun p φ => φ p

/-! ## Checking frames -/

/-- A term-level local: the store's local and its recorded type and value. -/
structure LocalCode where
  id : Nat
  ty : CVal
  value : Option Std.U32

/-- The local `index` as a value. -/
def LocalCode.code (l : LocalCode) (index : Nat) : CVal :=
  .neutral (.loc l.id index l.ty l.value) []

/-- The checking frame: the engine's binder depth, the universe parameters in
scope and the identity of that checking scope, the term-level locals, and the
local context they belong to. -/
structure Ctx where
  depth : Nat
  params : List ConLeche.Name
  scope : Nat
  locals : Nat → Option LocalCode
  context : Nat
  termLocals : List (Std.U32 × Option Std.U32)

/-- The locals each local context has created, by context identity and index.
A context's locals only grow, and a created local keeps its meaning. -/
abbrev LocalTable := Nat → Nat → Option LocalCode

/-- A frame is current for a local table: its locals are exactly those its
local context has created. The engine's frames are current for the ghost
table, which records every local the store creates. -/
def Ctx.Current (T : LocalTable) (Δ : Ctx) : Prop := Δ.locals = T Δ.context

/-- The origin of a reading: independent of term-level locals, or dependent on
the locals of one local context. Origins belong to value identities, so
identical structural codes may have different origins. -/
inductive LocalOrigin where
  | independent
  | dependent (context : Nat)

/-- A frame can use an independent reading in every context and a dependent
reading only in its own context. -/
def LocalOrigin.Allows : LocalOrigin → Ctx → Prop
  | .independent, _ => True
  | .dependent c, Δ => Δ.context = c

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

/-! ## Term support -/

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

/-- Term `e` is `k` nested lambdas around `b`. -/
inductive LamsTo (W : World) : Std.U32 → Nat → Std.U32 → Prop
  | zero {e} : LamsTo W e 0 e
  | succ {e d b k r} : W.node e = some (.Lam d b) → LamsTo W b k r → LamsTo W e (k + 1) r

/-- Term `e` is `k` nested Π types around `b`. -/
inductive PisTo (W : World) : Std.U32 → Nat → Std.U32 → Prop
  | zero {e} : PisTo W e 0 e
  | succ {e d b k r} : W.node e = some (.Pi d b) → PisTo W b k r → PisTo W e (k + 1) r

/-- Argument `i` of definition `n` is absent: its unfolding's lambda body and
the rest of its type after that argument never mention it. -/
def AbsentArg (W : World) (n : Std.U32) (i : Nat) : Prop :=
  ∃ d value hints k body t dom rest, W.decl n = some d ∧ d.kind = .Definition value hints ∧
    d.Safe ∧ LamsTo W value k body ∧ i < k ∧ Avoids W body (k - 1 - i) ∧ PisTo W d.ty i t ∧
    W.node t = some (.Pi dom rest) ∧ Avoids W rest 0

/-- An inductive type with no indices, one constructor and no recursion. -/
def NonrecStructure (W : World) (n : Std.U32) : Prop :=
  ∃ d np ctors reflexive nested all, W.decl n = some d ∧ d.kind = .Inductive np 0#usize ctors false reflexive nested all ∧
    ctors.val.length = 1

/-! ## Shapes of codes -/

mutual

/-- No rigid variable of a value has level `k`, including in the types of heads. -/
def CVal.Fresh (k : Nat) : CVal → Prop
  | .neutral h es => h.Fresh k ∧ CElim.FreshAll k es
  | .lam _ σ _ | .pi _ σ _ => σ.Fresh k
  | .lamType d σ _ => d.Fresh k ∧ σ.Fresh k
  | .sort _ | .nat _ | .str _ | .unused => True

def CHead.Fresh (k : Nat) : CHead → Prop
  | .rigid l ty => l ≠ k ∧ ty.Fresh k
  | .loc _ _ ty _ => ty.Fresh k
  | .const .. => True

def CElim.FreshAll (k : Nat) : List CElim → Prop
  | [] => True
  | .app a :: es => a.Fresh k ∧ CElim.FreshAll k es
  | .proj .. :: es => CElim.FreshAll k es

def CEnv.Fresh (k : Nat) : CEnv → Prop
  | .mk _ cells => CEnv.FreshCells k cells

def CEnv.FreshCells (k : Nat) : List (Option CVal) → Prop
  | [] => True
  | none :: cs => CEnv.FreshCells k cs
  | some a :: cs => a.Fresh k ∧ CEnv.FreshCells k cs

end

/-! ## Scoping of codes

A binder introduces its rigid variable above every rigid variable it meets
(`Below`): the kernel binds at its current depth. -/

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

/-- A spine whose eliminations are all applications. -/
def NoProj (es : List CElim) : Prop := ∀ e ∈ es, ∃ a, e = .app a

/-- The arguments of an application-only spine. -/
def appArgs : List CElim → Option (List CVal)
  | [] => some []
  | .app a :: es => (appArgs es).map (a :: ·)
  | .proj .. :: _ => none

/-- The arguments before a spine's first projection, and the rest of the spine. -/
def leadingArgs : List CElim → List CVal × List CElim
  | [] => ([], [])
  | .app a :: es => ((leadingArgs es).1.cons a, (leadingArgs es).2)
  | es@(.proj .. :: _) => ([], es)

/-- Arguments as application eliminations. -/
def appElims (args : List CVal) : List CElim := args.map .app

/-- A neutral value extended by one elimination. -/
def CVal.snoc : CVal → CElim → CVal
  | .neutral h es, e => .neutral h (es ++ [e])
  | v, _ => v

/-- The successor constructor applied to a literal, which evaluation computes. -/
def SuccLit (W : World) (h : CHead) (es : List CElim) (a : CVal) : Prop :=
  ∃ n us k, W.known.nat_succ = some n ∧ h = .const n us .Constructor ∧ es = [] ∧ a = .nat k

/-- A projection evaluation leaves neutral: the head is no constructor, the
spine already projects, or the declared constructor does not fit. -/
def ProjStuck (W : World) (h : CHead) (es : List CElim) (n : Std.U32) (i : Nat) : Prop :=
  (∀ c us, h ≠ .const c us .Constructor) ∨ ¬ NoProj es ∨
  ∃ c us d, h = .const c us .Constructor ∧ W.decl c = some d ∧
    ∀ n' p f, d.kind = .Constructor n' p f → n' ≠ n ∨ es.length ≤ p.val + i

/-- The position of a quotient eliminator's major premise. -/
def quotMajor : nbe.Class → Nat
  | .QuotLift => 5
  | _ => 4

/-- A value is a Π or a lambda's type. -/
def IsPi : CVal → Prop
  | .pi .. | .lamType .. => True
  | _ => False

/-- A value is a neutral: the stronger infer-only clause applies to it. -/
def CVal.IsNeutral : CVal → Prop
  | .neutral .. => True
  | _ => False

/-- A value is a lambda. -/
def IsLam : CVal → Prop
  | .lam .. => True
  | _ => False

/-- A value is a sort or a function type. -/
def IsTypeV : CVal → Prop
  | .sort _ | .pi .. | .lamType .. => True
  | _ => False

/-- A value is a sort, a function type or a literal, none of which is a proof. -/
def IsTypeOrLit : CVal → Prop
  | .sort _ | .pi .. | .lamType .. | .nat _ | .str _ => True
  | _ => False

/-- A value is headed by a constructor. -/
def IsCtorV : CVal → Prop
  | .neutral (.const _ _ .Constructor) _ => True
  | _ => False

/-- A neutral the kernel may reduce: a definition, recursor or quotient
eliminator by its recorded class, or a let-bound local. -/
def Reducible : CVal → Prop
  | .neutral (.const _ _ c) _ =>
      c = .Definition ∨ c = .Recursor ∨ c = .QuotLift ∨ c = .QuotInd
  | .neutral (.loc _ _ _ v) _ => v.isSome
  | _ => False

/-- The conservative variable mask computed from stored syntax, including saturation. -/
inductive VariableMask (W : World) : Std.U32 → BitVec 64 → Prop
  | bound {e j} : W.node e = some (.Bound j) →
      VariableMask W e (if j.val < 64 then 1#64 <<< j.val else -1)
  | free {e j} : W.node e = some (.Free j) → VariableMask W e 0
  | sort {e j} : W.node e = some (.Sort j) → VariableMask W e 0
  | const {e n us} : W.node e = some (.Const n us) → VariableMask W e 0
  | nat {e n} : W.node e = some (.Nat n) → VariableMask W e 0
  | str {e s} : W.node e = some (.Str s) → VariableMask W e 0
  | app {e f a fm am} : W.node e = some (.App f a) →
      VariableMask W f fm → VariableMask W a am → VariableMask W e (Terms.joinMask fm am)
  | lam {e d b dm bm} : W.node e = some (.Lam d b) →
      VariableMask W d dm → VariableMask W b bm →
      VariableMask W e (Terms.joinMask dm (Terms.underMask bm))
  | pi {e d b dm bm} : W.node e = some (.Pi d b) →
      VariableMask W d dm → VariableMask W b bm →
      VariableMask W e (Terms.joinMask dm (Terms.underMask bm))
  | letE {e t v b tm vm bm} : W.node e = some (.Let t v b) →
      VariableMask W t tm → VariableMask W v vm → VariableMask W b bm →
      VariableMask W e (Terms.joinMask (Terms.joinMask tm vm) (Terms.underMask bm))
  | proj {e n i a m} : W.node e = some (.Proj n i a) → VariableMask W a m → VariableMask W e m

/-- The binder may be used: a nonsaturated mask certifies occurrence, while a saturated mask supplies no occurrence claim. -/
def PiUses (W : World) : CVal → Prop
  | .pi _ _ b | .lamType _ _ b => ∃ m, VariableMask W b m ∧ (m = -1 ∨ Mentions W b 0)
  | _ => False

/-- The body of a Π view does not mention its bound variable. -/
def PiAvoids (W : World) : CVal → Prop
  | .pi _ _ b | .lamType _ _ b => Avoids W b 0
  | _ => False

/-- Heads conversion identifies: constants by name and universe arguments,
whatever their recorded classes, and other heads by identity. -/
def SameHead (h h' : CHead) : Prop :=
  match h, h' with
  | .const a la _, .const b lb _ => a = b ∧ la = lb
  | _, _ => h = h'

/-- Two closures of the same terms whose environments agree on what their
domain and body mention. -/
def SameClosure (W : World) (x y : CVal) : Prop :=
  ∃ d b σ σ', ((x = .lam d σ b ∧ y = .lam d σ' b) ∨ (x = .pi d σ b ∧ y = .pi d σ' b)) ∧
    (W.node d).isSome ∧ (W.node b).isSome ∧ σ.subst = σ'.subst ∧ (∀ i, Mentions W d i → σ.cell i = σ'.cell i) ∧
    (∀ i, Mentions W b (i + 1) → σ.cell i = σ'.cell i)

/-- The predecessor conversion compares: of a positive literal, or the argument
of the successor constructor. -/
def natPred (W : World) : CVal → Option CVal
  | .nat (k + 1) => some (.nat k)
  | .neutral (.const c _ .Constructor) [.app a] => if W.known.nat_succ = some c then some a else none
  | _ => none

/-- Zero, as a literal or the zero constructor. -/
def NatZero (W : World) : CVal → Prop
  | .nat k => k = 0
  | .neutral (.const c _ .Constructor) [] => W.known.nat_zero = some c
  | _ => False

/-- A literal as a constructor application, for iota reduction and conversion. -/
def NatCtor (W : World) : Nat → CVal → Prop
  | 0, c => ∃ z, W.Known W.known.nat_zero z ∧ W.Named z [] c
  | k + 1, c => ∃ s cl, W.Known W.known.nat_succ s ∧ W.ClassFits s cl ∧
      c = .neutral (.const s [] cl) [.app (.nat k)]

/-- The result of a native operation on two literals, computed with the BigUint
model; `pow` and `shiftLeft` decline exponents beyond their limits. -/
def NativeResult (W : World) : nbe.NatOp → Nat → Nat → CVal → Prop
  | .Add, a, b, r => r = .nat (a + b)
  | .Sub, a, b, r => r = .nat (a - b)
  | .Mul, a, b, r => r = .nat (a * b)
  | .Pow, a, b, r => b ≤ 2 ^ 24 ∧ r = .nat (a ^ b)
  | .Div, a, b, r => r = .nat (a / b)
  | .Mod, a, b, r => r = .nat (a % b)
  | .Gcd, a, b, r => r = .nat (Nat.gcd a b)
  | .Beq, a, b, r => ∃ k, W.Known (if a = b then W.known.bool_true else W.known.bool_false) k ∧
      W.Named k [] r
  | .Ble, a, b, r => ∃ k, W.Known (if a ≤ b then W.known.bool_true else W.known.bool_false) k ∧
      W.Named k [] r
  | .Land, a, b, r => r = .nat (a &&& b)
  | .Lor, a, b, r => r = .nat (a ||| b)
  | .Xor, a, b, r => r = .nat (a ^^^ b)
  | .ShiftLeft, a, b, r => (a = 0 ∧ r = .nat 0) ∨ (a ≠ 0 ∧ b ≤ 2 ^ 26 ∧ r = .nat (a <<< b))
  | .ShiftRight, a, b, r => r = .nat (a >>> b)

/-! ## The judgments -/

/-- The judgments of the evaluator, as one family: evaluation, application and
projection; weak head reduction and its rules; conversion and structural
congruence; inference, value typing, instantiation, spine typing, universe
levels, the proposition test and projection typing; and the auxiliary checks
the reduction and conversion rules perform. -/
inductive Form where
  | eval (σ : CEnv) (e : Std.U32) (v : CVal)
  | apply (f a r : CVal)
  | applyElims (f : CVal) (es : List CElim) (r : CVal)
  | project (s : CVal) (n : Std.U32) (i : Nat) (r : CVal)
  | strList (check : Bool) (chars : List Char) (r : CVal)
  | strCtor (s r : CVal)
  | stringType (g : Grade) (s τ : CVal)
  | asNat (v : CVal) (n : Nat)
  | whnf (v r : CVal)
  | step (v r : CVal)
  | iotaK (k : Bool) (induct : Std.U32) (np : Nat) (m m' : CVal)
  | iotaEta (induct : Std.U32) (m m' : CVal)
  | iotaLit (m m' : CVal)
  | iotaCheck (k : Bool) (n : Std.U32) (us : List Lvl) (pre : List CVal) (m : CVal)
  | quotCheck (n : Std.U32) (us : List Lvl) (pre : List CVal) (m : CVal)
  | kCtor (induct : Std.U32) (np : Nat) (m c : CVal)
  | structEta (induct : Std.U32) (m r : CVal)
  | etaProp (ty : CVal) (induct : Std.U32) (us : List Lvl) (targs : List CVal)
  | etaFields (m : CVal) (induct : Std.U32) (f fields : Nat) (acc r : CVal)
  | proofOnly (induct : Std.U32) (us : List Lvl) (targs : List CVal)
  | fieldsProofs (T : CVal)
  | instMany (T : CVal) (args : List CVal) (R : CVal)
  | majorPremise (n : Std.U32) (us : List Lvl) (pre : List CVal) (D : CVal)
  | sameFamily (actual expected : CVal)
  | convArgs (xs ys : List CVal)
  | conv (x y : CVal)
  | lamBodies (x y v bx by' : CVal)
  | cong (x y : CVal)
  | congElims (xs ys : List CElim)
  | spines (h : CHead) (xs ys : List CElim)
  | sigArg (n : Std.U32) (k : Nat)
  | teleArg (T : CVal) (j k : Nat)
  | etaConv (x y : CVal)
  | etaConvFields (x : CVal) (induct : Std.U32) (f : Nat) (args : List CVal)
  | dom (v D : CVal)
  | constType (n : Std.U32) (us : List Lvl) (T : CVal)
  | headTy (g : Grade) (h : CHead) (τ : CVal)
  | infer (g : Grade) (σ : CEnv) (e : Std.U32) (τ : CVal)
  | vtype (g : Grade) (v τ : CVal)
  | inst (p a τ : CVal)
  | spine (g : Grade) (c T : CVal) (es : List CElim) (τ : CVal)
  | level (T : CVal) (u : Lvl)
  | isProp (T : CVal) (b : Bool)
  | propGuard (prop : Bool) (D : CVal)
  | projProp (g : Grade) (st : CVal) (prop : Bool)
  | projType (g : Grade) (s st : CVal) (n : Std.U32) (i : Nat) (τ : CVal)
  | projFields (s : CVal) (n : Std.U32) (prop : Bool) (f i : Nat) (T R : CVal)

/-- Successful computations of the evaluator, cache-free and syntax-directed:
each rule is one branch of the kernel that returns a result, with exactly the
checks that branch performs before it returns, and with the premises of its
recursive calls. A binder introduces a rigid variable at a level above every
rigid variable of the values it meets, as the kernel binds at its depth. Recorded constant
classes gate reductions only where the world's declaration agrees with them.
Evaluation, reduction and conversion results are memoised across checking
scopes, so the full checks they perform (iota and quotient inhabitation, lambda
and eta body types) may come from any checking scope, and native arithmetic
omits the kernel's closed-argument gate, which bounds cost, not meaning.
Infer-only inference of a lambda returns the suspended body inference, which
an actual instantiation runs with the actual argument; infer-only inference
may return a fully checked result of any checking scope, as the kernel's
inference cache serves checked entries to infer-only lookups. -/
inductive Derives (W : World) : Ctx → Form → Prop
  /- Evaluation. -/
  | bound {Δ σ e i v} : W.node e = some (.Bound i) → σ.cell i.val = some v →
      Derives W Δ (.eval σ e v)
  | free {Δ σ e i l} : W.node e = some (.Free i) → Δ.locals i.val = some l →
      Derives W Δ (.eval σ e (l.code i.val))
  | sort {Δ σ e j u v} : W.node e = some (.Sort j) → W.level j = some u →
      v = .sort (u.under σ) → Derives W Δ (.eval σ e v)
  | const {Δ σ e n us ls c v} : W.node e = some (.Const n us) → W.args us = some ls →
      W.ClassFits n c → v = .neutral (.const n (ls.map (·.under σ)) c) [] →
      Derives W Δ (.eval σ e v)
  | nat {Δ σ e b k} : W.node e = some (.Nat b) → Spec.NatReads (alloc.sync.Arc.deref b) k →
      Derives W Δ (.eval σ e (.nat k))
  | str {Δ σ e s} : W.node e = some (.Str s) → Derives W Δ (.eval σ e (.str e))
  | lam {Δ σ σ' e d b} : W.node e = some (.Lam d b) → Agree W e σ σ' →
      Derives W Δ (.eval σ e (.lam d σ' b))
  | pi {Δ σ σ' e d b} : W.node e = some (.Pi d b) → Agree W e σ σ' →
      Derives W Δ (.eval σ e (.pi d σ' b))
  | app {Δ σ e f a F A R} : W.node e = some (.App f a) → Derives W Δ (.eval σ f F) →
      Derives W Δ (.eval σ a A) → Derives W Δ (.apply F A R) → Derives W Δ (.eval σ e R)
  | letE {Δ σ e t v b x r} : W.node e = some (.Let t v b) → Derives W Δ (.eval σ v x) →
      Derives W Δ (.eval (σ.push x) b r) → Derives W Δ (.eval σ e r)
  | proj {Δ σ e n i s S R} : W.node e = some (.Proj n i s) → Derives W Δ (.eval σ s S) →
      Derives W Δ (.project S n i.val R) → Derives W Δ (.eval σ e R)
  | beta {Δ d σ b a r} : Derives W Δ (.eval (σ.push a) b r) →
      Derives W Δ (.apply (.lam d σ b) a r)
  | succLit {Δ n us k} : W.known.nat_succ = some n →
      Derives W Δ (.apply (.neutral (.const n us .Constructor) []) (.nat k) (.nat (k + 1)))
  | neutralApp {Δ h es a} : ¬ SuccLit W h es a →
      Derives W Δ (.apply (.neutral h es) a (.neutral h (es ++ [.app a])))
  | elimsNil {Δ f} : Derives W Δ (.applyElims f [] f)
  | elimsApp {Δ f a f' es r} : Derives W Δ (.apply f a f') → Derives W Δ (.applyElims f' es r) →
      Derives W Δ (.applyElims f (.app a :: es) r)
  | elimsProjRed {Δ f f' n i g es r} : Reducible f → Derives W Δ (.whnf f f') →
      Derives W Δ (.project f' n i g) → Derives W Δ (.applyElims g es r) →
      Derives W Δ (.applyElims f (.proj n i :: es) r)
  | elimsProj {Δ f n i g es r} : ¬ Reducible f → Derives W Δ (.project f n i g) →
      Derives W Δ (.applyElims g es r) → Derives W Δ (.applyElims f (.proj n i :: es) r)
  | ctorProj {Δ c us es n i d p f r} : W.decl c = some d → d.kind = .Constructor n p f →
      NoProj es → es[p.val + i]? = some (.app r) →
      Derives W Δ (.project (.neutral (.const c us .Constructor) es) n i r)
  | neutralProj {Δ h es n i} : ProjStuck W h es n i →
      Derives W Δ (.project (.neutral h es) n i (.neutral h (es ++ [.proj n i])))
  | strProj {Δ e c c' n i r} : Derives W Δ (.strCtor (.str e) c) → Derives W Δ (.whnf c c') →
      Derives W Δ (.project c' n i r) → Derives W Δ (.project (.str e) n i r)
  /- String and natural literals. -/
  | strNil {Δ check ch ni co cn ol chC niC r T} : W.Known W.known.char_ ch →
      W.Known W.known.list_nil ni → W.Known W.known.list_cons co →
      W.Known W.known.char_of_nat cn → W.Known W.known.string_of_list ol →
      W.Named ch [] chC → W.Named ni [Lvl.zero] niC → Derives W Δ (.apply niC chC r) →
      (check = true → Derives W Δ (.vtype .full r T)) → Derives W Δ (.strList check [] r)
  | strCons {Δ check c cs ch co cn chC coC cnC L C1 Ch P r T} : Derives W Δ (.strList check cs L) →
      W.Known W.known.char_ ch → W.Known W.known.list_cons co → W.Known W.known.char_of_nat cn →
      W.Named ch [] chC → W.Named co [Lvl.zero] coC → W.Named cn [] cnC →
      Derives W Δ (.apply coC chC C1) → Derives W Δ (.apply cnC (.nat c.toNat) Ch) →
      Derives W Δ (.apply C1 Ch P) → Derives W Δ (.apply P L r) →
      (check = true → Derives W Δ (.vtype .full r T)) → Derives W Δ (.strList check (c :: cs) r)
  | strCtor {Δ e s L ol olC r} : W.node e = some (.Str s) →
      Derives W Δ (.strList false (alloc.sync.Arc.deref s).toList L) →
      W.Known W.known.string_of_list ol → W.Named ol [] olC → Derives W Δ (.apply olC L r) →
      Derives W Δ (.strCtor (.str e) r)
  | stringIO {Δ e n τ} : W.Known W.known.string n → W.Named n [] τ →
      Derives W Δ (.stringType .io (.str e) τ)
  | stringFull {Δ e s n τ τ' L ol olC C A dir} : W.Known W.known.string n → W.Named n [] τ →
      W.node e = some (.Str s) → Derives W Δ (.strList true (alloc.sync.Arc.deref s).toList L) →
      W.Known W.known.string_of_list ol → W.Named ol [] olC → Derives W Δ (.apply olC L C) →
      Derives W Δ (.vtype .full C A) → (dir = true → Derives W Δ (.conv A τ')) → (dir = false → Derives W Δ (.conv τ' A)) → W.Named n [] τ' →
      Derives W Δ (.stringType .full (.str e) τ)
  | asLit {Δ v k} : Derives W Δ (.whnf v (.nat k)) → Derives W Δ (.asNat v k)
  | asZero {Δ v c us} : Derives W Δ (.whnf v (.neutral (.const c us .Constructor) [])) →
      W.known.nat_zero = some c → Derives W Δ (.asNat v 0)
  | asSucc {Δ v c us a k} : Derives W Δ (.whnf v (.neutral (.const c us .Constructor) [.app a])) →
      W.known.nat_succ = some c → Derives W Δ (.asNat a k) → Derives W Δ (.asNat v (k + 1))
  /- Weak head reduction. -/
  | whnfRefl {Δ v} : Derives W Δ (.whnf v v)
  | whnfStep {Δ v v' r} : Derives W Δ (.step v v') → Derives W Δ (.whnf v' r) →
      Derives W Δ (.whnf v r)
  | stepLocal {Δ lid i ty value es h r} : Derives W Δ (.eval (.mk id []) value h) →
      Derives W Δ (.applyElims h es r) →
      Derives W Δ (.step (.neutral (.loc lid i ty (some value)) es) r)
  | stepNative {Δ n us a b op x y r} : W.ClassIs n .Definition → W.natOp n = some op →
      W.authorized n →
      Derives W Δ (.asNat a x) → Derives W Δ (.asNat b y) → NativeResult W op x y r →
      Derives W Δ (.step (.neutral (.const n us .Definition) [.app a, .app b]) r)
  | stepDelta {Δ n us es d value hints h r} : W.decl n = some d →
      d.kind = .Definition value hints → d.Safe → d.params.length = us.length →
      Derives W Δ (.eval (CEnv.root d.params us) value h) → Derives W Δ (.applyElims h es r) →
      Derives W Δ (.step (.neutral (.const n us .Definition) es) r)
  | stepIota {Δ n us es d np ni nm nmin rules k induct m0 m1 m2 m3 c cus ces cargs rule cd
      cparent cparams fields rhs r1 r} :
      W.decl n = some d → d.kind = .Recursor np ni nm nmin rules k induct →
      d.params.length = us.length →
      (leadingArgs es).1[np.val + nm.val + nmin.val + ni.val]? = some m0 →
      Derives W Δ (.iotaK k induct np.val m0 m1) → Derives W Δ (.iotaEta induct m1 m2) →
      Derives W Δ (.whnf m2 m3) → Derives W Δ (.iotaLit m3 (.neutral (.const c cus .Constructor) ces)) →
      appArgs ces = some cargs → rules.val.find? (·.ctor = c) = some rule →
      W.decl c = some cd → cd.kind = .Constructor cparent cparams fields → fields = rule.nfields →
      cargs.length = cparams.val + fields.val →
      Derives W Δ (.iotaCheck k n us ((leadingArgs es).1.take (np.val + nm.val + nmin.val + ni.val))
        (.neutral (.const c cus .Constructor) ces)) →
      Derives W Δ (.eval (CEnv.root d.params us) rule.rhs rhs) →
      Derives W Δ (.applyElims rhs (appElims ((leadingArgs es).1.take (np.val + nm.val + nmin.val) ++
        cargs.drop (cargs.length - rule.nfields.val) ++
        (leadingArgs es).1.drop (np.val + nm.val + nmin.val + ni.val + 1))) r1) →
      Derives W Δ (.applyElims r1 (leadingArgs es).2 r) →
      Derives W Δ (.step (.neutral (.const n us .Recursor) es) r)
  | stepQuot {Δ n us c es m0 mc mus x0 x1 rep f r1 r2 r} : (c = .QuotLift ∨ c = .QuotInd) →
      W.ClassIs n c →
      (leadingArgs es).1[quotMajor c]? = some m0 →
      Derives W Δ (.whnf m0 (.neutral (.const mc mus .QuotMk) [.app x0, .app x1, .app rep])) →
      Derives W Δ (.quotCheck n us ((leadingArgs es).1.take (quotMajor c))
        (.neutral (.const mc mus .QuotMk) [.app x0, .app x1, .app rep])) →
      (leadingArgs es).1[3]? = some f → Derives W Δ (.apply f rep r1) →
      Derives W Δ (.applyElims r1
        (appElims ((leadingArgs es).1.drop (quotMajor c + 1))) r2) →
      Derives W Δ (.applyElims r2 (leadingArgs es).2 r) →
      Derives W Δ (.step (.neutral (.const n us c) es) r)
  /- The checks of iota and quotient reduction. -/
  | iotaPlain {Δ induct np m} : Derives W Δ (.iotaK false induct np m m)
  | iotaKLike {Δ induct np m c} : Derives W Δ (.kCtor induct np m c) →
      Derives W Δ (.iotaK true induct np m c)
  | etaSame {Δ induct m} : Derives W Δ (.iotaEta induct m m)
  | etaExpand {Δ induct m r} : ¬ IsCtorV m → Derives W Δ (.structEta induct m r) →
      Derives W Δ (.iotaEta induct m r)
  | litSame {Δ m} : Derives W Δ (.iotaLit m m)
  | litNat {Δ k c} : NatCtor W k c → Derives W Δ (.iotaLit (.nat k) c)
  | litStr {Δ e c c'} : Derives W Δ (.strCtor (.str e) c) → Derives W Δ (.whnf c c') →
      Derives W Δ (.iotaLit (.str e) c')
  | checkK {Δ n us pre m} : Derives W Δ (.iotaCheck true n us pre m)
  | checkPositive {Δ n us pre m E S l} : Derives W Δ (.majorPremise n us pre E) →
      Derives W Δ (.vtype .io E S) → Derives W Δ (.whnf S (.sort l)) → l.Positive →
      Derives W Δ (.iotaCheck false n us pre m)
  | checkFamily {Δ n us pre m E S l ps sc A} : Derives W Δ (.majorPremise n us pre E) →
      Derives W Δ (.vtype .io E S) → Derives W Δ (.whnf S (.sort l)) →
      Derives W (Δ.rescope ps sc) (.vtype .full m A) → Derives W Δ (.sameFamily A E) →
      Derives W Δ (.iotaCheck false n us pre m)
  | quotNoLevel {Δ n pre m} : Derives W Δ (.quotCheck n [] pre m)
  | quotPositive {Δ n l us pre m} : l.Positive → Derives W Δ (.quotCheck n (l :: us) pre m)
  | quotFamily {Δ n l us pre m E ps sc A} : Derives W Δ (.majorPremise n (l :: us) pre E) →
      Derives W (Δ.rescope ps sc) (.vtype .full m A) → Derives W Δ (.sameFamily A E) →
      Derives W Δ (.quotCheck n (l :: us) pre m)
  | kCtor {Δ induct np m ty i ls ci tes targs id inp ini ctors recursive reflexive nested all ctor cc c ct dir} :
      Derives W Δ (.vtype .io m ty) → Derives W Δ (.whnf ty (.neutral (.const i ls ci) tes)) →
      i = induct → appArgs tes = some targs → np ≤ targs.length → W.decl i = some id →
      id.kind = .Inductive inp ini ctors recursive reflexive nested all → ctors.val.head? = some ctor →
      W.Named ctor ls cc → Derives W Δ (.applyElims cc (appElims (targs.take np)) c) →
      Derives W Δ (.vtype .io c ct) → (dir = true → Derives W Δ (.conv ct (.neutral (.const i ls ci) tes))) → (dir = false → Derives W Δ (.conv (.neutral (.const i ls ci) tes) ct)) →
      Derives W Δ (.kCtor induct np m c)
  | structEta {Δ induct m ty ls ci tes targs d params ni ctors recursive reflexive nested all ctor cd cparent
      cparams fields cc r0 r} :
      NonrecStructure W induct → m.IsNeutral → Derives W Δ (.vtype .io m ty) →
      Derives W Δ (.whnf ty (.neutral (.const induct ls ci) tes)) → appArgs tes = some targs →
      Derives W Δ (.etaProp (.neutral (.const induct ls ci) tes) induct ls targs) →
      W.decl induct = some d → d.kind = .Inductive params ni ctors recursive reflexive nested all →
      ctors.val[0]? = some ctor → W.decl ctor = some cd →
      cd.kind = .Constructor cparent cparams fields → params.val ≤ targs.length →
      W.Named ctor ls cc → Derives W Δ (.applyElims cc (appElims (targs.take params.val)) r0) →
      Derives W Δ (.etaFields m induct 0 fields.val r0 r) → Derives W Δ (.structEta induct m r)
  | etaNotProp {Δ ty induct us targs} : Derives W Δ (.isProp ty false) →
      Derives W Δ (.etaProp ty induct us targs)
  | etaProofOnly {Δ ty induct us targs} : Derives W Δ (.isProp ty true) →
      Derives W Δ (.proofOnly induct us targs) → Derives W Δ (.etaProp ty induct us targs)
  | etaFieldsDone {Δ m induct f acc} : Derives W Δ (.etaFields m induct f f acc acc)
  | etaFieldsNext {Δ m induct f fields acc p acc' r} : f < fields →
      Derives W Δ (.project m induct f p) → Derives W Δ (.apply acc p acc') →
      Derives W Δ (.etaFields m induct (f + 1) fields acc' r) →
      Derives W Δ (.etaFields m induct f fields acc r)
  | proofOnly {Δ induct us targs d params ni ctors recursive reflexive nested all ctor T0 T} :
      W.decl induct = some d → d.kind = .Inductive params ni ctors recursive reflexive nested all →
      ctors.val[0]? = some ctor → params.val ≤ targs.length →
      Derives W Δ (.constType ctor us T0) → Derives W Δ (.instMany T0 (targs.take params.val) T) →
      Derives W Δ (.fieldsProofs T) → Derives W Δ (.proofOnly induct us targs)
  | fieldsEnd {Δ T P} : Derives W Δ (.whnf T P) → ¬ IsPi P → Derives W Δ (.fieldsProofs T)
  | fieldsNext {Δ T P D k B} : Derives W Δ (.whnf T P) → IsPi P → Derives W Δ (.dom P D) →
      Derives W Δ (.isProp D true) → P.Below k → D.Below k →
      Derives W Δ (.inst P (.rigidVar k D) B) → Derives W Δ (.fieldsProofs B) →
      Derives W Δ (.fieldsProofs T)
  | instNil {Δ T} : Derives W Δ (.instMany T [] T)
  | instCons {Δ T P a args T' R} : Derives W Δ (.whnf T P) → IsPi P → Derives W Δ (.inst P a T') →
      Derives W Δ (.instMany T' args R) → Derives W Δ (.instMany T (a :: args) R)
  | majorPremise {Δ n us pre T T' P D} : Derives W Δ (.constType n us T) →
      Derives W Δ (.instMany T pre T') → Derives W Δ (.whnf T' P) → IsPi P →
      Derives W Δ (.dom P D) → Derives W Δ (.majorPremise n us pre D)
  | sameFamily {Δ A E n ls ca aes ce ees aa ea} :
      Derives W Δ (.whnf A (.neutral (.const n ls ca) aes)) →
      Derives W Δ (.whnf E (.neutral (.const n ls ce) ees)) → appArgs aes = some aa →
      appArgs ees = some ea → aa.length = ea.length → Derives W Δ (.convArgs aa ea) →
      Derives W Δ (.sameFamily A E)
  | convArgsNil {Δ} : Derives W Δ (.convArgs [] [])
  | convArgsCons {Δ x xs y ys dir} : (dir = true → Derives W Δ (.conv x y)) → (dir = false → Derives W Δ (.conv y x)) → Derives W Δ (.convArgs xs ys) →
      Derives W Δ (.convArgs (x :: xs) (y :: ys))
  /- Conversion. -/
  | convRefl {Δ x} : Derives W Δ (.conv x x)
  | convClosure {Δ x y} : SameClosure W x y → Derives W Δ (.conv x y)
  | convStr {Δ a b s} : W.node a = some (.Str s) → W.node b = some (.Str s) →
      Derives W Δ (.conv (.str a) (.str b))
  | convLam {Δ d1 σ1 b1 d2 σ2 b2 dx dy k bx by' dirD dirB} :
      Derives W Δ (.dom (.lam d1 σ1 b1) dx) → Derives W Δ (.dom (.lam d2 σ2 b2) dy) →
      (dirD = true → Derives W Δ (.conv dx dy)) → (dirD = false → Derives W Δ (.conv dy dx)) → σ1.Below k → σ2.Below k → dx.Below k → dy.Below k →
      Derives W Δ (.apply (.lam d1 σ1 b1) (.rigidVar k dx) bx) →
      Derives W Δ (.apply (.lam d2 σ2 b2) (.rigidVar k dx) by') →
      Derives W Δ (.lamBodies (.lam d1 σ1 b1) (.lam d2 σ2 b2) (.rigidVar k dx) bx by') →
      (dirB = true → Derives W Δ (.conv bx by')) → (dirB = false → Derives W Δ (.conv by' bx)) → Derives W Δ (.conv (.lam d1 σ1 b1) (.lam d2 σ2 b2))
  | bodiesLam {Δ x y v bx by'} : IsLam bx → IsLam by' → Derives W Δ (.lamBodies x y v bx by')
  | bodiesTyped {Δ d1 σ1 b1 d2 σ2 b2 v bx by' ps sc tx ty dir} :
      Derives W (Δ.rescope ps sc) (.infer .full (σ1.push v) b1 tx) →
      Derives W (Δ.rescope ps sc) (.infer .full (σ2.push v) b2 ty) →
      (dir = true → Derives W Δ (.conv tx ty)) → (dir = false → Derives W Δ (.conv ty tx)) → Derives W Δ (.lamBodies (.lam d1 σ1 b1) (.lam d2 σ2 b2) v bx by')
  | convPi {Δ x y dx dy k bx by' dirD dirB} : IsPi x → IsPi y → Derives W Δ (.dom x dx) →
      Derives W Δ (.dom y dy) → (dirD = true → Derives W Δ (.conv dx dy)) → (dirD = false → Derives W Δ (.conv dy dx)) → x.Below k → y.Below k → dx.Below k →
      dy.Below k → Derives W Δ (.inst x (.rigidVar k dx) bx) →
      Derives W Δ (.inst y (.rigidVar k dx) by') → (dirB = true → Derives W Δ (.conv bx by')) → (dirB = false → Derives W Δ (.conv by' bx)) →
      Derives W Δ (.conv x y)
  | convNatSucc {Δ x y px py} : natPred W x = some px → natPred W y = some py →
      Derives W Δ (.conv px py) → Derives W Δ (.conv x y)
  | convNatZero {Δ x y} : NatZero W x → NatZero W y → Derives W Δ (.conv x y)
  | convSpines {Δ hx ex hy ey} : SameHead hx hy → Derives W Δ (.spines hx ex ey) →
      Derives W Δ (.conv (.neutral hx ex) (.neutral hy ey))
  | convStepL {Δ x x' y} : Derives W Δ (.step x x') → Derives W Δ (.conv x' y) →
      Derives W Δ (.conv x y)
  | convStepR {Δ x y y'} : Derives W Δ (.step y y') → Derives W Δ (.conv x y') →
      Derives W Δ (.conv x y)
  | convCong {Δ x y} : Derives W Δ (.cong x y) → Derives W Δ (.conv x y)
  | convProof {Δ x y tx ty dir} : ¬ IsTypeOrLit x → ¬ IsTypeOrLit y → Derives W Δ (.vtype .io x tx) →
      Derives W Δ (.isProp tx true) → Derives W Δ (.vtype .io y ty) → (dir = true → Derives W Δ (.conv tx ty)) → (dir = false → Derives W Δ (.conv ty tx)) →
      Derives W Δ (.conv x y)
  | convEta {Δ d σ b h es t P dl dt k bl bo ps sc tl tb dirD dirT dirB} :
      Derives W Δ (.vtype .io (.neutral h es) t) → Derives W Δ (.whnf t P) → IsPi P →
      Derives W Δ (.dom (.lam d σ b) dl) → Derives W Δ (.dom P dt) → (dirD = true → Derives W Δ (.conv dl dt)) → (dirD = false → Derives W Δ (.conv dt dl)) →
      σ.Below k → (CVal.neutral h es).Below k → P.Below k → dl.Below k → dt.Below k →
      Derives W Δ (.apply (.lam d σ b) (.rigidVar k dl) bl) →
      Derives W Δ (.apply (.neutral h es) (.rigidVar k dl) bo) →
      Derives W (Δ.rescope ps sc) (.infer .full (σ.push (.rigidVar k dl)) b tl) →
      Derives W (Δ.rescope ps sc) (.vtype .full bo tb) →
      (dirT = true → Derives W Δ (.conv tl tb)) → (dirT = false → Derives W Δ (.conv tb tl)) → (dirB = true → Derives W Δ (.conv bl bo)) → (dirB = false → Derives W Δ (.conv bo bl)) →
      Derives W Δ (.conv (.lam d σ b) (.neutral h es))
  | convEtaR {Δ d σ b h es t P dl dt k bl bo ps sc tl tb dirD dirT dirB} :
      Derives W Δ (.vtype .io (.neutral h es) t) → Derives W Δ (.whnf t P) → IsPi P →
      Derives W Δ (.dom (.lam d σ b) dl) → Derives W Δ (.dom P dt) → (dirD = true → Derives W Δ (.conv dl dt)) → (dirD = false → Derives W Δ (.conv dt dl)) →
      σ.Below k → (CVal.neutral h es).Below k → P.Below k → dl.Below k → dt.Below k →
      Derives W Δ (.apply (.lam d σ b) (.rigidVar k dl) bl) →
      Derives W Δ (.apply (.neutral h es) (.rigidVar k dl) bo) →
      Derives W (Δ.rescope ps sc) (.infer .full (σ.push (.rigidVar k dl)) b tl) →
      Derives W (Δ.rescope ps sc) (.vtype .full bo tb) →
      (dirT = true → Derives W Δ (.conv tl tb)) → (dirT = false → Derives W Δ (.conv tb tl)) → (dirB = true → Derives W Δ (.conv bl bo)) → (dirB = false → Derives W Δ (.conv bo bl)) →
      Derives W Δ (.conv (.neutral h es) (.lam d σ b))
  | convNatL {Δ k c h es} : NatCtor W k c → Derives W Δ (.conv c (.neutral h es)) →
      Derives W Δ (.conv (.nat k) (.neutral h es))
  | convNatR {Δ k c h es} : NatCtor W k c → Derives W Δ (.conv (.neutral h es) c) →
      Derives W Δ (.conv (.neutral h es) (.nat k))
  | convStrL {Δ e c c' h es} : Derives W Δ (.strCtor (.str e) c) → Derives W Δ (.whnf c c') →
      Derives W Δ (.conv c' (.neutral h es)) → Derives W Δ (.conv (.str e) (.neutral h es))
  | convStrR {Δ e c c' h es} : Derives W Δ (.strCtor (.str e) c) → Derives W Δ (.whnf c c') →
      Derives W Δ (.conv (.neutral h es) c') → Derives W Δ (.conv (.neutral h es) (.str e))
  | convStructEta {Δ x y} : Derives W Δ (.etaConv x y) → Derives W Δ (.conv x y)
  | convStructEtaR {Δ x y} : Derives W Δ (.etaConv y x) → Derives W Δ (.conv x y)
  | convUnit {Δ x y t i is tes d np ni ctors recursive reflexive nested all ctor cd cparent cparams ty dir} :
      ¬ IsTypeV x → ¬ IsTypeV y → Derives W Δ (.vtype .io x t) →
      Derives W Δ (.whnf t (.neutral (.const i is .Inductive) tes)) → NonrecStructure W i →
      W.decl i = some d → d.kind = .Inductive np ni ctors recursive reflexive nested all → ctors.val[0]? = some ctor →
      W.decl ctor = some cd → cd.kind = .Constructor cparent cparams 0#usize →
      Derives W Δ (.vtype .io y ty) → (dir = true → Derives W Δ (.conv (.neutral (.const i is .Inductive) tes) ty)) →
      (dir = false → Derives W Δ (.conv ty (.neutral (.const i is .Inductive) tes))) →
      Derives W Δ (.conv x y)
  | etaConv {Δ x c cus yes yargs cd induct params fields tx ty dir} : ¬ IsTypeV x →
      appArgs yes = some yargs → W.decl c = some cd → cd.kind = .Constructor induct params fields →
      NonrecStructure W induct → yargs.length = params.val + fields.val →
      Derives W Δ (.vtype .io x tx) →
      Derives W Δ (.vtype .io (.neutral (.const c cus .Constructor) yes) ty) →
      (dir = true → Derives W Δ (.conv tx ty)) → (dir = false → Derives W Δ (.conv ty tx)) → Derives W Δ (.etaConvFields x induct 0 (yargs.drop params.val)) →
      Derives W Δ (.etaConv x (.neutral (.const c cus .Constructor) yes))
  | etaConvNil {Δ x induct f} : Derives W Δ (.etaConvFields x induct f [])
  | etaConvCons {Δ x induct f a args p dir} : Derives W Δ (.project x induct f p) →
      (dir = true → Derives W Δ (.conv p a)) → (dir = false → Derives W Δ (.conv a p)) → Derives W Δ (.etaConvFields x induct (f + 1) args) →
      Derives W Δ (.etaConvFields x induct f (a :: args))
  /- Structural congruence, which reduces nothing. -/
  | congConv {Δ x y} : Derives W Δ (.conv x y) → Derives W Δ (.cong x y)
  | congClosure {Δ x y} : SameClosure W x y → Derives W Δ (.cong x y)
  | congNeutral {Δ hx ex hy ey} : SameHead hx hy → Derives W Δ (.congElims ex ey) →
      Derives W Δ (.cong (.neutral hx ex) (.neutral hy ey))
  | congLam {Δ d1 σ1 b1 d2 σ2 b2 dx dy k bx by' dirD dirB} :
      Derives W Δ (.dom (.lam d1 σ1 b1) dx) → Derives W Δ (.dom (.lam d2 σ2 b2) dy) →
      (dirD = true → Derives W Δ (.cong dx dy)) → (dirD = false → Derives W Δ (.cong dy dx)) → σ1.Below k → σ2.Below k → dx.Below k → dy.Below k →
      Derives W Δ (.apply (.lam d1 σ1 b1) (.rigidVar k dx) bx) →
      Derives W Δ (.apply (.lam d2 σ2 b2) (.rigidVar k dx) by') →
      (dirB = true → Derives W Δ (.cong bx by')) → (dirB = false → Derives W Δ (.cong by' bx)) → Derives W Δ (.cong (.lam d1 σ1 b1) (.lam d2 σ2 b2))
  | congPi {Δ d1 σ1 b1 d2 σ2 b2 dx dy k bx by' dirD dirB} :
      Derives W Δ (.dom (.pi d1 σ1 b1) dx) → Derives W Δ (.dom (.pi d2 σ2 b2) dy) →
      (dirD = true → Derives W Δ (.cong dx dy)) → (dirD = false → Derives W Δ (.cong dy dx)) → σ1.Below k → σ2.Below k → dx.Below k → dy.Below k →
      Derives W Δ (.inst (.pi d1 σ1 b1) (.rigidVar k dx) bx) →
      Derives W Δ (.inst (.pi d2 σ2 b2) (.rigidVar k dx) by') →
      (dirB = true → Derives W Δ (.cong bx by')) → (dirB = false → Derives W Δ (.cong by' bx)) → Derives W Δ (.cong (.pi d1 σ1 b1) (.pi d2 σ2 b2))
  | congElimsNil {Δ} : Derives W Δ (.congElims [] [])
  | congElimsApp {Δ a b xs ys dir} : (dir = true → Derives W Δ (.cong a b)) → (dir = false → Derives W Δ (.cong b a)) → Derives W Δ (.congElims xs ys) →
      Derives W Δ (.congElims (.app a :: xs) (.app b :: ys))
  | congElimsProj {Δ n i xs ys} : Derives W Δ (.congElims xs ys) →
      Derives W Δ (.congElims (.proj n i :: xs) (.proj n i :: ys))
  /- Spines of equal heads; proofs and absent arguments need no comparison. -/
  | spinesNil {Δ h} : Derives W Δ (.spines h [] [])
  | spinesApp {Δ h xs ys a b dir} : Derives W Δ (.spines h xs ys) → (dir = true → Derives W Δ (.conv a b)) → (dir = false → Derives W Δ (.conv b a)) →
      Derives W Δ (.spines h (xs ++ [.app a]) (ys ++ [.app b]))
  | spinesProj {Δ h xs ys n i} : Derives W Δ (.spines h xs ys) →
      Derives W Δ (.spines h (xs ++ [.proj n i]) (ys ++ [.proj n i]))
  | spinesProof {Δ n us c xs ys a b} : Derives W Δ (.spines (.const n us c) xs ys) →
      xs.length < 64 → NoProj xs → Derives W Δ (.sigArg n xs.length) →
      Derives W Δ (.spines (.const n us c) (xs ++ [.app a]) (ys ++ [.app b]))
  | spinesAbsent {Δ n us c xs ys a b} : Derives W Δ (.spines (.const n us c) xs ys) →
      xs.length < 64 → NoProj xs → AbsentArg W n xs.length →
      Derives W Δ (.spines (.const n us c) (xs ++ [.app a]) (ys ++ [.app b]))
  | sigArg {Δ n k d T} : W.decl n = some d → Derives W Δ (.constType n (paramLevels d.params) T) →
      Derives W Δ (.teleArg T 0 k) → Derives W Δ (.sigArg n k)
  | teleHere {Δ T k P D u} : Derives W Δ (.whnf T P) → IsPi P → Derives W Δ (.dom P D) →
      Derives W Δ (.level D u) → u = Lvl.zero → Derives W Δ (.teleArg T k k)
  | teleNext {Δ T j k P D x B} : Derives W Δ (.whnf T P) → IsPi P → Derives W Δ (.dom P D) →
      P.Below x → D.Below x → Derives W Δ (.inst P (.rigidVar x D) B) →
      Derives W Δ (.teleArg B (j + 1) k) → Derives W Δ (.teleArg T j k)
  /- Binder domains and constant types. -/
  | domLam {Δ d σ b D} : Derives W Δ (.eval σ d D) → Derives W Δ (.dom (.lam d σ b) D)
  | domPi {Δ d σ b D} : Derives W Δ (.eval σ d D) → Derives W Δ (.dom (.pi d σ b) D)
  | domLamType {Δ d σ b} : Derives W Δ (.dom (.lamType d σ b) d)
  | constType {Δ n us d T} : W.decl n = some d → d.params.length = us.length →
      Derives W Δ (.eval (CEnv.root d.params us) d.ty T) → Derives W Δ (.constType n us T)
  | headRigid {Δ g k ty} : Derives W Δ (.headTy g (.rigid k ty) ty)
  | headLoc {Δ g id i ty v} : Derives W Δ (.headTy g (.loc id i ty v) ty)
  | headConst {Δ g n us c d τ} : W.decl n = some d → d.params.length = us.length →
      (g = .full → d.Safe ∧ ∀ u ∈ us, Δ.Allows u) → Derives W Δ (.constType n us τ) →
      Derives W Δ (.headTy g (.const n us c) τ)
  /- Inference. -/
  | inferBound {Δ g σ e i a τ} : W.node e = some (.Bound i) → σ.cell i.val = some a →
      Derives W Δ (.vtype g a τ) → Derives W Δ (.infer g σ e τ)
  | inferFree {Δ g σ e i l τ} : W.node e = some (.Free i) → Δ.locals i.val = some l →
      Derives W Δ (.vtype .io (l.code i.val) τ) → Derives W Δ (.infer g σ e τ)
  | inferSort {Δ g σ e j u τ} : W.node e = some (.Sort j) → W.level j = some u →
      (g = .full → Δ.Allows (u.under σ)) → τ = .sort (u.under σ).succ →
      Derives W Δ (.infer g σ e τ)
  | inferConst {Δ g σ e n us ls c τ} : W.node e = some (.Const n us) → W.args us = some ls →
      Derives W Δ (.headTy g (.const n (ls.map (·.under σ)) c) τ) →
      Derives W Δ (.infer g σ e τ)
  | inferNat {Δ g σ e b n τ} : W.node e = some (.Nat b) → W.Known W.known.nat n → W.Named n [] τ →
      Derives W Δ (.infer g σ e τ)
  | inferStr {Δ g σ e s τ} : W.node e = some (.Str s) → Derives W Δ (.stringType g (.str e) τ) →
      Derives W Δ (.infer g σ e τ)
  | appIOUses {Δ σ e f a T P A τ} : W.node e = some (.App f a) →
      Derives W Δ (.infer .io σ f T) → Derives W Δ (.whnf T P) → IsPi P → PiUses W P →
      Derives W Δ (.eval σ a A) → Derives W Δ (.inst P A τ) → Derives W Δ (.infer .io σ e τ)
  | appIOAvoids {Δ σ e f a T P τ} : W.node e = some (.App f a) →
      Derives W Δ (.infer .io σ f T) → Derives W Δ (.whnf T P) → IsPi P → PiAvoids W P →
      Derives W Δ (.inst P .unused τ) → Derives W Δ (.infer .io σ e τ)
  /- Argument and let-value checks convert in orientation `dir`: an unordered conversion cache replays either. -/
  | appFullUses {Δ σ e f a T P D ta dir A τ} : W.node e = some (.App f a) →
      Derives W Δ (.infer .full σ f T) → Derives W Δ (.whnf T P) → IsPi P →
      Derives W Δ (.dom P D) → Derives W Δ (.infer .full σ a ta) →
      (dir = true → Derives W Δ (.conv D ta)) → (dir = false → Derives W Δ (.conv ta D)) → PiUses W P →
      Derives W Δ (.eval σ a A) → Derives W Δ (.inst P A τ) → Derives W Δ (.infer .full σ e τ)
  | appFullAvoids {Δ σ e f a T P D ta dir τ} : W.node e = some (.App f a) →
      Derives W Δ (.infer .full σ f T) → Derives W Δ (.whnf T P) → IsPi P →
      Derives W Δ (.dom P D) → Derives W Δ (.infer .full σ a ta) →
      (dir = true → Derives W Δ (.conv D ta)) → (dir = false → Derives W Δ (.conv ta D)) → PiAvoids W P →
      Derives W Δ (.inst P .unused τ) → Derives W Δ (.infer .full σ e τ)
  | lamIO {Δ σ σ' e dom body d} : W.node e = some (.Lam dom body) →
      Derives W Δ (.eval σ dom d) → Agree W e σ σ' →
      Derives W Δ (.infer .io σ e (.lamType d σ' body))
  | lamFull {Δ σ σ' e dom body dt u d k bt} : W.node e = some (.Lam dom body) →
      Derives W Δ (.infer .full σ dom dt) → Derives W Δ (.whnf dt (.sort u)) →
      Derives W Δ (.eval σ dom d) → σ.Below k → d.Below k →
      Derives W Δ (.infer .full (σ.push (.rigidVar k d)) body bt) → Agree W e σ σ' →
      Derives W Δ (.infer .full σ e (.lamType d σ' body))
  | inferPi {Δ g σ e dom body dt u1 d k bt u2} : W.node e = some (.Pi dom body) →
      Derives W Δ (.infer g σ dom dt) → Derives W Δ (.whnf dt (.sort u1)) →
      Derives W Δ (.eval σ dom d) → σ.Below k → d.Below k →
      Derives W Δ (.infer g (σ.push (.rigidVar k d)) body bt) → Derives W Δ (.whnf bt (.sort u2)) →
      Derives W Δ (.infer g σ e (.sort (u1.imax u2)))
  | letIO {Δ σ e t v b x τ} : W.node e = some (.Let t v b) → Derives W Δ (.eval σ v x) →
      Derives W Δ (.infer .io (σ.push x) b τ) → Derives W Δ (.infer .io σ e τ)
  | letFull {Δ σ e t v b tt u vt tv dir x τ} : W.node e = some (.Let t v b) →
      Derives W Δ (.infer .full σ t tt) → Derives W Δ (.whnf tt (.sort u)) →
      Derives W Δ (.infer .full σ v vt) → Derives W Δ (.eval σ t tv) →
      (dir = true → Derives W Δ (.conv tv vt)) → (dir = false → Derives W Δ (.conv vt tv)) →
      Derives W Δ (.eval σ v x) → Derives W Δ (.infer .full (σ.push x) b τ) →
      Derives W Δ (.infer .full σ e τ)
  | inferProj {Δ g σ e n i s st sv τ} : W.node e = some (.Proj n i s) →
      Derives W Δ (.infer g σ s st) → Derives W Δ (.eval σ s sv) →
      Derives W Δ (.projType g sv st n i.val τ) → Derives W Δ (.infer g σ e τ)
  | ioOfFull {Δ σ e τ ps sc} : Derives W (Δ.rescope ps sc) (.infer .full σ e τ) →
      Derives W Δ (.infer .io σ e τ)
  /- Value types: infer-only by `value_type`, full by `checked_type`. -/
  | vSortIO {Δ u} : Derives W Δ (.vtype .io (.sort u) (.sort u.succ))
  | vSortFull {Δ u} : Δ.Allows u → Derives W Δ (.vtype .full (.sort u) (.sort u.succ))
  | vNat {Δ g k n τ} : W.Known W.known.nat n → W.Named n [] τ → Derives W Δ (.vtype g (.nat k) τ)
  | vStr {Δ g e τ} : Derives W Δ (.stringType g (.str e) τ) → Derives W Δ (.vtype g (.str e) τ)
  | vLamIO {Δ d σ b D} : Derives W Δ (.dom (.lam d σ b) D) →
      Derives W Δ (.vtype .io (.lam d σ b) (.lamType D σ b))
  | vLamFull {Δ d σ b dt u D k bt} : Derives W Δ (.infer .full σ d dt) →
      Derives W Δ (.whnf dt (.sort u)) → Derives W Δ (.dom (.lam d σ b) D) → σ.Below k → D.Below k →
      Derives W Δ (.infer .full (σ.push (.rigidVar k D)) b bt) →
      Derives W Δ (.vtype .full (.lam d σ b) (.lamType D σ b))
  | vPiIO {Δ v u} : IsPi v → Derives W Δ (.level v u) → Derives W Δ (.vtype .io v (.sort u))
  | vPiFull {Δ d σ b dt u1 D k bt u2} : Derives W Δ (.infer .full σ d dt) →
      Derives W Δ (.whnf dt (.sort u1)) → Derives W Δ (.dom (.pi d σ b) D) → σ.Below k → D.Below k →
      Derives W Δ (.infer .full (σ.push (.rigidVar k D)) b bt) → Derives W Δ (.whnf bt (.sort u2)) →
      Derives W Δ (.vtype .full (.pi d σ b) (.sort (u1.imax u2)))
  | vLamTypeFull {Δ d σ b dt u1 k B bt u2} : Derives W Δ (.vtype .full d dt) →
      Derives W Δ (.whnf dt (.sort u1)) → d.Below k → σ.Below k →
      Derives W Δ (.inst (.lamType d σ b) (.rigidVar k d) B) →
      Derives W Δ (.vtype .full B bt) → Derives W Δ (.whnf bt (.sort u2)) →
      Derives W Δ (.vtype .full (.lamType d σ b) (.sort (u1.imax u2)))
  | vNeutral {Δ g h es T τ} : Derives W Δ (.headTy g h T) →
      Derives W Δ (.spine g (.neutral h []) T es τ) → Derives W Δ (.vtype g (.neutral h es) τ)
  /- A value-typing memo may return the type computed for a tag variant, re-materialized at its constants' current classes. -/
  | vtypeVariant {Δ g c c' τ} : TagVariant W.ClassFits c c' → Derives W Δ (.vtype g c' τ) →
      Derives W Δ (.vtype g c τ)
  | spineNil {Δ g c T} : Derives W Δ (.spine g c T [] T)
  | spineAppIO {Δ c T P a T' es τ} : Derives W Δ (.whnf T P) → IsPi P →
      Derives W Δ (.inst P a T') → Derives W Δ (.spine .io (c.snoc (.app a)) T' es τ) →
      Derives W Δ (.spine .io c T (.app a :: es) τ)
  | spineAppFull {Δ c T P D a ta dir T' es τ} : Derives W Δ (.whnf T P) → IsPi P →
      Derives W Δ (.dom P D) → Derives W Δ (.vtype .full a ta) →
      (dir = true → Derives W Δ (.conv D ta)) → (dir = false → Derives W Δ (.conv ta D)) →
      Derives W Δ (.inst P a T') → Derives W Δ (.spine .full (c.snoc (.app a)) T' es τ) →
      Derives W Δ (.spine .full c T (.app a :: es) τ)
  | spineProj {Δ g c T n i T' es τ} : Derives W Δ (.projType g c T n i T') →
      Derives W Δ (.spine g (c.snoc (.proj n i)) T' es τ) →
      Derives W Δ (.spine g c T (.proj n i :: es) τ)
  | instPi {Δ d σ b a τ} : Derives W Δ (.eval (σ.push a) b τ) →
      Derives W Δ (.inst (.pi d σ b) a τ)
  | instLamType {Δ d σ b a τ} : Derives W Δ (.infer .io (σ.push a) b τ) →
      Derives W Δ (.inst (.lamType d σ b) a τ)
  /- Universe levels and the proposition test. -/
  | levelSort {Δ T u} : Derives W Δ (.whnf T (.sort u)) → Derives W Δ (.level T u.succ)
  | levelPi {Δ T P D u1 k B u2} : Derives W Δ (.whnf T P) → IsPi P → Derives W Δ (.dom P D) →
      Derives W Δ (.level D u1) → P.Below k → D.Below k → Derives W Δ (.inst P (.rigidVar k D) B) →
      Derives W Δ (.level B u2) → Derives W Δ (.level T (u1.imax u2))
  | levelNeutral {Δ T h es S u} : Derives W Δ (.whnf T (.neutral h es)) →
      Derives W Δ (.vtype .io (.neutral h es) S) → Derives W Δ (.whnf S (.sort u)) →
      Derives W Δ (.level T u)
  | propSort {Δ T u} : Derives W Δ (.whnf T (.sort u)) → Derives W Δ (.isProp T false)
  | propPi {Δ T P D k B b} : Derives W Δ (.whnf T P) → IsPi P → Derives W Δ (.dom P D) →
      P.Below k → D.Below k → Derives W Δ (.inst P (.rigidVar k D) B) →
      Derives W Δ (.isProp B b) → Derives W Δ (.isProp T b)
  | propYes {Δ T h es S l} : Derives W Δ (.whnf T (.neutral h es)) →
      Derives W Δ (.vtype .io (.neutral h es) S) → Derives W Δ (.whnf S (.sort l)) → l = Lvl.zero →
      Derives W Δ (.isProp T true)
  | propNo {Δ T h es S l} : Derives W Δ (.whnf T (.neutral h es)) →
      Derives W Δ (.vtype .io (.neutral h es) S) → Derives W Δ (.whnf S (.sort l)) → l ≠ Lvl.zero →
      Derives W Δ (.isProp T false)
  | guardData {Δ D} : Derives W Δ (.propGuard false D)
  | guardProp {Δ D} : Derives W Δ (.isProp D true) → Derives W Δ (.propGuard true D)
  /- Projection typing. -/
  | projPropIO {Δ st} : Derives W Δ (.projProp .io st false)
  | projPropFull {Δ st b} : Derives W Δ (.isProp st b) → Derives W Δ (.projProp .full st b)
  | projType {Δ g s st n i ls cs ses sargs d params indices ctors ctor recursive reflexive nested all prop T0 T1 T2 P τ} :
      Derives W Δ (.whnf st (.neutral (.const n ls cs) ses)) → appArgs ses = some sargs →
      W.decl n = some d → d.kind = .Inductive params indices ctors recursive reflexive nested all →
      ctors.val = [ctor] → sargs.length = params.val + indices.val →
      Derives W Δ (.projProp g (.neutral (.const n ls cs) ses) prop) →
      Derives W Δ (.constType ctor ls T0) → Derives W Δ (.instMany T0 (sargs.take params.val) T1) →
      Derives W Δ (.projFields s n prop 0 i T1 T2) → Derives W Δ (.whnf T2 P) → IsPi P →
      Derives W Δ (.dom P τ) → Derives W Δ (.propGuard prop τ) →
      Derives W Δ (.projType g s st n i τ)
  | projFieldsDone {Δ s n prop i T} : Derives W Δ (.projFields s n prop i i T T)
  | projFieldsUses {Δ s n prop f i T P D fv T' R} : f < i → Derives W Δ (.whnf T P) → IsPi P →
      PiUses W P → (prop = true → Derives W Δ (.dom P D)) →
      (prop = true → Derives W Δ (.propGuard prop D)) → Derives W Δ (.project s n f fv) → Derives W Δ (.inst P fv T') →
      Derives W Δ (.projFields s n prop (f + 1) i T' R) → Derives W Δ (.projFields s n prop f i T R)
  | projFieldsAvoids {Δ s n prop f i T P T' R} : f < i → Derives W Δ (.whnf T P) → IsPi P →
      PiAvoids W P → Derives W Δ (.inst P .unused T') →
      Derives W Δ (.projFields s n prop (f + 1) i T' R) → Derives W Δ (.projFields s n prop f i T R)

abbrev EvalD (W : World) (Δ : Ctx) (σ : CEnv) (e : Std.U32) (v : CVal) : Prop :=
  Derives W Δ (.eval σ e v)

abbrev WhnfD (W : World) (Δ : Ctx) (v r : CVal) : Prop := Derives W Δ (.whnf v r)

abbrev ConvD (W : World) (Δ : Ctx) (x y : CVal) : Prop := Derives W Δ (.conv x y)

/-- A recorded conversion in orientation `dir`, including an unordered cache hit. -/
theorem ConvD.oriented {W Δ x y} (h : ConvD W Δ x y ∨ ConvD W Δ y x) :
    ∃ dir : Bool, (dir = true → ConvD W Δ x y) ∧ (dir = false → ConvD W Δ y x) := by
  rcases h with h | h
  · exact ⟨true, fun _ => h, fun h' => absurd h' (by decide)⟩
  · exact ⟨false, fun h' => absurd h' (by decide), fun _ => h⟩

/-- A conditional recorded conversion yields evidence in either orientation. -/
theorem ConvD.of_oriented {W Δ x y} {dir : Bool} (h₁ : dir = true → ConvD W Δ x y)
    (h₂ : dir = false → ConvD W Δ y x) : ConvD W Δ x y ∨ ConvD W Δ y x := by
  cases dir
  · exact .inr (h₂ rfl)
  · exact .inl (h₁ rfl)

/-- Conditional congruence evidence preserves its recorded orientation. -/
theorem Derives.cong_of_oriented {W Δ x y} {dir : Bool}
    (forward : dir = true → Derives W Δ (.cong x y))
    (backward : dir = false → Derives W Δ (.cong y x)) :
    Derives W Δ (.cong x y) ∨ Derives W Δ (.cong y x) := by
  cases dir
  · exact .inr (backward rfl)
  · exact .inl (forward rfl)

abbrev InferD (W : World) (Δ : Ctx) (g : Grade) (σ : CEnv) (e : Std.U32) (τ : CVal) : Prop :=
  Derives W Δ (.infer g σ e τ)

abbrev VTypeD (W : World) (Δ : Ctx) (g : Grade) (v τ : CVal) : Prop :=
  Derives W Δ (.vtype g v τ)

abbrev InstD (W : World) (Δ : Ctx) (p a τ : CVal) : Prop :=
  Derives W Δ (.inst p a τ)

abbrev ProjTypeD (W : World) (Δ : Ctx) (g : Grade) (s st : CVal) (n : Std.U32) (i : Nat)
    (τ : CVal) : Prop := Derives W Δ (.projType g s st n i τ)

/-- A type's weak head normal form is a sort. -/
abbrev SortOf (W : World) (Δ : Ctx) (T : CVal) (u : Lvl) : Prop := WhnfD W Δ T (.sort u)

/-! ### Inverting tag variants

A tag variant of a code has its shape: sorts, literals and the unused code
are their only variants, rigid and local heads keep their types, and a
constant head keeps its handle and levels. -/

/-- Avoidance rules exclude every occurrence rule at the same index. -/
theorem Avoids.not_mentions {W e i} (ha : Avoids W e i) : ¬ Mentions W e i := by
  induction ha <;> intro hm <;> cases hm <;> simp_all

theorem TagVariant.sort_inv {fits u c} (h : TagVariant fits (.sort u) c) : c = .sort u := by
  cases h; rfl

theorem TagVariant.nat_inv {fits k c} (h : TagVariant fits (.nat k) c) : c = .nat k := by
  cases h; rfl

theorem TagVariant.str_inv {fits e c} (h : TagVariant fits (.str e) c) : c = .str e := by
  cases h; rfl

theorem TagVariant.neutral_inv {fits h es c} (hv : TagVariant fits (.neutral h es) c) :
    ∃ h' es', c = .neutral h' es' ∧ CHead.TagVariant fits h h' ∧ CElim.TagVariants fits es es' := by
  cases hv with
  | neutral hh hs => exact ⟨_, _, rfl, hh, hs⟩

theorem CHead.TagVariant.rigid_inv {fits k ty h} (hv : CHead.TagVariant fits (.rigid k ty) h) :
    h = .rigid k ty := by
  cases hv; rfl

theorem CHead.TagVariant.loc_inv {fits id i ty val h} (hv : CHead.TagVariant fits (.loc id i ty val) h) :
    h = .loc id i ty val := by
  cases hv; rfl

theorem CHead.TagVariant.const_inv {fits n us c h} (hv : CHead.TagVariant fits (.const n us c) h) :
    ∃ c', h = .const n us c' ∧ fits n c ∧ fits n c' := by
  cases hv with
  | const hc hc' => exact ⟨_, rfl, hc, hc'⟩

theorem CElim.TagVariants.nil_inv {fits es} (hv : CElim.TagVariants fits [] es) : es = [] := by
  cases hv; rfl

theorem CElim.TagVariants.app_inv {fits a es es'} (hv : CElim.TagVariants fits (.app a :: es) es') :
    ∃ a' es'', es' = .app a' :: es'' ∧ TagVariant fits a a' ∧ CElim.TagVariants fits es es'' := by
  cases hv with
  | app ha hs => exact ⟨_, _, rfl, ha, hs⟩

/-- Each application argument of a variant spine varies one of the spine's. -/
theorem CElim.TagVariants.app_rev {fits} :
    ∀ {es es' : List CElim}, CElim.TagVariants fits es es' → ∀ a', CElim.app a' ∈ es' →
      ∃ a, CElim.app a ∈ es ∧ TagRel fits .val a a'
  | [], _, h => by cases h; simp
  | .app x :: es, _, h => by
    cases h with
    | app hx hr =>
      intro a' ha'
      rcases List.mem_cons.mp ha' with he | he
      · cases he; exact ⟨x, List.mem_cons_self, hx⟩
      · obtain ⟨a, ha, hv⟩ := CElim.TagVariants.app_rev hr a' he
        exact ⟨a, List.mem_cons_of_mem _ ha, hv⟩
  | .proj n i :: es, _, h => by
    cases h with
    | proj hr =>
      intro a' ha'
      rcases List.mem_cons.mp ha' with he | he
      · cases he
      · obtain ⟨a, ha, hv⟩ := CElim.TagVariants.app_rev hr a' he
        exact ⟨a, List.mem_cons_of_mem _ ha, hv⟩

/-- Corresponding cells of variant cell lists: both empty, or variant values. -/
def CellVariant (fits : U32 → nbe.Class → Prop) (o o' : Option CVal) : Prop :=
  (o = none ∧ o' = none) ∨ ∃ a a', o = some a ∧ o' = some a' ∧ TagVariant fits a a'

theorem cellsVariant_forall₂ {fits} :
    ∀ {cs cs' : List (Option CVal)}, TagRel fits .cells cs cs' → List.Forall₂ (CellVariant fits) cs cs'
  | [], _, h => by cases h; exact .nil
  | Option.none :: _, _, h => by
    cases h with
    | none hr => exact .cons (Or.inl ⟨rfl, rfl⟩) (cellsVariant_forall₂ hr)
  | Option.some _ :: _, _, h => by
    cases h with
    | some hx hr => exact .cons (Or.inr ⟨_, _, rfl, rfl, hx⟩) (cellsVariant_forall₂ hr)

theorem cellVariant_rev {fits} :
    ∀ {cs cs' : List (Option CVal)}, List.Forall₂ (CellVariant fits) cs cs' → ∀ (i : Nat) (a' : CVal),
      (cs'[i]?).join = some a' → ∃ a, (cs[i]?).join = some a ∧ TagVariant fits a a'
  | _, _, .nil => by simp
  | _, _, .cons hc hr => by
    intro i a' h'
    cases i with
    | zero =>
      rcases hc with ⟨rfl, rfl⟩ | ⟨a, a'', rfl, rfl, hv⟩
      · simp at h'
      · simp at h'; subst h'; exact ⟨a, rfl, hv⟩
    | succ i => simpa using cellVariant_rev hr i a' (by simpa using h')

theorem cellVariant_isSome {fits} :
    ∀ {cs cs' : List (Option CVal)}, List.Forall₂ (CellVariant fits) cs cs' → ∀ i : Nat,
      ((cs[i]?).join).isSome → ((cs'[i]?).join).isSome
  | _, _, .nil => by simp
  | _, _, .cons hc hr => by
    intro i h'
    cases i with
    | zero =>
      rcases hc with ⟨rfl, rfl⟩ | ⟨a, a'', rfl, rfl, hv⟩
      · simp at h'
      · simp
    | succ i => simpa using cellVariant_isSome hr i (by simpa using h')

/-- Each cell of a variant environment varies the environment's. -/
theorem CEnv.TagVariant.cell_rev {fits σ σ'} (h : CEnv.TagVariant fits σ σ') {i a'}
    (h' : σ'.cell i = some a') : ∃ a, σ.cell i = some a ∧ _root_.Kernel.Proof.Nbe.TagVariant fits a a' := by
  cases h with
  | env hc => exact cellVariant_rev (cellsVariant_forall₂ hc) i a' h'

/-- A variant environment has the cells the environment has. -/
theorem CEnv.TagVariant.cell_isSome {fits σ σ'} (h : CEnv.TagVariant fits σ σ') {i}
    (h' : (σ.cell i).isSome) : (σ'.cell i).isSome := by
  cases h with
  | env hc => exact cellVariant_isSome (cellsVariant_forall₂ hc) i h'

/-- A variant of an appended spine is an appended variant. -/
theorem CElim.TagVariants.append_inv {fits} :
    ∀ {first rest es' : List CElim}, CElim.TagVariants fits (first ++ rest) es' →
      ∃ first' rest', es' = first' ++ rest' ∧ CElim.TagVariants fits first first' ∧
        CElim.TagVariants fits rest rest'
  | [], _, _, h => ⟨[], _, rfl, .nil, h⟩
  | .app _ :: _, _, _, h => by
    cases h with
    | app ha hr =>
      obtain ⟨first', rest', rfl, hf, hr'⟩ := CElim.TagVariants.append_inv hr
      exact ⟨_ :: first', rest', rfl, .app ha hf, hr'⟩
  | .proj _ _ :: _, _, _, h => by
    cases h with
    | proj hr =>
      obtain ⟨first', rest', rfl, hf, hr'⟩ := CElim.TagVariants.append_inv hr
      exact ⟨_ :: first', rest', rfl, .proj hf, hr'⟩

/-- A variant of an application-only spine is application-only. -/
theorem CElim.TagVariants.noProj {fits} :
    ∀ {es es' : List CElim}, CElim.TagVariants fits es es' → NoProj es → NoProj es'
  | [], _, h, _ => by cases h; intro e he; simp at he
  | .app _ :: _, _, h, hn => by
    cases h with
    | app _ hr =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨_, rfl⟩
      · exact CElim.TagVariants.noProj hr (fun e' he' => hn e' (List.mem_cons_of_mem _ he')) e he
  | .proj _ _ :: _, _, _, hn => by
    obtain ⟨_, h⟩ := hn _ List.mem_cons_self
    cases h

/-- Freshness at each kind of tagged code. -/
def TagKind.FreshAt (k : Nat) : (kind : TagKind) → kind.Code → Prop
  | .val, c => CVal.Fresh k c
  | .head, h => CHead.Fresh k h
  | .spine, es => CElim.FreshAll k es
  | .env, σ => CEnv.Fresh k σ
  | .cells, cs => CEnv.FreshCells k cs

/-- Tag variation keeps freshness: it keeps the rigid heads. -/
theorem TagRel.freshAt_iff {fits kind l r} (k : Nat) (h : TagRel fits kind l r) :
    kind.FreshAt k l ↔ kind.FreshAt k r := by
  induction h <;> simp_all [TagKind.FreshAt, CVal.Fresh, CHead.Fresh, CElim.FreshAll, CEnv.Fresh,
    CEnv.FreshCells]

theorem TagVariant.fresh_iff {fits c c'} (k : Nat) (h : TagVariant fits c c') : c.Fresh k ↔ c'.Fresh k :=
  TagRel.freshAt_iff k h

/-- A variant of a rigid or local variable is itself. -/
theorem TagVariant.var_inv {fits h c} (hh : ∀ h', CHead.TagVariant fits h h' → h' = h)
    (hv : TagVariant fits (.neutral h []) c) : c = .neutral h [] := by
  obtain ⟨h', es', rfl, hh', hs⟩ := hv.neutral_inv
  rw [hh h' hh', hs.nil_inv]

/-! ### Inverting value typing through tag variants

A value-typing memo may type a tag variant (`vtypeVariant`). Atoms and
variables are their own variants up to constant tags, so their typings invert
as without the rule: a variable by its head type, a constant by its head type
at some class, sorts, literals and strings by their rules. -/

/-- A variable (a head its variants keep) with an empty spine is typed by its head type. -/
theorem VTypeD.headNil_inv {W Δ g h τ} (hh : ∀ h', CHead.TagVariant W.ClassFits h h' → h' = h)
    (typed : VTypeD W Δ g (.neutral h []) τ) : Derives W Δ (.headTy g h τ) := by
  unfold VTypeD at typed
  generalize hf : Form.vtype g (.neutral h []) τ = f at typed
  induction typed generalizing τ with
  | vNeutral head spine => cases hf; cases spine; exact head
  | vPiIO pi => cases hf; exact pi.elim
  | vtypeVariant variant _ ih => cases hf; exact ih (by rw [variant.var_inv hh])
  | _ => cases hf

/-- A constant with an empty spine is typed by its head type at a fitting class. -/
theorem VTypeD.constNil_inv {W Δ g n us c τ} (typed : VTypeD W Δ g (.neutral (.const n us c) []) τ) :
    ∃ c', Derives W Δ (.headTy g (.const n us c') τ) := by
  unfold VTypeD at typed
  generalize hf : Form.vtype g (.neutral (.const n us c) []) τ = f at typed
  induction typed generalizing c τ with
  | vNeutral head spine => cases hf; cases spine; exact ⟨_, head⟩
  | vPiIO pi => cases hf; exact pi.elim
  | vtypeVariant variant _ ih =>
    cases hf
    obtain ⟨_, _, rfl, head, spine⟩ := variant.neutral_inv
    obtain ⟨c', rfl, -, -⟩ := head.const_inv
    obtain rfl := spine.nil_inv
    exact ih rfl
  | _ => cases hf

/-- A sort's value type is its successor, at an allowed level when full. -/
theorem VTypeD.sort_inv {W Δ g u τ} (typed : VTypeD W Δ g (.sort u) τ) :
    τ = .sort u.succ ∧ (g = .full → Δ.Allows u) := by
  unfold VTypeD at typed
  generalize hf : Form.vtype g (.sort u) τ = f at typed
  induction typed generalizing τ with
  | vSortIO => cases hf; exact ⟨rfl, fun h => by cases h⟩
  | vSortFull allowed => cases hf; exact ⟨rfl, fun _ => allowed⟩
  | vPiIO pi => cases hf; exact pi.elim
  | vtypeVariant variant _ ih => cases hf; exact ih (by rw [variant.sort_inv])
  | _ => cases hf

/-- A numeral's value type is the named natural number type. -/
theorem VTypeD.nat_inv {W Δ g k τ} (typed : VTypeD W Δ g (.nat k) τ) :
    ∃ n, W.Known W.known.nat n ∧ W.Named n [] τ := by
  unfold VTypeD at typed
  generalize hf : Form.vtype g (.nat k) τ = f at typed
  induction typed generalizing τ with
  | vNat known named => cases hf; exact ⟨_, known, named⟩
  | vPiIO pi => cases hf; exact pi.elim
  | vtypeVariant variant _ ih => cases hf; exact ih (by rw [variant.nat_inv])
  | _ => cases hf

/-- A string literal's value type is its string type. -/
theorem VTypeD.str_inv {W Δ g e τ} (typed : VTypeD W Δ g (.str e) τ) :
    Derives W Δ (.stringType g (.str e) τ) := by
  unfold VTypeD at typed
  generalize hf : Form.vtype g (.str e) τ = f at typed
  induction typed generalizing τ with
  | vStr string => cases hf; exact string
  | vPiIO pi => cases hf; exact pi.elim
  | vtypeVariant variant _ ih => cases hf; exact ih (by rw [variant.str_inv])
  | _ => cases hf

end Kernel.Proof.Nbe
