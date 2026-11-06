import JS.Types.Judgment

/-!
# Value and store typing

The meaning of the types relative to the machine state. A store typing assigns each object
typed code can reach a stable storage type, and each environment record the types of its
bindings. Aliases share the storage type, so a narrow view and a wide view of one object agree on
what may be written: a value has an object type when the object's storage type is a subtype.

A closure is typed syntactically: its code has a typing derivation in a context that its
captured environment matches. A built-in function is typed by its contract (`LibraryOK`), stated
with the interpreter's own call.
-/

namespace JS.Types

open JSString (ofString)

/-- The storage type of an object: an ordinary object with these properties, a dense array, a
dense array of fixed length, or a function object. -/
inductive ObjTy where
  | record (fields : List Field)
  | array (elem : Ty)
  | tuple (elems : List Ty)
  | function (F : Ty)

/-- The type of an object with a storage type, as a view. -/
def ObjTy.view : ObjTy → Ty
  | .record fs => .object fs
  | .array t => .array t false
  | .tuple ts => .tuple ts false
  | .function F => F

structure StoreTy where
  objs : Loc → Option ObjTy
  /-- The declared types of the bindings of an environment record. -/
  envs : EnvLoc → Option (List (String × Ty))

/-- Allocation and declaration extend a store typing; existing storage types never change. -/
def WorldExtends (W W' : StoreTy) : Prop :=
  (∀ l d, W.objs l = some d → W'.objs l = some d) ∧
  (∀ l bs, W.envs l = some bs → ∃ bs', W'.envs l = some bs' ∧ ∀ b ∈ bs, b ∈ bs')

infix:50 " ≼ " => WorldExtends

mutual

/-- A value has a closed type. -/
def ValueHasType (W : StoreTy) (v : Value) : Ty → Prop
  | .never | .var _ => False
  | .unknown => True
  | .undefined => v = .undefined
  | .null => v = .null
  | .boolean => ∃ b, v = .bool b
  | .number => ∃ n, v = .number n
  | .nat => ∃ n, v = .number n ∧ Number.isNatValued n = true
  | .string => ∃ s, v = .string s
  | .lit (.bool b) => v = .bool b
  | .lit (.num n) => ∃ m, v = .number m ∧ Number.equal m n = true
  | .lit (.str s) => v = .string s
  | .union ms => AnyHasType W v ms
  | t@(.array ..) | t@(.tuple ..) | t@(.object _) | t@(.fn ..) =>
    ∃ l d, v = .object l ∧ W.objs l = some d ∧ sub d.view t = true

def AnyHasType (W : StoreTy) (v : Value) : List Ty → Prop
  | [] => False
  | t :: ts => ValueHasType W v t ∨ AnyHasType W v ts

end

/-- Arguments for parameter types and a rest element type, missing ones being `undefined`. -/
def ArgsHaveTypes (W : StoreTy) : List Value → List Ty → Option Ty → Prop
  | [], ps, _ => ∀ p ∈ ps, ValueHasType W .undefined p
  | v :: vs, p :: ps, rest => ValueHasType W v p ∧ ArgsHaveTypes W vs ps rest
  | v :: vs, [], some r => ValueHasType W v r ∧ ArgsHaveTypes W vs [] (some r)
  | _ :: vs, [], none => ArgsHaveTypes W vs [] none

/-- `env` resolves `x` to the record `l` (ResolveBinding), without reaching an unmodelled name. -/
inductive Resolves (s : State) : EnvLoc → String → EnvLoc → Prop
  | here : s.env? env = some e → (e.vars.lookup x).isSome = true → Resolves s env x env
  | outer : s.env? env = some e → (e.vars.lookup x).isNone = true → e.unmodelled.contains x = false →
      e.outer = some o → Resolves s o x l → Resolves s env x l

/-- The binding of `x` that `env` resolves to. -/
def BindingAt (s : State) (env : EnvLoc) (x : String) (l : EnvLoc) (b : Binding) : Prop :=
  Resolves s env x l ∧ ∃ e, s.env? l = some e ∧ e.vars.lookup x = some b

/-- The `this` value `env` resolves to (ResolveThisBinding). -/
inductive ThisIs (s : State) : EnvLoc → Value → Prop
  | here : s.env? env = some e → e.thisBinding = some tb → tb.value = some v → ThisIs s env v
  | outer : s.env? env = some e → e.thisBinding = none → e.outer = some o → ThisIs s o v →
      ThisIs s env v
  | global : s.env? env = some e → e.thisBinding = none → e.outer = none → ThisIs s env .undefined

/-- An environment matches a typing context with flow facts under a substitution `σ` for the
context's type parameters: each variable resolves to a binding of its declared storage type,
initialized with a value of its current type unless it is in its temporal dead zone; bounds facts
hold; closures that may read a binding in its temporal dead zone are accounted for in
`captured`; and `this` has its type. -/
def EnvMatches (W : StoreTy) (s : State) (env : EnvLoc) (Γ : Ctx) (σ : List (String × Ty)) : Fl → Prop
  | none => False
  | some Φ =>
    (∀ x vt, Γ.lookup x = some vt → ∃ l b bs, BindingAt s env x l b ∧ W.envs l = some bs ∧
      (x, vt.ty.subst σ) ∈ bs ∧ (vt.mutable = true → b.mutable = true) ∧
      (Φ.uninit.contains x = false → ∃ v, b.value = some v ∧
        ∀ t, Φ.typeOf Γ x = some t → ValueHasType W v (t.subst σ))) ∧
    (∀ i a, (i, a) ∈ Φ.bounds → ∃ la ba loc len w n, BindingAt s env a la ba ∧ ba.value = some (.object loc) ∧
      (s.obj? loc).map (·.kind) = some (.array len w) ∧ IdxValue s env i n ∧ n < len) ∧
    (∀ x, Φ.uninit.contains x = true → ClosureMayRead s env x → Φ.captured.contains x = true) ∧
    (∃ v, ThisIs s env v ∧ ValueHasType W v (Γ.this.subst σ))
where
  /-- The natural number an index denotes. -/
  IdxValue (s : State) (env : EnvLoc) : Idx → Nat → Prop
    | .lit n, m => n = m
    | .var x, m => ∃ l b v, BindingAt s env x l b ∧ b.value = some (.number v) ∧
        v.toRat? = some (m : Rat)
  /-- Some closure in the store captures an environment in which `x` resolves as from `env`, and
  its code mentions `x`. -/
  ClosureMayRead (s : State) (env : EnvLoc) (x : String) : Prop :=
    ∃ loc o c f l, s.obj? loc = some o ∧ o.kind = .closure c ∧ c.code = .function f ∧
      Resolves s c.env x l ∧ Resolves s env x l ∧ x ∈ f.summary.closure.inner

/-- A closure has a function type: its code is typed in a context its captured environment
matches, under a substitution for the context's type parameters. -/
def ClosureHasType (W : StoreTy) (s : State) (c : Closure) (F : Ty) : Prop :=
  ∃ f Γc F₀ σ, c.code = .function f ∧ HasFunction Γc f F₀ ∧ F₀.subst σ = F ∧ σ.map (·.1) = Γc.tvars ∧
    EnvMatches W s c.env Γc σ (some (entryFlow []))

/-- The parts of an array's representation its storage type fixes beyond its elements. -/
def ArrayRest (W : StoreTy) (s : State) (o : Obj) (t : Ty) : Prop :=
  o.proto = some s.intrinsics.arrayPrototype ∧ o.extensible = true ∧
  ∀ k p, (k, p) ∈ o.props → (∃ n, k = .string n) ∧ k ≠ .ofString "constructor" ∧
    ∃ v w e c, p = .data v w e c ∧ ValueHasType W v t

/-- A named property is absent throughout a prototype chain. -/
inductive PrototypeLacks (s : State) (name : PropertyKey) : Option Loc → Prop
  | root : PrototypeLacks s name none
  | step {loc : Loc} {o : Obj} : s.obj? loc = some o → o.ownProperty? name = none →
      o.unmodelled.contains name = false → PrototypeLacks s name o.proto →
      PrototypeLacks s name (some loc)

/-- The value of a named data property, following prototypes when an own property is absent. -/
inductive FieldRead (s : State) (name : PropertyKey) : Obj → Value → Prop
  | own {o : Obj} {v : Value} {w e c : Bool} :
      o.ownProperty? name = some (.data v w e c) → FieldRead s name o v
  | root {o : Obj} : o.ownProperty? name = none → o.unmodelled.contains name = false →
      o.proto = none → FieldRead s name o .undefined
  | inherited {o p : Obj} {loc : Loc} {v : Value} : o.ownProperty? name = none →
      o.unmodelled.contains name = false → o.proto = some loc → s.obj? loc = some p →
      FieldRead s name p v → FieldRead s name o v

/-- An object agrees with its storage type. Properties a record type does not mention are
unconstrained; an absent optional property is not unmodelled and is absent throughout the prototype chain. Arrays have length below 2^32 and are dense and extensible,
with a writable length and no Symbol-keyed own properties; their elements are writable, enumerable and
configurable data properties, and no own property shadows `Array.prototype.constructor`. -/
def ObjOK (W : StoreTy) (s : State) (o : Obj) : ObjTy → Prop
  | .record fs =>
    o.kind = .ordinary ∧ o.extensible = true ∧
    ∀ n m t, (n, m, t) ∈ fs →
      match o.props.lookup (.ofString n) with
      | some (.data v w _ _) => ValueHasType W v t ∧ (m.readonly = false → w = true)
      | some (.accessor ..) => False
      | none => m.optional = true ∧ o.unmodelled.contains (.ofString n) = false ∧
        PrototypeLacks s (.ofString n) o.proto
  | .array t =>
    (∃ len, o.kind = .array len true ∧ len < 2^32 ∧ ∀ i < len, ∃ v,
      o.props.lookup (.ofNat i) = some (.data v true true true) ∧ ValueHasType W v t) ∧
    ArrayRest W s o t
  | .tuple ts =>
    (o.kind = .array ts.length true ∧ ts.length < 2^32 ∧ ∀ i (h : i < ts.length), ∃ v,
      o.props.lookup (.ofNat i) = some (.data v true true true) ∧ ValueHasType W v ts[i]) ∧
    ArrayRest W s o (Ty.ofMembers ts)
  | .function F =>
    (∃ a r ps rest res, F = .fn a r ps rest res) ∧
    match o.kind with
    | .closure c => ClosureHasType W s c F
    | .builtin _ => True
    | _ => False

/-- A state agrees with a store typing: every typed object and environment record exists and
agrees with its type, initialized bindings hold values of their declared types, and prototype
and environment chains point backwards in the stores, so they are acyclic. -/
def StoreOK (W : StoreTy) (s : State) : Prop :=
  (∀ l d, W.objs l = some d → ∃ o, s.obj? l = some o ∧ ObjOK W s o d) ∧
  (∀ l bs, W.envs l = some bs → ∃ e, s.env? l = some e ∧ ∀ x t, (x, t) ∈ bs →
    ∃ b, e.vars.lookup x = some b ∧ ∀ v, b.value = some v → ValueHasType W v t) ∧
  (∀ l o p, s.obj? l = some o → o.proto = some p → p < l) ∧
  (∀ l e o, s.env? l = some e → e.outer = some o → o < l)

/-- The outcome of a call of a function of type `fn [] recv ps rest res` (instantiated). -/
def CallOutcome (W : StoreTy) (res : Ty) : Except Abort Value × State → Prop
  | (.ok v, s') => ∃ W', W ≼ W' ∧ StoreOK W' s' ∧ ValueHasType W' v res
  | (.error (.throw _), s') => ∃ W', W ≼ W' ∧ StoreOK W' s'
  | (.error .outOfFuel, _) => True
  | (.error (.unsupported _), _) => False

/-- A function object behaves as its type says when called through the interpreter, for every
argument and receiver of the parameter types, in every later world. -/
def CallOK (W : StoreTy) (f : Value) (F : Ty) : Prop :=
  ∀ tps recv ps rest res σ, F = .fn tps recv ps rest res → σ.map (·.1) = tps →
  ∀ W' s k thisV args, W ≼ W' → StoreOK W' s → ValueHasType W' thisV (recv.subst σ) →
    ArgsHaveTypes W' args (ps.map (·.subst σ)) (rest.map (·.subst σ)) →
    CallOutcome W' (res.subst σ) ((callFunction k f thisV args).run s)

/-- The realm and the library objects behave as the library types say: the globals typed code
may name are bound in the global environment to values of their types; the built-in functions
typed code can reach satisfy their contracts; and `Object.prototype` and `Array.prototype`
have no properties that would be found for an absent optional property or array element. -/
def LibraryOK (W : StoreTy) (s : State) : Prop :=
  (∀ x vt, globals.lookup x = some vt → ∃ b v, BindingAt s s.globalEnv x s.globalEnv b ∧
    b.value = some v ∧ ValueHasType W v vt.ty) ∧
  (∀ l F o name, W.objs l = some (.function F) → s.obj? l = some o → o.kind = .builtin name →
    CallOK W (.object l) F) ∧
  (∀ k, (∃ o, s.obj? s.intrinsics.arrayPrototype = some o ∧ (o.ownProperty? k).isSome) →
    k.isArrayIndex? = none)

end JS.Types
