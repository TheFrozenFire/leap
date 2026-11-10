module

public import Proof.Spec.Storage
public import ConLeche.Denotes

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Spec

noncomputable section

/-- Append-only growth: every occupied index retains its value. -/
def ArenaExtends (a b : verified_arena.Arena α) : Prop :=
  ∀ (i : Nat) x, (arenaData a)[i]? = some x → (arenaData b)[i]? = some x

theorem ArenaExtends.refl (a : verified_arena.Arena α) : ArenaExtends a a :=
  fun _ _ h => h

theorem ArenaExtends.trans {a b c : verified_arena.Arena α}
    (h : ArenaExtends a b) (h' : ArenaExtends b c) : ArenaExtends a c :=
  fun i x hi => h' i x (h i x hi)

theorem arenaExtends_of_prefix {a b : verified_arena.Arena α}
    (h : arenaData a <+: arenaData b) : ArenaExtends a b := by
  obtain ⟨xs, hx⟩ := h
  intro i x hi
  rw [← hx]
  rw [List.getElem?_append_left (List.getElem_of_getElem? hi).choose]
  exact hi

/-- The natural number represented by the BigUint model. -/
def NatReads (b : num_bigint.biguint.BigUint) (n : Nat) : Prop := n = b.val

/-- A BigUint has exactly one mathematical reading. -/
theorem NatReads.functional {b n m} (h : NatReads b n) (h' : NatReads b m) : n = m :=
  h.trans h'.symm

/-- Successful digit extraction agrees with the BigUint reading. -/
theorem NatReads.digits {b n ds} (h : NatReads b n)
    (hd : num_bigint.biguint.BigUint.to_u32_digits b = ok ds) :
    num_bigint.biguint.BigUint.digitsValue ds.val = n := by
  rw [h, (num_bigint.biguint.BigUint.to_u32_digits_value b ds hd).2]

/-- The bytes of a Rust string slice, before UTF-8 decoding. -/
def strBytes (s : Str) : ByteArray :=
  ⟨(s.val.map fun b => UInt8.ofNat b.val).toArray⟩

/-- A Rust string reads only through successful UTF-8 decoding. -/
def StrReads (s : Str) (text : String) : Prop := String.fromUTF8? (strBytes s) = some text

theorem StrReads.functional {s a b} (h : StrReads s a) (h' : StrReads s b) : a = b := by
  unfold StrReads at *
  rw [h] at h'
  exact Option.some.inj h'

/-- Structural names, rather than their escaped diagnostic rendering, read as Lean names. -/
inductive NameReads (a : verified_arena.Arena env.NameKey) : Std.U32 → Lean.Name → Prop
  | root {i} : (arenaData a)[i.val]? = some .Root → NameReads a i .anonymous
  | str {i p s n text} : (arenaData a)[i.val]? = some (.Str p s) →
      NameReads a p n → StrReads (alloc.sync.Arc.deref s) text → NameReads a i (.str n text)
  | num {i p b n k} : (arenaData a)[i.val]? = some (.Num p b) →
      NameReads a p n → NatReads b k → NameReads a i (.num n k)

theorem NameReads.functional {a i n m} (h : NameReads a i n) (h' : NameReads a i m) : n = m := by
  induction h generalizing m <;> cases h' <;>
    simp_all only [Option.some.injEq] <;>
    grind [StrReads.functional, NatReads.functional]

theorem NameReads.mono {a b i n} (h : NameReads a i n) (hab : ArenaExtends a b) :
    NameReads b i n := by
  induction h with
  | root hi => exact .root (hab _ _ hi)
  | str hi _ hs ih => exact .str (hab _ _ hi) ih hs
  | num hi _ hn ih => exact .num (hab _ _ hi) ih hn

/-- Arena universe expressions read as con-leche levels, with structural parameter names. -/
inductive LevelReads (names : verified_arena.Arena env.NameKey)
    (a : verified_arena.Arena level_ast.Univ) : Std.U32 → ConLeche.Level → Prop
  | zero {i} : (arenaData a)[i.val]? = some .Zero → LevelReads names a i .zero
  | param {i p n} : (arenaData a)[i.val]? = some (.Param p) → NameReads names p n →
      LevelReads names a i (.param (ConLeche.Name.ofLeanName n))
  | succ {i j u} : (arenaData a)[i.val]? = some (.Succ j) → LevelReads names a j u →
      LevelReads names a i (.succ u)
  | max {i j k u v} : (arenaData a)[i.val]? = some (.Max j k) →
      LevelReads names a j u → LevelReads names a k v → LevelReads names a i (.max u v)
  | imax {i j k u v} : (arenaData a)[i.val]? = some (.IMax j k) →
      LevelReads names a j u → LevelReads names a k v → LevelReads names a i (.imax u v)

theorem LevelReads.functional {names a i u v}
    (h : LevelReads names a i u) (h' : LevelReads names a i v) : u = v := by
  induction h generalizing v <;> cases h' <;> simp_all <;> grind [NameReads.functional]

theorem LevelReads.mono {names names' a b i u} (h : LevelReads names a i u)
    (hn : ArenaExtends names names') (ha : ArenaExtends a b) : LevelReads names' b i u := by
  induction h with
  | zero hi => exact .zero (ha _ _ hi)
  | param hi hp => exact .param (ha _ _ hi) (hp.mono hn)
  | succ hi _ ih => exact .succ (ha _ _ hi) ih
  | max hi _ _ ih ih' => exact .max (ha _ _ hi) ih ih'
  | imax hi _ _ ih ih' => exact .imax (ha _ _ hi) ih ih'

/-- Reading a finite list through a partial functional relation. -/
theorem forall₂_functional {r : α → β → Prop}
    (hf : ∀ {a b c}, r a b → r a c → b = c)
    {xs ys zs} (h : List.Forall₂ r xs ys) (h' : List.Forall₂ r xs zs) : ys = zs := by
  induction h generalizing zs with
  | nil => cases h'; rfl
  | cons h hs ih => cases h' with
    | cons h' hs' => rw [hf h h', ih hs']

/-- The empty representation and the shared nonempty representation of universe arguments. -/
def universeIds : expr_ast.universe_args.UniverseArgs → List Std.U32
  | none => []
  | some us => (alloc.sync.Arc.deref us).val

/-- `Free i` reads as con-leche's typed de Bruijn-level local, using an explicit local-type assignment. It is never confused with `Bound i`: binders shift indices but do not shift levels. `ConLeche.Denotes` is a relation for closed expressions; a later open-term semantic contract must close these fvars using its satisfying local assignment. Stored declarations use `noLocals`. -/
inductive ExprReads (t : term.Terms) (e : env.Environment)
    (localTypes : Std.U32 → Option ConLeche.Expr) : Std.U32 → ConLeche.Expr → Prop
  | bound {i j} : (arenaData t.scope.nodes)[i.val]? = some (.Bound j) →
      ExprReads t e localTypes i (.bvar j.val)
  | free {i j ty} : (arenaData t.scope.nodes)[i.val]? = some (.Free j) →
      localTypes j = some ty → ExprReads t e localTypes i (.fvar j.val ty)
  | sort {i j u} : (arenaData t.scope.nodes)[i.val]? = some (.Sort j) →
      LevelReads e.name_keys t.u.levels j u → ExprReads t e localTypes i (.sort u)
  | const {i n us nm levels} : (arenaData t.scope.nodes)[i.val]? = some (.Const n us) →
      NameReads e.name_keys n nm → List.Forall₂ (LevelReads e.name_keys t.u.levels) (universeIds us) levels →
      ExprReads t e localTypes i (.const (ConLeche.Name.ofLeanName nm) levels)
  | app {i f a F A} : (arenaData t.scope.nodes)[i.val]? = some (.App f a) →
      ExprReads t e localTypes f F → ExprReads t e localTypes a A → ExprReads t e localTypes i (.app F A)
  | lam {i a b A B} : (arenaData t.scope.nodes)[i.val]? = some (.Lam a b) →
      ExprReads t e localTypes a A → ExprReads t e localTypes b B → ExprReads t e localTypes i (.lam A B)
  | pi {i a b A B} : (arenaData t.scope.nodes)[i.val]? = some (.Pi a b) →
      ExprReads t e localTypes a A → ExprReads t e localTypes b B → ExprReads t e localTypes i (.forallE A B)
  | letE {i a v b A V B} : (arenaData t.scope.nodes)[i.val]? = some (.Let a v b) →
      ExprReads t e localTypes a A → ExprReads t e localTypes v V → ExprReads t e localTypes b B →
      ExprReads t e localTypes i (.letE A V B)
  | proj {i n j a nm A} : (arenaData t.scope.nodes)[i.val]? = some (.Proj n j a) →
      NameReads e.name_keys n nm → ExprReads t e localTypes a A →
      ExprReads t e localTypes i (.proj (ConLeche.Name.ofLeanName nm) j.val A)
  | nat {i b n} : (arenaData t.scope.nodes)[i.val]? = some (.Nat b) →
      NatReads (alloc.sync.Arc.deref b) n → ExprReads t e localTypes i (.lit (.natVal n))
  | str {i s} : (arenaData t.scope.nodes)[i.val]? = some (.Str s) →
      ExprReads t e localTypes i (.lit (.strVal (alloc.sync.Arc.deref s)))

/-- The local-type assignment for closed declaration syntax. -/
def noLocals : Std.U32 → Option ConLeche.Expr := fun _ => none

theorem ExprReads.functional {t e locals i a b}
    (h : ExprReads t e locals i a) (h' : ExprReads t e locals i b) : a = b := by
  induction h generalizing b <;> cases h' <;>
    simp_all <;> grind [NameReads.functional, LevelReads.functional, NatReads.functional, forall₂_functional]

/-- The representation premises needed by expression stability; caches and metadata are irrelevant. -/
structure ReadingExtends (t t' : term.Terms) (e e' : env.Environment) : Prop where
  nodes : ArenaExtends t.scope.nodes t'.scope.nodes
  levels : ArenaExtends t.u.levels t'.u.levels
  names : ArenaExtends e.name_keys e'.name_keys

theorem ExprReads.mono {t t' e e' locals i a} (h : ExprReads t e locals i a)
    (he : ReadingExtends t t' e e') : ExprReads t' e' locals i a := by
  induction h with
  | bound hi => exact .bound (he.nodes _ _ hi)
  | free hi hl => exact .free (he.nodes _ _ hi) hl
  | sort hi hu => exact .sort (he.nodes _ _ hi) (hu.mono he.names he.levels)
  | const hi hn hu =>
    exact .const (he.nodes _ _ hi) (hn.mono he.names)
      (hu.imp fun _ _ h => h.mono he.names he.levels)
  | app hi _ _ ih ih' => exact .app (he.nodes _ _ hi) ih ih'
  | lam hi _ _ ih ih' => exact .lam (he.nodes _ _ hi) ih ih'
  | pi hi _ _ ih ih' => exact .pi (he.nodes _ _ hi) ih ih'
  | letE hi _ _ _ ih ih' ih'' => exact .letE (he.nodes _ _ hi) ih ih' ih''
  | proj hi hn _ ih => exact .proj (he.nodes _ _ hi) (hn.mono he.names) ih
  | nat hi hn => exact .nat (he.nodes _ _ hi) hn
  | str hi => exact .str (he.nodes _ _ hi)

/-- An explicit local declaration, with its type and optional let definition. -/
structure LocalDecl where
  type : ConLeche.Expr
  value : Option ConLeche.Expr

/-- Local types indexed by explicit `Free` levels in a telescope. -/
def localTypes (ctx : List LocalDecl) (i : Std.U32) : Option ConLeche.Expr :=
  (ctx[i.val]?).map LocalDecl.type

/-- Every explicit free local, including locals in annotations, precedes the given telescope boundary. NbE head levels are outside this namespace. -/
def LocallyScoped (bound : Nat) : ConLeche.Expr → Prop
  | .fvar i ty => i < bound ∧ LocallyScoped bound ty
  | .app f a | .lam f a | .forallE f a => LocallyScoped bound f ∧ LocallyScoped bound a
  | .letE a v b => LocallyScoped bound a ∧ LocallyScoped bound v ∧ LocallyScoped bound b
  | .proj _ _ a => LocallyScoped bound a
  | _ => True

/-- The engine's ordered explicit-local telescope reads through each preceding prefix; let values and types cannot refer to later locals. -/
def LocalContextReads (t : term.Terms) (e : env.Environment)
    (locals : List (Std.U32 × Option Std.U32)) (ctx : List LocalDecl) : Prop :=
  locals.length = ctx.length ∧ ∀ i raw decl,
    locals[i]? = some raw → ctx[i]? = some decl →
    ExprReads t e (localTypes (ctx.take i)) raw.1 decl.type ∧ LocallyScoped i decl.type ∧
    match raw.2, decl.value with
    | none, none => True
    | some v, some value => ExprReads t e (localTypes (ctx.take i)) v value ∧ LocallyScoped i value
    | _, _ => False

/-- Satisfaction of explicit locals requires membership in each local's type and equality to each let-local's value. The denotation relation is indexed by telescope prefix. -/
def LocalContextSat {V : Type _} [ConLeche.SetTheory V]
    (denotes : Nat → ConLeche.Expr → V → Prop) (ctx : List LocalDecl) (ρ : Nat → V) : Prop :=
  ∀ i decl, ctx[i]? = some decl → ∃ T, denotes i decl.type T ∧
    (ConLeche.SetTheory.Mem (ρ i) T) ∧ ∀ value, decl.value = some value → denotes i value (ρ i)

/-- The occupied arena indices on which a committed reading depends. -/
structure ReadFootprint where
  nodes : List Nat
  levels : List Nat
  names : List Nat

/-- Scratch mutation preserves the occupied slots of a specified footprint; slots outside it may be rewound or replaced. -/
structure ScratchPreserves (foot : ReadFootprint) (t t' : term.Terms)
    (e e' : env.Environment) : Prop where
  nodes : ∀ i ∈ foot.nodes, (arenaData t.scope.nodes)[i]? = (arenaData t'.scope.nodes)[i]?
  levels : ∀ i ∈ foot.levels, (arenaData t.u.levels)[i]? = (arenaData t'.u.levels)[i]?
  names : ∀ i ∈ foot.names, (arenaData e.name_keys)[i]? = (arenaData e'.name_keys)[i]?

/-- The declaration-map lookup used by the generated environment API, before error formatting. -/
def lookupDecl (e : env.Environment) (n : Std.U32) : Result (Option env.Decl) :=
  storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash
    core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket Std.U32) e.decls n

/-- The declaration table of a trusted input has a defined lookup at every handle.
This is an input-boundary invariant, independent of the opaque loader. -/
def DeclarationLookupValid (e : env.Environment) : Prop :=
  ∀ handle, ∃ declaration, lookupDecl e handle = ok declaration

/-- Reading a name directly into con-leche's structural name type. -/
def CNameReads (e : env.Environment) (i : Std.U32) (n : ConLeche.Name) : Prop :=
  ∃ ln, NameReads e.name_keys i ln ∧ n = ConLeche.Name.ofLeanName ln

theorem CNameReads.functional {e i a b} (h : CNameReads e i a) (h' : CNameReads e i b) : a = b := by
  obtain ⟨n, hn, rfl⟩ := h
  obtain ⟨m, hm, rfl⟩ := h'
  rw [hn.functional hm]

theorem CNameReads.mono {t t' e e' i n} (h : CNameReads e i n)
    (he : ReadingExtends t t' e e') : CNameReads e' i n := by
  obtain ⟨ln, hn, rfl⟩ := h
  exact ⟨ln, hn.mono he.names, rfl⟩

/-- The fields that the denotation relation reads from every declaration. -/
structure ConstantValReads (t : term.Terms) (e : env.Environment) (d : env.Decl)
    (cv : ConLeche.ConstantVal) : Prop where
  nm : CNameReads e d.name cv.name
  params : List.Forall₂ (CNameReads e) d.params.val cv.levelParams
  type : ExprReads t e noLocals d.ty cv.type

theorem ConstantValReads.functional {t e d a b}
    (h : ConstantValReads t e d a) (h' : ConstantValReads t e d b) : a = b := by
  cases a; cases b
  have := h.nm.functional h'.nm
  have := forall₂_functional (r := CNameReads e) CNameReads.functional h.params h'.params
  have := h.type.functional h'.type
  simp_all

theorem ConstantValReads.mono {t t' e e' d cv} (h : ConstantValReads t e d cv)
    (he : ReadingExtends t t' e e') : ConstantValReads t' e' d cv :=
  ⟨h.nm.mono he, h.params.imp fun _ _ h => h.mono he, h.type.mono he⟩

/-- A recursor rule's semantic syntax. Con-leche's evaluator-only fields are canonical placeholders: this reading is for `Denotes`, not a simulation of con-leche's checker. -/
inductive RuleReads (t : term.Terms) (e : env.Environment) : env.Rule → ConLeche.RecRule → Prop
  | rule {r nm rhs} : CNameReads e r.ctor nm → ExprReads t e noLocals r.rhs rhs →
      RuleReads t e r { ctor := nm, nfields := r.nfields.val, ctorParams := 0, fire := .plain, rhs := rhs }

theorem RuleReads.functional {t e r a b} (h : RuleReads t e r a) (h' : RuleReads t e r b) : a = b := by
  cases h; cases h'
  congr 1 <;> first | exact CNameReads.functional ‹_› ‹_› | exact ExprReads.functional ‹_› ‹_›

theorem RuleReads.mono {t t' e e' r v} (h : RuleReads t e r v)
    (he : ReadingExtends t t' e e') : RuleReads t' e' r v := by
  cases h with
  | rule hn hr => exact .rule (hn.mono he) (hr.mono he)

/-- The denotation image of a stored reducibility hint. -/
def hintsRead : env.Hints → ConLeche.ReducibilityHint
  | .Opaque => .opaque
  | .Abbrev => .abbrev
  | .Regular h => .regular h.val

/-- Declaration kinds preserve their types, definition bodies, inductive package names, constructor counts and recursor rules. Quotient primitives and opaque declarations expose only their signatures to `Denotes`. No con-leche evaluator capability is asserted by this reading. -/
inductive KindReads (t : term.Terms) (e : env.Environment) (cv : ConLeche.ConstantVal) :
    env.Kind → ConLeche.ConstantInfo → Prop
  | axiomK : KindReads t e cv .Axiom (.axiomInfo cv)
  | opaqueK : KindReads t e cv .Opaque (.thmInfo cv)
  | definition {v h value} : ExprReads t e noLocals v value →
      KindReads t e cv (.Definition v h) (.defnInfo cv value (hintsRead h))
  | inductiveK {np ni ctors recursive reflexive nested all ns cs} :
      List.Forall₂ (CNameReads e) all.val ns → List.Forall₂ (CNameReads e) ctors.val cs →
      KindReads t e cv (.Inductive np ni ctors recursive reflexive nested all)
        (.indInfo cv { all := ns, nparams := np.val, ctors := cs })
  | constructorK {parent np nf} :
      KindReads t e cv (.Constructor parent np nf) (.ctorInfo cv np.val nf.val)
  | recursor {np ni nm minors rules k parent rs} : List.Forall₂ (RuleReads t e) rules.val rs →
      KindReads t e cv (.Recursor np ni nm minors rules k parent)
        (.recInfo cv (np.val + nm.val + minors.val + ni.val) (np.val + nm.val + minors.val) rs)
  | quot {kind} : KindReads t e cv (.Quot kind) (.axiomInfo cv)

theorem KindReads.functional {t e cv k a b} (h : KindReads t e cv k a)
    (h' : KindReads t e cv k b) : a = b := by
  cases h <;> cases h' <;> congr 1
  all_goals first
    | exact ExprReads.functional ‹_› ‹_›
    | exact forall₂_functional (r := RuleReads t e) (fun h h' => h.functional h') ‹_› ‹_›
    | congr 1 <;> exact forall₂_functional (r := CNameReads e) (fun h h' => h.functional h') ‹_› ‹_›

theorem KindReads.mono {t t' e e' cv k v} (h : KindReads t e cv k v)
    (he : ReadingExtends t t' e e') : KindReads t' e' cv k v := by
  cases h with
  | axiomK => exact .axiomK
  | opaqueK => exact .opaqueK
  | definition hv => exact .definition (hv.mono he)
  | inductiveK hn hc => exact .inductiveK (hn.imp fun _ _ h => h.mono he) (hc.imp fun _ _ h => h.mono he)
  | constructorK => exact .constructorK
  | recursor hr => exact .recursor (hr.imp fun _ _ h => h.mono he)
  | quot => exact .quot

/-- A complete declaration reading, with its kind. -/
inductive DeclReads (t : term.Terms) (e : env.Environment) : env.Decl → ConLeche.ConstantInfo → Prop
  | decl {d cv ci} : ConstantValReads t e d cv → KindReads t e cv d.kind ci → DeclReads t e d ci

theorem DeclReads.functional {t e d a b} (h : DeclReads t e d a) (h' : DeclReads t e d b) : a = b := by
  cases h with
  | decl hv hk => cases h' with
    | decl hv' hk' => obtain rfl := hv.functional hv'; exact hk.functional hk'

theorem DeclReads.mono {t t' e e' d ci} (h : DeclReads t e d ci)
    (he : ReadingExtends t t' e e') : DeclReads t' e' d ci := by
  cases h with
  | decl hv hk => exact .decl (hv.mono he) (hk.mono he)

/-- Committed installation-boundary extension: declarations and all occupied arena slots survive. This is not required of scratch rewinds or temporary recursor replacement. -/
structure EnvironmentExtends (t t' : term.Terms) (e e' : env.Environment) : Prop extends ReadingExtends t t' e e' where
  decls : ∀ n d, lookupDecl e n = ok (some d) → lookupDecl e' n = ok (some d)

theorem declaration_read_stable {t t' e e' n d ci}
    (he : EnvironmentExtends t t' e e') (hd : lookupDecl e n = ok (some d))
    (hr : DeclReads t e d ci) : lookupDecl e' n = ok (some d) ∧ DeclReads t' e' d ci :=
  ⟨he.decls n d hd, hr.mono he.toReadingExtends⟩

/-- The semantic projection table of a single-constructor inductive. Only its name and field count are read by `Denotes`; bodies, guards and evaluator capabilities are not a checker refinement. -/
def projectionTable (cs : List ConLeche.ConstantInfo) : ConLeche.ConstantInfo → Option ConLeche.ProjTable
  | .indInfo cv caps => match caps.ctors with
    | [ctor] => match cs.find? (fun c => c.name == ctor) with
      | some (.ctorInfo _ _ nf) => some { structName := cv.name, levelParams := cv.levelParams, numParams := caps.nparams, ctor := ctor, numFields := nf, structSort := .zero, bodies := #[], guards := [] }
      | _ => none
    | _ => none
  | _ => none

/-- The projection tables induced by the constants in their enumeration order. -/
def projectionTables (cs : List ConLeche.ConstantInfo) : List ConLeche.ProjTable :=
  cs.filterMap (projectionTable cs)

/-- A slot is read by the same hash lookup as the generated API. Missing slots remain missing. -/
inductive SlotReads (t : term.Terms) (e : env.Environment) : Nat → Option ConLeche.ConstantInfo → Prop
  | missing {i} (hi : i ≤ UScalar.cMax .U32) : lookupDecl e (U32.ofNat i hi) = ok none → SlotReads t e i none
  | present {i d ci} (hi : i ≤ UScalar.cMax .U32) :
      lookupDecl e (U32.ofNat i hi) = ok (some d) → DeclReads t e d ci → SlotReads t e i (some ci)

theorem SlotReads.functional {t e i a b} (h : SlotReads t e i a) (h' : SlotReads t e i b) : a = b := by
  cases h <;> cases h' <;> simp_all
  exact DeclReads.functional ‹_› ‹_›

/-- A canonical environment image enumerates declaration slots in structural-name arena order. Coverage prevents hiding declarations outside that arena. The projection tables are derived from the same constants; their only semantic content is the single constructor's field count. -/
inductive EnvironmentReads (t : term.Terms) (e : env.Environment) : ConLeche.Env → Prop
  | image {slots} :
      (∀ n d, lookupDecl e n = ok (some d) → n.val < (arenaData e.name_keys).length) →
      List.Forall₂ (SlotReads t e) (List.range (arenaData e.name_keys).length) slots →
      EnvironmentReads t e ⟨slots.filterMap id, projectionTables (slots.filterMap id)⟩

theorem EnvironmentReads.functional {t e a b} (h : EnvironmentReads t e a)
    (h' : EnvironmentReads t e b) : a = b := by
  cases h with
  | image _ hs => cases h' with
    | image _ hs' => rw [forall₂_functional (r := SlotReads t e) (fun h h' => h.functional h') hs hs']

/-- Membership transport along a pointwise list reading. -/
theorem forall₂_mem_right {r : α → β → Prop} {xs ys} (h : List.Forall₂ r xs ys)
    {y} (hy : y ∈ ys) : ∃ x ∈ xs, r x y := by
  induction h with
  | nil => simp at hy
  | cons h hs ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, by simp, h⟩
    · obtain ⟨x, hx, hr⟩ := ih hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩

theorem forall₂_mem_left {r : α → β → Prop} {xs ys} (h : List.Forall₂ r xs ys)
    {x} (hx : x ∈ xs) : ∃ y ∈ ys, r x y := by
  induction h with
  | nil => simp at hx
  | cons h hs ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, by simp, h⟩
    · obtain ⟨y, hy, hr⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hr⟩

/-- A semantic environment image contains exactly the readings of actual stored declarations. -/
theorem EnvironmentReads.mem_iff {t e env} (h : EnvironmentReads t e env) (ci) :
    ci ∈ env.consts ↔ ∃ n d, lookupDecl e n = ok (some d) ∧ DeclReads t e d ci := by
  cases h with
  | image coverage hs =>
    constructor
    · intro hc
      obtain ⟨slot, hslot, heq⟩ := List.mem_filterMap.mp hc
      simp only [id_eq] at heq
      subst slot
      obtain ⟨j, _, hj⟩ := forall₂_mem_right hs hslot
      cases hj with
      | present bound hd hr => exact ⟨_, _, hd, hr⟩
    · rintro ⟨n, d, hd, hr⟩
      obtain ⟨slot, hslot, hj⟩ := forall₂_mem_left hs (List.mem_range.mpr (coverage n d hd))
      have hb : n.val ≤ UScalar.cMax .U32 := by scalar_tac
      have hp : SlotReads t e n.val (some ci) := .present hb (by simpa using hd) hr
      have heq := hj.functional hp
      exact List.mem_filterMap.mpr ⟨slot, hslot, heq⟩

/-- Growing arenas and retaining declarations preserves every old constant in the semantic image. -/
theorem EnvironmentReads.mono {t t' e e' env env'}
    (h : EnvironmentReads t e env) (h' : EnvironmentReads t' e' env')
    (he : EnvironmentExtends t t' e e') : ∀ ci ∈ env.consts, ci ∈ env'.consts := by
  intro ci hc
  obtain ⟨n, d, hd, hr⟩ := (h.mem_iff ci).mp hc
  exact (h'.mem_iff ci).mpr ⟨n, d, he.decls n d hd, hr.mono he.toReadingExtends⟩

/-- Unique constant names make lookup independent of the canonical enumeration order. -/
theorem find_constant_of_mem {cs : List ConLeche.ConstantInfo} {ci}
    (hc : ci ∈ cs) (hu : ∀ c ∈ cs, c.name = ci.name → c = ci) :
    cs.find? (fun c => c.name == ci.name) = some ci := by
  induction cs with
  | nil => simp at hc
  | cons c cs ih =>
    by_cases hn : c.name = ci.name
    · obtain rfl := hu c (by simp) hn
      simp
    · have hne : c ≠ ci := fun heq => hn (heq ▸ rfl)
      have hm : ci ∈ cs := by simpa [hne.symm] using hc
      simpa [hn] using ih hm (fun c hc => hu c (List.mem_cons_of_mem _ hc))

/-- Constant lookup is stable under growth when the larger image has unique structural names. -/
theorem EnvironmentReads.find?_mono {t t' e e' env env'}
    (h : EnvironmentReads t e env) (h' : EnvironmentReads t' e' env')
    (he : EnvironmentExtends t t' e e')
    (hu : ∀ c ∈ env'.consts, ∀ d ∈ env'.consts, c.name = d.name → c = d)
    {n ci} (hf : env.find? n = some ci) : env'.find? n = some ci := by
  have hm : ci ∈ env.consts := List.mem_of_find?_eq_some hf
  have hn : ci.name = n := by simpa using List.find?_some hf
  have hm' := h.mono h' he ci hm
  have hr := find_constant_of_mem hm' (fun c hc => hu c hc ci hm')
  simpa [ConLeche.Env.find?, hn] using hr

/-- Projection-table readings are stable whenever constructor lookup is stable. -/
theorem projectionTable_stable {cs cs' ci table}
    (hlookup : ∀ n c, cs.find? (fun c => c.name == n) = some c →
      cs'.find? (fun c => c.name == n) = some c)
    (ht : projectionTable cs ci = some table) : projectionTable cs' ci = some table := by
  cases ci <;> simp only [projectionTable] at ht ⊢ <;> try contradiction
  case indInfo cv caps =>
    split at ht <;> try contradiction
    next ctor _ =>
      split at ht <;> try contradiction
      next val np nf hf => rw [hlookup _ _ hf]; exact ht

/-- Append-only environment growth preserves the semantic projection-table readings too. -/
theorem EnvironmentReads.tables_mono {t t' e e' env env'}
    (h : EnvironmentReads t e env) (h' : EnvironmentReads t' e' env')
    (he : EnvironmentExtends t t' e e')
    (hu : ∀ c ∈ env'.consts, ∀ d ∈ env'.consts, c.name = d.name → c = d) :
    ∀ table ∈ env.tables, table ∈ env'.tables := by
  have htables : env.tables = projectionTables env.consts := by cases h; rfl
  have htables' : env'.tables = projectionTables env'.consts := by cases h'; rfl
  rw [htables, htables']
  intro table ht
  obtain ⟨ci, hci, htable⟩ := List.mem_filterMap.mp ht
  refine List.mem_filterMap.mpr ⟨ci, h.mono h' he ci hci, ?_⟩
  exact projectionTable_stable (fun n c hf => h.find?_mono h' he hu hf) htable

/-- Reachable-state name facts needed to identify list lookup with declaration-map lookup. -/
structure LookupCoherent (t : term.Terms) (e : env.Environment) (image : ConLeche.Env) : Prop where
  keys : ∀ id d, lookupDecl e id = ok (some d) → d.name = id
  names : ∀ id jd n, CNameReads e id n → CNameReads e jd n → id = jd
  unique : ∀ c ∈ image.consts, ∀ d ∈ image.consts, c.name = d.name → c = d
  nameStorage : ArenaWF e.name_keys
  nodeStorage : ArenaWF t.scope.nodes
  levelStorage : ArenaWF t.u.levels
  declarations : DeclarationLookupValid e
  displayStorage : ArenaWF e.names

/-- Every declaration reading retains its structural name. -/
theorem DeclReads.name {t e d ci} (h : DeclReads t e d ci) : CNameReads e d.name ci.name := by
  cases h with
  | decl hv hk =>
    generalize hd : d.kind = k at hk
    cases hk <;> exact hv.nm

/-- Constant lookup in the denotation image agrees exactly with stored declarations, assuming reachable-state key coherence and uniqueness. -/
theorem EnvironmentReads.lookup_iff {t e image} (hr : EnvironmentReads t e image)
    (hw : LookupCoherent t e image) {id n ci} (hn : CNameReads e id n) :
    image.find? n = some ci ↔ ∃ d, lookupDecl e id = ok (some d) ∧ DeclReads t e d ci := by
  constructor
  · intro hf
    have hm := List.mem_of_find?_eq_some hf
    have hname : ci.name = n := by simpa using List.find?_some hf
    obtain ⟨jd, d, hd, hread⟩ := (hr.mem_iff ci).mp hm
    have hdn := hread.name
    rw [hw.keys jd d hd, hname] at hdn
    obtain rfl := hw.names jd id n hdn hn
    exact ⟨d, hd, hread⟩
  · rintro ⟨d, hd, hread⟩
    have hm := (hr.mem_iff ci).mpr ⟨id, d, hd, hread⟩
    have hname := hread.name
    rw [hw.keys id d hd] at hname
    have heq := hname.functional hn
    simpa [ConLeche.Env.find?, heq] using
      find_constant_of_mem hm (fun c hc => hw.unique c hc ci hm)

/-- Projection lookup of a read table is its field view, assuming unique structural table names. -/
theorem EnvironmentReads.projection_lookup {t e image table} (_hr : EnvironmentReads t e image)
    (hm : table ∈ image.tables) (hc : (image.find? table.structName).isSome = true)
    (hu : ∀ other ∈ image.tables, other.structName = table.structName → other = table) (i : Nat) :
    image.findProj? table.structName i = if i < table.numFields then some (table.entry i) else none := by
  have helper : ∀ (tables : List ConLeche.ProjTable), table ∈ tables →
      (∀ other ∈ tables, other.structName = table.structName → other = table) →
      tables.find? (fun other => other.structName == table.structName) = some table := by
    intro tables
    induction tables with
    | nil => simp
    | cons x xs ih =>
      intro hm hu
      by_cases he : x.structName = table.structName
      · obtain rfl := hu x (by simp) he
        simp
      · have hx : x ≠ table := fun h => he (h ▸ rfl)
        have ht : table ∈ xs := by simpa [hx.symm] using hm
        simpa [he] using ih ht (fun x hx => hu x (List.mem_cons_of_mem _ hx))
  have hf := helper image.tables hm hu
  simp [ConLeche.Env.findProj?, ConLeche.Env.findTable?, hc, hf]

/-- A denotation projection table retains the structural name of its originating inductive. -/
theorem projectionTable_name {cs ci table} (h : projectionTable cs ci = some table) :
    table.structName = ci.name := by
  cases ci <;> simp only [projectionTable] at h <;> try contradiction
  case indInfo cv caps =>
    split at h <;> try contradiction
    split at h <;> try contradiction
    obtain rfl := Option.some.inj h
    rfl

/-- Projection lookup arising from an actual stored declaration agrees with the generated denotation table and its field bound, assuming unique constant and projection names. -/
theorem EnvironmentReads.projection_of_declaration {t e image id d ci table}
    (hr : EnvironmentReads t e image) (hw : LookupCoherent t e image)
    (hd : lookupDecl e id = ok (some d)) (hc : DeclReads t e d ci)
    (ht : projectionTable image.consts ci = some table)
    (hu : ∀ other ∈ image.tables, other.structName = table.structName → other = table) (i : Nat) :
    image.findProj? table.structName i = if i < table.numFields then some (table.entry i) else none := by
  have hci := (hr.mem_iff ci).mpr ⟨id, d, hd, hc⟩
  have htables : image.tables = projectionTables image.consts := by cases hr; rfl
  have hmem : table ∈ image.tables := by
    rw [htables]
    exact List.mem_filterMap.mpr ⟨ci, hci, ht⟩
  have hlookup := find_constant_of_mem hci (fun c h => hw.unique c h ci hci)
  have hgate : (image.find? table.structName).isSome = true := by
    rw [projectionTable_name ht]
    simpa [ConLeche.Env.find?] using congrArg Option.isSome hlookup
  exact hr.projection_lookup hmem hgate hu i

/-- Installer invariants retain actual constructor parents, index counts and recursor-rule metadata separately from the denotation image. They do not assert con-leche's `EnvWF` or semantic `RulesInputs`: those require the installer's real projection guards, bodies and elimination certificates. -/
structure InstallerInvariant (t : term.Terms) (e : env.Environment) (image : ConLeche.Env) : Prop where
  reading : EnvironmentReads t e image
  lookup : LookupCoherent t e image
  constructors : ∀ id d parent np nf,
    lookupDecl e id = ok (some d) → d.kind = .Constructor parent np nf →
    ∃ p ni ctors recursive reflexive nested all, lookupDecl e parent = ok (some p) ∧
      p.kind = .Inductive np ni ctors recursive reflexive nested all ∧ id ∈ ctors.val
  recursors : ∀ id d np ni nm minors rules k parent,
    lookupDecl e id = ok (some d) → d.kind = .Recursor np ni nm minors rules k parent →
    ∃ p ctors recursive reflexive nested all, lookupDecl e parent = ok (some p) ∧
      p.kind = .Inductive np ni ctors recursive reflexive nested all
  rules : ∀ id d np ni nm minors rules k parent,
    lookupDecl e id = ok (some d) → d.kind = .Recursor np ni nm minors rules k parent →
    ∀ rule ∈ rules.val, ∃ ctor ctorParams,
      lookupDecl e rule.ctor = ok (some ctor) ∧ ctor.kind = .Constructor parent ctorParams rule.nfields
  projections : ∀ table ∈ image.tables, ∃ id d np ni ctors recursive reflexive nested all ctor cd nf,
    CNameReads e id table.structName ∧ lookupDecl e id = ok (some d) ∧
    d.kind = .Inductive np ni ctors recursive reflexive nested all ∧ ctors.val = [ctor] ∧
    lookupDecl e ctor = ok (some cd) ∧ cd.kind = .Constructor id np nf ∧
    table.numParams = np.val ∧ table.numFields = nf.val

end

end Kernel.Proof.Spec
