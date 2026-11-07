import Proof.Inductive.Block

namespace Kernel.Proof.Inductive

open ConLeche (Expr Level Name ConstantVal)

/-- A generated or supplied recursor rule, retaining its constructor and declared field count. -/
structure Rule where
  ctor : Name
  nfields : Nat
  rhs : Expr

/-- Complete recursor metadata, including the parent and the K-like flag absent from con-leche's denotation image. -/
structure Recursor where
  signature : ConstantVal
  nparams : Nat
  nindices : Nat
  nmotives : Nat
  nminors : Nat
  rules : List Rule
  k : Bool
  parent : Name

/-- The index locals, major premise and motive local of a type former. -/
structure Motive where
  indices : List Local
  major : Local
  motive : Local

/-- The motive's type abstracts the index telescope and the major premise over the elimination sort. -/
def motiveType (m : Motive) (elim : Level) : Expr :=
  bindPi m.indices (bindPi [m.major] (.sort elim))

/-- Motives are built from the corresponding type former at the block's parameters and levels. -/
def MotiveChecked (J : Checking) (b : Block) (params : List Local) (elim : Level)
    (i : Former) (m : Motive) : Prop :=
  (∃ tail u, Opens J [] i.signature.type params tail ∧
    FullTelescope J params tail m.indices (.sort u)) ∧
  m.indices.length = i.nindices ∧
  m.major.type = apps (.const i.signature.name b.levels) (arguments params ++ arguments m.indices) ∧
  m.motive.type = motiveType m elim

/-- A recursive field is a function returning the target family at these indices. -/
structure Recursion where
  target : Name
  indices : List Expr
  arguments : List Local

/-- The recursive-argument view obtained after reducing all function binders of a field's type. -/
def RecursiveArgument (J : Checking) (b : Block) (params Γ : List Local)
    (field : Local) (r : Recursion) : Prop :=
  ∃ result, FullTelescope J Γ field.type r.arguments result ∧
    FamilyApp b.names b.indexCount b.levels (arguments params) result r.target r.indices

/-- A field classification uses the exposed telescope of the actual run. A negative result rejects the syntactic family test on that residual expression, rather than every possible weak-head derivation. -/
def FieldClassification (J : Checking) (b : Block) (params Γ : List Local)
    (field : Local) : Option Recursion → Prop
  | none => ∃ xs result, FullTelescope J Γ field.type xs result ∧
      ¬ ∃ target indices, FamilyApp b.names b.indexCount b.levels (arguments params) result target indices
  | some r => RecursiveArgument J b params Γ field r

/-- The recursive descriptors for one constructor, in field order, and its induction-hypothesis and minor-premise locals. -/
structure Minor where
  fields : List Local
  classification : List (Option Recursion)
  hypotheses : List Local
  minor : Local

/-- The recursive fields of a minor premise, in constructor-field order. -/
def Minor.recursive (m : Minor) : List (Local × Recursion) :=
  (m.fields.zip m.classification).filterMap (fun (f, r) => r.map (f, ·))

/-- The type of the induction hypothesis for one recursive field. -/
def hypothesisType (motives : Name → Expr) (field : Local) (r : Recursion) : Expr :=
  bindPi r.arguments
    (.app (apps (motives r.target) r.indices) (apps field.expr (arguments r.arguments)))

/-- A constructor's minor premise quantifies over all fields, then all induction hypotheses, and returns the motive applied to its constructed value. -/
def minorType (b : Block) (params : List Local) (motives : Name → Expr)
    (c : Constructor) (view : ConstructorView) (m : Minor) : Expr :=
  bindPi m.fields (bindPi m.hypotheses
    (.app (apps (motives c.parent) view.indices)
      (apps (.const c.signature.name b.levels) (arguments params ++ arguments m.fields))))

/-- The minor's recursive fields are exactly those found by recursive-argument inspection. Its hypothesis and minor types are the generated expressions, not arbitrary well-typed terms. -/
def MinorChecked (J : Checking) (b : Block) (params : List Local) (motives : Name → Expr)
    (c : Constructor) (view : ConstructorView) (m : Minor) : Prop :=
  m.fields = view.fields ∧ m.classification.length = m.fields.length ∧
  (∀ j field tag, m.fields[j]? = some field → m.classification[j]? = some tag →
    FieldClassification J b params (params ++ m.fields.take j) field tag) ∧
  List.Forall₂ (fun h fr => h.type = hypothesisType motives fr.1 fr.2) m.hypotheses m.recursive ∧
  m.minor.type = minorType b params motives c view m

/-- The type of a recursor over one member, with the shared parameter, motive and minor prefix. -/
def recursorType (params motives minors : List Local) (m : Motive) : Expr :=
  bindPi params (bindPi motives (bindPi minors (bindPi m.indices (bindPi [m.major]
    (.app (apps m.motive.expr (arguments m.indices)) m.major.expr)))))

/-- A recursive call in a computation rule, lambda-abstracted over a function field's arguments. -/
def recursiveCall (recnames : Name → Name) (reclevels : List Level)
    (params motives minors : List Local) (field : Local) (r : Recursion) : Expr :=
  bindLambda r.arguments
    (apps (.const (recnames r.target) reclevels)
      (arguments params ++ arguments motives ++ arguments minors ++ r.indices ++
        [apps field.expr (arguments r.arguments)]))

/-- The generated computation rule: the chosen minor applied to its fields and recursive calls, closed over the common prefix and fields. -/
def generatedRule (recnames : Name → Name) (reclevels : List Level)
    (params motives minors : List Local) (c : Constructor) (m : Minor) : Rule :=
  ⟨c.signature.name, m.fields.length,
    bindLambda params (bindLambda motives (bindLambda minors (bindLambda m.fields
      (apps m.minor.expr (arguments m.fields ++
        m.recursive.map (fun (f, r) => recursiveCall recnames reclevels params motives minors f r))))))⟩

/-- One recursor declaration with exactly its parent's rules, preserving block constructor order. -/
def generatedRecursor (b : Block) (recnames : Name → Name) (recuniverses : List Name)
    (params motives minors : List Local) (k : Bool) (i : Former) (m : Motive)
    (constructors : List (Constructor × Minor)) : Recursor :=
  ⟨⟨recnames i.signature.name, recuniverses, recursorType params motives minors m⟩,
    b.nparams, i.nindices, motives.length, minors.length,
    ((constructors.filter (fun cm => cm.1.parent == i.signature.name)).map fun (c, m) =>
      generatedRule recnames (recuniverses.map Level.param) params motives minors c m), k, i.signature.name⟩

/-- An unfixed field has an actual inferred type whose proposition test returned false, and fails the syntactic result-argument test. The negative weak-head witness may be a sort or a non-sort; no assertion excludes other inference or normalization witnesses. -/
def UnfixedDataField (J : Checking) (params : List Local) (view : ConstructorView) : Prop :=
  ∃ field ∈ view.fields, ∃ type,
    J.hasType (params ++ view.fields) false field.expr type ∧
    J.isProp (params ++ view.fields) type false ∧ field.expr ∉ view.result.getAppArgs

/-- Restricted elimination records the run's universe test, constructor counts, and an actual unfixed-field witness when required. It does not negate existential checking judgments. -/
def RestrictedElimination (J : Checking) (b : Block) (params : List Local) (result : Level)
    (views : List ConstructorView) : Prop :=
  ¬ PositiveLevel result ∧
    (b.formers.length ≠ 1 ∨ 1 < b.constructors.length ∨
      ∃ c view, b.constructors = [c] ∧ views = [view] ∧ UnfixedDataField J params view)

/-- The elimination universe is zero for restricted elimination; large elimination introduces a fresh leading universe parameter. Classifications retain actual checking witnesses, so weak-head normalization need not be deterministic. -/
def EliminationScope (J : Checking) (b : Block) (params : List Local) (result : Level)
    (views : List ConstructorView) (recuniverses : List Name) (elim : Level) : Prop :=
  (RestrictedElimination J b params result views ∧ recuniverses = b.universes ∧ elim = .zero) ∨
  (LargeElimination J b params result views ∧ ∃ u, u ∉ b.universes ∧
    recuniverses = u :: b.universes ∧ elim = .param u)

/-- Stream recursors agree with generated recursors after universe renaming, including rule metadata and right-hand sides. Structural identity is a separate permitted fast path. -/
def RecursorAgrees (J : Checking) (actual expected : Recursor) : Prop :=
  actual.signature.name = expected.signature.name ∧
  actual.signature.levelParams.length = expected.signature.levelParams.length ∧
  actual.nparams = expected.nparams ∧ actual.nindices = expected.nindices ∧
  actual.nmotives = expected.nmotives ∧ actual.nminors = expected.nminors ∧ actual.k = expected.k ∧
  (let ty := actual.signature.type.instantiateLevelParams actual.signature.levelParams
      (expected.signature.levelParams.map Level.param)
   ty = expected.signature.type ∨
      (∃ u, J.hasType [] true ty (.sort u)) ∧ J.defeq [] ty expected.signature.type) ∧
  List.Forall₂ (fun a e => a.ctor = e.ctor ∧ a.nfields = e.nfields ∧
    let rhs := a.rhs.instantiateLevelParams actual.signature.levelParams
      (expected.signature.levelParams.map Level.param)
    rhs = e.rhs ∨ (∃ ty, J.hasType [] true rhs ty) ∧ J.defeq [] rhs e.rhs)
    actual.rules expected.rules

/-- Supplied recursors overwrite generated declarations of their names and inherit the generated parent. Generated declarations absent from the stream remain in the map. -/
def installedRecursors (supplied generated : List Recursor) : List Recursor :=
  generated.map fun g => match supplied.find? (fun a => a.signature.name == g.signature.name) with
    | none => g
    | some a => { a with parent := g.parent }

/-- Rule typing at constructor applications, the subject-reduction check performed after generation and after nested restoration. -/
def RulePreservesType (J : Checking) (Γ : List Local) (lhs rhs : Expr) : Prop :=
  ∃ expected actual, J.hasType Γ true lhs expected ∧ J.hasType Γ true rhs actual ∧
    J.defeq Γ actual expected

end Kernel.Proof.Inductive
