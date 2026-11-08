import Proof.Inductive.Syntax

namespace Kernel.Proof.Inductive

open ConLeche (Expr Level Name ConstantVal)

/-- A mathematical type-former record, retaining the export's complete mutual metadata. -/
structure Former where
  signature : ConstantVal
  nparams : Nat
  nindices : Nat
  ctors : List Name
  nested : Nat
  recursive : Bool
  reflexive : Bool
  all : List Name
  isUnsafe : Bool

/-- A mathematical constructor record; `index` is its position in its parent's constructor list. -/
structure Constructor where
  signature : ConstantVal
  parent : Name
  index : Nat
  nparams : Nat
  nfields : Nat
  isUnsafe : Bool

/-- The ordinary mutual block checked after replacement of nested occurrences. Constructors are ordered by the type formers' constructor lists. -/
structure Block where
  formers : List Former
  constructors : List Constructor
  nparams : Nat
  universes : List Name

/-- Names of all members of a mutual block, in motive order. -/
def Block.names (b : Block) : List Name := b.formers.map (·.signature.name)

/-- The index arity of a named member, absent names having arity zero. Membership is checked separately by `FamilyApp`. -/
def Block.indexCount (b : Block) (n : Name) : Nat :=
  ((b.formers.find? (fun i => i.signature.name == n)).map Former.nindices).getD 0

/-- The block's universe parameters as universe expressions. -/
def Block.levels (b : Block) : List Level := b.universes.map Level.param

/-- The ordinary recursor name reserved for a type former. -/
def recursorName (n : Name) : Name := .str n "rec"

/-- Shape and metadata checks for an ordinary mutual block, independently of term checking. -/
def Block.Shape (b : Block) : Prop :=
  b.formers ≠ [] ∧
  (b.names ++ b.constructors.map (·.signature.name)).Nodup ∧
  (∀ i ∈ b.formers, i.nparams = b.nparams ∧ i.signature.levelParams = b.universes ∧
    i.isUnsafe = false ∧
    i.ctors = (b.constructors.filter (fun c => c.parent == i.signature.name)).map (·.signature.name)) ∧
  (∀ c ∈ b.constructors, c.nparams = b.nparams ∧ c.signature.levelParams = b.universes ∧
    c.isUnsafe = false ∧ ∃ i ∈ b.formers, i.signature.name = c.parent ∧
      i.ctors[c.index]? = some c.signature.name) ∧
  b.constructors.map (·.signature.name) = b.formers.flatMap Former.ctors

/-- The stream's mutual-membership metadata refers to the original block, before nested auxiliaries are introduced. -/
def Block.SourceMetadata (b : Block) : Prop := ∀ i ∈ b.formers, i.all = b.names

/-- The type former has the common parameter telescope, its declared index arity and the block's common result universe. It is checked in the environment before any member is installed. -/
def FormerChecked (J : Checking) (params : List Local) (result : Level) (i : Former) : Prop :=
  (∃ u, J.hasType [] true i.signature.type (.sort u)) ∧
  ∃ tail indices u,
    Opens J [] i.signature.type params tail ∧
    FullTelescope J params tail indices (.sort u) ∧
    indices.length = i.nindices ∧ LevelEq u result

/-- The opened fields and return of a constructor, with shared parameters substituted. -/
structure ConstructorView where
  fields : List Local
  indices : List Expr
  result : Expr

/-- Constructor typing, uniform return parameters, declared field count, strict positivity and the universe bound. A proposition's fields have no universe bound. -/
def ConstructorChecked (J : Checking) (b : Block) (params : List Local)
    (result : Level) (c : Constructor) (view : ConstructorView) : Prop :=
  (∃ u, J.hasType [] true c.signature.type (.sort u)) ∧
  Uniform b.names b.levels b.nparams 0 c.signature.type ∧
  (∃ tail, Opens J [] c.signature.type params tail ∧
    FullTelescope J params tail view.fields view.result) ∧
  view.fields.length = c.nfields ∧
  FamilyApp b.names b.indexCount b.levels (arguments params) view.result c.parent view.indices ∧
  ∀ j field, view.fields[j]? = some field →
    StrictPositive J b.names b.indexCount b.levels (arguments params)
      (params ++ view.fields.take j) field.type ∧
    ∃ u, J.hasType (params ++ view.fields.take j) false field.type (.sort u) ∧
      (¬ LevelEq result .zero → LevelLE u result)

/-- A field is fixed if the actual run classifies its inferred type as a proposition, or if its local occurs as an entire result argument. The proposition test retains its own inference and weak-head witness. -/
def FieldsFixed (J : Checking) (params : List Local) (view : ConstructorView) : Prop :=
  ∀ field ∈ view.fields,
    (∃ type, J.hasType (params ++ view.fields) false field.expr type ∧
      J.isProp (params ++ view.fields) type true) ∨
      field.expr ∈ view.result.getAppArgs

/-- Large elimination for the block's common result level. A level that can be zero permits large elimination only for one member with no constructor, or with one constructor whose data fields are fixed by result arguments. -/
def LargeElimination (J : Checking) (b : Block) (params : List Local) (result : Level)
    (views : List ConstructorView) : Prop :=
  PositiveLevel result ∨
    b.formers.length = 1 ∧
      (b.constructors = [] ∨ ∃ c view, b.constructors = [c] ∧ views = [view] ∧ FieldsFixed J params view)

/-- K-like reduction is available exactly for a single proposition with one fieldless constructor, including indexed propositions. -/
def KLike (b : Block) (result : Level) : Prop :=
  b.formers.length = 1 ∧ LevelEq result .zero ∧
    ∃ c, b.constructors = [c] ∧ c.nfields = 0

/-- The type former and constructor checks for an ordinary mutual block. The two checking relations use, respectively, the pre-installation environment and that environment extended with the type formers. -/
structure CheckedBlock (before withFormers : Checking) (b : Block) where
  params : List Local
  result : Level
  views : List ConstructorView
  shape : b.Shape
  parameterCount : params.length = b.nparams
  formers : ∀ i ∈ b.formers, FormerChecked before params result i
  constructors : List.Forall₂ (ConstructorChecked withFormers b params result) b.constructors views

/-- Primitive structure projections require one constructor, no indices and a nonrecursive family. The declaration reading's projection tables retain only the corresponding constructor and arities. -/
def StructureLike (i : Former) : Prop := i.nindices = 0 ∧ i.recursive = false ∧ i.ctors.length = 1

/-- A constructor's primitive projection selects one of its fields after the parameters. Dependent field types are obtained by substituting preceding projections into the opened telescope. -/
def ProjectionReduces (c : Constructor) (levels : List Level) (params fields : List Expr)
    (index : Nat) (projection value : Expr) : Prop :=
  params.length = c.nparams ∧ fields.length = c.nfields ∧ fields[index]? = some value ∧
    projection = .proj c.parent index (apps (.const c.signature.name levels) (params ++ fields))

end Kernel.Proof.Inductive
