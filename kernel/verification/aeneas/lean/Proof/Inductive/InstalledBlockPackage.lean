import Proof.Inductive.Readings
import Proof.Inductive.CheckingInterpretation
import Proof.Inductive.Expansion

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

open ConLeche (Name)

/-- A package declaration is stored in the world at some handle with its complete mathematical reading. -/
def InstalledAt (W : World) (declaration : PackageDeclaration) : Prop :=
  ∃ handle raw, lookupDecl W.environment handle = ok (some raw) ∧
    DeclarationReading W.terms W.environment raw declaration

/-- Every declaration of a package is stored in the world, except generated recursors whose names the installer may remove because the stream omits them. -/
def PackageInstalled (W : World) (declarations : List PackageDeclaration) (removable : List Name) : Prop :=
  ∀ declaration ∈ declarations, InstalledAt W declaration ∨
    ∃ r, declaration = .recursor r ∧ r.signature.name ∈ removable

/-- Names of generated recursors that no supplied recursor replaces. -/
def omittedRecursors (supplied : List SuppliedRecursor) (generated : List Recursor) : List Name :=
  (generated.filter (fun g => !(supplied.any (fun s => s.recursor.signature.name == g.signature.name)))).map
    (·.signature.name)

/-- The four checking phases of one block installation: the environment before the block, then with its type formers, with its constructors, and with its generated recursors (before rule activation). Formers and constructors are checked at the block's universe parameters; motives, minors, recursor types and computation rules at the recursors' universe parameters. -/
structure BlockPhases where
  before : env.Environment
  withFormers : env.Environment
  withConstructors : env.Environment
  withRecursors : env.Environment

/-- The installer's export for an installed ordinary mutual block. `generation` is the complete generation package checked in the actual phases; its computation rules are those whose `RuleApplicationCheck` succeeded before activation. Supplied recursors are compared with the generated ones in the recursor phase. Every final declaration is stored in `W` with its reading, except omitted generated recursors that were removed. -/
structure InstalledOrdinaryBlock (W : World) where
  block : Block
  phases : BlockPhases
  recursorUniverses : List Name
  generated : List Recursor
  supplied : List SuppliedRecursor
  generation : GeneratedBlock (Checking.interpretation phases.before block.universes)
    (Checking.interpretation phases.withFormers block.universes)
    (Checking.interpretation phases.withConstructors recursorUniverses)
    (Checking.interpretation phases.withRecursors recursorUniverses) block recursorName generated
  universesEq : generation.universes = recursorUniverses
  sourceMetadata : block.SourceMetadata
  metadata : ∀ i ∈ block.formers, i.nested = 0 ∧
    i.recursive = block.constructors.any (fun c => recursiveBinder block.names c.signature.type) ∧
    (i.reflexive = true ↔ ∃ view ∈ generation.checked.views, ∃ field ∈ view.fields,
      (∃ a body, field.type = .forallE a body) ∧ occurs block.names field.type = true)
  suppliedChecked : SuppliedChecked (Checking.interpretation phases.withRecursors recursorUniverses)
    block.names supplied generated
  installed : PackageInstalled W
    (packageDeclarations block (block.constructors.any (fun c => recursiveBinder block.names c.signature.type))
      (supplied.map (·.recursor)) generated)
    (omittedRecursors supplied generated)

/-- The export of an installed ordinary block is a valid ordinary package in its actual phases. -/
theorem InstalledOrdinaryBlock.valid {W} (b : InstalledOrdinaryBlock W) :
    ValidOrdinaryPackage (Checking.interpretation b.phases.before b.block.universes)
      (Checking.interpretation b.phases.withFormers b.block.universes)
      (Checking.interpretation b.phases.withConstructors b.recursorUniverses)
      (Checking.interpretation b.phases.withRecursors b.recursorUniverses)
      b.block b.supplied b.generated :=
  ⟨b.sourceMetadata, ⟨b.generation, b.metadata⟩, b.suppliedChecked⟩

/-- The installer's export for an installed nested block. The source block is expanded by `restoration`; the generation package is checked for the expanded block in the actual phases, with the installer's auxiliary recursor names. The installed recursors are the restorations of the generated ones, compared with supplied recursors in the recursor phase. The source formers and constructors and the restored recursors are stored in `W`, except removed omitted recursors. Containers are existing formers and constructors stored in `W`. -/
structure InstalledNestedBlock (W : World) where
  source : Block
  expanded : Block
  restoration : Restoration
  existing : Name → Option Former
  existingConstructor : Name → Option Constructor
  existingInstalled : ∀ n i, existing n = some i → n = i.signature.name ∧ InstalledAt W (.former i)
  existingConstructorInstalled : ∀ n c, existingConstructor n = some c →
    n = c.signature.name ∧ InstalledAt W (.constructor c)
  expansion : ExpandedBlock existing existingConstructor source expanded restoration
  phases : BlockPhases
  recursorUniverses : List Name
  recnames : Name → Name
  generated : List Recursor
  generation : GeneratedBlock (Checking.interpretation phases.before expanded.universes)
    (Checking.interpretation phases.withFormers expanded.universes)
    (Checking.interpretation phases.withConstructors recursorUniverses)
    (Checking.interpretation phases.withRecursors recursorUniverses) expanded recnames generated
  universesEq : generation.universes = recursorUniverses
  parametersEq : restoration.parameters = generation.checked.params
  restored : List Recursor
  restoredRecursors : List.Forall₂ (RestoredRecursor restoration) generated restored
  supplied : List SuppliedRecursor
  suppliedChecked : SuppliedChecked (Checking.interpretation phases.withRecursors recursorUniverses)
    source.names supplied restored
  /-- The post-rollback phases containing original declarations and restored recursors before rule activation. -/
  restoredPhases : BlockPhases
  /-- **(IND3)** Original constructor signatures are fully checked after rollback and before restored recursors are declared. -/
  sourceConstructorChecks : ∀ c ∈ source.constructors, ∃ u,
    (Checking.interpretation restoredPhases.withConstructors source.universes).hasType
      [] true c.signature.type (.sort u)
  /-- **(IND3)** Actual restored signatures are fully checked as types and actual restored rule bodies are fully inferred. -/
  restoredDeclarationChecks : ∀ r ∈ restored,
    (∃ u, (Checking.interpretation restoredPhases.withRecursors recursorUniverses).hasType
      [] true r.signature.type (.sort u)) ∧
    ∀ rule ∈ r.rules, ∃ type,
      (Checking.interpretation restoredPhases.withRecursors recursorUniverses).hasType
        [] true rule.rhs type
  recursive : Bool
  installed : PackageInstalled W
    (packageDeclarations source recursive (supplied.map (·.recursor)) restored)
    (omittedRecursors supplied restored)

/-- A complete generation package in its actual phases: the block it generates for, its recursor universes and names, and its generated recursors. An ordinary block generates for its source block; a nested block generates for its expanded block. -/
structure GeneratedPackage where
  block : Block
  phases : BlockPhases
  recursorUniverses : List Name
  recnames : Name → Name
  generated : List Recursor
  generation : GeneratedBlock (Checking.interpretation phases.before block.universes)
    (Checking.interpretation phases.withFormers block.universes)
    (Checking.interpretation phases.withConstructors recursorUniverses)
    (Checking.interpretation phases.withRecursors recursorUniverses) block recnames generated

/-- The generation package of an installed ordinary block. -/
def InstalledOrdinaryBlock.package {W} (b : InstalledOrdinaryBlock W) : GeneratedPackage :=
  ⟨b.block, b.phases, b.recursorUniverses, recursorName, b.generated, b.generation⟩

/-- The generation package of an installed nested block, over its expanded block. -/
def InstalledNestedBlock.package {W} (b : InstalledNestedBlock W) : GeneratedPackage :=
  ⟨b.expanded, b.phases, b.recursorUniverses, b.recnames, b.generated, b.generation⟩

/-- The installer's block export: every installed inductive block of `W` is an ordinary or nested installed block, and every stored type former belongs to one. -/
inductive InstalledBlock (W : World) where
  | ordinary : InstalledOrdinaryBlock W → InstalledBlock W
  | nested : InstalledNestedBlock W → InstalledBlock W

/-- The source block whose formers and constructors an installed block stores. -/
def InstalledBlock.source {W} : InstalledBlock W → Block
  | .ordinary b => b.block
  | .nested b => b.source

/-- IND3's block export for a world: every stored type former reads as a former of some installed block's source. -/
def InstalledBlocksExport (W : World) : Prop :=
  ∀ handle raw np ni ctors recursive reflexive nested all, lookupDecl W.environment handle = ok (some raw) →
    raw.kind = .Inductive np ni ctors recursive reflexive nested all →
    ∃ b : InstalledBlock W, ∃ i ∈ b.source.formers, ∃ i', DeclarationReading W.terms W.environment raw (.former i') ∧
      i'.signature = i.signature

end Kernel.Proof.Inductive
