import Proof.Inductive.Nested

namespace Kernel.Proof.Inductive

open ConLeche (Expr Level Name)

/-- The left side of a recursor computation rule, applied to the constructor with the opened fields and result indices. -/
def ruleLeft (r : Recursor) (c : Constructor) (levels : List Level)
    (params motives minors : List Local) (view : ConstructorView) : Expr :=
  apps (.const r.signature.name (r.signature.levelParams.map Level.param))
    (arguments params ++ arguments motives ++ arguments minors ++ view.indices ++
      [apps (.const c.signature.name levels) (arguments params ++ arguments view.fields)])

/-- A closed rule body is applied to the shared prefix and constructor fields for the subject-reduction check. -/
def ruleRight (rule : Rule) (params motives minors fields : List Local) : Expr :=
  apps rule.rhs (arguments params ++ arguments motives ++ arguments minors ++ arguments fields)

/-- Subject reduction for every rule of one recursor, at its constructor's declared universe instance. Constructor and field metadata are checked together with both application types. -/
def RecursorRulesChecked (J : Checking) (b : Block) (params motives minors : List Local)
    (views : List ConstructorView) (r : Recursor) : Prop :=
  ∀ rule ∈ r.rules, ∃ c view, (c, view) ∈ b.constructors.zip views ∧
    rule.ctor = c.signature.name ∧ rule.nfields = c.nfields ∧ c.parent = r.parent ∧
    RulePreservesType J (params ++ motives ++ minors ++ view.fields)
      (ruleLeft r c b.levels params motives minors view)
      (ruleRight rule params motives minors view.fields)

/-- Local allocation order for a minor premise: fields first, then each recursive argument telescope and its induction hypothesis, then the minor itself. -/
def Minor.locals (m : Minor) : List Local :=
  m.fields ++ (m.hypotheses.zip m.recursive).flatMap (fun (h, fr) => fr.2.arguments ++ [h]) ++ [m.minor]

/-- Complete ordinary mutual generation. The checking phases use the original environment, the environment with type formers, the environment with constructors, and the environment with generated recursors, respectively. Every type and rule is determined by the common parameters, motives and minor premises. -/
structure GeneratedBlock (before withFormers withConstructors withRecursors : Checking)
    (b : Block) (recnames : Name → Name) (recs : List Recursor) where
  checked : CheckedBlock before withFormers b
  universes : List Name
  elimination : Level
  scope : EliminationScope withConstructors b checked.params checked.result checked.views universes elimination
  motives : List Motive
  motivesChecked : List.Forall₂ (MotiveChecked withConstructors b checked.params elimination) b.formers motives
  motiveExpr : Name → Expr
  motiveLookup : ∀ i m, (i, m) ∈ b.formers.zip motives → motiveExpr i.signature.name = m.motive.expr
  minors : List Minor
  minorsChecked : List.Forall₂
    (fun cv m => MinorChecked withConstructors b checked.params motiveExpr cv.1 cv.2 m)
    (b.constructors.zip checked.views) minors
  distinctLocals : (checked.params ++ motives.flatMap (fun m => m.indices ++ [m.major, m.motive]) ++
    minors.flatMap Minor.locals).map Local.id |>.Nodup
  k : Bool
  kChecked : k = true ↔ KLike b checked.result
  declarations : recs = (b.formers.zip motives).map (fun (i, m) =>
    generatedRecursor b recnames universes checked.params (motives.map Motive.motive)
      (minors.map Minor.minor) k i m (b.constructors.zip minors))
  declarationTypesChecked : ∀ r ∈ recs, ∃ u, withRecursors.hasType [] true r.signature.type (.sort u)
  rulesChecked : ∀ r ∈ recs,
    RecursorRulesChecked withRecursors b checked.params (motives.map Motive.motive)
      (minors.map Minor.minor) checked.views r

/-- The recursor family has exactly one member per inductive type former. -/
theorem GeneratedBlock.recursor_count {before withFormers withConstructors withRecursors b names recs}
    (h : GeneratedBlock before withFormers withConstructors withRecursors b names recs) :
    recs.length = b.formers.length := by
  have length_eq : ∀ {xs ys},
      List.Forall₂ (MotiveChecked withConstructors b h.checked.params h.elimination) xs ys →
      xs.length = ys.length := by
    intro xs ys hm
    induction hm with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ ih
  rw [h.declarations, List.length_map, List.length_zip, length_eq h.motivesChecked]
  exact Nat.min_self _

/-- A supplied recursor carries the stream's original mutual membership and safety flag in addition to its executable metadata. -/
structure SuppliedRecursor where
  recursor : Recursor
  all : List Name
  isUnsafe : Bool

/-- Supplied recursors match the generated package; their rules cannot refer to a generated recursor omitted from the stream. Omitted generated declarations remain installed. -/
def SuppliedChecked (J : Checking) (members : List Name)
    (supplied : List SuppliedRecursor) (generated : List Recursor) : Prop :=
  (supplied.map (·.recursor.signature.name)).Nodup ∧
  ∀ a ∈ supplied, a.all = members ∧ a.isUnsafe = false ∧
    (∃ g ∈ generated, RecursorAgrees J a.recursor g) ∧
    ∀ rule ∈ a.recursor.rules,
      occurs ((generated.filter (fun g =>
        !(supplied.any (fun s => s.recursor.signature.name == g.signature.name)))).map
          (·.signature.name)) rule.rhs = false

/-- The declarations installed by a block, retaining kinds beyond con-leche's denotation image. -/
inductive PackageDeclaration where
  | former : Former → PackageDeclaration
  | constructor : Constructor → PackageDeclaration
  | recursor : Recursor → PackageDeclaration

/-- The final mathematical declarations of a block: type formers with computed recursion and mutual metadata, constructors in block order, then generated recursors with any supplied replacements. -/
def packageDeclarations (b : Block) (recursive : Bool)
    (supplied generated : List Recursor) : List PackageDeclaration :=
  (b.formers.map (fun i => .former { i with recursive := recursive, all := b.names })) ++
    b.constructors.map PackageDeclaration.constructor ++
    (installedRecursors supplied generated).map PackageDeclaration.recursor

/-- An ordinary source block satisfies the stream metadata, all generation checks, and all supplied-recursor comparisons. Its mathematical installation is fixed by `packageDeclarations`. -/
def ValidOrdinaryPackage (before withFormers withConstructors withRecursors : Checking)
    (b : Block) (supplied : List SuppliedRecursor) (generated : List Recursor) : Prop :=
  b.SourceMetadata ∧ (∃ generation :
    GeneratedBlock before withFormers withConstructors withRecursors b recursorName generated,
    ∀ i ∈ b.formers, i.nested = 0 ∧
      i.recursive = b.constructors.any (fun c => recursiveBinder b.names c.signature.type) ∧
      (i.reflexive = true ↔ ∃ view ∈ generation.checked.views, ∃ field ∈ view.fields,
        (∃ a body, field.type = .forallE a body) ∧ occurs b.names field.type = true)) ∧
  SuppliedChecked withRecursors b.names supplied generated

end Kernel.Proof.Inductive
