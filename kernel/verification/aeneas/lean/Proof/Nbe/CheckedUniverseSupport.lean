import Proof.Nbe.UniverseDeclarationSupport
import Proof.Nbe.StructuralNames
import Proof.Nbe.ClosedDeclarations

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

private theorem numeralLevel_injective : Function.Injective Terms.numeralLevel := by
  intro a b equal
  have value := congrArg (ConLeche.Level.eval (fun _ => 0)) equal
  have evaluates : ∀ n, (Terms.numeralLevel n).eval (fun _ => 0) = n := by
    intro n; induction n <;> simp_all [Terms.numeralLevel, ConLeche.Level.eval]
  simpa only [evaluates] using value

/-- A syntax reading without local annotations bounds every reachable free node. -/
theorem _root_.Kernel.Proof.Spec.ExprReads.termScoped {W term expression} (nodes : W.SyntaxStored)
    (reading : ExprReads W.terms W.environment noLocals term expression) : TermScoped W 0 term := by
  dsimp only [World.SyntaxStored] at nodes
  induction reading
  all_goals try simp [noLocals] at *
  all_goals
    apply TermScoped.node (by simpa only [nodes] using ‹_›)
    · intro i impossible; cases impossible
    · simp_all [nodeChildren]

/-- The mathematical reading and world leaves agree at exactly the same universe assignments. -/
theorem _root_.Kernel.Proof.Spec.ExprReads.universeAgreement_of_levels {W term expression}
    (levelRead : ∀ handle level, LevelReads W.environment.name_keys W.terms.u.levels handle level →
      W.level handle = some (fun assignment => level.eval assignment))
    (nodes : W.SyntaxStored)
    (reading : ExprReads W.terms W.environment noLocals term expression) (left right : Assign) :
    (∀ level, UniverseLeaf W term level → level left = level right) ↔
      Terms.evalLevels left expression = Terms.evalLevels right expression := by
  dsimp only [World.SyntaxStored] at nodes
  induction reading with
  | bound node => constructor <;> intro h; rfl; intro level leaf; cases leaf <;> simp_all [nodes]
  | free node impossible => simp [noLocals] at impossible
  | sort node level =>
    have stored := levelRead _ _ level
    constructor
    · intro agrees
      simp only [Terms.evalLevels, agrees _ (.sort (by simpa only [nodes] using node) stored)]
    · intro agrees u leaf
      cases leaf <;> simp_all [nodes, Terms.evalLevels]
      exact numeralLevel_injective (by assumption)
  | @const term nameHandle handles cname levels node nameRead levelsRead =>
    have arguments : W.args handles = some (levels.map (fun level assignment => level.eval assignment)) := by
      unfold World.args
      generalize universeIds handles = ids at levelsRead ⊢
      induction levelsRead with
      | nil => rfl
      | cons head tail ih => simp only [List.mapM_cons, levelRead _ _ head, ih, List.map_cons]; rfl
    constructor
    · intro agrees
      simp only [Terms.evalLevels]
      congr 1
      apply List.map_congr_left
      intro level member
      exact congrArg Terms.numeralLevel (agrees _ (.constant (by simpa only [nodes] using node)
        arguments (List.mem_map_of_mem member)))
    · intro agrees u leaf
      cases leaf with
      | constant node' args' member =>
        have same := node.symm.trans (by simpa only [nodes] using node')
        simp only [Option.some.injEq, expr_ast.Node.Const.injEq] at same
        rcases same with ⟨rfl, rfl⟩
        rw [arguments] at args'
        cases args'
        obtain ⟨level, included, rfl⟩ := List.mem_map.mp member
        simp only [Terms.evalLevels, ConLeche.Expr.const.injEq, true_and] at agrees
        have equal := List.map_inj_left.mp agrees level included
        exact numeralLevel_injective equal
      | _ => simp_all [nodes]
  | app node f a ihf iha | lam node f a ihf iha | pi node f a ihf iha =>
    constructor
    · intro agrees
      have hf := ihf.mp (fun level leaf => agrees level (by first
        | exact .appFunction (by simpa only [nodes] using node) leaf
        | exact .lamDomain (by simpa only [nodes] using node) leaf
        | exact .piDomain (by simpa only [nodes] using node) leaf))
      have ha := iha.mp (fun level leaf => agrees level (by first
        | exact .appArgument (by simpa only [nodes] using node) leaf
        | exact .lamBody (by simpa only [nodes] using node) leaf
        | exact .piBody (by simpa only [nodes] using node) leaf))
      simp only [Terms.evalLevels, hf, ha]
    · intro agrees level leaf
      simp only [Terms.evalLevels, ConLeche.Expr.app.injEq, ConLeche.Expr.lam.injEq,
        ConLeche.Expr.forallE.injEq] at agrees
      cases leaf <;> simp_all [nodes]
  | letE node t v b iht ihv ihb =>
    constructor
    · intro agrees
      have ht := iht.mp (fun level leaf => agrees level (.letType (by simpa only [nodes] using node) leaf))
      have hv := ihv.mp (fun level leaf => agrees level (.letValue (by simpa only [nodes] using node) leaf))
      have hb := ihb.mp (fun level leaf => agrees level (.letBody (by simpa only [nodes] using node) leaf))
      simp only [Terms.evalLevels, ht, hv, hb]
    · intro agrees level leaf
      simp only [Terms.evalLevels, ConLeche.Expr.letE.injEq] at agrees
      cases leaf <;> simp_all [nodes]
  | nat node bytes => constructor <;> intro h; rfl; intro level leaf; cases leaf <;> simp_all [nodes]
  | str node => constructor <;> intro h; rfl; intro level leaf; cases leaf <;> simp_all [nodes]
  | proj node nameRead subject ih =>
    constructor
    · intro agrees
      have hs := ih.mp (fun level leaf => agrees level (.projection (by simpa only [nodes] using node) leaf))
      simp only [Terms.evalLevels, hs]
    · intro agrees level leaf
      simp only [Terms.evalLevels, ConLeche.Expr.proj.injEq] at agrees
      cases leaf <;> simp_all [nodes]

/-- Structural level agreement supplies the syntax-only universe correspondence. -/
theorem _root_.Kernel.Proof.Spec.ExprReads.universeAgreement {W names engine term expression}
    (world : StructuralWorldMatches W names engine) (nodes : W.SyntaxStored)
    (reading : ExprReads W.terms W.environment noLocals term expression) (left right : Assign) :
    (∀ level, UniverseLeaf W term level → level left = level right) ↔
      Terms.evalLevels left expression = Terms.evalLevels right expression :=
  reading.universeAgreement_of_levels (fun _ _ read => world.level_of_read
    (by simpa only [world.nameKeys, world.storage, world.environment] using read)) nodes left right

/-- Closed syntax supported in its declared parameters supplies universe support before any check. -/
theorem _root_.Kernel.Proof.Spec.ExprReads.universeSupport_of_syntax {W term expression parameters}
    (levelRead : ∀ handle level, LevelReads W.environment.name_keys W.terms.u.levels handle level →
      W.level handle = some (fun assignment => level.eval assignment))
    (nodes : W.SyntaxStored)
    (reading : ExprReads W.terms W.environment noLocals term expression)
    (supported : Terms.UniverseSupported parameters expression) :
    UniverseTemplateSupport W parameters term :=
  ⟨reading.termScoped nodes, fun level leaf left right agree =>
    ((reading.universeAgreement_of_levels levelRead nodes left right).mpr
      (supported left right agree)) level leaf⟩

/-- A retained source-body certificate excludes term-level locals in its installed syntax. -/
theorem CheckedBody.termScoped {W parameters term} (certificate : CheckedBody W parameters term)
    (nodes : W.SyntaxStored) : TermScoped W 0 term := by
  obtain ⟨arity, expression, reading, source, _⟩ := certificate.reading
  exact reading.termScoped nodes

/-- Every installed declaration type is local-free, including signatures with renamed universe parameters. -/
theorem WorldMatches.typeTermScoped {W names engine handle declaration}
    (matching : WorldMatches W names engine) (found : W.decl handle = some declaration) :
    TermScoped W 0 declaration.ty := by
  obtain ⟨certificate⟩ := matching.checkedDeclarations.types handle declaration found
  exact certificate.termScoped matching.syntaxStored

/-- Definition support follows from the current-world check and the installed source reading. -/
theorem WorldMatches.definitionUniverseSupport {W names engine handle declaration value hints}
    (matching : WorldMatches W names engine) (found : W.decl handle = some declaration)
    (kind : declaration.kind = .Definition value hints) (safe : declaration.Safe) :
    UniverseTemplateSupport W declaration.params value := by
  obtain ⟨certificate⟩ := matching.checkedDeclarations.definitions handle declaration value hints found kind
  exact matching.definitionBodiesChecked.universeSupport found kind safe
    (certificate.toCheckedBody.termScoped matching.syntaxStored)

/-- Declaration types retain universe support through their source syntax link; inference is used only in the original checking world. -/
theorem CheckedBody.universeSupport_of_parameters_and_levels {W parameters term}
    (certificate : CheckedBody W parameters term)
    (parametersEq : certificate.sourceParameters = parameters)
    (levelRead : ∀ handle level, LevelReads W.environment.name_keys W.terms.u.levels handle level →
      W.level handle = some (fun assignment => level.eval assignment))
    (nodes : W.SyntaxStored) :
    UniverseTemplateSupport W parameters term := by
  obtain ⟨arity, expression, targetRead, ⟨actual, sourceRead, agreement⟩, _⟩ := certificate.reading
  rw [parametersEq, ConLeche.Expr.instantiateLevelParams_self] at agreement
  obtain ⟨sourceNames, sourceEngine, sourceMatching⟩ := certificate.sourceMatching
  refine ⟨targetRead.termScoped nodes, ?_⟩
  intro level leaf left right agree
  apply ((targetRead.universeAgreement_of_levels levelRead nodes left right).mpr ?_) level leaf
  have sourceAgrees := (sourceRead.universeAgreement sourceMatching certificate.sourceNodes left right).mp
    (fun level leaf => certificate.checked.universe_leaves level leaf left right
      (by simpa only [parametersEq] using agree))
  exact (agreement left).symm.trans (sourceAgrees.trans (agreement right))

/-- Structural matching supplies the target level readings for source-check support. -/
theorem CheckedBody.universeSupport_of_parameters {W names engine parameters term}
    (certificate : CheckedBody W parameters term)
    (parametersEq : certificate.sourceParameters = parameters)
    (matching : StructuralWorldMatches W names engine) (nodes : W.SyntaxStored) :
    UniverseTemplateSupport W parameters term :=
  certificate.universeSupport_of_parameters_and_levels parametersEq
    (fun _ _ read => matching.level_of_read
      (by simpa only [matching.nameKeys, matching.storage, matching.environment] using read)) nodes

/-- Constructor signatures retain support from their original checking source at the same formal parameters. -/
theorem WorldMatches.constructorUniverseSupport {W names engine handle declaration parent params fields}
    (matching : WorldMatches W names engine) (found : W.decl handle = some declaration)
    (kind : declaration.kind = .Constructor parent params fields) :
    UniverseTemplateSupport W declaration.params declaration.ty := by
  obtain ⟨certificate⟩ := matching.checkedDeclarations.constructorTypes handle declaration parent params fields found kind
  exact certificate.toCheckedBody.universeSupport_of_parameters certificate.parametersEq
    matching.toStructuralWorldMatches matching.syntaxStored

/-- A raw universe parameter outside the declaration's formal list cannot satisfy universe support. -/
theorem undeclared_parameter_not_supported {parameters : List ConLeche.Name} {parameter : ConLeche.Name}
    (absent : parameter ∉ parameters) :
    ¬ (∀ left right : Assign, (∀ universeName ∈ parameters, left universeName = right universeName) →
      (ConLeche.Level.param parameter).eval left = (ConLeche.Level.param parameter).eval right) := by
  classical
  intro supported
  have impossible := supported (fun _ => 0) (fun universeName => if universeName = parameter then 1 else 0) (by
    intro universeName member
    have different : universeName ≠ parameter := by intro same; subst universeName; exact absent member
    simp only [different, ↓reduceIte])
  simpa only [ConLeche.Level.eval, ↓reduceIte, Nat.zero_ne_one] using impossible

/-- Source certificates carry either the same formal parameter names as their check or direct support of the supplied syntax in its own parameters. -/
theorem CheckedBody.universeSupport {W names engine parameters term}
    (certificate : CheckedBody W parameters term)
    (matching : StructuralWorldMatches W names engine) (nodes : W.SyntaxStored) :
    UniverseTemplateSupport W parameters term := by
  obtain ⟨arity, expression, reading, source, hygiene⟩ := certificate.reading
  rcases hygiene with same | supported
  · exact certificate.universeSupport_of_parameters same.symm matching nodes
  · exact ⟨reading.termScoped nodes, fun level leaf left right agree =>
      ((reading.universeAgreement matching nodes left right).mpr (supported left right agree)) level leaf⟩

/-- Source checks establish support using target syntax and level readings alone.
The target structural invariant need not already carry declaration support. -/
theorem CheckedBody.universeSupport_of_levels {W parameters term}
    (certificate : CheckedBody W parameters term)
    (levelRead : ∀ handle level, LevelReads W.environment.name_keys W.terms.u.levels handle level →
      W.level handle = some (fun assignment => level.eval assignment))
    (nodes : W.SyntaxStored) : UniverseTemplateSupport W parameters term := by
  obtain ⟨arity, expression, reading, source, hygiene⟩ := certificate.reading
  rcases hygiene with same | supported
  · exact certificate.universeSupport_of_parameters_and_levels same.symm levelRead nodes
  · exact reading.universeSupport_of_syntax levelRead nodes supported

/-- Checked declarations supply structural declaration support without assuming a
structural invariant for the target world. -/
theorem CheckedDeclarations.declarationUniverseSupport {W}
    (checked : CheckedDeclarations W)
    (levelRead : ∀ handle level, LevelReads W.environment.name_keys W.terms.u.levels handle level →
      W.level handle = some (fun assignment => level.eval assignment))
    (nodes : W.SyntaxStored) : DeclarationUniverseSupport W where
  types handle declaration found := by
    obtain ⟨certificate⟩ := checked.types handle declaration found
    exact certificate.universeSupport_of_levels levelRead nodes
  definitions handle declaration value hints found kind _ := by
    obtain ⟨certificate⟩ := checked.definitions handle declaration value hints found kind
    exact certificate.toCheckedBody.universeSupport_of_levels levelRead nodes
  rules handle declaration np ni nm minors rules k parent rule found kind member := by
    obtain ⟨certificate⟩ := checked.rules handle declaration np ni nm minors rules k parent rule found kind member
    exact certificate.body.universeSupport_of_levels levelRead nodes

/-- Checked declarations retain universe support for every installed type, including supplied signatures checked under positional parameter renaming. -/
theorem WorldMatches.declarationTypeUniverseSupport {W names engine}
    (matching : WorldMatches W names engine) {handle declaration}
    (found : W.decl handle = some declaration) :
    UniverseTemplateSupport W declaration.params declaration.ty := by
  obtain ⟨certificate⟩ := matching.checkedDeclarations.types handle declaration found
  exact certificate.universeSupport matching.toStructuralWorldMatches matching.syntaxStored

/-- Matching declarations export universe support from their source type certificates, persistent definition checks and actual installed-rule checks. -/
theorem WorldMatches.declarationUniverseSupport {W names engine}
    (matching : WorldMatches W names engine) : DeclarationUniverseSupport W where
  types handle declaration found := matching.declarationTypeUniverseSupport found
  definitions handle declaration value hints found kind safe := by
    exact matching.definitionUniverseSupport found kind safe
  rules handle declaration np ni nm minors rs k parent rule found kind member := by
    obtain ⟨certificate⟩ := matching.checkedDeclarations.rules handle declaration np ni nm minors rs k parent rule found kind member
    exact certificate.body.universeSupport matching.toStructuralWorldMatches matching.syntaxStored

end Kernel.Proof.Nbe
