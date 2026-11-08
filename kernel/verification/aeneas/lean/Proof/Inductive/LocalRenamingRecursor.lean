import Proof.Inductive.LocalRenamingMinor
import Proof.Inductive.Package

namespace Kernel.Proof.Inductive

open ConLeche (Expr)

/-- Motive indices, major and motive locals transform together under local renaming. -/
def Motive.rename (rename : Nat → Nat) (motive : Motive) : Motive :=
  ⟨motive.indices.map (Local.rename rename), motive.major.rename rename, motive.motive.rename rename⟩

/-- A rule renames its expression, retaining its constructor and field count. -/
def Rule.rename (rename : Nat → Nat) (rule : Rule) : Rule :=
  {rule with rhs := renameLocals rename rule.rhs}

/-- Recursor renaming transforms its type and rule bodies while retaining every declaration identity and metadata field. -/
def Recursor.rename (rename : Nat → Nat) (recursor : Recursor) : Recursor :=
  ⟨⟨recursor.signature.name, recursor.signature.levelParams, renameLocals rename recursor.signature.type⟩,
    recursor.nparams, recursor.nindices, recursor.nmotives, recursor.nminors,
    recursor.rules.map (Rule.rename rename), recursor.k, recursor.parent⟩

/-- Motive type construction commutes with renaming, including abstraction of dependent indices and the major premise. -/
theorem rename_motiveType (rename : Nat ≃ Nat) (motive : Motive) (elimination : ConLeche.Level) :
    renameLocals rename (motiveType motive elimination) = motiveType (motive.rename rename) elimination := by
  simp only [motiveType, rename_bindPi rename rename.injective, List.map_singleton, renameLocals, Motive.rename]

/-- Recursor type construction commutes with renaming of its complete parameter, motive and minor prefix. -/
theorem rename_recursorType (rename : Nat ≃ Nat) (params motives minors : List Local) (motive : Motive) :
    renameLocals rename (recursorType params motives minors motive) =
      recursorType (params.map (Local.rename rename)) (motives.map (Local.rename rename))
        (minors.map (Local.rename rename)) (motive.rename rename) := by
  simp only [recursorType, rename_bindPi rename rename.injective, List.map_singleton, renameLocals,
    rename_apps, rename_arguments, Local.rename_expr, Motive.rename]

/-- A recursive call's argument telescope, explicit argument indices and common prefix commute with renaming. -/
theorem rename_recursiveCall (rename : Nat ≃ Nat) (recnames : ConLeche.Name → ConLeche.Name)
    (levels : List ConLeche.Level) (params motives minors : List Local) (field : Local) (recursion : Recursion) :
    renameLocals rename (recursiveCall recnames levels params motives minors field recursion) =
      recursiveCall recnames levels (params.map (Local.rename rename)) (motives.map (Local.rename rename))
        (minors.map (Local.rename rename)) (field.rename rename) (recursion.rename rename) := by
  simp only [recursiveCall, rename_bindLambda rename rename.injective, rename_apps, renameLocals,
    List.map_append, List.map_singleton, rename_arguments, Local.rename_expr, Recursion.rename]

/-- Complete generated computation rules commute with renaming of all allocated locals, without changing constructor metadata. -/
theorem rename_generatedRule (rename : Nat ≃ Nat) (recnames : ConLeche.Name → ConLeche.Name)
    (levels : List ConLeche.Level) (params motives minors : List Local) (ctor : Constructor) (minor : Minor) :
    (generatedRule recnames levels params motives minors ctor minor).rename rename =
      generatedRule recnames levels (params.map (Local.rename rename)) (motives.map (Local.rename rename))
        (minors.map (Local.rename rename)) ctor (minor.rename rename) := by
  have calls : (minor.recursive.map (fun (field, recursion) =>
      recursiveCall recnames levels params motives minors field recursion)).map (renameLocals rename) =
      (minor.rename rename).recursive.map (fun (field, recursion) =>
        recursiveCall recnames levels (params.map (Local.rename rename)) (motives.map (Local.rename rename))
          (minors.map (Local.rename rename)) field recursion) := by
    rw [Minor.recursive_rename, List.map_map, List.map_map]
    congr 1
    funext pair
    rcases pair with ⟨field, recursion⟩
    exact rename_recursiveCall rename recnames levels params motives minors field recursion
  simp only [generatedRule, Rule.rename, rename_bindLambda rename rename.injective, rename_apps,
    List.map_append, calls]
  simp only [Minor.rename, List.length_map, rename_arguments, Local.rename_expr]

/-- The full motive judgment transports to new local levels with the original closed type-former signature and shared parameters fixed. -/
theorem MotiveChecked.rename {source target rename block params elimination former motive}
    (transport : CheckingRenaming source target rename)
    (fixedParams : params.map (Local.rename rename) = params)
    (closed : former.signature.type.hasFvar = false)
    (checked : MotiveChecked source block params elimination former motive) :
    MotiveChecked target block params elimination former (motive.rename rename) := by
  obtain ⟨⟨tail, u, paramsOpened, indicesOpened⟩, count, major, type⟩ := checked
  refine ⟨⟨renameLocals rename tail, u, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa only [List.map_nil, fixedParams, rename_closed rename _ closed] using paramsOpened.rename transport
  · simpa only [fixedParams, renameLocals, Motive.rename] using indicesOpened.rename transport
  · simpa only [Motive.rename, List.length_map] using count
  · change renameLocals rename motive.major.type = _
    rw [major, rename_apps, List.map_append, rename_fixed_arguments fixedParams]
    simp only [Motive.rename, renameLocals, rename_arguments]
  · change renameLocals rename motive.motive.type = _
    rw [type, rename_motiveType]

/-- The generated recursor declaration commutes with complete local renaming, including its ordered parent-filtered rules and all universe and count metadata. -/
theorem rename_generatedRecursor (rename : Nat ≃ Nat) (block : Block)
    (recnames : ConLeche.Name → ConLeche.Name) (universes : List ConLeche.Name)
    (params motives minors : List Local) (k : Bool) (former : Former) (motive : Motive)
    (constructors : List (Constructor × Minor)) :
    (generatedRecursor block recnames universes params motives minors k former motive constructors).rename rename =
      generatedRecursor block recnames universes (params.map (Local.rename rename))
        (motives.map (Local.rename rename)) (minors.map (Local.rename rename)) k former (motive.rename rename)
        (constructors.map (Prod.map id (Minor.rename rename))) := by
  simp only [generatedRecursor, Recursor.rename, rename_recursorType, List.length_map]
  congr 1
  simp [List.filter_map, List.map_map, Function.comp_def, Prod.map, rename_generatedRule]

/-- A recursor rule's constructor application commutes with renaming of its locals and view. -/
theorem rename_ruleLeft (rename : Nat → Nat) (recursor : Recursor) (ctor : Constructor)
    (levels : List ConLeche.Level) (params motives minors : List Local) (view : ConstructorView) :
    renameLocals rename (ruleLeft recursor ctor levels params motives minors view) =
      ruleLeft (recursor.rename rename) ctor levels (params.map (Local.rename rename))
        (motives.map (Local.rename rename)) (minors.map (Local.rename rename)) (view.rename rename) := by
  simp only [ruleLeft, rename_apps, renameLocals, List.map_append, List.map_singleton,
    rename_arguments, ConstructorView.rename, Recursor.rename]

/-- Applying the closed rule body to its locals commutes with renaming. -/
theorem rename_ruleRight (rename : Nat → Nat) (rule : Rule) (params motives minors fields : List Local) :
    renameLocals rename (ruleRight rule params motives minors fields) =
      ruleRight (rule.rename rename) (params.map (Local.rename rename)) (motives.map (Local.rename rename))
        (minors.map (Local.rename rename)) (fields.map (Local.rename rename)) := by
  simp only [ruleRight, rename_apps, List.map_append, rename_arguments, Rule.rename]

/-- Subject-reduction evidence transports both application typings and their exact conversion. -/
theorem RulePreservesType.rename {source target rename context left right}
    (transport : CheckingRenaming source target rename)
    (checked : RulePreservesType source context left right) :
    RulePreservesType target (context.map (Local.rename rename)) (renameLocals rename left) (renameLocals rename right) := by
  obtain ⟨expected, actual, leftTyped, rightTyped, converted⟩ := checked
  exact ⟨renameLocals rename expected, renameLocals rename actual,
    transport.typing leftTyped, transport.typing rightTyped, transport.defeq converted⟩

/-- Every generated recursor rule retains its constructor metadata and subject-reduction evidence under a common local renaming. -/
theorem RecursorRulesChecked.rename {source target rename block params motives minors views recursor}
    (transport : CheckingRenaming source target rename)
    (checked : RecursorRulesChecked source block params motives minors views recursor) :
    RecursorRulesChecked target block (params.map (Local.rename rename)) (motives.map (Local.rename rename))
      (minors.map (Local.rename rename)) (views.map (ConstructorView.rename rename)) (recursor.rename rename) := by
  intro rule member
  obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
  obtain ⟨ctor, view, pairMember, ctorName, fieldCount, parent, preservation⟩ := checked original originalMember
  refine ⟨ctor, view.rename rename, ?_, ctorName, fieldCount, parent, ?_⟩
  · have mapped := (List.zip_map (f := id) (g := ConstructorView.rename rename)
      (l₁ := block.constructors) (l₂ := views))
    simp only [List.map_id] at mapped
    rw [mapped]
    exact List.mem_map.mpr ⟨(ctor, view), pairMember, rfl⟩
  · have transported := preservation.rename transport
    simpa only [List.map_append, rename_ruleLeft, rename_ruleRight, ConstructorView.rename] using transported

end Kernel.Proof.Inductive
