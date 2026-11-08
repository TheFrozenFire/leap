import Proof.Inductive.LocalRenamingElimination

namespace Kernel.Proof.Inductive

open ConLeche (Expr)

/-- A recursive field descriptor transports its dependent argument telescope and result indices together. -/
def Recursion.rename (rename : Nat → Nat) (recursion : Recursion) : Recursion :=
  ⟨recursion.target, recursion.indices.map (renameLocals rename), recursion.arguments.map (Local.rename rename)⟩

/-- Minor-premise locals and recursive classifications transform through one common renaming. -/
def Minor.rename (rename : Nat → Nat) (minor : Minor) : Minor :=
  ⟨minor.fields.map (Local.rename rename), minor.classification.map (Option.map (Recursion.rename rename)),
    minor.hypotheses.map (Local.rename rename), minor.minor.rename rename⟩

/-- Recursive-argument inspection is preserved by transport of checking judgments and shared parameters. -/
theorem RecursiveArgument.rename {source target rename block params context field recursion}
    (transport : CheckingRenaming source target rename)
    (fixedParams : params.map (Local.rename rename) = params)
    (recursive : RecursiveArgument source block params context field recursion) :
    RecursiveArgument target block params (context.map (Local.rename rename))
      (field.rename rename) (recursion.rename rename) := by
  obtain ⟨result, opened, family⟩ := recursive
  refine ⟨renameLocals rename result, opened.rename transport, ?_⟩
  simpa only [Recursion.rename, rename_fixed_arguments fixedParams] using family.rename rename

/-- Field classification transports its actual telescope witness and syntactic family test; recursive descriptors retain their exact arguments and indices. -/
theorem FieldClassification.rename {source target rename block params context field tag}
    (forward : CheckingRenaming source target rename)
    (fixedParams : params.map (Local.rename rename) = params)
    (classified : FieldClassification source block params context field tag) :
    FieldClassification target block params (context.map (Local.rename rename))
      (field.rename rename) (tag.map (Recursion.rename rename)) := by
  cases tag with
  | some recursion => exact RecursiveArgument.rename forward fixedParams classified
  | none =>
    obtain ⟨xs, result, opened, failed⟩ := classified
    refine ⟨xs.map (Local.rename rename), renameLocals rename result, opened.rename forward, ?_⟩
    intro ⟨member, indices, family⟩
    have reflected := family.rename rename.symm
    have inverse : renameLocals rename.symm (renameLocals rename result) = result := by
      rw [renameLocals_comp, show (rename.symm ∘ rename : Nat → Nat) = id by funext i; simp,
        renameLocals_id]
    rw [inverse, rename_fixed_arguments (rename_fixed_inverse fixedParams)] at reflected
    exact failed ⟨member, indices.map (renameLocals rename.symm), reflected⟩

/-- Filtering recursive fields commutes with renaming, retaining the pairing and order used for induction hypotheses. -/
theorem Minor.recursive_rename (rename : Nat → Nat) (minor : Minor) :
    (minor.rename rename).recursive =
      minor.recursive.map (Prod.map (Local.rename rename) (Recursion.rename rename)) := by
  simp only [Minor.recursive, Minor.rename, List.zip_map, List.filterMap_map, List.map_filterMap]
  apply congrArg (fun f => List.filterMap f (minor.fields.zip minor.classification))
  funext pair
  rcases pair with ⟨field, tag⟩
  cases tag <;> rfl

/-- The induction-hypothesis expression commutes with renaming, including closure over dependent recursive arguments. -/
theorem rename_hypothesisType (rename : Nat ≃ Nat) (motives : ConLeche.Name → Expr)
    (field : Local) (recursion : Recursion) :
    renameLocals rename (hypothesisType motives field recursion) =
      hypothesisType (fun n => renameLocals rename (motives n)) (field.rename rename) (recursion.rename rename) := by
  simp only [hypothesisType, rename_bindPi rename rename.injective, renameLocals,
    rename_apps, Local.rename_expr, Recursion.rename, rename_arguments]

/-- The complete minor type commutes with local renaming when the shared parameter telescope is fixed. -/
theorem rename_minorType (rename : Nat ≃ Nat) (block : Block) (params : List Local)
    (motives : ConLeche.Name → Expr) (ctor : Constructor) (view : ConstructorView) (minor : Minor)
    (fixedParams : params.map (Local.rename rename) = params) :
    renameLocals rename (minorType block params motives ctor view minor) =
      minorType block params (fun n => renameLocals rename (motives n)) ctor
        (view.rename rename) (minor.rename rename) := by
  simp only [minorType, rename_bindPi rename rename.injective, renameLocals, rename_apps,
    List.map_append, rename_fixed_arguments fixedParams, rename_arguments, ConstructorView.rename, Minor.rename]

/-- Every minor-premise check transports to renamed constructor fields, including negative classifications and exact hypothesis and minor types. -/
theorem MinorChecked.rename {source target rename block params motives ctor view minor}
    (forward : CheckingRenaming source target rename)
    (fixedParams : params.map (Local.rename rename) = params)
    (checked : MinorChecked source block params motives ctor view minor) :
    MinorChecked target block params (fun n => renameLocals rename (motives n)) ctor
      (view.rename rename) (minor.rename rename) := by
  obtain ⟨fields, count, classification, hypotheses, minorType⟩ := checked
  refine ⟨congrArg (List.map (Local.rename rename)) fields, ?_, ?_, ?_, ?_⟩
  · simpa only [Minor.rename, List.length_map] using count
  · intro position field tag fieldEntry tagEntry
    change (minor.fields.map (Local.rename rename))[position]? = some field at fieldEntry
    change (minor.classification.map (Option.map (Recursion.rename rename)))[position]? = some tag at tagEntry
    rw [List.getElem?_map] at fieldEntry tagEntry
    obtain ⟨original, entry, rfl⟩ := Option.map_eq_some_iff.mp fieldEntry
    obtain ⟨originalTag, originalTagEntry, rfl⟩ := Option.map_eq_some_iff.mp tagEntry
    simpa only [List.map_append, fixedParams, List.map_take, Minor.rename] using
      (classification position original originalTag entry originalTagEntry).rename forward fixedParams
  · rw [Minor.recursive_rename]
    apply List.rel_map (fun h fr equality => ?_) hypotheses
    change renameLocals rename h.type = _
    rw [equality, rename_hypothesisType]
    rfl
  · change renameLocals rename minor.minor.type = _
    rw [minorType, rename_minorType rename block params motives ctor view minor fixedParams]

end Kernel.Proof.Inductive
