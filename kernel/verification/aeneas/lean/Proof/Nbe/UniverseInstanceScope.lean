import Proof.Nbe.UniverseSpecialization
import Proof.Nbe.FullCheckTemplate
import Proof.Nbe.Sized

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- A parameter of a correctly sized root selects one of its supplied levels. -/
theorem substOf_parameter_level (parameters : List ConLeche.Name) (levels : List Lvl)
    (arity : parameters.length = levels.length) (parameter : ConLeche.Name)
    (member : parameter ∈ parameters) :
    ∃ level ∈ levels, ∀ assignment, substOf parameters levels assignment parameter = level assignment := by
  induction parameters generalizing levels with
  | nil => cases member
  | cons first parameters ih =>
    cases levels with
    | nil => simp at arity
    | cons level levels =>
      by_cases same : first = parameter
      · exact ⟨level, by simp, fun assignment => by simp [substOf, same]⟩
      · have remaining : parameter ∈ parameters := by simpa [List.mem_cons, Ne.symm same] using member
        obtain ⟨selected, selectedMember, equality⟩ := ih levels (by simpa using arity) remaining
        exact ⟨selected, List.mem_cons_of_mem _ selectedMember,
          fun assignment => by simpa [substOf, same] using equality assignment⟩

/-- Supported universe arguments discharge a declaration's generic sort checks after instantiation. -/
theorem Ctx.Allows.under_root {source target : Ctx} {level : Lvl}
    (supported : source.Allows level) (levels : List Lvl)
    (arity : source.params.length = levels.length)
    (arguments : ∀ argument ∈ levels, target.Allows argument) :
    target.Allows (level.under (CEnv.root source.params levels)) := by
  intro left right agree
  apply supported
  intro parameter member
  obtain ⟨argument, included, selected⟩ := substOf_parameter_level source.params levels arity parameter member
  change substOf source.params levels left parameter = substOf source.params levels right parameter
  rw [selected left, selected right]
  exact arguments argument included left right agree

/-- Replacing source parameters by target-supported levels preserves the full typing of a sort and its successor. -/
theorem Derives.sort_universe_instance {W source target level} (levels : List Lvl)
    (arity : source.params.length = levels.length)
    (arguments : ∀ argument ∈ levels, target.Allows argument)
    (checked : VTypeD W source .full (.sort level) (.sort level.succ)) :
    VTypeD W target .full (.sort (level.under (CEnv.root source.params levels)))
      (.sort ((level.under (CEnv.root source.params levels)).succ)) := by
  unfold VTypeD at checked
  generalize hf : Form.vtype .full (.sort level) (.sort level.succ) = f at checked
  induction checked with
  | vSortFull supported =>
    cases hf
    exact .vSortFull (supported.under_root levels arity arguments)
  | vPiIO => cases hf
  | vtypeVariant hv _ ih =>
    cases hf
    exact ih arity (by rw [hv.sort_inv])
  | _ => cases hf

/-- A universe leaf occurring in stored syntax. Bound and free term indices introduce no universe leaf. -/
inductive UniverseLeaf (W : World) : U32 → Lvl → Prop
  | sort {term handle level} : W.node term = some (.Sort handle) → W.level handle = some level →
      UniverseLeaf W term level
  | constant {term constantName handles levels level} : W.node term = some (.Const constantName handles) →
      W.args handles = some levels → level ∈ levels → UniverseLeaf W term level
  | appFunction {term function argument level} : W.node term = some (.App function argument) →
      UniverseLeaf W function level → UniverseLeaf W term level
  | appArgument {term function argument level} : W.node term = some (.App function argument) →
      UniverseLeaf W argument level → UniverseLeaf W term level
  | lamDomain {term domain body level} : W.node term = some (.Lam domain body) →
      UniverseLeaf W domain level → UniverseLeaf W term level
  | lamBody {term domain body level} : W.node term = some (.Lam domain body) →
      UniverseLeaf W body level → UniverseLeaf W term level
  | piDomain {term domain body level} : W.node term = some (.Pi domain body) →
      UniverseLeaf W domain level → UniverseLeaf W term level
  | piBody {term domain body level} : W.node term = some (.Pi domain body) →
      UniverseLeaf W body level → UniverseLeaf W term level
  | letType {term type value body level} : W.node term = some (.Let type value body) →
      UniverseLeaf W type level → UniverseLeaf W term level
  | letValue {term type value body level} : W.node term = some (.Let type value body) →
      UniverseLeaf W value level → UniverseLeaf W term level
  | letBody {term type value body level} : W.node term = some (.Let type value body) →
      UniverseLeaf W body level → UniverseLeaf W term level
  | projection {term constantName index subject level} : W.node term = some (.Proj constantName index subject) →
      UniverseLeaf W subject level → UniverseLeaf W term level

/-- Every explicit universe leaf of a fully checked expression is supported at its actual captured assignment. -/
theorem inferFull_universeLeaves : ∀ size, ∀ {W frame captured term type},
    DerivesS W frame (.infer .full captured term type) size →
    ∀ level, UniverseLeaf W term level → frame.Allows (level.under captured) := by
  intro size
  induction size using Nat.strong_induction_on with
  | h size ih =>
    intro W frame captured term type checked level leaf
    cases checked with
    | inferBound node _ _ => cases leaf <;> simp_all
    | inferFree node _ _ => cases leaf <;> simp_all
    | inferSort node stored allowed _ => cases leaf <;> simp_all
    | inferConst node levels head =>
      cases leaf <;> simp_all
      cases head with
      | headConst _ _ allowed _ =>
        exact (allowed rfl).2 _ (List.mem_map_of_mem (by assumption))
    | inferNat node _ _ => cases leaf <;> simp_all
    | inferStr node _ => cases leaf <;> simp_all
    | appFullUses node function _ _ _ argument _ _ _ _ =>
      cases leaf <;> simp_all
      · exact ih _ (by omega) function _ (by assumption)
      · exact ih _ (by omega) argument _ (by assumption)
    | appFullAvoids node function _ _ _ argument _ _ _ =>
      cases leaf <;> simp_all
      · exact ih _ (by omega) function _ (by assumption)
      · exact ih _ (by omega) argument _ (by assumption)
    | lamFull node domain _ _ _ _ body _ =>
      cases leaf <;> simp_all
      · exact ih _ (by omega) domain _ (by assumption)
      · exact ih _ (by omega) body _ (by assumption)
    | inferPi node domain _ _ _ _ body _ =>
      cases leaf <;> simp_all
      · exact ih _ (by omega) domain _ (by assumption)
      · exact ih _ (by omega) body _ (by assumption)
    | letFull node annotation _ value _ _ _ _ body =>
      cases leaf <;> simp_all
      · exact ih _ (by omega) annotation _ (by assumption)
      · exact ih _ (by omega) value _ (by assumption)
      · exact ih _ (by omega) body _ (by assumption)
    | inferProj node subject _ _ =>
      cases leaf <;> simp_all
      exact ih _ (by omega) subject _ (by assumption)

/-- Full root checking certifies support of every explicit universe in a declaration's syntax at its own formal parameters. -/
theorem FullCheckTemplate.universe_leaves {W parameters term}
    (checked : FullCheckTemplate W parameters term) (level : Lvl) (leaf : UniverseLeaf W term level) :
    ∀ left right : Assign, (∀ parameter ∈ parameters, left parameter = right parameter) →
      level left = level right := by
  obtain ⟨frame, type, parametersEq, derived⟩ := checked
  obtain ⟨size, sized⟩ := derived.sized
  have support := inferFull_universeLeaves size sized level leaf
  simpa only [Ctx.Allows, parametersEq, Lvl.under, CEnv.subst, id_eq] using support

/-- Instantiating a fully checked template at supported universe arguments preserves every explicit universe-scope check, including beneath binders. -/
theorem FullCheckTemplate.instance_universe_leaves {W parameters term} {target : Ctx}
    (checked : FullCheckTemplate W parameters term) (levels : List Lvl)
    (arity : parameters.length = levels.length)
    (arguments : ∀ argument ∈ levels, target.Allows argument)
    (level : Lvl) (leaf : UniverseLeaf W term level) :
    target.Allows (level.under (CEnv.root parameters levels)) := by
  obtain ⟨frame, type, parametersEq, derived⟩ := checked
  obtain ⟨size, sized⟩ := derived.sized
  have support := inferFull_universeLeaves size sized level leaf
  change frame.Allows level at support
  simpa only [parametersEq] using
    support.under_root levels (by simpa only [parametersEq] using arity) arguments

/-- Each explicit universe in a checked template commutes with specialization at its declaration root. -/
theorem FullCheckTemplate.specialize_universe_leaf {W parameters term}
    (checked : FullCheckTemplate W parameters term) (levels : List Lvl)
    (arity : parameters.length = levels.length) (universeMap : Assign → Assign)
    (level : Lvl) (leaf : UniverseLeaf W term level) :
    (level.under (CEnv.root parameters levels)).specialize universeMap =
      level.under (CEnv.root parameters (levels.map (Lvl.specialize universeMap))) := by
  obtain ⟨frame, type, parametersEq, derived⟩ := checked
  obtain ⟨size, sized⟩ := derived.sized
  have support := inferFull_universeLeaves size sized level leaf
  change frame.Allows level at support
  simpa only [parametersEq] using
    level.under_root_specialize support levels (by simpa only [parametersEq] using arity) universeMap

end Kernel.Proof.Nbe
