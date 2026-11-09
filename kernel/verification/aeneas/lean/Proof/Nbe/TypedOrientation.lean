import Proof.Nbe.ClosedSubstitutionObstruction

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe.TypedOrientation

/-! Fully formed type comparisons and elimination-transport fixtures for the raw judgment family. The worlds contain a formed unit declaration and fieldless constructor. The fixtures assert neither an evaluator invariant nor an accepted-world certificate. Their conclusions rule out unrestricted conversion and elimination-transport lemmas; they do not refute the complete typed-substitution interface. -/

open ClosedSubstitutionObstruction (a b)

private def unitDeclaration : DeclInfo :=
  ⟨[], 1#u32, .Inductive 0#usize 0#usize
    (alloc.vec.Vec.from [1#u32] (by simp; scalar_tac)) false
    (alloc.vec.Vec.from [0#u32] (by simp; scalar_tac)), false, false⟩

private def unitConstructor : DeclInfo :=
  ⟨[], 0#u32, .Constructor 0#u32 0#usize 0#usize, false, false⟩

/-- The formed unit declaration and the two syntax leaves of a local family type. -/
structure Fixture (W : World) : Prop where
  unit : W.decl 0#u32 = some unitDeclaration
  constructor : W.decl 1#u32 = some unitConstructor
  domain : W.node 0#u32 = some (.Const 0#u32 none)
  result : W.node 1#u32 = some (.Sort 0#u32)
  one : W.level 0#u32 = some Lvl.zero.succ

/-- A local family has domain Unit and codomain Type. -/
def familyType : CVal := .pi 0#u32 (.mk id []) 1#u32

/-- Applying the same local family to a unit inhabitant yields a type. -/
def familyAt (argument : CVal) : CVal :=
  .neutral (.loc 2 2 familyType none) [.app argument]

private theorem unit_orientation {W Δ} (fixture : Fixture W) :
    ConvD W Δ a b ∧ ¬ ConvD W Δ b a :=
  ClosedSubstitutionObstruction.local_unit_orientation fixture.unit rfl rfl
    fixture.result fixture.one rfl rfl fixture.constructor rfl

private theorem whnf_pi {W Δ d σ body result}
    (reduced : WhnfD W Δ (.pi d σ body) result) : result = .pi d σ body := by
  cases reduced with
  | whnfRefl => rfl
  | whnfStep step _ => cases step

private theorem whnf_sort {W Δ level result}
    (reduced : WhnfD W Δ (.sort level) result) : result = .sort level := by
  cases reduced with
  | whnfRefl => rfl
  | whnfStep step _ => cases step

private theorem no_step {W Δ eliminations result} :
    ¬ Derives W Δ (.step (.neutral (.loc 2 2 familyType none) eliminations) result) := by
  intro step
  cases step

private theorem sort_not_prop {W Δ level} :
    ¬ Derives W Δ (.isProp (.sort level) true) := by
  intro checked
  cases checked with
  | propPi reduced pi => cases whnf_sort reduced; cases pi
  | propYes reduced => cases whnf_sort reduced

private theorem instantiated_type {W Δ argument type} (fixture : Fixture W)
    (instantiated : InstD W Δ familyType argument type) : type = .sort Lvl.zero.succ := by
  cases instantiated with
  | instPi evaluated =>
    cases evaluated with
    | sort stored level eq =>
      cases fixture.result.symm.trans stored
      cases fixture.one.symm.trans level
      exact eq
    | _ => simp_all [fixture.result]

/-- Every value typing of the local family application returns Type, independently of the unit argument. -/
theorem family_type_eq {W Δ grade argument type} (fixture : Fixture W)
    (typed : VTypeD W Δ grade (familyAt argument) type) : type = .sort Lvl.zero.succ := by
  unfold VTypeD at typed
  generalize hf : Form.vtype grade (familyAt argument) type = f at typed
  induction typed generalizing argument type with
  | vPiIO pi => cases hf; cases pi
  | vNeutral head spine =>
    cases hf
    cases head
    cases spine with
    | spineAppIO reduced pi instantiated rest =>
      cases whnf_pi reduced
      cases instantiated_type fixture instantiated
      cases rest
      rfl
    | spineAppFull reduced pi domain typed comparison comparison' instantiated rest =>
      cases whnf_pi reduced
      cases instantiated_type fixture instantiated
      cases rest
      rfl
  | vtypeVariant variant _ ih =>
    cases hf
    obtain ⟨_, _, rfl, head, spine⟩ := variant.neutral_inv
    obtain rfl := head.loc_inv
    obtain ⟨argument', _, rfl, _, rest⟩ := spine.app_inv
    obtain rfl := rest.nil_inv
    exact ih (argument := argument') rfl
  | _ => cases hf

private theorem domain_evaluated {W Δ σ} (fixture : Fixture W) :
    EvalD W Δ σ 0#u32 (.neutral (.const 0#u32 [] .Inductive) []) :=
  .const fixture.domain rfl (.inl (by simp [World.cls, fixture.unit, unitDeclaration, classOf])) rfl

/-- The family's recorded function type has a full formation derivation. -/
theorem formed_family_type {W Δ} (fixture : Fixture W) :
    VTypeD W Δ .full familyType (.sort Lvl.zero.succ.succ) := by
  have unitType : Derives W Δ (.headTy .full (.const 0#u32 [] .Inductive)
      (.sort Lvl.zero.succ)) := by
    refine .headConst fixture.unit rfl (fun _ => ⟨?_, by simp⟩) ?_
    · simp [DeclInfo.Safe, unitDeclaration]
    · exact .constType fixture.unit rfl (.sort fixture.result fixture.one rfl)
  have inferred : VTypeD W Δ .full familyType
      (.sort (Lvl.zero.succ.imax Lvl.zero.succ.succ)) := by
    refine .vPiFull (.inferConst fixture.domain rfl unitType) .whnfRefl
      (.domPi (domain_evaluated fixture)) (k := 0) trivial
      (by simp [CVal.Fresh, CHead.Fresh, CElim.FreshAll]) ?_ .whnfRefl
    exact .inferSort fixture.result fixture.one (fun _ _ _ _ => rfl) rfl
  exact inferred

private theorem family_typed {W Δ argument argumentType} (fixture : Fixture W)
    (typed : VTypeD W Δ .full argument argumentType)
    (compared : ConvD W Δ (.neutral (.const 0#u32 [] .Inductive) []) argumentType) :
    VTypeD W Δ .full (familyAt argument) (.sort Lvl.zero.succ) := by
  refine .vNeutral .headLoc (.spineAppFull (dir := true) .whnfRefl trivial
    (.domPi (domain_evaluated fixture)) typed (fun _ => compared) (fun h => absurd h (by decide)) ?_ .spineNil)
  exact .instPi (.sort fixture.result fixture.one rfl)

/-- Both sides of the asymmetric type comparison are fully formed types. -/
theorem formed_types {W Δ} (fixture : Fixture W) :
    VTypeD W Δ .full (familyAt a) (.sort Lvl.zero.succ) ∧
    VTypeD W Δ .full (familyAt b) (.sort Lvl.zero.succ) := by
  constructor
  · exact family_typed fixture (.vNeutral .headLoc .spineNil) .convRefl
  · exact family_typed fixture (.vNeutral .headLoc .spineNil)
      (.convSpines (by simp [SameHead]) .spinesNil)

private def NoReverse : Form → Prop
  | .conv x y | .cong x y => x = familyAt b → y = familyAt a → False
  | _ => True

private theorem single_spine {W Δ x y xs ys}
    (spine : Derives W Δ (.spines (.loc 2 2 familyType none) xs ys))
    (left : xs = [.app x]) (right : ys = [.app y]) : ConvD W Δ x y := by
  cases spine with
  | spinesNil => cases left
  | spinesApp _ compared =>
    have hx := (List.cons.inj (List.append_inj_right' (s₂ := []) (t₂ := [CElim.app x]) left rfl)).1
    have hy := (List.cons.inj (List.append_inj_right' (s₂ := []) (t₂ := [CElim.app y]) right rfl)).1
    cases CElim.app.inj hx
    cases CElim.app.inj hy
    exact compared
  | spinesProj =>
    have hx := (List.cons.inj (List.append_inj_right' (s₂ := []) (t₂ := [CElim.app x]) left rfl)).1
    cases hx

private theorem no_reverse {W Δ form} (fixture : Fixture W) (derived : Derives W Δ form) :
    NoReverse form := by
  induction derived
  all_goals simp only [NoReverse] at *
  all_goals try trivial
  all_goals try (intro hx hy; cases hx; cases hy)
  all_goals try solve | simp_all [familyAt, a, b, SameClosure, SameHead, natPred, NatZero, IsPi]
  all_goals try solve | exact (no_step (by assumption)).elim
  all_goals try solve | cases (show Derives W _ (.etaConv _ _) from by assumption)
  case convSpines =>
    exact (unit_orientation fixture).2 (single_spine (by assumption) rfl rfl)
  case convProof =>
    have eq := family_type_eq fixture (argument := b) (by assumption)
    have prop := ‹Derives W _ (.isProp _ true)›
    rw [eq] at prop
    exact sort_not_prop prop
  case convUnit =>
    have eq := family_type_eq fixture (argument := b) (by assumption)
    have reduced := ‹Derives W _ (.whnf _ (.neutral _ _))›
    rw [eq] at reduced
    cases whnf_sort reduced
  case congNeutral =>
    cases ‹Derives W _ (.congElims _ _)› with
    | congElimsApp comparison _ =>
      exact (unit_orientation fixture).2 (.convCong comparison)

/-- Query-oriented conversion is asymmetric even between fully checked types, by applying a checked local family to the unit-conversion witnesses. -/
theorem formed_type_orientation {W Δ} (fixture : Fixture W) :
    VTypeD W Δ .full (familyAt a) (.sort Lvl.zero.succ) ∧
    VTypeD W Δ .full (familyAt b) (.sort Lvl.zero.succ) ∧
    ConvD W Δ (familyAt a) (familyAt b) ∧
    ¬ ConvD W Δ (familyAt b) (familyAt a) := by
  obtain ⟨first, second⟩ := formed_types fixture
  exact ⟨first, second,
    .convSpines (by simp [SameHead]) (.spinesApp .spinesNil (unit_orientation fixture).1),
    fun derived => no_reverse fixture derived rfl rfl⟩

/-- A local with the opaque representation of the formed unit type. -/
def opaqueUnitLocal (index : Nat) : CVal :=
  .neutral (.loc index index (.neutral (.const 0#u32 [] .Opaque) []) none) []

private theorem local_type {W Δ grade index type result}
    (typed : VTypeD W Δ grade (.neutral (.loc index index type none) []) result) : result = type := by
  cases VTypeD.headNil_inv (fun _ hh => hh.loc_inv) typed
  rfl

private theorem opaque_whnf {W Δ eliminations result}
    (reduced : WhnfD W Δ (.neutral (.const 0#u32 [] .Opaque) eliminations) result) :
    result = .neutral (.const 0#u32 [] .Opaque) eliminations := by
  cases reduced with
  | whnfRefl => rfl
  | whnfStep step _ => cases step; simp_all

private theorem opaque_unit_type {W Δ grade result} (fixture : Fixture W)
    (typed : VTypeD W Δ grade (.neutral (.const 0#u32 [] .Opaque) []) result) :
    result = .sort Lvl.zero.succ := by
  obtain ⟨_, head⟩ := VTypeD.constNil_inv typed
  cases head with
  | headConst declared _ _ checked =>
    cases fixture.unit.symm.trans declared
    cases checked with
    | constType declared _ evaluated =>
      cases fixture.unit.symm.trans declared
      cases evaluated with
      | sort node level equality =>
        cases fixture.result.symm.trans node
        cases fixture.one.symm.trans level
        exact equality
      | _ => simp_all [unitDeclaration, fixture.result]

private theorem opaque_unit_not_prop {W Δ} (fixture : Fixture W) :
    ¬ Derives W Δ (.isProp (.neutral (.const 0#u32 [] .Opaque) []) true) := by
  intro classified
  cases classified with
  | propPi reduced pi => cases opaque_whnf reduced; cases pi
  | propYes reduced typed sorted zero =>
    cases opaque_whnf reduced
    rw [opaque_unit_type fixture typed] at sorted
    cases whnf_sort sorted
    have impossible := congrFun zero (fun _ => 0)
    simp [Lvl.zero, Lvl.succ] at impossible

private def NoOpaquePair (left right : Nat) : Form → Prop
  | .conv x y | .cong x y => x = opaqueUnitLocal left → y = opaqueUnitLocal right → False
  | _ => True

private theorem no_opaque_pair {W Δ form left right} (fixture : Fixture W)
    (different : left ≠ right) (derived : Derives W Δ form) : NoOpaquePair left right form := by
  induction derived
  all_goals simp only [NoOpaquePair] at *
  all_goals try trivial
  all_goals try (intro hx hy; cases hx; cases hy)
  all_goals try solve | simp_all [opaqueUnitLocal, SameClosure, SameHead, natPred, NatZero, IsPi]
  all_goals try solve | (have step := ‹Derives W _ (.step _ _)›; cases step)
  all_goals try solve | cases (show Derives W _ (.etaConv _ _) from by assumption)
  case convProof =>
    have equality := local_type (index := left) (by assumption)
    apply opaque_unit_not_prop fixture
    rwa [← equality]
  case convUnit =>
    have equality := local_type (index := left) (by assumption)
    have reduced := ‹Derives W _ (.whnf _ (.neutral _ _))›
    rw [equality] at reduced
    cases opaque_whnf reduced

private theorem unit_forward {W Δ} (fixture : Fixture W) (index : Nat) :
    ConvD W Δ a (opaqueUnitLocal index) := by
  apply Derives.convUnit (i := 0#u32) (ctor := 1#u32) (np := 0#usize) (ni := 0#usize)
    (recursive := false) (cparent := 0#u32) (cparams := 0#usize) (is := []) (tes := [])
  · simp [a, IsTypeV]
  · simp [opaqueUnitLocal, IsTypeV]
  · exact .vNeutral .headLoc .spineNil
  · exact .whnfRefl
  · exact ⟨_, _, _, _, fixture.unit, rfl, by simp⟩
  · exact fixture.unit
  · rfl
  · rfl
  · exact fixture.constructor
  · rfl
  · exact .vNeutral .headLoc .spineNil
  · exact .convSpines (by simp [SameHead]) .spinesNil

private def NoFamilyPair (left right : Nat) : Form → Prop
  | .conv x y | .cong x y =>
    x = familyAt (opaqueUnitLocal left) → y = familyAt (opaqueUnitLocal right) → False
  | _ => True

private theorem no_family_pair {W Δ form left right} (fixture : Fixture W)
    (different : left ≠ right) (derived : Derives W Δ form) : NoFamilyPair left right form := by
  induction derived
  all_goals simp only [NoFamilyPair] at *
  all_goals try trivial
  all_goals try (intro hx hy; cases hx; cases hy)
  all_goals try solve | simp_all [familyAt, opaqueUnitLocal, SameClosure, SameHead, natPred, NatZero, IsPi]
  all_goals try solve | exact (no_step (by assumption)).elim
  all_goals try solve | cases (show Derives W _ (.etaConv _ _) from by assumption)
  case convSpines =>
    exact no_opaque_pair fixture different (single_spine (by assumption) rfl rfl) rfl rfl
  case convProof =>
    have equality := family_type_eq fixture (argument := opaqueUnitLocal left) (by assumption)
    have classified := ‹Derives W _ (.isProp _ true)›
    rw [equality] at classified
    exact sort_not_prop classified
  case convUnit =>
    have equality := family_type_eq fixture (argument := opaqueUnitLocal left) (by assumption)
    have reduced := ‹Derives W _ (.whnf _ (.neutral _ _))›
    rw [equality] at reduced
    cases whnf_sort reduced
  case congNeutral =>
    cases ‹Derives W _ (.congElims _ _)› with
    | congElimsApp comparison _ =>
      exact no_opaque_pair fixture different (.convCong comparison) rfl rfl

/-- Either-orientation conversion has a two-edge chain between fully formed types without an edge in either orientation between its endpoints. -/
theorem formed_type_chain_without_comparison {W Δ} (fixture : Fixture W) :
    let first := familyAt (opaqueUnitLocal 1)
    let middle := familyAt a
    let last := familyAt (opaqueUnitLocal 3)
    VTypeD W Δ .full first (.sort Lvl.zero.succ) ∧
    VTypeD W Δ .full middle (.sort Lvl.zero.succ) ∧
    VTypeD W Δ .full last (.sort Lvl.zero.succ) ∧
    ConvD W Δ middle first ∧ ConvD W Δ middle last ∧
    ¬ (ConvD W Δ first last ∨ ConvD W Δ last first) := by
  dsimp only
  refine ⟨?_, (formed_types fixture).1, ?_, ?_, ?_, ?_⟩
  · exact family_typed fixture (.vNeutral .headLoc .spineNil)
      (.convSpines (by simp [SameHead]) .spinesNil)
  · exact family_typed fixture (.vNeutral .headLoc .spineNil)
      (.convSpines (by simp [SameHead]) .spinesNil)
  · exact .convSpines (by simp [SameHead]) (.spinesApp .spinesNil (unit_forward fixture 1))
  · exact .convSpines (by simp [SameHead]) (.spinesApp .spinesNil (unit_forward fixture 3))
  · intro compared
    rcases compared with compared | compared
    · exact no_family_pair fixture (by decide : 1 ≠ 3) compared rfl rfl
    · exact no_family_pair fixture (by decide : 3 ≠ 1) compared rfl rfl

/-- A suspended function type with the chosen family member as its domain. -/
def functionType (argument : CVal) : CVal := .lamType (familyAt argument) (.mk id []) 1#u32

private theorem function_instantiated {W Δ argument value} (fixture : Fixture W) :
    InstD W Δ (functionType argument) value (.sort Lvl.zero.succ.succ) :=
  .instLamType (.inferSort fixture.result fixture.one (by intro impossible; cases impossible) rfl)

private theorem family_fresh {argument} (fresh : argument.Fresh 0) : (familyAt argument).Fresh 0 := by
  simpa [familyAt, familyType, CVal.Fresh, CHead.Fresh, CElim.FreshAll, CEnv.Fresh,
    CEnv.FreshCells] using fresh

private theorem function_converted {W Δ left right} (fixture : Fixture W)
    (comparison : ConvD W Δ (familyAt left) (familyAt right))
    (leftFresh : left.Fresh 0) (rightFresh : right.Fresh 0) :
    ConvD W Δ (functionType left) (functionType right) := by
  have fl := family_fresh leftFresh
  have fr := family_fresh rightFresh
  exact .convPi trivial trivial .domLamType .domLamType comparison
    ⟨fl, trivial⟩ ⟨fr, trivial⟩ fl fr
    (function_instantiated fixture) (function_instantiated fixture) .convRefl

private theorem function_formed {W Δ argument argumentType} (fixture : Fixture W)
    (checked : VTypeD W Δ .full argument argumentType)
    (compared : ConvD W Δ (.neutral (.const 0#u32 [] .Inductive) []) argumentType)
    (fresh : argument.Fresh 0) :
    VTypeD W Δ .full (functionType argument) (.sort Lvl.zero.succ.succ.succ) := by
  exact .vLamTypeFull (σ := .mk id []) (b := 1#u32) (family_typed fixture checked compared) .whnfRefl
    (family_fresh fresh) trivial (function_instantiated fixture)
    (.vSortFull (fun _ _ _ => rfl)) .whnfRefl

private theorem function_whnf {W Δ argument result}
    (reduced : WhnfD W Δ (functionType argument) result) : result = functionType argument := by
  cases reduced with
  | whnfRefl => rfl
  | whnfStep step _ => cases step

/-- Full formation and a conversion of function types do not suffice for replay of a checked elimination at the converted type. The missing endpoint comparison fails in both orientations. -/
theorem checked_elimination_transport_obstruction {W Δ} (fixture : Fixture W) :
    let sourceType := functionType a
    let targetType := functionType (opaqueUnitLocal 1)
    let argument := CVal.neutral (.loc 4 4 (familyAt (opaqueUnitLocal 3)) none) []
    let subject := CVal.neutral (.loc 5 5 sourceType none) []
    VTypeD W Δ .full sourceType (.sort Lvl.zero.succ.succ.succ) ∧
    VTypeD W Δ .full targetType (.sort Lvl.zero.succ.succ.succ) ∧
    VTypeD W Δ .full (familyAt (opaqueUnitLocal 3)) (.sort Lvl.zero.succ) ∧
    VTypeD W Δ .full subject sourceType ∧
    VTypeD W Δ .full argument (familyAt (opaqueUnitLocal 3)) ∧
    ConvD W Δ sourceType targetType ∧
    Derives W Δ (.spine .full subject sourceType [.app argument] (.sort Lvl.zero.succ.succ)) ∧
    (¬ ∃ result, Derives W Δ (.spine .full subject targetType [.app argument] result)) ∧
    ¬ (ConvD W Δ (familyAt (opaqueUnitLocal 1)) (familyAt (opaqueUnitLocal 3)) ∨
      ConvD W Δ (familyAt (opaqueUnitLocal 3)) (familyAt (opaqueUnitLocal 1))) := by
  dsimp only
  obtain ⟨_, _, argumentTypeFormed, firstComparison, lastComparison, missingComparison⟩ :=
    formed_type_chain_without_comparison (Δ := Δ) fixture
  have aFresh : a.Fresh 0 := by simp [a, CVal.Fresh, CHead.Fresh, CElim.FreshAll]
  have bFresh : (opaqueUnitLocal 1).Fresh 0 := by
    simp [opaqueUnitLocal, CVal.Fresh, CHead.Fresh, CElim.FreshAll]
  refine ⟨function_formed fixture (.vNeutral .headLoc .spineNil) .convRefl aFresh,
    function_formed fixture (.vNeutral .headLoc .spineNil)
      (.convSpines (by simp [SameHead]) .spinesNil) bFresh,
    argumentTypeFormed, .vNeutral .headLoc .spineNil, .vNeutral .headLoc .spineNil,
    function_converted fixture firstComparison aFresh bFresh, ?_, ?_, missingComparison⟩
  · exact .spineAppFull (dir := true) .whnfRefl trivial .domLamType (.vNeutral .headLoc .spineNil)
      (fun _ => lastComparison) (fun h => absurd h (by decide)) (function_instantiated fixture) .spineNil
  · rintro ⟨result, checked⟩
    cases checked with
    | spineAppFull reduced pi domain typed comparison comparison' instantiated rest =>
      cases function_whnf reduced
      cases domain
      have equality := local_type (index := 4) typed
      rw [equality] at comparison comparison'
      exact missingComparison (ConvD.of_oriented comparison comparison')

end Kernel.Proof.Nbe.TypedOrientation
