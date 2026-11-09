import Proof.Spec.NestedBlockStatements

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction
open Model Semantics ConLeche.Term

universe v
variable {V : Type v} [SetTheory V]

namespace BlockModelAtValuation

variable {cval : Name → (Name → Nat) → V} {names : List Name} {d : BlockData V}
  (model : BlockModelAtValuation cval names d) {ψ : Name → Nat} {ρp ρq : Nat → V}

include model

/-- The carrier is a closed tuple at every fitting parameter valuation, including universe zero. -/
theorem carrier_closed (hs : Sat V (d.params ψ).reverse ρp) :
    IsClosedTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp)
      (lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp)) :=
  ⟨lfpTuple_mem _ _ _ _, lfpTuple_closed ((model.accessible hs).closed (model.maps ψ ρp hs))
    (model.accessible hs).mono (model.maps ψ ρp hs)⟩

/-- The fixed-point equation holds at every fitting parameter valuation, including universe zero. -/
theorem carrier_fixed (hs : Sat V (d.params ψ).reverse ρp) {c : Nat} (hc : c < d.N) :
    d.Φ ψ ρp (lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp)) c =
      lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp) c :=
  lfpTuple_eq ((model.accessible hs).closed (model.maps ψ ρp hs))
    (model.accessible hs).mono (model.maps ψ ρp hs) hc

/-- Ordered parameter instances with common index sets and ordered operators have ordered carriers. -/
theorem carrier_parameter_mono (_hp : Sat V (d.params ψ).reverse ρp)
    (hq : Sat V (d.params ψ).reverse ρq)
    (indices : ∀ c, c < d.N → d.idx ψ ρp c = d.idx ψ ρq c)
    (operators : ∀ X, InTupleSpace (d.w ψ) d.N (d.idx ψ ρp) X →
      TupleLe d.N (d.idx ψ ρp) (d.Φ ψ ρp X) (d.Φ ψ ρq X)) :
    TupleLe d.N (d.idx ψ ρp)
      (lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp))
      (lfpTuple (d.w ψ) d.N (d.idx ψ ρq) (d.Φ ψ ρq)) := by
  have closed := model.carrier_closed hq
  have space : InTupleSpace (d.w ψ) d.N (d.idx ψ ρp)
      (lfpTuple (d.w ψ) d.N (d.idx ψ ρq) (d.Φ ψ ρq)) := by
    intro c hc
    rw [indices c hc]
    exact closed.1 c hc
  apply lfpTuple_le
  refine ⟨space, fun c hc i hi x hx => ?_⟩
  exact closed.2 c hc i (by rwa [← indices c hc]) x (operators _ space c hc i hi x hx)

/-- An operator reads only the actual tuple components of its family space. -/
theorem operator_congr (hs : Sat V (d.params ψ).reverse ρp) {X Y : Nat → V}
    (hX : InTupleSpace (d.w ψ) d.N (d.idx ψ ρp) X)
    (hY : InTupleSpace (d.w ψ) d.N (d.idx ψ ρp) Y)
    (same : ∀ c, c < d.N → X c = Y c) {c : Nat} (hc : c < d.N) :
    d.Φ ψ ρp X c = d.Φ ψ ρp Y c := by
  have mono := (model.accessible hs).mono
  apply famSpace_ext (model.maps ψ ρp hs X hX c hc) (model.maps ψ ρp hs Y hY c hc)
  intro i hi
  apply Subset.antisymm
  · exact mono X Y hX hY (fun m hm => by rw [same m hm]; exact FamLe.refl _ _) c hc i hi
  · exact mono Y X hY hX (fun m hm => by rw [same m hm]; exact FamLe.refl _ _) c hc i hi

end BlockModelAtValuation

/-- A block's constructor values use the common tagged-field encoding, with proof injections collapsed to the point. -/
def CanonicalBlockInjections (d : BlockData V) : Prop :=
  ∀ ψ c j fs, d.inj ψ c j fs =
    if d.w ψ = 0 then (pt : V) else Tower.inj j (Tower.mkTower (fs ++ [pt]))

/-- Package block readings use the common constructor encoding at every universe, including Prop. -/
theorem BlockReading.canonicalInjections (r : BlockReading) : CanonicalBlockInjections (r.data (V := V)) := by
  intro ψ c j fs
  rfl

namespace AuxiliaryContainerInstance

variable {d : BlockData V} {ψ : Name → Nat} {ρp : Nat → V}
  (occurrence : AuxiliaryContainerInstance d ψ ρp)

/-- Replace exactly this container group's components of an expanded tuple. -/
noncomputable def replace (X Z : Nat → V) (c : Nat) : V :=
  open Classical in
  if h : ∃ m, m < occurrence.container.N ∧ c = occurrence.slot m then Z h.choose else X c

/-- Replacing the group assigns its specified value at each member slot. -/
theorem replace_slot (X Z : Nat → V) {m : Nat} (hm : m < occurrence.container.N) :
    occurrence.replace X Z (occurrence.slot m) = Z m := by
  classical
  unfold replace
  rw [dite_eq_left ⟨m, hm, rfl⟩]
  congr 1
  exact occurrence.slotInjective _ _ (Classical.choose_spec (⟨m, hm, rfl⟩ :
    ∃ n, n < occurrence.container.N ∧ occurrence.slot m = occurrence.slot n)).1 hm
    (Classical.choose_spec (⟨m, hm, rfl⟩ :
      ∃ n, n < occurrence.container.N ∧ occurrence.slot m = occurrence.slot n)).2.symm

/-- Replacing a group preserves every component outside that group. -/
theorem replace_outside (X Z : Nat → V) {c : Nat}
    (outside : ∀ m, m < occurrence.container.N → c ≠ occurrence.slot m) :
    occurrence.replace X Z c = X c := by
  classical
  exact dite_eq_right (by rintro ⟨m, hm, same⟩; exact outside m hm same)

/-- Restricting a valid expanded tuple gives a valid container tuple at its parameter instance. -/
theorem restrict_mem {X : Nat → V} (hX : InTupleSpace (d.w ψ) d.N (d.idx ψ ρp) X) :
    InTupleSpace (occurrence.container.w occurrence.levels) occurrence.container.N
      (occurrence.container.idx occurrence.levels (occurrence.frame X)) (fun m => X (occurrence.slot m)) := by
  intro m hm
  rw [occurrence.levelEq, occurrence.indexSets X hX m hm]
  exact hX _ (occurrence.slotBound m hm)

/-- A valid replacement remains in the expanded tuple space. -/
theorem replace_mem {X Z : Nat → V} (hX : InTupleSpace (d.w ψ) d.N (d.idx ψ ρp) X)
    (hZ : InTupleSpace (occurrence.container.w occurrence.levels) occurrence.container.N
      (occurrence.container.idx occurrence.levels (occurrence.frame X)) Z) :
    InTupleSpace (d.w ψ) d.N (d.idx ψ ρp) (occurrence.replace X Z) := by
  classical
  intro c hc
  by_cases selected : ∃ m, m < occurrence.container.N ∧ c = occurrence.slot m
  · obtain ⟨m, hm, rfl⟩ := selected
    rw [occurrence.replace_slot X Z hm]
    have member := hZ m hm
    rwa [occurrence.levelEq, occurrence.indexSets X hX m hm] at member
  · rw [occurrence.replace_outside X Z (by intro m hm same; exact selected ⟨m, hm, same⟩)]
    exact hX c hc

/-- A group's own carrier components do not enter its parameter instance. -/
theorem frame_replace {X Z : Nat → V} (hX : InTupleSpace (d.w ψ) d.N (d.idx ψ ρp) X)
    (hZ : InTupleSpace (occurrence.container.w occurrence.levels) occurrence.container.N
      (occurrence.container.idx occurrence.levels (occurrence.frame X)) Z) :
    occurrence.frame (occurrence.replace X Z) = occurrence.frame X := by
  apply occurrence.frameIndependent _ _ (occurrence.replace_mem hX hZ) hX
  intro c _ outside
  exact occurrence.replace_outside X Z outside

/-- Replacing the same group by the same tuple preserves ordering of the outside components. -/
theorem replace_same_mono {X Y : Nat → V} (hXY : TupleLe d.N (d.idx ψ ρp) X Y) (Z : Nat → V) :
    TupleLe d.N (d.idx ψ ρp) (occurrence.replace X Z) (occurrence.replace Y Z) := by
  classical
  intro c hc
  by_cases selected : ∃ m, m < occurrence.container.N ∧ c = occurrence.slot m
  · obtain ⟨m, hm, rfl⟩ := selected
    rw [occurrence.replace_slot X Z hm, occurrence.replace_slot Y Z hm]
    exact FamLe.refl _ _
  · have outside : ∀ m, m < occurrence.container.N → c ≠ occurrence.slot m := by
      intro m hm same
      exact selected ⟨m, hm, same⟩
    rw [occurrence.replace_outside X Z outside, occurrence.replace_outside Y Z outside]
    exact hXY c hc

/-- Replacing a group by a smaller tuple makes the whole expanded tuple smaller. -/
theorem replace_le {X Z : Nat → V} (hX : InTupleSpace (d.w ψ) d.N (d.idx ψ ρp) X)
    (hZX : TupleLe occurrence.container.N
      (occurrence.container.idx occurrence.levels (occurrence.frame X)) Z (fun m => X (occurrence.slot m))) :
    TupleLe d.N (d.idx ψ ρp) (occurrence.replace X Z) X := by
  classical
  intro c hc
  by_cases selected : ∃ m, m < occurrence.container.N ∧ c = occurrence.slot m
  · obtain ⟨m, hm, rfl⟩ := selected
    rw [occurrence.replace_slot X Z hm]
    have below := hZX m hm
    rwa [occurrence.indexSets X hX m hm] at below
  · rw [occurrence.replace_outside X Z (by intro m hm same; exact selected ⟨m, hm, same⟩)]
    exact FamLe.refl _ _

/-- At a replaced group the expanded operator is the container operator at the unchanged parameter frame. -/
theorem operator_replace {X Z : Nat → V} (hX : InTupleSpace (d.w ψ) d.N (d.idx ψ ρp) X)
    (hZ : InTupleSpace (occurrence.container.w occurrence.levels) occurrence.container.N
      (occurrence.container.idx occurrence.levels (occurrence.frame X)) Z)
    {m : Nat} (hm : m < occurrence.container.N) :
    d.Φ ψ ρp (occurrence.replace X Z) (occurrence.slot m) =
      occurrence.container.Φ occurrence.levels (occurrence.frame X) Z m := by
  rw [occurrence.auxiliaryOperator _ (occurrence.replace_mem hX hZ) m hm, occurrence.frame_replace hX hZ]
  apply occurrence.model.operator_congr (occurrence.frameFits X hX) _ hZ _ hm
  · have member := occurrence.restrict_mem (occurrence.replace_mem hX hZ)
    rwa [occurrence.frame_replace hX hZ] at member
  · intro n hn
    exact occurrence.replace_slot X Z hn

/-- Expanded positivity makes the container operator monotone at the relevant variable parameter instances. -/
theorem parameterMonotone {cval : Name → (Name → Nat) → V} {names : List Name}
    (model : BlockModelAtValuation cval names d) (hs : Sat V (d.params ψ).reverse ρp) :
    ContainerParameterMonotone occurrence := by
  intro X Y hX hY hXY Z hZ
  have hZY : InTupleSpace (occurrence.container.w occurrence.levels) occurrence.container.N
      (occurrence.container.idx occurrence.levels (occurrence.frame Y)) Z := by
    intro m hm
    rw [occurrence.indexSets Y hY m hm, ← occurrence.indexSets X hX m hm]
    exact hZ m hm
  have comparison := (model.accessible hs).mono
    (occurrence.replace X Z) (occurrence.replace Y Z)
    (occurrence.replace_mem hX hZ) (occurrence.replace_mem hY hZY)
    (occurrence.replace_same_mono hXY Z)
  intro m hm
  have component := comparison (occurrence.slot m) (occurrence.slotBound m hm)
  rw [occurrence.operator_replace hX hZ hm, occurrence.operator_replace hY hZY hm] at component
  rw [occurrence.indexSets X hX m hm]
  exact component

/-- The existing container's carriers are monotone along the expanded block's parameter instances, including Prop. -/
theorem carrierMonotone {cval : Name → (Name → Nat) → V} {names : List Name}
    (model : BlockModelAtValuation cval names d) (hs : Sat V (d.params ψ).reverse ρp)
    {X Y : Nat → V} (hX : InTupleSpace (d.w ψ) d.N (d.idx ψ ρp) X)
    (hY : InTupleSpace (d.w ψ) d.N (d.idx ψ ρp) Y) (hXY : TupleLe d.N (d.idx ψ ρp) X Y) :
    TupleLe occurrence.container.N (occurrence.container.idx occurrence.levels (occurrence.frame X))
      (lfpTuple (occurrence.container.w occurrence.levels) occurrence.container.N
        (occurrence.container.idx occurrence.levels (occurrence.frame X))
        (occurrence.container.Φ occurrence.levels (occurrence.frame X)))
      (lfpTuple (occurrence.container.w occurrence.levels) occurrence.container.N
        (occurrence.container.idx occurrence.levels (occurrence.frame Y))
        (occurrence.container.Φ occurrence.levels (occurrence.frame Y))) :=
  occurrence.model.carrier_parameter_mono (occurrence.frameFits X hX) (occurrence.frameFits Y hY)
    (fun m hm => (occurrence.indexSets X hX m hm).trans (occurrence.indexSets Y hY m hm).symm)
    (occurrence.parameterMonotone model hs X Y hX hY hXY)

/-- The expanded least tuple restricted to a container group is its own least tuple at the diagonal instance. -/
theorem diagonal {cval : Name → (Name → Nat) → V} {names : List Name}
    (model : BlockModelAtValuation cval names d) (hs : Sat V (d.params ψ).reverse ρp) :
    let L := lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp)
    ∀ c, c < occurrence.container.N →
      L (occurrence.slot c) = lfpTuple (occurrence.container.w occurrence.levels) occurrence.container.N
        (occurrence.container.idx occurrence.levels (occurrence.frame L))
        (occurrence.container.Φ occurrence.levels (occurrence.frame L)) c := by
  let L := lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp)
  let C := lfpTuple (occurrence.container.w occurrence.levels) occurrence.container.N
    (occurrence.container.idx occurrence.levels (occurrence.frame L))
    (occurrence.container.Φ occurrence.levels (occurrence.frame L))
  change ∀ c, c < occurrence.container.N → L (occurrence.slot c) = C c
  have hL : InTupleSpace (d.w ψ) d.N (d.idx ψ ρp) L := lfpTuple_mem _ _ _ _
  have hC : InTupleSpace (occurrence.container.w occurrence.levels) occurrence.container.N
      (occurrence.container.idx occurrence.levels (occurrence.frame L)) C := lfpTuple_mem _ _ _ _
  have closedL := model.carrier_closed hs
  have closedC := occurrence.model.carrier_closed (occurrence.frameFits L hL)
  have restrictedClosed : IsClosedTuple (occurrence.container.w occurrence.levels) occurrence.container.N
      (occurrence.container.idx occurrence.levels (occurrence.frame L))
      (occurrence.container.Φ occurrence.levels (occurrence.frame L)) (fun m => L (occurrence.slot m)) := by
    refine ⟨occurrence.restrict_mem hL, fun m hm => ?_⟩
    rw [← occurrence.auxiliaryOperator L hL m hm]
    rw [show d.Φ ψ ρp L (occurrence.slot m) = L (occurrence.slot m) from
      model.carrier_fixed hs (occurrence.slotBound m hm)]
    exact FamLe.refl _ _
  have below : TupleLe occurrence.container.N
      (occurrence.container.idx occurrence.levels (occurrence.frame L)) C
      (fun m => L (occurrence.slot m)) := lfpTuple_le restrictedClosed
  have replacedMem := occurrence.replace_mem hL hC
  have replacedLe := occurrence.replace_le hL below
  have replacedClosed : IsClosedTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp)
      (occurrence.replace L C) := by
    classical
    refine ⟨replacedMem, fun c hc => ?_⟩
    by_cases selected : ∃ m, m < occurrence.container.N ∧ c = occurrence.slot m
    · obtain ⟨m, hm, rfl⟩ := selected
      rw [occurrence.operator_replace hL hC hm, occurrence.replace_slot L C hm,
        ← occurrence.indexSets L hL m hm]
      exact closedC.2 m hm
    · rw [occurrence.replace_outside L C (by intro m hm same; exact selected ⟨m, hm, same⟩)]
      exact FamLe.trans ((model.accessible hs).mono _ _ replacedMem hL replacedLe c hc) (closedL.2 c hc)
  have least := lfpTuple_le replacedClosed
  intro c hc
  apply famSpace_ext (occurrence.restrict_mem hL c hc) (hC c hc)
  intro i hi
  apply Subset.antisymm
  · have component := least (occurrence.slot c) (occurrence.slotBound c hc)
    rw [occurrence.replace_slot L C hc, ← occurrence.indexSets L hL c hc] at component
    exact component i hi
  · exact below c hc i hi

/-- Matching constructor numbers and result universes identify the canonical container and expanded injections. -/
theorem injection_eq (containerEncoding : CanonicalBlockInjections occurrence.container)
    (expandedEncoding : CanonicalBlockInjections d) (c j : Nat) (fs : List V) :
    occurrence.container.inj occurrence.levels c j fs = d.inj ψ (occurrence.slot c) j fs := by
  rw [containerEncoding, expandedEncoding, occurrence.levelEq]

/-- A fitting existing constructor at the nested parameter instance is the corresponding expanded injection. -/
theorem constructorIdentification (containerEncoding : CanonicalBlockInjections occurrence.container)
    (expandedEncoding : CanonicalBlockInjections d) {c : Nat} (hc : c < occurrence.container.N)
    {j : Nat} {ctor : ConstantVal × Nat} (found : (occurrence.container.ctorsM c)[j]? = some ctor)
    {ρ : Nat → V} {params fs : List V}
    (parametersFit : SpineFit ρ (occurrence.container.params occurrence.levels) params)
    (fieldsFit : SpineFit (consList params ρ) ((occurrence.container.Fss c occurrence.levels).getD j []) fs) :
    (params ++ fs).foldl app (occurrence.values ctor.1.name occurrence.levels) =
      d.inj ψ (occurrence.slot c) j fs :=
  (occurrence.model.ctor c hc j ctor found occurrence.levels ρ params fs parametersFit fieldsFit).trans
    (occurrence.injection_eq containerEncoding expandedEncoding c j fs)

/-- Package readings identify existing constructor leaves without adding an injection equation to the fixed-point premises. -/
theorem constructorIdentification_of_reading {expanded : BlockReading}
    (occurrence : AuxiliaryContainerInstance (expanded.data (V := V)) ψ ρp)
    (container : BlockReading) (dataEq : occurrence.container = container.data (V := V))
    {c : Nat} (hc : c < occurrence.container.N)
    {j : Nat} {ctor : ConstantVal × Nat} (found : (occurrence.container.ctorsM c)[j]? = some ctor)
    {ρ : Nat → V} {params fs : List V}
    (parametersFit : SpineFit ρ (occurrence.container.params occurrence.levels) params)
    (fieldsFit : SpineFit (consList params ρ) ((occurrence.container.Fss c occurrence.levels).getD j []) fs) :
    (params ++ fs).foldl app (occurrence.values ctor.1.name occurrence.levels) =
      (expanded.data (V := V)).inj ψ (occurrence.slot c) j fs := by
  apply occurrence.constructorIdentification _ expanded.canonicalInjections hc found parametersFit fieldsFit
  rw [dataEq]
  exact container.canonicalInjections

/-- Carrier realization and constructor identification hold together for the same embedded container group. -/
theorem realizationAndConstructors {cval : Name → (Name → Nat) → V} {names : List Name}
    (model : BlockModelAtValuation cval names d) (hs : Sat V (d.params ψ).reverse ρp)
    (containerEncoding : CanonicalBlockInjections occurrence.container)
    (expandedEncoding : CanonicalBlockInjections d) :
    (let L := lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp)
      ∀ c, c < occurrence.container.N →
        L (occurrence.slot c) = lfpTuple (occurrence.container.w occurrence.levels) occurrence.container.N
          (occurrence.container.idx occurrence.levels (occurrence.frame L))
          (occurrence.container.Φ occurrence.levels (occurrence.frame L)) c) ∧
    (∀ c, c < occurrence.container.N → ∀ j ctor,
      (occurrence.container.ctorsM c)[j]? = some ctor →
      ∀ (ρ : Nat → V) (params fs : List V),
      SpineFit ρ (occurrence.container.params occurrence.levels) params →
      SpineFit (consList params ρ) ((occurrence.container.Fss c occurrence.levels).getD j []) fs →
      (params ++ fs).foldl app (occurrence.values ctor.1.name occurrence.levels) =
        d.inj ψ (occurrence.slot c) j fs) :=
  ⟨occurrence.diagonal model hs,
    fun _ hc _ _ found _ _ _ hp hf =>
      occurrence.constructorIdentification containerEncoding expandedEncoding hc found hp hf⟩

/-- The auxiliary realization interface follows from the expanded and existing block laws and operator identification. -/
theorem realizationStatement {cval : Name → (Name → Nat) → V} {names : List Name}
    (model : BlockModelAtValuation cval names d) : AuxiliaryRealizationStatement model occurrence := by
  intro hs _
  exact occurrence.diagonal model hs

end AuxiliaryContainerInstance

end Kernel.Proof.ModelConstruction
