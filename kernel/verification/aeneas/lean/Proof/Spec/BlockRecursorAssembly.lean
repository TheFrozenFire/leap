import Proof.Spec.BlockRecursorFamily

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction
open Model Semantics ConLeche.Term

universe v
variable {V : Type v} [SetTheory V]

namespace BlockRecursorTower

variable {r : BlockReading} {pre : (Name → Nat) → List Term} {minor : Nat → Nat → Nat}
  (T : BlockRecursorTower r pre minor)

/-- The prefix motive applied to the indices and major of a tagged carrier value. -/
noncomputable def bound (_T : BlockRecursorTower r pre minor) (ψ : Name → Nat) (xs : List V) (u : V) : V :=
  Tower.natFibre (fun c =>
    (((List.range (r.indices c ψ).length).map (fun i => Tower.projS i (sfst (ssnd u)))) ++
      [ssnd (ssnd u)]).foldl app (xs.getD (r.nP + c) pt)) (sfst u)

/-- At a tagged major the bound reads its member's motive and projected index tuple. -/
theorem bound_tagged (ψ : Name → Nat) (xs : List V) (c : Nat) (t x : V) :
    T.bound ψ xs (tagged c t x) =
      (((List.range (r.indices c ψ).length).map (fun i => Tower.projS i t)) ++ [x]).foldl app
        (xs.getD (r.nP + c) pt) := by
  simp only [bound, tagged, sfst_kpair, ssnd_kpair, Tower.natFibre_vnat]

/-- On fitting indices the bound applies the motive to the original index spine and major. -/
theorem bound_tup (shape : r.Shape)
    {cval : Name → (Name → Nat) → V} (model : BlockModelAtValuation cval r.names (r.data (V := V)))
    {ψ : Name → Nat} {ρp : Nat → V} (hs : Sat V ((r.data (V := V)).params ψ).reverse ρp)
    {c : Nat} (hc : c < r.names.length) {is : List V} (hi : SpineFit ρp (r.indices c ψ) is)
    (xs : List V) (x : V) :
    T.bound ψ xs (tagged c ((r.data (V := V)).tup ψ c is) x) =
      (is ++ [x]).foldl app (xs.getD (r.nP + c) pt) := by
  have hI := model.idxOk ψ ρp hs c hc
  rw [BlockReading.data_IdsM shape] at hI
  rw [T.bound_tagged]
  congr 2
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, hi.length_eq]
  · intro i hleft hright
    simp only [List.getElem_map, List.getElem_range, BlockData.tup]
    rw [projS_tupW hI hi (by simpa using hleft), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hright, Option.getD_some]

/-- Each induction hypothesis is the lambda tower looking up its tagged recursive call in the graph. -/
noncomputable def ihGraph (ψ : Name → Nat) (ρ : Nat → V) (xs : List V)
    (e : Nat × Nat × List V) (g : V) : List V :=
  (T.recursive e.1 e.2.1 ψ).map fun rf =>
    lamTowerA (r.callFrame ψ (consList (xs.take r.nP) ρ) e.2.2 rf) [] rf.args fun args σ =>
      app g (tagged rf.target (tupW (r.indexSort rf.target ψ) (rf.indices.map (interp V σ)))
        (args.foldl app (e.2.2.getD rf.pos pt)))

/-- The rule step applies the prefix minor to its fields and graph induction hypotheses. -/
noncomputable def step (ψ : Name → Nat) (ρ : Nat → V) (xs : List V)
    (e : Nat × Nat × List V) (g : V) : V :=
  (e.2.2 ++ T.ihGraph ψ ρ xs e g).foldl app
    (xs.getD (r.nP + r.names.length + minor e.1 e.2.1) pt)

/-- The canonical graph step is the minor residue. -/
theorem stepRule (ψ : Name → Nat) (ρ : Nat → V) (xs : List V)
    (e : Nat × Nat × List V) (g : V) :
    T.step ψ ρ xs e g = (e.2.2 ++ T.ihGraph ψ ρ xs e g).foldl app
      (xs.getD (r.nP + r.names.length + minor e.1 e.2.1) pt) := rfl

end BlockRecursorTower

/-- SEM3's typing and large-elimination inputs for the canonical motive and minor residue. -/
structure BlockRecursorGraphGrading {r : BlockReading} {pre : (Name → Nat) → List Term}
    {minor : Nat → Nat → Nat} (T : BlockRecursorTower r pre minor) (ψ : Name → Nat) (ρ : Nat → V) : Prop where
  /-- The prefix motive lies in the eliminating universe at every carrier major. -/
  boundTyped : ∀ xs : List V, SpineFit ρ (pre ψ) xs →
    Sat V ((r.data (V := V)).params ψ).reverse (consList (xs.take r.nP) ρ) → ∀ u,
    u ∈ˢ unionSet (r.data (V := V)).N ((r.data (V := V)).idx ψ (consList (xs.take r.nP) ρ))
      (lfpTuple ((r.data (V := V)).w ψ) (r.data (V := V)).N
        ((r.data (V := V)).idx ψ (consList (xs.take r.nP) ρ))
        ((r.data (V := V)).Φ ψ (consList (xs.take r.nP) ρ))) →
    T.bound ψ xs u ∈ˢ (univ (T.level ψ) : V)
  /-- The minor residue inhabits its motive when the recursive calls carry graph values. -/
  stepTyped : ∀ xs : List V, SpineFit ρ (pre ψ) xs →
    Sat V ((r.data (V := V)).params ψ).reverse (consList (xs.take r.nP) ρ) → ∀ u,
    u ∈ˢ unionSet (r.data (V := V)).N ((r.data (V := V)).idx ψ (consList (xs.take r.nP) ρ))
      (lfpTuple ((r.data (V := V)).w ψ) (r.data (V := V)).N
        ((r.data (V := V)).idx ψ (consList (xs.take r.nP) ρ))
        ((r.data (V := V)).Φ ψ (consList (xs.take r.nP) ρ))) →
    ∀ e, BlockRecursorDec (r.data (V := V)) ψ (consList (xs.take r.nP) ρ) u e → ∀ g,
    g ∈ˢ piSet (r.recPred ψ (consList (xs.take r.nP) ρ) e) (fun z => app (gGraph (T.level ψ)
      (unionSet (r.data (V := V)).N ((r.data (V := V)).idx ψ (consList (xs.take r.nP) ρ))
        (lfpTuple ((r.data (V := V)).w ψ) (r.data (V := V)).N
          ((r.data (V := V)).idx ψ (consList (xs.take r.nP) ρ))
          ((r.data (V := V)).Φ ψ (consList (xs.take r.nP) ρ))))
      (BlockRecursorDec (r.data (V := V)) ψ (consList (xs.take r.nP) ρ))
      (r.recPred ψ (consList (xs.take r.nP) ρ)) (T.bound ψ xs) (T.step ψ ρ xs)) z) →
    T.step ψ ρ xs e g ∈ˢ T.bound ψ xs u
  /-- Large elimination from a proof block fixes its constructor and fields at each index. -/
  fieldsFixed : ∀ xs : List V,
    FieldsFixed (r.data (V := V)) ψ (consList (xs.take r.nP) ρ) (T.level ψ)

namespace BlockRecursorGraphGrading

variable {r : BlockReading} {pre : (Name → Nat) → List Term} {minor : Nat → Nat → Nat}
  {T : BlockRecursorTower r pre minor} {ψ : Name → Nat} {ρ : Nat → V}
  (grading : BlockRecursorGraphGrading T ψ ρ)

/-- The canonical graph uses generated-call support and SEM3's three semantic certificates. -/
noncomputable def graph (shape : r.Shape) (positive : r.PositiveShape)
    (holeGraded : r.HoleFieldsGraded (V := V)) (xs : List V) :
    BlockRecursorGraph (r.data (V := V)) ψ (consList (xs.take r.nP) ρ) (T.level ψ)
      (r.recPred ψ (consList (xs.take r.nP) ρ)) (SpineFit ρ (pre ψ) xs) where
  bound := T.bound ψ xs
  step := T.step ψ ρ xs
  supported := by
    intro hs X hX c hc t ht j fs hfit u hu
    rw [BlockReading.data_params shape] at hs
    exact r.recursiveCall_supported shape positive holeGraded hs X hX c hc t ht j fs hfit u (mem_sep.mp hu).2
  boundTyped := grading.boundTyped xs
  stepTyped := grading.stepTyped xs
  fieldsFixed := grading.fieldsFixed xs

/-- MCB's recursor-type decomposition and conclusion reading assemble the canonical graph family. -/
noncomputable def family (shape : r.Shape) (positive : r.PositiveShape)
    (holeGraded : r.HoleFieldsGraded (V := V))
    (split : ∀ c, c < r.names.length → ∀ ys, SpineFit ρ (T.domains c ψ) ys →
      (prefOf (pre ψ).length ys).length = (pre ψ).length ∧
      ys = prefOf (pre ψ).length ys ++ (idxOf (pre ψ).length ys ++ [majOf ys]) ∧
      (Sat V ((r.data (V := V)).params ψ).reverse (consList ((prefOf (pre ψ).length ys).take r.nP) ρ) ∧
        SpineFit ρ (pre ψ) (prefOf (pre ψ).length ys)) ∧
      (r.data (V := V)).tup ψ c (idxOf (pre ψ).length ys)
        ∈ˢ (r.data (V := V)).idx ψ (consList ((prefOf (pre ψ).length ys).take r.nP) ρ) c ∧
      majOf ys ∈ˢ app (lfpTuple ((r.data (V := V)).w ψ) (r.data (V := V)).N
        ((r.data (V := V)).idx ψ (consList ((prefOf (pre ψ).length ys).take r.nP) ρ))
        ((r.data (V := V)).Φ ψ (consList ((prefOf (pre ψ).length ys).take r.nP) ρ)) c)
        ((r.data (V := V)).tup ψ c (idxOf (pre ψ).length ys)))
    (conclusion : ∀ c, c < r.names.length → ∀ ys, SpineFit ρ (T.domains c ψ) ys →
      T.bound ψ (prefOf (pre ψ).length ys)
        (tagged c ((r.data (V := V)).tup ψ c (idxOf (pre ψ).length ys)) (majOf ys))
        = interp V (consList ys ρ) (T.conclusion c ψ)) : BlockRecursorFamily T ψ ρ where
  graph := grading.graph shape positive holeGraded
  split := split
  conclusion := conclusion
  ihGraph := T.ihGraph ψ ρ
  stepRule := T.stepRule ψ ρ

end BlockRecursorGraphGrading

end Kernel.Proof.ModelConstruction
