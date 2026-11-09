import Proof.Spec.BlockRecursorModel
import Proof.Spec.RecursorIota

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction
open Model Semantics ConLeche.Term

universe v
variable {V : Type v} [SetTheory V]

/-- Recursive-field lists of one constructor agree because they have the same members in strict field order. -/
theorem BlockReading.RecursiveFieldsOf.unique {r : BlockReading} {ψ : Name → Nat} {c j : Nat}
    {xs ys : List RecursiveField} (hx : r.RecursiveFieldsOf ψ c j xs)
    (hy : r.RecursiveFieldsOf ψ c j ys) : xs = ys := by
  have hnx : xs.Nodup := hx.1.imp fun hab heq => by cases heq; exact Nat.lt_irrefl _ hab
  have hny : ys.Nodup := hy.1.imp fun hab heq => by cases heq; exact Nat.lt_irrefl _ hab
  exact List.Perm.eq_of_pairwise (fun a b _ _ hab hba => by omega) hx.1 hy.1
    ((List.perm_ext_iff_of_nodup hnx hny).mpr fun a => (hx.2 a).trans (hy.2 a).symm)

/-- The minor applied to the field and induction-hypothesis variables, under prefix, fields and hypotheses. -/
def recursorResidue (nP nF nI minorPos : Nat) : Term :=
  Term.mkAppN (.bvar (nI + nF + nP - 1 - minorPos))
    (prefVarsAV nF nI ++ prefVarsAV nI 0)

/-- The residue denotes the selected minor applied to the fields and hypothesis values. -/
theorem interp_recursorResidue {ρ : Nat → V} {xs fs hs : List V} {nP nF nI minorPos : Nat}
    (hp : xs.length = nP) (hf : fs.length = nF) (hi : hs.length = nI) (hm : minorPos < nP) :
    interp V (consList hs (consList (xs ++ fs) ρ)) (recursorResidue nP nF nI minorPos)
      = (fs ++ hs).foldl app (xs.getD minorPos pt) := by
  have hhead : interp V (consList hs (consList (xs ++ fs) ρ))
      (.bvar (nI + nF + nP - 1 - minorPos)) = xs.getD minorPos pt := by
    show consList hs (consList (xs ++ fs) ρ) (nI + nF + nP - 1 - minorPos) = _
    rw [← consList_append]
    have hlen : (xs ++ fs ++ hs).length = nI + nF + nP := by simp [hp, hf, hi]; omega
    rw [consList_getD_of_lt _ _ _ (by omega), hlen,
      show nI + nF + nP - 1 - (nI + nF + nP - 1 - minorPos) = minorPos by omega,
      List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp only [List.length_append]; omega),
      List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
  have hfs : (prefVarsAV nF nI).map (interp V (consList hs (consList (xs ++ fs) ρ))) = fs := by
    rw [consList_append]
    simpa [hf, hi, consList_append] using (interp_prefVarsAV (V := V) (xs := fs) (bs := hs)
      (ρ := consList xs ρ) hf)
  have hhs : (prefVarsAV nI 0).map (interp V (consList hs (consList (xs ++ fs) ρ))) = hs := by
    simpa using (interp_prefVarsAV (V := V) (xs := hs) (bs := [])
      (ρ := consList (xs ++ fs) ρ) hi)
  rw [recursorResidue, interp_mkAppN, foldl_app_map, hhead, List.map_append, hfs, hhs]

/-- The term data below the common prefix read by the generated-package matching. -/
structure BlockRecursorTower (r : BlockReading) (pre : (Name → Nat) → List Term)
    (minor : Nat → Nat → Nat) where
  /-- The universe containing the recursor types. -/
  level : (Name → Nat) → Nat
  /-- Each recursor's index and major domains below the common prefix. -/
  suffix : Nat → (Name → Nat) → List Term
  /-- Each recursor's motive applied to its indices and major. -/
  conclusion : Nat → (Name → Nat) → Term
  /-- Constructor field domains below the prefix and the recursor tuple. -/
  fields : Nat → Nat → (Name → Nat) → List Term
  /-- Constructor result indices below the prefix, fields and recursor tuple. -/
  indices : Nat → Nat → (Name → Nat) → List Term
  /-- The constructor application below the prefix, fields and recursor tuple. -/
  constructor : Nat → Nat → (Name → Nat) → Term
  /-- The recursive fields in their stored field order. -/
  recursive : Nat → Nat → (Name → Nat) → List RecursiveField
  /-- The recursive-field list reads exactly the constructor's positive hole fields. -/
  recursiveFields : ∀ c, c < r.names.length → ∀ j, j < (r.ctors c).length → ∀ ψ,
    r.RecursiveFieldsOf ψ c j (recursive c j ψ)
  /-- The curried recursive-call terms below the prefix, fields and recursor tuple. -/
  hypotheses : Nat → Nat → (Name → Nat) → List Term
  /-- Every selected minor is a position of the shared prefix. -/
  minorBound : ∀ c, c < r.names.length → ∀ j, j < (r.ctors c).length → ∀ ψ,
    r.nP + r.names.length + minor c j < (pre ψ).length
  /-- The rule's field telescope has the stored constructor's field count. -/
  fieldsLength : ∀ c j ψ, (fields c j ψ).length = (r.fields c j ψ).length
  /-- Each recursive field contributes exactly one induction-hypothesis term. -/
  hypothesesLength : ∀ c j ψ, (hypotheses c j ψ).length = (recursive c j ψ).length

namespace BlockRecursorTower

variable {r : BlockReading} {pre : (Name → Nat) → List Term} {minor : Nat → Nat → Nat}
  (T : BlockRecursorTower r pre minor)

/-- The complete recursor telescope uses the package's common prefix. -/
def domains (c : Nat) (ψ : Name → Nat) : List Term := pre ψ ++ T.suffix c ψ

/-- The recursor type is the Π over its package prefix, indices and major. -/
def recType (c : Nat) (ψ : Name → Nat) : Term := mkPisAV (T.domains c ψ) (T.conclusion c ψ)

/-- The prefix domains lifted under the common tuple of recursor leaves. -/
def rulePrefix (_T : BlockRecursorTower r pre minor) (ψ : Name → Nat) : List Term :=
  (pre ψ).mapIdx fun i D => D.liftN r.names.length i

theorem rulePrefix_length (ψ : Name → Nat) : (T.rulePrefix ψ).length = (pre ψ).length := by
  simp [rulePrefix]

/-- The constructor's minor applied to its fields and induction hypotheses. -/
def residue (c j : Nat) (ψ : Name → Nat) : Term :=
  recursorResidue (pre ψ).length (T.fields c j ψ).length (T.hypotheses c j ψ).length
    (r.nP + r.names.length + minor c j)

/-- The equations pinning all members' recursor leaves. -/
def equations (ψ : Name → Nat) : List Term :=
  iotaEqsAV r.names.length (fun c => (r.ctors c).length) (fun _ => T.rulePrefix ψ)
    (fun c j => T.fields c j ψ) (fun c j => T.indices c j ψ) (fun c j => T.constructor c j ψ)
    (fun c j => T.hypotheses c j ψ) (fun c j => T.residue c j ψ)

/-- A member's recursor leaf is the corresponding projection of the tuple satisfying every ι equation. -/
def leaf (c : Nat) (ψ : Name → Nat) : Term :=
  blockRecAV (T.level ψ) r.names.length (fun c => T.recType c ψ) (T.equations ψ) c

end BlockRecursorTower

/-- The carrier majors selected by the generated recursive-call relation. -/
noncomputable def BlockReading.recPred (r : BlockReading) (ψ : Name → Nat) (ρp : Nat → V)
    (e : Nat × Nat × List V) : V :=
  sep (unionSet (r.data (V := V)).N ((r.data (V := V)).idx ψ ρp)
    (lfpTuple ((r.data (V := V)).w ψ) (r.data (V := V)).N ((r.data (V := V)).idx ψ ρp)
      ((r.data (V := V)).Φ ψ ρp))) (r.RecursiveCall ψ ρp e)

/-- The recursive-field hypothesis at a tuple of semantic recursor values. -/
noncomputable def BlockReading.ihAt (r : BlockReading) (ψ : Name → Nat) (ρ : Nat → V)
    (a : Nat → V) (xs fs : List V) (rf : RecursiveField) : V :=
  lamTowerA (r.callFrame ψ (consList (xs.take r.nP) ρ) fs rf) [] rf.args
    fun args σ => (xs ++ rf.indices.map (interp V σ) ++ [args.foldl app (fs.getD rf.pos pt)]).foldl app
      (a rf.target)

/-- The graph-family inputs read from the same prefix and constructor telescopes. -/
structure BlockRecursorFamily {r : BlockReading} {pre : (Name → Nat) → List Term}
    {minor : Nat → Nat → Nat} (T : BlockRecursorTower r pre minor) (ψ : Name → Nat) (ρ : Nat → V) where
  /-- The graph's motive, rule step, call support, typing and large-elimination field certificate. -/
  graph : ∀ xs : List V, BlockRecursorGraph (r.data (V := V)) ψ (consList (xs.take r.nP) ρ) (T.level ψ)
    (r.recPred ψ (consList (xs.take r.nP) ρ)) (SpineFit ρ (pre ψ) xs)
  /-- A fitting recursor spine splits into its common prefix, indices and carrier major. -/
  split : ∀ c, c < r.names.length → ∀ ys, SpineFit ρ (T.domains c ψ) ys →
    (prefOf (pre ψ).length ys).length = (pre ψ).length ∧
    ys = prefOf (pre ψ).length ys ++ (idxOf (pre ψ).length ys ++ [majOf ys]) ∧
    (Sat V ((r.data (V := V)).params ψ).reverse (consList ((prefOf (pre ψ).length ys).take r.nP) ρ) ∧
      SpineFit ρ (pre ψ) (prefOf (pre ψ).length ys)) ∧
    (r.data (V := V)).tup ψ c (idxOf (pre ψ).length ys)
      ∈ˢ (r.data (V := V)).idx ψ (consList ((prefOf (pre ψ).length ys).take r.nP) ρ) c ∧
    majOf ys ∈ˢ app (lfpTuple ((r.data (V := V)).w ψ) (r.data (V := V)).N
      ((r.data (V := V)).idx ψ (consList ((prefOf (pre ψ).length ys).take r.nP) ρ))
      ((r.data (V := V)).Φ ψ (consList ((prefOf (pre ψ).length ys).take r.nP) ρ)) c)
      ((r.data (V := V)).tup ψ c (idxOf (pre ψ).length ys))
  /-- The graph's bound is the recursor's motive on every fitting spine. -/
  conclusion : ∀ c, c < r.names.length → ∀ ys, SpineFit ρ (T.domains c ψ) ys →
    (graph (prefOf (pre ψ).length ys)).bound
      (tagged c ((r.data (V := V)).tup ψ c (idxOf (pre ψ).length ys)) (majOf ys))
      = interp V (consList ys ρ) (T.conclusion c ψ)
  /-- The hypothesis values extracted from a graph of predecessor values. -/
  ihGraph : List V → (Nat × Nat × List V) → V → List V
  /-- The graph step applies the selected minor to its fields and the graph's hypothesis values. -/
  stepRule : ∀ xs e g, (graph xs).step e g = (e.2.2 ++ ihGraph xs e g).foldl app
    (xs.getD (r.nP + r.names.length + minor e.1 e.2.1) pt)

namespace BlockRecursorFamily

variable {r : BlockReading} {pre : (Name → Nat) → List Term} {minor : Nat → Nat → Nat}
  {T : BlockRecursorTower r pre minor} {ψ : Name → Nat} {ρ : Nat → V}
  {cval : Name → (Name → Nat) → V}
  (model : BlockModelAtValuation cval r.names (r.data (V := V))) (F : BlockRecursorFamily T ψ ρ)

/-- The class index sets are empty outside the parameter and shared-prefix telescopes. -/
noncomputable def indexSets (_F : BlockRecursorFamily T ψ ρ) (xs : List V) (c : Nat) : V :=
  open Classical in
  if Sat V ((r.data (V := V)).params ψ).reverse (consList (xs.take r.nP) ρ) ∧ SpineFit ρ (pre ψ) xs
    then (r.data (V := V)).idx ψ (consList (xs.take r.nP) ρ) c else empty

/-- The ordinary least-fixed-point carrier at a prefix's parameters. -/
noncomputable def carriers (_F : BlockRecursorFamily T ψ ρ) (xs : List V) (c : Nat) : V :=
  lfpTuple ((r.data (V := V)).w ψ) (r.data (V := V)).N
    ((r.data (V := V)).idx ψ (consList (xs.take r.nP) ρ))
    ((r.data (V := V)).Φ ψ (consList (xs.take r.nP) ρ)) c

/-- An inhabited class index set supplies both the parameter and the full-prefix fits. -/
theorem indexSets_fits {xs : List V} {u : V}
    (hu : u ∈ˢ unionSet r.names.length (F.indexSets xs) (F.carriers xs)) :
    Sat V ((r.data (V := V)).params ψ).reverse (consList (xs.take r.nP) ρ) ∧ SpineFit ρ (pre ψ) xs := by
  classical
  obtain ⟨c, hc, t, ht, x, hx, he⟩ := mem_unionSet.mp hu
  by_contra hn
  simp only [indexSets, ite_eq_right hn] at ht
  exact not_mem_empty t ht

/-- Fitting prefixes use the block's own index sets. -/
theorem indexSets_of_fits {xs : List V}
    (hs : Sat V ((r.data (V := V)).params ψ).reverse (consList (xs.take r.nP) ρ) ∧ SpineFit ρ (pre ψ) xs) :
    F.indexSets xs = (r.data (V := V)).idx ψ (consList (xs.take r.nP) ρ) := by
  classical
  funext c
  simp only [indexSets, ite_eq_left hs]

/-- The graph kit for each prefix, with induction derived on its inhabited carrier. -/
noncomputable def kitAt (model : BlockModelAtValuation cval r.names (r.data (V := V))) (xs : List V) :
    GraphRecKit (T.level ψ) (unionSet r.names.length (F.indexSets xs) (F.carriers xs)) (Nat × Nat × List V) where
  Dec := BlockRecursorDec (r.data (V := V)) ψ (consList (xs.take r.nP) ρ)
  pred := r.recPred ψ (consList (xs.take r.nP) ρ)
  B := (F.graph xs).bound
  st := (F.graph xs).step
  hpred := by
    intro u hu
    have hs := F.indexSets_fits hu
    rw [F.indexSets_of_fits hs] at hu ⊢
    exact ((F.graph xs).kit model hs.1 hs.2).hpred u hu
  hB := by
    intro u hu
    have hs := F.indexSets_fits hu
    rw [F.indexSets_of_fits hs] at hu
    exact (F.graph xs).boundTyped hs.2 hs.1 u hu
  hst := by
    intro u hu e he g hg
    have hs := F.indexSets_fits hu
    rw [F.indexSets_of_fits hs] at hu hg
    exact (F.graph xs).stepTyped hs.2 hs.1 u hu e he g hg
  huniq := by
    intro u hu
    have hs := F.indexSets_fits hu
    rw [F.indexSets_of_fits hs] at hu
    exact ((F.graph xs).kit model hs.1 hs.2).huniq u hu
  ind := by
    intro P step u hu
    have hs := F.indexSets_fits hu
    rw [F.indexSets_of_fits hs] at hu step
    exact ((F.graph xs).kit model hs.1 hs.2).ind P step u hu

/-- The graph family over the package's recursor telescopes. -/
noncomputable def data (model : BlockModelAtValuation cval r.names (r.data (V := V))) : GraphFamData V (T.level ψ) r.names.length (fun _ => (pre ψ).length)
    (fun c => T.domains c ψ) (fun c => T.conclusion c ψ) ρ (Nat × Nat × List V) where
  Is := F.indexSets
  Cr := F.carriers
  tupOf := (r.data (V := V)).tup ψ
  kit := F.kitAt model
  hsplit := by
    intro c hc ys hsp
    obtain ⟨hlen, hys, hs, hi, hx⟩ := F.split c hc ys hsp
    exact ⟨hlen, hys, by simpa only [indexSets, ite_eq_left hs] using hi, hx⟩
  hconcl := by
    intro c hc ys hsp
    have hs := (F.split c hc ys hsp).2.2.1
    simpa only [kitAt] using F.conclusion c hc ys hsp

end BlockRecursorFamily

/-- The fields at their own result indices are a stored constructor decoding. -/
theorem BlockReading.storedFit_result {r : BlockReading} (shape : r.Shape)
    {cval : Name → (Name → Nat) → V} (model : BlockModelAtValuation cval r.names (r.data (V := V)))
    {ψ : Name → Nat} {ρp : Nat → V} (hs : Sat V ((r.data (V := V)).params ψ).reverse ρp)
    {c j : Nat} (hc : c < r.names.length) (hj : j < (r.ctors c).length)
    {fs : List V} (hf : SpineFit ρp (r.fields c j ψ) fs) :
    (r.data (V := V)).StoredFit ψ ρp
      ((r.data (V := V)).tup ψ c ((r.results c j ψ).map (interp V (consList fs ρp)))) c j fs := by
  have hf' : SpineFit ρp (((r.data (V := V)).Fss c ψ).getD j []) fs := by
    rwa [BlockReading.data_Fss shape hj]
  have hi := model.resIdxFit ψ ρp hs c hc j hj fs hf'
  refine ⟨hj, hf', fun l hl => ?_⟩
  rw [BlockReading.data_Ess hj] at hi ⊢
  rw [BlockData.tup, projS_tupW (model.idxOk ψ ρp hs c hc) hi hl]
  have hlt : l < (r.results c j ψ).length := by
    rw [BlockReading.data_IdsM shape] at hl
    rw [shape.resultsLen c j ψ hj]
    exact hl
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
    Option.map_some, Option.getD_some]


/-- The matching inputs relating the generated rule terms and the graph candidate to the stored constructor fields. -/
structure BlockRecursorMatching {r : BlockReading} {pre : (Name → Nat) → List Term}
    {minor : Nat → Nat → Nat} {T : BlockRecursorTower r pre minor} {ψ : Name → Nat} {ρ : Nat → V}
    {cval : Name → (Name → Nat) → V}
    (model : BlockModelAtValuation cval r.names (r.data (V := V))) (F : BlockRecursorFamily T ψ ρ) : Prop where
  /-- The lifted rule telescope fits exactly the shared prefix and stored constructor fields. -/
  ruleSpines : ∀ a c, c < r.names.length → ∀ j, j < (r.ctors c).length → ∀ xs fs : List V,
    xs.length = (pre ψ).length →
    (SpineFit (chainFrame r.names.length a ρ) (T.rulePrefix ψ ++ T.fields c j ψ) (xs ++ fs) ↔
      SpineFit ρ (pre ψ) xs ∧ SpineFit (consList (xs.take r.nP) ρ) (r.fields c j ψ) fs)
  /-- The lifted result-index terms read the constructor's stored result indices. -/
  indicesRead : ∀ a c, c < r.names.length → ∀ j, j < (r.ctors c).length → ∀ xs fs : List V,
    SpineFit ρ (pre ψ) xs → SpineFit (consList (xs.take r.nP) ρ) (r.fields c j ψ) fs →
    (T.indices c j ψ).map (interp V (consList (xs ++ fs) (chainFrame r.names.length a ρ)))
      = (r.results c j ψ).map (interp V (consList fs (consList (xs.take r.nP) ρ)))
  /-- The lifted constructor term reads the block's constructor injection. -/
  constructorRead : ∀ a c, c < r.names.length → ∀ j, j < (r.ctors c).length → ∀ xs fs : List V,
    SpineFit ρ (pre ψ) xs → SpineFit (consList (xs.take r.nP) ρ) (r.fields c j ψ) fs →
    interp V (consList (xs ++ fs) (chainFrame r.names.length a ρ)) (T.constructor c j ψ)
      = (r.data (V := V)).inj ψ c j fs
  /-- The curried hypothesis terms read the recursive-field calls at an arbitrary recursor tuple. -/
  hypothesesRead : ∀ a c, c < r.names.length → ∀ j, j < (r.ctors c).length → ∀ xs fs : List V,
    SpineFit ρ (pre ψ) xs → SpineFit (consList (xs.take r.nP) ρ) (r.fields c j ψ) fs →
    (T.hypotheses c j ψ).map (interp V (consList (xs ++ fs) (chainFrame r.names.length a ρ)))
      = (T.recursive c j ψ).map (r.ihAt ψ ρ a xs fs)
  /-- A constructor's own prefix, indices and injection fit its recursor type. -/
  ruleFit : ∀ c, c < r.names.length → ∀ j, j < (r.ctors c).length → ∀ xs fs : List V,
    SpineFit ρ (pre ψ) xs → SpineFit (consList (xs.take r.nP) ρ) (r.fields c j ψ) fs →
    SpineFit ρ (T.domains c ψ)
      (xs ++ ((r.results c j ψ).map (interp V (consList fs (consList (xs.take r.nP) ρ))) ++
        [(r.data (V := V)).inj ψ c j fs]))
  /-- The graph's recursive-call values equal the curried hypothesis terms at its candidate. -/
  graphHypotheses : ∀ c, c < r.names.length → ∀ j, j < (r.ctors c).length → ∀ xs fs : List V,
    SpineFit ρ (pre ψ) xs → SpineFit (consList (xs.take r.nP) ρ) (r.fields c j ψ) fs →
    F.ihGraph xs (c, j, fs)
      (graph (fun z => ((F.data model).kit xs).recAt z) (((F.data model).kit xs).pred (c, j, fs)))
      = (T.hypotheses c j ψ).map
          (interp V (consList (xs ++ fs) (chainFrame r.names.length (famCandG (F.data model)) ρ)))

/-- **(SEM3) Grading of the recursor types and ι equations over the block's package reading.** -/
structure BlockRecursorGrading {W : Nbe.World} {b : Kernel.Proof.Inductive.InstalledOrdinaryBlock W}
    {acval : Name → (Name → Nat) → Term} {env : Env} {r : BlockReading}
    (_reading : BlockReadsPackage b acval env r) {pre : (Name → Nat) → List Term} {minor : Nat → Nat → Nat}
    (T : BlockRecursorTower r pre minor) : Prop where
  /-- Every recursor type is graded and belongs to the tuple's universe. -/
  types : ∀ (ψ : Name → Nat) (ρ : Nat → V) c, c < r.names.length →
    interp V ρ (T.recType c ψ) ∈ˢ (univ (T.level ψ) : V) ∧ WellDenoted V ρ (T.recType c ψ)
  /-- Every ι equation is graded at every tuple inhabiting the recursor types. -/
  equations : ∀ (ψ : Name → Nat) (ρ : Nat → V) (rs : List V), rs.length = r.names.length →
    (∀ c, c < r.names.length → rs.getD c pt ∈ˢ interp V ρ (T.recType c ψ)) →
    ∀ e ∈ T.equations ψ, WellDenoted V (consList rs ρ) e

namespace BlockRecursorMatching

variable {r : BlockReading} {pre : (Name → Nat) → List Term} {minor : Nat → Nat → Nat}
  {T : BlockRecursorTower r pre minor} {ψ : Name → Nat} {ρ : Nat → V}
  {cval : Name → (Name → Nat) → V}
  {model : BlockModelAtValuation cval r.names (r.data (V := V))} {F : BlockRecursorFamily T ψ ρ}
  (M : BlockRecursorMatching model F)

include M

/-- A rule's fields decode its own major; no choice of a carrier decomposition is used. -/
theorem decoding (shape : r.Shape) {c j : Nat} (hc : c < r.names.length) (hj : j < (r.ctors c).length)
    {xs fs : List V} (hp : SpineFit ρ (pre ψ) xs)
    (hf : SpineFit (consList (xs.take r.nP) ρ) (r.fields c j ψ) fs) :
    ((F.data model).kit xs).Dec
      (tagged c ((r.data (V := V)).tup ψ c
        ((r.results c j ψ).map (interp V (consList fs (consList (xs.take r.nP) ρ)))))
        ((r.data (V := V)).inj ψ c j fs)) (c, j, fs) := by
  have hfit := M.ruleFit c hc j hj xs fs hp hf
  have hsplit := F.split c hc _ hfit
  have hlen := hp.length_eq
  simp only [prefOf_split hlen, idxOf_split hlen, majOf_split] at hsplit
  have hs := hsplit.2.2.1
  simp only [BlockRecursorFamily.data, BlockRecursorFamily.kitAt]
  exact ⟨hc, _, hsplit.2.2.2.1, r.storedFit_result shape model hs.1 hc hj hf, rfl⟩

/-- The graph candidate supplies the existential recursion clause of the recursor leaf. -/
theorem candidate (shape : r.Shape) :
    ∃ a : Nat → V, (∀ c, c < r.names.length → a c ∈ˢ interp V ρ (T.recType c ψ)) ∧
      ∀ e ∈ T.equations ψ, (pt : V) ∈ˢ interp V (chainFrame r.names.length a ρ) e := by
  refine famCandG_hCand (F.data model) (fun _ c j fs => (c, j, fs))
    (fun _ _ => rfl) (fun _ _ => T.rulePrefix_length ψ) ?_ ?_ ?_
  · intro c hc j hj xs fs hxl hsp
    rw [T.rulePrefix_length] at hxl
    obtain ⟨hp, hf⟩ := (M.ruleSpines _ c hc j hj xs fs hxl).mp hsp
    simpa only [M.indicesRead _ c hc j hj xs fs hp hf, M.constructorRead _ c hc j hj xs fs hp hf]
      using M.ruleFit c hc j hj xs fs hp hf
  · intro c hc j hj xs fs hxl hsp
    rw [T.rulePrefix_length] at hxl
    obtain ⟨hp, hf⟩ := (M.ruleSpines _ c hc j hj xs fs hxl).mp hsp
    simpa only [M.indicesRead _ c hc j hj xs fs hp hf, M.constructorRead _ c hc j hj xs fs hp hf,
      BlockRecursorFamily.data]
      using M.decoding shape hc hj hp hf
  · intro c hc j hj xs fs hxl hsp
    rw [T.rulePrefix_length] at hxl
    obtain ⟨hp, hf⟩ := (M.ruleSpines _ c hc j hj xs fs hxl).mp hsp
    have hfit := M.ruleFit c hc j hj xs fs hp hf
    have hsplit := F.split c hc _ hfit
    simp only [prefOf_split hxl, idxOf_split hxl, majOf_split] at hsplit
    have hs := hsplit.2.2.1
    have hst : ((F.data model).kit xs).st = (F.graph xs).step := by
      simp only [BlockRecursorFamily.data, BlockRecursorFamily.kitAt]
    rw [hst, F.stepRule, M.graphHypotheses c hc j hj xs fs hp hf]
    symm
    exact interp_recursorResidue hxl (by rw [T.fieldsLength]; exact hf.length_eq)
      (List.length_map ..) (T.minorBound c hc j hj ψ)

end BlockRecursorMatching

/-- The recursor leaf's premises, with the candidate constructed by graph recursion. -/
theorem blockRecursorPre {W : Nbe.World} {b : Kernel.Proof.Inductive.InstalledOrdinaryBlock W}
    {acval : Name → (Name → Nat) → Term} {env : Env} {r : BlockReading}
    {reading : BlockReadsPackage b acval env r} {pre : (Name → Nat) → List Term} {minor : Nat → Nat → Nat}
    {T : BlockRecursorTower r pre minor} (shape : r.Shape) (grading : BlockRecursorGrading (V := V) reading T)
    {cval : Name → (Name → Nat) → V} {model : BlockModelAtValuation cval r.names (r.data (V := V))}
    {ψ : Name → Nat} {ρ : Nat → V} {F : BlockRecursorFamily T ψ ρ} (matching : BlockRecursorMatching model F) :
    BlockRecPre V (T.level ψ) r.names.length (fun c => T.recType c ψ) (T.equations ψ) ρ where
  hTy := grading.types ψ ρ
  hEq := by
    intro rs hlen hmem
    refine forall_iotaEqsAV fun c hc j hj => ⟨iotaEqAV_univZero, ?_⟩
    exact grading.equations ψ ρ rs hlen hmem _ (mem_iotaEqsAV hc hj)
  hCand := matching.candidate shape

/-- The constructed recursor leaves compute at every fitting constructor, in the exact package-matching interface. -/
theorem blockRecursorIota {W : Nbe.World} {b : Kernel.Proof.Inductive.InstalledOrdinaryBlock W}
    {acval : Name → (Name → Nat) → Term} {env : Env} {r : BlockReading}
    {reading : BlockReadsPackage b acval env r} {pre : (Name → Nat) → List Term} {minor : Nat → Nat → Nat}
    {T : BlockRecursorTower r pre minor} (shape : r.Shape) (grading : BlockRecursorGrading (V := V) reading T)
    {cval : Name → (Name → Nat) → V} (model : BlockModelAtValuation cval r.names (r.data (V := V)))
    (family : ∀ (ψ : Name → Nat) (ρ : Nat → V), BlockRecursorFamily T ψ ρ)
    (matching : ∀ (ψ : Name → Nat) (ρ : Nat → V), BlockRecursorMatching model (family ψ ρ)) :
    r.RecursorIota (V := V) pre minor T.leaf := by
  intro ψ ρ c hc j hj rfs hrfs xs fs hp hf
  have M := matching ψ ρ
  have hpre := blockRecursorPre shape grading M
  obtain ⟨a, ha, hiota⟩ := blockRecAV_iota hpre
  have hxl := hp.length_eq
  have hsp := (M.ruleSpines a c hc j hj xs fs hxl).mpr ⟨hp, hf⟩
  have heq := hiota c hc j hj xs fs (by rw [T.rulePrefix_length]; exact hxl) hsp
  simp only [List.map_append, List.map_cons, List.map_nil,
    M.indicesRead a c hc j hj xs fs hp hf, M.constructorRead a c hc j hj xs fs hp hf] at heq
  have hrb := interp_recursorResidue (ρ := chainFrame r.names.length a ρ)
    (xs := xs) (fs := fs)
    (hs := (T.hypotheses c j ψ).map (interp V (consList (xs ++ fs) (chainFrame r.names.length a ρ))))
    (nF := (T.fields c j ψ).length) (nI := (T.hypotheses c j ψ).length)
    hxl (by rw [T.fieldsLength]; exact hf.length_eq) (List.length_map ..) (T.minorBound c hc j hj ψ)
  change interp V _ (T.residue c j ψ) = _ at hrb
  rw [hrb, M.hypothesesRead a c hc j hj xs fs hp hf] at heq
  have hih : (T.recursive c j ψ).map (r.ihAt ψ ρ a xs fs)
      = rfs.map (r.ihValue ψ ρ T.leaf xs fs) := by
    have heqrfs := (T.recursiveFields c hc j hj ψ).unique hrfs
    rw [← heqrfs]
    apply List.map_congr_left
    intro rf hrf
    have ht := ((T.recursiveFields c hc j hj ψ).2 rf).mp hrf |>.1
    simp only [BlockReading.ihAt, BlockReading.ihValue, ← (ha rf.target ht).2.1]
    rfl
  rw [hih] at heq
  have hleaf : interp V ρ (T.leaf c ψ) = a c := (ha c hc).2.1
  rw [hleaf]
  simpa only [List.append_assoc] using heq

/-- At a fieldless constructor's result indices, a proof block's recursor computes at any carrier major; large elimination uses the constructed ι law's `FieldsFixed` premise. -/
theorem BlockReading.recursorIota_k {r : BlockReading} {pre : (Name → Nat) → List Term}
    {minor : Nat → Nat → Nat} {recLeaf : Nat → (Name → Nat) → Term}
    (iota : r.RecursorIota (V := V) pre minor recLeaf) (shape : r.Shape)
    {cval : Name → (Name → Nat) → V} (model : BlockModelAtValuation cval r.names (r.data (V := V)))
    {ψ : Name → Nat} {ρ : Nat → V} {xs : List V} (hp : SpineFit ρ (pre ψ) xs)
    (hs : Sat V ((r.data (V := V)).params ψ).reverse (consList (xs.take r.nP) ρ))
    (hw : (r.data (V := V)).w ψ = 0) {c j : Nat} (hc : c < r.names.length)
    (hj : j < (r.ctors c).length) (fieldless : r.fields c j ψ = [])
    {t major : V} (ht : t ∈ˢ (r.data (V := V)).idx ψ (consList (xs.take r.nP) ρ) c)
    (hm : major ∈ˢ app (lfpTuple ((r.data (V := V)).w ψ) (r.data (V := V)).N
      ((r.data (V := V)).idx ψ (consList (xs.take r.nP) ρ))
      ((r.data (V := V)).Φ ψ (consList (xs.take r.nP) ρ)) c) t) :
    (xs ++ (r.results c j ψ).map (interp V (consList (xs.take r.nP) ρ)) ++ [major]).foldl app
      (interp V ρ (recLeaf c ψ)) = xs.getD (r.nP + r.names.length + minor c j) pt := by
  have holeless : r.holeFields c j ψ = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [shape.holeLen c j ψ hj, fieldless]
    rfl
  have hrfs : r.RecursiveFieldsOf ψ c j [] := by
    refine ⟨by simp, fun rf => ?_⟩
    simp [holeless]
  have heq := iota ψ ρ c hc j hj [] hrfs xs [] hp (by rw [fieldless]; trivial)
  have hmajor : major = (r.data (V := V)).inj ψ c j [] :=
    (model.proof_point hs hw hc ht hm).trans (model.mkZero ψ hw c j []).symm
  simpa only [List.map_nil, List.nil_append, List.append_nil, List.foldl_nil, consList_nil,
    List.append_assoc, hmajor] using heq

end Kernel.Proof.ModelConstruction
