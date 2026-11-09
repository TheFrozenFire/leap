import Proof.Spec.BlockModelConstruction
import Proof.Spec.BlockAccessibility
import ConLeche.Model.Inductives.BlockHoleFold

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction
open Model Semantics ConLeche.Term ConLeche.SetTheory.Tower

universe v
variable {V : Type v} [SetTheory V]

/-- The term readings of an ordinary mutual block at every universe assignment. Members are numbered in mutual order; `ctors c` lists member `c`'s constructors with their field counts. `params` is the common parameter telescope; `indices c` is member `c`'s index telescope below it, read at the sort `indexSort c`. For member `c`'s constructor `j`, `fields c j` are the stored field domains below the parameters, `results c j` the result index readings below the parameters and fields, and `holeFields c j` the fields' positive normal forms with one hole per member: the parameters, then member `m` at variable `nP + m`, then the earlier fields. -/
structure BlockReading where
  names : List Name
  nP : Nat
  resSort : Level
  isProp : Bool
  large : Bool
  nIdxs : List Nat
  ctors : Nat → List (ConstantVal × Nat)
  params : (Name → Nat) → List Term
  indices : Nat → (Name → Nat) → List Term
  indexSort : Nat → (Name → Nat) → Nat
  fields : Nat → Nat → (Name → Nat) → List Term
  results : Nat → Nat → (Name → Nat) → List Term
  holeFields : Nat → Nat → (Name → Nat) → List Term

namespace BlockReading

variable (r : BlockReading)

/-- The arity facts of a block reading. -/
structure Shape : Prop where
  members : 0 < r.names.length
  paramsLen : ∀ ψ, (r.params ψ).length = r.nP
  holeLen : ∀ c j ψ, j < (r.ctors c).length → (r.holeFields c j ψ).length = (r.fields c j ψ).length
  resultsLen : ∀ c j ψ, j < (r.ctors c).length → (r.results c j ψ).length = (r.indices c ψ).length

/-- The block datum with every reading and the tagged injections, before its operator is fixed. Its declaration-syntax fields (`idxF`, `srcsF`, `fvsPF`, `xFvsF`, `xrestF`, `nfFF`) are read by no block law and are left empty. -/
noncomputable def preData : BlockData V where
  nP := r.nP
  k := r.names.length
  nInst := 0
  resSort := r.resSort
  isProp := r.isProp
  large := r.large
  memberNames := r.names
  nIdxs := r.nIdxs
  ppsM c ψ := r.params ψ ++ r.indices c ψ
  uM := r.indexSort
  ctorsM := r.ctors
  idxF _ _ := []
  dsF c j ψ := r.params ψ ++ r.fields c j ψ
  esF := r.results
  srcsF _ _ := []
  fvsPF _ _ := []
  xFvsF _ _ := []
  xrestF _ _ := default
  absFF := r.holeFields
  nfFF _ _ := default
  Φ _ _ _ _ := empty
  inj ψ _ j fs := if r.resSort.eval ψ = 0 then (pt : V) else Tower.inj j (mkTower (fs ++ [pt]))

/-- The block datum: its operator is the hole operator of its hole fields. -/
noncomputable def data : BlockData V := { r.preData (V := V) with Φ := (r.preData (V := V)).toLfp.holeOp }

/-- Member `c`'s leaf: the block operator at the hole chains, over its parameter and index telescope. -/
noncomputable def memberLeaf (c : Nat) (ψ : Name → Nat) : Term :=
  blockTyG (r.data (V := V)).k ((r.data (V := V)).w ψ) (fun c => (r.data (V := V)).uM c ψ)
    (fun c => (r.data (V := V)).IdsM c ψ) ((r.data (V := V)).toLfp.holeChains ψ) ((r.data (V := V)).ppsM c ψ) c

/-- Member `c`'s constructor `j`'s leaf: its tagged injection over its parameter and field telescope. -/
noncomputable def constructorLeaf (c j : Nat) (ψ : Name → Nat) : Term :=
  sumMkAV ((r.data (V := V)).w ψ) j ((r.data (V := V)).dsF c j ψ) (((r.data (V := V)).dsF c j ψ).drop r.nP)
    (uChains ((r.data (V := V)).Fss c ψ))

/-- The member slots holding each member's leaf applied to the frame's parameters. -/
noncomputable def leafValues (ψ : Name → Nat) (ρp : Nat → V) : List V :=
  (List.range (r.data (V := V)).k).map fun c =>
    (frameIdx (r.data (V := V)).nP ρp).foldl app
      (interp V (shiftE (r.data (V := V)).nP 0 ρp) (r.memberLeaf (V := V) c ψ))

/-! ## Semantic premises -/

/-- **(SEM3) The former checks are sound at the parameter frames**: every member's index telescope is graded at its index-tuple sort. This is typing soundness for `FormerChecked` (`FullTelescope … indices (.sort u)`, `LevelEq u result`) in the pre-block phase. -/
def IndexTelescopesGraded : Prop :=
  ∀ (ψ : Name → Nat) (ρp : Nat → V), Sat V (r.params ψ).reverse ρp →
    ∀ c, c < r.names.length → IdxOk (r.indexSort c ψ) ρp (r.indices c ψ)

/-- **(SEM3, uniform over the formers' interpretations) The hole fields are graded**: at the hole frame of every family tuple of the block's space, every constructor's hole fields are well denoted, types, and bounded by the result sort, and its result index readings are well denoted below every fitting spine. This is typing soundness for the constructor field checks `hasType (params ++ fields.take j) false field.type (.sort u)` with `¬ LevelEq result 0 → LevelLE u result` and for the result's `FamilyApp`, in the phase with the formers, at every interpretation of the former constants by families of the tuple space, transported along the weak-head steps of the fields' `StrictPositive` trees. -/
def HoleFieldsGraded : Prop :=
  ∀ (ψ : Name → Nat) (ρp : Nat → V), Sat V (r.params ψ).reverse ρp →
    ∀ X, InTupleSpaceU ((r.data (V := V)).w ψ) (r.data (V := V)).N ((r.data (V := V)).toLfp.idx ψ ρp) X →
    ∀ c, c < r.names.length → ∀ j, j < (r.ctors c).length →
      FieldsOkB ((r.data (V := V)).w ψ) ((r.data (V := V)).toLfp.frame ψ ρp X) (r.holeFields c j ψ) ∧
      ∀ fs, SpineFit ((r.data (V := V)).toLfp.frame ψ ρp X) (r.holeFields c j ψ) fs →
        ∀ e ∈ (r.data (V := V)).toLfp.resIdx ψ c j,
          WellDenoted V (consList fs ((r.data (V := V)).toLfp.frame ψ ρp X)) e

/-- **(SEM3) The stored field domains are graded at the leaves**: typing soundness for the same field checks at the constructed valuation. -/
def StoredFieldsGraded : Prop :=
  ∀ (ψ : Name → Nat) (ρ : Nat → V), Sat V (r.params ψ).reverse ρ →
    ∀ c, c < r.names.length → ∀ j, j < (r.ctors c).length →
      FieldsOkB (r.resSort.eval ψ) ρ (r.fields c j ψ)

/-- **(SEM3) The result indices fit**: a field spine fitting a constructor's stored domains carries its result index readings into its member's index telescope. This is typing soundness for `FamilyApp` of the opened constructor result against the former's index binders. -/
def ResultIndicesFit : Prop :=
  ∀ (ψ : Name → Nat) (ρp : Nat → V), Sat V (r.params ψ).reverse ρp →
    ∀ c, c < r.names.length → ∀ j, j < (r.ctors c).length →
    ∀ fs : List V, SpineFit ρp (r.fields c j ψ) fs →
      SpineFit ρp (r.indices c ψ) ((r.results c j ψ).map (interp V (consList fs ρp)))

/-- **(SEM3 with MC's hole reading) The override law**: a hole field read where each hole holds its member's leaf applied to the parameters is the stored field. Its semantic part is weak-head soundness at the constructed valuation along the field's `StrictPositive` tree (stored field ≡ positive normal form); its syntactic part is the hole reading of that normal form. -/
def FieldOverride : Prop :=
  ∀ (ψ : Name → Nat) (ρp : Nat → V), Sat V (r.params ψ).reverse ρp →
    ∀ c, c < r.names.length → ∀ j, j < (r.ctors c).length →
    ∀ i, i < (r.fields c j ψ).length → ∀ xs : List V, xs.length = i →
      SpineFit ρp ((r.fields c j ψ).take i) xs →
      interp V (consList xs (consList (r.leafValues ψ ρp) ρp)) ((r.holeFields c j ψ).getD i default)
        = interp V (consList xs ρp) ((r.fields c j ψ).getD i default)

/-- The hole fit is accessible, with a bound of the level at a `Type`-valued block. -/
def HoleFitAccessible : Prop :=
  ∀ (ψ : Name → Nat) (ρp : Nat → V), Sat V (r.params ψ).reverse ρp →
    ∃ A, ((r.data (V := V)).w ψ ≠ 0 → A ∈ˢ (tg ((r.data (V := V)).w ψ) : V)) ∧
      (r.data (V := V)).toLfp.FitAcc ψ ρp A

/-- Member `t`'s hole at its full arity: position `k - 1 - t` of the hole frame, applied to its indices. -/
def memberHoles (ψ : Name → Nat) : Nat → Nat → Prop :=
  fun i n => ∃ t, t < r.names.length ∧ i = r.names.length - 1 - t ∧ n = (r.indices t ψ).length

/-- **(MC) The hole fields are positive**: with every constructor's fields classified as recursive or not, a recursive field is a Π over hole-free domains ending in a member hole at hole-free indices, any other field reads no hole, and no field reads an earlier recursive field. -/
def PositiveShape : Prop :=
  ∃ ks : Nat → Nat → List Bool, ∀ (ψ : Name → Nat) c, c < r.names.length → ∀ j, j < (r.ctors c).length →
    ∀ i F, (r.holeFields c j ψ)[i]? = some F → FieldShape r.names.length (r.memberHoles ψ) (ks c j) i F

/-! ## Reading facts -/

variable {r}

theorem data_k : (r.data (V := V)).k = r.names.length := rfl

theorem data_N : (r.data (V := V)).N = r.names.length := rfl

theorem data_holeOp (ψ : Name → Nat) (ρp : Nat → V) :
    (r.data (V := V)).Φ ψ ρp = (r.data (V := V)).toLfp.holeOp ψ ρp := rfl

theorem data_pars (shape : r.Shape) (c : Nat) (ψ : Name → Nat) :
    ((r.data (V := V)).ppsM c ψ).take (r.data (V := V)).nP = r.params ψ := by
  show (r.params ψ ++ r.indices c ψ).take r.nP = r.params ψ
  rw [List.take_left' (shape.paramsLen ψ)]

theorem data_params (shape : r.Shape) (ψ : Name → Nat) : (r.data (V := V)).params ψ = r.params ψ :=
  data_pars shape 0 ψ

theorem data_IdsM (shape : r.Shape) (c : Nat) (ψ : Name → Nat) :
    (r.data (V := V)).IdsM c ψ = r.indices c ψ := by
  show (r.params ψ ++ r.indices c ψ).drop r.nP = r.indices c ψ
  rw [List.drop_left' (shape.paramsLen ψ)]

theorem data_Fss (shape : r.Shape) {c j : Nat} (hj : j < (r.ctors c).length) (ψ : Name → Nat) :
    ((r.data (V := V)).Fss c ψ).getD j [] = r.fields c j ψ := by
  show (fssOfR r.nP (fixCtorDataList (fun j ψ => r.params ψ ++ r.fields c j ψ) (r.results c)
    (fun _ => []) (fun _ _ => []) (fun _ _ => []) ψ (r.ctors c) 0)).getD j [] = _
  rw [fssOfR_fixCtorDataList_getD (List.getElem?_eq_getElem hj), List.drop_left' (shape.paramsLen ψ)]

theorem data_Ess {c j : Nat} (hj : j < (r.ctors c).length) (ψ : Name → Nat) :
    ((r.data (V := V)).Ess c ψ).getD j [] = r.results c j ψ :=
  essOfR_fixCtorDataList_getD (List.getElem?_eq_getElem hj)

theorem data_Fss_length (c : Nat) (ψ : Name → Nat) :
    ((r.data (V := V)).Fss c ψ).length = (r.ctors c).length := by
  show (fssOfR _ _).length = _
  rw [fssOfR_length]
  exact fixCtorDataList_length _ _ _ _ _ _ _ _

/-! ## The override law at the least tuple -/

/-- At the least tuple of the hole chains, a spine fits a constructor's hole fields exactly when it fits its stored fields. The proof is con-leche's `blockHFits_lfp_iff`, consuming only the reading's arity facts. -/
theorem hfits_lfp_iff (shape : r.Shape) {ψ : Name → Nat} {ρp : Nat → V}
    (hs : Sat V (r.params ψ).reverse ρp)
    (hI : BlockIdxOk (V := V) (r.data (V := V)).k (fun c => (r.data (V := V)).uM c ψ) ρp
      (fun c => (r.data (V := V)).IdsM c ψ))
    (hok : BlockChainsOkG (r.data (V := V)).k ((r.data (V := V)).w ψ) ρp
      (fun c => (r.data (V := V)).uM c ψ) (fun c => (r.data (V := V)).IdsM c ψ)
      ((r.data (V := V)).toLfp.holeChains ψ))
    (override : r.FieldOverride (V := V)) {m : Nat} (hm : m < r.names.length) (t : V) (j : Nat) (fs : List V) :
    (r.data (V := V)).toLfp.HFits ψ ρp (blockFamG (r.data (V := V)).k ((r.data (V := V)).w ψ) ρp
        (fun c => (r.data (V := V)).uM c ψ) (fun c => (r.data (V := V)).IdsM c ψ)
        ((r.data (V := V)).toLfp.holeChains ψ)) t m j fs ↔ (r.data (V := V)).StoredFit ψ ρp t m j fs := by
  let d := r.data (V := V)
  have hlenPps : ∀ c, c < d.k → (d.ppsM c ψ).length = d.nP + (d.IdsM c ψ).length := by
    intro c _
    rw [data_IdsM shape]
    show (r.params ψ ++ r.indices c ψ).length = r.nP + _
    rw [List.length_append, shape.paramsLen]
  have hsP : ∀ c, c < d.k → Sat V (d.toLfp.pars c ψ).reverse ρp := by
    intro c _
    show Sat V ((d.ppsM c ψ).take d.nP).reverse ρp
    rw [data_pars shape]
    exact hs
  have hfr := blockLeaf_frame (A := fun c ψ => r.memberLeaf (V := V) c ψ) (fun _ _ => rfl) hlenPps hsP hI hok
  have hlenHs : (r.leafValues (V := V) ψ ρp).length = d.k := by simp [leafValues, d]
  by_cases hj : j < (d.ctorsM m).length
  case neg =>
    exact ⟨fun h => absurd h.1 hj, fun h => absurd h.1 hj⟩
  have hj' : j < (r.ctors m).length := hj
  unfold LfpDatum.HFits
  rw [← hfr]
  have hFs := data_Fss (V := V) shape hj' ψ
  have hEs := data_Ess (V := V) hj' ψ
  have hEsLen : ((d.Ess m ψ).getD j []).length = (d.IdsM m ψ).length := by
    rw [hEs, data_IdsM shape, shape.resultsLen m j ψ hj']
  have hsp : SpineFit (consList (r.leafValues ψ ρp) ρp) (d.toLfp.fields ψ m j) fs ↔
      SpineFit ρp ((d.Fss m ψ).getD j []) fs := by
    show SpineFit _ (r.holeFields m j ψ) fs ↔ _
    rw [hFs]
    exact spineFit_congr_fit (shape.holeLen m j ψ hj')
      (fun i xs hi hxs hfit => override ψ ρp hs m hm j hj' i (by rw [← shape.holeLen m j ψ hj']; exact hi)
        xs hxs hfit) fs
  have hgetE : ∀ l, l < ((d.Ess m ψ).getD j []).length →
      (d.absE ψ m j)[l]? = some ((((d.Ess m ψ).getD j []).getD l default).liftN d.k
        ((d.Fss m ψ).getD j []).length) := by
    intro l hl
    have hget : ((d.Ess m ψ).getD j [])[l]? = some (((d.Ess m ψ).getD j []).getD l default) := by
      rw [List.getD_eq_getElem?_getD (l := (d.Ess m ψ).getD j []), List.getElem?_eq_getElem hl]; rfl
    show (((d.Ess m ψ).getD j []).map (·.liftN d.k ((d.Fss m ψ).getD j []).length))[l]? = _
    rw [List.getElem?_map, hget]
    rfl
  have hliftE : ∀ fs' : List V, fs'.length = ((d.Fss m ψ).getD j []).length → ∀ E : Term,
      interp V (consList fs' (consList (r.leafValues ψ ρp) ρp)) (E.liftN d.k ((d.Fss m ψ).getD j []).length)
        = interp V (consList fs' ρp) E := by
    intro fs' hfs' E
    have := interp_liftN_consList2 E fs' (r.leafValues ψ ρp) ρp
    rwa [hlenHs, hfs'] at this
  simp only [leafValues] at hliftE hsp
  constructor
  · rintro ⟨-, hf, hidx⟩
    have hf' := hsp.mp hf
    have hlenfs : fs.length = ((d.Fss m ψ).getD j []).length := hf'.length_eq
    refine ⟨hj, hf', fun l hlI => ?_⟩
    have hl : l < ((d.Ess m ψ).getD j []).length := by rw [hEsLen]; exact hlI
    obtain ⟨e, he, hev⟩ := hidx l hlI
    obtain rfl := Option.some.inj (he.symm.trans (hgetE l hl))
    rw [hliftE fs hlenfs] at hev
    exact hev
  · rintro ⟨-, hf, hall⟩
    have hlenfs : fs.length = ((d.Fss m ψ).getD j []).length := hf.length_eq
    refine ⟨hj, hsp.mpr hf, fun l hl => ?_⟩
    have hl' : l < ((d.Ess m ψ).getD j []).length := by rw [hEsLen]; exact hl
    refine ⟨_, hgetE l hl', ?_⟩
    rw [hliftE fs hlenfs]
    exact hall l hl

/-! ## Derived block laws -/

theorem data_resIdx_length (shape : r.Shape) {c j : Nat} (hj : j < (r.ctors c).length) (ψ : Name → Nat) :
    ((r.data (V := V)).toLfp.resIdx ψ c j).length = ((r.data (V := V)).toLfp.ids c ψ).length := by
  show ((r.data (V := V)).absE ψ c j).length = ((r.data (V := V)).IdsM c ψ).length
  simp only [BlockData.absE, List.length_map]
  rw [data_Ess hj, data_IdsM shape, shape.resultsLen c j ψ hj]

/-- The hole chains are graded at every family tuple of the space, from the graded hole fields (con-leche's `holeChains_ok`). -/
theorem holeChainsGraded (shape : r.Shape) (indexGraded : r.IndexTelescopesGraded (V := V))
    (holeGraded : r.HoleFieldsGraded (V := V)) {ψ : Name → Nat} {ρp : Nat → V}
    (hs : Sat V (r.params ψ).reverse ρp) :
    BlockChainsOkG (r.data (V := V)).k ((r.data (V := V)).w ψ) ρp (fun c => (r.data (V := V)).uM c ψ)
      (fun c => (r.data (V := V)).IdsM c ψ) ((r.data (V := V)).toLfp.holeChains ψ) := by
  have hI : BlockIdxOk (V := V) (r.data (V := V)).toLfp.N (fun c => (r.data (V := V)).toLfp.u c ψ) ρp
      (fun c => (r.data (V := V)).toLfp.ids c ψ) := by
    intro m hm
    show IdxOk _ ρp ((r.data (V := V)).IdsM m ψ)
    rw [data_IdsM shape]
    exact indexGraded ψ ρp hs m hm
  exact LfpDatum.holeChains_ok (fun m hm _ => (hI m hm).2) (Nat.le_refl _) hI
    (fun c _ j hj => data_resIdx_length shape hj ψ)
    (fun X hX c hc j hj => holeGraded ψ ρp hs X hX c hc j hj)

omit [SetTheory V] in
theorem agreeOff_of_tagr {k : Nat} {ks : List Bool} {l : Nat} {τ τ' : Nat → V}
    (h : TAgr k (fun l => !ks.getD l false) l τ τ') : AgreeOff (unreadAt k ks l) τ τ' := by
  intro i hi
  simp only [unreadAt, not_or, not_and] at hi
  by_cases hil : i < l
  · refine (h i).1 hil ?_
    cases hk : ks.getD (l - 1 - i) false
    · show (!ks.getD (l - 1 - i) false) = true
      rw [hk]; rfl
    · exact absurd hk (hi.2 hil)
  · exact (h i).2 (by have := hi.1; omega)

/-- **The hole fit is accessible** at positive hole fields graded at every hole frame: con-leche's `fitAcc_holeOp`, with every field's support bound read off its positive shape. -/
theorem holeFitAccessible (shape : r.Shape) (positive : r.PositiveShape)
    (holeGraded : r.HoleFieldsGraded (V := V)) : r.HoleFitAccessible (V := V) := by
  obtain ⟨ks, hks⟩ := positive
  intro ψ ρp hs
  have hQ : (r.data (V := V)).toLfp.MemberQ ψ = r.memberHoles ψ := by
    funext i n
    apply propext
    constructor
    · rintro ⟨t, ht, hi, hn⟩
      refine ⟨t, ht, hi, ?_⟩
      rw [hn]
      show ((r.data (V := V)).IdsM t ψ).length = _
      rw [data_IdsM shape]
    · rintro ⟨t, ht, hi, hn⟩
      refine ⟨t, ht, hi, ?_⟩
      rw [hn]
      show _ = ((r.data (V := V)).IdsM t ψ).length
      rw [data_IdsM shape]
  refine LfpDatum.fitAcc_holeOp (D := (r.data (V := V)).toLfp) (ψ := ψ) (ρp := ρp)
    (Nat.le_refl _) (fun c j l => !(ks c j).getD l false)
    (fun c j => fieldBound ((r.data (V := V)).w ψ) (ks c j) (r.holeFields c j ψ)) ?_ ?_ ?_ ?_
  · -- every field's bound reads the agreeing positions
    intro c hc j hj l τ τ' hag
    unfold fieldBound
    cases hF : (r.holeFields c j ψ)[l]? with
    | none => rfl
    | some F =>
      cases hk : (ks c j).getD l false with
      | false => rfl
      | true =>
        have hsh := hks ψ c hc j hj l F hF
        unfold FieldShape at hsh
        rw [hk] at hsh
        exact hsh.bound_agree (agreeOff_of_tagr hag)
  · -- the ordinary fields read the agreeing positions
    intro c hc j hj i F hF hord τ τ' hag
    have hsh := hks ψ c hc j hj i F hF
    unfold FieldShape at hsh
    have hk : (ks c j).getD i false = false := by simpa using hord
    rw [hk] at hsh
    exact interp_congr_noBVar F hsh (agreeOff_of_tagr hag)
  · -- every field telescope is accessible
    intro c hc j hj
    rw [hQ]
    refine teleAccP_of_shape (r.holeFields c j ψ) (r.holeFields c j ψ) 0 _ List.drop_zero
      (fun i F hF _ => hks ψ c hc j hj i F hF) ?_ ?_ (fun hw => ?_)
    · intro σ σ' hr i hi
      have hk : (r.data (V := V)).toLfp.k = r.names.length := rfl
      exact LfpDatum.accRel_agreeOff hr i (by simp at hi; omega)
    · rintro _ _ ⟨X, Y, hX, hY, rfl, rfl⟩
      exact ⟨(holeGraded ψ ρp hs X hX.toU c hc j hj).1, (holeGraded ψ ρp hs Y hY.toU c hc j hj).1⟩
    · have hfree := LfpDatum.accRel_ptFree (D := (r.data (V := V)).toLfp) (ρp := ρp) (Nat.le_refl _) hw
      rw [hQ] at hfree
      exact hfree
  · -- the result indices read no hole
    intro c _ j hj X X' _ _ fs hfit _ e he
    have hlen : fs.length = (((r.data (V := V)).Fss c ψ).getD j []).length := by
      rw [hfit.length_eq, data_Fss shape hj]
      exact shape.holeLen c j ψ hj
    obtain ⟨E, -, rfl⟩ := List.mem_map.mp he
    have hX := interp_liftN_consList2 E fs
      ((List.range (r.data (V := V)).toLfp.k).map ((r.data (V := V)).toLfp.holeVal ψ ρp X)) ρp
    have hX' := interp_liftN_consList2 E fs
      ((List.range (r.data (V := V)).toLfp.k).map ((r.data (V := V)).toLfp.holeVal ψ ρp X')) ρp
    simp only [List.length_map, List.length_range] at hX hX'
    show interp V (consList fs (consList _ ρp)) (Term.liftN (r.data (V := V)).toLfp.k E _)
      = interp V (consList fs (consList _ ρp)) (Term.liftN (r.data (V := V)).toLfp.k E _)
    rw [← hlen, hX, hX']

/-! ## The block model -/

/-- **The block model of a reading.** Given leaves installed at the reading's member and constructor leaves, the eleven least-fixed-point laws follow from the named semantic premises and the hole fields' positive shape; every other hypothesis of `blockModelAtValuation_of_stages` is discharged from the reading's arity facts and the hole operator. -/
theorem blockModelAtValuation_of_reading (shape : r.Shape)
    (acval : Name → (Name → Nat) → ConLeche.Term.Term)
    (cval : Name → (Name → Nat) → V)
    (agrees : ∀ n φ ρ, cval n φ = interp V ρ (acval n φ))
    (memberLeaves : ∀ c, c < r.names.length → ∀ ψ : Name → Nat,
      acval (r.names.getD c .anonymous) ψ = r.memberLeaf (V := V) c ψ)
    (constructorLeaves : ∀ c, c < r.names.length → ∀ (j : Nat) (cA : ConstantVal × Nat),
      (r.ctors c)[j]? = some cA → ∀ ψ : Name → Nat, acval cA.1.name ψ = r.constructorLeaf (V := V) c j ψ)
    (indexGraded : r.IndexTelescopesGraded (V := V))
    (holeGraded : r.HoleFieldsGraded (V := V))
    (storedGraded : r.StoredFieldsGraded (V := V))
    (resultFit : r.ResultIndicesFit (V := V))
    (override : r.FieldOverride (V := V))
    (positive : r.PositiveShape) :
    BlockModelAtValuation cval r.names (r.data (V := V)) := by
  let d := r.data (V := V)
  have hparamsD : ∀ ψ, d.params ψ = r.params ψ := data_params shape
  have hIdx : ∀ (ψ : Name → Nat) (ρp : Nat → V), Sat V (d.params ψ).reverse ρp →
      ∀ c, c < d.N → IdxOk (d.uM c ψ) ρp (d.IdsM c ψ) := by
    intro ψ ρp hs c hc
    rw [data_IdsM shape]
    rw [hparamsD] at hs
    exact indexGraded ψ ρp hs c hc
  have hChs : ∀ (ψ : Name → Nat) (ρp : Nat → V), Sat V (d.params ψ).reverse ρp →
      BlockChainsOkG d.k (d.w ψ) ρp (fun c => d.uM c ψ) (fun c => d.IdsM c ψ) (d.toLfp.holeChains ψ) := by
    intro ψ ρp hs
    rw [hparamsD] at hs
    exact holeChainsGraded shape indexGraded holeGraded hs
  refine blockModelAtValuation_of_stages acval cval agrees (d := d) rfl (fun _ _ _ _ => rfl)
    (fun ψ c => data_Fss_length c ψ) shape.members ?_ hIdx ?_ ?_ ?_ ?_
    (fun ψ => d.toLfp.holeChains ψ) memberLeaves ?_ ?_ constructorLeaves ?_ ?_ ?_ ?_ ?_
  · -- parameter-and-index telescope lengths
    intro ψ c _
    rw [data_IdsM shape]
    show (r.params ψ ++ r.indices c ψ).length = r.nP + _
    rw [List.length_append, shape.paramsLen]
  · -- the hole operator's fibre is the hole fit
    intro ψ ρp hs X _ c hc t ht x
    have hok : d.toLfp.HoleTmOk ψ ρp := fun m hm _ => (hIdx ψ ρp hs m hm).2
    have hres : ∀ j, j < d.toLfp.nctors c → (d.toLfp.resIdx ψ c j).length = (d.toLfp.ids c ψ).length := by
      intro j hj
      show (d.absE ψ c j).length = (d.IdsM c ψ).length
      simp only [BlockData.absE, List.length_map]
      rw [data_Ess hj, data_IdsM shape, shape.resultsLen c j ψ hj]
    rw [data_holeOp]
    exact LfpDatum.holeOp_fibre hok (Nat.le_refl _) X hres ht x
  · -- the hole operator maps the tuple space
    intro ψ ρp hs
    rw [data_holeOp]
    exact blockPhi_maps_of (hChs ψ ρp hs)
  · -- accessibility
    intro ψ ρp hs
    rw [hparamsD] at hs
    exact holeFitAccessible shape positive holeGraded ψ ρp hs
  · -- the carrier's fit is the stored fit
    intro ψ ρp hs c hc t _ j fs
    rw [hparamsD] at hs
    have hok := holeChainsGraded shape indexGraded holeGraded hs
    have hI : BlockIdxOk (V := V) d.k (fun c => d.uM c ψ) ρp (fun c => d.IdsM c ψ) := by
      intro m hm
      show IdxOk _ ρp (d.IdsM m ψ)
      rw [data_IdsM shape]
      exact indexGraded ψ ρp hs m hm
    exact hfits_lfp_iff shape hs hI hok override hc t j fs
  · -- the hole chains are graded and their operator is the datum's
    intro ψ ρp hs
    exact ⟨hChs ψ ρp hs, fun _ _ _ _ => rfl⟩
  · -- every component shares the parameter telescope
    intro ψ c _ ρ
    rw [data_pars shape, hparamsD]
  · -- stored field readings
    intro ψ c j hj
    rw [data_Fss shape hj]
    show _ = (r.params ψ ++ r.fields c j ψ).drop r.nP
    rw [List.drop_left' (shape.paramsLen ψ)]
  · -- constructor telescope lengths
    intro ψ c j hj
    rw [data_Fss shape hj]
    show (r.params ψ ++ r.fields c j ψ).length = r.nP + _
    rw [List.length_append, shape.paramsLen]
  · -- every constructor shares the parameter telescope
    intro ψ c j _ _ ρ
    show _ ↔ Sat V ((r.params ψ ++ r.fields c j ψ).take r.nP).reverse ρ
    rw [List.take_left' (shape.paramsLen ψ), hparamsD]
  · -- the stored field chains are graded
    intro ψ ρ hs c hc
    rw [hparamsD] at hs
    refine SumFieldsOkB_uChains fun Fs hFs => ?_
    obtain ⟨j, hjget⟩ := List.getElem?_of_mem hFs
    have hjlt : j < (d.Fss c ψ).length := (List.getElem?_eq_some_iff.mp hjget).1
    have hjc : j < (r.ctors c).length := by rw [← data_Fss_length (V := V) c ψ]; exact hjlt
    have hFsEq : Fs = r.fields c j ψ := by
      rw [← data_Fss (V := V) shape hjc, List.getD_eq_getElem?_getD, hjget]
      rfl
    rw [hFsEq]
    exact storedGraded ψ ρ hs c hc j hjc
  · -- result index fit
    intro ψ ρ hs c hc j hj fs hfs
    rw [hparamsD] at hs
    rw [data_Fss shape hj] at hfs
    rw [data_Ess hj, data_IdsM shape]
    exact resultFit ψ ρ hs c hc j hj fs hfs

end BlockReading

end Kernel.Proof.ModelConstruction
