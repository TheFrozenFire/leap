import Proof.Spec.BlockRecursorAssembly
import Proof.Spec.BlockRecursorMatching

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction
open Model Semantics ConLeche.Term

universe v
variable {V : Type v} [SetTheory V]

/-- **A recursor's index and major domains** below the shared prefix: the member's stored index telescope re-indexed past the motives and minors, then the member's leaf applied to the parameters and indices. -/
noncomputable def BlockReading.recSuffix (r : BlockReading) (pre : (Name → Nat) → List Term) (c : Nat)
    (ψ : Name → Nat) : List Term :=
  (r.indices c ψ).mapIdx (fun i D => remapAV (storedToRule r.nP (pre ψ).length 0) D i) ++
    [Term.mkAppN (r.memberLeaf (V := V) c ψ)
      ((prefVarsAV (pre ψ).length (r.indices c ψ).length).take r.nP ++ prefVarsAV (r.indices c ψ).length 0)]

/-- **A recursor's conclusion**: member `c`'s motive, at prefix position `nP + c`, applied to the indices and the major. -/
def BlockReading.recConclusion (r : BlockReading) (pre : (Name → Nat) → List Term) (c : Nat)
    (ψ : Name → Nat) : Term :=
  Term.mkAppN (.bvar ((r.indices c ψ).length + (pre ψ).length - (r.nP + c)))
    (prefVarsAV (r.indices c ψ).length 1 ++ [.bvar 0])

section Split

variable {r : BlockReading} {pre : (Name → Nat) → List Term}
  {acval : Name → (Name → Nat) → ConLeche.Term.Term} {cval : Name → (Name → Nat) → V}

/-- The carrier at a prefix's parameters. -/
noncomputable abbrev BlockReading.carrierAt (r : BlockReading) (ψ : Name → Nat) (ρp : Nat → V) (c : Nat) : V :=
  lfpTuple ((r.data (V := V)).w ψ) (r.data (V := V)).N ((r.data (V := V)).idx ψ ρp)
    ((r.data (V := V)).Φ ψ ρp) c

/-- **A constructor's injection lies in the carrier at its result-index tuple.** -/
theorem BlockReading.inj_mem_carrier (shape : r.Shape)
    (model : BlockModelAtValuation cval r.names (r.data (V := V))) {ψ : Name → Nat} {ρp : Nat → V}
    (hs : Sat V ((r.data (V := V)).params ψ).reverse ρp) {c j : Nat} (hc : c < r.names.length)
    (hj : j < (r.ctors c).length) {fs : List V} (hf : SpineFit ρp (r.fields c j ψ) fs) :
    (r.data (V := V)).inj ψ c j fs ∈ˢ app (r.carrierAt ψ ρp c)
      ((r.data (V := V)).tup ψ c ((r.results c j ψ).map (interp V (consList fs ρp)))) := by
  have hstored := r.storedFit_result shape model hs hc hj hf
  have hf' : SpineFit ρp (((r.data (V := V)).Fss c ψ).getD j []) fs := by rwa [BlockReading.data_Fss shape hj]
  have hi := model.resIdxFit ψ ρp hs c hc j hj fs hf'
  rw [BlockReading.data_Ess hj] at hi
  have ht : (r.data (V := V)).tup ψ c ((r.results c j ψ).map (interp V (consList fs ρp)))
      ∈ˢ (r.data (V := V)).idx ψ ρp c := tupW_mem hi
  have hhole := (model.carrier ψ ρp hs c hc _ ht j fs).mpr hstored
  have heq := lfpTuple_eq ((model.accessible hs).closed (model.maps ψ ρp hs))
    (model.accessible hs).mono (model.maps ψ ρp hs) hc
  show _ ∈ˢ app (lfpTuple _ _ _ _ c) _
  rw [← heq]
  exact (model.fibre ψ ρp hs _ (lfpTuple_mem _ _ _ _) c hc _ ht _).mpr ⟨j, fs, hhole, rfl⟩

/-- **The recursor suffix's fitting spines** are fitting index spines followed by a carrier member at their tuple. -/
theorem BlockReading.spineFit_recSuffix (shape : r.Shape)
    (agrees : ∀ n φ ρ, cval n φ = interp V ρ (acval n φ))
    (memberLeaves : ∀ c, c < r.names.length → ∀ ψ : Name → Nat,
      acval (r.names.getD c .anonymous) ψ = r.memberLeaf (V := V) c ψ)
    (model : BlockModelAtValuation cval r.names (r.data (V := V))) {ψ : Name → Nat} {ρ : Nat → V}
    {c : Nat} (hc : c < r.names.length) {xs : List V} (hxl : xs.length = (pre ψ).length) (hnP : r.nP ≤ xs.length)
    (hparams : SpineFit ρ (r.params ψ) (xs.take r.nP)) (zs : List V) :
    SpineFit (consList xs ρ) (r.recSuffix (V := V) pre c ψ) zs ↔
      ∃ is x, zs = is ++ [x] ∧ SpineFit (consList (xs.take r.nP) ρ) (r.indices c ψ) is ∧
        x ∈ˢ app (r.carrierAt ψ (consList (xs.take r.nP) ρ) c) ((r.data (V := V)).tup ψ c is) := by
  have hrel := storedToRule_frame (V := V) (K := 0) (xs := xs) (hs := []) (ρ := ρ) rfl hnP
  simp only [consList_nil] at hrel
  have hparams' : SpineFit ρ ((r.data (V := V)).params ψ) (xs.take r.nP) := by
    rwa [BlockReading.data_params shape]
  have hidxTele : ∀ is, SpineFit (consList xs ρ)
      ((r.indices c ψ).mapIdx fun i D => remapAV (storedToRule r.nP (pre ψ).length 0) D i) is ↔
        SpineFit (consList (xs.take r.nP) ρ) (r.indices c ψ) is := by
    intro is
    have h := spineFit_remapTele hrel (r.indices c ψ) [] is
    simp only [List.length_nil, Nat.zero_add, consList_nil] at h
    rw [← hxl]
    exact h
  -- the major domain reads as the member's carrier at the index tuple
  have hmajor : ∀ is, SpineFit (consList (xs.take r.nP) ρ) (r.indices c ψ) is →
      interp V (consList is (consList xs ρ)) (Term.mkAppN (r.memberLeaf (V := V) c ψ)
        ((prefVarsAV (pre ψ).length (r.indices c ψ).length).take r.nP ++ prefVarsAV (r.indices c ψ).length 0))
        = app (r.carrierAt ψ (consList (xs.take r.nP) ρ) c) ((r.data (V := V)).tup ψ c is) := by
    intro is his
    have hil := his.length_eq
    rw [interp_mkAppN, foldl_app_map, List.map_append, List.map_take]
    have hpre : (prefVarsAV (pre ψ).length (r.indices c ψ).length).map (interp V (consList is (consList xs ρ))) = xs := by
      rw [← hil, ← consList_append]; exact interp_prefVarsAV hxl
    have his' : (prefVarsAV (r.indices c ψ).length 0).map (interp V (consList is (consList xs ρ))) = is := by
      have := interp_prefVarsAV (V := V) (xs := is) (bs := []) (ρ := consList xs ρ) hil
      simpa using this
    rw [hpre, his', ← memberLeaves c hc ψ, ← agrees]
    have hids : SpineFit (consList (xs.take r.nP) ρ) ((r.data (V := V)).IdsM c ψ) is := by
      rwa [BlockReading.data_IdsM shape]
    exact model.leaf c hc ψ ρ (xs.take r.nP) is hparams' hids
  constructor
  · intro h
    obtain ⟨is, zs', rfl, hi, hz⟩ := spineFit_append_inv h
    have hi' := (hidxTele is).mp hi
    obtain ⟨x, rfl⟩ : ∃ x, zs' = [x] := by
      match zs', hz with
      | [x], _ => exact ⟨x, rfl⟩
    refine ⟨is, x, rfl, hi', ?_⟩
    have hx := hz.1
    rw [hmajor is hi'] at hx
    exact hx
  · rintro ⟨is, x, rfl, hi, hx⟩
    refine ((hidxTele is).mpr hi).append ⟨?_, trivial⟩
    rw [hmajor is hi]
    exact hx

end Split

/-- The recursor tower whose recursor types are built from the block's members: the shared prefix, the members' stored index telescopes and carriers, and the motives' applications. -/
noncomputable def BlockReading.blockRecursorTower (r : BlockReading) (pre : (Name → Nat) → List Term)
    (minor : Nat → Nat → Nat) (level : (Name → Nat) → Nat)
    (minorBound : ∀ c, c < r.names.length → ∀ j, j < (r.ctors c).length → ∀ ψ,
      r.nP + r.names.length + minor c j < (pre ψ).length) :
    BlockRecursorTower r pre minor :=
  r.recursorTower (V := V) pre minor level (fun c ψ => r.recSuffix (V := V) pre c ψ)
    (fun c ψ => r.recConclusion pre c ψ) minorBound

section Family

variable {r : BlockReading} {pre : (Name → Nat) → List Term} {minor : Nat → Nat → Nat}
  {level : (Name → Nat) → Nat}
  {minorBound : ∀ c, c < r.names.length → ∀ j, j < (r.ctors c).length → ∀ ψ,
    r.nP + r.names.length + minor c j < (pre ψ).length}
  {acval : Name → (Name → Nat) → ConLeche.Term.Term} {cval : Name → (Name → Nat) → V}

/-- **The recursor spines split** into the shared prefix, the member's fitting indices and a carrier major. -/
theorem BlockReading.blockRecursor_split (shape : r.Shape)
    (agrees : ∀ n φ ρ, cval n φ = interp V ρ (acval n φ))
    (memberLeaves : ∀ c, c < r.names.length → ∀ ψ : Name → Nat,
      acval (r.names.getD c .anonymous) ψ = r.memberLeaf (V := V) c ψ)
    (model : BlockModelAtValuation cval r.names (r.data (V := V)))
    (prefixLength : ∀ ψ, r.nP + r.names.length ≤ (pre ψ).length)
    (preParams : ∀ ψ, (pre ψ).take r.nP = r.params ψ) (ψ : Name → Nat) (ρ : Nat → V) :
    ∀ c, c < r.names.length → ∀ ys,
      SpineFit ρ ((r.blockRecursorTower (V := V) pre minor level minorBound).domains c ψ) ys →
      (prefOf (pre ψ).length ys).length = (pre ψ).length ∧
      ys = prefOf (pre ψ).length ys ++ (idxOf (pre ψ).length ys ++ [majOf ys]) ∧
      (Sat V ((r.data (V := V)).params ψ).reverse (consList ((prefOf (pre ψ).length ys).take r.nP) ρ) ∧
        SpineFit ρ (pre ψ) (prefOf (pre ψ).length ys)) ∧
      (r.data (V := V)).tup ψ c (idxOf (pre ψ).length ys)
        ∈ˢ (r.data (V := V)).idx ψ (consList ((prefOf (pre ψ).length ys).take r.nP) ρ) c ∧
      majOf ys ∈ˢ app (lfpTuple ((r.data (V := V)).w ψ) (r.data (V := V)).N
        ((r.data (V := V)).idx ψ (consList ((prefOf (pre ψ).length ys).take r.nP) ρ))
        ((r.data (V := V)).Φ ψ (consList ((prefOf (pre ψ).length ys).take r.nP) ρ)) c)
        ((r.data (V := V)).tup ψ c (idxOf (pre ψ).length ys)) := by
  intro c hc ys h
  obtain ⟨xs, zs, rfl, hxs, hzs⟩ := spineFit_append_inv h
  have hxl := hxs.length_eq
  have hnP : r.nP ≤ xs.length := by have := prefixLength ψ; omega
  have hparams : SpineFit ρ (r.params ψ) (xs.take r.nP) := by
    rw [← preParams ψ]
    have hsplit := (spineFit_append_iff (σ := ρ) (A := (pre ψ).take r.nP) (B := (pre ψ).drop r.nP)
      (xs := xs.take r.nP) (ys := xs.drop r.nP) (by simp; omega)).mp
      (by rw [List.take_append_drop, List.take_append_drop]; exact hxs)
    exact hsplit.1
  obtain ⟨is, x, rfl, hi, hx⟩ :=
    (r.spineFit_recSuffix shape agrees memberLeaves model hc hxl hnP hparams zs).mp hzs
  have hparams' : SpineFit ρ ((r.data (V := V)).params ψ) (xs.take r.nP) := by
    rwa [BlockReading.data_params shape]
  rw [prefOf_split hxl, idxOf_split hxl, majOf_split]
  refine ⟨hxl, rfl, ⟨(r.data (V := V)).satOfSpine hparams', hxs⟩, ?_, hx⟩
  have hids : SpineFit (consList (xs.take r.nP) ρ) ((r.data (V := V)).IdsM c ψ) is := by
    rwa [BlockReading.data_IdsM shape]
  exact tupW_mem hids

/-- **The recursor's conclusion** reads the graph's bound: the member's motive applied to the indices and the major. -/
theorem BlockReading.blockRecursor_conclusion (shape : r.Shape)
    (agrees : ∀ n φ ρ, cval n φ = interp V ρ (acval n φ))
    (memberLeaves : ∀ c, c < r.names.length → ∀ ψ : Name → Nat,
      acval (r.names.getD c .anonymous) ψ = r.memberLeaf (V := V) c ψ)
    (model : BlockModelAtValuation cval r.names (r.data (V := V)))
    (prefixLength : ∀ ψ, r.nP + r.names.length ≤ (pre ψ).length)
    (preParams : ∀ ψ, (pre ψ).take r.nP = r.params ψ) (ψ : Name → Nat) (ρ : Nat → V) :
    ∀ c, c < r.names.length → ∀ ys,
      SpineFit ρ ((r.blockRecursorTower (V := V) pre minor level minorBound).domains c ψ) ys →
      (r.blockRecursorTower (V := V) pre minor level minorBound).bound ψ (prefOf (pre ψ).length ys)
        (tagged c ((r.data (V := V)).tup ψ c (idxOf (pre ψ).length ys)) (majOf ys))
        = interp V (consList ys ρ) ((r.blockRecursorTower (V := V) pre minor level minorBound).conclusion c ψ) := by
  intro c hc ys h
  obtain ⟨xs, zs, rfl, hxs, hzs⟩ := spineFit_append_inv h
  have hxl := hxs.length_eq
  have hnP : r.nP ≤ xs.length := by have := prefixLength ψ; omega
  have hparams : SpineFit ρ (r.params ψ) (xs.take r.nP) := by
    rw [← preParams ψ]
    have hsplit := (spineFit_append_iff (σ := ρ) (A := (pre ψ).take r.nP) (B := (pre ψ).drop r.nP)
      (xs := xs.take r.nP) (ys := xs.drop r.nP) (by simp; omega)).mp
      (by rw [List.take_append_drop, List.take_append_drop]; exact hxs)
    exact hsplit.1
  obtain ⟨is, x, rfl, hi, hx⟩ :=
    (r.spineFit_recSuffix shape agrees memberLeaves model hc hxl hnP hparams zs).mp hzs
  have hparams' : SpineFit ρ ((r.data (V := V)).params ψ) (xs.take r.nP) := by
    rwa [BlockReading.data_params shape]
  rw [prefOf_split hxl, idxOf_split hxl, majOf_split,
    BlockRecursorTower.bound_tup _ shape model ((r.data (V := V)).satOfSpine hparams') hc hi]
  have hil := hi.length_eq
  show _ = interp V _ (r.recConclusion pre c ψ)
  unfold BlockReading.recConclusion
  rw [interp_mkAppN, foldl_app_map, List.map_append, List.map_cons, List.map_nil]
  have his : (prefVarsAV (r.indices c ψ).length 1).map (interp V (consList (xs ++ (is ++ [x])) ρ)) = is := by
    have := interp_prefVarsAV (V := V) (xs := is) (bs := [x]) (ρ := consList xs ρ) hil
    simpa [consList_append] using this
  have hmaj : interp V (consList (xs ++ (is ++ [x])) ρ) (.bvar 0) = x := by
    simp [interp_bvar, consList_append]
  have hmot : interp V (consList (xs ++ (is ++ [x])) ρ)
      (.bvar ((r.indices c ψ).length + (pre ψ).length - (r.nP + c))) = xs.getD (r.nP + c) pt := by
    have hlt : r.nP + c < xs.length := by have := prefixLength ψ; omega
    rw [interp_bvar, consList_getD_of_lt _ _ _ (by simp; omega), List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
    congr 2
    simp; omega
  rw [his, hmaj, hmot]

/-- **A constructor's own prefix, result indices and injection fit its recursor type.** -/
theorem BlockReading.blockRecursor_ruleFit (shape : r.Shape)
    (agrees : ∀ n φ ρ, cval n φ = interp V ρ (acval n φ))
    (memberLeaves : ∀ c, c < r.names.length → ∀ ψ : Name → Nat,
      acval (r.names.getD c .anonymous) ψ = r.memberLeaf (V := V) c ψ)
    (model : BlockModelAtValuation cval r.names (r.data (V := V)))
    (prefixLength : ∀ ψ, r.nP + r.names.length ≤ (pre ψ).length)
    (preParams : ∀ ψ, (pre ψ).take r.nP = r.params ψ) (ψ : Name → Nat) (ρ : Nat → V) :
    ∀ c, c < r.names.length → ∀ j, j < (r.ctors c).length → ∀ xs fs : List V,
      SpineFit ρ (pre ψ) xs → SpineFit (consList (xs.take r.nP) ρ) (r.fields c j ψ) fs →
      SpineFit ρ ((r.blockRecursorTower (V := V) pre minor level minorBound).domains c ψ)
        (xs ++ ((r.results c j ψ).map (interp V (consList fs (consList (xs.take r.nP) ρ))) ++
          [(r.data (V := V)).inj ψ c j fs])) := by
  intro c hc j hj xs fs hp hf
  have hxl := hp.length_eq
  have hnP : r.nP ≤ xs.length := by have := prefixLength ψ; omega
  have hparams : SpineFit ρ (r.params ψ) (xs.take r.nP) := by
    rw [← preParams ψ]
    have hsplit := (spineFit_append_iff (σ := ρ) (A := (pre ψ).take r.nP) (B := (pre ψ).drop r.nP)
      (xs := xs.take r.nP) (ys := xs.drop r.nP) (by simp; omega)).mp
      (by rw [List.take_append_drop, List.take_append_drop]; exact hp)
    exact hsplit.1
  have hparams' : SpineFit ρ ((r.data (V := V)).params ψ) (xs.take r.nP) := by
    rwa [BlockReading.data_params shape]
  have hs := (r.data (V := V)).satOfSpine hparams'
  refine (spineFit_append_iff hxl).mpr ⟨hp, ?_⟩
  refine (r.spineFit_recSuffix shape agrees memberLeaves model hc hxl hnP hparams _).mpr
    ⟨_, _, rfl, ?_, r.inj_mem_carrier shape model hs hc hj hf⟩
  have hf' : SpineFit (consList (xs.take r.nP) ρ) (((r.data (V := V)).Fss c ψ).getD j []) fs := by
    rwa [BlockReading.data_Fss shape hj]
  have hi := model.resIdxFit ψ _ hs c hc j hj fs hf'
  rwa [BlockReading.data_Ess hj, BlockReading.data_IdsM shape] at hi


/-- λ-towers over one telescope agree when their bodies agree at every fitting spine. -/
theorem lamTowerA_congr_fit : ∀ (Ds : List Term) (σ : Nat → V) (acc : List V)
    (g₁ g₂ : List V → (Nat → V) → V),
    (∀ zs, SpineFit σ Ds zs → g₁ (acc ++ zs) (consList zs σ) = g₂ (acc ++ zs) (consList zs σ)) →
    lamTowerA σ acc Ds g₁ = lamTowerA σ acc Ds g₂
  | [], σ, acc, g₁, g₂, hg => by simpa [lamTowerA] using hg [] trivial
  | D :: Ds, σ, acc, g₁, g₂, hg => by
    simp only [lamTowerA]
    refine lamV_congr fun x hx => lamTowerA_congr_fit Ds (cons x σ) (acc ++ [x]) g₁ g₂ fun zs hzs => ?_
    simpa using hg (x :: zs) ⟨hx, hzs⟩

/-- **The graph's hypotheses are the recursor tower's** at the graph family's candidate: each recursive call is a predecessor of its decoding, where the graph is the kit's recursor, and its spine fits its target's recursor type, where the candidate folds to the same kit value. -/
theorem BlockReading.blockRecursor_graphHypotheses {ψ : Name → Nat} {ρ : Nat → V} (shape : r.Shape)
    (positive : r.PositiveShape) (holeGraded : r.HoleFieldsGraded (V := V))
    (agrees : ∀ n φ ρ, cval n φ = interp V ρ (acval n φ))
    (memberLeaves : ∀ c, c < r.names.length → ∀ ψ : Name → Nat,
      acval (r.names.getD c .anonymous) ψ = r.memberLeaf (V := V) c ψ)
    (model : BlockModelAtValuation cval r.names (r.data (V := V)))
    (prefixLength : ∀ ψ, r.nP + r.names.length ≤ (pre ψ).length)
    (preParams : ∀ ψ, (pre ψ).take r.nP = r.params ψ)
    (F : BlockRecursorFamily (r.blockRecursorTower (V := V) pre minor level minorBound) ψ ρ)
    (hih : F.ihGraph = (r.blockRecursorTower (V := V) pre minor level minorBound).ihGraph ψ ρ) :
    ∀ c, c < r.names.length → ∀ j, j < (r.ctors c).length → ∀ xs fs : List V,
      SpineFit ρ (pre ψ) xs → SpineFit (consList (xs.take r.nP) ρ) (r.fields c j ψ) fs →
      F.ihGraph xs (c, j, fs)
        (graph (fun z => ((F.data model).kit xs).recAt z) (((F.data model).kit xs).pred (c, j, fs)))
        = ((r.blockRecursorTower (V := V) pre minor level minorBound).hypotheses c j ψ).map
            (interp V (consList (xs ++ fs) (chainFrame r.names.length (famCandG (F.data model)) ρ))) := by
  intro c hc j hj xs fs hp hf
  have hxl := hp.length_eq
  have hnP : r.nP ≤ xs.length := by have := prefixLength ψ; omega
  have hparams : SpineFit ρ (r.params ψ) (xs.take r.nP) := by
    rw [← preParams ψ]
    have hsplit := (spineFit_append_iff (σ := ρ) (A := (pre ψ).take r.nP) (B := (pre ψ).drop r.nP)
      (xs := xs.take r.nP) (ys := xs.drop r.nP) (by simp; omega)).mp
      (by rw [List.take_append_drop, List.take_append_drop]; exact hp)
    exact hsplit.1
  have hparams' : SpineFit ρ ((r.data (V := V)).params ψ) (xs.take r.nP) := by
    rwa [BlockReading.data_params shape]
  have hs := (r.data (V := V)).satOfSpine hparams'
  have hs' : Sat V (r.params ψ).reverse (consList (xs.take r.nP) ρ) := by
    rwa [BlockReading.data_params shape] at hs
  rw [hih]
  refine Eq.trans ?_ (recursorTower_hypothesesRead (V := V) (suffix := fun c ψ => r.recSuffix (V := V) pre c ψ)
    (conclusion := fun c ψ => r.recConclusion pre c ψ) (level := level) (minorBound := minorBound)
    shape positive ψ ρ _ hc hj xs fs hp hf).symm
  show List.map _ (r.recursiveOf ψ c j) = List.map _ (r.recursiveOf ψ c j)
  refine List.map_congr_left fun rf hrf => ?_
  obtain ⟨htgt, hfield⟩ := ((r.recursiveOf_spec ψ c j).2 rf).mp hrf
  -- the decoding hole-fits the carrier at its result tuple
  have hf' : SpineFit (consList (xs.take r.nP) ρ) (((r.data (V := V)).Fss c ψ).getD j []) fs := by
    rwa [BlockReading.data_Fss shape hj]
  have hi := model.resIdxFit ψ _ hs c hc j hj fs hf'
  rw [BlockReading.data_Ess hj] at hi
  have ht : (r.data (V := V)).tup ψ c ((r.results c j ψ).map (interp V (consList fs (consList (xs.take r.nP) ρ))))
      ∈ˢ (r.data (V := V)).idx ψ (consList (xs.take r.nP) ρ) c := tupW_mem hi
  have hhole := (model.carrier ψ _ hs c hc _ ht j fs).mpr (r.storedFit_result shape model hs hc hj hf)
  refine lamTowerA_congr_fit _ _ _ _ _ fun zs hzs => ?_
  simp only [List.nil_append]
  obtain ⟨hfitI, hx⟩ := r.recursiveCall_fits shape positive holeGraded hs' (lfpTuple_mem _ _ _ _) hc hhole
    htgt hfield hzs
  -- the call is a predecessor, where the graph is the kit's recursor
  have hmem : tagged rf.target (tupW (r.indexSort rf.target ψ)
        (rf.indices.map (interp V (consList zs (r.callFrame ψ (consList (xs.take r.nP) ρ) fs rf)))))
        (zs.foldl app (fs.getD rf.pos pt))
      ∈ˢ ((F.data model).kit xs).pred (c, j, fs) := by
    show _ ∈ˢ r.recPred ψ (consList (xs.take r.nP) ρ) (c, j, fs)
    have hids : SpineFit (consList (xs.take r.nP) ρ) ((r.data (V := V)).IdsM rf.target ψ)
        (rf.indices.map (interp V (consList zs (r.callFrame ψ (consList (xs.take r.nP) ρ) fs rf)))) := by
      rwa [BlockReading.data_IdsM shape]
    exact mem_sep.mpr ⟨tagged_mem_unionSet htgt (tupW_mem hids) hx, ⟨rf, htgt, hfield, zs, hzs, rfl⟩⟩
  rw [app_graph hmem]
  -- the candidate folds to the same kit value along the call's spine
  have hfitT : SpineFit ρ ((r.blockRecursorTower (V := V) pre minor level minorBound).domains rf.target ψ)
      (xs ++ (rf.indices.map (interp V (consList zs (r.callFrame ψ (consList (xs.take r.nP) ρ) fs rf))) ++
        [zs.foldl app (fs.getD rf.pos pt)])) :=
    (spineFit_append_iff hxl).mpr ⟨hp,
      (r.spineFit_recSuffix shape agrees memberLeaves model htgt hxl hnP hparams _).mpr ⟨_, _, rfl, hfitI, hx⟩⟩
  have hfold := famCandG_fold (F.data model) (c := rf.target) hxl hfitT
  simp only [List.append_assoc] at hfold ⊢
  rw [hfold]
  rfl

/-- **The package matching of the block's recursor tower**: all six matching facts for any graph family whose induction hypotheses are the tower's graph lookups. -/
theorem BlockReading.blockRecursorMatching {ψ : Name → Nat} {ρ : Nat → V} (shape : r.Shape)
    (positive : r.PositiveShape) (holeGraded : r.HoleFieldsGraded (V := V))
    (agrees : ∀ n φ ρ, cval n φ = interp V ρ (acval n φ))
    (memberLeaves : ∀ c, c < r.names.length → ∀ ψ : Name → Nat,
      acval (r.names.getD c .anonymous) ψ = r.memberLeaf (V := V) c ψ)
    (constructorLeaves : ∀ c, c < r.names.length → ∀ (j : Nat) (cA : ConstantVal × Nat),
      (r.ctors c)[j]? = some cA → ∀ ψ : Name → Nat, acval cA.1.name ψ = r.constructorLeaf (V := V) c j ψ)
    (model : BlockModelAtValuation cval r.names (r.data (V := V)))
    (prefixLength : ∀ ψ, r.nP + r.names.length ≤ (pre ψ).length)
    (preParams : ∀ ψ, (pre ψ).take r.nP = r.params ψ)
    (F : BlockRecursorFamily (r.blockRecursorTower (V := V) pre minor level minorBound) ψ ρ)
    (hih : F.ihGraph = (r.blockRecursorTower (V := V) pre minor level minorBound).ihGraph ψ ρ) :
    BlockRecursorMatching model F where
  ruleSpines a _ hc _ hj xs fs hxl := recursorTower_ruleSpines ψ ρ a hc hj xs fs hxl
  indicesRead a _ hc _ hj xs fs hp hf := recursorTower_indicesRead ψ ρ a hc hj xs fs hp hf
  constructorRead a _ hc _ hj xs fs hp hf :=
    recursorTower_constructorRead shape agrees constructorLeaves model preParams ψ ρ a hc hj xs fs hp hf
  hypothesesRead a _ hc _ hj xs fs hp hf := recursorTower_hypothesesRead shape positive ψ ρ a hc hj xs fs hp hf
  ruleFit := r.blockRecursor_ruleFit shape agrees memberLeaves model prefixLength preParams ψ ρ
  graphHypotheses := r.blockRecursor_graphHypotheses shape positive holeGraded agrees memberLeaves model
    prefixLength preParams F hih

end Family

end Kernel.Proof.ModelConstruction
