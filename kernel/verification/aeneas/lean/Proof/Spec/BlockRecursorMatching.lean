import Proof.Spec.BlockRecursorFamily
import Proof.Spec.BlockRuleReading

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction
open Model Semantics ConLeche.Term

universe v
variable {V : Type v} [SetTheory V]

/-- **The generated recursive calls are supported** at every fitting parameter frame: the graph's `supported` field for `recPred`. -/
theorem BlockReading.recPred_supported {r : BlockReading} (shape : r.Shape) (positive : r.PositiveShape)
    (holeGraded : r.HoleFieldsGraded (V := V)) {ψ : Name → Nat} {ρp : Nat → V} :
    Sat V ((r.data (V := V)).params ψ).reverse ρp →
      BlockRecursorSupported (r.data (V := V)) ψ ρp (r.recPred ψ ρp) := by
  intro hs X hX c hc t ht j fs hfit u hu
  rw [BlockReading.data_params shape] at hs
  exact r.recursiveCall_supported shape positive holeGraded hs X hX c hc t ht j fs hfit u (mem_sep.mp hu).2

/-! ## The recursive fields of a constructor -/

/-- A Π-tower's domains and residual. -/
def stripPisT : Term → List Term × Term
  | .pi D B => ((D :: (stripPisT B).1), (stripPisT B).2)
  | t => ([], t)

theorem mkPisAV_stripPisT : ∀ (T : Term), mkPisAV (stripPisT T).1 (stripPisT T).2 = T
  | .pi D B => by simp [stripPisT, mkPisAV, mkPisAV_stripPisT B]
  | .bvar _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ | .eqE _ _ | .fst _ | .snd _ | .prf => rfl

theorem stripPisT_mkPisAV : ∀ (args : List Term) (B : Term), (∀ D B', B ≠ .pi D B') →
    stripPisT (mkPisAV args B) = (args, B)
  | [], B, hB => by
    cases B <;> first | rfl | exact absurd rfl (hB _ _)
  | D :: args, B, hB => by simp [mkPisAV, stripPisT, stripPisT_mkPisAV args B hB]

theorem mkAppN_snoc : ∀ (es : List Term) (f a : Term), Term.mkAppN f (es ++ [a]) = .app (Term.mkAppN f es) a
  | [], _, _ => rfl
  | e :: es, f, a => mkAppN_snoc es (.app f e) a

theorem mkAppN_appHead_appArgs : ∀ (t : Term), Term.mkAppN (appHead t) (appArgs t) = t
  | .app f a => by
    simp only [appHead, appArgs]
    rw [mkAppN_snoc, mkAppN_appHead_appArgs f]
  | .bvar _ | .sort _ | .const _ _ | .pi _ _ | .lam _ _ | .letE _ _ | .eqE _ _ | .fst _ | .snd _ | .prf => rfl

/-- The recursive field a hole field at position `pos` is, when it has the positive hole shape: a Π-tower whose residual is a hole applied to indices. -/
def holeShape? (k pos : Nat) (T : Term) : Option RecursiveField :=
  match appHead (stripPisT T).2 with
  | .bvar h =>
    if (stripPisT T).1.length + pos ≤ h ∧ h < (stripPisT T).1.length + pos + k then
      some ⟨pos, k - 1 - (h - (stripPisT T).1.length - pos), (stripPisT T).1, appArgs (stripPisT T).2⟩
    else none
  | _ => none

theorem holeShape?_iff {k pos : Nat} {T : Term} {rf : RecursiveField} :
    holeShape? k pos T = some rf ↔ rf.pos = pos ∧ rf.target < k ∧ T = rf.holeField k := by
  constructor
  · intro h
    unfold holeShape? at h
    split at h
    · rename_i hh hhead
      split at h
      · rename_i hr
        obtain rfl := (Option.some.inj h).symm
        refine ⟨rfl, by dsimp only; omega, ?_⟩
        simp only [RecursiveField.holeField]
        conv => lhs; rw [← mkPisAV_stripPisT T, ← mkAppN_appHead_appArgs (stripPisT T).2, hhead]
        congr 3
        omega
      · exact nomatch h
    · exact nomatch h
  · rintro ⟨rfl, ht, rfl⟩
    have hstrip := stripPisT_mkPisAV rf.args
      (Term.mkAppN (.bvar (rf.args.length + rf.pos + (k - 1 - rf.target))) rf.indices)
      fun _ _ h => mkAppN_bvar_ne_pi h
    unfold holeShape?
    simp only [RecursiveField.holeField, hstrip, appHead_mkAppN, appHead, appArgs_mkAppN, appArgs,
      List.nil_append]
    obtain ⟨p, t, a, i⟩ := rf
    dsimp only at ht ⊢
    rw [ite_eq_left ⟨by omega, by omega⟩]
    congr 1
    simp only [RecursiveField.mk.injEq]
    exact ⟨trivial, by omega, trivial, trivial⟩

/-- A constructor's recursive fields, read off its hole fields. -/
def BlockReading.recursiveOf (r : BlockReading) (ψ : Name → Nat) (c j : Nat) : List RecursiveField :=
  (List.range (r.holeFields c j ψ).length).filterMap fun i =>
    ((r.holeFields c j ψ)[i]?).bind (holeShape? r.names.length i)

theorem BlockReading.recursiveOf_spec (r : BlockReading) (ψ : Name → Nat) (c j : Nat) :
    r.RecursiveFieldsOf ψ c j (r.recursiveOf ψ c j) := by
  refine ⟨?_, fun rf => ?_⟩
  · refine List.Pairwise.filterMap _ (fun {i i'} hii' rf hrf rf' hrf' => ?_) List.pairwise_lt_range
    obtain ⟨T, -, hT⟩ := Option.bind_eq_some_iff.mp hrf
    obtain ⟨T', -, hT'⟩ := Option.bind_eq_some_iff.mp hrf'
    rw [(holeShape?_iff.mp hT).1, (holeShape?_iff.mp hT').1]
    exact hii'
  · simp only [recursiveOf, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨i, -, hi⟩
      obtain ⟨T, hT, hsh⟩ := Option.bind_eq_some_iff.mp hi
      obtain ⟨rfl, ht, rfl⟩ := holeShape?_iff.mp hsh
      exact ⟨ht, hT⟩
    · rintro ⟨ht, hT⟩
      exact ⟨rf.pos, (List.getElem?_eq_some_iff.mp hT).1,
        Option.bind_eq_some_iff.mpr ⟨_, hT, holeShape?_iff.mpr ⟨rfl, ht, rfl⟩⟩⟩

/-! ## Re-indexing readings -/

/-- Re-index the free variables above the cut `k` by `f`. -/
def remapAV (f : Nat → Nat) (e : Term) (k : Nat) : Term := Term.substAV (fun j => .bvar (f j)) e k

theorem interp_remapAV (f : Nat → Nat) (e : Term) (k : Nat) (ρ : Nat → V) :
    interp V ρ (remapAV f e k) = interp V (fun i => if i < k then ρ i else ρ (k + f (i - k))) e := by
  rw [remapAV, interp_substAV]
  congr 1
  funext i
  simp only [substE]
  split
  · rfl
  · rw [interp_bvar]
    simp only [shiftE, Nat.not_lt_zero, ite_false]
    rw [Nat.add_comm]

/-- The stored readings' variables seen in a recursor rule: the parameters below the motives and minors, everything above them below the recursor chain too. -/
def storedToRule (nP nPre K : Nat) (j : Nat) : Nat :=
  if j < nP then j + (nPre - nP) else j + (nPre - nP) + K

/-- The hole layout's variables seen in a recursor rule below a recursive field's arguments: earlier fields among all fields, holes (never read) anywhere, parameters below the motives and minors, everything above below the recursor chain too. -/
def holeToRule (nP nPre K k nF pos : Nat) (j : Nat) : Nat :=
  if j < pos then nF - pos + j
  else if j < pos + k then 0
  else if j < pos + k + nP then nF + nPre - nP + (j - pos - k)
  else nF + nPre + K + (j - pos - k - nP)

/-- A recursive field's induction-hypothesis term in a recursor rule, below the prefix of length `nPre` and the `nF` fields: the λ over its re-indexed argument domains of its target's chain variable applied to the prefix, its re-indexed indices and the field applied to the arguments. -/
def hypothesisTerm (nP nPre K nF : Nat) (rf : RecursiveField) : Term :=
  mkLamsAV (rf.args.mapIdx fun m A => remapAV (holeToRule nP nPre K K nF rf.pos) A m)
    (Term.mkAppN (.bvar (rf.args.length + nF + nPre + (K - 1 - rf.target)))
      (prefVarsAV nPre (nF + rf.args.length) ++
        rf.indices.map (fun E => remapAV (holeToRule nP nPre K K nF rf.pos) E rf.args.length) ++
        [Term.mkAppN (.bvar (rf.args.length + nF - 1 - rf.pos)) (prefVarsAV rf.args.length 0)]))

/-- **The recursor tower of a block reading**: the constructor fields and result indices re-indexed below the shared prefix, the constructor application, and the induction hypotheses of the recursive fields read off the hole fields. The prefix, recursor types and minors' positions come from the generated package. -/
noncomputable def BlockReading.recursorTower (r : BlockReading) (pre : (Name → Nat) → List Term)
    (minor : Nat → Nat → Nat) (level : (Name → Nat) → Nat) (suffix : Nat → (Name → Nat) → List Term)
    (conclusion : Nat → (Name → Nat) → Term)
    (minorBound : ∀ c, c < r.names.length → ∀ j, j < (r.ctors c).length → ∀ ψ,
      r.nP + r.names.length + minor c j < (pre ψ).length) :
    BlockRecursorTower r pre minor where
  level := level
  suffix := suffix
  conclusion := conclusion
  fields c j ψ := (r.fields c j ψ).mapIdx fun i D =>
    remapAV (storedToRule r.nP (pre ψ).length r.names.length) D i
  indices c j ψ := (r.results c j ψ).map fun E =>
    remapAV (storedToRule r.nP (pre ψ).length r.names.length) E (r.fields c j ψ).length
  constructor c j ψ := Term.mkAppN (r.constructorLeaf (V := V) c j ψ)
    ((prefVarsAV (pre ψ).length (r.fields c j ψ).length).take r.nP ++ prefVarsAV (r.fields c j ψ).length 0)
  recursive c j ψ := r.recursiveOf ψ c j
  recursiveFields c _ j _ ψ := r.recursiveOf_spec ψ c j
  hypotheses c j ψ := (r.recursiveOf ψ c j).map
    (hypothesisTerm r.nP (pre ψ).length r.names.length (r.fields c j ψ).length)
  minorBound := minorBound
  fieldsLength c j ψ := by simp
  hypothesesLength c j ψ := by simp

/-! ## The rule spines, indices and constructor -/

theorem spineFit_append_iff {A B : List Term} {σ : Nat → V} {xs ys : List V} (hx : xs.length = A.length) :
    SpineFit σ (A ++ B) (xs ++ ys) ↔ SpineFit σ A xs ∧ SpineFit (consList xs σ) B ys := by
  constructor
  · intro h
    obtain ⟨as₁, as₂, he, h₁, h₂⟩ := spineFit_append_inv h
    obtain ⟨rfl, rfl⟩ := List.append_inj he.symm (hx.trans h₁.length_eq.symm).symm
    exact ⟨h₁, h₂⟩
  · exact fun ⟨h₁, h₂⟩ => h₁.append h₂

/-- A telescope lifted over `hs` below its own binders fits as the telescope at the frame without `hs`. -/
theorem spineFit_liftTele (hs : List V) (ρ : Nat → V) :
    ∀ (Ds : List Term) (ys xs : List V),
      SpineFit (consList ys (consList hs ρ)) (Ds.mapIdx fun l D => D.liftN hs.length (ys.length + l)) xs ↔
        SpineFit (consList ys ρ) Ds xs
  | [], _, [] => Iff.rfl
  | [], _, _ :: _ => Iff.rfl
  | _ :: _, _, [] => by simp [List.mapIdx_cons, SpineFit]
  | D :: Ds, ys, x :: xs => by
    simp only [List.mapIdx_cons, SpineFit, Nat.add_zero]
    rw [interp_liftN_consList2]
    have ih := spineFit_liftTele hs ρ Ds (ys ++ [x]) xs
    simp only [List.length_append, List.length_singleton, consList_append, consList_cons,
      consList_nil] at ih
    refine and_congr Iff.rfl ?_
    rw [← ih]
    simp only [Nat.add_assoc, Nat.add_comm 1]

/-- The frame a re-indexed reading is read at, below `ys`, is the frame `σS` when the re-indexing lands on `σS`'s values. -/
theorem remapFrame_eq {f : Nat → Nat} {σR σS : Nat → V} (hrel : ∀ m, σR (f m) = σS m) (ys : List V) :
    (fun i => if i < ys.length then consList ys σR i else consList ys σR (ys.length + f (i - ys.length)))
      = consList ys σS := by
  funext i
  split
  · rename_i hi
    rw [consList_getD_of_lt _ _ _ hi, consList_getD_of_lt _ _ _ hi]
  · rename_i hi
    rw [Nat.add_comm, consList_apply_add, hrel]
    obtain ⟨m, rfl⟩ : ∃ m, i = m + ys.length := ⟨i - ys.length, by omega⟩
    rw [consList_apply_add, Nat.add_sub_cancel]

/-- A re-indexed telescope fits as the original one at the frame its re-indexing lands on. -/
theorem spineFit_remapTele {f : Nat → Nat} {σR σS : Nat → V} (hrel : ∀ m, σR (f m) = σS m) :
    ∀ (Ds : List Term) (ys fs : List V),
      SpineFit (consList ys σR) (Ds.mapIdx fun l D => remapAV f D (ys.length + l)) fs ↔
        SpineFit (consList ys σS) Ds fs
  | [], _, [] => Iff.rfl
  | [], _, _ :: _ => Iff.rfl
  | _ :: _, _, [] => by simp [List.mapIdx_cons, SpineFit]
  | D :: Ds, ys, x :: xs => by
    simp only [List.mapIdx_cons, SpineFit, Nat.add_zero]
    rw [interp_remapAV, remapFrame_eq hrel]
    have ih := spineFit_remapTele hrel Ds (ys ++ [x]) xs
    simp only [List.length_append, List.length_singleton, consList_append, consList_cons,
      consList_nil] at ih
    refine and_congr Iff.rfl ?_
    rw [← ih]
    simp only [Nat.add_assoc, Nat.add_comm 1]

/-- The rule frame reads the stored parameters below the motives and minors, and the base above the recursor chain. -/
theorem storedToRule_frame {K nP : Nat} {xs : List V} {hs : List V} {ρ : Nat → V}
    (hhs : hs.length = K) (hnP : nP ≤ xs.length) :
    ∀ m, consList xs (consList hs ρ) (storedToRule nP xs.length K m) = consList (xs.take nP) ρ m := by
  intro m
  unfold storedToRule
  split
  · rename_i hm
    have hl : (xs.take nP).length = nP := by simp; omega
    rw [consList_getD_of_lt _ _ _ (by omega), consList_getD_of_lt _ _ _ (by omega), hl,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega)]
    congr 2
    omega
  · rename_i hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + nP := ⟨m - nP, by omega⟩
    have hl : (xs.take nP).length = nP := by simp; omega
    rw [show n + nP + (xs.length - nP) + K = (n + hs.length) + xs.length by omega, consList_apply_add,
      consList_apply_add]
    conv_rhs => rw [show n + nP = n + (xs.take nP).length by rw [hl]]
    rw [consList_apply_add]

section Tower

variable {r : BlockReading} {pre : (Name → Nat) → List Term} {minor : Nat → Nat → Nat}
  {level : (Name → Nat) → Nat} {suffix : Nat → (Name → Nat) → List Term}
  {conclusion : Nat → (Name → Nat) → Term}
  {minorBound : ∀ c, c < r.names.length → ∀ j, j < (r.ctors c).length → ∀ ψ,
    r.nP + r.names.length + minor c j < (pre ψ).length}

omit [SetTheory V] in
theorem chainFrame_eq (K : Nat) (a ρ : Nat → V) : chainFrame K a ρ = consList ((List.range K).map a) ρ := rfl

/-- **The rule spines**: the lifted prefix and re-indexed fields fit exactly the shared prefix and the stored constructor fields at its parameters. -/
theorem recursorTower_ruleSpines (ψ : Name → Nat) (ρ : Nat → V) (a : Nat → V) {c : Nat}
    (hc : c < r.names.length) {j : Nat} (hj : j < (r.ctors c).length) (xs fs : List V)
    (hxl : xs.length = (pre ψ).length) :
    SpineFit (chainFrame r.names.length a ρ)
        ((r.recursorTower (V := V) pre minor level suffix conclusion minorBound).rulePrefix ψ ++
          (r.recursorTower (V := V) pre minor level suffix conclusion minorBound).fields c j ψ) (xs ++ fs) ↔
      SpineFit ρ (pre ψ) xs ∧ SpineFit (consList (xs.take r.nP) ρ) (r.fields c j ψ) fs := by
  have hnP : r.nP ≤ xs.length := by have := minorBound c hc j hj ψ; omega
  have hlen : ((List.range r.names.length).map a).length = r.names.length := by simp
  rw [spineFit_append_iff (by rw [BlockRecursorTower.rulePrefix_length]; exact hxl)]
  refine and_congr ?_ ?_
  · have h := spineFit_liftTele ((List.range r.names.length).map a) ρ (pre ψ) [] xs
    simp only [List.length_nil, Nat.zero_add, consList_nil, hlen] at h
    rw [chainFrame_eq]
    exact h
  · have h := spineFit_remapTele (storedToRule_frame (ρ := ρ) (xs := xs) hlen hnP) (r.fields c j ψ) [] fs
    simp only [List.length_nil, Nat.zero_add, consList_nil] at h
    rw [chainFrame_eq]
    show SpineFit _ ((r.fields c j ψ).mapIdx fun i D =>
      remapAV (storedToRule r.nP (pre ψ).length r.names.length) D i) fs ↔ _
    rw [← hxl]
    exact h

/-- **The result indices**: the re-indexed result indices read the constructor's stored result indices. -/
theorem recursorTower_indicesRead (ψ : Name → Nat) (ρ : Nat → V) (a : Nat → V) {c : Nat}
    (hc : c < r.names.length) {j : Nat} (hj : j < (r.ctors c).length) (xs fs : List V)
    (hp : SpineFit ρ (pre ψ) xs) (hf : SpineFit (consList (xs.take r.nP) ρ) (r.fields c j ψ) fs) :
    ((r.recursorTower (V := V) pre minor level suffix conclusion minorBound).indices c j ψ).map
        (interp V (consList (xs ++ fs) (chainFrame r.names.length a ρ)))
      = (r.results c j ψ).map (interp V (consList fs (consList (xs.take r.nP) ρ))) := by
  have hxl := hp.length_eq
  have hnP : r.nP ≤ xs.length := by have := minorBound c hc j hj ψ; omega
  have hlen : ((List.range r.names.length).map a).length = r.names.length := by simp
  have hrel := storedToRule_frame (ρ := ρ) (xs := xs) hlen hnP
  show ((r.results c j ψ).map fun E =>
      remapAV (storedToRule r.nP (pre ψ).length r.names.length) E (r.fields c j ψ).length).map _ = _
  rw [List.map_map]
  refine List.map_congr_left fun E _ => ?_
  simp only [Function.comp]
  rw [interp_remapAV, chainFrame_eq, consList_append, ← hxl, ← hf.length_eq, remapFrame_eq hrel fs]

/-- **The constructor application**: the constructor's leaf applied to the prefix's parameters and the fields reads as the block's injection. -/
theorem recursorTower_constructorRead (shape : r.Shape) {acval : Name → (Name → Nat) → ConLeche.Term.Term}
    {cval : Name → (Name → Nat) → V} (agrees : ∀ n φ ρ, cval n φ = interp V ρ (acval n φ))
    (constructorLeaves : ∀ c, c < r.names.length → ∀ (j : Nat) (cA : ConstantVal × Nat),
      (r.ctors c)[j]? = some cA → ∀ ψ : Name → Nat, acval cA.1.name ψ = r.constructorLeaf (V := V) c j ψ)
    (model : BlockModelAtValuation cval r.names (r.data (V := V)))
    (preParams : ∀ ψ, (pre ψ).take r.nP = r.params ψ)
    (ψ : Name → Nat) (ρ : Nat → V) (a : Nat → V) {c : Nat}
    (hc : c < r.names.length) {j : Nat} (hj : j < (r.ctors c).length) (xs fs : List V)
    (hp : SpineFit ρ (pre ψ) xs) (hf : SpineFit (consList (xs.take r.nP) ρ) (r.fields c j ψ) fs) :
    interp V (consList (xs ++ fs) (chainFrame r.names.length a ρ))
        ((r.recursorTower (V := V) pre minor level suffix conclusion minorBound).constructor c j ψ)
      = (r.data (V := V)).inj ψ c j fs := by
  have hxl := hp.length_eq
  have hnP : r.nP ≤ xs.length := by have := minorBound c hc j hj ψ; omega
  obtain ⟨cA, hcA⟩ : ∃ cA, (r.ctors c)[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
  have hfl := hf.length_eq
  show interp V _ (Term.mkAppN (r.constructorLeaf (V := V) c j ψ)
    ((prefVarsAV (pre ψ).length (r.fields c j ψ).length).take r.nP ++ prefVarsAV (r.fields c j ψ).length 0)) = _
  rw [interp_mkAppN, foldl_app_map, List.map_append, List.map_take]
  have hpre : (prefVarsAV (pre ψ).length (r.fields c j ψ).length).map
      (interp V (consList (xs ++ fs) (chainFrame r.names.length a ρ))) = xs := by
    rw [← hfl]; exact interp_prefVarsAV hxl
  have hfs : (prefVarsAV (r.fields c j ψ).length 0).map
      (interp V (consList (xs ++ fs) (chainFrame r.names.length a ρ))) = fs := by
    have := interp_prefVarsAV (V := V) (xs := fs) (bs := []) (ρ := consList xs (chainFrame r.names.length a ρ))
      hfl
    simpa [consList_append] using this
  have hleaf : interp V (consList (xs ++ fs) (chainFrame r.names.length a ρ)) (r.constructorLeaf (V := V) c j ψ)
      = cval cA.1.name ψ := by
    rw [agrees cA.1.name ψ (consList (xs ++ fs) (chainFrame r.names.length a ρ)),
      constructorLeaves c hc j cA hcA ψ]
  rw [hpre, hfs, hleaf]
  · have hparams : SpineFit ρ ((r.data (V := V)).params ψ) (xs.take r.nP) := by
      rw [BlockReading.data_params shape, ← preParams ψ]
      have hsplit := (spineFit_append_iff (σ := ρ) (A := (pre ψ).take r.nP) (B := (pre ψ).drop r.nP)
        (xs := xs.take r.nP) (ys := xs.drop r.nP) (by simp; omega)).mp
        (by rw [List.take_append_drop, List.take_append_drop]; exact hp)
      exact hsplit.1
    have hfields : SpineFit (consList (xs.take r.nP) ρ) (((r.data (V := V)).Fss c ψ).getD j []) fs := by
      rw [BlockReading.data_Fss shape hj]; exact hf
    exact model.ctor c hc j cA hcA ψ ρ (xs.take r.nP) fs hparams hfields
end Tower

/-! ## The induction hypotheses -/

theorem interp_mkLamsAV_lamTowerA (b : Term) :
    ∀ (Ds : List Term) (ρ : Nat → V) (acc : List V),
      interp V ρ (mkLamsAV Ds b) = lamTowerA ρ acc Ds (fun _ σ => interp V σ b)
  | [], _, _ => rfl
  | D :: Ds, ρ, acc => by
    simp only [mkLamsAV, interp_lam, lamTowerA]
    congr 1
    funext x
    exact interp_mkLamsAV_lamTowerA b Ds (cons x ρ) (acc ++ [x])

/-- A re-indexed reading avoiding the positions `P` reads as the original where the re-indexing lands on the original frame off `P`. -/
theorem interp_remapAV_off {f : Nat → Nat} {P : Nat → Prop} {σR σS : Nat → V}
    (hag : ∀ m, ¬ P m → σR (f m) = σS m) (ys : List V) {D : Term} (hD : NoBVar (shiftPs ys.length P) D) :
    interp V (consList ys σR) (remapAV f D ys.length) = interp V (consList ys σS) D := by
  rw [interp_remapAV]
  refine interp_congr_noBVar D hD fun i hi => ?_
  split
  · rename_i hlt
    rw [consList_getD_of_lt _ _ _ hlt, consList_getD_of_lt _ _ _ hlt]
  · rename_i hge
    obtain ⟨m, rfl⟩ : ∃ m, i = ys.length + m := ⟨i - ys.length, by omega⟩
    rw [shiftPs_add] at hi
    rw [Nat.add_sub_cancel_left, Nat.add_comm ys.length (f m), consList_apply_add, hag m hi,
      Nat.add_comm, consList_apply_add]

/-- **A re-indexed λ-tower is the original tower** when its domains avoid `P`, its re-indexing lands on the original frame off `P`, and its bodies agree at every spine of the domains' length. -/
theorem lamTowerA_remap {f : Nat → Nat} {P : Nat → Prop} {σR σS : Nat → V}
    (hag : ∀ m, ¬ P m → σR (f m) = σS m) :
    ∀ (Ds : List Term) (ys acc : List V) (gR gS : List V → (Nat → V) → V),
      NoBVarTele (shiftPs ys.length P) Ds →
      (∀ zs : List V, zs.length = Ds.length →
        gR (acc ++ zs) (consList (ys ++ zs) σR) = gS (acc ++ zs) (consList (ys ++ zs) σS)) →
      lamTowerA (consList ys σR) acc (Ds.mapIdx fun l D => remapAV f D (ys.length + l)) gR
        = lamTowerA (consList ys σS) acc Ds gS
  | [], ys, acc, gR, gS, _, hg => by
    simpa [lamTowerA] using hg [] rfl
  | D :: Ds, ys, acc, gR, gS, ⟨hD, hDs⟩, hg => by
    simp only [List.mapIdx_cons, lamTowerA, Nat.add_zero]
    rw [interp_remapAV_off hag ys hD]
    congr 1
    funext x
    have ih := lamTowerA_remap hag Ds (ys ++ [x]) (acc ++ [x]) gR gS
      (by simpa [shiftPs] using hDs)
      (fun zs hzs => by
        simpa using hg (x :: zs) (by simp [hzs]))
    simp only [List.length_append, List.length_singleton, consList_append, consList_cons,
      consList_nil] at ih
    rw [← ih]
    simp only [Nat.add_assoc, Nat.add_comm 1]

/-- The rule frame reads the hole layout's earlier fields, parameters and base off the holes. -/
theorem holeToRule_frame {r : BlockReading} {ψ : Name → Nat} {ρ : Nat → V} {a : Nat → V}
    {xs fs : List V} {rf : RecursiveField}
    (hnP : r.nP ≤ xs.length) (hpos : rf.pos ≤ fs.length) :
    ∀ m, ¬ (rf.pos ≤ m ∧ m < rf.pos + r.names.length) →
      consList (xs ++ fs) (chainFrame r.names.length a ρ)
          (holeToRule r.nP xs.length r.names.length r.names.length fs.length rf.pos m)
        = r.callFrame ψ (consList (xs.take r.nP) ρ) fs rf m := by
  intro m hm
  have htl : (fs.take rf.pos).length = rf.pos := by simp; omega
  have hxl : (xs.take r.nP).length = r.nP := by simp; omega
  unfold holeToRule BlockReading.callFrame
  split
  · rename_i h1
    rw [consList_append, consList_getD_of_lt _ _ _ (by omega), consList_getD_of_lt _ _ _ (by omega), htl,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega)]
    congr 2
    omega
  · rename_i h1
    split
    · exact absurd ⟨by omega, by omega⟩ hm
    · rename_i h2
      obtain ⟨q, rfl⟩ : ∃ q, m = q + (r.names.length + rf.pos) := ⟨m - r.names.length - rf.pos, by omega⟩
      have hframe : consList (fs.take rf.pos) ((r.data (V := V)).toLfp.frame ψ (consList (xs.take r.nP) ρ)
          ((r.data (V := V)).toLfp.carrier ψ (consList (xs.take r.nP) ρ))) (q + (r.names.length + rf.pos))
          = consList (xs.take r.nP) ρ q := by
        rw [show q + (r.names.length + rf.pos) = (q + (r.data (V := V)).toLfp.k) + (fs.take rf.pos).length by
          rw [htl]; show _ = q + r.names.length + rf.pos; omega, consList_apply_add, Model.LfpDatum.frame_param]
      rw [hframe]
      split
      · rename_i h3
        rw [consList_append, show fs.length + xs.length - r.nP + (q + (r.names.length + rf.pos) - rf.pos -
            r.names.length) = (xs.length - r.nP + q) + fs.length by omega, consList_apply_add,
          consList_getD_of_lt _ _ _ (by omega), consList_getD_of_lt _ _ _ (by omega), hxl,
          List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega)]
        congr 2
        omega
      · rename_i h3
        obtain ⟨u, rfl⟩ : ∃ u, q = u + r.nP := ⟨q - r.nP, by omega⟩
        rw [show fs.length + xs.length + r.names.length + (u + r.nP + (r.names.length + rf.pos) - rf.pos -
            r.names.length - r.nP) = (u + ((List.range r.names.length).map a).length) + (xs ++ fs).length by
            rw [List.length_map, List.length_range, List.length_append]; omega,
          consList_apply_add, chainFrame_eq, consList_apply_add]
        conv_rhs => rw [show u + r.nP = u + (xs.take r.nP).length by rw [hxl]]
        rw [consList_apply_add]

/-- **The induction hypotheses**: each recursive field's hypothesis term reads as its induction hypothesis at any recursor tuple. -/
theorem recursorTower_hypothesesRead {r : BlockReading} {pre : (Name → Nat) → List Term}
    {minor : Nat → Nat → Nat} {level : (Name → Nat) → Nat} {suffix : Nat → (Name → Nat) → List Term}
    {conclusion : Nat → (Name → Nat) → Term}
    {minorBound : ∀ c, c < r.names.length → ∀ j, j < (r.ctors c).length → ∀ ψ,
      r.nP + r.names.length + minor c j < (pre ψ).length}
    (shape : r.Shape) (positive : r.PositiveShape) (ψ : Name → Nat) (ρ : Nat → V) (a : Nat → V) {c : Nat}
    (hc : c < r.names.length) {j : Nat} (hj : j < (r.ctors c).length) (xs fs : List V)
    (hp : SpineFit ρ (pre ψ) xs) (hf : SpineFit (consList (xs.take r.nP) ρ) (r.fields c j ψ) fs) :
    ((r.recursorTower (V := V) pre minor level suffix conclusion minorBound).hypotheses c j ψ).map
        (interp V (consList (xs ++ fs) (chainFrame r.names.length a ρ)))
      = ((r.recursorTower (V := V) pre minor level suffix conclusion minorBound).recursive c j ψ).map
          (r.ihAt ψ ρ a xs fs) := by
  have hxl := hp.length_eq
  have hfl := hf.length_eq
  have hnP : r.nP ≤ xs.length := by have := minorBound c hc j hj ψ; omega
  show ((r.recursiveOf ψ c j).map (hypothesisTerm r.nP (pre ψ).length r.names.length
    (r.fields c j ψ).length)).map _ = (r.recursiveOf ψ c j).map _
  rw [List.map_map]
  refine List.map_congr_left fun rf hrf => ?_
  obtain ⟨htgt, hfield⟩ := ((r.recursiveOf_spec ψ c j).2 rf).mp hrf
  have hpos : rf.pos < fs.length := by
    rw [hfl, ← shape.holeLen c j ψ hj]; exact (List.getElem?_eq_some_iff.mp hfield).1
  obtain ⟨htele, hes, -⟩ := r.positive_holeField positive hc hj htgt hfield
  have hag : ∀ m, ¬ (rf.pos ≤ m ∧ m < rf.pos + r.names.length) →
      consList (xs ++ fs) (chainFrame r.names.length a ρ)
          (holeToRule r.nP (pre ψ).length r.names.length r.names.length (r.fields c j ψ).length rf.pos m)
        = r.callFrame ψ (consList (xs.take r.nP) ρ) fs rf m := by
    rw [← hxl, ← hfl]
    exact holeToRule_frame hnP (Nat.le_of_lt hpos)
  simp only [Function.comp, hypothesisTerm, BlockReading.ihAt]
  rw [interp_mkLamsAV_lamTowerA _ _ _ []]
  have htower := lamTowerA_remap hag rf.args [] []
    (fun _ σ => interp V σ (Term.mkAppN (.bvar (rf.args.length + (r.fields c j ψ).length + (pre ψ).length +
      (r.names.length - 1 - rf.target)))
      (prefVarsAV (pre ψ).length ((r.fields c j ψ).length + rf.args.length) ++
        rf.indices.map (fun E => remapAV (holeToRule r.nP (pre ψ).length r.names.length r.names.length
          (r.fields c j ψ).length rf.pos) E rf.args.length) ++
        [Term.mkAppN (.bvar (rf.args.length + (r.fields c j ψ).length - 1 - rf.pos)) (prefVarsAV rf.args.length 0)])))
    (fun args σ => (xs ++ rf.indices.map (interp V σ) ++ [args.foldl app (fs.getD rf.pos pt)]).foldl app
      (a rf.target))
    (by simpa [shiftPs] using htele) ?_
  · simp only [List.length_nil, Nat.zero_add, consList_nil] at htower
    exact htower
  · intro zs hzs
    simp only [List.nil_append]
    rw [interp_mkAppN, foldl_app_map, List.map_append, List.map_append, List.map_cons, List.map_nil]
    -- the target recursor
    have hhead : interp V (consList zs (consList (xs ++ fs) (chainFrame r.names.length a ρ)))
        (.bvar (rf.args.length + (r.fields c j ψ).length + (pre ψ).length + (r.names.length - 1 - rf.target)))
        = a rf.target := by
      rw [interp_bvar, show rf.args.length + (r.fields c j ψ).length + (pre ψ).length +
          (r.names.length - 1 - rf.target) = ((r.names.length - 1 - rf.target) + (xs ++ fs).length) + zs.length by
          simp; omega, consList_apply_add, consList_apply_add, chainFrame_apply htgt]
    -- the prefix
    have hpre : (prefVarsAV (pre ψ).length ((r.fields c j ψ).length + rf.args.length)).map
        (interp V (consList zs (consList (xs ++ fs) (chainFrame r.names.length a ρ)))) = xs := by
      have := interp_prefVarsAV (V := V) (xs := xs) (bs := fs ++ zs)
        (ρ := chainFrame r.names.length a ρ) hxl
      rw [← List.append_assoc, consList_append] at this
      simpa [hfl, hzs] using this
    -- the indices
    have hidx : (rf.indices.map fun E => remapAV (holeToRule r.nP (pre ψ).length r.names.length
          r.names.length (r.fields c j ψ).length rf.pos) E rf.args.length).map
        (interp V (consList zs (consList (xs ++ fs) (chainFrame r.names.length a ρ))))
        = rf.indices.map (interp V (consList zs (r.callFrame ψ (consList (xs.take r.nP) ρ) fs rf))) := by
      rw [List.map_map]
      refine List.map_congr_left fun E hE => ?_
      have h := interp_remapAV_off (f := holeToRule r.nP (pre ψ).length r.names.length r.names.length
        (r.fields c j ψ).length rf.pos) hag zs (D := E)
        (by rw [hzs]; exact hes E hE)
      rw [← hzs]
      exact h
    -- the field applied to the arguments
    have hfield' : interp V (consList zs (consList (xs ++ fs) (chainFrame r.names.length a ρ)))
        (Term.mkAppN (.bvar (rf.args.length + (r.fields c j ψ).length - 1 - rf.pos)) (prefVarsAV rf.args.length 0))
        = zs.foldl app (fs.getD rf.pos pt) := by
      rw [interp_mkAppN, foldl_app_map]
      have hzs' : (prefVarsAV rf.args.length 0).map
          (interp V (consList zs (consList (xs ++ fs) (chainFrame r.names.length a ρ)))) = zs := by
        have := interp_prefVarsAV (V := V) (xs := zs) (bs := [])
          (ρ := consList (xs ++ fs) (chainFrame r.names.length a ρ)) hzs
        simpa using this
      rw [hzs', interp_bvar, show rf.args.length + (r.fields c j ψ).length - 1 - rf.pos
          = ((r.fields c j ψ).length - 1 - rf.pos) + zs.length by omega, consList_apply_add, consList_append,
        consList_getD_of_lt _ _ _ (by omega), hfl]
      congr 2
      omega
    rw [hhead, hpre, hidx, hfield']

end Kernel.Proof.ModelConstruction
