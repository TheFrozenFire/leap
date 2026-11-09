import Proof.Spec.BlockPackageModel
import ConLeche.Semantics.Tower.BlockRecTower
import ConLeche.SetModel.UnionRec
import Proof.Spec.BlockAccessibility
import ConLeche.Model.Env.LfpAcc
import ConLeche.Model.Env.BlockLfpTup

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.SetTheory.Tower

universe v

/-- A recursive field of a constructor: its position, its target member, and its hole field's argument domains and index readings, the positive shape `Π args. hole_target indices`. -/
structure RecursiveField where
  pos : Nat
  target : Nat
  args : List Term
  indices : List Term

/-- A recursive field's hole field: the Π over its argument domains of its target's hole, below the arguments and the earlier fields, applied to its indices. -/
def RecursiveField.holeField (k : Nat) (rf : RecursiveField) : Term :=
  mkPisAV rf.args (Term.mkAppN (.bvar (rf.args.length + rf.pos + (k - 1 - rf.target))) rf.indices)

/-- `rfs` are a constructor's recursive fields, in field order: exactly the fields whose hole field has the positive hole shape. -/
def BlockReading.RecursiveFieldsOf (r : BlockReading) (ψ : Name → Nat) (c j : Nat)
    (rfs : List RecursiveField) : Prop :=
  rfs.Pairwise (fun a b => a.pos < b.pos) ∧
  ∀ rf, rf ∈ rfs ↔ rf.target < r.names.length ∧
    (r.holeFields c j ψ)[rf.pos]? = some (rf.holeField r.names.length)

variable {V : Type v} [SetTheory V]

/-- The frame a recursive field's argument domains and indices read at: the constructor's earlier fields below the hole frame of the carrier at the parameter frame `ρp`. They mention no hole. -/
noncomputable def BlockReading.callFrame (r : BlockReading) (ψ : Name → Nat) (ρp : Nat → V) (fs : List V)
    (rf : RecursiveField) : Nat → V :=
  consList (fs.take rf.pos) ((r.data (V := V)).toLfp.frame ψ ρp ((r.data (V := V)).toLfp.carrier ψ ρp))

/-- **A recursive call of a decoding** `(c, j, fs)` at the parameter frame `ρp`: a recursive field of member `c`'s constructor `j`, applied to arguments fitting its argument domains, tagged with its target member and the index tuple of its indices at those arguments. -/
def BlockReading.RecursiveCall (r : BlockReading) (ψ : Name → Nat) (ρp : Nat → V) (e : Nat × Nat × List V)
    (v : V) : Prop :=
  ∃ rf : RecursiveField, rf.target < r.names.length ∧
    (r.holeFields e.1 e.2.1 ψ)[rf.pos]? = some (rf.holeField r.names.length) ∧
    ∃ args : List V, SpineFit (r.callFrame ψ ρp e.2.2 rf) rf.args args ∧
      v = tagged rf.target
        (tupW (r.indexSort rf.target ψ) (rf.indices.map (interp V (consList args (r.callFrame ψ ρp e.2.2 rf)))))
        (args.foldl SetTheory.app (e.2.2.getD rf.pos pt))

/-- The value of a recursive field's induction hypothesis: the λ-tower over its argument domains of its target recursor applied to the prefix `xs`, the field's indices and the field applied to the arguments. -/
noncomputable def BlockReading.ihValue (r : BlockReading) (ψ : Name → Nat) (ρ : Nat → V)
    (recLeaf : Nat → (Name → Nat) → Term) (xs fs : List V) (rf : RecursiveField) : V :=
  lamTowerA (r.callFrame ψ (consList (xs.take r.nP) ρ) fs rf) [] rf.args
    fun args σ => (xs ++ rf.indices.map (interp V σ) ++ [args.foldl SetTheory.app (fs.getD rf.pos pt)]).foldl
      SetTheory.app (interp V ρ (recLeaf rf.target ψ))

/-- **(MCR) The recursor ι law**, the form MCB's `RecFires` step consumes. `pre ψ` is the recursors' shared prefix telescope (parameters, motives, minors) read from the generated package, and `minor c j` is the position among the minors of member `c`'s constructor `j`. At every prefix fitting `pre` and fields fitting the constructor's stored fields at its parameters, member `c`'s recursor leaf applied to the prefix, the constructor's result indices and its injection is the constructor's minor applied to the fields and the induction hypotheses' values. -/
def BlockReading.RecursorIota (r : BlockReading) (pre : (Name → Nat) → List Term) (minor : Nat → Nat → Nat)
    (recLeaf : Nat → (Name → Nat) → Term) : Prop :=
  ∀ (ψ : Name → Nat) (ρ : Nat → V) c, c < r.names.length → ∀ j, j < (r.ctors c).length →
    ∀ rfs, r.RecursiveFieldsOf ψ c j rfs → ∀ xs fs : List V, SpineFit ρ (pre ψ) xs →
    SpineFit (consList (xs.take r.nP) ρ) (r.fields c j ψ) fs →
    (xs ++ (r.results c j ψ).map (interp V (consList fs (consList (xs.take r.nP) ρ))) ++
        [(r.data (V := V)).inj ψ c j fs]).foldl SetTheory.app (interp V ρ (recLeaf c ψ))
      = (fs ++ rfs.map (r.ihValue ψ ρ recLeaf xs fs)).foldl SetTheory.app
          (xs.getD (r.nP + r.names.length + minor c j) pt)

/-! ## Support of recursive calls -/

/-- The positions `P` seen below `n` binders. -/
def shiftPs : Nat → (Nat → Prop) → Nat → Prop
  | 0, P => P
  | n + 1, P => shiftP (shiftPs n P)

theorem shiftPs_add (P : Nat → Prop) : ∀ (n m : Nat), shiftPs n P (n + m) ↔ P m
  | 0, m => by simp [shiftPs]
  | n + 1, m => by
    show shiftP (shiftPs n P) (n + 1 + m) ↔ P m
    rw [show n + 1 + m = (n + m) + 1 by omega]
    exact shiftPs_add P n m

theorem shiftPs_shiftP (P : Nat → Prop) : ∀ n, shiftPs n (shiftP P) = shiftPs (n + 1) P
  | 0 => rfl
  | n + 1 => by
    show shiftP (shiftPs n (shiftP P)) = shiftP (shiftPs (n + 1) P)
    rw [shiftPs_shiftP P n]

theorem shiftQs_shiftQ (Q : Nat → Nat → Prop) : ∀ n, shiftQs n (shiftQ Q) = shiftQs (n + 1) Q
  | 0 => rfl
  | n + 1 => by
    show shiftQ (shiftQs n (shiftQ Q)) = shiftQ (shiftQs (n + 1) Q)
    rw [shiftQs_shiftQ Q n]

/-- The head of an application spine. -/
def appHead : Term → Term
  | .app f _ => appHead f
  | t => t

/-- The arguments of an application spine. -/
def appArgs : Term → List Term
  | .app f a => appArgs f ++ [a]
  | _ => []

theorem appHead_mkAppN : ∀ (es : List Term) (f : Term), appHead (Term.mkAppN f es) = appHead f
  | [], _ => rfl
  | e :: es, f => (appHead_mkAppN es (.app f e)).trans rfl

theorem appArgs_mkAppN : ∀ (es : List Term) (f : Term), appArgs (Term.mkAppN f es) = appArgs f ++ es
  | [], f => by simp [Term.mkAppN]
  | e :: es, f => by
    rw [Term.mkAppN_cons, appArgs_mkAppN es (.app f e)]
    simp [appArgs]

theorem mkAppN_bvar_inj {h h' : Nat} {es es' : List Term}
    (heq : Term.mkAppN (.bvar h) es = Term.mkAppN (.bvar h') es') : h = h' ∧ es = es' := by
  have h1 := congrArg appHead heq
  have h2 := congrArg appArgs heq
  simp only [appHead_mkAppN, appArgs_mkAppN, appHead, appArgs, List.nil_append] at h1 h2
  exact ⟨Term.bvar.inj h1, h2⟩

theorem mkAppN_bvar_ne_pi {h : Nat} {es : List Term} {D B : Term} : Term.mkAppN (.bvar h) es ≠ .pi D B := by
  intro heq
  have := congrArg appHead heq
  simp [appHead_mkAppN, appHead] at this

/-- **Inverting a positive hole field**: its domains read no position of `P` along the telescope, its indices read none below the domains, and its hole is admitted at their count. -/
theorem HolePi.inv : ∀ (args : List Term) {P : Nat → Prop} {Q : Nat → Nat → Prop} {h : Nat} {es : List Term},
    HolePi P Q (mkPisAV args (Term.mkAppN (.bvar h) es)) →
    NoBVarTele P args ∧ (∀ e ∈ es, NoBVar (shiftPs args.length P) e) ∧ shiftQs args.length Q h es.length
  | [], P, Q, h, es, hp => by
    generalize hT : mkPisAV [] (Term.mkAppN (.bvar h) es) = T at hp
    cases hp with
    | hole hQ hes =>
      obtain ⟨rfl, rfl⟩ := mkAppN_bvar_inj hT.symm
      exact ⟨trivial, hes, hQ⟩
    | pi => exact (mkAppN_bvar_ne_pi hT).elim
  | D :: args, P, Q, h, es, hp => by
    generalize hT : mkPisAV (D :: args) (Term.mkAppN (.bvar h) es) = T at hp
    cases hp with
    | hole => exact absurd hT mkAppN_bvar_ne_pi.symm
    | pi hD hB =>
      simp only [mkPisAV, Term.pi.injEq] at hT
      obtain ⟨rfl, rfl⟩ := hT
      obtain ⟨htele, hes, hQ⟩ := HolePi.inv args hB
      refine ⟨⟨hD, htele⟩, fun e he => ?_, ?_⟩
      · have := hes e he
        rwa [shiftPs_shiftP] at this
      · rwa [shiftQs_shiftQ] at hQ

theorem noBVar_mkPisAV : ∀ (args : List Term) {P : Nat → Prop} {B : Term},
    NoBVar P (mkPisAV args B) → NoBVar (shiftPs args.length P) B
  | [], _, _, h => h
  | D :: args, P, B, h => by
    have := noBVar_mkPisAV args h.2
    rwa [shiftPs_shiftP] at this

theorem noBVar_mkAppN_head : ∀ (es : List Term) {P : Nat → Prop} {f : Term},
    NoBVar P (Term.mkAppN f es) → NoBVar P f
  | [], _, _, h => h
  | e :: es, _, f, h => (noBVar_mkAppN_head es (f := .app f e) h).1

omit [SetTheory V] in
theorem agreeOff_consList {P : Nat → Prop} {σ σ' : Nat → V} (h : AgreeOff P σ σ') :
    ∀ xs : List V, AgreeOff (shiftPs xs.length P) (consList xs σ) (consList xs σ') := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => exact h
  | append_singleton xs x ih =>
    rw [consList_append, consList_append]
    simp only [List.length_append, List.length_singleton]
    exact agreeOff_cons ih x

theorem spineFit_noBVarTele : ∀ (Ds : List Term) {P : Nat → Prop} {σ σ' : Nat → V} {xs : List V},
    NoBVarTele P Ds → AgreeOff P σ σ' → SpineFit σ Ds xs → SpineFit σ' Ds xs
  | [], _, _, _, [], _, _, _ => trivial
  | [], _, _, _, _ :: _, _, _, h => h.elim
  | _ :: _, _, _, _, [], _, _, h => h.elim
  | D :: Ds, P, σ, σ', x :: xs, ht, hag, ⟨hx, hrest⟩ =>
    ⟨by rw [← interp_congr_noBVar D ht.1 hag]; exact hx,
      spineFit_noBVarTele Ds ht.2 (agreeOff_cons hag x) hrest⟩

theorem spineFit_get : ∀ {Fs : List Term} {σ : Nat → V} {fs : List V} {i : Nat} {F : Term},
    SpineFit σ Fs fs → Fs[i]? = some F →
    i < fs.length ∧ fs.getD i pt ∈ˢ interp V (consList (fs.take i) σ) F
  | [], _, _, _, _, _, h => nomatch h
  | _ :: _, _, [], _, _, hs, _ => hs.elim
  | G :: Fs, σ, f :: fs, 0, F, hs, h => by
    obtain rfl := Option.some.inj h
    exact ⟨by simp, hs.1⟩
  | G :: Fs, σ, f :: fs, i + 1, F, hs, h => by
    obtain ⟨hlt, hm⟩ := spineFit_get hs.2 (by simpa using h)
    exact ⟨by simpa using hlt, by simpa using hm⟩

theorem fieldsOkB_get {w : Nat} : ∀ {Fs : List Term} {σ : Nat → V} {fs : List V} {i : Nat} {F : Term},
    FieldsOkB w σ Fs → SpineFit σ Fs fs → Fs[i]? = some F →
    WellDenoted V (consList (fs.take i) σ) F ∧ IsTy (interp V (consList (fs.take i) σ) F)
  | [], _, _, _, _, _, _, h => nomatch h
  | _ :: _, _, [], _, _, _, hs, _ => hs.elim
  | G :: Fs, σ, f :: fs, 0, F, hok, _, h => by
    obtain rfl := Option.some.inj h
    exact ⟨hok.1, hok.2.1⟩
  | G :: Fs, σ, f :: fs, i + 1, F, hok, hs, h => by
    have := fieldsOkB_get (hok.2.2.2 f hs.1) hs.2 (i := i) (by simpa using h)
    simpa using this

theorem mkPisAV_body_ty : ∀ (args : List Term) {σ : Nat → V} {B : Term} {xs : List V},
    WellDenoted V σ (mkPisAV args B) → IsTy (interp V σ (mkPisAV args B)) → SpineFit σ args xs →
    IsTy (interp V (consList xs σ) B)
  | [], _, _, [], _, hty, _ => hty
  | [], _, _, _ :: _, _, _, h => h.elim
  | _ :: _, _, _, [], _, _, h => h.elim
  | D :: args, σ, B, x :: xs, hwd, _, ⟨hx, hrest⟩ => by
    have h' := hwd
    simp only [mkPisAV] at h'
    rw [WellDenoted_pi] at h'
    exact mkPisAV_body_ty args (σ := cons x σ) (xs := xs) (h'.2.2.1 x hx) (h'.2.2.2 x hx) hrest

theorem holeFrame_agree (D : Model.LfpDatum V) (ψ : Name → Nat) (ρp X Y : Nat → V) (pre : List V) :
    AgreeOff (fun i => pre.length ≤ i ∧ i < pre.length + D.k)
      (consList pre (D.frame ψ ρp X)) (consList pre (D.frame ψ ρp Y)) := by
  intro i hi
  by_cases hlt : i < pre.length
  · rw [consList_getD_of_lt _ _ _ hlt, consList_getD_of_lt _ _ _ hlt]
  · obtain ⟨m, rfl⟩ : ∃ m, i = (m + D.k) + pre.length := ⟨i - pre.length - D.k, by omega⟩
    rw [consList_apply_add, consList_apply_add, Model.LfpDatum.frame_param, Model.LfpDatum.frame_param]

theorem shiftPs_mono {P Q : Nat → Prop} (h : ∀ i, Q i → P i) : ∀ n i, shiftPs n Q i → shiftPs n P i
  | 0, i, hq => h i hq
  | n + 1, i, hq => shiftP_mono (shiftPs_mono h n) i hq

theorem noBVarTele_mono : ∀ {Ds : List Term} {P Q : Nat → Prop}, (∀ i, Q i → P i) →
    NoBVarTele P Ds → NoBVarTele Q Ds
  | [], _, _, _, _ => trivial
  | _ :: Ds, _, _, h, ⟨hD, hDs⟩ => ⟨hD.mono h, noBVarTele_mono (Ds := Ds) (shiftP_mono h) hDs⟩

/-- **A positive recursive field mentions no hole** in its argument domains or indices, and has its target's index count. -/
theorem BlockReading.positive_holeField {r : BlockReading} (positive : r.PositiveShape) {ψ : Name → Nat}
    {c j : Nat} (hc : c < r.names.length) (hj : j < (r.ctors c).length) {rf : RecursiveField}
    (htgt : rf.target < r.names.length) (hfield : (r.holeFields c j ψ)[rf.pos]? = some (rf.holeField r.names.length)) :
    NoBVarTele (fun i => rf.pos ≤ i ∧ i < rf.pos + r.names.length) rf.args ∧
    (∀ e ∈ rf.indices, NoBVar (shiftPs rf.args.length (fun i => rf.pos ≤ i ∧ i < rf.pos + r.names.length)) e) ∧
    rf.indices.length = (r.indices rf.target ψ).length := by
  obtain ⟨ks, hks⟩ := positive
  have hh : rf.args.length + rf.pos + (r.names.length - 1 - rf.target)
      = rf.args.length + (rf.pos + (r.names.length - 1 - rf.target)) := by omega
  have hunread : unreadAt r.names.length (ks c j) rf.pos (rf.pos + (r.names.length - 1 - rf.target)) :=
    Or.inl ⟨by omega, by omega⟩
  have hholes : ∀ i, (rf.pos ≤ i ∧ i < rf.pos + r.names.length) → unreadAt r.names.length (ks c j) rf.pos i :=
    fun i h => Or.inl h
  have hshape := hks ψ c hc j hj rf.pos _ hfield
  unfold FieldShape at hshape
  cases hk : (ks c j).getD rf.pos false with
  | false =>
    rw [hk] at hshape
    have h1 := noBVar_mkAppN_head _ (noBVar_mkPisAV _ hshape)
    simp only [NoBVar] at h1
    rw [hh, shiftPs_add] at h1
    exact absurd hunread h1
  | true =>
    rw [hk] at hshape
    obtain ⟨htele, hes, hQ⟩ := HolePi.inv rf.args hshape
    rw [hh, shiftQs_add, shiftQs_add] at hQ
    obtain ⟨t', ht', heq, hlen⟩ := hQ
    obtain rfl : t' = rf.target := by omega
    exact ⟨noBVarTele_mono hholes htele, fun e he => (hes e he).mono (shiftPs_mono hholes rf.args.length), hlen⟩

/-- **A recursive call of a hole-fitting decoding fits its target**: a recursive field's value lies in its target's hole at the tuple's hole frame, its arguments and indices read alike at every hole frame, and its hole field's grading makes the indices fit the target's index telescope; the call lies in the tuple's target component at its index tuple. -/
theorem BlockReading.recursiveCall_fits {r : BlockReading} (shape : r.Shape) (positive : r.PositiveShape)
    (holeGraded : r.HoleFieldsGraded (V := V)) {ψ : Name → Nat} {ρp : Nat → V}
    (hs : Sat V (r.params ψ).reverse ρp) {X : Nat → V}
    (hX : InTupleSpace ((r.data (V := V)).w ψ) (r.data (V := V)).N ((r.data (V := V)).idx ψ ρp) X)
    {c : Nat} (hc : c < (r.data (V := V)).N) {t : V} {j : Nat} {fs : List V}
    (hfit : (r.data (V := V)).toLfp.HFits ψ ρp X t c j fs) {rf : RecursiveField}
    (htgt : rf.target < r.names.length) (hfield : (r.holeFields c j ψ)[rf.pos]? = some (rf.holeField r.names.length))
    {args : List V} (hargs : SpineFit (r.callFrame ψ ρp fs rf) rf.args args) :
    SpineFit ρp (r.indices rf.target ψ) (rf.indices.map (interp V (consList args (r.callFrame ψ ρp fs rf)))) ∧
      args.foldl app (fs.getD rf.pos pt) ∈ˢ app (X rf.target)
        (tupW (r.indexSort rf.target ψ) (rf.indices.map (interp V (consList args (r.callFrame ψ ρp fs rf))))) := by
  obtain ⟨hj, hsp, -⟩ := hfit
  have hc' : c < r.names.length := hc
  have hj' : j < (r.ctors c).length := hj
  have hsp' : SpineFit ((r.data (V := V)).toLfp.frame ψ ρp X) (r.holeFields c j ψ) fs := hsp
  obtain ⟨hpos, hmem⟩ := spineFit_get hsp' hfield
  obtain ⟨htele, hes, hlen⟩ := r.positive_holeField positive hc' hj' htgt hfield
  -- the frames at the carrier and at the tuple agree off the holes
  have hagree : AgreeOff (fun i => rf.pos ≤ i ∧ i < rf.pos + r.names.length) (r.callFrame ψ ρp fs rf)
      (consList (fs.take rf.pos) ((r.data (V := V)).toLfp.frame ψ ρp X)) := by
    have h0 := holeFrame_agree (r.data (V := V)).toLfp ψ ρp
      ((r.data (V := V)).toLfp.carrier ψ ρp) X (fs.take rf.pos)
    have : (fs.take rf.pos).length = rf.pos := by simp; omega
    rw [this] at h0
    exact h0
  have hargsX := spineFit_noBVarTele rf.args htele hagree hargs
  have happ := Model.foldl_app_mem_mkPisAV hargsX hmem
  have hok := (holeGraded ψ ρp hs X hX.toU c hc' j hj').1
  obtain ⟨hwd, hty⟩ := fieldsOkB_get hok hsp' hfield
  have hty' := mkPisAV_body_ty rf.args hwd hty hargsX
  have hidx : rf.indices.map (interp V (consList args (r.callFrame ψ ρp fs rf)))
      = rf.indices.map (interp V (consList args (consList (fs.take rf.pos)
          ((r.data (V := V)).toLfp.frame ψ ρp X)))) := by
    have hag := agreeOff_consList hagree args
    rw [hargs.length_eq] at hag
    exact List.map_congr_left fun e he => interp_congr_noBVar e (hes e he) hag
  -- the hole's value at the tuple
  have hhole : consList args (consList (fs.take rf.pos) ((r.data (V := V)).toLfp.frame ψ ρp X))
      (rf.args.length + rf.pos + (r.names.length - 1 - rf.target))
      = (r.data (V := V)).toLfp.holeVal ψ ρp X rf.target := by
    have hl : (fs.take rf.pos).length = rf.pos := by simp; omega
    rw [show rf.args.length + rf.pos + (r.names.length - 1 - rf.target)
        = ((r.names.length - 1 - rf.target) + (fs.take rf.pos).length) + args.length by
          rw [hl, hargs.length_eq]; omega,
      consList_apply_add, consList_apply_add]
    exact Model.LfpDatum.frame_hole htgt
  rw [interp_mkAppN, foldl_app_map, interp_bvar, hhole] at happ hty'
  have hlenE : (rf.indices.map (interp V (consList args (consList (fs.take rf.pos)
      ((r.data (V := V)).toLfp.frame ψ ρp X))))).length = ((r.data (V := V)).toLfp.ids rf.target ψ).length := by
    rw [List.length_map, hlen]
    show _ = ((r.data (V := V)).IdsM rf.target ψ).length
    rw [data_IdsM shape]
  unfold Model.LfpDatum.holeVal at happ hty'
  rcases Model.holeFam_foldl_full _ hlenE with ⟨hfitI, hval⟩ | ⟨-, hval | hval⟩
  · rw [hval] at happ
    rw [hidx]
    refine ⟨?_, happ⟩
    rw [← data_IdsM (V := V) shape]
    exact hfitI
  · rw [hval] at happ
    exact absurd happ (not_mem_empty _)
  · rw [hval] at hty'
    exact absurd rfl hty'.ne_pt

/-- **Recursive calls are occurrences of every tuple at which their constructor hole-fits.** -/
theorem BlockReading.recursiveCall_supported {r : BlockReading} (shape : r.Shape) (positive : r.PositiveShape)
    (holeGraded : r.HoleFieldsGraded (V := V)) {ψ : Name → Nat} {ρp : Nat → V}
    (hs : Sat V (r.params ψ).reverse ρp) :
    ∀ X, InTupleSpace ((r.data (V := V)).w ψ) (r.data (V := V)).N ((r.data (V := V)).idx ψ ρp) X →
    ∀ c, c < (r.data (V := V)).N → ∀ t, t ∈ˢ (r.data (V := V)).idx ψ ρp c → ∀ j fs,
      (r.data (V := V)).toLfp.HFits ψ ρp X t c j fs → ∀ u, r.RecursiveCall ψ ρp (c, j, fs) u →
      ∃ m i x, InTup (r.data (V := V)).N ((r.data (V := V)).idx ψ ρp) X (m, i, x) ∧ u = tagged m i x := by
  intro X hX c hc _ _ j fs hfit u hu
  obtain ⟨rf, htgt, hfield, args, hargs, rfl⟩ := hu
  obtain ⟨hfitI, hx⟩ := r.recursiveCall_fits shape positive holeGraded hs hX hc hfit htgt hfield hargs
  have hids : SpineFit ρp ((r.data (V := V)).IdsM rf.target ψ)
      (rf.indices.map (interp V (consList args (r.callFrame ψ ρp fs rf)))) := by
    rwa [data_IdsM shape]
  exact ⟨rf.target, _, _, ⟨htgt, tupW_mem hids, hx⟩, rfl⟩

end Kernel.Proof.ModelConstruction
