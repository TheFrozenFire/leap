import Proof.Spec.BlockRuleIhMatch

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify
open Kernel.Proof.Inductive (Local GeneratedPackage Constructor ConstructorView Minor Recursion renameLocals
  mentionsLocal recursiveCall ClassificationAgreement bindLambda rename_closed)

universe v

/-- An expression mentioning no local has no free locals. -/
theorem hasFvar_false_of_mentions : ∀ (e : ConLeche.Expr), (∀ y, mentionsLocal y e = false) → e.hasFvar = false
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar i _, h => by have := h i; simp [mentionsLocal] at this
  | .app a c, h | .lam a c, h | .forallE a c, h => by
    simp only [ConLeche.Expr.hasFvar, Bool.or_eq_false_iff]
    refine ⟨hasFvar_false_of_mentions a fun y => ?_, hasFvar_false_of_mentions c fun y => ?_⟩ <;>
    · have := h y; simp only [mentionsLocal, Bool.or_eq_false_iff] at this; tauto
  | .letE a v c, h => by
    simp only [ConLeche.Expr.hasFvar, Bool.or_eq_false_iff]
    refine ⟨⟨hasFvar_false_of_mentions a fun y => ?_, hasFvar_false_of_mentions v fun y => ?_⟩,
      hasFvar_false_of_mentions c fun y => ?_⟩ <;>
    · have := h y; simp only [mentionsLocal, Bool.or_eq_false_iff] at this; tauto
  | .proj _ _ e, h => hasFvar_false_of_mentions e fun y => by have := h y; simpa [mentionsLocal] using this

/-- A hole field without the hole shape reads no hole at its position. -/
theorem holeShape?_none_of_fieldShape {k : Nat} {Q : Nat → Nat → Prop} {kinds : List Bool} {i : Nat} {T : Term}
    (hshape : FieldShape k Q kinds i T) (hk : kinds.getD i false = false) : holeShape? k i T = none := by
  cases h : holeShape? k i T with
  | none => rfl
  | some rf =>
    obtain ⟨rfl, htgt, rfl⟩ := holeShape?_iff.mp h
    unfold FieldShape at hshape
    rw [hk] at hshape
    have h1 := noBVar_mkAppN_head _ (noBVar_mkPisAV _ hshape)
    simp only [NoBVar] at h1
    rw [show rf.args.length + rf.pos + (k - 1 - rf.target) = rf.args.length + (rf.pos + (k - 1 - rf.target)) by omega,
      shiftPs_add] at h1
    exact absurd (Or.inl ⟨by omega, by omega⟩) h1

/-- A zipped filter as a filter over positions. -/
theorem filterMap_zip_range {α β γ : Type} (h : α × β → Option γ) :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length →
      (xs.zip ys).filterMap h = (List.range xs.length).filterMap fun i =>
        (xs[i]?).bind fun x => (ys[i]?).bind fun y => h (x, y)
  | [], [], _ => rfl
  | x :: xs, y :: ys, hlen => by
    rw [List.zip_cons_cons, List.filterMap_cons, List.length_cons, List.range_succ_eq_map, List.filterMap_cons,
      List.filterMap_map, filterMap_zip_range h xs ys (by simpa using hlen)]
    simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_cons_succ, Function.comp_def]
  | [], _ :: _, hlen | _ :: _, [], hlen => by simp at hlen

variable {V : Type v} [SetTheory V] {acval : Name → (Name → Nat) → Term} {E : Env} {b : GeneratedPackage}
  {r : BlockReading}

/-- **The recursive calls compute the hole-shaped fields' induction hypotheses**, in field order. -/
theorem Pkg.calls_ihValues (reads : ∀ J ∈ Pkg.phases b, PhaseSyntaxReads E J) (consts : PackageConstantsRead E b)
    (hcl : ∀ n ψ, Term.Closed (acval n ψ)) (opening : OpeningsAgree (V := V) b acval E)
    (agreement : ClassificationAgreement b) (reading : BlockReadsPackage b acval E r)
    {recLeaf : Nat → (Name → Nat) → Term} {ψ : Name → Nat}
    (recLeaves : ∀ c', c' < b.block.names.length → ∀ d, denote acval E ψ d
      (.const (b.recnames (b.block.names.getD c' .anonymous)) (b.generation.universes.map Level.param)) =
        some (recLeaf c' ψ))
    {c j : Nat} {ctor : Constructor} {view : ConstructorView} (hcv : (Pkg.ctorsOf b c)[j]? = some (ctor, view))
    {k : Nat} {m : Minor} (hc : b.block.constructors[k]? = some ctor)
    (hv : b.generation.checked.views[k]? = some view) (hm : b.generation.minors[k]? = some m)
    {ρ : Nat → V} {xs fs : List V} (hxs : SpineFit ρ (Pkg.pre b acval E ψ) xs)
    (hfs : SpineFit (consList (xs.take r.nP) ρ) (r.fields c j ψ) fs) :
    m.recursive.map (fun fr => interp V (consList (xs ++ fs) ρ)
        ((denote acval E ψ (Pkg.prefixLocals b ++ m.fields).length
          (renameLocals (levelOf (place (Pkg.prefixLocals b ++ m.fields) 0))
            (recursiveCall b.recnames (b.generation.universes.map Level.param) (Pkg.params b) (Pkg.motiveLocals b)
              (Pkg.minorLocals b) fr.1 fr.2))).getD default)) =
      (r.recursiveOf ψ c j).map (r.ihValue ψ ρ recLeaf xs fs) := by
  obtain ⟨hfields, hclen, -, -, -⟩ := Pkg.minorChecked hc hv hm
  obtain ⟨kinds, -, hk⟩ := reading.holeReadings c j ctor view hcv
  obtain ⟨hHlen, hHole⟩ := hk ψ
  have hIP := fun (i : Nat) (field : Local) (h : view.fields[i]? = some field) =>
    (hHole i field h).choose_spec.2.independent
  have hrec : m.recursive = (List.range m.fields.length).filterMap fun i =>
      (m.fields[i]?).bind fun f => (m.classification[i]?).bind fun cl => cl.map (f, ·) := by
    rw [Minor.recursive, filterMap_zip_range _ _ _ hclen.symm]
  rw [hrec, BlockReading.recursiveOf, hHlen, List.map_filterMap, List.map_filterMap, hfields]
  refine List.filterMap_congr fun i hi => ?_
  have hilt : i < view.fields.length := List.mem_range.mp hi
  obtain ⟨f, hf⟩ : ∃ f, view.fields[i]? = some f := ⟨_, List.getElem?_eq_getElem hilt⟩
  obtain ⟨hkind, -⟩ := agreement k ctor view m hc hv hm kinds hIP i f hf
  obtain ⟨T, hT, hTread⟩ := hHole i f hf
  rw [hf, hT, Option.bind_some, Option.bind_some, ← hfields]
  cases hcl' : m.classification[i]? with
  | none =>
    have hkf : kinds.getD i false = false := by
      cases h : kinds.getD i false
      · rfl
      · obtain ⟨rr, hrr⟩ := hkind.mp h; rw [hcl'] at hrr; exact nomatch hrr
    rw [holeShape?_none_of_fieldShape (reading.fieldShape hcl hcv hTread) hkf]; rfl
  | some cl =>
    cases cl with
    | none =>
      have hkf : kinds.getD i false = false := by
        cases h : kinds.getD i false
        · rfl
        · obtain ⟨rr, hrr⟩ := hkind.mp h; rw [hcl'] at hrr; simp at hrr
      rw [holeShape?_none_of_fieldShape (reading.fieldShape hcl hcv hTread) hkf]; rfl
    | some rr =>
      have hfr : (f, rr) ∈ m.recursive := by
        rw [hrec]
        exact List.mem_filterMap.mpr ⟨i, List.mem_range.mpr (by rw [hfields]; exact hilt), by
          rw [hfields, hf, hcl']; rfl⟩
      obtain ⟨rf, hpos, htgt, hhole, hval⟩ := Pkg.call_ihValue reads consts hcl opening agreement reading
        recLeaves hcv hc hv hm hfr hf hxs hfs
      rw [hT] at hhole
      cases hhole
      rw [(holeShape?_iff.mpr ⟨hpos, htgt, rfl⟩)]
      have hxsl : xs.length = (Pkg.prefixLocals b).length := by rw [hxs.length_eq, Pkg.pre, readTele_length]
      have hfsl : fs.length = view.fields.length := by
        rw [hfs.length_eq, (reading.fieldReadings c j ctor view hcv ψ).1, readTele_length]
      obtain ⟨C, hC, -⟩ := Pkg.call_interp (V := V) reads consts hcl recLeaves hc hv hm hfr (i := i)
        (by rw [hfields]; exact hf) ρ hxsl (by rw [hfields]; exact hfsl)
      simp only [Option.map_some, Option.bind_some, Option.some.injEq]
      beta_reduce
      rw [hC, Option.getD_some]
      exact hval C hC

/-- **A generated computation rule is closed**: its right-hand side has no free local. -/
theorem Pkg.rule_closed (reads : ∀ J ∈ Pkg.phases b, PhaseSyntaxReads E J) (consts : PackageConstantsRead E b)
    {k : Nat} {ctor : Constructor} {view : ConstructorView} {m : Minor}
    (hc : b.block.constructors[k]? = some ctor) (hv : b.generation.checked.views[k]? = some view)
    (hm : b.generation.minors[k]? = some m) : (Pkg.rule b ctor m).rhs.hasFvar = false := by
  obtain ⟨hfields, -, -, -, -⟩ := Pkg.minorChecked hc hv hm
  have htele : GoodTele E [] (Pkg.prefixLocals b ++ m.fields) := by
    refine goodTele_append (Pkg.prefix_good reads consts) ?_
    rw [hfields]
    refine (Pkg.view_good reads hc hv).2.1.mono fun y hy => ?_
    simp only [List.nil_append, Pkg.prefixLocals, List.map_append, List.mem_append]
    exact Or.inl (Or.inl hy)
  have hgood : Good E [] (Pkg.rule b ctor m).rhs := by
    rw [Pkg.rule_rhs]
    exact good_bindLambda _ _ htele (by simpa using Pkg.ruleBody_good reads consts hc hv hm)
  exact hasFvar_false_of_mentions _ fun y => by
    cases h : mentionsLocal y (Pkg.rule b ctor m).rhs
    · rfl
    · exact absurd (hgood.2.2 y h) (by simp)

/-- **The generated computation rule reads as its ι residue.** Member `c`'s constructor `j` has a block position `k` and minor premise `m`; the generated rule's right-hand side is closed and reads as a term which, applied to a prefix fitting the recursors' prefix and fields fitting the constructor's stored fields, is the constructor's minor applied to the fields and the induction hypotheses of the hole-shaped fields. -/
theorem Pkg.generatedRule_reads (reads : ∀ J ∈ Pkg.phases b, PhaseSyntaxReads E J)
    (consts : PackageConstantsRead E b) (hcl : ∀ n ψ, Term.Closed (acval n ψ))
    (opening : OpeningsAgree (V := V) b acval E) (agreement : ClassificationAgreement b)
    (reading : BlockReadsPackage b acval E r) {recLeaf : Nat → (Name → Nat) → Term} {ψ : Name → Nat}
    (recLeaves : ∀ c', c' < b.block.names.length → ∀ d, denote acval E ψ d
      (.const (b.recnames (b.block.names.getD c' .anonymous)) (b.generation.universes.map Level.param)) =
        some (recLeaf c' ψ))
    {c j : Nat} {ctor : Constructor} {view : ConstructorView} (hcv : (Pkg.ctorsOf b c)[j]? = some (ctor, view)) :
    ∃ (k : Nat) (m : Minor), b.block.constructors[k]? = some ctor ∧ b.generation.minors[k]? = some m ∧
      (Pkg.rule b ctor m).rhs.hasFvar = false ∧ ∃ rhs, denote acval E ψ 0 (Pkg.rule b ctor m).rhs = some rhs ∧
      ∀ (ρ : Nat → V) (xs fs : List V), SpineFit ρ (Pkg.pre b acval E ψ) xs →
        SpineFit (consList (xs.take r.nP) ρ) (r.fields c j ψ) fs →
        (xs ++ fs).foldl SetTheory.app (interp V ρ rhs) =
          (fs ++ (r.recursiveOf ψ c j).map (r.ihValue ψ ρ recLeaf xs fs)).foldl SetTheory.app
            (xs.getD (r.nP + r.names.length + Pkg.minorIndex b c j) pt) := by
  obtain ⟨-, -, hmem⟩ := Pkg.ctorsOf_facts hcv
  obtain ⟨k, hc, hv⟩ := zip_getElem?_of_mem hmem
  simp only at hc hv
  obtain ⟨m, hm⟩ : ∃ m, b.generation.minors[k]? = some m := by
    have h1 := b.generation.minorsChecked.length_eq
    have h2 := b.generation.checked.constructors.length_eq
    have hk := (List.getElem?_eq_some_iff.mp hc).1
    rw [List.length_zip, ← h2, Nat.min_self] at h1
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨hfields, -, -, -, -⟩ := Pkg.minorChecked hc hv hm
  have hclosed := Pkg.rule_closed reads consts hc hv hm
  obtain ⟨B, hB, hrhs⟩ := Pkg.rule_rhs_reads (acval := acval) reads consts hc hv hm ψ
  rw [rename_closed _ _ hclosed] at hrhs
  refine ⟨k, m, hc, hm, hclosed, _, hrhs, fun ρ xs fs hxs hfs => ?_⟩
  have hxsl : xs.length = (Pkg.prefixLocals b).length := by rw [hxs.length_eq, Pkg.pre, readTele_length]
  have hfsl : fs.length = m.fields.length := by
    rw [hfs.length_eq, (reading.fieldReadings c j ctor view hcv ψ).1, readTele_length, hfields]
  have hnP : r.nP = (Pkg.params b).length := reading.paramCount
  -- the rule's telescope fits
  have hfit : SpineFit ρ (readTele acval E (place (Pkg.prefixLocals b ++ m.fields) 0) 0
      (Pkg.prefixLocals b ++ m.fields) ψ) (xs ++ fs) := by
    rw [Pkg.rule_prefix_reads reads consts hm ψ, spineFit_append_iff (by rw [hxsl, Pkg.pre, readTele_length])]
    refine ⟨hxs, (Pkg.rule_fields_fit reads (fun n ψ k => ConLeche.Semantics.liftN_eq_self_of_closed (hcl n ψ) k 1)
      hc hv hm ψ hxsl ρ fs).mpr ?_⟩
    rw [← (reading.fieldReadings c j ctor view hcv ψ).1, ← hnP]
    exact hfs
  rw [foldl_app_mkLamsAV B hfit]
  -- the body reads as the minor applied to the fields and calls
  obtain ⟨Cs, hCs, hB'⟩ := Pkg.ruleBody_reads (acval := acval) reads consts hc hv hm ψ
  rw [hB] at hB'
  cases hB'
  have hk : (Pkg.params b).length + (Pkg.motiveLocals b).length + k < xs.length := by
    have := (List.getElem?_eq_some_iff.mp hm).1
    rw [hxsl]; simp [Pkg.prefixLocals, Pkg.minorLocals]; omega
  rw [show (Pkg.prefixLocals b ++ m.fields).length = xs.length + m.fields.length by simp [hxsl],
    show (Pkg.prefixLocals b).length = xs.length from hxsl.symm,
    interp_body_reading hk hfsl Cs ρ, forall₂_some_map hCs, List.map_map]
  have hcalls := Pkg.calls_ihValues (V := V) reads consts hcl opening agreement reading recLeaves hcv hc hv hm
    hxs hfs
  rw [← hcalls, Pkg.minorIndex_eq hcv hc, hnP, reading.memberNames]
  have hM : (Pkg.motiveLocals b).length = (Pkg.names b).length := by
    simp [Pkg.motiveLocals, Pkg.names, Kernel.Proof.Inductive.Block.names, b.generation.motivesChecked.length_eq]
  rw [hM]
  rfl

end Kernel.Proof.ModelConstruction
