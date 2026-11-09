import Proof.Spec.BlockRuleGood

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify
open Kernel.Proof.Inductive (Local GeneratedPackage Constructor ConstructorView Minor renameLocals mentionsLocal
  bindLambda)

universe v
variable {acval : Name → (Name → Nat) → Term} {E : Env}

theorem fvarsBelow_rename_mentions {pairs : List (Nat × Nat)} {d : Nat} {A : List Nat}
    (hlook : ∀ y ∈ A, ∃ lv, pairs.lookup y = some lv ∧ lv < d) {e : ConLeche.Expr}
    (hm : ∀ y, mentionsLocal y e = true → y ∈ A) : (renameLocals (levelOf pairs) e).fvarsBelow d := by
  refine fvarsBelow_of_mentions _ fun lv h => ?_
  obtain ⟨i, hi, rfl⟩ := mentionsLocal_renameLocals e h
  obtain ⟨lv, hl, hlt⟩ := hlook i (hm i hi)
  simpa [levelOf, hl] using hlt

theorem denote_good {pairs : List (Nat × Nat)} {d : Nat} {A : List Nat}
    (hlook : ∀ y ∈ A, ∃ lv, pairs.lookup y = some lv ∧ lv < d) {e : ConLeche.Expr} (h : Good E A e)
    (ψ : Name → Nat) : ∃ T, denote acval E ψ d (renameLocals (levelOf pairs) e) = some T :=
  denote_of_readable d _ (readable_renameLocals _ h.1) ((looseBVarsBounded_renameLocals _ _).trans h.2.1)
    (fvarsBelow_rename_mentions hlook h.2.2)

/-- **A good λ-telescope reads as a λ-tower**: λ-binding distinct locals placed at the levels from `d` over a body good over them and outer locals placed below `d` reads as the λ-tower of the locals' type readings over the body's reading. -/
theorem denote_bindLambda_good {pairs : List (Nat × Nat)} {d : Nat} {Γ xs : List Local}
    (hΓ : ∀ y ∈ Γ.map Local.id, ∃ lv, pairs.lookup y = some lv ∧ lv < d)
    (hxs : ∀ i x, xs[i]? = some x → pairs.lookup x.id = some (d + i))
    (htele : GoodTele E (Γ.map Local.id) xs) {body : ConLeche.Expr}
    (hbody : Good E ((Γ ++ xs).map Local.id) body) (ψ : Name → Nat) :
    ∃ B, denote acval E ψ (d + xs.length) (renameLocals (levelOf pairs) body) = some B ∧
      denote acval E ψ d (renameLocals (levelOf pairs) (bindLambda xs body))
        = some (mkLamsAV (readTele acval E pairs d xs ψ) B) := by
  have hlv : ∀ i x, xs[i]? = some x → levelOf pairs x.id = d + i := fun i x h => by simp [levelOf, hxs i x h]
  have hbelow : ∀ n, ∀ y ∈ (Γ ++ xs.take n).map Local.id, ∃ lv, pairs.lookup y = some lv ∧ lv < d + n := by
    intro n y hy
    simp only [List.map_append, List.mem_append] at hy
    rcases hy with hy | hy
    · obtain ⟨lv, hl, hlt⟩ := hΓ y hy; exact ⟨lv, hl, by omega⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hz
      have hin : i < n := by have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
      rw [List.getElem?_take_of_lt hin] at hi
      exact ⟨d + i, hxs i z hi, by omega⟩
  have hall := hbelow xs.length
  rw [List.take_of_length_le (le_refl _)] at hall
  obtain ⟨B, hB⟩ := denote_good (acval := acval) hall hbody ψ
  refine ⟨B, hB, denote_bindLambda ψ xs d body B hxs ?_ hbody.2.1 (fun x hx => ?_) (fun i x hx => ?_) hB⟩
  · intro y hy x hx heq
    have hyA : y ∈ (Γ ++ xs).map Local.id := by
      rcases hy with hy | ⟨z, hz, hzy⟩
      · exact hbody.2.2 y hy
      · obtain ⟨i, hi⟩ := List.getElem?_of_mem hz
        have h := (htele i z hi).2.2 y hzy
        simp only [List.map_append, List.mem_append] at h ⊢
        exact h.imp_right fun h => by rw [List.map_take] at h; exact List.mem_of_mem_take h
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
    rw [hlv i x hi] at heq
    simp only [List.map_append, List.mem_append] at hyA
    rcases hyA with hyA | hyA
    · obtain ⟨lv, hl, hlt⟩ := hΓ y hyA
      simp [levelOf, hl] at heq; omega
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hyA
      obtain ⟨i', hi'⟩ := List.getElem?_of_mem hz
      rw [hlv i' z hi'] at heq
      have : i' = i := by omega
      subst this
      rw [hi] at hi'; cases hi'; rfl
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
    exact (htele i x hi).2.1
  · exact denote_good (hbelow i) ((htele i x hx).mono fun y hy => by simpa [List.map_append] using hy) ψ

variable {b : GeneratedPackage}

theorem fields_locals_sublist (m : Minor) : (m.fields ++ [m.minor]).Sublist m.locals := by
  simp only [Minor.locals, List.append_assoc]
  exact (List.Sublist.refl _).append ((List.nil_sublist _).append (List.Sublist.refl _))

/-- **The generated rule reads as a λ-tower** over the readings of the prefix and the constructor's fields, its locals placed at their positions, applied to the reading of its body. -/
theorem Pkg.rule_rhs_reads (reads : ∀ J ∈ Pkg.phases b, PhaseSyntaxReads E J) (consts : PackageConstantsRead E b)
    {k : Nat} {ctor : Constructor} {view : ConstructorView} {m : Minor}
    (hc : b.block.constructors[k]? = some ctor) (hv : b.generation.checked.views[k]? = some view)
    (hm : b.generation.minors[k]? = some m) (ψ : Name → Nat) :
    ∃ B, denote acval E ψ (Pkg.prefixLocals b ++ m.fields).length
        (renameLocals (levelOf (place (Pkg.prefixLocals b ++ m.fields) 0)) (Pkg.ruleBody b m)) = some B ∧
      denote acval E ψ 0 (renameLocals (levelOf (place (Pkg.prefixLocals b ++ m.fields) 0))
          (Pkg.rule b ctor m).rhs)
        = some (mkLamsAV (readTele acval E (place (Pkg.prefixLocals b ++ m.fields) 0) 0
            (Pkg.prefixLocals b ++ m.fields) ψ) B) := by
  obtain ⟨hfields, -, -, -, -⟩ := Pkg.minorChecked hc hv hm
  have hnd := Pkg.prefix_nodup hm (fields_locals_sublist m)
  have htele : GoodTele E [] (Pkg.prefixLocals b ++ m.fields) := by
    refine goodTele_append (Pkg.prefix_good reads consts) ?_
    rw [hfields]
    refine (Pkg.view_good reads hc hv).2.1.mono fun y hy => ?_
    simp only [List.nil_append, Pkg.prefixLocals, List.map_append, List.mem_append]
    exact Or.inl (Or.inl hy)
  have hbody := Pkg.ruleBody_good reads consts hc hv hm
  obtain ⟨B, hB, hrhs⟩ := denote_bindLambda_good (acval := acval) (Γ := []) (d := 0)
    (fun y hy => nomatch hy) (fun i x hx => by simpa using lookup_place (base := 0) hnd hx)
    (by simpa using htele) (by simpa using hbody) ψ
  refine ⟨B, by simpa using hB, ?_⟩
  rw [Pkg.rule_rhs]
  exact hrhs

/-- The rule's reading of the prefix is the recursors' shared prefix. -/
theorem Pkg.rule_prefix_reads (reads : ∀ J ∈ Pkg.phases b, PhaseSyntaxReads E J) (consts : PackageConstantsRead E b)
    {k : Nat} {m : Minor} (hm : b.generation.minors[k]? = some m) (ψ : Name → Nat) :
    readTele acval E (place (Pkg.prefixLocals b ++ m.fields) 0) 0 (Pkg.prefixLocals b ++ m.fields) ψ =
      Pkg.pre b acval E ψ ++ readTele acval E (place (Pkg.prefixLocals b ++ m.fields) 0)
        (Pkg.prefixLocals b).length m.fields ψ := by
  rw [readTele_append, Nat.zero_add, Pkg.pre]
  congr 1
  have hnd := Pkg.prefix_nodup hm (fields_locals_sublist m)
  have hnd' : ((Pkg.prefixLocals b).map Local.id).Nodup := by
    rw [List.map_append] at hnd; exact (List.nodup_append.mp hnd).1
  refine (readTele_congr ψ 0 _ fun x hx y hy => ?_).symm
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
  have h := (Pkg.prefix_good reads consts i x hi).2.2 y hy
  simp only [List.nil_append] at h
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (by rw [List.map_take] at h; exact List.mem_of_mem_take h)
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hz
  have hl := lookup_place (base := 0) hnd' hn
  rw [place_append]
  simp only [levelOf, lookup_append_left hl, hl]

/-- β-reduction of a λ-tower reading at a spine fitting its domains. -/
theorem foldl_app_mkLamsAV {V : Type v} [SetTheory V] (B : Term) {Ds : List Term} {ρ : Nat → V} {vs : List V}
    (h : SpineFit ρ Ds vs) : vs.foldl SetTheory.app (interp V ρ (mkLamsAV Ds B)) = interp V (consList vs ρ) B := by
  rw [interp_mkLamsAV_lamTowerA B Ds ρ [], lamTowerA_fold h]

end Kernel.Proof.ModelConstruction
