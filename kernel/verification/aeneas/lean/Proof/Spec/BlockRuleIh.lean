import Proof.Spec.BlockRuleCallMatch

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify
open Kernel.Proof.Inductive (Local Checking GeneratedPackage Constructor ConstructorView Minor Recursion
  renameLocals mentionsLocal apps arguments)

universe v

/-- **Fitting transfers across domains reading alike level by level.** -/
theorem spineFit_congr_dom {V : Type v} [SetTheory V] : ∀ (Ds₁ Ds₂ : List Term) (σ₁ σ₂ : Nat → V),
    Ds₁.length = Ds₂.length →
    (∀ zs : List V, SpineFit σ₁ (Ds₁.take zs.length) zs →
      Ds₁[zs.length]?.map (interp V (consList zs σ₁)) = Ds₂[zs.length]?.map (interp V (consList zs σ₂))) →
    ∀ zs, SpineFit σ₁ Ds₁ zs ↔ SpineFit σ₂ Ds₂ zs
  | [], [], _, _, _, _, zs => by cases zs <;> simp [SpineFit]
  | D₁ :: Ds₁, D₂ :: Ds₂, σ₁, σ₂, hlen, hdom, zs => by
    have h0 : interp V σ₁ D₁ = interp V σ₂ D₂ := by simpa using hdom [] trivial
    cases zs with
    | nil => simp [SpineFit]
    | cons x zs =>
      simp only [SpineFit]
      rw [h0]
      constructor
      · rintro ⟨hx, hzs⟩
        refine ⟨hx, (spineFit_congr_dom Ds₁ Ds₂ (cons x σ₁) (cons x σ₂) (by simpa using hlen)
          (fun ws hws => ?_) zs).mp hzs⟩
        have h := hdom (x :: ws) ⟨by rw [h0]; exact hx, by simpa using hws⟩
        simpa [consList_cons] using h
      · rintro ⟨hx, hzs⟩
        refine ⟨hx, (spineFit_congr_dom Ds₁ Ds₂ (cons x σ₁) (cons x σ₂) (by simpa using hlen)
          (fun ws hws => ?_) zs).mpr hzs⟩
        have h := hdom (x :: ws) ⟨by rw [h0]; exact hx, by simpa using hws⟩
        simpa [consList_cons] using h
  | [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen

variable {E : Env}

theorem Opening.types_read {environment : env.Environment} {parameters : List Name}
    (reads : PhaseSyntaxReads E (Checking.interpretation environment parameters)) :
    ∀ {Γ : List Local} {e : ConLeche.Expr} {xs : List Local} {rest : ConLeche.Expr},
      Opening (Checking.interpretation environment parameters) Γ e xs rest → ∀ (i : Nat) (x : Local),
      xs[i]? = some x → Readable E x.type ∧ x.type.looseBVarsBounded 0 = true
  | _, _, _, _, .done _, _, _, hx => nomatch hx
  | _, _, _, _, .bind hw hty _ _, 0, _, hx => by
    cases hx
    rcases hty with h | h
    · obtain ⟨hr, hb⟩ := reads.1 _ _ _ hw
      rw [h]
      simp only [ConLeche.Expr.looseBVarsBounded, Bool.and_eq_true] at hb
      exact ⟨hr.1, hb.1⟩
    · exact reads.2 _ _ _ h
  | _, _, _, _, .bind _ _ _ rest, i + 1, x, hx => Opening.types_read reads rest i x hx

theorem Opening.rest_read {environment : env.Environment} {parameters : List Name}
    (reads : PhaseSyntaxReads E (Checking.interpretation environment parameters)) :
    ∀ {Γ : List Local} {e : ConLeche.Expr} {xs : List Local} {rest : ConLeche.Expr},
      Opening (Checking.interpretation environment parameters) Γ e xs rest →
      Readable E rest ∧ rest.looseBVarsBounded 0 = true
  | _, _, _, _, .done hw => reads.1 _ _ _ hw
  | _, _, _, _, .bind _ _ _ rest => Opening.rest_read reads rest

/-- An opening in a phase with readable syntax has good local types and a good residual. -/
theorem Opening.good {environment : env.Environment} {parameters : List Name}
    (reads : PhaseSyntaxReads E (Checking.interpretation environment parameters))
    {Γ : List Local} {e : ConLeche.Expr} {xs : List Local} {rest : ConLeche.Expr}
    (h : Opening (Checking.interpretation environment parameters) Γ e xs rest) (hnd : (Γ.map Local.id).Nodup) :
    ((Γ ++ xs).map Local.id).Nodup ∧ GoodTele E (Γ.map Local.id) xs ∧
      Good E ((Γ ++ xs).map Local.id) rest := by
  obtain ⟨hnd', htypes, hrest⟩ := Opening.support h hnd
  refine ⟨hnd', fun i x hx => ?_, ?_⟩
  · obtain ⟨hr, hb⟩ := Opening.types_read reads h i x hx
    exact ⟨hr, hb, fun y hy => by simpa using htypes i x hx y hy⟩
  · exact ⟨(Opening.rest_read reads h).1, (Opening.rest_read reads h).2, hrest⟩

theorem spineFit_take_values {V : Type v} [SetTheory V] : ∀ (n : Nat) {ρ : Nat → V} {Ds : List Term} {xs : List V},
    SpineFit ρ Ds xs → SpineFit ρ (Ds.take n) (xs.take n)
  | 0, _, _, _, _ => trivial
  | _ + 1, _, [], [], h => h
  | _ + 1, _, [], _ :: _, h => h.elim
  | _ + 1, _, _ :: _, [], h => h.elim
  | n + 1, _, _ :: _, _ :: _, h => ⟨h.1, spineFit_take_values n h.2⟩

theorem readTele_take {acval : Name → (Name → Nat) → Term} {pairs : List (Nat × Nat)} (ψ : Name → Nat) :
    ∀ (d n : Nat) (xs : List Local),
      (readTele acval E pairs d xs ψ).take n = readTele acval E pairs d (xs.take n) ψ
  | _, 0, _ => by simp [readTele]
  | _, _ + 1, [] => by simp [readTele]
  | d, n + 1, x :: xs => by simp [readTele, readTele_take ψ (d + 1) n xs]

variable {acval : Name → (Name → Nat) → Term} {b : GeneratedPackage} {r : BlockReading}

/-- **The context of a recursive field fits**: parameters fitting the parameter telescope and fields fitting the stored fields fit, up to field `i`, the telescope of the parameters and the first `i` fields. -/
theorem Pkg.context_fit (reads : ∀ J ∈ Pkg.phases b, PhaseSyntaxReads E J) (reading : BlockReadsPackage b acval E r)
    {c j : Nat} {ctor : Constructor} {view : ConstructorView} (hcv : (Pkg.ctorsOf b c)[j]? = some (ctor, view))
    {k : Nat} (hc : b.block.constructors[k]? = some ctor) (hv : b.generation.checked.views[k]? = some view)
    {V : Type v} [SetTheory V] {ψ : Name → Nat} {ρ : Nat → V} {xsP fs : List V}
    (hp : SpineFit ρ (r.params ψ) xsP) (hf : SpineFit (consList xsP ρ) (r.fields c j ψ) fs) (i : Nat) :
    SpineFit ρ (readTele acval E (place (Pkg.params b ++ view.fields.take i) 0) 0
      (Pkg.params b ++ view.fields.take i) ψ) (xsP ++ fs.take i) := by
  obtain ⟨hnd, hgood, -⟩ := Pkg.view_good reads hc hv
  obtain ⟨-, hpgood⟩ := Pkg.params_good reads
  have hΓnd : ((Pkg.params b ++ view.fields.take i).map Local.id).Nodup := hnd.sublist (by
    simp only [List.map_append]; exact (List.Sublist.refl _).append ((List.take_sublist _ _).map _))
  have hplen : xsP.length = (Pkg.params b).length := by
    rw [hp.length_eq, reading.paramReadings, readTele_length]
  rw [readTele_append, Nat.zero_add, spineFit_append_iff (by rw [readTele_length]; exact hplen)]
  constructor
  · rw [reading.paramReadings] at hp
    refine (readTele_congr ψ 0 _ fun x hx y hy => ?_) ▸ hp
    obtain ⟨a, ha⟩ := List.getElem?_of_mem hx
    have hm := (hpgood a x ha).2.2 y hy
    simp only [List.nil_append] at hm
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
    obtain ⟨n, hn, hzn⟩ := take_getElem?_of_mem hz
    have hpnd : ((Pkg.params b).map Local.id).Nodup := by
      rw [List.map_append] at hΓnd; exact (List.nodup_append.mp hΓnd).1
    rw [levelOf_place hpnd hzn, levelOf_place hΓnd (by rw [List.getElem?_append_left (by
      have := (List.getElem?_eq_some_iff.mp hzn).1; omega)]; exact hzn)]
  · have hft := spineFit_take_values i hf
    rw [(reading.fieldReadings c j ctor view hcv ψ).1, readTele_take] at hft
    have hstored : Pkg.storedLayout b view = place (Pkg.params b ++ view.fields) 0 := by
      rw [place_append, Nat.zero_add]; rfl
    rw [hstored] at hft
    refine (readTele_congr ψ _ _ fun x hx y hy => ?_) ▸ hft
    obtain ⟨a, hai, ha⟩ := take_getElem?_of_mem hx
    have hm := (hgood a x ha).2.2 y hy
    have hpre : Pkg.params b ++ view.fields.take a = (Pkg.params b ++ view.fields).take ((Pkg.params b).length + a) := by
      rw [List.take_append, List.take_of_length_le (show (Pkg.params b).length ≤ (Pkg.params b).length + a by omega),
        Nat.add_sub_cancel_left]
    rw [← List.map_append, hpre] at hm
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
    obtain ⟨n, hn, hzn⟩ := take_getElem?_of_mem hz
    have hΓ : Pkg.params b ++ view.fields.take i = (Pkg.params b ++ view.fields).take ((Pkg.params b).length + i) := by
      rw [List.take_append, List.take_of_length_le (show (Pkg.params b).length ≤ (Pkg.params b).length + i by omega),
        Nat.add_sub_cancel_left]
    have hzΓ : (Pkg.params b ++ view.fields.take i)[n]? = some z := by
      rw [hΓ, List.getElem?_take_of_lt (by omega)]; exact hzn
    rw [levelOf_place hnd hzn, levelOf_place hΓnd hzΓ]

theorem apps_const_ne_forallE {n : Name} {us : List Level} : ∀ (args : List ConLeche.Expr) (a b : ConLeche.Expr),
    apps (.const n us) args ≠ .forallE a b := by
  intro args a b
  cases args using List.reverseRecOn with
  | nil => simp [apps]
  | append_singleton args x _ => simp [apps, List.foldl_append]

theorem getAppArgs_apps_const {n : Name} {us : List Level} (args : List ConLeche.Expr) :
    (apps (.const n us) args).getAppArgs = args := by
  induction args using List.reverseRecOn with
  | nil => rfl
  | append_singleton args x ih =>
    simp only [apps, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    simp [ConLeche.Expr.getAppArgs, ih]

theorem getAppFn_apps_const {n : Name} {us : List Level} : ∀ (args : List ConLeche.Expr),
    (apps (.const n us) args).getAppFn = .const n us := by
  intro args
  induction args using List.reverseRecOn with
  | nil => rfl
  | append_singleton args x ih =>
    simp only [apps, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    exact ih

end Kernel.Proof.ModelConstruction
