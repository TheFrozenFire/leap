import Proof.Spec.BlockRuleCore
import Proof.Spec.NestedBlockPackageModel

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify
open Kernel.Proof.Inductive (Local GeneratedPackage InstalledNestedBlock Constructor ConstructorView Minor Rule
  Recursor ClassificationAgreement generatedRecursor)

universe v

/-- **Each generated rule is a constructor's generated rule**: a rule of a generated recursor is the generated rule of a block constructor of the recursor's parent, at that constructor's minor premise, and the recursor is named after its parent. -/
theorem Pkg.rule_of_generated {b : GeneratedPackage} {generated : Recursor} (hgen : generated ∈ b.generated)
    {rule : Rule} (hrule : rule ∈ generated.rules) :
    ∃ (k : Nat) (ctor : Constructor) (m : Minor), b.block.constructors[k]? = some ctor ∧
      b.generation.minors[k]? = some m ∧ ctor.parent = generated.parent ∧
      generated.signature.name = b.recnames generated.parent ∧ rule = Pkg.rule b ctor m := by
  have hmem := (congrArg (fun L => generated ∈ L) b.generation.declarations).mp hgen
  obtain ⟨⟨i, mo⟩, -, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨⟨ctor, m⟩, hcm, rfl⟩ := List.mem_map.mp hrule
  obtain ⟨hzip, hparent⟩ := List.mem_filter.mp hcm
  obtain ⟨k, hc, hm⟩ := zip_getElem?_of_mem hzip
  exact ⟨k, ctor, m, hc, hm, by simpa [generatedRecursor] using hparent, rfl, rfl⟩

theorem Pkg.view_of_constructor {b : GeneratedPackage} {k : Nat} {ctor : Constructor}
    (hc : b.block.constructors[k]? = some ctor) :
    ∃ view, b.generation.checked.views[k]? = some view := by
  have h := b.generation.checked.constructors.length_eq
  have hk := (List.getElem?_eq_some_iff.mp hc).1
  exact ⟨_, List.getElem?_eq_getElem (by omega)⟩

/-- Block constructors with one name sit at one position. -/
theorem Pkg.constructor_position {b : GeneratedPackage} {k k' : Nat} {ctor ctor' : Constructor}
    (hc : b.block.constructors[k]? = some ctor) (hc' : b.block.constructors[k']? = some ctor')
    (hname : ctor.signature.name = ctor'.signature.name) : k = k' := by
  have hnd := (List.nodup_append.mp b.generation.checked.shape.2.1).2.1
  exact (List.Nodup.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.mp hc).1) hnd).mp
    (by rw [List.getElem?_map, List.getElem?_map, hc, hc']; simp [hname])

variable {V : Type v} [SetTheory V]

/-- **The generated rules are closed** in every generated package with readable syntax. -/
theorem Pkg.generated_closed {E : Env} {b : GeneratedPackage} (reads : ∀ J ∈ Pkg.phases b, PhaseSyntaxReads E J)
    (consts : PackageConstantsRead E b) :
    ∀ generated ∈ b.generated, ∀ rule ∈ generated.rules, rule.rhs.hasFvar = false := by
  intro generated hgen rule hrule
  obtain ⟨k, ctor, m, hc, hm, -, -, rfl⟩ := Pkg.rule_of_generated hgen hrule
  obtain ⟨view, hv⟩ := Pkg.view_of_constructor hc
  exact Pkg.rule_closed reads consts hc hv hm

/-- **The generated computation rules hold at the expanded block**: each generated rule's closed right-hand side reads as a term which, at a prefix fitting the recursors' prefix and fields fitting its constructor's stored fields, computes what the generated recursor computes on the constructor's injection. The inputs are the package reading's named premises, the recursors' constants reading as their leaves, and the ι law of those leaves. -/
theorem generatedRuleIota {W : Nbe.World} {b : InstalledNestedBlock W} {r : BlockReading}
    {values : Name → (Name → Nat) → Term} {image : Env}
    (reads : ∀ J ∈ Pkg.phases b.package, PhaseSyntaxReads image J) (consts : PackageConstantsRead image b.package)
    (hcl : ∀ n ψ, Term.Closed (values n ψ)) (opening : OpeningsAgree (V := V) b.package values image)
    (agreement : ClassificationAgreement b.package) (reading : BlockReadsPackage b.package values image r)
    (recLeaves : ∀ (ψ : Name → Nat) c', c' < b.expanded.names.length → ∀ d, denote values image ψ d
      (.const (b.recnames (b.expanded.names.getD c' .anonymous)) (b.generation.universes.map Level.param)) =
        some (values (b.recnames (b.expanded.names.getD c' .anonymous)) ψ))
    (iota : r.RecursorIota (V := V) (Pkg.pre b.package values image) (Pkg.minorIndex b.package)
      fun c ψ => values (b.recnames (b.expanded.names.getD c .anonymous)) ψ) :
    GeneratedRuleIotaStatement (V := V) b r (Pkg.pre b.package values image) values image := by
  intro generated hgen c hc hparent j hj position rule ctorA hrule hctorA hname ψ ρ
  obtain ⟨k, ctor, m, hck, hmk, -, hsig, rfl⟩ := Pkg.rule_of_generated (b := b.package) hgen
    (List.mem_of_getElem? hrule)
  -- the reading's constructor is the rule's
  rw [reading.constructors c, List.getElem?_map] at hctorA
  obtain ⟨⟨ctor', view⟩, hcv, hsigA⟩ := Option.map_eq_some_iff.mp hctorA
  obtain ⟨-, -, hmem⟩ := Pkg.ctorsOf_facts hcv
  obtain ⟨k', hck', -⟩ := zip_getElem?_of_mem hmem
  simp only at hck'
  have hnames : ctor'.signature.name = ctor.signature.name := by
    rw [← hsigA] at hname; exact hname
  have hkk : k' = k := Pkg.constructor_position hck' hck hnames
  rw [hkk, hck] at hck'
  cases hck'
  obtain ⟨k₂, m₂, hck₂, hmk₂, -, rhs, hrhs, heq⟩ := Pkg.generatedRule_reads (V := V) reads consts hcl opening
    agreement reading (recLeaf := fun c ψ => values (b.recnames (b.expanded.names.getD c .anonymous)) ψ)
    (recLeaves ψ) hcv
  have hk₂ : k₂ = k := Pkg.constructor_position hck₂ hck rfl
  rw [hk₂, hmk] at hmk₂
  cases hmk₂
  refine ⟨rhs, hrhs, fun xs fs hxs hfs => ?_⟩
  rw [heq ρ xs fs hxs hfs, hsig]
  have hgetD : b.expanded.names.getD c .anonymous = generated.parent := by
    rw [reading.memberNames] at hparent
    rw [List.getD_eq_getElem?_getD]
    simp only [Pkg.names, InstalledNestedBlock.package] at hparent
    rw [hparent]; rfl
  have h := iota ψ ρ c hc j hj (r.recursiveOf ψ c j) (r.recursiveOf_spec ψ c j) xs fs hxs hfs
  simp only [hgetD] at h
  exact h

end Kernel.Proof.ModelConstruction
