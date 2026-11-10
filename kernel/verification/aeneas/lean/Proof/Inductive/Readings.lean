import Proof.Inductive.Package
import Proof.Inductive.HistoryBridge

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- The dependency-bearing history record of a mathematical computation rule. -/
def Rule.source (r : Rule) : SourceRule := ⟨r.ctor, r.nfields, r.rhs⟩

/-- A computation rule's con-leche denotation image uses the canonical evaluator placeholders of `Spec.RuleReads`. -/
def Rule.image (r : Rule) : ConLeche.RecRule :=
  { ctor := r.ctor, nfields := r.nfields, ctorParams := 0, fire := .plain, rhs := r.rhs }

/-- Complete source metadata and the denotation image of a mathematical package declaration. -/
def PackageDeclaration.installed : PackageDeclaration → InstalledDecl
  | .former i =>
    ⟨⟨i.signature.name, .inductiveK i.nparams i.nindices i.ctors i.nested i.recursive i.reflexive,
      i.signature.levelParams, i.signature.type, none, i.all, i.isUnsafe⟩,
      .indInfo i.signature { all := i.all, nparams := i.nparams, ctors := i.ctors }⟩
  | .constructor c =>
    ⟨⟨c.signature.name, .constructorK c.parent c.index c.nparams c.nfields,
      c.signature.levelParams, c.signature.type, none, [], c.isUnsafe⟩,
      .ctorInfo c.signature c.nparams c.nfields⟩
  | .recursor r =>
    ⟨⟨r.signature.name,
      .recursorK r.nparams r.nindices r.nmotives r.nminors (r.rules.map Rule.source) r.k (some r.parent),
      r.signature.levelParams, r.signature.type, none, [], false⟩,
      .recInfo r.signature (r.nparams + r.nmotives + r.nminors + r.nindices)
        (r.nparams + r.nmotives + r.nminors) (r.rules.map Rule.image)⟩

/-- A generated rule's complete mathematical reading, retaining its field count and original constructor name. -/
structure RuleReading (t : term.Terms) (e : env.Environment) (raw : env.Rule) (rule : Rule) : Prop where
  ctor : CNameReads e raw.ctor rule.ctor
  fields : raw.nfields.val = rule.nfields
  rhs : ExprReads t e noLocals raw.rhs rule.rhs

/-- A stored package declaration reads as its mathematical signature and complete final metadata. Safety flags are retained separately from the denotation image. -/
inductive DeclarationReading (t : term.Terms) (e : env.Environment) : env.Decl → PackageDeclaration → Prop
  | former {raw i np ni ctors reflexive nested all} :
      ConstantValReads t e raw i.signature →
      raw.kind = .Inductive np ni ctors i.recursive reflexive nested all →
      np.val = i.nparams → ni.val = i.nindices →
      List.Forall₂ (CNameReads e) ctors.val i.ctors → List.Forall₂ (CNameReads e) all.val i.all →
      raw.unsafe_ = i.isUnsafe → raw.partial = false → DeclarationReading t e raw (.former i)
  | constructor {raw c parent np nf} :
      ConstantValReads t e raw c.signature → raw.kind = .Constructor parent np nf →
      CNameReads e parent c.parent → np.val = c.nparams → nf.val = c.nfields →
      raw.unsafe_ = c.isUnsafe → raw.partial = false → DeclarationReading t e raw (.constructor c)
  | recursor {raw r parent np ni nm minors rules} :
      ConstantValReads t e raw r.signature → raw.kind = .Recursor np ni nm minors rules r.k parent →
      CNameReads e parent r.parent → np.val = r.nparams → ni.val = r.nindices →
      nm.val = r.nmotives → minors.val = r.nminors → List.Forall₂ (RuleReading t e) rules.val r.rules →
      raw.unsafe_ = false → raw.partial = false → DeclarationReading t e raw (.recursor r)

private theorem levels_agree_refl (us : List ConLeche.Level) : List.Forall₂ LevelsAgree us us := by
  induction us with
  | nil => exact .nil
  | cons u us ih => exact .cons (fun _ => rfl) ih

/-- A local-free arena reading has syntax that agrees with itself in the history's universe-normalization relation. -/
theorem syntax_agrees_of_read {t e id expr} (h : ExprReads t e noLocals id expr) : SyntaxAgrees expr expr := by
  induction h with
  | bound => exact .bvar _
  | free _ hl => simp [noLocals] at hl
  | sort => exact .sort (fun _ => rfl)
  | const => exact .const (levels_agree_refl _)
  | app _ _ _ ihf iha => exact .app ihf iha
  | lam _ _ _ iha ihb => exact .lam iha ihb
  | pi _ _ _ iha ihb => exact .pi iha ihb
  | letE _ _ _ _ iha ihv ihb => exact .letE iha ihv ihb
  | proj _ _ _ ih => exact .proj ih
  | nat => exact .lit _
  | str => exact .lit _

/-- A rule reading supplies the exact source-history reading. -/
theorem RuleReading.source {t e raw rule} (h : RuleReading t e raw rule) :
    SourceRuleReads t e raw rule.source :=
  ⟨h.ctor, h.fields, rule.rhs, h.rhs, syntax_agrees_of_read h.rhs⟩

/-- A rule reading supplies the canonical con-leche denotation image. -/
theorem RuleReading.image {t e raw rule} (h : RuleReading t e raw rule) :
    RuleReads t e raw rule.image := by
  have hh := RuleReads.rule h.ctor h.rhs
  simpa only [Rule.image, h.fields] using hh

private theorem rule_images {t e raws rules} (h : List.Forall₂ (RuleReading t e) raws rules) :
    List.Forall₂ (RuleReads t e) raws (rules.map Rule.image) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h.image ih

private theorem rule_sources {t e raws rules} (h : List.Forall₂ (RuleReading t e) raws rules) :
    List.Forall₂ (SourceRuleReads t e) raws (rules.map Rule.source) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h.source ih

/-- The explicit package readings imply the complete history association, including every recursor parent, field count, rule and source kind. -/
theorem DeclarationReading.matches {t e raw declaration}
    (h : DeclarationReading t e raw declaration) :
    DeclarationMatches t e raw declaration.installed := by
  cases h with
  | former signature kind np ni ctors all safety hpartial =>
    refine ⟨.decl signature ?_, signature.nm, rfl, rfl, syntax_agrees_of_read signature.type,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [kind]
      simpa only [PackageDeclaration.installed, ← np] using KindReads.inductiveK all ctors
    · rw [kind]
      simpa only [PackageDeclaration.installed, ← np, ← ni] using SourceKindReads.inductiveK all ctors
    · simp only [kind, PackageDeclaration.installed]
    · simp only [kind, PackageDeclaration.installed, reduceCtorEq]
    · simpa only [kind, PackageDeclaration.installed] using all
    · simpa [PackageDeclaration.installed, SourceDecl.unsafeFlag] using safety
    · simpa [PackageDeclaration.installed, SourceDecl.partialFlag] using hpartial
  | constructor signature kind parent np nf safety hpartial =>
    refine ⟨.decl signature ?_, signature.nm, rfl, rfl, syntax_agrees_of_read signature.type,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [kind]
      simpa only [PackageDeclaration.installed, ← np, ← nf] using KindReads.constructorK
    · rw [kind]
      simpa only [PackageDeclaration.installed, ← np, ← nf] using SourceKindReads.constructorK parent
    · simp only [kind, PackageDeclaration.installed]
    · simp only [kind, PackageDeclaration.installed, reduceCtorEq]
    · simp only [kind, PackageDeclaration.installed]
    · simpa [PackageDeclaration.installed, SourceDecl.unsafeFlag] using safety
    · simpa [PackageDeclaration.installed, SourceDecl.partialFlag] using hpartial
  | recursor signature kind parent np ni nm minors rules safety hpartial =>
    have images := rule_images rules
    have sources := rule_sources rules
    refine ⟨.decl signature ?_, signature.nm, rfl, rfl, syntax_agrees_of_read signature.type,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [kind]
      simpa only [PackageDeclaration.installed, ← np, ← ni, ← nm, ← minors] using KindReads.recursor images
    · rw [kind]
      simpa only [PackageDeclaration.installed, ← np, ← ni, ← nm, ← minors] using SourceKindReads.recursorK parent sources
    · simp only [kind, PackageDeclaration.installed]
    · simp only [kind, PackageDeclaration.installed, reduceCtorEq]
    · simp only [kind, PackageDeclaration.installed]
    · simpa [PackageDeclaration.installed, SourceDecl.unsafeFlag] using safety
    · simpa [PackageDeclaration.installed, SourceDecl.partialFlag] using hpartial

/-- Installing declarations with complete mathematical package readings appends exactly the corresponding package to the ghost history. -/
theorem Insertions.package_history {history before after ds t declarations entry}
    (trace : Insertions before after ds) (snapshot : HistorySnapshot history t before)
    (readings : List.Forall₂ (DeclarationReading t before) ds declarations)
    (entryInstalled : entry.installed = declarations.map PackageDeclaration.installed) :
    HistorySnapshot (history ++ [entry]) t after := by
  apply trace.historySnapshot snapshot
  rw [entryInstalled]
  clear trace snapshot entryInstalled
  induction readings with
  | nil => exact .nil
  | cons h _ ih => exact .cons h.matches ih

/-- Success of the actual declaration helper installs the exact mathematical package in the ghost history. Package readings contain signature, kind and rule data rather than an assumed post-installation snapshot. -/
theorem declare_package_history {history before after ds declarations entry}
    (snapshot : HistorySnapshot history before.t before.env)
    (readings : List.Forall₂ (DeclarationReading before.t before.env) ds.val declarations)
    (entryInstalled : entry.installed = declarations.map PackageDeclaration.installed)
    (accepted : inductive.declare before ds = ok (.Ok (), after)) :
    HistorySnapshot (history ++ [entry]) after.t after.env := by
  obtain ⟨environment, rfl, trace⟩ := declare_spec accepted
  exact trace.package_history snapshot readings entryInstalled

end Kernel.Proof.Inductive
