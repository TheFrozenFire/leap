import Proof.Spec.History
import Proof.Nbe.SemanticReading
import Proof.Native.CertificateReading
import Proof.Spec.InstalledInductiveModel

open Aeneas Aeneas.Std Result
open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction

open Model Semantics Verify ConLeche.Term

universe v
variable {V : Type v} [SetTheory V]

/-- Every structural constant occurrence is clean, including projection names,
annotations and the recursive constructor expansion of literals. -/
def ExprClean (history : Spec.DeclHistory) (e : Expr) : Prop :=
  ∀ n, Spec.ExprUses e n → Spec.Clean history n

/-- Every constant in an expression is installed and reachable from the
checked declaration through original or installed declaration dependencies. -/
def ExprDependencies (history : Spec.DeclHistory) (root : Name) (e : Expr) : Prop :=
  ∀ n, Spec.ExprUses e n → Spec.Installed history n ∧ Spec.DependsOn history root n

/-- Dependency closure is the bridge from checked-declaration provenance to
clean semantic inputs. Expression support includes all literal expansions. -/
theorem ExprDependencies.clean {history root e} (h : ExprDependencies history root e)
    (hc : Spec.Clean history root) : ExprClean history e :=
  fun n hn => hc.dependency (h n hn).1 (h n hn).2

/-- Original declaration syntax contributes a direct dependency. -/
theorem original_dependency {history root n d} (hd : d ∈ Spec.DeclHistory.originals history)
    (hn : d.name = root) (hu : Spec.SourceDeclUses d n) : Spec.DependsOn history root n :=
  .step (Or.inl ⟨d, hd, hn, hu⟩) .refl

/-- Installed syntax contributes a direct dependency, including definition
values, generated recursor right-hand sides and mutual-package metadata. -/
theorem installed_dependency {history root n d} (hd : d ∈ Spec.DeclHistory.installed history)
    (hn : d.declaration.name = root) (hu : Spec.SourceDeclUses d.declaration n) :
    Spec.DependsOn history root n :=
  .step (Or.inr ⟨d, hd, hn, hu⟩) .refl

/-- Reading another declaration's syntax after delta/iota unfolding preserves
reachability from the checked root. -/
theorem dependencies_unfold {history root owner n d}
    (path : Spec.DependsOn history root owner)
    (hd : d ∈ Spec.DeclHistory.installed history) (hn : d.declaration.name = owner)
    (hu : Spec.SourceDeclUses d.declaration n) : Spec.DependsOn history root n :=
  path.trans (installed_dependency hd hn hu)

/-- The clean-gated constant-membership field of the semantic world. The clean
premise is about the structural name read by the same semantic reading. -/
def CleanConstTyped (history : Spec.DeclHistory) (W : Nbe.World) (R : Nbe.Reading V) : Prop :=
  ∀ n d (us : List Nbe.Lvl) φ C T, W.decl n = some d →
    (∃ nm, Spec.CNameReads R.env n nm ∧ Spec.Clean history nm) →
    d.params.length = us.length → R.ConstDen n us φ C →
    Nbe.TermDen R (Nbe.substOf d.params us φ) (fun _ => pt) (fun _ => pt) d.ty T → C ∈ˢ T

end Kernel.Proof.ModelConstruction
