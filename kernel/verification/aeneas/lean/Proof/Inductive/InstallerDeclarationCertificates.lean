import Proof.Inductive.InstallerAssembly
import Proof.Inductive.DeclarationCheckingSequence

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- A matching installed world supplies every certificate attached to a logical declaration at the raw declaration's name. -/
theorem WorldMatches.installedCertificates {W names engine}
    (matching : WorldMatches W names engine) (raw : env.Decl) :
    Inductive.InstalledDeclarationCertificates W raw :=
  ⟨matching.checkedDeclarations.types raw.name,
    matching.checkedDeclarations.definitions raw.name,
    matching.checkedDeclarations.rules raw.name,
    matching.checkedDeclarations.constructorTypes raw.name,
    matching.constructorFieldLevels raw.name⟩

end Kernel.Proof.Nbe

namespace Kernel.Proof.Inductive
open Nbe

/-- The public installer's matching result supplies package certificates in every subsequent checking world. The same checking extension transports the installer's earlier certificates. -/
theorem InstallerConclusion.checkedPackages {names before after}
    {state : ConstructorState names before}
    (installer : InstallerConclusion state.world names before.en)
    (target : ConstructorState names after) (extension : CheckingJobExtension state target)
    (raw : env.Decl) : InstalledDeclarationCertificates target.world raw :=
  (extension.worldMatches installer.matching).installedCertificates raw

end Kernel.Proof.Inductive
