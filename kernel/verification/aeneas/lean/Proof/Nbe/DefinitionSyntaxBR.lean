import Proof.Nbe.NeedsBR
import Proof.Nbe.StructuralNames
import Proof.Nbe.TermMetadataBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe.NeedsBR

/-- Installed definition bodies are read without term-level local assignments. -/
theorem definitionSyntax_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    DefinitionSyntaxSpec W names := by
  intro self G Δ n d value hints hi hd hk
  rcases hi.world.decls n with ⟨raw, di, found, declared, read⟩ | ⟨_, absent⟩
  · rw [hd] at declared
    cases declared
    obtain ⟨ci, readDecl⟩ := hi.world.installedDecl found
    cases readDecl with
    | decl cv kind =>
      rw [← read.kind, hk] at kind
      cases kind with
      | definition body => exact hi.noFree_of_noLocals body
  · rw [hd] at absent
    cases absent
end Kernel.Proof.Nbe.NeedsBR
