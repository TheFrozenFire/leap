import Proof.Nbe.ReductionIotaRule
import Proof.Nbe.StructuralNames
import Proof.Nbe.TermMetadataBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe.NeedsBR

/-- Every installed recursor rule body is read without term-level local assignments. -/
theorem ruleSyntax_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    RuleSyntaxSpec W names := by
  intro self G Δ n d np ni nm nmin rules k induct rule hi hd hk hm
  rcases hi.world.decls n with ⟨raw, di, found, declared, read⟩ | ⟨_, absent⟩
  · rw [hd] at declared
    cases declared
    obtain ⟨ci, readDecl⟩ := hi.world.installedDecl found
    cases readDecl with
    | decl cv kind =>
      rw [← read.kind, hk] at kind
      cases kind with
      | recursor rulesRead =>
        obtain ⟨r, _, bodyRead⟩ := Spec.forall₂_mem_left rulesRead hm
        cases bodyRead with
        | rule _ body => exact hi.noFree_of_noLocals body
  · rw [hd] at absent
    cases absent
end Kernel.Proof.Nbe.NeedsBR
