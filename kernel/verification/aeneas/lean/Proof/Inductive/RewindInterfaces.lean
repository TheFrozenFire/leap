import Proof.Nbe.SignatureRewind
import Proof.Nbe.StoreReset
import Proof.Inductive.AppendTermInvariant
import Proof.Nbe.StoredSyntax
import Proof.Nbe.FrozenRetraction

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

namespace Needs

/-- Independent proof-argument certificates restrict to a closed declaration world whose syntax is its recorded arena when only appended scratch syntax is removed. The declaration table and authorization are unchanged. -/
def SignatureArgumentRewind : Prop :=
  ∀ (frozen scratch : World) names engine,
    StructuralWorldMatches frozen names engine → frozen.SyntaxStored → frozen.Closed →
    WorldExtends frozen scratch → scratch.decl = frozen.decl →
    (∀ n, scratch.authorized n → frozen.authorized n) →
    ∀ table declaration index, Evidence scratch table .independent (.sigArg declaration index) →
      Evidence frozen table .independent (.sigArg declaration index)

end Needs

/-- Independent signature proof-argument evidence restricts to its stored baseline declaration world. -/
theorem signatureArgumentRewind : Needs.SignatureArgumentRewind := by
  intro frozen scratch names engine matching stored closed growth declarations authorization
    table declaration index evidence frame current allowed
  exact ((evidence frame current allowed).frozen_retraction matching stored closed growth
    declarations authorization True.intro).2

/-- Scratch rewind retains native and absent-argument certificates from the frozen declarations; the proof-argument case follows by supported judgment replay. -/
theorem clearCarries_of_scratch_rewind {frozen scratch : World} {names engine}
    (matching : StructuralWorldMatches frozen names engine) (stored : frozen.SyntaxStored)
    (closed : frozen.Closed)
    (growth : WorldExtends frozen scratch) (declarations : scratch.decl = frozen.decl)
    (authorization : ∀ n, scratch.authorized n → frozen.authorized n) : ClearCarries scratch frozen :=
  ⟨authorization, signatureArgumentRewind frozen scratch names engine matching stored closed growth declarations authorization,
    fun _ _ absent => matching.absentArg_source closed growth declarations absent⟩

/-- Syntax-only scratch growth keeps authorization and declarations definitionally fixed. Its surviving cache certificates restrict by supported judgment replay at rewind. -/
theorem clearCarries_worldWithTerms {W names engine terms}
    (matching : StructuralWorldMatches W names engine) (stored : W.SyntaxStored) (closed : W.Closed)
    (growth : WorldExtends W (worldWithTerms W engine terms)) :
    ClearCarries (worldWithTerms W engine terms) W :=
  clearCarries_of_scratch_rewind matching stored closed growth rfl (fun _ h => h)

end Kernel.Proof.Inductive
