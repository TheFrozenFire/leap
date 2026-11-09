import Proof.Inductive.Needs
import Proof.Nbe.ClosedSubstitutionObstruction

open Aeneas Aeneas.Std

namespace Kernel.Proof.Inductive
open Nbe

/-- Current-world constructor checks exclude the unformed constructor in the closed-substitution fixture. -/
theorem constructorTypesChecked_excludes_fixture {W Δ}
    (checked : Needs.ConstructorTypesChecked W)
    (fixture : ClosedSubstitutionObstruction.Fixture W Δ) : False := by
  have present := fixture.decl 3#u32
  change W.decl 3#u32 = some ClosedSubstitutionObstruction.declarations[3] at present
  obtain ⟨frame, type, _, inference⟩ := checked 3#u32
    ClosedSubstitutionObstruction.declarations[3] 2#u32 1#usize 1#usize present rfl
  exact ClosedSubstitutionObstruction.constructor_signature_untypable fixture inference

end Kernel.Proof.Inductive
