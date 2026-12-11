module

public import LeapRefinement.Host.ActivationHistory
public import LeapRefinement.Host.BodyComposition

/-! The declaring instruction reads its reply on return. -/

@[expose] public section

namespace Leap.Host.Occurrence

abbrev DeclaringSite := Generated.Site.declaring_parse_Input_install

def declaringEntryCode {A : ABI} (arg : Generated.Arg DeclaringSite) :
    EntryCode (Entry.site (A := A) DeclaringSite arg) :=
  ⟨_, Body.read (σ := Generated.signature) DeclaringSite arg, id⟩

theorem declaringEntry_returns {A : ABI} (ticket : Nat) (v : Generated.Reply DeclaringSite) :
    FinishedFrom (declaringEntryCode (A := A) ()).body (.running none)
      (returnInputs ⟨DeclaringSite, (), v, ticket⟩) v :=
  ⟨some v, .enter rfl (.leave rfl (.stop _)), rfl⟩

/-- The value that finishes the leaf and resumes its parent is its reply. -/
theorem BoundaryStep.declaring_result {A p} {code : CodeTable A} {ops : PublicOps A p}
    {atom history s t} {owner : Activation p} {ticket v}
    (head : BoundaryStep (code := code) ops atom history s
      ⟨owner, .returnSite ⟨DeclaringSite, (), v, ticket⟩⟩ t)
    (prev : ActivationHistory history s.activations) :
    FinishedAt code ⟨owner.lane, ⟨ticket⟩⟩ (.site DeclaringSite ()) v
      (history ++ [⟨owner, .returnSite ⟨DeclaringSite, (), v, ticket⟩⟩]) :=
  head.stack.finished_site prev rfl rfl

end Leap.Host.Occurrence
