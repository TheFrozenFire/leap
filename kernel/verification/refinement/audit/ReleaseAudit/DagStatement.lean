import Layered.Stateful.DagSim
import ReleaseAudit.Check
import ReleaseAudit.StatementCheck

/-! The multi-process DAG soundness theorem as built: its contract, the declarations and imports
of the modules that state it plus its reached statement declarations, and the elaborated type and
definition graph of everything its statement reaches. -/

namespace ReleaseAudit.DagStatementAudit

open Leap.Statement Leap.EndStatement Layered.Stateful

#audit_export Layered.Stateful.kernel_sound_dag :
    ∀ (b : BuildIdentity) (host : ExtractionAndHostPremises b),
      KernelSoundDagConclusion b

#audit_reached_declarations "audit/contracts/dag-statement-declarations.tsv"
  Layered.Stateful.kernel_sound_dag
  Layered.Stateful.DagTypes Layered.Stateful.DagHost Layered.Host.PureProgramM6

#audit_contracts "audit/contracts/dag-statement.tsv"

end ReleaseAudit.DagStatementAudit
