import Layered.Stateful.DagSim
import ReleaseAudit.Check
import ReleaseAudit.StatementCheck

/-! The multi-process DAG soundness theorem as built: its contract, the declarations and imports
of the modules that state it plus its reached statement declarations, and the elaborated type and
definition graph of everything its statement reaches.

Unlike the session export (`ReleaseAudit.Statement`), whose nine pure statement files are checked
by `statement-files.tsv` and `check-statement-files.py`, `Layered.Stateful.kernel_sound_dag` and
its statement modules (`DagTypes`, `DagHost`, `PureProgramM6`, `DagSim`) carry proof bodies and
auxiliary lemmas (`DagWiring.wf`, `DagWiring.runMono`, `receiverAccessM6_argsAt`, and the proof of
`kernel_sound_dag`). The session file-level verifier is therefore kept strictly session-only;
this root audits the DAG export through its elaborated declaration manifest
(`dag-statement-declarations.tsv`) and semantic contract manifest (`dag-statement.tsv`). -/

namespace ReleaseAudit.DagStatementAudit

open Leap.Statement Leap.EndStatement Layered.Stateful

#audit_export Layered.Stateful.kernel_sound_dag :
    ∀ (b : BuildIdentity), auditArg% host (ExtractionAndHostPremises b) →
      KernelSoundDagConclusion b

#audit_reached_declarations "audit/contracts/dag-statement-declarations.tsv"
  Layered.Stateful.kernel_sound_dag
  Layered.Stateful.DagTypes Layered.Stateful.DagHost Layered.Host.PureProgramM6

#audit_contracts "audit/contracts/dag-statement.tsv"

end ReleaseAudit.DagStatementAudit
