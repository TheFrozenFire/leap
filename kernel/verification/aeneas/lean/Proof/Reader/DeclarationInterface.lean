import Proof.Reader.FastDeclarationBridge
import Proof.Reader.DeclarationCapture

open Aeneas Aeneas.Std Result
namespace Kernel.Proof.Reader
open Spec
noncomputable section

/-- A successful fast declaration queues the declaration resolved from its complete source line before submission can discard the queue. -/
theorem fast_declaration_captured {before after : parse.Input} {tables : RecordTables}
    {rest decl value theoremFlag len}
    (ht : RecordTablesRead before tables)
    (hp : parse.Input.fast_declaration before rest = ok (some (decl,value,theoremFlag,len)))
    (hc : parse.Input.declaration before decl (some value) theoremFlag = ok (.Ok (),after)) :
    ∃ (j : RecordJson) (source : SourceDecl) (captured : parse.Input) (queued : alloc.vec.Vec parse.Job) (identity : Option (alloc.sync.Arc env.Identity)),
      RecordLine (Shell.firstLine rest.val) j ∧ RecordStep tables j tables (some (.constant source)) ∧
      captured.t = before.t ∧ captured.env = before.env ∧
      alloc.vec.Vec.push captured.jobs ⟨{decl with identity},some value,theoremFlag⟩ = ok queued ∧
      ⟨{decl with identity},some value,theoremFlag⟩ ∈ queued.val ∧
      JobReads captured.t captured.env ⟨{decl with identity},some value,theoremFlag⟩ source := by
  obtain ⟨j, source, hl, hs, hr⟩ := fastDeclarationBridge before tables rest decl value theoremFlag len ht hp
  obtain ⟨captured, queued, identity, hterms, henv, hpush, hmem, hjob⟩ := declaration_captures_reads hr hc
  exact ⟨j,source,captured,queued,identity,hl,hs,hterms,henv,hpush,hmem,hjob⟩

end
end Kernel.Proof.Reader
