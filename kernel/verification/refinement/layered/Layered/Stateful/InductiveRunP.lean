import Layered.Stateful.DeclareInstallP

/-!
# The inductive arm on the generated run (m3-inductive §1.4, §1.7)

The entry statements of the inductive block take the generated run of the called body on a legal
cursor, as the other declare arms do. The `Arc::get_mut` reply of `save_decls` is the cursor's reply.
The run of `check_block` is split once at `take_package_store` (`take_package_store_frameP`); the
continuation is the `check_block_with_store` run at the recorded store and the remaining cursor,
then `return_package_verdicts`. The package recording may consume a true poll and record a negative
native verdict on an accepting run, so no all-false history of the whole run is assumed: the false-poll
simulation of §1.7 to the source function with the sealed load applies to the particular accepting
checking subruns where it is proved, its all-false premise concerns the consumed segment of that
subrun, and that a true poll there gives a refusal is its own obligation. Refusal and cancellation
frames are on the run.
-/

set_option autoImplicit false

namespace Layered.Stateful

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Layered.Sim Layered.Session Layered.Check

/-- §1.7, run form of `inductive_add_typed_body_ok` and `inductive_add_typed_body_err`: a generated
`add_typed` run on a legal cursor either accepts with the checked inductive entry or refuses with the
failed core, cancellation included. -/
theorem inductive_add_typed_runP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature} {block : declaration.InductiveBlock}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.add_typed s block) q = .ok (result, s')) :
    (result = .Ok () →
      ∃ b sp rs g',
        DenotesInductiveBlock s block b ∧
        sp ⊆ Model.spelledNames ∧
        Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
        Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
        ((b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
          Model.RefsInCone sp k.entries (.inductive b.params b.types) rs) ∧
        ArenasExtend s s' ∧
        Rep s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] } g' ctr) ∧
    (∀ err, result = .Err err → IndFailCore s k g ctr s') := by
  sorry

/-- §1.4 and §1.7, run form of `check_block_reply_safe_run`: a safe block accepted by the generated
`check_block` run on a legal cursor. -/
theorem check_block_safe_runP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : Model.BlockDecl}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hden : DenotesBlockInputs s inds.val ctors.val header b)
    (hidC : ∀ c ∈ ctors.val, c.d.identity = none)
    (hord : CtorsFamilyMajor inds.val ctors.val)
    (hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.check_block s inds ctors header .Generated) q =
      .ok (.Ok (), s')) :
    ∃ (rs : List Model.Row) (sp : List Model.Name) (syn : Model.BlockSyn b) (g' : RepGhost),
      sp ⊆ Model.spelledNames ∧
      (∀ nm, nm ∈ Model.spelledNames → (∃ r ∈ Model.logical k.entries, r.name = nm) → nm ∈ sp) ∧
      Model.BlockFresh (Model.logical k.entries) (Model.flaggedNames k.entries) rs ∧
      (∀ r ∈ rs, Model.ReservedOK (Model.logical k.entries) r) ∧
      Model.BlockLayoutPos (Model.logical k.entries) b syn rs ∧
      (Model.RowRefsClosed (Model.cone sp k.entries (.inductive b.params b.types) rs) →
        ∀ (P : Model.Pred) (ν : Model.Renaming),
        Model.Hosts P ν (Model.cone sp k.entries (.inductive b.params b.types) rs) → Model.RecStable ν rs →
        (∀ r ∈ rs, (r.rename ν).name ∉ P.rows.map (·.name)) →
        Nonempty (Model.BlockEv P (b.rename ν)
          ((syn.keep fun n => (Model.coneClosed sp k.entries (.inductive b.params b.types) rs).contains n).rename ν))) ∧
      Model.RefsInCone sp k.entries (.inductive b.params b.types) rs ∧
      ArenasExtend s s' ∧
      Rep s' { k with entries := k.entries ++ [⟨(.inductive b.params b.types), rs, true, sp⟩] } g' ctr := by
  sorry

/-- §2.6 and §1.7, run form of `inductive_unsafe_block_body_sim`. -/
theorem check_block_unsafe_runP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : Model.BlockDecl}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hden : DenotesBlockInputs s inds.val ctors.val header b)
    (hidC : ∀ c ∈ ctors.val, c.d.identity = none)
    (hunsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = false)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.check_block s inds ctors header .Generated) q =
      .ok (.Ok (), s')) :
    ∃ rs sp g',
      sp ⊆ Model.spelledNames ∧
      Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
      Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
      ArenasExtend s s' ∧
      Rep s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] } g' ctr := by
  sorry

/-- §1.6 and §1.7, run form of `inductive_check_block_body_frame`: on every result of a generated
`check_block` run on a legal cursor, refusal and cancellation included, the arenas extend and the failed
core from the entry input holds. -/
theorem check_block_frame_runP {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hext₀ : ArenasExtend s₀ s) (hrep : Rep s k g ctr)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.check_block s inds ctors header .Generated) q = .ok (r, s')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' := by
  sorry

end Layered.Stateful
