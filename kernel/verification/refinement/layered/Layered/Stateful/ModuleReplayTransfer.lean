import Layered.Check.ModuleDeclarationReads
import Layered.Check.ModuleTermReads
import Layered.Stateful.Module
import Layered.Check.ModuleDirectory
import Layered.Stateful.DeclareNodeP
import LeapRefinement.Transfer.Twin.ParseViewNames
import LeapRefinement.Transfer.Twin.ParseInstallM4
import LeapRefinement.Transfer.Twin.DeclarationM4

/-! Source replay for the artifact reader's packed table and declaration operands. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Statement Leap.Host Leap.Host.PureRun Leap.Host.Transfer Leap.Host.Accessors
open Leap.Host.Occurrence

namespace Layered.Stateful.ImportTransfer

/-- A returning run on legal replies agrees with the extracted reader. -/
def ReplayTransfer (owner : Option InputId) {α : Type}
    (body : Body pureSignature α) (src : Result α) : Prop :=
  ∀ q rest out, AllReplies (LegalReply pureClosures owner) q →
    body.eval body.entry q = .ok (out, rest) → src = .ok out

private theorem next_replay_replies {owner : Option InputId} {α : Type}
    {body : Body pureSignature α} {q rest : Cursor pureSignature} {out : α}
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : body.eval body.entry q = .ok (out, rest)) :
    AllReplies (LegalReply pureClosures owner) rest := by
  obtain ⟨_, split⟩ := body_prefix _ _ run
  exact allReplies_suffix (split ▸ legal)

private def ReplayTermsOK (s : parse.Input) : Prop :=
  TermStoreWF s.t.scope ∧ HintBasesUnpacked s.t.scope.hints ∧
  ArenaWF s.env.names ∧ ∀ fm, s.env.decls.flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries

private theorem replay_construct_artifact_src {s : parse.Input} {node : expr_ast.Node}
    {leaf : Bool} {fresh : Option U32} {scope : scope_backend.Storage} {owner : Option InputId}
    {q rest : Cursor pureSignature} (physical : ReplayTermsOK s)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.construct_artifact s.t.scope node leaf).eval
      (Twin.Body.Kernel.scope_backend.Storage.construct_artifact s.t.scope node leaf).entry q =
        .ok ((fresh, scope), rest)) :
    scope_backend.Storage.construct_artifact s.t.scope node leaf = .ok (fresh, scope) ∧
      ReplayTermsOK { s with t := { s.t with scope } } := by
  obtain ⟨store, hints, names, decls⟩ := physical
  have call := scope_backend.Storage.construct_artifact_src store legal run
  have source : s.t.scope.node node leaf true = .ok (fresh, scope) := call
  have preserved := (construct_artifact_backing (t := s.t) call).1
  have wf := Layered.Terms.storage_node_spec store source
  have safe : TermStoreWF scope := by
    cases fresh with
    | none => rw [show scope = s.t.scope from wf]; exact store
    | some _ => exact wf.1
  exact ⟨call, safe, preserved.hintBasesUnpacked hints, names, decls⟩

private theorem replay_term_bv {a b : U8} (same : a.bv = b.bv) : a = b :=
  congrArg UScalar.mk same

private abbrev ReplayTermArgs :=
  Slice parse.artifact.InstalledRows × Slice U32 × Slice Usize × parse.Input × parse.artifact.wire.Reader ×
    parse.artifact.arena.Rows × alloc.vec.Vec parse.artifact.arena.Needs × parse.artifact.arena.Needs × Usize × Usize

private abbrev ReplayTermStop :=
  core.result.Result ((alloc.vec.Vec parse.artifact.arena.Needs) × parse.artifact.arena.Needs)
    (error_ast.Error error.Diagnostic)

private abbrev ReplayTermOutput :=
  (ReplayTermStop × parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows) ⊕
    ((alloc.vec.Vec parse.artifact.arena.Needs) × parse.artifact.arena.Needs × parse.Input ×
      parse.artifact.wire.Reader × parse.artifact.arena.Rows)

private abbrev ReplayTermMBody (α : Type) :=
  MBody pureSignature Unit (fun _ => ReplayTermArgs) (fun _ => ReplayTermOutput) α

private abbrev ReplayTermDecode :=
  (parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Needs × parse.artifact.arena.Needs × Bool ×
    expr_ast.Node) ⊕ (ReplayTermStop × parse.Input × parse.artifact.wire.Reader)

private abbrev ReplayTermDecodeStop := ReplayTermStop × parse.Input × parse.artifact.wire.Reader

private abbrev ReplayTermIntermediate :=
  ReplayTermDecodeStop ⊕ (parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Needs ×
    parse.artifact.arena.Needs × Bool × expr_ast.Node)

private noncomputable def replayTermDecoder (p : ReplayTermArgs)
    (a : core.result.Result U8 (error_ast.Error error.Diagnostic) × parse.artifact.wire.Reader)
    (a_1 : U8) (a_2 : parse.artifact.arena.Needs) : ReplayTermMBody ReplayTermDecode :=
  let source (tag : U8) : Result ReplayTermDecode :=
    Layered.Check.ModuleCodec.readTermFields p.1 p.2.1 p.2.2.1 p.2.2.2.1 a.2 p.2.2.2.2.2.1
      p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 a_2 tag
  if h : a_1.bv = 0#8 then
    MBody.lift (Eq.ndrec_symm (motive := fun _ => Result ReplayTermDecode) (source 0#u8) h)
  else if h : a_1.bv = 1#8 then
    MBody.lift (Eq.ndrec_symm (motive := fun _ => Result ReplayTermDecode) (source 1#u8) h)
  else if a_1.bv = 2#8 then
      (MBody.lift a.2.row).bind fun a =>
        (core.result.Result.casesOn (motive := fun _ => ReplayTermMBody ReplayTermIntermediate) a.1
              (fun a_3 =>
                (MBody.lift
                      (parse.artifact.arena.resolve a_3 p.2.2.2.2.2.1 p.1
                        parse.artifact.arena.Table.Declarations)).bind
                  fun a_4 =>
                  (core.result.Result.casesOn (motive := fun _ => ReplayTermMBody ReplayTermIntermediate) a_4
                        (fun a_5 =>
                          ((if a_3.slot = parse.artifact.wire.SELF_SLOT then
                                MBody.lift do
                                  let i1 ← lift (UScalar.cast UScalarTy.Usize a_3.index)
                                  let i2 ← p.2.1.index_usize i1
                                  let i3 ← lift (UScalar.cast UScalarTy.Usize a_3.index)
                                  let arity ← p.2.2.1.index_usize i3
                                  Result.ok
                                      (Sum.inl
                                        (p.2.2.2.1, a.2,
                                          { block := i2, nat := a_2.nat,
                                            string := a_2.string },
                                          arity))
                              else
                                (MBody.ofBody
                                      (Twin.Body.Kernel.env.Environment.get p.2.2.2.1.env
                                        a_5)).bind
                                  fun a_6 =>
                                  MBody.lift
                                    (match a_6 with
                                    | core.result.Result.Ok val3 =>
                                      let arity := val3.params.len;
                                      Result.ok (Sum.inl (p.2.2.2.1, a.2, a_2, arity))
                                    | core.result.Result.Err e =>
                                      Result.ok
                                        (Sum.inr
                                          (core.result.Result.Err e, p.2.2.2.1, a.2)))) :
                                ReplayTermMBody ((parse.Input × parse.artifact.wire.Reader ×
                                  parse.artifact.arena.Needs × Usize) ⊕ ReplayTermDecodeStop)).bind
                            fun a =>
                            MBody.lift do
                              let s5 : ReplayTermIntermediate ←
                                match a with
                                  | Sum.inl t =>
                                    let (input1, reader3, required1, arity) := t
                                    do
                                    let (r3, reader4) ←
                                      parse.artifact.arena.read_arguments reader3
                                          p.2.2.2.2.2.1 p.1 arity
                                    match r3 with
                                      | core.result.Result.Ok val3 =>
                                        let (levels, parameters) := val3
                                        let s6 := levels.deref;
                                        do
                                        let ua ← term.universe_args s6
                                        Result.ok
                                            (Sum.inr
                                              (input1, reader4, p.2.2.2.2.2.2.2.1, required1, parameters,
                                                expr_ast.Node.Const a_5 ua))
                                      | core.result.Result.Err e =>
                                        Result.ok
                                          (Sum.inl
                                            (core.result.Result.Err e, input1, reader4))
                                  | Sum.inr t => Result.ok (Sum.inl t)
                              match s5 with
                                | Sum.inl val => Result.ok s5
                                | Sum.inr val => Result.ok s5)
                        fun a_5 =>
                        MBody.lift
                          (Result.ok (Sum.inl (core.result.Result.Err a_5, p.2.2.2.1, a.2)))).bind
                    fun a =>
                    MBody.lift
                      (match a with
                      | Sum.inl val => Result.ok a
                      | Sum.inr val => Result.ok a))
              fun a_3 =>
              MBody.lift
                (Result.ok (Sum.inl (core.result.Result.Err a_3, p.2.2.2.1, a.2)))).bind
          fun a =>
          MBody.lift
            (match a with
            | Sum.inl t => Result.ok (Sum.inr t)
            | Sum.inr t => Result.ok (Sum.inl t))
  else
    MBody.lift
      (if h : a_1.bv = 6#8 then Eq.ndrec_symm (motive := fun _ => Result ReplayTermDecode) (source 6#u8) h
       else if h : a_1.bv = 7#8 then Eq.ndrec_symm (motive := fun _ => Result ReplayTermDecode) (source 7#u8) h
       else if h : a_1.bv = 8#8 then Eq.ndrec_symm (motive := fun _ => Result ReplayTermDecode) (source 8#u8) h
       else if h : a_1.bv = 9#8 then Eq.ndrec_symm (motive := fun _ => Result ReplayTermDecode) (source 9#u8) h
       else Layered.Check.ModuleCodec.readTermBinary p.1 p.2.2.2.1 a.2 p.2.2.2.2.2.1
         p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 a_2 a_1)

private theorem replay_term_decoder_src {owner : Option InputId} {p : ReplayTermArgs}
    {a : core.result.Result U8 (error_ast.Error error.Diagnostic) × parse.artifact.wire.Reader}
    {code : U8} {required : parse.artifact.arena.Needs} {q rest : Cursor pureSignature} {out : ReplayTermDecode}
    {calls : Unit → ReplayTermArgs → Core pureSignature ReplayTermOutput}
    (phys : ReplayTermsOK p.2.2.2.1) (legal : AllReplies (LegalReply pureClosures owner) q)
    (decodeRun : (replayTermDecoder p a code required).evalWith calls (replayTermDecoder p a code required).entry
      q = Result.ok (out, rest)) :
    Layered.Check.ModuleCodec.readTermFields p.1 p.2.1 p.2.2.1 p.2.2.2.1 a.2 p.2.2.2.2.2.1
      p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 required code = Result.ok out := by
  unfold replayTermDecoder at decodeRun
  unfold Layered.Check.ModuleCodec.readTermFields
  split
  all_goals try exact (MBody.evalWith_lift_ok decodeRun).1
  · unfold Layered.Check.ModuleCodec.readTermConstant
    obtain ⟨⟨readRow, tail⟩, atRow, decodeRun⟩ := bind_lift_ok decodeRun
    rw [atRow, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨decoded, _, branchRun, finish⟩ := MBody.evalWith_bind_ok decodeRun
    refine Layered.Check.bind_ok_of (a := decoded) ?_ (MBody.evalWith_lift_ok finish).1
    cases readRow with
    | Err err => exact (MBody.evalWith_lift_ok branchRun).1
    | Ok key =>
      obtain ⟨resolved, atResolved, branchRun⟩ := bind_lift_ok branchRun
      refine Layered.Check.bind_ok_of atResolved ?_
      obtain ⟨resolvedNode, _, keyRun, finish⟩ := MBody.evalWith_bind_ok branchRun
      refine Layered.Check.bind_ok_of (a := resolvedNode) ?_ (MBody.evalWith_lift_ok finish).1
      cases resolved with
      | Err err => exact (MBody.evalWith_lift_ok keyRun).1
      | Ok handle =>
        obtain ⟨target, _, targetRun, buildRun⟩ := MBody.evalWith_bind_ok keyRun
        refine Layered.Check.bind_ok_of (a := target) ?_ (MBody.evalWith_lift_ok buildRun).1
        by_cases same : key.slot = parse.artifact.wire.SELF_SLOT
        · rw [ite_eq_left same]
          exact (MBody.evalWith_lift_ok ((evalWith_dite_pos same).symm.trans targetRun)).1
        · rw [ite_eq_right same]
          replace targetRun := (evalWith_dite_neg same).symm.trans targetRun
          obtain ⟨decl, _, readDecl, finish⟩ := bind_body_ok targetRun
          exact Layered.Check.bind_ok_of
            (env.Environment.get_src phys.2.2.2 phys.2.2.1 legal readDecl)
            (MBody.evalWith_lift_ok finish).1
  · have n0 : code.bv ≠ 0#8 := fun h => (by assumption : code ≠ 0#u8) (replay_term_bv h)
    have n1 : code.bv ≠ 1#8 := fun h => (by assumption : code ≠ 1#u8) (replay_term_bv h)
    have n2 : code.bv ≠ 2#8 := fun h => (by assumption : code ≠ 2#u8) (replay_term_bv h)
    have n6 : code.bv ≠ 6#8 := fun h => (by assumption : code ≠ 6#u8) (replay_term_bv h)
    have n7 : code.bv ≠ 7#8 := fun h => (by assumption : code ≠ 7#u8) (replay_term_bv h)
    have n8 : code.bv ≠ 8#8 := fun h => (by assumption : code ≠ 8#u8) (replay_term_bv h)
    have n9 : code.bv ≠ 9#8 := fun h => (by assumption : code ≠ 9#u8) (replay_term_bv h)
    replace decodeRun := (evalWith_dite_neg n0).symm.trans decodeRun
    replace decodeRun := (evalWith_dite_neg n1).symm.trans decodeRun
    replace decodeRun := (evalWith_dite_neg n2).symm.trans decodeRun
    simpa only [n6, n7, n8, n9, ↓reduceDIte] using (MBody.evalWith_lift_ok decodeRun).1

private abbrev ReplayTermNext :=
  parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows × alloc.vec.Vec parse.artifact.arena.Needs ×
    parse.artifact.arena.Needs × Usize × Usize

private abbrev ReplayTermWriteStep := ReplayTermDecodeStop ⊕ ReplayTermNext

private noncomputable def replayWriteTermOutcome (p : ReplayTermArgs)
    (value : parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Needs ×
      parse.artifact.arena.Needs × Bool × expr_ast.Node)
    (out : Option U32 × scope_backend.Storage) : Result ReplayTermWriteStep := do
  let (key, scope) := out
  let status ← core.option.Option.ok_or key (toStr "invalid kernel artifact term")
  match status with
  | .Ok key =>
    let terms ← p.2.2.2.2.2.1.terms.push key
    let needs ← p.2.2.2.2.2.2.1.push value.2.2.2.1
    let next ← lift (p.2.2.2.2.2.2.2.2.2.wrapping_add 1#usize)
    Result.ok (.inr ({ value.1 with t := { value.1.t with scope } }, value.2.1,
      { p.2.2.2.2.2.1 with terms }, needs, value.2.2.1, p.2.2.2.2.2.2.2.2.1, next))
  | .Err err =>
    let err ← error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str.«from» err
    Result.ok (.inl (.Err err, { value.1 with t := { value.1.t with scope } }, value.2.1))

private noncomputable def replayTermWriter (p : ReplayTermArgs) (decoded : ReplayTermDecode) :
    ReplayTermMBody ReplayTermWriteStep :=
  match decoded with
  | .inl value =>
    (MBody.ofBody (Twin.Body.Kernel.scope_backend.Storage.construct_artifact
      value.1.t.scope value.2.2.2.2.2 value.2.2.2.2.1)).bind fun out =>
      MBody.lift (replayWriteTermOutcome p value out)
  | .inr stopped => MBody.lift (Result.ok (.inl stopped))

private noncomputable def replayTermMember (p : ReplayTermArgs) : ReplayTermMBody ReplayTermOutput :=
  if p.2.2.2.2.2.2.2.2.2 < p.2.2.2.2.2.2.2.2.1 then
    (MBody.lift p.2.2.2.2.1.byte).bind fun first =>
      (core.result.Result.casesOn (motive := fun _ => ReplayTermMBody ReplayTermWriteStep) first.1
        (fun tag =>
          (MBody.lift parse.artifact.arena.Needs.Insts.CoreDefaultDefault.default).bind fun required =>
            (replayTermDecoder p first tag required).bind fun decoded =>
              (replayTermWriter p decoded).bind fun written =>
                MBody.lift (match written with
                  | .inl _ => Result.ok written
                  | .inr _ => Result.ok written))
        (fun err => MBody.lift (Result.ok (.inl (.Err err, p.2.2.2.1, first.2))))).bind fun written =>
        Sum.casesOn written
          (fun stopped => MBody.lift (let (status, input, tail) := stopped
            Result.ok (.inl (status, input, tail, p.2.2.2.2.2.1))))
          (fun next => MBody.call ()
            (p.1, p.2.1, p.2.2.1, next.1, next.2.1, next.2.2.1, next.2.2.2.1,
              next.2.2.2.2.1, next.2.2.2.2.2.1, next.2.2.2.2.2.2))

  else
    MBody.lift (Result.ok (.inr (p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.1,
      p.2.2.2.2.1, p.2.2.2.2.2.1)))

private theorem replay_term_member_eq (p : ReplayTermArgs) :
    Twin.Body.Kernel.parse.artifact.arena.read_terms_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1
      p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2 =
    Body.mutual (Function.const Unit replayTermMember) () p := by
  obtain ⟨imports, blocks, arities, input, reader, rows, needs, literals, count, i⟩ := p
  rw [Twin.Body.Kernel.parse.artifact.arena.read_terms_loop.eq_body]
  congr 1
  funext member args
  unfold replayTermMember
  dsimp only [Function.const]
  by_cases next : args.2.2.2.2.2.2.2.2.2 < args.2.2.2.2.2.2.2.2.1
  · simp only [next, ↓reduceDIte, ↓reduceIte]
    congr 1
    funext read
    obtain ⟨status, afterTag⟩ := read
    cases status with
    | Ok tag =>
      dsimp! only
      congr 1
      congr 1
      funext required
      congr 1
      funext decoded
      cases decoded <;> rfl
    | Err error => rfl
  · simp only [next, ↓reduceDIte, ↓reduceIte]

-- The source match covers the nested decode and validation branches for every tag.
private theorem replay_terms_loop_src {owner : Option InputId}
    {imported : Slice parse.artifact.InstalledRows} {blocks : Slice U32} {arities : Slice Usize}
    {input : parse.Input} {reader : parse.artifact.wire.Reader} {rows : parse.artifact.arena.Rows}
    {needs : alloc.vec.Vec parse.artifact.arena.Needs} {literals : parse.artifact.arena.Needs}
    {count i : Usize} {q rest : Cursor pureSignature} {out} (phys : ReplayTermsOK input)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (ran : (Twin.Body.Kernel.parse.artifact.arena.read_terms_loop
        imported blocks arities input reader rows needs literals count i).eval
      (Twin.Body.Kernel.parse.artifact.arena.read_terms_loop
        imported blocks arities input reader rows needs literals count i).entry q = .ok (out, rest)) :
    parse.artifact.arena.read_terms_loop imported blocks arities input reader rows needs literals count i =
      .ok out := by
  rw [replay_term_member_eq (imported, blocks, arities, input, reader, rows, needs, literals, count, i)] at ran
  refine (Body.mutual_spec (spec := fun _ (a : _ × _ × _ × _ × _ × _ × _ × _ × _ × _) q result rest =>
    (∃ used, q = used ++ rest) ∧
    (ReplayTermsOK a.2.2.2.1 → AllReplies (LegalReply pureClosures owner) q →
      parse.artifact.arena.read_terms_loop a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1
        a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2.1
        a.2.2.2.2.2.2.2.2.2 = .ok result)) _
    ?_ () (imported, blocks, arities, input, reader, rows, needs, literals, count, i) q out rest ran).2 phys legal
  intro _ args calls ih start result stop run
  have pre := fun c a q value rest call => (ih c a q value rest call).1
  refine ⟨member_prefix pre _ _ run, ?_⟩
  intro phys legal
  obtain ⟨imported, blocks, arities, s, reader, rows, needs, literals, count, i⟩ := args
  clear ran
  rw [parse.artifact.arena.read_terms_loop.eq_1]
  unfold replayTermMember at run
  dsimp only at run ⊢
  by_cases more : i < count
  · replace run := (evalWith_dite_pos more).symm.trans run
    simp only [more, ↓reduceIte]
    obtain ⟨⟨read, afterTag⟩, tag, run⟩ := bind_lift_ok run
    refine Layered.Check.bind_ok_of tag ?_
    obtain ⟨step, mid, stepRun, tailRun⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, split⟩ := member_prefix pre _ _ stepRun
    have legalTail := allReplies_suffix (split ▸ legal)
    refine Layered.Check.bind_ok_step (a := step) (P := fun value => ∀ next, value = .inr next → ReplayTermsOK next.1) ?_ ?_
    · cases read with
      | Err error =>
        have atStep := (MBody.evalWith_lift_ok stepRun).1
        exact ⟨atStep, fun _ next => by
          cases Result.ok_injective (atStep.trans (congrArg Result.ok next))⟩
      | Ok code =>
        obtain ⟨required, defaults, stepRun⟩ := bind_lift_ok stepRun
        dsimp only
        rw [defaults, bind_ok]
        obtain ⟨node, qNode, decodeRun, writeRun⟩ := MBody.evalWith_bind_ok stepRun
        obtain ⟨written, _, writeRun, normalized⟩ := MBody.evalWith_bind_ok writeRun
        obtain ⟨_, split⟩ := member_prefix pre _ _ decodeRun
        have legalWrite := allReplies_suffix (split ▸ legal)
        refine Layered.Check.bind_ok_path (a := node) (b := step)
          (Q := fun value => ∀ next, value = .inr next → ReplayTermsOK next.1)
          (P := fun value => ∀ next, value = .inl next → next.1 = s) ?_ ?_
        · have source := replay_term_decoder_src phys legal decodeRun
          refine ⟨source, ?_⟩
          intro next selected
          cases selected
          exact (Layered.Check.ModuleCodec.read_term_fields tag source).1
        · intro unchanged
          have normalizedAt := (MBody.evalWith_lift_ok normalized).1
          refine Layered.Check.bind_ok_path (a := written) (b := step)
            (Q := fun value => ∀ next, value = .inr next → ReplayTermsOK next.1)
            (P := fun value => ∀ next, value = .inr next → ReplayTermsOK next.1) ?_ ?_
          · unfold replayTermWriter at writeRun
            cases node with
            | inr declined =>
              have atWritten := (MBody.evalWith_lift_ok writeRun).1
              exact ⟨atWritten, fun _ next => by
                cases Result.ok_injective (atWritten.trans (congrArg Result.ok next))⟩
            | inl built =>
              have same := unchanged _ rfl
              clear unchanged
              obtain ⟨src, rd, literal, required, leaf, node⟩ := built
              dsimp only at same
              subst src
              obtain ⟨⟨found, scope⟩, _, call, writeRun⟩ := bind_body_ok writeRun
              obtain ⟨write, nextPhys⟩ := replay_construct_artifact_src phys legalWrite call
              have returned := (MBody.evalWith_lift_ok writeRun).1
              unfold replayWriteTermOutcome at returned
              refine ⟨Layered.Check.bind_ok_of write returned, ?_⟩
              intro next isNext
              have reached := returned.trans (congrArg Result.ok isNext)
              obtain ⟨status, _, reached⟩ := bind_eq_ok reached
              cases status with
              | Err err =>
                obtain ⟨_, _, reached⟩ := bind_eq_ok reached
                cases Result.ok_injective reached
              | Ok key =>
                iterate 3 obtain ⟨_, _, reached⟩ := bind_eq_ok reached
                cases Sum.inr.inj (Result.ok_injective reached)
                exact nextPhys
          · intro keep
            have same : written = step := by
              cases written <;> exact Result.ok_injective normalizedAt
            exact ⟨normalizedAt, fun next h => keep _ (same.trans h)⟩
    · intro keep
      cases step with
      | inl refusal => exact (MBody.evalWith_lift_ok tailRun).1
      | inr next => exact (ih () _ _ _ _ (MBody.evalWith_call_ok tailRun)).2 (keep _ rfl) legalTail
  · replace run := (evalWith_dite_neg more).symm.trans run
    simp only [more, ↓reduceIte]
    exact (MBody.evalWith_lift_ok run).1

private theorem replay_read_terms_src {owner : Option InputId}
    {imported : Slice parse.artifact.InstalledRows} {blocks : Slice U32} {arities : Slice Usize}
    {input : parse.Input} {reader : parse.artifact.wire.Reader} {rows : parse.artifact.arena.Rows}
    {q rest : Cursor pureSignature} {out} (phys : ReplayTermsOK input)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (ran : (Twin.Body.Kernel.parse.artifact.arena.read_terms input reader imported rows blocks arities).eval
      (Twin.Body.Kernel.parse.artifact.arena.read_terms input reader imported rows blocks arities).entry q =
        .ok (out, rest)) :
    parse.artifact.arena.read_terms input reader imported rows blocks arities = .ok out := by
  rw [Twin.Body.Kernel.parse.artifact.arena.read_terms.eq_body] at ran
  unfold parse.artifact.arena.read_terms
  obtain ⟨literals, defaultAt, ran⟩ := body_bind_lift_ok ran
  obtain ⟨⟨amount, _⟩, countAt, ran⟩ := body_bind_lift_ok ran
  refine Layered.Check.bind_ok_of defaultAt (Layered.Check.bind_ok_of countAt ?_)
  cases amount with
  | Err err => exact (body_lift_ok ran).1
  | Ok count =>
    obtain ⟨_, _, loop, ran⟩ := body_bind_ok ran
    exact Layered.Check.bind_ok_of (replay_terms_loop_src phys legal loop) (body_lift_ok ran).1

/-- Transfer the directory reader and retain the view backings for subsequent operand reads. -/
theorem read_terms_src {owner : Option InputId}
    {imported : Slice parse.artifact.InstalledRows} {blocks : Slice U32} {arities : Slice Usize}
    {input : parse.Input} {reader : parse.artifact.wire.Reader} {rows : parse.artifact.arena.Rows}
    {table : U32 → Option env.Decl} (packed : RepPacked input table) :
    ReplayTransfer owner
      (Twin.Body.Kernel.parse.artifact.arena.read_terms input reader imported rows blocks arities)
      (parse.artifact.arena.read_terms input reader imported rows blocks arities) := by
  intro q rest out legal ran
  exact replay_read_terms_src
    ⟨packed.terms.phys.store.terms.store, packed.hintBasesUnpacked, packed.keys.keys.tables.1,
      fun fm hf => (packed.declsFlat.flatOK fm hf).1⟩ legal ran

end Layered.Stateful.ImportTransfer
