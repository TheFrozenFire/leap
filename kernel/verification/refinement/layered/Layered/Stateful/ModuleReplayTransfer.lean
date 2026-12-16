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

private theorem replay_check_relocation_src {own : Option InputId} {s : parse.Input} {disp key : U32}
    (phys : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names.base) :
    ReplayTransfer own (Twin.Body.Kernel.parse.artifact.decls.check_relocation s disp key)
      (parse.artifact.decls.check_relocation s disp key) := by
  intro q rest out legal ran
  rw [Twin.Body.Kernel.parse.artifact.decls.check_relocation.eq_body] at ran
  rw [parse.artifact.decls.check_relocation.eq_def]
  by_cases relocated : (key != disp) = true
  · replace ran := (body_dite_pos relocated).symm.trans ran
    rw [ite_eq_left relocated]
    obtain ⟨names, namesAt, ran⟩ := body_bind_lift_ok ran
    obtain ⟨index, indexAt, ran⟩ := body_bind_lift_ok ran
    have same : names = s.env.names := (Result.ok_injective namesAt).symm
    subst names
    obtain ⟨display, _, displayRun, finish⟩ := body_bind_ok ran
    have actual : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names index = .ok display :=
      arena_index_transfer .ArcStr phys legal displayRun
    exact Layered.Check.bind_ok_of namesAt (Layered.Check.bind_ok_of indexAt
      (Layered.Check.bind_ok_of actual (body_lift_ok finish).1))
  · replace ran := (body_dite_neg relocated).symm.trans ran
    rw [ite_eq_right relocated]
    exact (body_lift_ok ran).1

private theorem replay_declaration_name_src {own : Option InputId} {s : parse.Input} {key : U32}
    (decls : ∀ fm, s.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (closures : FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (names : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names.base)
    (keys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord s.env.name_keys.base)
    (interner : ∀ fm, s.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (map : ∀ fm, s.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    ReplayTransfer own (Twin.Body.Kernel.parse.views.Input.replay_declaration_name s key)
      (parse.views.Input.replay_declaration_name s key) := by
  intro q rest out legal ran
  rw [Twin.Body.Kernel.parse.views.Input.replay_declaration_name.eq_body] at ran
  unfold parse.views.Input.replay_declaration_name
  exact parse.views.Input.view_declaration_name_src decls closures names keys interner map legal ran


private def ReplayDirectoryOK (s : parse.Input) : Prop :=
  s.env.compact_name_intern = none ∧ Layered.Check.NameTablesOK s.env ∧
  s.views.«local».flat = none ∧
  FlatBaseOK GetKind.VecU64.kind.record s.views.closures ∧
  FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names.base ∧
  FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord s.env.name_keys.base ∧
  (∀ fm, s.env.name_intern.flat = some fm →
    FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) ∧
  (∀ fm, s.env.name_map.flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) ∧
  (∀ fm, s.env.decls.flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)

private theorem ReplayDirectoryOK.transport {s out : parse.Input} (prior : ReplayDirectoryOK s)
    (compact : out.env.compact_name_intern = none) (tables : Layered.Check.NameTablesOK out.env)
    (names : out.env.names.base = s.env.names.base)
    (keys : out.env.name_keys.base = s.env.name_keys.base)
    (display : out.env.name_map.flat = s.env.name_map.flat)
    (intern : out.env.name_intern.flat = s.env.name_intern.flat)
    (decls : out.env.decls.flat = s.env.decls.flat)
    (localMap : out.views.«local».flat = s.views.«local».flat)
    (closures : out.views.closures = s.views.closures) : ReplayDirectoryOK out := by
  obtain ⟨_, _, localNone, closureOK, namesOK, keysOK, internOK, mapOK, declsOK⟩ := prior
  exact ⟨compact, tables, localMap.trans localNone,
    closures ▸ closureOK, names ▸ namesOK, keys ▸ keysOK, intern ▸ internOK, display ▸ mapOK, decls ▸ declsOK⟩

private theorem ReplayDirectoryOK.str_name {s : parse.Input} {pre key : U32}
    {text : Str} {out : env.Environment} (prior : ReplayDirectoryOK s)
    (call : s.env.str_name pre text = .ok (key, out)) : ReplayDirectoryOK { s with env := out } := by
  obtain ⟨_, _, intern⟩ := Layered.Check.str_name_intern prior.1 call
  obtain ⟨_, _, _, _, _, _, _, rfl, _, _, names, _, keys, display, interner, _⟩ :=
    Layered.Check.intern_name_in_frame (by intro eq; cases eq) intern
  exact prior.transport (Layered.Check.str_name_compact prior.1 call)
    (Layered.Check.str_name_tables prior.2.1 prior.1 call).1 names keys display interner rfl
    rfl rfl

private theorem ReplayDirectoryOK.replay_name {s out : parse.Input} {pre key : U32}
    (prior : ReplayDirectoryOK s)
    (call : parse.views.Input.replay_declaration_name s pre = .ok (key, out)) :
    ReplayDirectoryOK out := by
  unfold parse.views.Input.replay_declaration_name at call
  have frame := (Layered.Check.ModuleCodec.view_declaration_name_frame call).1
  obtain ⟨compact, decls, names, keys, display, interner⟩ :=
    RegisterInstalledProof.decoderNameSteps_backing frame.2.2.2.2 prior.1
  obtain ⟨localMap, _, _⟩ :=
    Layered.Check.ModuleCodec.view_declaration_name_map_backing call
  exact prior.transport compact (frame.2.2.1 prior.2.1 prior.1).1
    names keys display interner (congrArg (·.flat) decls)
    localMap (congrArg (·.2.2.2.1) frame.owners)

private noncomputable abbrev directoryContains := storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
  U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
  U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
  PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord

private theorem replay_directory_contains_src {owner : Option InputId}
    {m : storage.Map U32 (alloc.sync.Arc env.Decl)} {key : U32}
    (backing : ∀ fm, m.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    ReplayTransfer owner
      (Twin.Body.Kernel.storage.Map.contains_key.i2632023131.LeapRefinement.Host.Twin.Bodies.L000_0 m key)
      (directoryContains m key) := by
  intro q rest out legal ran
  rw [Twin.Body.Kernel.storage.Map.contains_key.i2632023131.LeapRefinement.Host.Twin.Bodies.L000_0.eq_body] at ran
  unfold directoryContains storage.Map.contains_key
  obtain ⟨_, _, lookup, finish⟩ := body_bind_ok ran
  exact Layered.Check.bind_ok_of (mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl backing legal lookup)
    (body_lift_ok finish).1

private theorem dir_step {α β : Type} {x : Result α} {f : α → Result β}
    {a : α} {b : β} {P : α → Prop} {Q : β → Prop}
    (read : x = .ok a ∧ P a) (rest : P a → f a = .ok b ∧ Q b) :
    Aeneas.Std.bind x f = .ok b ∧ Q b :=
  let finish := rest read.2
  ⟨Layered.Check.bind_ok_of read.1 finish.1, finish.2⟩

private abbrev DirTransfer (owner : Option InputId) {α : Type}
    (body : Body pureSignature α) (src : Result α) : Prop :=
  ∀ q rest out, AllReplies (LegalReply pureClosures owner) q →
    body.eval body.entry q = .ok (out, rest) → src = .ok out

private abbrev DirNameTransfer (owner : Option InputId) {α : Type}
    (P : α → Prop) (body : Body pureSignature α) (src : Result α) : Prop :=
  ∀ q rest out, AllReplies (LegalReply pureClosures owner) q →
    body.eval body.entry q = .ok (out, rest) → src = .ok out ∧ P out

private abbrev DirectoryReadError := error_ast.Error error.Diagnostic
private abbrev DirectoryReadStatus := core.result.Result Unit DirectoryReadError
private abbrev DirectoryReserved :=
  std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global
private abbrev DirectoryName :=
  parse.Input × parse.artifact.wire.Reader × U32
private abbrev DirectoryStop :=
  DirectoryReadStatus × alloc.vec.Vec U32 × alloc.vec.Vec Usize × alloc.vec.Vec U32 ×
    alloc.vec.Vec Bool × parse.Input × parse.artifact.wire.Reader × alloc.vec.Vec U32 × DirectoryReserved
private abbrev DirectoryNameResult := DirectoryName ⊕ DirectoryStop

private def finishGeneratedDirectoryName (dir : parse.artifact.decls.Directory) (s : parse.Input)
    (rows : parse.artifact.arena.Rows) (reserved : DirectoryReserved) :
    (DirectoryReadStatus × parse.artifact.wire.Reader) ⊕ DirectoryName → Result DirectoryNameResult
  | .inl refused =>
    let (status, reader) := refused
    .ok (.inr (status, dir.blocks, dir.arities, dir.display, dir.generated, s, reader,
      rows.declarations, reserved))
  | .inr named => .ok (.inl named)

private abbrev DirectoryParentResult := (DirectoryReadStatus × parse.artifact.wire.Reader) ⊕ DirectoryName

private def finishDirectoryParent :
    parse.artifact.wire.Reader ⊕ DirectoryName →
      Result DirectoryParentResult
  | .inl tail => do
    let err ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
      (toStr "kernel artifact generated name does not extend its parent")
    Result.ok (.inl (.Err err, tail))
  | .inr named => .ok (.inr named)

private noncomputable def generatedDirectoryNameBody {Arg Out : Unit → Type}
    (dir : parse.artifact.decls.Directory) (s : parse.Input) (reader : parse.artifact.wire.Reader)
    (rows : parse.artifact.arena.Rows) (reserved : DirectoryReserved)
    (display : U32) (start index : Usize) :
    MBody pureSignature Unit Arg Out DirectoryNameResult :=
  (MBody.lift reader.u32).bind fun read =>
    (core.result.Result.casesOn (motive := Function.const _ (MBody pureSignature Unit Arg Out DirectoryParentResult)) read.1
      (fun word =>
        (MBody.lift (lift (UScalar.cast UScalarTy.Usize word))).bind fun parent =>
          if parent ≥ index then
            MBody.lift do
              let err ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                (toStr "kernel artifact name parent must precede its child")
              Result.ok (.inl (.Err err, read.2))
          else
            (MBody.lift (lift (start.wrapping_add parent))).bind fun actualIndex =>
              (MBody.lift (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32)
                rows.declarations actualIndex)).bind fun actualParent =>
                (MBody.lift (lift (start.wrapping_add parent))).bind fun displayIndex =>
                  (MBody.lift (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32)
                    dir.display displayIndex)).bind fun displayParent =>
                    (MBody.ofBody (Twin.Body.Kernel.env.Environment.name_key s.env display)).bind fun key =>
                      (MBody.lift (env.NameKey.Insts.CoreCloneClone.clone key)).bind fun cloned =>
                        (env.NameKey.casesOn (motive := Function.const _
                          (MBody pureSignature Unit Arg Out (parse.artifact.wire.Reader ⊕ DirectoryName))) cloned (MBody.lift (Result.ok (.inl read.2)))
                          (fun pre part =>
                            if pre = displayParent then
                              (MBody.lift (lift part.deref)).bind fun text =>
                                (MBody.ofBody (Twin.Body.Kernel.env.Environment.str_name
                                  s.env actualParent text)).bind fun pair =>
                                    MBody.lift (let (actual, env) := pair
                                      Result.ok (.inr ({ s with env }, read.2, actual)))
                            else MBody.lift (Result.ok (.inl read.2)))
                          (Function.const U32 (Function.const _ (MBody.lift (Result.ok (.inl read.2)))))).bind
                          fun chosen => MBody.lift (finishDirectoryParent chosen))
      (fun err => MBody.lift (Result.ok (.inl (.Err err, read.2))))).bind fun result =>
      MBody.lift (finishGeneratedDirectoryName dir s rows reserved result)

private noncomputable abbrev generatedDirectoryName (dir : parse.artifact.decls.Directory)
    (s : parse.Input) (reader : parse.artifact.wire.Reader) (rows : parse.artifact.arena.Rows)
    (reserved : DirectoryReserved) (display : U32) (start index : Usize) :
    Result DirectoryNameResult := do
  let (read, tail) ← reader.u32
  let named : DirectoryParentResult ← match read with
    | .Ok word => do
      let parent ← lift (UScalar.cast UScalarTy.Usize word)
      if parent ≥ index then do
        let err ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
          (toStr "kernel artifact name parent must precede its child")
        Result.ok (.inl (.Err err, tail))
      else do
        let actualIndex ← lift (start.wrapping_add parent)
        let actualParent ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32)
          rows.declarations actualIndex
        let displayIndex ← lift (start.wrapping_add parent)
        let displayParent ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32)
          dir.display displayIndex
        let key ← s.env.name_key display
        let cloned ← env.NameKey.Insts.CoreCloneClone.clone key
        let chosen : parse.artifact.wire.Reader ⊕ DirectoryName ← match cloned with
          | .Str pre part =>
            if pre = displayParent then do
              let text ← lift part.deref
              let (actual, env) ← s.env.str_name actualParent text
              Result.ok (.inr ({ s with env }, tail, actual))
            else Result.ok (.inl tail)
          | _ => Result.ok (.inl tail)
        finishDirectoryParent chosen
    | .Err err => Result.ok (.inl (.Err err, tail))
  finishGeneratedDirectoryName dir s rows reserved named

private theorem generated_directory_name_src {owner : Option InputId} {P : parse.Input → Prop}
    (nameKey : ∀ (s : parse.Input) key, P s → DirTransfer owner
      (Twin.Body.Kernel.env.Environment.name_key s.env key) (s.env.name_key key))
    (strName : ∀ (s : parse.Input) key text, P s → DirNameTransfer owner
      (fun result => P { s with env := result.2 })
      (Twin.Body.Kernel.env.Environment.str_name s.env key text) (s.env.str_name key text))
    {Arg Out : Unit → Type} {calls : (c : Unit) → Arg c → Core pureSignature (Out c)}
    {dir : parse.artifact.decls.Directory} {s : parse.Input} {reader : parse.artifact.wire.Reader}
    {rows : parse.artifact.arena.Rows} {reserved : DirectoryReserved} {display : U32} {start index : Usize}
    {q rest : Cursor pureSignature} {named : DirectoryNameResult}
    (phys : P s) (legalCopy : AllReplies (LegalReply pureClosures owner) q)
    (nameRun : (generatedDirectoryNameBody dir s reader rows reserved display start index).evalWith calls
      (generatedDirectoryNameBody dir s reader rows reserved display start index).entry q = .ok (named, rest)) :
    generatedDirectoryName dir s reader rows reserved display start index = .ok named ∧
      ∀ resolved, named = .inl resolved → P resolved.1 := by
  unfold generatedDirectoryNameBody at nameRun
  unfold generatedDirectoryName
  obtain ⟨⟨parent, afterParent⟩, parentAt, nameRun⟩ := bind_lift_ok nameRun
  rw [parentAt, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨parsed, _, parentRun, finish⟩ := MBody.evalWith_bind_ok nameRun
  have finished := (MBody.evalWith_lift_ok finish).1
  refine dir_step (a := parsed) (b := named)
    (P := fun value => ∀ resolved, value = .inr resolved → P resolved.1)
    (Q := fun value => ∀ resolved, value = .inl resolved → P resolved.1) ?_ ?_
  · cases parent with
    | Err err =>
      have refused := (MBody.evalWith_lift_ok parentRun).1
      exact ⟨refused, fun _ next => by
        cases Result.ok_injective (refused.trans (congrArg Result.ok next))⟩
    | Ok word =>
      obtain ⟨parent, cast, parentRun⟩ := bind_lift_ok parentRun
      dsimp! only
      rw [cast, bind_ok]
      by_cases late : parent ≥ index
      · rw [ite_eq_left late]
        have refused := (MBody.evalWith_lift_ok
          ((evalWith_dite_pos late).symm.trans parentRun)).1
        exact ⟨refused, fun _ next => by
          obtain ⟨_, _, eq⟩ := bind_eq_ok
            (refused.trans (congrArg Result.ok next))
          cases Result.ok_injective eq⟩
      · rw [ite_eq_right late]
        replace parentRun := (evalWith_dite_neg late).symm.trans parentRun
        obtain ⟨actualIndex, startAt, parentRun⟩ := bind_lift_ok parentRun
        obtain ⟨actualParent, actualAt, parentRun⟩ := bind_lift_ok parentRun
        obtain ⟨displayIndex, dispIndex, parentRun⟩ := bind_lift_ok parentRun
        obtain ⟨displayParent, displayAt, parentRun⟩ := bind_lift_ok parentRun
        obtain ⟨key, _, readKey, parentRun⟩ := bind_body_ok parentRun
        have keyAt := nameKey _ _ phys _ _ _ legalCopy readKey
        have legalKey := next_replay_replies legalCopy readKey
        obtain ⟨cloned, cloneAt, parentRun⟩ := bind_lift_ok parentRun
        have sameIndex := Result.ok_injective (dispIndex.symm.trans startAt)
        rw [sameIndex] at displayAt
        simp only [startAt, actualAt, displayAt, keyAt, cloneAt, bind_ok]
        obtain ⟨chosen, _, choice, finish⟩ := MBody.evalWith_bind_ok parentRun
        have finished := (MBody.evalWith_lift_ok finish).1
        refine dir_step (a := chosen) (b := parsed)
          (P := fun value => ∀ resolved, value = .inr resolved → P resolved.1)
          (Q := fun value => ∀ resolved, value = .inr resolved → P resolved.1) ?_ ?_
        · cases cloned with
          | Root =>
            have refused := (MBody.evalWith_lift_ok choice).1
            exact ⟨refused, fun _ eq => by
              cases Result.ok_injective (refused.trans (congrArg Result.ok eq))⟩
          | Num parentKey num =>
            have refused := (MBody.evalWith_lift_ok choice).1
            exact ⟨refused, fun _ eq => by
              cases Result.ok_injective (refused.trans (congrArg Result.ok eq))⟩
          | Str parentKey part =>
            dsimp! only
            by_cases same : parentKey = displayParent
            · rw [ite_eq_left same]
              replace choice := (evalWith_dite_pos same).symm.trans choice
              obtain ⟨_, textAt, choice⟩ := bind_lift_ok choice
              obtain ⟨⟨actual, after⟩, _, call, finish⟩ := bind_body_ok choice
              obtain ⟨source, preserved⟩ := strName _ _ _ phys _ _ _ legalKey call
              have namedAt := (MBody.evalWith_lift_ok finish).1
              refine ⟨Layered.Check.bind_ok_of textAt (Layered.Check.bind_ok_of source namedAt), ?_⟩
              intro found eq
              cases Sum.inr.inj (Result.ok_injective
                (namedAt.trans (congrArg Result.ok eq)))
              exact preserved
            · rw [ite_eq_right same]
              have refused := (MBody.evalWith_lift_ok
                ((evalWith_dite_neg same).symm.trans choice)).1
              exact ⟨refused, fun _ eq => by
                cases Result.ok_injective (refused.trans (congrArg Result.ok eq))⟩
        · intro keep
          refine ⟨finished, ?_⟩
          intro next eq
          unfold finishDirectoryParent at finished
          cases chosen with
          | inl rejected =>
            obtain ⟨_, _, finished⟩ := bind_eq_ok finished
            cases Result.ok_injective (finished.trans (congrArg Result.ok eq))
          | inr accepted =>
            cases Sum.inr.inj (Result.ok_injective
              (finished.trans (congrArg Result.ok eq)))
            exact keep _ rfl
  · intro keep
    refine ⟨finished, ?_⟩
    intro next eq
    unfold finishGeneratedDirectoryName at finished
    cases parsed with
    | inl rejected =>
      obtain ⟨_, _⟩ := rejected
      cases Result.ok_injective (finished.trans (congrArg Result.ok eq))
    | inr accepted =>
      cases Sum.inl.inj (Result.ok_injective
        (finished.trans (congrArg Result.ok eq)))
      exact keep _ rfl

private abbrev DirectoryNext :=
  parse.artifact.decls.Directory × parse.Input × parse.artifact.wire.Reader ×
    parse.artifact.arena.Rows × DirectoryReserved × U32 × parse.artifact.manifest.Provenance ×
    parse.artifact.decls.Group × Usize × Array U8 32#usize × Usize × Usize ×
    parse.artifact.decls.Group × Slice U8 × Slice U8

private noncomputable abbrev recordDirectoryMember (dir : parse.artifact.decls.Directory)
    (s : parse.Input) (reader : parse.artifact.wire.Reader) (rows : parse.artifact.arena.Rows)
    (reserved : DirectoryReserved) (block : U32) (tag : parse.artifact.manifest.Provenance)
    (group : parse.artifact.decls.Group) (size : Usize) (address : Array U8 32#usize)
    (start index : Usize) (g : parse.artifact.decls.Group) (available payload : Slice U8)
    (display actual : U32) (generated present : Bool) : Result (DirectoryStop ⊕ DirectoryNext) := do
  let inserted : DirectoryReserved ⊕ (DirectoryNext ⊕ DirectoryStop) ←
    if present = true then Result.ok (.inl reserved)
    else do
      let (fresh, seen) ← std.collections.hash.set.HashSet.insert
        core.cmp.EqU32 U32.Insts.CoreHashHash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher reserved actual
      if fresh = true then do
        let decls ← rows.declarations.push actual
        let displays ← dir.display.push display
        let flags ← dir.generated.push generated
        let blocks ← dir.blocks.push block
        let (arity, tail) ← reader.u32
        match arity with
        | .Ok word => do
          let arity ← lift (UScalar.cast UScalarTy.Usize word)
          let arities ← dir.arities.push arity
          let idx ← parse.artifact.wire.index32 index
          match idx with
          | .Ok idx => do
            let addresses ← dir.addresses.push (address, idx)
            let next ← lift (index.wrapping_add 1#usize)
            Result.ok (.inr (.inl ({ dir with blocks, arities, addresses, display := displays, generated := flags },
              s, tail, { rows with declarations := decls }, seen, block, tag, group, size, address,
              start, next, g, available, payload)))
          | .Err err =>
            Result.ok (.inr (.inr (.Err err, blocks, arities, displays, flags, s, tail, decls, seen)))
        | .Err err =>
          Result.ok (.inr (.inr (.Err err, blocks, dir.arities, displays, flags, s, tail, decls, seen)))
      else Result.ok (.inl seen)
  match inserted with
  | .inl seen => do
    let err ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
      (toStr "duplicate kernel artifact declaration")
    Result.ok (.inl (.Err err, dir.blocks, dir.arities, dir.display, dir.generated, s,
      reader, rows.declarations, seen))
  | .inr written =>
    match written with
    | .inl next => Result.ok (.inr next)
    | .inr refused => Result.ok (.inl refused)

private theorem directory_member_recorded {P : parse.Input → Prop}
    {dir : parse.artifact.decls.Directory} {s : parse.Input} {reader : parse.artifact.wire.Reader}
    {rows : parse.artifact.arena.Rows} {reserved : DirectoryReserved} {block display actual : U32}
    {tag : parse.artifact.manifest.Provenance} {group g : parse.artifact.decls.Group}
    {size start index : Usize} {address : Array U8 32#usize} {available payload : Slice U8}
    {generated present : Bool} {next : DirectoryNext}
    (phys : P s)
    (written : recordDirectoryMember dir s reader rows reserved block tag group size address start index
      g available payload display actual generated present = Result.ok (.inr next)) : P next.2.1 := by
  unfold recordDirectoryMember at written
  obtain ⟨step, stepAt, written⟩ := bind_eq_ok written
  cases step with
  | inl seen =>
    obtain ⟨_, _, written⟩ := bind_eq_ok written
    cases Result.ok_injective written
  | inr step =>
    cases step with
    | inr refused => cases Result.ok_injective written
    | inl continued =>
      cases Sum.inr.inj (Result.ok_injective written)
      split at stepAt
      · cases Result.ok_injective stepAt
      · obtain ⟨⟨fresh, seen⟩, _, stepAt⟩ := bind_eq_ok stepAt
        change (if fresh = true then _ else _) = _ at stepAt
        split at stepAt
        · iterate 4 obtain ⟨_, _, stepAt⟩ := bind_eq_ok stepAt
          obtain ⟨⟨arity, tail⟩, _, stepAt⟩ := bind_eq_ok stepAt
          cases arity with
          | Err err => cases Sum.inr.inj (Result.ok_injective stepAt)
          | Ok word =>
            iterate 2 obtain ⟨_, _, stepAt⟩ := bind_eq_ok stepAt
            obtain ⟨idx, _, stepAt⟩ := bind_eq_ok stepAt
            cases idx with
            | Err err => cases Sum.inr.inj (Result.ok_injective stepAt)
            | Ok idx =>
              iterate 2 obtain ⟨_, _, stepAt⟩ := bind_eq_ok stepAt
              cases Sum.inl.inj (Sum.inr.inj (Result.ok_injective stepAt))
              exact phys
        · cases Result.ok_injective stepAt

private noncomputable abbrev placeDirectoryName (dir : parse.artifact.decls.Directory)
    (s : parse.Input) (reader : parse.artifact.wire.Reader) (rows : parse.artifact.arena.Rows)
    (reserved : DirectoryReserved) (block : U32) (tag : parse.artifact.manifest.Provenance)
    (group : parse.artifact.decls.Group) (size : Usize) (address : Array U8 32#usize)
    (start index : Usize) (g : parse.artifact.decls.Group) (available payload : Slice U8)
    (display actual : U32) (generated : Bool) : Result (DirectoryStop ⊕ DirectoryNext) := do
  let relocated ← parse.artifact.decls.check_relocation s display actual
  match relocated with
  | .Ok _ => do
    let decls ← env.Environment.impl.decls s.env
    let present ← directoryContains decls actual
    recordDirectoryMember dir s reader rows reserved block tag group size address start index
      g available payload display actual generated present
  | .Err _ =>
    Result.ok (.inl (relocated, dir.blocks, dir.arities, dir.display, dir.generated, s,
      reader, rows.declarations, reserved))

private noncomputable def placeDirectoryNameBody {Arg Out : Unit → Type}
    (dir : parse.artifact.decls.Directory)
    (s : parse.Input) (reader : parse.artifact.wire.Reader) (rows : parse.artifact.arena.Rows)
    (reserved : DirectoryReserved) (block : U32) (tag : parse.artifact.manifest.Provenance)
    (group : parse.artifact.decls.Group) (size : Usize) (address : Array U8 32#usize)
    (start index : Usize) (g : parse.artifact.decls.Group) (available payload : Slice U8)
    (display actual : U32) (generated : Bool) :
    MBody pureSignature Unit Arg Out (DirectoryStop ⊕ DirectoryNext) :=
  (MBody.ofBody (Twin.Body.Kernel.parse.artifact.decls.check_relocation s display actual)).bind fun status =>
    core.result.Result.casesOn
      (motive := Function.const _ (MBody pureSignature Unit Arg Out (DirectoryStop ⊕ DirectoryNext))) status
      (Function.const Unit ((MBody.lift (env.Environment.impl.decls s.env)).bind fun decls =>
        (MBody.ofBody
          (Twin.Body.Kernel.storage.Map.contains_key.i2632023131.LeapRefinement.Host.Twin.Bodies.L000_0
            decls actual)).bind fun present =>
          MBody.lift (recordDirectoryMember dir s reader rows reserved block tag group size address start index
            g available payload display actual generated present)))
      (fun err => MBody.lift (Result.ok (.inl (.Err err, dir.blocks, dir.arities, dir.display, dir.generated,
        s, reader, rows.declarations, reserved))))

private theorem place_directory_name_src {owner : Option InputId} {P : parse.Input → Prop}
    (relocation : ∀ s display key, P s → DirTransfer owner
      (Twin.Body.Kernel.parse.artifact.decls.check_relocation s display key)
      (parse.artifact.decls.check_relocation s display key))
    (contains : ∀ (s : parse.Input) key, P s → DirTransfer owner
      (Twin.Body.Kernel.storage.Map.contains_key.i2632023131.LeapRefinement.Host.Twin.Bodies.L000_0
        s.env.decls.deref key) (directoryContains s.env.decls.deref key))
    {Arg Out : Unit → Type} {calls : (c : Unit) → Arg c → Core pureSignature (Out c)}
    {dir : parse.artifact.decls.Directory} {s : parse.Input} {reader : parse.artifact.wire.Reader}
    {rows : parse.artifact.arena.Rows} {reserved : DirectoryReserved} {block display actual : U32}
    {tag : parse.artifact.manifest.Provenance} {group g : parse.artifact.decls.Group}
    {size start index : Usize} {address : Array U8 32#usize} {available payload : Slice U8}
    {generated : Bool} {q rest : Cursor pureSignature} {out : DirectoryStop ⊕ DirectoryNext}
    (phys : P s) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (placeDirectoryNameBody dir s reader rows reserved block tag group size address
      start index g available payload display actual generated).evalWith calls
      (placeDirectoryNameBody dir s reader rows reserved block tag group size address
        start index g available payload display actual generated).entry q = .ok (out, rest)) :
    placeDirectoryName dir s reader rows reserved block tag group size address start index g available
      payload display actual generated = Result.ok out ∧ ∀ next, out = .inr next → P next.2.1 := by
  unfold placeDirectoryNameBody at run
  unfold placeDirectoryName
  obtain ⟨relocated, _, move, run⟩ := bind_body_ok run
  have moveAt := relocation _ _ _ phys _ _ _ legal move
  have legalMove := next_replay_replies legal move
  rw [moveAt, bind_ok]
  cases relocated with
  | Err err =>
    have refused := (MBody.evalWith_lift_ok run).1
    exact ⟨refused, fun next eq => by cases Result.ok_injective (refused.trans (congrArg Result.ok eq))⟩
  | Ok accepted =>
    obtain ⟨decls, declsAt, run⟩ := bind_lift_ok run
    have same : decls = s.env.decls.deref := (Result.ok_injective declsAt).symm
    subst decls
    obtain ⟨present, _, containsRun, finish⟩ := bind_body_ok run
    have containsAt := contains _ _ phys _ _ _ legalMove containsRun
    have written := (MBody.evalWith_lift_ok finish).1
    exact ⟨Layered.Check.bind_ok_of declsAt (Layered.Check.bind_ok_of containsAt written),
      fun next eq => directory_member_recorded phys (written.trans (congrArg Result.ok eq))⟩

private noncomputable def selectDirectoryMemberBody {Arg Out : Unit → Type}
    (dir : parse.artifact.decls.Directory) (s : parse.Input) (reader : parse.artifact.wire.Reader)
    (rows : parse.artifact.arena.Rows) (reserved : DirectoryReserved) (block : U32)
    (tag : parse.artifact.manifest.Provenance) (group : parse.artifact.decls.Group) (size : Usize)
    (address : Array U8 32#usize) (start index : Usize) (g : parse.artifact.decls.Group)
    (available payload : Slice U8) (display : U32) (generated : Bool) :
    MBody pureSignature Unit Arg Out (DirectoryStop ⊕ DirectoryNext) :=
  (if generated = true then generatedDirectoryNameBody dir s reader rows reserved display start index
    else
      (MBody.ofBody (Twin.Body.Kernel.parse.views.Input.replay_declaration_name s display)).bind fun found =>
        MBody.lift (let (actual, next) := found; Result.ok (Sum.inl (next, reader, actual)))).bind fun named =>
    (Sum.casesOn
      (motive := Function.const _ (MBody pureSignature Unit Arg Out (DirectoryStop ⊕ DirectoryNext))) named
      (fun placed => placeDirectoryNameBody dir placed.1 placed.2.1 rows reserved block tag group size address
        start index g available payload display placed.2.2 generated)
      (fun refused => MBody.lift (Result.ok (.inl refused)))).bind fun placed =>
      MBody.lift (match placed with
        | .inl _ => Result.ok placed
        | .inr _ => Result.ok placed)

private noncomputable abbrev selectDirectoryMember
    (dir : parse.artifact.decls.Directory) (s : parse.Input) (reader : parse.artifact.wire.Reader)
    (rows : parse.artifact.arena.Rows) (reserved : DirectoryReserved) (block : U32)
    (tag : parse.artifact.manifest.Provenance) (group : parse.artifact.decls.Group) (size : Usize)
    (address : Array U8 32#usize) (start index : Usize) (g : parse.artifact.decls.Group)
    (available payload : Slice U8) (display : U32) (generated : Bool) :
    Result (DirectoryStop ⊕ DirectoryNext) := do
  let named : DirectoryNameResult ← if generated = true then generatedDirectoryName dir s reader rows reserved display start index
    else do
      let (actual, next) ← parse.views.Input.replay_declaration_name s display
      Result.ok (.inl (next, reader, actual))
  let placed : DirectoryStop ⊕ DirectoryNext ← match named with
    | .inl found =>
      let (next, tail, actual) := found
      placeDirectoryName dir next tail rows reserved block tag group size address start index
        g available payload display actual generated
    | .inr refused => Result.ok (.inl refused)
  match placed with
  | .inl _ => Result.ok placed
  | .inr _ => Result.ok placed

private theorem select_directory_member_src {owner : Option InputId} {P : parse.Input → Prop}
    (nameKey : ∀ (s : parse.Input) key, P s → DirTransfer owner
      (Twin.Body.Kernel.env.Environment.name_key s.env key) (s.env.name_key key))
    (strName : ∀ (s : parse.Input) key text, P s → DirNameTransfer owner
      (fun result => P { s with env := result.2 })
      (Twin.Body.Kernel.env.Environment.str_name s.env key text) (s.env.str_name key text))
    (getName : ∀ s key, P s → DirNameTransfer owner (fun result => P result.2)
      (Twin.Body.Kernel.parse.views.Input.replay_declaration_name s key)
      (parse.views.Input.replay_declaration_name s key))
    (relocation : ∀ s display key, P s → DirTransfer owner
      (Twin.Body.Kernel.parse.artifact.decls.check_relocation s display key)
      (parse.artifact.decls.check_relocation s display key))
    (contains : ∀ (s : parse.Input) key, P s → DirTransfer owner
      (Twin.Body.Kernel.storage.Map.contains_key.i2632023131.LeapRefinement.Host.Twin.Bodies.L000_0
        s.env.decls.deref key) (directoryContains s.env.decls.deref key))
    {Arg Out : Unit → Type} {calls : (c : Unit) → Arg c → Core pureSignature (Out c)}
    (prefixOf : ∀ c a q value rest, calls c a q = Result.ok (value, rest) → ∃ used, q = used ++ rest)
    {dir : parse.artifact.decls.Directory} {s : parse.Input} {afterFlag : parse.artifact.wire.Reader}
    {rows : parse.artifact.arena.Rows} {seen : DirectoryReserved} {block display : U32}
    {tag : parse.artifact.manifest.Provenance} {group g : parse.artifact.decls.Group}
    {size start index : Usize} {address : Array U8 32#usize} {available payload : Slice U8}
    {isGenerated : Bool} {afterCopy rest : Cursor pureSignature} {placement : DirectoryStop ⊕ DirectoryNext}
    (phys : P s) (legalCopy : AllReplies (LegalReply pureClosures owner) afterCopy)
    (place : (selectDirectoryMemberBody dir s afterFlag rows seen block tag group size address
      start index g available payload display isGenerated).evalWith calls
      (selectDirectoryMemberBody dir s afterFlag rows seen block tag group size address
        start index g available payload display isGenerated).entry afterCopy = .ok (placement, rest)) :
    selectDirectoryMember dir s afterFlag rows seen block tag group size address start index g available
      payload display isGenerated = .ok placement ∧ ∀ next, placement = .inr next → P next.2.1 := by
  unfold selectDirectoryMemberBody at place
  unfold selectDirectoryMember
  obtain ⟨named, qNamed, nameRun, insertRun⟩ := MBody.evalWith_bind_ok place
  obtain ⟨_, namedPrefix⟩ := member_prefix prefixOf _ _ nameRun
  have legalNamed := allReplies_suffix (namedPrefix ▸ legalCopy)
  refine dir_step (a := named) (b := placement)
    (P := fun value => ∀ resolved, value = .inl resolved → P resolved.1)
    (Q := fun value => ∀ next, value = .inr next → P next.2.1) ?_ ?_
  · by_cases generated : isGenerated = true
    · rw [ite_eq_left generated]
      replace nameRun := (evalWith_dite_pos generated).symm.trans nameRun
      change (generatedDirectoryNameBody dir s afterFlag rows seen display start index).evalWith
        calls (generatedDirectoryNameBody dir s afterFlag rows seen display start index).entry
        afterCopy = .ok (named, qNamed) at nameRun
      change generatedDirectoryName dir s afterFlag rows seen display start index =
        .ok named ∧ (∀ resolved, named = .inl resolved → P resolved.1)
      exact generated_directory_name_src nameKey strName phys legalCopy nameRun
    · rw [ite_eq_right generated]
      replace nameRun := (evalWith_dite_neg generated).symm.trans nameRun
      obtain ⟨⟨key, next⟩, _, call, finish⟩ := bind_body_ok nameRun
      obtain ⟨source, preserved⟩ := getName s display phys _ _ _ legalCopy call
      have atName := (MBody.evalWith_lift_ok finish).1
      refine ⟨Layered.Check.bind_ok_of source atName, ?_⟩
      intro resolved eq
      cases Sum.inl.inj (Result.ok_injective (atName.trans (congrArg Result.ok eq)))
      exact preserved
  · intro keep
    obtain ⟨inserted, _, insertRun, finish⟩ := MBody.evalWith_bind_ok insertRun
    have finished := (MBody.evalWith_lift_ok finish).1
    refine dir_step (a := inserted) (b := placement)
      (P := fun value => ∀ next, value = .inr next → P next.2.1)
      (Q := fun value => ∀ next, value = .inr next → P next.2.1) ?_ ?_
    · cases named with
      | inr err =>
        have refused := (MBody.evalWith_lift_ok insertRun).1
        exact ⟨refused, fun _ next => by
          cases Result.ok_injective (refused.trans (congrArg Result.ok next))⟩
      | inl named =>
        have next := keep _ rfl
        obtain ⟨nextInput, nextReader, actual⟩ := named
        clear * - relocation contains next legalNamed insertRun dir rows seen block tag group size
          address start index g available payload display actual nextInput nextReader isGenerated inserted
        change (placeDirectoryNameBody dir nextInput nextReader rows seen block tag group size
            address start index g available payload display actual isGenerated).evalWith calls
          (placeDirectoryNameBody dir nextInput nextReader rows seen block tag group size
            address start index g available payload display actual isGenerated).entry qNamed =
          .ok (inserted, _) at insertRun
        change placeDirectoryName dir nextInput nextReader rows seen block tag group size
          address start index g available payload display actual isGenerated = .ok inserted ∧ _
        exact place_directory_name_src (dir := dir) (rows := rows) (reserved := seen)
          (block := block) (tag := tag) (group := group) (size := size) (address := address)
          (start := start) (index := index) (g := g) (available := available) (payload := payload)
          (display := display) (actual := actual) (s := nextInput) (reader := nextReader)
          (generated := isGenerated) relocation contains next legalNamed insertRun
    · intro keep
      cases inserted <;> exact ⟨finished, fun next eq => keep _ ((Result.ok_injective finished).trans eq)⟩

set_option pp.maxSteps 350 in
-- The directory loop couples nested early exits to the reader's recursive continuation.
private theorem replay_directory_members_src {owner : Option InputId}
    (P : parse.Input → Prop)
    (hasCopy : ∀ s key, P s → DirTransfer owner
      (Twin.Body.Kernel.parse.views.Input.artifact_has_copy_component s key)
      (parse.views.Input.artifact_has_copy_component s key))
    (nameKey : ∀ (s : parse.Input) key, P s → DirTransfer owner
      (Twin.Body.Kernel.env.Environment.name_key s.env key) (s.env.name_key key))
    (strName : ∀ (s : parse.Input) key text, P s → DirNameTransfer owner
      (fun result => P { s with env := result.2 })
      (Twin.Body.Kernel.env.Environment.str_name s.env key text) (s.env.str_name key text))
    (getName : ∀ s key, P s → DirNameTransfer owner (fun result => P result.2)
      (Twin.Body.Kernel.parse.views.Input.replay_declaration_name s key)
      (parse.views.Input.replay_declaration_name s key))
    (relocation : ∀ s display key, P s → DirTransfer owner
      (Twin.Body.Kernel.parse.artifact.decls.check_relocation s display key)
      (parse.artifact.decls.check_relocation s display key))
    (contains : ∀ (s : parse.Input) key, P s → DirTransfer owner
      (Twin.Body.Kernel.storage.Map.contains_key.i2632023131.LeapRefinement.Host.Twin.Bodies.L000_0
        s.env.decls.deref key) (directoryContains s.env.decls.deref key))
    {imports : Slice parse.artifact.InstalledRows} {dir : parse.artifact.decls.Directory}
    {input : parse.Input} {reader : parse.artifact.wire.Reader} {rows : parse.artifact.arena.Rows}
    {seen} {block : U32} {tag : parse.artifact.manifest.Provenance}
    {group : parse.artifact.decls.Group} {size : Usize} {address : Array U8 32#usize}
    {start index : Usize} {g : parse.artifact.decls.Group} {available payload : Slice U8}
    (phys : P input) :
    DirNameTransfer owner (fun result => match result with
      | .inl _ => True
      | .inr next => P next.2.1)
      (Twin.Body.Kernel.parse.artifact.decls.Directory.read_block_loop
      imports dir input reader rows seen block tag group size address start index g available payload)
      (parse.artifact.decls.Directory.read_block_loop imports dir input reader rows seen block tag
        group size address start index g available payload) := by
  intro q rest out legal ran
  rw [Twin.Body.Kernel.parse.artifact.decls.Directory.read_block_loop.eq_body] at ran
  refine (Body.mutual_spec (spec := fun _ (a : _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _) q result rest =>
    (∃ used, q = used ++ rest) ∧ (P a.2.2.1 → AllReplies (LegalReply pureClosures owner) q →
      parse.artifact.decls.Directory.read_block_loop a.1 a.2.1 a.2.2.1 a.2.2.2.1
        a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.1
        a.2.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2.2.2.1
        a.2.2.2.2.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = .ok result ∧
        (match result with | .inl _ => True | .inr next => P next.2.1))) _
    ?_ () (imports, dir, input, reader, rows, seen, block, tag, group, size, address, start, index, g,
      available, payload) q out rest ran).2 phys legal
  intro _ args calls ih startReplies result stopReplies run
  clear ran
  have prefixOf := fun c a q value rest call => (ih c a q value rest call).1
  refine ⟨member_prefix prefixOf _ _ run, ?_⟩
  intro phys legal
  obtain ⟨imports, dir, s, reader, rows, seen, block, tag, group, size, address, start, index, g,
    available, payload⟩ := args
  rw [parse.artifact.decls.Directory.read_block_loop.eq_1]
  dsimp only at run ⊢
  by_cases more : index < size
  · replace run := (evalWith_dite_pos more).symm.trans run
    simp only [more, ↓reduceIte]
    obtain ⟨⟨read, afterRow⟩, rowAt, run⟩ := bind_lift_ok run
    have afterRow : _ := rowAt
    rw [afterRow, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨stage, mid, step, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, consumed⟩ := member_prefix prefixOf _ _ step
    have legalAfter := allReplies_suffix (consumed ▸ legal)
    obtain ⟨branch, tail, close, run⟩ := MBody.evalWith_bind_ok run
    refine dir_step (a := stage) (b := result)
      (P := fun value => ∀ next, value = .inr (.inl next) → P next.2.1)
      (Q := fun value => match value with | .inl _ => True | .inr next => P next.2.1) ?_ ?_
    · cases read with
      | Err err =>
        have refused := (MBody.evalWith_lift_ok step).1
        exact ⟨refused, fun _ next => by
          cases Result.ok_injective (refused.trans (congrArg Result.ok next))⟩
      | Ok row =>
        obtain ⟨selected, rowKey, step⟩ := bind_lift_ok step
        dsimp only
        rw [rowKey, bind_ok]
        cases selected with
        | Err err =>
          have refused := (MBody.evalWith_lift_ok step).1
          exact ⟨refused, fun _ next => by
            cases Result.ok_injective (refused.trans (congrArg Result.ok next))⟩
        | Ok display =>
          obtain ⟨checked, _, check, close⟩ := MBody.evalWith_bind_ok step
          have closeAt := (MBody.evalWith_lift_ok close).1
          refine dir_step (a := checked) (b := stage)
            (P := fun value => ∀ next, value = .inr (.inl next) → P next.2.1)
            (Q := fun value => ∀ next, value = .inr (.inl next) → P next.2.1) ?_ ?_
          · by_cases zero : display = 0#u32
            · rw [ite_eq_left zero]
              have refused := (MBody.evalWith_lift_ok ((evalWith_dite_pos zero).symm.trans check)).1
              exact ⟨refused, fun _ next => by
                cases Result.ok_injective (refused.trans (congrArg Result.ok next))⟩
            · rw [ite_eq_right zero]
              replace check := (evalWith_dite_neg zero).symm.trans check
              obtain ⟨copy, afterCopy, copyRun, check⟩ := bind_body_ok check
              have copyAt := hasCopy _ _ phys _ _ _ legal copyRun
              have legalCopy := next_replay_replies legal copyRun
              rw [copyAt, bind_ok]
              by_cases copied : copy = true
              · rw [ite_eq_left copied]
                have refused := (MBody.evalWith_lift_ok ((evalWith_dite_pos copied).symm.trans check)).1
                exact ⟨refused, fun _ next => by
                  cases Result.ok_injective (refused.trans (congrArg Result.ok next))⟩
              · rw [ite_eq_right copied]
                replace check := (evalWith_dite_neg copied).symm.trans check
                obtain ⟨names, namesAt, check⟩ := bind_lift_ok check
                obtain ⟨count, countAt, check⟩ := bind_lift_ok check
                obtain ⟨allowed, allowedAt, check⟩ := bind_lift_ok check
                rw [namesAt, bind_ok, countAt, bind_ok, allowedAt, bind_ok]
                cases allowed with
                | Err err =>
                  have refused := (MBody.evalWith_lift_ok check).1
                  exact ⟨refused, fun _ next => by
                    cases Result.ok_injective (refused.trans (congrArg Result.ok next))⟩
                | Ok _ =>
                  obtain ⟨⟨flag, afterFlag⟩, flagAt, check⟩ := bind_lift_ok check
                  rw [flagAt, bind_ok]
                  simp only [Aeneas.Std.uncurry_apply_pair]
                  obtain ⟨placement, _, place, packed⟩ := MBody.evalWith_bind_ok check
                  have packedAt := (MBody.evalWith_lift_ok packed).1
                  refine dir_step (a := placement) (b := checked)
                    (P := fun value => ∀ next, value = .inr next → P next.2.1)
                    (Q := fun value => ∀ next, value = .inr (.inl next) → P next.2.1) ?_ ?_
                  · cases flag with
                    | Err err =>
                      have refused := (MBody.evalWith_lift_ok place).1
                      exact ⟨refused, fun _ next => by
                        cases Result.ok_injective (refused.trans (congrArg Result.ok next))⟩
                    | Ok isGenerated =>
                      exact select_directory_member_src (dir := dir) (rows := rows) (seen := seen)
                        (block := block) (tag := tag) (group := group) (size := size) (address := address)
                        (start := start) (index := index) (g := g) (available := available) (payload := payload)
                        (display := display) (isGenerated := isGenerated) nameKey strName getName relocation
                        contains prefixOf phys legalCopy place
                  · intro keep
                    refine ⟨packedAt, ?_⟩
                    intro next eq
                    cases placement with
                    | inl err => cases Result.ok_injective (packedAt.trans (congrArg Result.ok eq))
                    | inr placed =>
                      cases Sum.inl.inj (Sum.inr.inj (Result.ok_injective
                        (packedAt.trans (congrArg Result.ok eq))))
                      exact keep _ rfl
          · intro keep
            refine ⟨closeAt, ?_⟩
            intro next eq
            cases checked with
            | inl err =>
              obtain ⟨_, _, closeAt⟩ := bind_eq_ok closeAt
              cases Result.ok_injective (closeAt.trans (congrArg Result.ok eq))
            | inr placed =>
              cases Sum.inr.inj (Result.ok_injective (closeAt.trans (congrArg Result.ok eq)))
              exact keep _ rfl
    · intro keep
      have normalized := (MBody.evalWith_lift_ok close).1
      rw [normalized, bind_ok]
      cases stage with
      | inl err =>
        obtain ⟨_, _⟩ := err
        cases Result.ok_injective normalized
        have closed := (MBody.evalWith_lift_ok run).1
        exact ⟨closed, by rw [← Result.ok_injective closed]; trivial⟩
      | inr value =>
        cases value with
        | inr err =>
          cases Result.ok_injective normalized
          have closed := (MBody.evalWith_lift_ok run).1
          exact ⟨closed, by rw [← Result.ok_injective closed]; trivial⟩
        | inl next =>
          have nextOk := keep _ rfl
          cases Result.ok_injective normalized
          exact (ih () _ _ _ _ (MBody.evalWith_call_ok run)).2 nextOk ((MBody.evalWith_lift_ok close).2 ▸ legalAfter)
  · replace run := (evalWith_dite_neg more).symm.trans run
    simp only [more, ↓reduceIte]
    have closed := (MBody.evalWith_lift_ok run).1
    exact ⟨closed, by rw [← Result.ok_injective closed]; exact phys⟩

private theorem replay_directory_read_block_src {owner : Option InputId}
    {input : parse.Input} {reader : parse.artifact.wire.Reader}
    {dir : parse.artifact.decls.Directory} {imports : Slice parse.artifact.InstalledRows}
    {rows : parse.artifact.arena.Rows} {seen} {block : U32}
    {tag : parse.artifact.manifest.Provenance}
    (readMembers : ∀ rd groups sizes group size address available payload,
      ReplayTransfer owner
        (Twin.Body.Kernel.parse.artifact.decls.Directory.read_block_loop imports
          { dir with groups, sizes } input rd rows seen block tag group size address rows.declarations.len
          0#usize .Single available payload)
        (parse.artifact.decls.Directory.read_block_loop imports
          { dir with groups, sizes } input rd rows seen block tag group size address rows.declarations.len
          0#usize .Single available payload)) :
    ReplayTransfer owner (Twin.Body.Kernel.parse.artifact.decls.Directory.read_block
      dir input reader imports rows seen block tag)
      (parse.artifact.decls.Directory.read_block dir input reader imports rows seen block tag) := by
  intro q rest out legal ran
  rw [Twin.Body.Kernel.parse.artifact.decls.Directory.read_block.eq_body] at ran
  rw [parse.artifact.decls.Directory.read_block.eq_def]
  obtain ⟨⟨group, afterGroup⟩, groupAt, ran⟩ := body_bind_lift_ok ran
  refine Layered.Check.bind_ok_of groupAt ?_
  cases group with
  | Err err => exact (body_lift_ok ran).1
  | Ok group =>
    obtain ⟨⟨size, afterCount⟩, countAt, ran⟩ := body_bind_lift_ok ran
    refine Layered.Check.bind_ok_of countAt ?_
    cases size with
    | Err err => exact (body_lift_ok ran).1
    | Ok size =>
      by_cases empty : size = 0#usize
      · replace ran := (body_dite_pos empty).symm.trans ran
        simp only [empty]
        exact (body_lift_ok ran).1
      · replace ran := (body_dite_neg empty).symm.trans ran
        simp only
        obtain ⟨single, singleAt, ran⟩ := body_bind_lift_ok ran
        obtain ⟨blockStart, guarded, ran⟩ := body_bind_lift_ok ran
        rw [singleAt]
        simp only [Aeneas.Std.uncurry_apply_pair, empty, ↓reduceIte, bind_ok]
        rw [guarded, bind_ok]
        cases blockStart with
        | inr err => exact (body_lift_ok ran).1
        | inl payload =>
          obtain ⟨⟨addressBytes, afterAddr⟩, addressAt, ran⟩ := body_bind_lift_ok ran
          refine Layered.Check.bind_ok_of addressAt ?_
          cases addressBytes with
          | Err err => exact (body_lift_ok ran).1
          | Ok bytes =>
            obtain ⟨cast, castAt, ran⟩ := body_bind_lift_ok ran
            obtain ⟨address, converted, ran⟩ := body_bind_lift_ok ran
            refine Layered.Check.bind_ok_of castAt (Layered.Check.bind_ok_of converted ?_)
            cases address with
            | Err err => exact (body_lift_ok ran).1
            | Ok digest =>
              obtain ⟨groups, groupsAt, ran⟩ := body_bind_lift_ok ran
              obtain ⟨sizes, sizesAt, ran⟩ := body_bind_lift_ok ran
              obtain ⟨result, _, loop, finish⟩ := body_bind_ok ran
              exact Layered.Check.bind_ok_of groupsAt (Layered.Check.bind_ok_of sizesAt
                (Layered.Check.bind_ok_of (readMembers _ _ _ _ _ _ _ _ _ _ _ legal loop)
                  (body_lift_ok finish).1))

private theorem directory_source_dependent_step {α β γ : Type} {x : Result (α ⊕ β)}
    {f : α ⊕ β → Result γ} {step : α ⊕ β} {out : γ} {keeps : β → Prop}
    (read : x = .ok step ∧ ∀ b, step = .inr b → keeps b)
    (tail : (∀ b, step = .inr b → keeps b) → f step = .ok out) :
    Aeneas.Std.bind x f = .ok out :=
  Layered.Check.bind_ok_of read.1 (tail read.2)

private theorem replay_directory_loop_src {owner : Option InputId}
    (P : parse.Input → parse.artifact.arena.Rows → Prop)
    (block : ∀ dir s rd imports rows seen index tag q rest out,
      P s rows → AllReplies (LegalReply pureClosures owner) q →
      (Twin.Body.Kernel.parse.artifact.decls.Directory.read_block dir s rd imports rows seen index tag).eval
        (Twin.Body.Kernel.parse.artifact.decls.Directory.read_block dir s rd imports rows seen index tag).entry q =
        .ok (out, rest) →
      parse.artifact.decls.Directory.read_block dir s rd imports rows seen index tag = .ok out ∧
        (out.1 = .Ok () → P out.2.2.1 out.2.2.2.2.1))
    {imports : Slice parse.artifact.InstalledRows} {input : parse.Input}
    {reader : parse.artifact.wire.Reader} {rows : parse.artifact.arena.Rows}
    {dir : parse.artifact.decls.Directory} {tag : parse.artifact.manifest.Provenance}
    {seen} {count ord : Usize} (phys : P input rows) :
    ReplayTransfer owner
      (Twin.Body.Kernel.parse.artifact.decls.read_directory_loop imports input reader rows tag count dir seen ord)
      (parse.artifact.decls.read_directory_loop imports input reader rows tag count dir seen ord) := by
  intro q rest out legal ran
  rw [Twin.Body.Kernel.parse.artifact.decls.read_directory_loop.eq_body] at ran
  refine (Body.mutual_spec (spec := fun _ (a : _ × _ × _ × _ × _ × _ × _ × _ × _) q result rest =>
    (∃ used, q = used ++ rest) ∧
    (P a.2.1 a.2.2.2.1 → AllReplies (LegalReply pureClosures owner) q →
      parse.artifact.decls.read_directory_loop a.1 a.2.1 a.2.2.1 a.2.2.2.1
        a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2 = .ok result)) _
    ?_ () (imports, input, reader, rows, tag, count, dir, seen, ord) q out rest ran).2 phys legal
  intro _ args calls ih start result stop run
  have prefixOf := fun c a q value rest call => (ih c a q value rest call).1
  refine ⟨member_prefix prefixOf _ _ run, ?_⟩
  intro phys legal
  obtain ⟨imports, s, reader, rows, tag, count, dir, seen, ord⟩ := args
  rw [parse.artifact.decls.read_directory_loop.eq_1]
  dsimp only at run ⊢
  by_cases more : ord < count
  · replace run := (evalWith_dite_pos more).symm.trans run
    simp only [more, ↓reduceIte]
    obtain ⟨next, nextAt, run⟩ := bind_lift_ok run
    obtain ⟨status, statusAt, run⟩ := bind_lift_ok run
    refine Layered.Check.bind_ok_of nextAt (Layered.Check.bind_ok_of statusAt ?_)
    obtain ⟨step, mid, stepRun, tailRun⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, split⟩ := member_prefix prefixOf _ _ stepRun
    have legalAfter := allReplies_suffix (split ▸ legal)
    refine directory_source_dependent_step (step := step)
      (keeps := fun next => P next.1 next.2.2.1) ?_ ?_
    · cases status with
      | Err err =>
        have stepAt := (MBody.evalWith_lift_ok stepRun).1
        exact ⟨stepAt, fun b hb => by
          have impossible := Result.ok_injective (stepAt.trans (congrArg Result.ok hb))
          cases impossible⟩
      | Ok k =>
        obtain ⟨⟨read, afterDir, after, tail, afterRows, afterSeen⟩, _, blockRun, run⟩ := bind_body_ok stepRun
        obtain ⟨readAt, afterPhys⟩ := block _ _ _ _ _ _ _ _ _ _ _ phys legal blockRun
        have stepAt := (MBody.evalWith_lift_ok run).1
        refine ⟨Layered.Check.bind_ok_of readAt stepAt, ?_⟩
        intro args argsAt
        have eq := stepAt.trans (congrArg Result.ok argsAt)
        cases read with
        | Err err => cases (Result.ok_injective eq)
        | Ok _ =>
          cases Sum.inr.inj (Result.ok_injective eq)
          exact afterPhys (by cases ‹Unit›; rfl)
    · intro preserve
      cases h : step with
      | inl _ => exact (MBody.evalWith_lift_ok (h ▸ tailRun)).1
      | inr args =>
        exact (ih () _ _ _ _ (MBody.evalWith_call_ok (h ▸ tailRun))).2 (preserve _ h) legalAfter
  · replace run := (evalWith_dite_neg more).symm.trans run
    simp only [more, ↓reduceIte]
    exact (MBody.evalWith_lift_ok run).1


open Layered.Check.ModuleCodec

private theorem ReplayDirectoryOK.name_read {s out : parse.Input} {displays keys : List U32}
    {start : Usize} {position : Nat} {display key : U32} {parent : Option Nat}
    (prior : ReplayDirectoryOK s) (read : DirectoryNameRead s displays keys start position display key parent out) :
    ReplayDirectoryOK out := by
  cases read with
  | replay call => exact prior.replay_name call
  | generated _ _ _ _ call => exact prior.str_name call

private theorem ReplayDirectoryOK.steps {s out : parse.Input} {displays keys : List U32}
    {start : Usize} {position : Nat} {placed : List DirectoryMemberRead}
    (prior : ReplayDirectoryOK s) (steps : DirectoryPlacementSteps start s displays keys position placed out) :
    ReplayDirectoryOK out := by
  induction steps with
  | nil => exact prior
  | cons _ _ named _ _ ih => exact ih (prior.name_read named)

private theorem ReplayDirectoryOK.name_effects {s out : parse.Input}
    {imports : Slice parse.artifact.InstalledRows} {names : alloc.vec.Vec U32}
    {start : Usize} {displays keys : List U32} {position : Nat}
    (prior : ReplayDirectoryOK s)
    (effects : DirectoryNameEffects imports names start s displays keys position out) :
    ReplayDirectoryOK out := by
  induction effects with
  | nil => exact prior
  | last _ named => exact prior.name_read named
  | cons _ named _ ih => exact ih (prior.name_read named)

private theorem ReplayDirectoryOK.effects {s out : parse.Input} {imports : Slice parse.artifact.InstalledRows}
    {dir : parse.artifact.decls.Directory} {rows : parse.artifact.arena.Rows}
    (prior : ReplayDirectoryOK s) (effects : DirectoryReadEffects imports s dir rows out) :
    ReplayDirectoryOK out := by
  induction effects with
  | nil => exact prior
  | rejected rejected => exact prior.name_effects rejected
  | accepted steps _ _ _ _ ih => exact ih (prior.steps steps)

private theorem replay_directory_block_with_backing {owner : Option InputId}
    (dir : parse.artifact.decls.Directory) (s : parse.Input) (rd : parse.artifact.wire.Reader)
    (imports : Slice parse.artifact.InstalledRows) (rows : parse.artifact.arena.Rows)
    (seen) (ordinal : U32) (tag : parse.artifact.manifest.Provenance)
    (q rest : Cursor pureSignature) (out) (phys : ReplayDirectoryOK s)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (ran : (Twin.Body.Kernel.parse.artifact.decls.Directory.read_block dir s rd imports rows seen ordinal tag).eval
      (Twin.Body.Kernel.parse.artifact.decls.Directory.read_block dir s rd imports rows seen ordinal tag).entry q =
        .ok (out, rest)) :
    parse.artifact.decls.Directory.read_block dir s rd imports rows seen ordinal tag = .ok out ∧
      (out.1 = .Ok () → ReplayDirectoryOK out.2.2.1) := by
  have source := replay_directory_read_block_src (input := s) (dir := dir) (rows := rows)
    (seen := seen) (block := ordinal) (tag := tag) (imports := imports) (reader := rd)
    (fun _ _ _ _ _ _ _ _ q rest out legal ran => by
      exact (replay_directory_members_src ReplayDirectoryOK
        (fun _ _ p _ _ _ legal ran => parse.views.Input.artifact_has_copy_component_src p.2.2.2.2.2.1 legal ran)
        (fun _ _ p _ _ _ legal ran => env.Environment.name_key_src p.2.2.2.2.2.1 legal ran)
        (fun s key text p q rest out legal ran => by
          have backing := p
          obtain ⟨_, _, _, _, names, keys, intern, display, _⟩ := backing
          have source := env.Environment.str_name_src names keys intern display legal ran
          exact ⟨source, p.str_name source⟩)
        (fun s key p q rest out legal ran => by
          have backing := p
          obtain ⟨_, _, _, closure, names, keys, intern, display, decls⟩ := backing
          have source := replay_declaration_name_src decls closure names keys intern display
            q rest out legal ran
          exact ⟨source, p.replay_name source⟩)
        (fun _ _ _ p => replay_check_relocation_src p.2.2.2.2.1)
        (fun _ _ p => replay_directory_contains_src p.2.2.2.2.2.2.2.2)
        phys q rest out legal ran).1)
    q rest out legal ran
  refine ⟨source, ?_⟩
  rcases out with ⟨status, after, out, tail, table, remaining⟩
  dsimp only
  intro success
  rw [success] at source
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, steps⟩ :=
    directory_block_placement_exact source
  exact phys.steps steps

private theorem replay_read_directory_src {owner : Option InputId}
    {input : parse.Input} {reader : parse.artifact.wire.Reader}
    {imports : Slice parse.artifact.InstalledRows} {rows : parse.artifact.arena.Rows}
    {tag : parse.artifact.manifest.Provenance} {q rest : Cursor pureSignature} {out}
    (phys : ReplayDirectoryOK input) (legal : AllReplies (LegalReply pureClosures owner) q)
    (ran : (Twin.Body.Kernel.parse.artifact.decls.read_directory input reader imports rows tag).eval
      (Twin.Body.Kernel.parse.artifact.decls.read_directory input reader imports rows tag).entry q =
        .ok (out, rest)) :
    parse.artifact.decls.read_directory input reader imports rows tag = .ok out ∧
      ReplayDirectoryOK out.2.1 := by
  have source : parse.artifact.decls.read_directory input reader imports rows tag = .ok out := by
    rw [Twin.Body.Kernel.parse.artifact.decls.read_directory.eq_body] at ran
    unfold parse.artifact.decls.read_directory
    obtain ⟨⟨amount, _⟩, count, ran⟩ := body_bind_lift_ok ran
    refine Layered.Check.bind_ok_of count ?_
    cases amount with
    | Err err => exact (body_lift_ok ran).1
    | Ok bound =>
      obtain ⟨_, init, ran⟩ := body_bind_lift_ok ran
      obtain ⟨_, _, loop, ran⟩ := body_bind_ok ran
      exact Layered.Check.bind_ok_of init (Layered.Check.bind_ok_of
        (replay_directory_loop_src (fun s _ => ReplayDirectoryOK s)
          replay_directory_block_with_backing phys _ _ _ legal loop)
        (body_lift_ok ran).1)
  rcases out with ⟨status, after, tail, table⟩
  exact ⟨source, phys.effects (read_directory_effects source)⟩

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
theorem read_directory_src {owner : Option InputId}
    {input : parse.Input} {reader : parse.artifact.wire.Reader} {imports : Slice parse.artifact.InstalledRows}
    {rows : parse.artifact.arena.Rows} {tag : parse.artifact.manifest.Provenance}
    {q rest : Cursor pureSignature} {out} {table : U32 → Option env.Decl} (packed : RepPacked input table)
    (localNone : input.views.«local».flat = none)
    (closures : FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (ran : (Twin.Body.Kernel.parse.artifact.decls.read_directory input reader imports rows tag).eval
      (Twin.Body.Kernel.parse.artifact.decls.read_directory input reader imports rows tag).entry q =
        .ok (out, rest)) :
    parse.artifact.decls.read_directory input reader imports rows tag = .ok out ∧
      out.2.1.views.«local».flat = none ∧ FlatBaseOK GetKind.VecU64.kind.record out.2.1.views.closures := by
  obtain ⟨source, _, _, loc, closure, _⟩ := replay_read_directory_src
    ⟨packed.compactNone, packed.keys.keys.tables, localNone, closures,
      packed.namesBase, packed.nameKeysBase, fun fm hf => (packed.nameInternFlat.flatOK fm hf).1,
      fun fm hf => (packed.nameMapFlat.flatOK fm hf).1, fun fm hf => (packed.declsFlat.flatOK fm hf).1⟩
    legal ran
  exact ⟨source, loc, closure⟩

/-- Transfer the term reader with the occupied storage and its backing hint maps. -/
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
