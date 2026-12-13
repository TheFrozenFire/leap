module

public import LeapRefinement.Transfer.Twin.ParseViews

/-! Source transfers for the name and dependency reads used by declaration installation. -/

@[expose] public section

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors

private noncomputable abbrev mapLen {V : Type} (m : storage.Map U32 V) := storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
  U32.Insts.Leap_kernelStorageStableHash m

/-- A legal run of dependency lookup gives the source's visibility verdict or declaration. -/
theorem parse.views.Input.get_dependency_src {s : parse.Input} {n : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {out : core.result.Result env.Decl (error_ast.Error error.Diagnostic)}
    (declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (names : ArenaWF s.env.names)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.parse.views.Input.get_dependency s n).eval
      (Twin.Body.Kernel.parse.views.Input.get_dependency s n).entry q = ok (out, rest)) :
    parse.views.Input.get_dependency s n = ok out := by
  rw [Twin.Body.Kernel.parse.views.Input.get_dependency.eq_body] at run
  rw [parse.views.Input.get_dependency.eq_def, parse.views.Input.check_dependency_visibility.eq_def]
  obtain ⟨answer, mid, visibility, finish⟩ := body_bind_ok run
  obtain ⟨_, preVisibility⟩ := body_prefix _ _ visibility
  have legalMid := allReplies_suffix (preVisibility ▸ legal)
  rw [Twin.Body.Kernel.parse.views.Input.check_dependency_visibility.eq_body] at visibility
  obtain ⟨visible, _, visibleRun, afterVisible⟩ := body_bind_ok visibility
  rw [parse.views.ModuleViews.visible_src closures legal visibleRun, bind_ok]
  by_cases yes : visible = true
  · rw [ite_eq_left yes, bind_ok]
    have answerEq := Result.ok_injective (body_lift_ok ((body_dite_pos yes).symm.trans afterVisible)).1
    subst answer
    exact env.Environment.get_src declMap names legalMid finish
  · rw [ite_eq_right yes]
    replace afterVisible := (body_dite_neg yes).symm.trans afterVisible
    obtain ⟨_, pre⟩ := body_prefix _ _ visibleRun
    obtain ⟨err, _, report, afterVisible⟩ := body_bind_ok afterVisible
    rw [env.Environment.unknown_constant_src names (allReplies_suffix (pre ▸ legal)) report, bind_ok]
    have answerEq := Result.ok_injective (body_lift_ok afterVisible).1
    subst answer
    rw [bind_ok]
    exact (body_lift_ok finish).1

theorem parse.Input.literal_dependencies_loop_src {s : parse.Input} {iter : core.slice.iter.Iter Str}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (localMap : ∀ len, storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.«local» = ok len → len ≠ 0#usize →
      ∀ fm, s.views.«local».flat = some fm →
        FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (names : ArenaWF s.env.names)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.literal_dependencies_loop iter s).eval
      (Twin.Body.Kernel.parse.Input.literal_dependencies_loop iter s).entry q = ok (out, rest)) :
    parse.Input.literal_dependencies_loop iter s = ok out := by
  rw [Twin.Body.Kernel.parse.Input.literal_dependencies_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : core.slice.iter.Iter Str × parse.Input)
      q (out : core.result.Result Unit (error_ast.Error error.Diagnostic)) (_ : Cursor pureSignature) =>
      p.2 = s → AllReplies (LegalReply pureClosures o) q →
        parse.Input.literal_dependencies_loop p.1 p.2 = ok out)
    _ ?_ () (iter, s) q out rest run rfl legal
  intro _ ⟨iter, input⟩ cc ih cursor out tail run same legal
  dsimp only at same run ⊢
  subst input
  obtain ⟨⟨text, it⟩, iterRun, afterIter⟩ := bind_lift_ok run
  rw [parse.Input.literal_dependencies_loop.eq_def, iterRun, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases text with
  | none => exact (MBody.evalWith_lift_ok afterIter).1
  | some text =>
    obtain ⟨nm, mid, lookup, afterLookup⟩ := bind_body_ok afterIter
    dsimp only
    rw [parse.views.Input.spelling_src
      (fun _ hm => by cases Result.ok_injective hm; exact nameMap) localMap
      (fun _ hm => by cases Result.ok_injective hm; exact declMap) closures legal lookup, bind_ok]
    have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
      obtain ⟨_, rfl⟩ := body_prefix _ _ lookup
      exact allReplies_suffix legal
    by_cases missing : core.option.Option.is_none nm = true
    · replace afterLookup := (evalWith_dite_pos missing).symm.trans afterLookup
      rw [ite_eq_left missing]
      obtain ⟨m, mapRun, afterMap⟩ := bind_lift_ok afterLookup
      obtain ⟨_, mid', fallback, afterFallback⟩ := bind_body_ok afterMap
      have mapEq : m = s.env.name_map.deref := (Result.ok_injective mapRun).symm
      subst m
      rw [mapRun, bind_ok, mapGet_Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32
        nameMap legalMid fallback, bind_ok]
      obtain ⟨resolved, resolveRun, afterResolve⟩ := bind_lift_ok afterFallback
      rw [resolveRun, bind_ok]
      cases resolved with
      | Err _ => exact (MBody.evalWith_lift_ok afterResolve).1
      | Ok n =>
        have legalFallback : AllReplies (LegalReply pureSessionProgram.closures o) mid' := by
          obtain ⟨_, rfl⟩ := body_prefix _ _ fallback
          exact allReplies_suffix legalMid
        obtain ⟨dep, afterDep, depRun, depTail⟩ := bind_body_ok afterResolve
        dsimp only
        rw [parse.views.Input.get_dependency_src declMap closures names legalFallback depRun, bind_ok]
        cases dep with
        | Err _ => exact (MBody.evalWith_lift_ok depTail).1
        | Ok _ =>
          have legalDep : AllReplies (LegalReply pureSessionProgram.closures o) afterDep := by
            obtain ⟨_, rfl⟩ := body_prefix _ _ depRun
            exact allReplies_suffix legalFallback
          obtain ⟨_, _, unknownRun, finish⟩ := bind_body_ok depTail
          dsimp only
          rw [env.Environment.unknown_constant_src names legalDep unknownRun, bind_ok]
          exact (MBody.evalWith_lift_ok finish).1
    · replace afterLookup := (evalWith_dite_neg missing).symm.trans afterLookup
      rw [ite_eq_right missing]
      exact ih () (it, s) _ _ _ (MBody.evalWith_call_ok afterLookup)
        rfl legalMid

theorem parse.Input.literal_dependencies_src {s : parse.Input} {spellings : Slice Str}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (localMap : ∀ len, storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.«local» = ok len → len ≠ 0#usize →
      ∀ fm, s.views.«local».flat = some fm →
        FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (names : ArenaWF s.env.names)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.literal_dependencies s spellings).eval
      (Twin.Body.Kernel.parse.Input.literal_dependencies s spellings).entry q = ok (out, rest)) :
    s.literal_dependencies spellings = ok out := by
  rw [Twin.Body.Kernel.parse.Input.literal_dependencies.eq_body] at run
  rw [parse.Input.literal_dependencies.eq_def]
  obtain ⟨_, iterRun, scan⟩ := body_bind_lift_ok run
  rw [iterRun, bind_ok]
  exact parse.Input.literal_dependencies_loop_src nameMap declMap localMap closures names legal scan

private theorem screen_copy_name_src {s : parse.Input} {n : U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (keys : ArenaWF s.env.name_keys) (names : ArenaWF s.env.names)
    (minted : s.views.minted.flat = none) (copies : s.views.copy_of.flat = none)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.views.Input.screen_copy_name s n).eval
      (Twin.Body.Kernel.parse.views.Input.screen_copy_name s n).entry q = ok (out, rest)) :
    parse.views.Input.screen_copy_name s n = ok out := by
  rw [Twin.Body.Kernel.parse.views.Input.screen_copy_name.eq_body] at run
  rw [parse.views.Input.screen_copy_name.eq_def]
  obtain ⟨keyArena, arenaRun, run⟩ := body_bind_lift_ok run
  obtain ⟨index, castRun, run⟩ := body_bind_lift_ok run
  have keyEq : keyArena = s.env.name_keys := (Result.ok_injective arenaRun).symm
  subst keyArena
  rw [arenaRun, bind_ok, castRun, bind_ok]
  obtain ⟨key, mid, keyRun, run⟩ := body_bind_ok run
  have keySource : verified_arena.Arena.try_get env.NameKey.Insts.Leap_kernelStoragePageRecord
      s.env.name_keys index = ok key := arena_try_get_transfer .NameKey keys.base legal keyRun
  rw [keySource, bind_ok]
  by_cases missing : core.option.Option.is_none key = true
  · rw [ite_eq_left missing]
    exact (body_lift_ok ((body_dite_pos missing).symm.trans run)).1
  rw [ite_eq_right missing]
  replace run := (body_dite_neg missing).symm.trans run
  obtain ⟨_, hMid⟩ := body_prefix _ _ keyRun
  have legalMid := allReplies_suffix (hMid ▸ legal)
  obtain ⟨copy, midCopy, copyRun, run⟩ := body_bind_ok run
  rw [parse.views.has_copy_component_src keys.base legalMid copyRun, bind_ok]
  by_cases hasCopy : copy = true
  · rw [ite_eq_left hasCopy]
    replace run := (body_dite_pos hasCopy).symm.trans run
    obtain ⟨_, hCopy⟩ := body_prefix _ _ copyRun
    have legalCopy := allReplies_suffix (hCopy ▸ legalMid)
    obtain ⟨isMinted, midMinted, mintedRun, run⟩ := body_bind_ok run
    rw [mapContainsKey_U32_EqU32_Blanket_PairU32U32
      (fun _ flat => by rw [minted] at flat; cases flat) legalCopy mintedRun, bind_ok]
    by_cases hasMinted : isMinted = true
    · rw [ite_eq_left hasMinted]
      exact (body_lift_ok ((body_dite_pos hasMinted).symm.trans run)).1
    rw [ite_eq_right hasMinted]
    replace run := (body_dite_neg hasMinted).symm.trans run
    obtain ⟨_, hMinted⟩ := body_prefix _ _ mintedRun
    have legalMinted := allReplies_suffix (hMinted ▸ legalCopy)
    obtain ⟨isCopy, midOf, ofRun, run⟩ := body_bind_ok run
    rw [mapContainsKey_U32_EqU32_Blanket_PairU32U32
      (fun _ flat => by rw [copies] at flat; cases flat) legalMinted ofRun, bind_ok]
    by_cases hasCopyOf : isCopy = true
    · rw [ite_eq_left hasCopyOf]
      exact (body_lift_ok ((body_dite_pos hasCopyOf).symm.trans run)).1
    rw [ite_eq_right hasCopyOf]
    replace run := (body_dite_neg hasCopyOf).symm.trans run
    obtain ⟨_, hOf⟩ := body_prefix _ _ ofRun
    have legalOf := allReplies_suffix (hOf ▸ legalMinted)
    obtain ⟨nameArena, arenaRun, run⟩ := body_bind_lift_ok run
    obtain ⟨index2, castRun2, run⟩ := body_bind_lift_ok run
    have arenaEq : nameArena = s.env.names := (Result.ok_injective arenaRun).symm
    subst nameArena
    obtain ⟨display, _, nameRun, run⟩ := body_bind_ok run
    have displaySource : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names index2 = ok display :=
      arena_index_transfer .ArcStr names.base legalOf nameRun
    have sameIndex : index2 = index := Result.ok_injective (castRun2.symm.trans castRun)
    rw [sameIndex] at displaySource
    rw [arenaRun, bind_ok, bind_ok, displaySource, bind_ok]
    exact (body_lift_ok run).1
  · rw [ite_eq_right hasCopy]
    exact (body_lift_ok ((body_dite_neg hasCopy).symm.trans run)).1

/-- Copy-name screening agrees with the source on the unpacked session maps. -/
theorem parse.views.Input.reject_copy_name_src {s : parse.Input} {n : U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (keys : ArenaWF s.env.name_keys) (names : ArenaWF s.env.names)
    (minted : s.views.minted.flat = none) (copies : s.views.copy_of.flat = none)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.views.Input.reject_copy_name s n).eval
      (Twin.Body.Kernel.parse.views.Input.reject_copy_name s n).entry q = ok (out, rest)) :
    parse.views.Input.reject_copy_name s n = ok out := by
  rw [Twin.Body.Kernel.parse.views.Input.reject_copy_name.eq_body] at run
  rw [parse.views.Input.reject_copy_name.eq_def]
  by_cases copy : s.views.read_copy_component = true
  · rw [ite_eq_left copy]
    exact screen_copy_name_src keys names minted copies legal ((body_dite_pos copy).symm.trans run)
  · rw [ite_eq_right copy]
    exact (body_lift_ok ((body_dite_neg copy).symm.trans run)).1

private abbrev SpellingIter := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Str)
private abbrev SpellingHandles := Array (Option U32) 25#usize

private theorem refresh_context_loop_idle_src {s : parse.Input}
    {iter : SpellingIter} {handles out : SpellingHandles}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (idle : s.views.current = none) (empty : mapLen s.views.«local» = ok 0#usize)
    (unpackedNames : s.env.name_map.flat = none) (unpackedDecls : s.env.decls.flat = none)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.views.Input.refresh_context_loop iter s handles).eval
      (Twin.Body.Kernel.parse.views.Input.refresh_context_loop iter s handles).entry q = ok (out, rest)) :
    parse.views.Input.refresh_context_loop iter s handles = ok out := by
  rw [Twin.Body.Kernel.parse.views.Input.refresh_context_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : SpellingIter × parse.Input × SpellingHandles)
      cursor (out : SpellingHandles) (_ : Cursor pureSignature) =>
      p.2.1.views.current = none → mapLen p.2.1.views.«local» = ok 0#usize →
      p.2.1.env.name_map.flat = none → p.2.1.env.decls.flat = none →
      AllReplies (LegalReply pureSessionProgram.closures o) cursor →
        parse.views.Input.refresh_context_loop p.1 p.2.1 p.2.2 = ok out)
    _ ?_ () (iter, s, handles) q out rest run idle empty unpackedNames unpackedDecls legal
  intro _ ⟨iter, s, handles⟩ cc ih cursor out tail run idle empty unpackedNames unpackedDecls legal
  dsimp only at idle empty unpackedNames unpackedDecls
  obtain ⟨⟨step, it⟩, iterRun, run⟩ := bind_lift_ok run
  rw [parse.views.Input.refresh_context_loop.eq_def, iterRun, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases step with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some p =>
    obtain ⟨i, text⟩ := p
    obtain ⟨nm, mid, lookup, run⟩ := bind_body_ok run
    have read : parse.views.Input.spelling s text = ok nm :=
      parse.views.Input.spelling_src (self := s) (text := text)
        (fun _ hm fm hf => by
          cases Result.ok_injective hm
          change s.env.name_map.flat = some fm at hf
          rw [unpackedNames] at hf
          cases hf)
        (fun _ hlen hne => False.elim (hne (Result.ok_injective (hlen.symm.trans empty))))
        (fun _ hm fm hf => by
          cases Result.ok_injective hm
          change s.env.decls.flat = some fm at hf
          rw [unpackedDecls] at hf
          cases hf)
        (fun _ hc => by rw [idle] at hc; cases hc) legal lookup
    change (do
      let nm ← parse.views.Input.spelling s text
      let hs ← handles.update i nm
      parse.views.Input.refresh_context_loop it s hs) = ok out
    rw [read, bind_ok]
    obtain ⟨hs, update, run⟩ := bind_lift_ok run
    change handles.update i nm = ok hs at update
    rw [update, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ lookup
    exact ih () (it, s, hs) mid out tail (MBody.evalWith_call_ok run)
      idle empty unpackedNames unpackedDecls (allReplies_suffix (pre ▸ legal))

/-- Refreshing a context from an idle module view resolves the same spellings as the source. -/
theorem parse.views.Input.refresh_context_idle_src {s out : parse.Input} {force : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (idle : s.views.current = none)
    (empty : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.«local» = ok 0#usize)
    (unpackedNames : s.env.name_map.flat = none) (unpackedDecls : s.env.decls.flat = none)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.views.Input.refresh_context s force).eval
      (Twin.Body.Kernel.parse.views.Input.refresh_context s force).entry q = ok (out, rest)) :
    parse.views.Input.refresh_context s force = ok out := by
  rw [Twin.Body.Kernel.parse.views.Input.refresh_context.eq_body] at run
  rw [parse.views.Input.refresh_context.eq_def]
  iterate 3
    obtain ⟨_, liftRun, run⟩ := body_bind_lift_ok run
    rw [liftRun, bind_ok]
  obtain ⟨_, _, loop, run⟩ := body_bind_ok run
  rw [refresh_context_loop_idle_src idle empty unpackedNames unpackedDecls legal loop, bind_ok]
  exact (body_lift_ok run).1

end Leap.Host.Transfer
