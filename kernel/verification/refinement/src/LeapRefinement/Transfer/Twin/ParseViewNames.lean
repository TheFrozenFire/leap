module

public import LeapRefinement.Transfer.Twin.EnvIntern
public import LeapRefinement.Transfer.Twin.ParseViews
import Layered.Check.EnvBacking
import Layered.Check.Unwind

/-! Source equations for name resolution in parse views. -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Statement Leap.Host Leap.Host.Accessors Leap.Host.Occurrence Leap.Host.PureRun Leap.Refinement.Terms

namespace Leap.Host.Transfer

/-- Name interning preserves the backing read by the name and declaration transfers. -/
private abbrev nameBacking (ev : env.Environment) :=
  (ev.names.base, ev.name_keys.base, ev.name_map.flat, ev.name_intern.flat, ev.decls)

private theorem record_new_name_backing {before after : env.Environment} {n found : U32}
    {key : env.NameKey} {display : alloc.sync.Arc Str}
    (h : env.Environment.record_new_name before n key display true = ok (found, after)) :
    nameBacking after = nameBacking before := by
  obtain ⟨_, _, _, _, _, rfl, _, hn, _, hk, hm, _⟩ := Layered.Check.record_new_name_frame h
  simp only [nameBacking, hn, hk, hm]

private theorem intern_name_in_backing {before after : env.Environment} {key : env.NameKey}
    {n : U32} {buf buf' : String} (nonroot : key ≠ .Root)
    (h : env.Environment.intern_name_in before key buf true = ok (n, after, buf')) :
    nameBacking after = nameBacking before := by
  obtain ⟨_, _, _, _, _, _, _, rfl, _, _, hn, _, hk, hm, hi, _⟩ := Layered.Check.intern_name_in_frame nonroot h
  simp only [nameBacking, hn, hk, hm, hi]

private theorem str_probe_backing (part : Str) (put : Option env.CompactNameIntern → Option env.CompactNameIntern) :
    ∀ (decls : alloc.sync.Arc (storage.Map U32 (alloc.sync.Arc env.Decl)))
      (names : verified_arena.Arena (alloc.sync.Arc Str))
      (nm : alloc.sync.Arc (storage.Map (alloc.sync.Arc Str) U32))
      (keys : verified_arena.Arena env.NameKey) (ni : storage.Map env.NameKey U32)
      (cache : Option (alloc.sync.Arc env.CheckingCache)) (dl nl : env.MapLedger)
      (label : U64) (undo : Usize) (written : Option (alloc.vec.Vec U32))
      (pre : U32) (buffer : String) (track : Bool) (compact : env.CompactNameIntern)
      (code : U32) (filter slot : Usize) (tail : Slice env.NameKey) (out : U32 × env.Environment × String),
      env.Environment.str_name_in_loop part put decls names nm keys ni cache dl nl label undo written
        pre buffer track compact code filter slot tail = ok out →
        track = true → nameBacking out.2.1 = (names.base, keys.base, nm.flat, ni.flat, decls) := by
  partial_induct env.Environment.str_name_in_loop
  intro recur ih decls names nm keys ni cache dl nl label undo written pre buffer track compact code filter slot tail out h trackEq
  subst track
  unwind h
  all_goals first
  | (cases Result.ok_injective h; rfl)
  | (cases Result.ok_injective h; exact record_new_name_backing (by assumption))
  | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h rfl

private theorem num_probe_backing (put : Option env.CompactNameIntern → Option env.CompactNameIntern) :
    ∀ (decls : alloc.sync.Arc (storage.Map U32 (alloc.sync.Arc env.Decl)))
      (names : verified_arena.Arena (alloc.sync.Arc Str))
      (nm : alloc.sync.Arc (storage.Map (alloc.sync.Arc Str) U32))
      (keys : verified_arena.Arena env.NameKey) (ni : storage.Map env.NameKey U32)
      (cache : Option (alloc.sync.Arc env.CheckingCache)) (dl nl : env.MapLedger)
      (label : U64) (undo : Usize) (written : Option (alloc.vec.Vec U32))
      (pre : U32) (num : num_bigint.biguint.BigUint) (buffer : String) (track : Bool) (compact : env.CompactNameIntern)
      (code : U32) (filter slot : Usize) (tail : Slice env.NameKey) (out : U32 × env.Environment × String),
      env.Environment.num_name_in_loop put decls names nm keys ni cache dl nl label undo written
        pre num buffer track compact code filter slot tail = ok out →
        track = true → nameBacking out.2.1 = (names.base, keys.base, nm.flat, ni.flat, decls) := by
  partial_induct env.Environment.num_name_in_loop
  intro recur ih decls names nm keys ni cache dl nl label undo written pre num buffer track compact code filter slot tail out h trackEq
  subst track
  unwind h
  all_goals first
  | (cases Result.ok_injective h; rfl)
  | (cases Result.ok_injective h; exact record_new_name_backing (by assumption))
  | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h rfl

private theorem str_name_backing {before after : env.Environment} {pre r : U32} {part : Str}
    (h : env.Environment.str_name before pre part = ok (r, after)) :
    nameBacking after = nameBacking before := by
  unfold env.Environment.str_name at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, run, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.str_name_in at run
  obtain ⟨⟨table, put⟩, _, run⟩ := bind_eq_ok run
  cases table with
  | none =>
    obtain ⟨text, _, run⟩ := bind_eq_ok run
    exact intern_name_in_backing (before := { before with compact_name_intern := put none })
      (key := .Str pre text) (by intro h; cases h) run
  | some compact =>
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    exact str_probe_backing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run rfl

private theorem num_name_backing {before after : env.Environment} {pre r : U32}
    {num : num_bigint.biguint.BigUint} (h : env.Environment.num_name before pre num = ok (r, after)) :
    nameBacking after = nameBacking before := by
  unfold env.Environment.num_name at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, run, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.num_name_in at run
  obtain ⟨⟨table, put⟩, _, run⟩ := bind_eq_ok run
  cases table with
  | none =>
    exact intern_name_in_backing (before := { before with compact_name_intern := put none })
      (key := .Num pre num) (by intro h; cases h) run
  | some compact =>
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    exact num_probe_backing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run rfl

private theorem nameBacking_reads {before after : env.Environment}
    (frame : nameBacking after = nameBacking before)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord before.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord before.name_keys.base)
    (hintern : ∀ fm, before.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, before.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) :
    FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord after.names.base ∧
    FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord after.name_keys.base ∧
    (∀ fm, after.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
    (∀ fm, after.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) := by
  have namesEq : after.names.base = before.names.base := congrArg Prod.fst frame
  have keysEq : after.name_keys.base = before.name_keys.base := congrArg (·.2.1) frame
  have mapEq : after.name_map.flat = before.name_map.flat := congrArg (·.2.2.1) frame
  have internEq : after.name_intern.flat = before.name_intern.flat := congrArg (·.2.2.2.1) frame
  exact ⟨namesEq.symm ▸ hnames, keysEq.symm ▸ hkeys, internEq.symm ▸ hintern, mapEq.symm ▸ hmap⟩

/-- A legal display run returns the source's relocated name and updated input. -/
theorem parse.views.Input.display_src {self : parse.Input} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × parse.Input}
    (hcopy : ∀ fm, self.views.copy_of.flat = some fm →
      FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmint : ∀ fm, self.views.minted.flat = some fm →
      FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.env.name_keys.base)
    (hintern : ∀ fm, self.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, self.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.display self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.display self n).entry q = ok (r, rest)) :
    parse.views.Input.display self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.display.eq_body] at h
  let spec (src : parse.Input) (idx : U32) (start : Cursor pureSignature) (out : U32 × parse.Input) :=
    (∀ fm, src.views.copy_of.flat = some fm →
      FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
    (∀ fm, src.views.minted.flat = some fm →
      FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
    FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord src.env.names.base →
    FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord src.env.name_keys.base →
    (∀ fm, src.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
    (∀ fm, src.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
    AllReplies (LegalReply pureClosures own) start →
    parse.views.Input.display src idx = ok out ∧ nameBacking out.2.env = nameBacking src.env
  have replay : (∃ used, q = used ++ rest) ∧ spec self n q r := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (p : parse.Input × U32) start out finish =>
        (∃ used, start = used ++ finish) ∧ spec p.1 p.2 start out)
      _ ?_ () (self, n) q r rest h
    intro _ ⟨src, idx⟩ callCore ih start out finish run
    have consumed := fun j x q w mid hs => (ih j x q w mid hs).1
    refine ⟨member_prefix consumed _ _ run, ?_⟩
    intro copyOK mintOK namesOK keysOK internOK mapOK legal
    change Kernel.parse.views.Input.display src idx = ok out ∧ nameBacking out.2.env = nameBacking src.env
    rw [Kernel.parse.views.Input.display.eq_def]
    dsimp only at run
    obtain ⟨firstName, afterCopy, copyRun, run⟩ := bind_body_ok run
    have copyEq := mapGet_U32_EqU32_Blanket_PairU32U32 copyOK legal copyRun
    obtain ⟨_, copyPrefix⟩ := body_prefix _ _ copyRun
    have legalCopy := allReplies_suffix (copyPrefix ▸ legal)
    rw [copyEq, bind_ok]
    obtain ⟨fallback, afterFallback, fallbackRun, run⟩ := MBody.evalWith_bind_ok run
    have fallbackEq : core.option.Option.or_else
      parse.views.Input.display.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared0U32
      firstName (src.views.minted, idx) = ok fallback := by
      cases firstName with
      | none =>
        exact parse.views.Input.display.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared0U32.call_once_src
          (c := (src.views.minted, idx)) mintOK legalCopy (MBody.evalWith_ofBody_ok fallbackRun)
      | some found => exact (MBody.evalWith_lift_ok fallbackRun).1
    obtain ⟨_, fallbackPrefix⟩ := member_prefix consumed _ _ fallbackRun
    have legalFallback := allReplies_suffix (fallbackPrefix ▸ legalCopy)
    rw [fallbackEq, bind_ok]
    cases fallback with
    | some found =>
      have resultEq : ok (found, src) = ok out := (MBody.evalWith_lift_ok run).1
      refine ⟨resultEq, ?_⟩
      cases Result.ok_injective resultEq
      rfl
    | none =>
      obtain ⟨key, afterKey, keyRun, run⟩ := bind_body_ok run
      have keyEq := env.Environment.name_key_src keysOK legalFallback keyRun
      obtain ⟨_, keyPrefix⟩ := body_prefix _ _ keyRun
      have legalKey := allReplies_suffix (keyPrefix ▸ legalFallback)
      obtain ⟨cloned, cloneEq, run⟩ := bind_lift_ok run
      rw [keyEq, bind_ok, cloneEq, bind_ok]
      cases cloned with
      | Root =>
        have resultEq : ok (idx, src) = ok out := (MBody.evalWith_lift_ok run).1
        refine ⟨resultEq, ?_⟩
        cases Result.ok_injective resultEq
        rfl
      | Str parent part | Num parent part =>
        obtain ⟨⟨prefix', updated⟩, afterParent, parentRun, run⟩ := bind_call_ok run
        obtain ⟨⟨_, parentPrefix⟩, parentSpec⟩ := ih () (src, parent) afterKey _ afterParent parentRun
        have legalParent := allReplies_suffix (parentPrefix ▸ legalKey)
        obtain ⟨parentEq, frame⟩ := parentSpec copyOK mintOK namesOK keysOK internOK mapOK legalKey
        have parentEq' : parse.views.Input.display src parent = ok (prefix', updated) := parentEq
        change (Std.bind (Kernel.parse.views.Input.display src parent) _ = Result.ok out) ∧
          nameBacking out.2.env = nameBacking src.env
        rw [parentEq', bind_ok]
        change (if prefix' = parent then _ else _) = Result.ok out ∧ nameBacking out.2.env = nameBacking src.env
        by_cases unchanged : prefix' = parent
        · rw [dite_eq_left unchanged] at run
          rw [ite_eq_left unchanged]
          have resultEq : ok (idx, updated) = ok out := (MBody.evalWith_lift_ok run).1
          refine ⟨resultEq, ?_⟩
          cases Result.ok_injective resultEq
          exact frame
        · rw [dite_eq_right unchanged] at run
          rw [ite_eq_right unchanged]
          obtain ⟨updatedNames, updatedKeys, updatedIntern, updatedMap⟩ :=
            nameBacking_reads (after := updated.env) (before := src.env) frame namesOK keysOK internOK mapOK
          first
          | obtain ⟨text, derefEq, run⟩ := bind_lift_ok run
            rw [derefEq, bind_ok]
            obtain ⟨⟨id, env'⟩, _, nameRun, run⟩ := bind_body_ok run
            have nameEq := env.Environment.str_name_src updatedNames updatedKeys updatedIntern updatedMap legalParent nameRun
            rw [nameEq, bind_ok]
            have resultEq : ok (id, { updated with env := env' }) = ok out := (MBody.evalWith_lift_ok run).1
            refine ⟨resultEq, ?_⟩
            cases Result.ok_injective resultEq
            exact (str_name_backing nameEq).trans frame
          | obtain ⟨⟨id, env'⟩, _, nameRun, run⟩ := bind_body_ok run
            have nameEq := env.Environment.num_name_src updatedNames updatedKeys updatedIntern updatedMap legalParent nameRun
            rw [nameEq, bind_ok]
            have resultEq : ok (id, { updated with env := env' }) = ok out := (MBody.evalWith_lift_ok run).1
            refine ⟨resultEq, ?_⟩
            cases Result.ok_injective resultEq
            exact (num_name_backing nameEq).trans frame
  exact (replay.2 hcopy hmint hnames hkeys hintern hmap hq).1

/-- Transfer a public display-name call, including the empty-map fast path. -/
theorem parse.views.Input.display_name_src {self : parse.Input} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × parse.Input}
    (hcopy : ∀ fm, self.views.copy_of.flat = some fm →
      FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmint : ∀ fm, self.views.minted.flat = some fm →
      FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.env.name_keys.base)
    (hintern : ∀ fm, self.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, self.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.display_name self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.display_name self n).entry q = ok (r, rest)) :
    parse.views.Input.display_name self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.display_name.eq_body] at h
  unfold Kernel.parse.views.Input.display_name
  obtain ⟨copyLen, copyLenEq, h⟩ := body_bind_lift_ok h
  rw [copyLenEq, bind_ok]
  by_cases copyEmpty : copyLen = 0#usize
  · rw [dite_eq_left copyEmpty] at h
    rw [ite_eq_left copyEmpty]
    obtain ⟨mintLen, mintLenEq, h⟩ := body_bind_lift_ok h
    rw [mintLenEq, bind_ok]
    by_cases mintEmpty : mintLen = 0#usize
    · rw [dite_eq_left mintEmpty] at h
      rw [ite_eq_left mintEmpty]
      exact (body_lift_ok h).1
    · rw [dite_eq_right mintEmpty] at h
      rw [ite_eq_right mintEmpty]
      exact parse.views.Input.display_src hcopy hmint hnames hkeys hintern hmap hq h
  · rw [dite_eq_right copyEmpty] at h
    rw [ite_eq_right copyEmpty]
    exact parse.views.Input.display_src hcopy hmint hnames hkeys hintern hmap hq h

end Leap.Host.Transfer
