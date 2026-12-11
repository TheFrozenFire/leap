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

private theorem relocate_minted_prefix_replay {self : parse.Input} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Option U32 × parse.Input}
    (hlocal : ∀ fm, self.views.local.flat = some fm →
      FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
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
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.relocate_minted_prefix self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.relocate_minted_prefix self n).entry q = ok (r, rest)) :
    parse.views.Input.relocate_minted_prefix self n = ok r ∧
      nameBacking r.2.env = nameBacking self.env ∧ r.2.views = self.views := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.relocate_minted_prefix.eq_body] at h
  let spec (src : parse.Input) (idx : U32) (start : Cursor pureSignature) (out : Option U32 × parse.Input) :=
    (∀ fm, src.views.local.flat = some fm →
      FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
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
    parse.views.Input.relocate_minted_prefix src idx = ok out ∧
      nameBacking out.2.env = nameBacking src.env ∧ out.2.views = src.views
  have replay : (∃ used, q = used ++ rest) ∧ spec self n q r := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (p : parse.Input × U32) start out finish =>
        (∃ used, start = used ++ finish) ∧ spec p.1 p.2 start out)
      _ ?_ () (self, n) q r rest h
    intro _ ⟨src, idx⟩ callCore ih start out finish run
    have consumed := fun j x q w mid hs => (ih j x q w mid hs).1
    refine ⟨member_prefix consumed _ _ run, ?_⟩
    intro localOK copyOK mintOK namesOK keysOK internOK mapOK legal
    change Kernel.parse.views.Input.relocate_minted_prefix src idx = ok out ∧
      nameBacking out.2.env = nameBacking src.env ∧ out.2.views = src.views
    rw [Kernel.parse.views.Input.relocate_minted_prefix.eq_def]
    dsimp only at run
    obtain ⟨key, afterKey, keyRun, run⟩ := bind_body_ok run
    have keyEq := env.Environment.name_key_src keysOK legal keyRun
    obtain ⟨_, keyPrefix⟩ := body_prefix _ _ keyRun
    have legalKey := allReplies_suffix (keyPrefix ▸ legal)
    obtain ⟨cloned, cloneEq, run⟩ := bind_lift_ok run
    rw [keyEq, bind_ok, cloneEq, bind_ok]
    cases cloned with
    | Root =>
      have resultEq : ok (none, src) = ok out := (MBody.evalWith_lift_ok run).1
      refine ⟨resultEq, ?_⟩
      cases Result.ok_injective resultEq
      exact ⟨rfl, rfl⟩
    | Str parent part | Num parent part =>
      obtain ⟨localName, afterLocal, localRun, run⟩ := bind_body_ok run
      have localEq := mapGet_U32_EqU32_Blanket_PairU32U32 localOK legalKey localRun
      obtain ⟨_, localPrefix⟩ := body_prefix _ _ localRun
      have legalLocal := allReplies_suffix (localPrefix ▸ legalKey)
      change (Std.bind (storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
        PairU32U32.Insts.Leap_kernelStoragePageRecord src.views.local parent) _ = ok out) ∧
        nameBacking out.2.env = nameBacking src.env ∧ out.2.views = src.views
      rw [localEq, bind_ok]
      obtain ⟨candidate, afterCandidate, candidateRun, run⟩ := MBody.evalWith_bind_ok run
      first
      | let choose (localName : Option U32) : Result (Unit ⊕ (Option U32 × parse.Input)) :=
          match localName with
          | none => ok (.inl ())
          | some copy => do
            let current ← parse.views.Input.is_current_view_copy src copy
            if current then do
              let text ← lift (alloc.sync.Arc.deref part)
              let (id, updated) ← env.Environment.str_name src.env copy text
              ok (.inr (some id, { src with env := updated }))
            else ok (.inl ())
      | let choose (localName : Option U32) : Result (Unit ⊕ (Option U32 × parse.Input)) :=
          match localName with
          | none => ok (.inl ())
          | some copy => do
            let current ← parse.views.Input.is_current_view_copy src copy
            if current then do
              let (id, updated) ← env.Environment.num_name src.env copy part
              ok (.inr (some id, { src with env := updated }))
            else ok (.inl ())
      have candidateSpec : choose localName = ok candidate ∧
          ∀ found, candidate = .inr found → nameBacking found.2.env = nameBacking src.env ∧ found.2.views = src.views := by
        cases localName with
        | none =>
          have noneEq : ok (Sum.inl ()) = ok candidate := (MBody.evalWith_lift_ok candidateRun).1
          refine ⟨noneEq, ?_⟩
          cases Result.ok_injective noneEq
          intro found impossible
          cases impossible
        | some copy =>
          obtain ⟨current, afterCurrent, currentRun, candidateRun⟩ := bind_body_ok candidateRun
          have currentEq := parse.views.Input.is_current_view_copy_src mintOK copyOK legalLocal currentRun
          obtain ⟨_, currentPrefix⟩ := body_prefix _ _ currentRun
          have legalCurrent := allReplies_suffix (currentPrefix ▸ legalLocal)
          change (Std.bind (Kernel.parse.views.Input.is_current_view_copy src copy) _ = ok candidate) ∧ _
          rw [currentEq, bind_ok]
          by_cases here : current = true
          · rw [dite_eq_left here] at candidateRun
            rw [ite_eq_left here]
            first
            | obtain ⟨text, derefEq, candidateRun⟩ := bind_lift_ok candidateRun
              rw [derefEq, bind_ok]
              obtain ⟨⟨id, env'⟩, _, nameRun, candidateRun⟩ := bind_body_ok candidateRun
              have nameEq := env.Environment.str_name_src namesOK keysOK internOK mapOK legalCurrent nameRun
              rw [nameEq, bind_ok]
              refine ⟨(MBody.evalWith_lift_ok candidateRun).1, ?_⟩
              have resultEq : Sum.inr (some id, { src with env := env' }) = candidate :=
                Result.ok_injective (MBody.evalWith_lift_ok candidateRun).1
              intro found foundEq
              cases Sum.inr.inj (resultEq.trans foundEq)
              exact ⟨str_name_backing nameEq, rfl⟩
            | obtain ⟨⟨id, env'⟩, _, nameRun, candidateRun⟩ := bind_body_ok candidateRun
              have nameEq := env.Environment.num_name_src namesOK keysOK internOK mapOK legalCurrent nameRun
              rw [nameEq, bind_ok]
              refine ⟨(MBody.evalWith_lift_ok candidateRun).1, ?_⟩
              have resultEq : Sum.inr (some id, { src with env := env' }) = candidate :=
                Result.ok_injective (MBody.evalWith_lift_ok candidateRun).1
              intro found foundEq
              cases Sum.inr.inj (resultEq.trans foundEq)
              exact ⟨num_name_backing nameEq, rfl⟩
          · rw [dite_eq_right here] at candidateRun
            rw [ite_eq_right here]
            have noEq : ok (Sum.inl ()) = ok candidate := (MBody.evalWith_lift_ok candidateRun).1
            refine ⟨noEq, ?_⟩
            cases Result.ok_injective noEq
            intro found impossible
            cases impossible
      obtain ⟨_, candidatePrefix⟩ := member_prefix consumed _ _ candidateRun
      have legalCandidate := allReplies_suffix (candidatePrefix ▸ legalLocal)
      change (Std.bind (choose localName) _ = ok out) ∧
        nameBacking out.2.env = nameBacking src.env ∧ out.2.views = src.views
      rw [candidateSpec.1, bind_ok]
      cases candidate with
      | inr found =>
        have resultEq : ok found = ok out := (MBody.evalWith_lift_ok run).1
        refine ⟨resultEq, ?_⟩
        cases Result.ok_injective resultEq
        exact candidateSpec.2 _ rfl
      | inl ignored =>
        obtain ⟨⟨resolved, updated⟩, afterParent, parentRun, run⟩ := bind_call_ok run
        obtain ⟨⟨_, parentPrefix⟩, parentSpec⟩ := ih () (src, parent) afterCandidate _ afterParent parentRun
        have legalParent := allReplies_suffix (parentPrefix ▸ legalCandidate)
        obtain ⟨parentEq, frame, viewsEq⟩ := parentSpec localOK copyOK mintOK namesOK keysOK internOK mapOK legalCandidate
        have parentEq' : parse.views.Input.relocate_minted_prefix src parent = ok (resolved, updated) := parentEq
        change (Std.bind (Kernel.parse.views.Input.relocate_minted_prefix src parent) _ = ok out) ∧
          nameBacking out.2.env = nameBacking src.env ∧ out.2.views = src.views
        rw [parentEq', bind_ok]
        cases resolved with
        | none =>
          have resultEq : ok (none, updated) = ok out := (MBody.evalWith_lift_ok run).1
          refine ⟨resultEq, ?_⟩
          cases Result.ok_injective resultEq
          exact ⟨frame, viewsEq⟩
        | some copy =>
          obtain ⟨updatedNames, updatedKeys, updatedIntern, updatedMap⟩ :=
            nameBacking_reads (after := updated.env) (before := src.env) frame namesOK keysOK internOK mapOK
          first
          | obtain ⟨text, derefEq, run⟩ := bind_lift_ok run
            change (Std.bind (lift (alloc.sync.Arc.deref part)) _ = ok out) ∧ _
            rw [derefEq, bind_ok]
            obtain ⟨⟨id, env'⟩, _, nameRun, run⟩ := bind_body_ok run
            have nameEq := env.Environment.str_name_src updatedNames updatedKeys updatedIntern updatedMap legalParent nameRun
            rw [nameEq, bind_ok]
            have resultEq : ok (some id, { updated with env := env' }) = ok out := (MBody.evalWith_lift_ok run).1
            refine ⟨resultEq, ?_⟩
            cases Result.ok_injective resultEq
            exact ⟨(str_name_backing nameEq).trans frame, viewsEq⟩
          | obtain ⟨⟨id, env'⟩, _, nameRun, run⟩ := bind_body_ok run
            have nameEq := env.Environment.num_name_src updatedNames updatedKeys updatedIntern updatedMap legalParent nameRun
            change (Std.bind (Kernel.env.Environment.num_name updated.env copy part) _ = ok out) ∧ _
            rw [nameEq, bind_ok]
            have resultEq : ok (some id, { updated with env := env' }) = ok out := (MBody.evalWith_lift_ok run).1
            refine ⟨resultEq, ?_⟩
            cases Result.ok_injective resultEq
            exact ⟨(num_name_backing nameEq).trans frame, viewsEq⟩
  exact replay.2 hlocal hcopy hmint hnames hkeys hintern hmap hq

/-- Replay the source name relocation through the local minted-name map. -/
theorem parse.views.Input.relocate_minted_prefix_src {self : parse.Input} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Option U32 × parse.Input}
    (hlocal : ∀ fm, self.views.local.flat = some fm →
      FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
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
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.relocate_minted_prefix self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.relocate_minted_prefix self n).entry q = ok (r, rest)) :
    parse.views.Input.relocate_minted_prefix self n = ok r := by
  exact (relocate_minted_prefix_replay hlocal hcopy hmint hnames hkeys hintern hmap hq h).1

private theorem minted_prefix_replay {self : parse.Input} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Option U32 × parse.Input}
    (hlocal : ∀ fm, self.views.local.flat = some fm →
      FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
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
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.minted_prefix self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.minted_prefix self n).entry q = ok (r, rest)) :
    parse.views.Input.minted_prefix self n = ok r ∧
      nameBacking r.2.env = nameBacking self.env ∧ r.2.views = self.views := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.minted_prefix.eq_body] at h
  unfold Kernel.parse.views.Input.minted_prefix
  obtain ⟨size, sizeEq, h⟩ := body_bind_lift_ok h
  rw [sizeEq, bind_ok]
  by_cases empty : size = 0#usize
  · rw [dite_eq_left empty] at h
    rw [ite_eq_left empty]
    have resultEq : ok (none, self) = ok r := (body_lift_ok h).1
    refine ⟨resultEq, ?_⟩
    cases Result.ok_injective resultEq
    exact ⟨rfl, rfl⟩
  · rw [dite_eq_right empty] at h
    rw [ite_eq_right empty]
    exact relocate_minted_prefix_replay hlocal hcopy hmint hnames hkeys hintern hmap hq h

/-- Transfer a minted-prefix lookup with its environment writeback. -/
theorem parse.views.Input.minted_prefix_src {self : parse.Input} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Option U32 × parse.Input}
    (hlocal : ∀ fm, self.views.local.flat = some fm →
      FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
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
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.minted_prefix self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.minted_prefix self n).entry q = ok (r, rest)) :
    parse.views.Input.minted_prefix self n = ok r := by
  exact (minted_prefix_replay hlocal hcopy hmint hnames hkeys hintern hmap hq h).1

private theorem view_declaration_name_loop_replay {self : parse.Input} {marker k : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : parse.Input × U32}
    (hmint : ∀ fm, self.views.minted.flat = some fm →
      FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hdecls : ∀ fm, self.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.env.name_keys.base)
    (hintern : ∀ fm, self.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, self.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.view_declaration_name_loop self marker k).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.view_declaration_name_loop self marker k).entry q = ok (r, rest)) :
    parse.views.Input.view_declaration_name_loop self marker k = ok r ∧
      nameBacking r.1.env = nameBacking self.env ∧ r.1.views = self.views := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.view_declaration_name_loop.eq_body] at h
  let spec (src : parse.Input) (marker k : U32) (start : Cursor pureSignature) (out : parse.Input × U32) :=
    (∀ fm, src.views.minted.flat = some fm →
      FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
    (∀ fm, src.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
    FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord src.env.names.base →
    FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord src.env.name_keys.base →
    (∀ fm, src.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
    (∀ fm, src.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
    AllReplies (LegalReply pureClosures own) start →
    parse.views.Input.view_declaration_name_loop src marker k = ok out ∧
      nameBacking out.1.env = nameBacking src.env ∧ out.1.views = src.views
  have replay : (∃ used, q = used ++ rest) ∧ spec self marker k q r := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (p : parse.Input × U32 × U32) start out finish =>
        (∃ used, start = used ++ finish) ∧ spec p.1 p.2.1 p.2.2 start out)
      _ ?_ () (self, marker, k) q r rest h
    intro _ ⟨src, mark, idx⟩ callCore ih start out finish run
    have consumed := fun j x q w mid hs => (ih j x q w mid hs).1
    refine ⟨member_prefix consumed _ _ run, ?_⟩
    intro mintOK declsOK namesOK keysOK internOK mapOK legal
    change Kernel.parse.views.Input.view_declaration_name_loop src mark idx = ok out ∧
      nameBacking out.1.env = nameBacking src.env ∧ out.1.views = src.views
    rw [Kernel.parse.views.Input.view_declaration_name_loop.eq_def]
    dsimp only at run
    obtain ⟨number, numberEq, run⟩ := bind_lift_ok run
    obtain ⟨⟨copy, env'⟩, afterName, nameRun, run⟩ := bind_body_ok run
    have nameEq := env.Environment.num_name_src namesOK keysOK internOK mapOK legal nameRun
    have envFrame := num_name_backing nameEq
    obtain ⟨names', keys', intern', map'⟩ := nameBacking_reads envFrame namesOK keysOK internOK mapOK
    have declsEq : env'.decls = src.env.decls := congrArg (·.2.2.2.2) envFrame
    have decls' : ∀ fm, env'.decls.flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
      declsEq.symm ▸ declsOK
    obtain ⟨_, namePrefix⟩ := body_prefix _ _ nameRun
    have legalName := allReplies_suffix (namePrefix ▸ legal)
    obtain ⟨taken, afterTaken, takenRun, run⟩ := bind_body_ok run
    have takenEq := env.Environment.taken_src decls' keys' legalName takenRun
    obtain ⟨_, takenPrefix⟩ := body_prefix _ _ takenRun
    have legalTaken := allReplies_suffix (takenPrefix ▸ legalName)
    rw [numberEq, bind_ok, nameEq, bind_ok]
    change (Std.bind (Kernel.env.Environment.taken env' copy) _ = ok out) ∧
      nameBacking out.1.env = nameBacking src.env ∧ out.1.views = src.views
    rw [takenEq, bind_ok]
    obtain ⟨step, mid, stepRun, run⟩ := MBody.evalWith_bind_ok run
    let choose : Result (parse.views.ModuleViews ⊕ (parse.Input × U32)) :=
      if taken then ok (Sum.inl src.views)
      else do
        let reserved ← storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
          PairU32U32.Insts.Leap_kernelStoragePageRecord src.views.minted copy
        if reserved then ok (Sum.inl src.views)
        else ok (Sum.inr ({ src with env := env' }, copy))
    have stepSpec : choose = ok step ∧
        (step = .inl src.views ∨ step = .inr ({ src with env := env' }, copy)) := by
      unfold choose
      by_cases existsAlready : taken = true
      · rw [dite_eq_left existsAlready] at stepRun
        rw [ite_eq_left existsAlready]
        have eq : ok (Sum.inl src.views) = ok step := (MBody.evalWith_lift_ok stepRun).1
        exact ⟨eq, .inl (Result.ok_injective eq).symm⟩
      · rw [dite_eq_right existsAlready] at stepRun
        rw [ite_eq_right existsAlready]
        obtain ⟨reserved, _, reservedRun, stepRun⟩ := bind_body_ok stepRun
        have reservedEq := mapContainsKey_U32_EqU32_Blanket_PairU32U32 mintOK legalTaken reservedRun
        rw [reservedEq, bind_ok]
        cases reserved with
        | false =>
          have eq : ok (Sum.inr ({ src with env := env' }, copy)) = ok step := (MBody.evalWith_lift_ok stepRun).1
          exact ⟨eq, .inr (Result.ok_injective eq).symm⟩
        | true =>
          have eq : ok (Sum.inl src.views) = ok step := (MBody.evalWith_lift_ok stepRun).1
          exact ⟨eq, .inl (Result.ok_injective eq).symm⟩
    obtain ⟨_, stepPrefix⟩ := member_prefix consumed _ _ stepRun
    have legalStep := allReplies_suffix (stepPrefix ▸ legalTaken)
    change (Std.bind choose _ = ok out) ∧ nameBacking out.1.env = nameBacking src.env ∧ out.1.views = src.views
    rw [stepSpec.1, bind_ok]
    rcases stepSpec.2 with stepEq | stepEq <;> rw [stepEq] at run ⊢
    · obtain ⟨next, nextEq, run⟩ := bind_lift_ok run
      change (Std.bind (lift (idx.wrapping_add 1#u32)) _ = ok out) ∧ _
      rw [nextEq, bind_ok]
      obtain ⟨eq, frame, views⟩ := (ih () ({ src with env := env' }, mark, next) mid out finish
        (MBody.evalWith_call_ok run)).2 mintOK decls' names' keys' intern' map' legalStep
      exact ⟨eq, frame.trans envFrame, views⟩
    · have eq : ok ({ src with env := env' }, copy) = ok out := (MBody.evalWith_lift_ok run).1
      refine ⟨eq, ?_⟩
      cases Result.ok_injective eq
      exact ⟨envFrame, rfl⟩
  exact replay.2 hmint hdecls hnames hkeys hintern hmap hq

/-- Replay the fresh-copy search, including the interned candidates it leaves in the environment. -/
theorem parse.views.Input.view_declaration_name_loop_src {self : parse.Input} {marker k : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : parse.Input × U32}
    (hmint : ∀ fm, self.views.minted.flat = some fm →
      FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hdecls : ∀ fm, self.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.env.name_keys.base)
    (hintern : ∀ fm, self.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, self.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.view_declaration_name_loop self marker k).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.view_declaration_name_loop self marker k).entry q = ok (r, rest)) :
    parse.views.Input.view_declaration_name_loop self marker k = ok r := by
  exact (view_declaration_name_loop_replay hmint hdecls hnames hkeys hintern hmap hq h).1

end Leap.Host.Transfer
