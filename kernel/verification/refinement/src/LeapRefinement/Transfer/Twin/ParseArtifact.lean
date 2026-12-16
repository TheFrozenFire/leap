module

public import LeapRefinement.Transfer.Twin.ArtifactEncode
public import LeapRefinement.Transfer.Twin.ParseInstallM4
public import LeapRefinement.Transfer.Twin.ParseViewNames
public import LeapRefinement.Transfer.Twin.LevelStoreWF
public import LeapRefinement.Host.Twin.Bodies.L008_1

/-! Legal-reply source transfer for `parse.artifact` manifest, import-resolution,
inductive-link validation, and arena table-reading routines. -/

@[expose] public section

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors Leap.Host.Generated

namespace Leap.Host.Transfer

private theorem bind_ok_of {α β : Type} {x : Result α} {f : α → Result β} {a : α} {b : β}
    (hx : x = .ok a) (hf : f a = .ok b) : Aeneas.Std.bind x f = .ok b := by
  rw [hx, bind_ok]; exact hf

private theorem bind_ok_step {α β : Type} {x : Result α} {f : α → Result β}
    {a : α} {b : β} {P : α → Prop}
    (hx : x = .ok a ∧ P a) (hf : P a → f a = .ok b) : Aeneas.Std.bind x f = .ok b :=
  bind_ok_of hx.1 (hf hx.2)

private theorem bind_ok_path {α β : Type} {x : Result α} {f : α → Result β}
    {a : α} {b : β} {P : α → Prop} {Q : β → Prop}
    (hx : x = .ok a ∧ P a) (hf : P a → f a = .ok b ∧ Q b) :
    Aeneas.Std.bind x f = .ok b ∧ Q b :=
  let h := hf hx.2
  ⟨bind_ok_of hx.1 h.1, h.2⟩

private theorem uscalar_eq_of_bv {a b : U8} (h : a.bv = b.bv) : a = b :=
  UScalar.eq_of_val_eq (congrArg BitVec.toNat h)

private theorem mapGetBaseLoop_PairU32ArcInstalled_src {own : Option InputId}
    {m : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)} {key : U32}
    {val : alloc.sync.Arc (storage.FlatMap U32 (alloc.sync.Arc parse.artifact.Installed))}
    {slots : Slice U64} {hash : U32} {s remaining : Usize}
    {b : storage.Base (U32 × alloc.sync.Arc parse.artifact.Installed)}
    {slots1 : storage.packed.HashSlots} {q rest : Cursor pureSignature}
    {w : Option (alloc.sync.Arc parse.artifact.Installed) ⊕ Unit}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.storage.Map.get_base_loop.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled
        m key val slots hash s remaining b slots1).eval
      (Twin.Body.Kernel.storage.Map.get_base_loop.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled
        m key val slots hash s remaining b slots1).entry q = ok (w, rest)) :
    storage.Map.get_base_loop U32.Insts.CoreHashHash core.cmp.EqU32
      (core.borrow.Borrow.Blanket U32) PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord
      m key val slots hash s remaining b slots1 = ok w := by
  rw [Twin.Body.Kernel.storage.Map.get_base_loop.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled.eq_body] at h
  refine (Body.mutual_spec (spec := fun (_ : Unit)
      (p : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed) × U32 ×
        alloc.sync.Arc (storage.FlatMap U32 (alloc.sync.Arc parse.artifact.Installed)) ×
        Slice U64 × U32 × Usize × Usize ×
        storage.Base (U32 × alloc.sync.Arc parse.artifact.Installed) × storage.packed.HashSlots)
      q w mid =>
      (∃ used, q = used ++ mid) ∧ (AllReplies (LegalReply pureClosures own) q →
        storage.Map.get_base_loop U32.Insts.CoreHashHash core.cmp.EqU32
          (core.borrow.Borrow.Blanket U32) PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord
          p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2 = ok w))
    _ ?_ () (m, key, val, slots, hash, s, remaining, b, slots1) q w rest h).2 hq
  intro _ p cc hcc q w mid run
  have hpre := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ run
  refine ⟨hpre, fun hq => ?_⟩
  obtain ⟨m, key, v0, slots, hash, s, remaining, b, slots1⟩ := p
  dsimp only at run ⊢
  rw [storage.Map.get_base_loop.eq_1]
  by_cases hr : remaining > 0#usize
  · replace run := (evalWith_dite_pos hr).symm.trans run
    simp only [hr, ↓reduceIte]
    obtain ⟨entry, hentry, run⟩ := bind_lift_ok run
    rw [hentry, bind_ok]
    obtain ⟨s1, mid1, hX, run2⟩ := MBody.evalWith_bind_ok run
    obtain ⟨u1, hu1⟩ := member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ hX
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
    refine bind_ok_of (a := s1) ?_ ?_
    · by_cases he : entry = 0#u64
      · rw [dite_eq_left he] at hX
        simp only [he, ↓reduceIte]
        exact (MBody.evalWith_lift_ok hX).1
      · rw [dite_eq_right he] at hX
        simp only [he, ↓reduceIte]
        obtain ⟨i, hi, hX⟩ := bind_lift_ok hX
        obtain ⟨i1, hi1, hX⟩ := bind_lift_ok hX
        rw [hi, bind_ok, hi1, bind_ok]
        obtain ⟨s2, mid2, hY, hX⟩ := MBody.evalWith_bind_ok hX
        refine bind_ok_of (a := s2) ?_ ?_
        · by_cases hh : i1 = hash
          · rw [dite_eq_left hh] at hY
            simp only [hh, ↓reduceIte]
            obtain ⟨i2, hi2, hY⟩ := bind_lift_ok hY
            obtain ⟨o, ho, hY⟩ := bind_lift_ok hY
            obtain ⟨id, hid, hY⟩ := bind_lift_ok hY
            obtain ⟨fm, hfm, hY⟩ := bind_lift_ok hY
            obtain ⟨i3, hi3, hY⟩ := bind_lift_ok hY
            obtain ⟨kv, _, hidx, hY⟩ := bind_body_ok hY
            rw [hi2, bind_ok, ho, bind_ok, hid, bind_ok, hfm, bind_ok, hi3, bind_ok]
            cases Result.ok_injective hfm
            have hidx' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
                PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord
                (alloc.sync.Arc.deref v0).entries i3 = ok kv :=
              baseIndex_of_panic .PairU32ArcInstalled (fun _ _ => rfl) hq hidx
            rw [hidx', bind_ok]
            obtain ⟨k, v⟩ := kv
            exact (MBody.evalWith_lift_ok hY).1
          · rw [dite_eq_right hh] at hY
            simp only [hh, ↓reduceIte]
            exact (MBody.evalWith_lift_ok hY).1
        · cases s2 <;> exact (MBody.evalWith_lift_ok hX).1
    · cases s1 with
      | inl o => exact (MBody.evalWith_lift_ok run2).1
      | inr t => exact (hcc () t _ _ _ (MBody.evalWith_call_ok run2)).2 hq1
  · replace run := (evalWith_dite_neg hr).symm.trans run
    simp only [hr, ↓reduceIte]
    exact (MBody.evalWith_lift_ok run).1

private theorem mapGet_PairU32ArcInstalled_src {own : Option InputId}
    {m : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)} {key : U32}
    {q rest : Cursor pureSignature} {o : Option (alloc.sync.Arc parse.artifact.Installed)}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.storage.Map.get.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled m key).eval
      (Twin.Body.Kernel.storage.Map.get.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled m key).entry q =
      ok (o, rest)) :
    storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket U32) PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord m key = ok o := by
  rw [Twin.Body.Kernel.storage.Map.get.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled.eq_body] at h
  unfold storage.Map.get
  obtain ⟨lo, hlo, h⟩ := body_bind_lift_ok h
  rw [hlo, bind_ok]
  cases lo with
  | some v => exact (body_lift_ok h).1
  | none =>
    dsimp only at h ⊢
    by_cases hn : core.option.Option.is_none m.flat = true
    · replace h := (body_dite_pos hn).symm.trans h
      simp only [hn, ↓reduceIte]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hn).symm.trans h
      simp only [hn, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨c, hc, h⟩ := body_bind_lift_ok h
      rw [hc, bind_ok]
      by_cases hcc : c = true
      · replace h := (body_dite_pos hcc).symm.trans h
        simp only [hcc, ↓reduceIte]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hcc).symm.trans h
        simp only [hcc, Bool.false_eq_true, ↓reduceIte]
        change (Twin.Body.Kernel.storage.Map.get_base.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled m key).eval
          (Twin.Body.Kernel.storage.Map.get_base.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled m key).entry q = ok (o, rest) at h
        rw [Twin.Body.Kernel.storage.Map.get_base.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled.eq_body] at h
        unfold storage.Map.get_base
        obtain ⟨fo, hfo, h⟩ := body_bind_lift_ok h
        rw [hfo, bind_ok]
        cases fo with
        | none => exact (body_lift_ok h).1
        | some val =>
          dsimp only at h ⊢
          obtain ⟨fm, hfmv, h⟩ := body_bind_lift_ok h
          rw [hfmv, bind_ok]
          cases Result.ok_injective hfmv
          generalize hl : (alloc.sync.Arc.deref val).lookup = lk at h ⊢
          cases lk with
          | MappedHash slots =>
            dsimp only at h ⊢
            obtain ⟨s1, hs1, h⟩ := body_bind_lift_ok h
            obtain ⟨hh, hhh, h⟩ := body_bind_lift_ok h
            obtain ⟨st, hst, h⟩ := body_bind_lift_ok h
            obtain ⟨r, _, hloop, h⟩ := body_bind_ok h
            have hloop' := mapGetBaseLoop_PairU32ArcInstalled_src hq hloop
            rw [hs1, bind_ok, hhh, bind_ok, hst, bind_ok, hloop', bind_ok]
            cases r <;> exact (body_lift_ok h).1
          | MappedDense index =>
            dsimp only at h ⊢
            obtain ⟨sl, hsl, h⟩ := body_bind_lift_ok h
            obtain ⟨d, hd, h⟩ := body_bind_lift_ok h
            rw [hsl, bind_ok, hd, bind_ok]
            cases d with
            | none => exact (body_lift_ok h).1
            | some v1 =>
              dsimp only at h ⊢
              obtain ⟨g, hg, h⟩ := body_bind_lift_ok h
              rw [hg, bind_ok]
              cases g with
              | none => exact (body_lift_ok h).1
              | some v2 =>
                dsimp only at h ⊢
                by_cases hz : v2 = 0#u32
                · replace h := (body_dite_pos hz).symm.trans h
                  simp only [hz, ↓reduceIte]
                  exact (body_lift_ok h).1
                · replace h := (body_dite_neg hz).symm.trans h
                  simp only [hz, ↓reduceIte]
                  obtain ⟨fm1, hfm1, h⟩ := body_bind_lift_ok h
                  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
                  obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
                  obtain ⟨kv, _, hidx, h⟩ := body_bind_ok h
                  rw [bind_ok, hi, bind_ok, hi1, bind_ok]
                  cases Result.ok_injective hfm1
                  have hidx' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
                      PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord
                      (alloc.sync.Arc.deref val).entries i1 = ok kv :=
                    baseIndex_of_panic .PairU32ArcInstalled (fun _ _ => rfl) hq hidx
                  rw [hidx', bind_ok]
                  obtain ⟨k, v⟩ := kv
                  exact (body_lift_ok h).1

/-! ### Family 1: `parse.artifact.ResolvedImports` -/

private theorem installed_import_src {own : Option InputId}
    {s : parse.Input} {entry : parse.artifact.manifest.Import} {tc : Array U8 32#usize}
    {q rest : Cursor pureSignature}
    {r : core.result.Result (alloc.sync.Arc parse.artifact.Installed) (error_ast.Error error.Diagnostic)}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.artifact.installed_import s entry tc).eval
      (Twin.Body.Kernel.parse.artifact.installed_import s entry tc).entry q = .ok (r, rest)) :
    parse.artifact.installed_import s entry tc = .ok r := by
  rw [Twin.Body.Kernel.parse.artifact.installed_import.eq_body] at h
  unfold parse.artifact.installed_import
  obtain ⟨a, _, hg, h⟩ := body_bind_ok h
  rw [mapGet_PairU32ArcInstalled_src hq hg, bind_ok]
  exact (body_lift_ok h).1

/-- A returning legal-reply Twin run of `parse.artifact.ResolvedImports.new_loop` agrees with
the extracted source equation (all `Map.get` calls are on panic-decoded `PairU32ArcInstalled`). -/
theorem parse.artifact.ResolvedImports.new_loop_src
    {entries : Slice parse.artifact.manifest.Import} {input : parse.Input}
    {module : U32} {toolchain : Array U8 32#usize}
    {modules : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed)}
    {direct : alloc.vec.Vec U32} {i : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result parse.artifact.ResolvedImports (error_ast.Error error.Diagnostic)}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.ResolvedImports.new_loop
        entries input module toolchain modules direct i).eval
      (Twin.Body.Kernel.parse.artifact.ResolvedImports.new_loop
        entries input module toolchain modules direct i).entry q = ok (r, rest)) :
    parse.artifact.ResolvedImports.new_loop entries input module toolchain modules direct i = ok r := by
  rw [Twin.Body.Kernel.parse.artifact.ResolvedImports.new_loop.eq_body] at hrun
  refine (Body.mutual_spec (spec := fun _ (a : _ × _ × _ × _ × _ × _ × _) q r rest =>
    (∃ used, q = used ++ rest) ∧
    (AllReplies (LegalReply pureClosures own) q →
      parse.artifact.ResolvedImports.new_loop a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1
        a.2.2.2.2.2.1 a.2.2.2.2.2.2 = .ok r))
    _ ?_ () (entries, input, module, toolchain, modules, direct, i) q r rest hrun).2 hq
  intro _ a calls hcc q r rest run
  refine ⟨member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ run, ?_⟩
  intro hq
  obtain ⟨entries, s, modIdx, tc, mods, dir, i⟩ := a
  rw [parse.artifact.ResolvedImports.new_loop.eq_1]
  dsimp only at run ⊢
  by_cases hlt : i < entries.len
  · replace run := (evalWith_dite_pos hlt).symm.trans run
    simp only [hlt, ↓reduceIte]
    obtain ⟨entry, hentry, run⟩ := bind_lift_ok run
    rw [hentry, bind_ok]
    by_cases hself : entry.module = modIdx
    · replace run := (evalWith_dite_pos hself).symm.trans run
      simp only [hself, ↓reduceIte]
      exact (MBody.evalWith_lift_ok run).1
    · replace run := (evalWith_dite_neg hself).symm.trans run
      simp only [hself, ↓reduceIte]
      obtain ⟨r1, mid, himp, run⟩ := bind_body_ok run
      rw [installed_import_src hq himp, bind_ok]
      obtain ⟨_, hpre⟩ := body_prefix _ _ himp
      have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre ▸ hq)
      cases r1 with
      | Err e => dsimp only; exact (MBody.evalWith_lift_ok run).1
      | Ok art =>
        dsimp only
        obtain ⟨mods1, hmods1, run⟩ := bind_lift_ok run
        obtain ⟨dir1, hdir1, run⟩ := bind_lift_ok run
        obtain ⟨i1, hi1, run⟩ := bind_lift_ok run
        rw [hmods1, bind_ok, hdir1, bind_ok, hi1, bind_ok]
        exact (hcc () _ _ _ _ (MBody.evalWith_call_ok run)).2 hq1
  · replace run := (evalWith_dite_neg hlt).symm.trans run
    simp only [hlt, ↓reduceIte]
    exact (MBody.evalWith_lift_ok run).1

/-- A returning legal-reply Twin run of `parse.artifact.ResolvedImports.new` agrees with
the extracted source equation. -/
theorem parse.artifact.ResolvedImports.new_src
    {input : parse.Input} {module : U32} {toolchain : Array U8 32#usize}
    {entries : Slice parse.artifact.manifest.Import}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result parse.artifact.ResolvedImports (error_ast.Error error.Diagnostic)}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.ResolvedImports.new input module toolchain entries).eval
      (Twin.Body.Kernel.parse.artifact.ResolvedImports.new input module toolchain entries).entry q =
      ok (r, rest)) :
    parse.artifact.ResolvedImports.new input module toolchain entries = ok r := by
  rw [Twin.Body.Kernel.parse.artifact.ResolvedImports.new.eq_body] at hrun
  unfold parse.artifact.ResolvedImports.new
  exact parse.artifact.ResolvedImports.new_loop_src hq hrun

/-! ### Family 2: `parse.artifact.manifest.read_references` -/

/-- A returning legal-reply Twin run of `parse.artifact.manifest.read_references_loop` agrees with
the extracted source equation (`artifact_imports` and `PairU32ArcInstalled` lookups require no
flat-base premises; only `views.native_indices` can read a flat `PairArcStrU32` base). -/
theorem parse.artifact.manifest.read_references_loop_src
    {reader : parse.artifact.wire.Reader} {input : parse.Input}
    {i : U32} {a : Array U8 32#usize} {count : Usize}
    {references : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed)}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {i1 : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : _root_.Sum
      ((core.result.Result (alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed))
        (error_ast.Error error.Diagnostic)) × parse.artifact.wire.Reader)
      ((alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed)) × parse.artifact.wire.Reader)}
    (hni : ∀ fm, input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.manifest.read_references_loop
        reader input i a count references seen i1).eval
      (Twin.Body.Kernel.parse.artifact.manifest.read_references_loop
        reader input i a count references seen i1).entry q = ok (r, rest)) :
    parse.artifact.manifest.read_references_loop reader input i a count references seen i1 = ok r := by
  rw [Twin.Body.Kernel.parse.artifact.manifest.read_references_loop.eq_body] at hrun
  refine (Body.mutual_spec (spec := fun _ (args : _ × _ × _ × _ × _ × _ × _ × _) q result rest =>
    (∃ used, q = used ++ rest) ∧
    (args.2.1 = input → AllReplies (LegalReply pureClosures own) q →
      parse.artifact.manifest.read_references_loop args.1 args.2.1 args.2.2.1 args.2.2.2.1
        args.2.2.2.2.1 args.2.2.2.2.2.1 args.2.2.2.2.2.2.1 args.2.2.2.2.2.2.2 = .ok result)) _
    ?_ () (reader, input, i, a, count, references, seen, i1) q r rest hrun).2 rfl hq
  intro _ args calls ih start result stop run
  refine ⟨member_prefix (fun c x q value rest call => (ih c x q value rest call).1) _ _ run, ?_⟩
  intro inputEq legal
  obtain ⟨reader, s, modIdx, tc, count, refs, seen, idx⟩ := args
  dsimp only at inputEq
  subst s
  rw [parse.artifact.manifest.read_references_loop.eq_1]
  dsimp only at run ⊢
  by_cases more : idx < count
  · replace run := (evalWith_dite_pos more).symm.trans run
    simp only [more, ↓reduceIte]
    obtain ⟨⟨decoded, afterText⟩, text, run⟩ := bind_lift_ok run
    rw [text, bind_ok]
    obtain ⟨step, mid, stepRun, tailRun⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, cursorEq⟩ := member_prefix (fun c x q value rest call => (ih c x q value rest call).1) _ _ stepRun
    have legalTail := allReplies_suffix (cursorEq ▸ legal)
    refine bind_ok_step (a := step)
      (P := fun found => ∀ next, found = .inr next → next.2.1 = input) ?_ ?_
    · cases decoded with
      | Err _ =>
        have stepAt := (MBody.evalWith_lift_ok stepRun).1
        exact ⟨stepAt, fun b hb => by
          cases Result.ok_injective (stepAt.trans (congrArg Result.ok hb))⟩
      | Ok spelling =>
        obtain ⟨⟨hashValue, afterHash⟩, hash, stepRun⟩ := bind_lift_ok stepRun
        obtain ⟨read, _, readRun, finish⟩ := MBody.evalWith_bind_ok stepRun
        have readEq : read = step := by
          cases read <;> exact Result.ok_injective (MBody.evalWith_lift_ok finish).1
        dsimp only
        refine bind_ok_path (b := step) (P := fun _ => True)
          (Q := fun found => ∀ next, found = .inr next → next.2.1 = input)
          ⟨hash, trivial⟩ (fun _ => ?_)
        refine bind_ok_path (a := read) (b := step)
          (P := fun found => ∀ next, found = .inr next → next.2.1 = input)
          (Q := fun found => ∀ next, found = .inr next → next.2.1 = input) ?_ ?_
        · cases hashValue with
          | Err _ =>
            have readAt := (MBody.evalWith_lift_ok readRun).1
            exact ⟨readAt, fun b hb => by
              cases Result.ok_injective (readAt.trans (congrArg Result.ok hb))⟩
          | Ok expected =>
            dsimp only
            obtain ⟨index, cursor, nativeRun, readRun⟩ := bind_body_ok readRun
            have nativeAt := parse.views.Input.native_module_index_encode_src hni legal nativeRun
            obtain ⟨registered, converted, readRun⟩ := bind_lift_ok readRun
            obtain ⟨_, cut⟩ := body_prefix _ _ nativeRun
            have legalVisible := allReplies_suffix (cut ▸ legal)
            refine bind_ok_path (b := read) (P := fun _ => True)
              (Q := fun found => ∀ next, found = .inr next → next.2.1 = input)
              ⟨nativeAt, trivial⟩ (fun _ => ?_)
            refine bind_ok_path (b := read) (P := fun _ => True)
              (Q := fun found => ∀ next, found = .inr next → next.2.1 = input)
              ⟨converted, trivial⟩ (fun _ => ?_)
            cases registered with
            | Err _ =>
              have readAt := (MBody.evalWith_lift_ok readRun).1
              refine ⟨readAt, fun b hb => ?_⟩
              obtain ⟨_, _, impossible⟩ := bind_eq_ok (readAt.trans (congrArg Result.ok hb))
              cases Result.ok_injective impossible
            | Ok key =>
              dsimp only
              obtain ⟨inClosure, cursor', importsRun, readRun⟩ := bind_body_ok readRun
              have visibleAt := parse.views.Input.artifact_imports_src legalVisible importsRun
              obtain ⟨_, cut'⟩ := body_prefix _ _ importsRun
              have legalMap := allReplies_suffix (cut' ▸ legalVisible)
              refine bind_ok_path (b := read) (P := fun _ => True)
                (Q := fun found => ∀ next, found = .inr next → next.2.1 = input)
                ⟨visibleAt, trivial⟩ (fun _ => ?_)
              by_cases included : inClosure = true
              · replace readRun := (evalWith_dite_pos included).symm.trans readRun
                simp only [included, ↓reduceIte]
                obtain ⟨⟨changed, seen'⟩, inserted, readRun⟩ := bind_lift_ok readRun
                refine bind_ok_path (b := read) (P := fun _ => True)
                  (Q := fun found => ∀ next, found = .inr next → next.2.1 = input)
                  ⟨inserted, trivial⟩ (fun _ => ?_)
                by_cases unique : changed = true
                · replace readRun := (evalWith_dite_pos unique).symm.trans readRun
                  simp only [unique]
                  obtain ⟨entry, _, mapRun, readRun⟩ := bind_body_ok readRun
                  have entryAt := mapGet_PairU32ArcInstalled_src legalMap mapRun
                  refine bind_ok_path (b := read) (P := fun _ => True)
                    (Q := fun found => ∀ next, found = .inr next → next.2.1 = input)
                    ⟨entryAt, trivial⟩
                    (fun _ => ⟨(MBody.evalWith_lift_ok readRun).1, ?_⟩)
                  intro b hb
                  have last := (MBody.evalWith_lift_ok readRun).1
                  obtain ⟨returned, _, result⟩ := bind_eq_ok (last.trans (congrArg Result.ok hb))
                  cases returned with
                  | Err _ =>
                    obtain ⟨_, _, impossible⟩ := bind_eq_ok result
                    cases Result.ok_injective impossible
                  | Ok art =>
                    obtain ⟨_, _, result⟩ := bind_eq_ok result
                    obtain ⟨_, _, result⟩ := bind_eq_ok result
                    obtain ⟨pairing, checked, result⟩ := bind_eq_ok result
                    cases pairing with
                    | inl rd =>
                      obtain ⟨_, _, result⟩ := bind_eq_ok result
                      cases Result.ok_injective result
                    | inr paired =>
                      have same := Sum.inr.inj (Result.ok_injective result)
                      subst b
                      split at checked
                      · cases Result.ok_injective checked
                      · obtain ⟨_, _, checked⟩ := bind_eq_ok checked
                        obtain ⟨_, _, checked⟩ := bind_eq_ok checked
                        obtain ⟨_, _, checked⟩ := bind_eq_ok checked
                        split at checked
                        · cases Result.ok_injective checked
                        · obtain ⟨_, _, checked⟩ := bind_eq_ok checked
                          obtain ⟨_, _, checked⟩ := bind_eq_ok checked
                          obtain ⟨_, _, checked⟩ := bind_eq_ok checked
                          cases Result.ok_injective checked
                          rfl
                · replace readRun := (evalWith_dite_neg unique).symm.trans readRun
                  simp only [unique]
                  have last := (MBody.evalWith_lift_ok readRun).1
                  refine ⟨last, fun b hb => ?_⟩
                  obtain ⟨_, _, impossible⟩ := bind_eq_ok (last.trans (congrArg Result.ok hb))
                  cases Result.ok_injective impossible
              · replace readRun := (evalWith_dite_neg included).symm.trans readRun
                simp only [included]
                have last := (MBody.evalWith_lift_ok readRun).1
                refine ⟨last, fun b hb => ?_⟩
                obtain ⟨_, _, impossible⟩ := bind_eq_ok (last.trans (congrArg Result.ok hb))
                cases Result.ok_injective impossible
        · intro preserved
          exact ⟨(MBody.evalWith_lift_ok finish).1, fun b hb => preserved b (readEq.trans hb)⟩
    · intro kept
      cases hs : step with
      | inl _ => exact (MBody.evalWith_lift_ok (hs ▸ tailRun)).1
      | inr b => exact (ih () _ _ _ _ (MBody.evalWith_call_ok (hs ▸ tailRun))).2 (kept b hs) legalTail
  · replace run := (evalWith_dite_neg more).symm.trans run
    simp only [more, ↓reduceIte]
    exact (MBody.evalWith_lift_ok run).1

/-- A returning legal-reply Twin run of `parse.artifact.manifest.read_references` agrees with
the extracted source equation. -/
theorem parse.artifact.manifest.read_references_src
    {reader : parse.artifact.wire.Reader} {input : parse.Input}
    {module : parse.artifact.Module}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : (core.result.Result (alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed))
      (error_ast.Error error.Diagnostic)) × parse.artifact.wire.Reader}
    (hni : ∀ fm, input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.manifest.read_references reader input module).eval
      (Twin.Body.Kernel.parse.artifact.manifest.read_references reader input module).entry q =
      ok (r, rest)) :
    parse.artifact.manifest.read_references reader input module = ok r := by
  rw [Twin.Body.Kernel.parse.artifact.manifest.read_references.eq_body] at hrun
  unfold parse.artifact.manifest.read_references
  obtain ⟨⟨countRes, reader1⟩, hcount, hrun⟩ := body_bind_lift_ok hrun
  refine bind_ok_of hcount ?_
  cases countRes with
  | Err _ => exact (body_lift_ok hrun).1
  | Ok count =>
    obtain ⟨seen, hseen, hrun⟩ := body_bind_lift_ok hrun
    refine bind_ok_of hseen ?_
    obtain ⟨step, _, loopRun, hrun⟩ := body_bind_ok hrun
    exact bind_ok_of (parse.artifact.manifest.read_references_loop_src hni hq loopRun)
      (body_lift_ok hrun).1

/-! ### Family 3: `parse.artifact.decls` inductive-link validation -/

/-- A returning legal-reply Twin run of `parse.artifact.decls.resolve_member` agrees with
the extracted source equation. -/
theorem parse.artifact.decls.resolve_member_src
    {input : parse.Input}
    {loc : std.collections.hash.map.HashMap U32 parse.artifact.decls.InductiveMember
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    {nm : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : parse.artifact.decls.InductiveMember}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosures : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (hnames : ArenaWF input.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.resolve_member input loc nm).eval
      (Twin.Body.Kernel.parse.artifact.decls.resolve_member input loc nm).entry q = ok (r, rest)) :
    parse.artifact.decls.resolve_member input loc nm = ok r := by
  rw [Twin.Body.Kernel.parse.artifact.decls.resolve_member.eq_body] at hrun
  unfold parse.artifact.decls.resolve_member
  obtain ⟨o, ho, hrun⟩ := body_bind_lift_ok hrun
  rw [ho, bind_ok]
  obtain ⟨o1, ho1, hrun⟩ := body_bind_lift_ok hrun
  rw [ho1, bind_ok]
  cases o1 with
  | some _ => exact (body_lift_ok hrun).1
  | none =>
    obtain ⟨dep, _, depRun, hrun⟩ := body_bind_ok hrun
    rw [parse.views.Input.get_dependency_src hdecls hclosures hnames hq depRun, bind_ok]
    exact (body_lift_ok hrun).1

/-- A returning legal-reply Twin run of `parse.artifact.decls.validate_rules_loop` agrees with
the extracted source equation. -/
theorem parse.artifact.decls.validate_rules_loop_src
    {loc : std.collections.hash.map.HashMap U32 parse.artifact.decls.InductiveMember
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    {rules : Slice env.Rule} {input : parse.Input} {induct : U32} {i : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : _root_.Sum (error_ast.Error error.Diagnostic) Unit}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosures : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (hnames : ArenaWF input.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.validate_rules_loop loc rules input induct i).eval
      (Twin.Body.Kernel.parse.artifact.decls.validate_rules_loop loc rules input induct i).entry q =
      ok (r, rest)) :
    parse.artifact.decls.validate_rules_loop loc rules input induct i = ok r := by
  rw [Twin.Body.Kernel.parse.artifact.decls.validate_rules_loop.eq_body] at hrun
  refine (Body.mutual_spec (spec := fun _ (args : _ × _ × _ × _ × _) q result rest =>
    (∃ used, q = used ++ rest) ∧
    (args.2.2.1 = input → AllReplies (LegalReply pureClosures own) q →
      parse.artifact.decls.validate_rules_loop args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2 =
        .ok result)) _
    ?_ () (loc, rules, input, induct, i) q r rest hrun).2 rfl hq
  intro _ args calls ih start result stop run
  refine ⟨member_prefix (fun c x q value rest call => (ih c x q value rest call).1) _ _ run, ?_⟩
  intro inputEq legal
  obtain ⟨loc, rules, s, induct, idx⟩ := args
  dsimp only at inputEq
  subst s
  rw [parse.artifact.decls.validate_rules_loop.eq_1]
  dsimp only at run ⊢
  by_cases hlt : idx < rules.len
  · replace run := (evalWith_dite_pos hlt).symm.trans run
    simp only [hlt, ↓reduceIte]
    obtain ⟨rule, hrule, run⟩ := bind_lift_ok run
    rw [hrule, bind_ok]
    obtain ⟨im, mid, imRun, run⟩ := bind_body_ok run
    rw [parse.artifact.decls.resolve_member_src hdecls hclosures hnames legal imRun, bind_ok]
    obtain ⟨_, hpre⟩ := body_prefix _ _ imRun
    have legalMid := allReplies_suffix (hpre ▸ legal)
    obtain ⟨b, hb, run⟩ := bind_lift_ok run
    rw [hb, bind_ok]
    by_cases hok : b = true
    · replace run := (evalWith_dite_pos hok).symm.trans run
      simp only [hok, ↓reduceIte]
      obtain ⟨idx1, hidx1, run⟩ := bind_lift_ok run
      rw [hidx1, bind_ok]
      exact (ih () _ _ _ _ (MBody.evalWith_call_ok run)).2 rfl legalMid
    · replace run := (evalWith_dite_neg hok).symm.trans run
      simp only [hok]
      exact (MBody.evalWith_lift_ok run).1
  · replace run := (evalWith_dite_neg hlt).symm.trans run
    simp only [hlt, ↓reduceIte]
    exact (MBody.evalWith_lift_ok run).1

/-- A returning legal-reply Twin run of `parse.artifact.decls.validate_rules` agrees with
the extracted source equation. -/
theorem parse.artifact.decls.validate_rules_src
    {input : parse.Input}
    {loc : std.collections.hash.map.HashMap U32 parse.artifact.decls.InductiveMember
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    {induct : U32} {rules : Slice env.Rule}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosures : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (hnames : ArenaWF input.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.validate_rules input loc induct rules).eval
      (Twin.Body.Kernel.parse.artifact.decls.validate_rules input loc induct rules).entry q =
      ok (r, rest)) :
    parse.artifact.decls.validate_rules input loc induct rules = ok r := by
  rw [Twin.Body.Kernel.parse.artifact.decls.validate_rules.eq_body] at hrun
  unfold parse.artifact.decls.validate_rules
  obtain ⟨im, mid, imRun, hrun⟩ := body_bind_ok hrun
  rw [parse.artifact.decls.resolve_member_src hdecls hclosures hnames hq imRun, bind_ok]
  obtain ⟨_, hpre⟩ := body_prefix _ _ imRun
  have hqMid := allReplies_suffix (hpre ▸ hq)
  obtain ⟨b, hb, hrun⟩ := body_bind_lift_ok hrun
  rw [hb, bind_ok]
  by_cases hok : b = true
  · replace hrun := (body_dite_pos hok).symm.trans hrun
    simp only [hok, ↓reduceIte]
    obtain ⟨s, _, loopRun, hrun⟩ := body_bind_ok hrun
    rw [parse.artifact.decls.validate_rules_loop_src hdecls hclosures hnames hqMid loopRun, bind_ok]
    exact (body_lift_ok hrun).1
  · replace hrun := (body_dite_neg hok).symm.trans hrun
    simp only [hok]
    exact (body_lift_ok hrun).1

/-- A returning legal-reply Twin run of `parse.artifact.decls.validate_inductive_links_loop1`
agrees with the extracted source equation. -/
theorem parse.artifact.decls.validate_inductive_links_loop1_src
    {declarations : Slice env.Decl} {input : parse.Input}
    {loc : std.collections.hash.map.HashMap U32 parse.artifact.decls.InductiveMember
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    {listed_constructors : std.collections.hash.set.HashSet U32
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    {former_count i : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosures : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (hnames : ArenaWF input.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.validate_inductive_links_loop1
        declarations input loc listed_constructors former_count i).eval
      (Twin.Body.Kernel.parse.artifact.decls.validate_inductive_links_loop1
        declarations input loc listed_constructors former_count i).entry q = ok (r, rest)) :
    parse.artifact.decls.validate_inductive_links_loop1
      declarations input loc listed_constructors former_count i = ok r := by
  rw [Twin.Body.Kernel.parse.artifact.decls.validate_inductive_links_loop1.eq_body] at hrun
  refine (Body.mutual_spec (spec := fun _ (args : _ × _ × _ × _ × _ × _) q result rest =>
    (∃ used, q = used ++ rest) ∧
    (args.2.1 = input → AllReplies (LegalReply pureClosures own) q →
      parse.artifact.decls.validate_inductive_links_loop1 args.1 args.2.1 args.2.2.1 args.2.2.2.1
        args.2.2.2.2.1 args.2.2.2.2.2 = .ok result)) _
    ?_ () (declarations, input, loc, listed_constructors, former_count, i) q r rest hrun).2 rfl hq
  intro _ args calls ih start result stop run
  have prefixOf := fun c x q value rest call => (ih c x q value rest call).1
  refine ⟨member_prefix prefixOf _ _ run, ?_⟩
  intro inputEq legal
  obtain ⟨decls, s, loc, listed, fcount, idx⟩ := args
  dsimp only at inputEq
  subst s
  rw [parse.artifact.decls.validate_inductive_links_loop1.eq_1]
  dsimp only at run ⊢
  by_cases hlt : idx < decls.len
  · replace run := (evalWith_dite_pos hlt).symm.trans run
    simp only [hlt, ↓reduceIte]
    obtain ⟨decl, hdecl, run⟩ := bind_lift_ok run
    rw [hdecl, bind_ok]
    obtain ⟨step, mid, stepRun, tailRun⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, hpre⟩ := member_prefix prefixOf _ _ stepRun
    have legalMid := allReplies_suffix (hpre ▸ legal)
    refine bind_ok_of (a := step) ?_ ?_
    · cases hk : decl.kind with
      | Recursor _ _ _ _ rules _ induct =>
        rw [hk] at stepRun
        obtain ⟨res, _, valRun, stepRun⟩ := bind_body_ok stepRun
        exact bind_ok_of
          (parse.artifact.decls.validate_rules_src hdecls hclosures hnames legal valRun)
          (MBody.evalWith_lift_ok stepRun).1
      | _ =>
        rw [hk] at stepRun
        exact (MBody.evalWith_lift_ok stepRun).1
    · cases step with
      | inr res => exact (MBody.evalWith_lift_ok tailRun).1
      | inl _ =>
        obtain ⟨idx1, hidx1, tailRun⟩ := bind_lift_ok tailRun
        rw [hidx1, bind_ok]
        exact (ih () _ _ _ _ (MBody.evalWith_call_ok tailRun)).2 rfl legalMid
  · replace run := (evalWith_dite_neg hlt).symm.trans run
    simp only [hlt, ↓reduceIte]
    exact (MBody.evalWith_lift_ok run).1

/-- A returning legal-reply Twin run of `parse.artifact.decls.validate_inductive_links` agrees with
the extracted source equation. -/
theorem parse.artifact.decls.validate_inductive_links_src
    {input : parse.Input} {declarations : Slice env.Decl}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosures : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (hnames : ArenaWF input.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.validate_inductive_links input declarations).eval
      (Twin.Body.Kernel.parse.artifact.decls.validate_inductive_links input declarations).entry q =
      ok (r, rest)) :
    parse.artifact.decls.validate_inductive_links input declarations = ok r := by
  rw [Twin.Body.Kernel.parse.artifact.decls.validate_inductive_links.eq_body] at hrun
  unfold parse.artifact.decls.validate_inductive_links
  obtain ⟨loc, hloc, hrun⟩ := body_bind_lift_ok hrun
  rw [hloc, bind_ok]
  obtain ⟨listed, hlisted, hrun⟩ := body_bind_lift_ok hrun
  rw [hlisted, bind_ok]
  obtain ⟨⟨loc1, listed1, fcount⟩, hloop0, hrun⟩ := body_bind_lift_ok hrun
  rw [hloop0, bind_ok]
  exact parse.artifact.decls.validate_inductive_links_loop1_src hdecls hclosures hnames hq hrun

/-! ### Family 6: `parse.artifact.arena.read_tables` -/

private theorem source_right_step {α β γ : Type} {x : Result (α ⊕ β)}
    {f : α ⊕ β → Result γ} {step : α ⊕ β} {out : γ} {keeps : β → Prop} {prop : Prop}
    (read : x = .ok step ∧ ∀ b, step = .inr b → keeps b)
    (tail : (∀ b, step = .inr b → keeps b) → f step = .ok out ∧ prop) :
    Aeneas.Std.bind x f = .ok out ∧ prop :=
  let finish := tail read.2
  ⟨bind_ok_of read.1 finish.1, finish.2⟩

private theorem source_left_step {α β γ : Type} {x : Result (α ⊕ β)}
    {f : α ⊕ β → Result γ} {step : α ⊕ β} {out : γ} {keeps : α → Prop} {prop : Prop}
    (read : x = .ok step ∧ ∀ a, step = .inl a → keeps a)
    (tail : (∀ a, step = .inl a → keeps a) → f step = .ok out ∧ prop) :
    Aeneas.Std.bind x f = .ok out ∧ prop :=
  let finish := tail read.2
  ⟨bind_ok_of read.1 finish.1, finish.2⟩

/-- A returning legal-reply Twin run of `parse.artifact.arena.read_tables_loop0_loop0` agrees with
the extracted source equation. -/
theorem parse.artifact.arena.read_tables_loop0_loop0_src
    {imported : Slice parse.artifact.InstalledRows} {input : parse.Input}
    {reader : parse.artifact.wire.Reader} {rows : parse.artifact.arena.Rows}
    {count i count1 : Usize} {s : Slice U8}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : _root_.Sum
      ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
        parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows)
      (parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows)}
    (hlevels : ArenaWF input.t.u.levels)
    (hlevelIntern : ∀ fm, (alloc.sync.Arc.deref input.t.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.arena.read_tables_loop0_loop0
        imported input reader rows count i count1 s).eval
      (Twin.Body.Kernel.parse.artifact.arena.read_tables_loop0_loop0
        imported input reader rows count i count1 s).entry q = ok (r, rest)) :
    parse.artifact.arena.read_tables_loop0_loop0 imported input reader rows count i count1 s = ok r := by
  let Inv := fun (u : term.Universes) =>
    ArenaWF u.levels ∧ ∀ fm, (alloc.sync.Arc.deref u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  rw [Twin.Body.Kernel.parse.artifact.arena.read_tables_loop0_loop0.eq_body] at hrun
  refine (Body.mutual_spec (spec := fun _ (args : _ × _ × _ × _ × _ × _ × _ × _) q result rest =>
    (∃ used, q = used ++ rest) ∧
    (Inv args.2.1.t.u → AllReplies (LegalReply pureClosures own) q →
      parse.artifact.arena.read_tables_loop0_loop0 args.1 args.2.1 args.2.2.1 args.2.2.2.1
        args.2.2.2.2.1 args.2.2.2.2.2.1 args.2.2.2.2.2.2.1 args.2.2.2.2.2.2.2 = .ok result)) _
    ?_ () (imported, input, reader, rows, count, i, count1, s) q r rest hrun).2
    ⟨hlevels, hlevelIntern⟩ hq
  intro _ args calls ih start result stop run
  have prefixOf := fun c x q value rest call => (ih c x q value rest call).1
  refine ⟨member_prefix prefixOf _ _ run, ?_⟩
  intro hinv legal
  obtain ⟨imported, inp, reader, rows, count, idx, count1, wire⟩ := args
  rw [parse.artifact.arena.read_tables_loop0_loop0.eq_1]
  dsimp only at run ⊢
  by_cases more : idx < count1
  · replace run := (evalWith_dite_pos more).symm.trans run
    simp only [more, ↓reduceIte]
    obtain ⟨⟨read, afterTag⟩, tag, run⟩ := bind_lift_ok run
    refine bind_ok_of tag ?_
    obtain ⟨step, mid, stepRun, tailRun⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, split⟩ := member_prefix prefixOf _ _ stepRun
    have legalTail := allReplies_suffix (split ▸ legal)
    refine bind_ok_step (a := step)
      (P := fun found => ∀ next, found = .inr next → Inv next.1.t.u) ?_ ?_
    · cases read with
      | Err _ =>
        have stepAt := (MBody.evalWith_lift_ok stepRun).1
        exact ⟨stepAt, fun b hb => by
          cases Result.ok_injective (stepAt.trans (congrArg Result.ok hb))⟩
      | Ok code =>
        obtain ⟨parsed, raw, stepRun⟩ := bind_lift_ok stepRun
        refine bind_ok_path (b := step) (P := fun _ => True)
          (Q := fun found => ∀ next, found = .inr next → Inv next.1.t.u) ⟨raw, trivial⟩ (fun _ => ?_)
        obtain ⟨decoded, _, decodedRun, finishing⟩ := MBody.evalWith_bind_ok stepRun
        have stepAt := (MBody.evalWith_lift_ok finishing).1
        refine source_right_step (step := decoded)
          (keeps := fun inner => ∀ next, inner = .inl next → Inv next.1.t.u) ?_ ?_
        · cases parsed with
          | inr failed =>
            have decodedAt := (MBody.evalWith_lift_ok decodedRun).1
            exact ⟨decodedAt, fun inner eq => by
              cases Result.ok_injective (decodedAt.trans (congrArg Result.ok eq))⟩
          | inl nodeTuple =>
            obtain ⟨afterNode, node, poly⟩ := nodeTuple
            obtain ⟨⟨interned, levels', hints'⟩, _, internRun, tailNode⟩ := bind_body_ok decodedRun
            have internEq := verified_level_store.intern_src hinv.1 hinv.2 legal internRun
            have wf' := verified_level_store.intern_wf hinv.1 hinv.2 internEq
            have tailAt := (MBody.evalWith_lift_ok tailNode).1
            refine ⟨bind_ok_of internEq tailAt, fun inner eq next innerEq => ?_⟩
            subst inner
            obtain ⟨optRes, _, optTail⟩ := bind_eq_ok (tailAt.trans (congrArg Result.ok eq))
            cases optRes with
            | Err _ =>
              obtain ⟨_, _, impossible⟩ := bind_eq_ok optTail
              cases Result.ok_injective impossible
            | Ok _ =>
              obtain ⟨_, _, optTail⟩ := bind_eq_ok optTail
              obtain ⟨_, _, optTail⟩ := bind_eq_ok optTail
              obtain ⟨_, _, optTail⟩ := bind_eq_ok optTail
              cases Sum.inl.inj (Sum.inr.inj (Result.ok_injective optTail))
              exact wf'
        · intro preserve
          refine ⟨stepAt, fun next nextEq => ?_⟩
          have stepEq := stepAt.trans (congrArg Result.ok nextEq)
          cases hd : decoded with
          | inl _ =>
            simp only [hd] at stepEq
            cases Result.ok_injective stepEq
          | inr inner =>
            simp only [hd] at stepEq
            cases hi : inner with
            | inr _ =>
              simp only [hi] at stepEq
              cases Result.ok_injective stepEq
            | inl carried =>
              simp only [hi] at stepEq
              cases Sum.inr.inj (Result.ok_injective stepEq)
              exact preserve _ hd _ hi
    · intro kept
      cases hs : step with
      | inl _ => exact (MBody.evalWith_lift_ok (hs ▸ tailRun)).1
      | inr args' =>
        exact (ih () _ _ _ _ (MBody.evalWith_call_ok (hs ▸ tailRun))).2 (kept _ hs) legalTail
  · replace run := (evalWith_dite_neg more).symm.trans run
    simp only [more, ↓reduceIte]
    exact (MBody.evalWith_lift_ok run).1

/-- A returning legal-reply Twin run of `parse.artifact.arena.read_tables_loop0` agrees with
the extracted source equation. -/
theorem parse.artifact.arena.read_tables_loop0_src
    {imported : Slice parse.artifact.InstalledRows} {input : parse.Input}
    {reader : parse.artifact.wire.Reader} {rows : parse.artifact.arena.Rows}
    {count i : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : _root_.Sum
      ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
        parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows)
      (parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows)}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hintern : ∀ fm, input.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnameMap : ∀ fm, input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hlevels : ArenaWF input.t.u.levels)
    (hlevelIntern : ∀ fm, (alloc.sync.Arc.deref input.t.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.arena.read_tables_loop0
        imported input reader rows count i).eval
      (Twin.Body.Kernel.parse.artifact.arena.read_tables_loop0
        imported input reader rows count i).entry q = ok (r, rest)) :
    parse.artifact.arena.read_tables_loop0 imported input reader rows count i = ok r := by
  let NamesInv := fun (e : env.Environment) =>
    FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e.names.base ∧
    FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord e.name_keys.base ∧
    (∀ fm, e.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
    (∀ fm, e.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
  let LevelsInv := fun (u : term.Universes) =>
    ArenaWF u.levels ∧ ∀ fm, (alloc.sync.Arc.deref u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  let Inv := fun (s : parse.Input) => NamesInv s.env ∧ LevelsInv s.t.u
  rw [Twin.Body.Kernel.parse.artifact.arena.read_tables_loop0.eq_body] at hrun
  refine (Body.mutual_spec (spec := fun _ (args : _ × _ × _ × _ × _ × _) q result rest =>
    (∃ used, q = used ++ rest) ∧
    (Inv args.2.1 → AllReplies (LegalReply pureClosures own) q →
      parse.artifact.arena.read_tables_loop0 args.1 args.2.1 args.2.2.1 args.2.2.2.1
        args.2.2.2.2.1 args.2.2.2.2.2 = .ok result)) _
    ?_ () (imported, input, reader, rows, count, i) q r rest hrun).2
    ⟨⟨hnames, hkeys, hintern, hnameMap⟩, ⟨hlevels, hlevelIntern⟩⟩ hq
  intro _ args calls ih start result stop run
  have prefixOf := fun c x q value rest call => (ih c x q value rest call).1
  refine ⟨member_prefix prefixOf _ _ run, ?_⟩
  intro hinv legal
  obtain ⟨imported, s, reader, rows, count, idx⟩ := args
  rw [parse.artifact.arena.read_tables_loop0.eq_1]
  dsimp only at run ⊢
  by_cases more : idx < count
  · replace run := (evalWith_dite_pos more).symm.trans run
    simp only [more, ↓reduceIte]
    obtain ⟨⟨read, afterTag⟩, tag, run⟩ := bind_lift_ok run
    refine bind_ok_of tag ?_
    obtain ⟨step, mid, stepRun, tailRun⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, split⟩ := member_prefix prefixOf _ _ stepRun
    have legalTail := allReplies_suffix (split ▸ legal)
    refine bind_ok_step (a := step)
      (P := fun found => ∀ next, found = .inr next → Inv next.1) ?_ ?_
    · cases read with
      | Err _ =>
        have stepAt := (MBody.evalWith_lift_ok stepRun).1
        exact ⟨stepAt, fun b hb => by
          cases Result.ok_injective (stepAt.trans (congrArg Result.ok hb))⟩
      | Ok code =>
        obtain ⟨candidate, _, candidateRun, pushRun⟩ := MBody.evalWith_bind_ok stepRun
        have pushed := (MBody.evalWith_lift_ok pushRun).1
        refine source_left_step (step := candidate)
          (keeps := fun next => Inv next.1) ?_ ?_
        · by_cases zero : code.bv = 0#8
          · have codeEq : code = 0#u8 := uscalar_eq_of_bv zero
            subst code
            have focused := (evalWith_dite_pos rfl).symm.trans candidateRun
            have atCandidate := (MBody.evalWith_lift_ok focused).1
            refine ⟨?_, fun a same => ?_⟩
            · split <;> first | exact atCandidate | contradiction
            · cases Sum.inl.inj (Result.ok_injective (atCandidate.trans (congrArg Result.ok same)))
              exact hinv
          · replace candidateRun := (evalWith_dite_neg zero).symm.trans candidateRun
            by_cases one : code.bv = 1#8
            · have codeEq : code = 1#u8 := uscalar_eq_of_bv one
              subst code
              have focused := (evalWith_dite_pos rfl).symm.trans candidateRun
              obtain ⟨⟨row, tail⟩, rowAt, focused⟩ := bind_lift_ok focused
              split <;> try contradiction
              have rowAt' : afterTag.row = .ok (row, tail) := rowAt
              rw [rowAt', bind_ok]
              simp only [Aeneas.Std.uncurry_apply_pair]
              obtain ⟨resolved, _, resolvedRun, closedRun⟩ := MBody.evalWith_bind_ok focused
              have closed := (MBody.evalWith_lift_ok closedRun).1
              refine bind_ok_path (a := resolved) (b := candidate)
                (P := fun val => ∀ named, val = .inr (.inr named) → Inv named.1)
                (Q := fun val => ∀ named, val = .inl named → Inv named.1) ?_ ?_
              · cases row with
                | Err _ =>
                  have rAt := (MBody.evalWith_lift_ok resolvedRun).1
                  exact ⟨rAt, fun _ h => by cases Result.ok_injective (rAt.trans (congrArg Result.ok h))⟩
                | Ok rawRow =>
                  obtain ⟨resRow, hresRow, resolvedRun⟩ := bind_lift_ok resolvedRun
                  refine bind_ok_path (a := resRow) (b := resolved) (P := fun _ => True)
                    (Q := fun val => ∀ named, val = .inr (.inr named) → Inv named.1)
                    ⟨hresRow, trivial⟩ (fun _ => ?_)
                  cases resRow with
                  | Err _ =>
                    have rAt := (MBody.evalWith_lift_ok resolvedRun).1
                    exact ⟨rAt, fun _ h => by cases Result.ok_injective (rAt.trans (congrArg Result.ok h))⟩
                  | Ok parent =>
                    obtain ⟨nmArena, hnmArena, resolvedRun⟩ := bind_lift_ok resolvedRun
                    obtain ⟨nmLen, hnmLen, resolvedRun⟩ := bind_lift_ok resolvedRun
                    obtain ⟨idx32, hidx32, resolvedRun⟩ := bind_lift_ok resolvedRun
                    refine bind_ok_path (a := nmArena) (b := resolved) (P := fun _ => True)
                      (Q := fun val => ∀ named, val = .inr (.inr named) → Inv named.1)
                      ⟨hnmArena, trivial⟩ (fun _ => ?_)
                    refine bind_ok_path (a := nmLen) (b := resolved) (P := fun _ => True)
                      (Q := fun val => ∀ named, val = .inr (.inr named) → Inv named.1)
                      ⟨hnmLen, trivial⟩ (fun _ => ?_)
                    refine bind_ok_path (a := idx32) (b := resolved) (P := fun _ => True)
                      (Q := fun val => ∀ named, val = .inr (.inr named) → Inv named.1)
                      ⟨hidx32, trivial⟩ (fun _ => ?_)
                    cases idx32 with
                    | Err _ =>
                      have rAt := (MBody.evalWith_lift_ok resolvedRun).1
                      exact ⟨rAt, fun _ h => by cases Result.ok_injective (rAt.trans (congrArg Result.ok h))⟩
                    | Ok _ =>
                      obtain ⟨interned, _, internRun, finishRun⟩ := MBody.evalWith_bind_ok resolvedRun
                      have finished := (MBody.evalWith_lift_ok finishRun).1
                      refine bind_ok_path (a := interned) (b := resolved)
                        (P := fun val => ∀ named, val = .inl named → NamesInv named.1)
                        (Q := fun val => ∀ named, val = .inr (.inr named) → Inv named.1) ?_ ?_
                      · replace internRun := (evalWith_dite_pos rfl).symm.trans internRun
                        simp only [ite_true]
                        obtain ⟨⟨part, tail2⟩, partAt, internRun⟩ := bind_lift_ok internRun
                        refine bind_ok_path (a := (part, tail2)) (b := interned) (P := fun _ => True)
                          (Q := fun val => ∀ named, val = .inl named → NamesInv named.1)
                          ⟨partAt, trivial⟩ (fun _ => ?_)
                        cases part with
                        | Err _ =>
                          have rAt := (MBody.evalWith_lift_ok internRun).1
                          exact ⟨rAt, fun _ h => by cases Result.ok_injective (rAt.trans (congrArg Result.ok h))⟩
                        | Ok text =>
                          obtain ⟨⟨nameKey, after⟩, _, nameRun, resRun⟩ := bind_body_ok internRun
                          have atName := env.Environment.str_name_src hinv.1.1 hinv.1.2.1
                            hinv.1.2.2.1 hinv.1.2.2.2 legal nameRun
                          have rAt := (MBody.evalWith_lift_ok resRun).1
                          refine ⟨bind_ok_of atName rAt, fun named h => ?_⟩
                          cases Sum.inl.inj (Result.ok_injective (rAt.trans (congrArg Result.ok h)))
                          exact nameBacking_reads (str_name_backing atName)
                            hinv.1.1 hinv.1.2.1 hinv.1.2.2.1 hinv.1.2.2.2
                      · intro preserve
                        refine ⟨finished, fun named h => ?_⟩
                        have same := finished.trans (congrArg Result.ok h)
                        cases ih' : interned with
                        | inr _ =>
                          simp only [ih', bind_ok] at same
                          cases Result.ok_injective same
                        | inl decoded =>
                          obtain ⟨after, tail2, key⟩ := decoded
                          simp only [ih'] at same
                          obtain ⟨mid, midAt, same⟩ := bind_eq_ok same
                          cases Result.ok_injective midAt
                          cases Sum.inr.inj (Sum.inr.inj (Result.ok_injective same))
                          exact ⟨preserve _ ih', hinv.2⟩
              · intro preserve
                refine ⟨closed, fun named h => ?_⟩
                have same := closed.trans (congrArg Result.ok h)
                cases rh : resolved with
                | inl refused =>
                  obtain ⟨err, tail2⟩ := refused
                  simp only [rh, Aeneas.Std.uncurry_apply_pair, bind_ok] at same
                  cases Result.ok_injective same
                | inr res =>
                  cases res with
                  | inl _ =>
                    simp only [rh, bind_ok] at same
                    cases Result.ok_injective same
                  | inr placed =>
                    simp only [rh, bind_ok] at same
                    cases Sum.inl.inj (Result.ok_injective same)
                    exact preserve _ rh
            · replace candidateRun := (evalWith_dite_neg one).symm.trans candidateRun
              by_cases two : code.bv = 2#8
              · have codeEq : code = 2#u8 := uscalar_eq_of_bv two
                subst code
                have focused := (evalWith_dite_pos rfl).symm.trans candidateRun
                obtain ⟨⟨row, tail⟩, rowAt, focused⟩ := bind_lift_ok focused
                split <;> try contradiction
                have rowAt' : afterTag.row = .ok (row, tail) := rowAt
                rw [rowAt', bind_ok]
                simp only [Aeneas.Std.uncurry_apply_pair]
                obtain ⟨resolved, _, resolvedRun, closedRun⟩ := MBody.evalWith_bind_ok focused
                have closed := (MBody.evalWith_lift_ok closedRun).1
                refine bind_ok_path (a := resolved) (b := candidate)
                  (P := fun val => ∀ named, val = .inr (.inr named) → Inv named.1)
                  (Q := fun val => ∀ named, val = .inl named → Inv named.1) ?_ ?_
                · cases row with
                  | Err _ =>
                    have rAt := (MBody.evalWith_lift_ok resolvedRun).1
                    exact ⟨rAt, fun _ h => by cases Result.ok_injective (rAt.trans (congrArg Result.ok h))⟩
                  | Ok rawRow =>
                    obtain ⟨resRow, hresRow, resolvedRun⟩ := bind_lift_ok resolvedRun
                    refine bind_ok_path (a := resRow) (b := resolved) (P := fun _ => True)
                      (Q := fun val => ∀ named, val = .inr (.inr named) → Inv named.1)
                      ⟨hresRow, trivial⟩ (fun _ => ?_)
                    cases resRow with
                    | Err _ =>
                      have rAt := (MBody.evalWith_lift_ok resolvedRun).1
                      exact ⟨rAt, fun _ h => by cases Result.ok_injective (rAt.trans (congrArg Result.ok h))⟩
                    | Ok parent =>
                      obtain ⟨nmArena, hnmArena, resolvedRun⟩ := bind_lift_ok resolvedRun
                      obtain ⟨nmLen, hnmLen, resolvedRun⟩ := bind_lift_ok resolvedRun
                      obtain ⟨idx32, hidx32, resolvedRun⟩ := bind_lift_ok resolvedRun
                      refine bind_ok_path (a := nmArena) (b := resolved) (P := fun _ => True)
                        (Q := fun val => ∀ named, val = .inr (.inr named) → Inv named.1)
                        ⟨hnmArena, trivial⟩ (fun _ => ?_)
                      refine bind_ok_path (a := nmLen) (b := resolved) (P := fun _ => True)
                        (Q := fun val => ∀ named, val = .inr (.inr named) → Inv named.1)
                        ⟨hnmLen, trivial⟩ (fun _ => ?_)
                      refine bind_ok_path (a := idx32) (b := resolved) (P := fun _ => True)
                        (Q := fun val => ∀ named, val = .inr (.inr named) → Inv named.1)
                        ⟨hidx32, trivial⟩ (fun _ => ?_)
                      cases idx32 with
                      | Err _ =>
                        have rAt := (MBody.evalWith_lift_ok resolvedRun).1
                        exact ⟨rAt, fun _ h => by cases Result.ok_injective (rAt.trans (congrArg Result.ok h))⟩
                      | Ok _ =>
                        obtain ⟨interned, _, internRun, finishRun⟩ := MBody.evalWith_bind_ok resolvedRun
                        have finished := (MBody.evalWith_lift_ok finishRun).1
                        refine bind_ok_path (a := interned) (b := resolved)
                          (P := fun val => ∀ named, val = .inl named → NamesInv named.1)
                          (Q := fun val => ∀ named, val = .inr (.inr named) → Inv named.1) ?_ ?_
                        · have ne21 : (2#u8 : U8) ≠ 1#u8 := by decide
                          replace internRun := (evalWith_dite_neg ne21).symm.trans internRun
                          simp only [ne21, ↓reduceIte]
                          obtain ⟨⟨part, tail2⟩, partAt, internRun⟩ := bind_lift_ok internRun
                          refine bind_ok_path (a := (part, tail2)) (b := interned) (P := fun _ => True)
                            (Q := fun val => ∀ named, val = .inl named → NamesInv named.1)
                            ⟨partAt, trivial⟩ (fun _ => ?_)
                          cases part with
                          | Err _ =>
                            have rAt := (MBody.evalWith_lift_ok internRun).1
                            exact ⟨rAt, fun _ h => by cases Result.ok_injective (rAt.trans (congrArg Result.ok h))⟩
                          | Ok numVal =>
                            obtain ⟨⟨nameKey, after⟩, _, nameRun, resRun⟩ := bind_body_ok internRun
                            have atName := env.Environment.num_name_src hinv.1.1 hinv.1.2.1
                              hinv.1.2.2.1 hinv.1.2.2.2 legal nameRun
                            have rAt := (MBody.evalWith_lift_ok resRun).1
                            refine ⟨bind_ok_of atName rAt, fun named h => ?_⟩
                            cases Sum.inl.inj (Result.ok_injective (rAt.trans (congrArg Result.ok h)))
                            exact nameBacking_reads (num_name_backing atName)
                              hinv.1.1 hinv.1.2.1 hinv.1.2.2.1 hinv.1.2.2.2
                        · intro preserve
                          refine ⟨finished, fun named h => ?_⟩
                          have same := finished.trans (congrArg Result.ok h)
                          cases ih' : interned with
                          | inr _ =>
                            simp only [ih', bind_ok] at same
                            cases Result.ok_injective same
                          | inl decoded =>
                            obtain ⟨after, tail2, key⟩ := decoded
                            simp only [ih'] at same
                            obtain ⟨mid, midAt, same⟩ := bind_eq_ok same
                            cases Result.ok_injective midAt
                            cases Sum.inr.inj (Sum.inr.inj (Result.ok_injective same))
                            exact ⟨preserve _ ih', hinv.2⟩
                · intro preserve
                  refine ⟨closed, fun named h => ?_⟩
                  have same := closed.trans (congrArg Result.ok h)
                  cases rh : resolved with
                  | inl refused =>
                    obtain ⟨err, tail2⟩ := refused
                    simp only [rh, Aeneas.Std.uncurry_apply_pair, bind_ok] at same
                    cases Result.ok_injective same
                  | inr res =>
                    cases res with
                    | inl _ =>
                      simp only [rh, bind_ok] at same
                      cases Result.ok_injective same
                    | inr placed =>
                      simp only [rh, bind_ok] at same
                      cases Sum.inl.inj (Result.ok_injective same)
                      exact preserve _ rh
              · replace candidateRun := (evalWith_dite_neg two).symm.trans candidateRun
                have atCandidate := (MBody.evalWith_lift_ok candidateRun).1
                refine ⟨?_, fun a same => ?_⟩
                · split
                  · contradiction
                  · contradiction
                  · contradiction
                  · exact atCandidate
                · obtain ⟨_, _, eq⟩ := bind_eq_ok (atCandidate.trans (congrArg Result.ok same))
                  cases Result.ok_injective eq
        · intro preserve
          refine ⟨pushed, fun next nextAt => ?_⟩
          cases h : candidate with
          | inr _ =>
            have eq := pushed.trans (congrArg Result.ok nextAt)
            simp only [h, bind_ok] at eq
            cases Result.ok_injective eq
          | inl parsed =>
            obtain ⟨named, rd, key⟩ := parsed
            have eq := pushed.trans (congrArg Result.ok nextAt)
            rw [h] at eq
            obtain ⟨sum, sumAt, finish⟩ := bind_eq_ok eq
            cases sum with
            | inl _ => cases Result.ok_injective finish
            | inr _ =>
              cases Sum.inr.inj (Result.ok_injective finish)
              obtain ⟨_, _, sumAt⟩ := bind_eq_ok sumAt
              obtain ⟨_, _, sumAt⟩ := bind_eq_ok sumAt
              cases Result.ok_injective sumAt
              exact preserve _ h
    · intro preserve
      cases hs : step with
      | inl _ => exact (MBody.evalWith_lift_ok (hs ▸ tailRun)).1
      | inr args' =>
        exact (ih () _ _ _ _ (MBody.evalWith_call_ok (hs ▸ tailRun))).2 (preserve _ hs) legalTail
  · replace run := (evalWith_dite_neg more).symm.trans run
    simp only [more, ↓reduceIte]
    obtain ⟨⟨read, next⟩, n, run⟩ := bind_lift_ok run
    refine bind_ok_of n ?_
    obtain ⟨step, _, stageRun, finish⟩ := MBody.evalWith_bind_ok run
    refine bind_ok_of (a := step) ?_ (MBody.evalWith_lift_ok finish).1
    cases read with
    | Err _ => exact (MBody.evalWith_lift_ok stageRun).1
    | Ok lvCount =>
      obtain ⟨value, _, levelsRun, tail⟩ := bind_body_ok stageRun
      exact bind_ok_of
        (parse.artifact.arena.read_tables_loop0_loop0_src hinv.2.1 hinv.2.2 legal levelsRun)
        (MBody.evalWith_lift_ok tail).1

/-- A returning legal-reply Twin run of `parse.artifact.arena.read_tables` agrees with
the extracted source equation. -/
theorem parse.artifact.arena.read_tables_src
    {input : parse.Input} {reader : parse.artifact.wire.Reader}
    {imported : Slice parse.artifact.InstalledRows} {rows : parse.artifact.arena.Rows}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : (core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
      parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hintern : ∀ fm, input.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnameMap : ∀ fm, input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hlevels : ArenaWF input.t.u.levels)
    (hlevelIntern : ∀ fm, (alloc.sync.Arc.deref input.t.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.arena.read_tables input reader imported rows).eval
      (Twin.Body.Kernel.parse.artifact.arena.read_tables input reader imported rows).entry q =
      ok (r, rest)) :
    parse.artifact.arena.read_tables input reader imported rows = ok r := by
  rw [Twin.Body.Kernel.parse.artifact.arena.read_tables.eq_body] at hrun
  unfold parse.artifact.arena.read_tables
  obtain ⟨⟨amount, next⟩, count, hrun⟩ := body_bind_lift_ok hrun
  refine bind_ok_of count ?_
  cases amount with
  | Err _ => exact (body_lift_ok hrun).1
  | Ok n =>
    obtain ⟨result, _, nameRun, hrun⟩ := body_bind_ok hrun
    exact bind_ok_of
      (parse.artifact.arena.read_tables_loop0_src hnames hkeys hintern hnameMap hlevels hlevelIntern hq nameRun)
      (body_lift_ok hrun).1

end Leap.Host.Transfer
