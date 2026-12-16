import LeapRefinement.Transfer.Twin.InductiveDeclare
import LeapRefinement.Transfer.Twin.ParseViews
import LeapRefinement.Host.Twin.Bodies.L005_4
import LeapRefinement.Host.Twin.Bodies.L006_3
import LeapRefinement.Host.Twin.Bodies.L007_2

/-! Legal-reply source transfer for `parse.views.Input.register_artifact_declaration` and the
`parse.artifact.decls.BlockReader` declaration-publication loops. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors Leap.Host.Generated

namespace Leap.Host.Transfer

private theorem views_register_fields {before after : parse.views.ModuleViews}
    {key display : U32} {ev : env.Environment} {changed : Bool}
    (call : parse.views.ModuleViews.register before key display ev = .ok (changed, after)) :
    after.identities = before.identities ∧ after.closures = before.closures ∧
      after.current = before.current := by
  unfold parse.views.ModuleViews.register at call
  unwind call
  all_goals
    cases Result.ok_injective call
    exact ⟨rfl, rfl, rfl⟩

/-- A returning legal-reply Twin run of `parse.views.Input.register_artifact_declaration` agrees
with the extracted source equation. -/
theorem parse.views.Input.register_artifact_declaration_src
    {self : parse.Input} {nm display : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : parse.Input}
    (hnameMap : ∀ fm, (alloc.sync.Arc.deref self.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hid : FlatBaseOK core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord self.views.identities)
    (hclosures : ∀ current, self.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record self.views.closures)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.views.Input.register_artifact_declaration self nm display).eval
      (Twin.Body.Kernel.parse.views.Input.register_artifact_declaration self nm display).entry q =
      .ok (r, rest)) :
    parse.views.Input.register_artifact_declaration self nm display = .ok r := by
  rw [Twin.Body.Kernel.parse.views.Input.register_artifact_declaration.eq_body] at hrun
  unfold parse.views.Input.register_artifact_declaration
  obtain ⟨⟨changed, ready⟩, _, regRun, finish⟩ := body_bind_ok hrun
  have regEq := parse.views.ModuleViews.register_src hid hdecls hq regRun
  obtain ⟨_, hcls, hcur⟩ := views_register_fields regEq
  obtain ⟨_, pre⟩ := body_prefix _ _ regRun
  have hq' := allReplies_suffix (pre ▸ hq)
  refine (Accessors.bind_ok_of regEq).trans ?_
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases changed with
  | true =>
    simp only [↓reduceIte]
    replace finish := (body_dite_pos (rfl : true = true)).symm.trans finish
    refine parse.views.Input.refresh_context_src ?_ ?_
      (fun cur hc => hcls.symm ▸ hclosures cur (hcur.symm.trans hc)) hq' finish
    · intro m hm fm hf
      cases Result.ok_injective hm
      exact hnameMap fm hf
    · intro m hm fm hf
      cases Result.ok_injective hm
      exact hdecls fm hf
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (body_lift_ok ((body_dite_neg (by decide : false ≠ true)).symm.trans finish)).1

private theorem register_artifact_declaration_fields {self out : parse.Input} {nm display : U32}
    (call : parse.views.Input.register_artifact_declaration self nm display = .ok out) :
    out.env = self.env ∧ out.views.identities = self.views.identities ∧
      out.views.closures = self.views.closures ∧ out.views.current = self.views.current := by
  unfold parse.views.Input.register_artifact_declaration at call
  obtain ⟨⟨changed, ready⟩, regEq, tail⟩ := bind_eq_ok call
  obtain ⟨hid, hcls, hcur⟩ := views_register_fields regEq
  simp only [Aeneas.Std.uncurry_apply_pair] at tail
  cases changed with
  | true =>
    simp only [↓reduceIte] at tail
    have fields := (Layered.Check.refresh_context_progress tail).1
    exact ⟨congrArg (·.env) fields,
      (congrArg (fun x => x.views.identities) fields).trans hid,
      (congrArg (fun x => x.views.closures) fields).trans hcls,
      (congrArg (fun x => x.views.current) fields).trans hcur⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at tail
    cases Result.ok_injective tail
    exact ⟨rfl, hid, hcls, hcur⟩

/-- A returning legal-reply Twin run of `parse.artifact.decls.BlockReader.read_block_loop0_loop0`
agrees with the extracted source equation. -/
theorem parse.artifact.decls.BlockReader.read_block_loop0_loop0_src
    {self : parse.artifact.decls.BlockReader}
    {iter : core.iter.adapters.enumerate.Enumerate (alloc.vec.into_iter.IntoIter U32)}
    {i : U32} {input : parse.Input} {r : parse.artifact.wire.Reader}
    {group : parse.artifact.decls.Group} {size start i1 : Usize} {g : parse.artifact.decls.Group}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {out : parse.Input × parse.artifact.wire.Reader}
    (hnameMap : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hid : FlatBaseOK core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord input.views.identities)
    (hclosures : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.BlockReader.read_block_loop0_loop0
        self iter i input r group size start i1 g).eval
      (Twin.Body.Kernel.parse.artifact.decls.BlockReader.read_block_loop0_loop0
        self iter i input r group size start i1 g).entry q = .ok (out, rest)) :
    parse.artifact.decls.BlockReader.read_block_loop0_loop0
      self iter i input r group size start i1 g = .ok out := by
  rw [Twin.Body.Kernel.parse.artifact.decls.BlockReader.read_block_loop0_loop0.eq_body] at hrun
  let Inv (s : parse.Input) : Prop :=
    (∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
    (∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
    FlatBaseOK core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord s.views.identities ∧
    (∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
  let spec (_ : Unit) (p : parse.artifact.decls.BlockReader ×
      core.iter.adapters.enumerate.Enumerate (alloc.vec.into_iter.IntoIter U32) × U32 ×
      parse.Input × parse.artifact.wire.Reader × parse.artifact.decls.Group ×
      Usize × Usize × Usize × parse.artifact.decls.Group)
      (cursor : Cursor pureSignature) (res : parse.Input × parse.artifact.wire.Reader)
      (_ : Cursor pureSignature) : Prop :=
    let (self, iter, i, input, r, group, size, start, i1, g) := p
    Inv input → AllReplies (LegalReply pureClosures own) cursor →
      parse.artifact.decls.BlockReader.read_block_loop0_loop0
        self iter i input r group size start i1 g = .ok res
  refine Body.mutual_spec (spec := spec) _ ?_ ()
    (self, iter, i, input, r, group, size, start, i1, g) q out rest hrun
    ⟨hnameMap, hdecls, hid, hclosures⟩ hq
  intro _ ⟨self, iter, i, input, r, group, size, start, i1, g⟩ calls ih cursor res tail run hinv legal
  rw [parse.artifact.decls.BlockReader.read_block_loop0_loop0.eq_def]
  obtain ⟨⟨item, nextIter⟩, nextEq, run⟩ := bind_lift_ok run
  refine (Accessors.bind_ok_of nextEq).trans ?_
  cases item with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some pair =>
    obtain ⟨idx, nm⟩ := pair
    obtain ⟨off, offEq, run⟩ := bind_lift_ok run
    obtain ⟨disp, dispEq, run⟩ := bind_lift_ok run
    obtain ⟨input1, _, regRun, run⟩ := bind_body_ok run
    have regEq := parse.views.Input.register_artifact_declaration_src
      hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2 legal regRun
    obtain ⟨henv, hid', hcls', hcur'⟩ := register_artifact_declaration_fields regEq
    obtain ⟨_, pre⟩ := body_prefix _ _ regRun
    have hinv1 : Inv input1 :=
      ⟨henv.symm ▸ hinv.1, henv.symm ▸ hinv.2.1, hid'.symm ▸ hinv.2.2.1,
        fun cur hc => hcls'.symm ▸ hinv.2.2.2 cur (hcur'.symm.trans hc)⟩
    have tailEq := ih () _ _ _ _ (MBody.evalWith_call_ok run) hinv1 (allReplies_suffix (pre ▸ legal))
    exact (Accessors.bind_ok_of offEq).trans
      ((Accessors.bind_ok_of dispEq).trans
        ((Accessors.bind_ok_of regEq).trans tailEq))

/-- A returning legal-reply Twin run of `parse.artifact.decls.BlockReader.read_block_loop0_loop1`
agrees with the extracted source equation. -/
theorem parse.artifact.decls.BlockReader.read_block_loop0_loop1_src
    {d : parse.artifact.decls.Directory} {declarations : alloc.vec.Vec env.Decl}
    {input : parse.Input} {r : parse.artifact.wire.Reader} {start i : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {out : (parse.Input × parse.artifact.wire.Reader) ⊕
      (core.result.Result Unit (error_ast.Error error.Diagnostic) ×
        parse.Input × parse.artifact.wire.Reader)}
    (hnames : ArenaWF input.env.names)
    (hnameMap : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hid : FlatBaseOK core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord input.views.identities)
    (hclosures : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.BlockReader.read_block_loop0_loop1
        d declarations input r start i).eval
      (Twin.Body.Kernel.parse.artifact.decls.BlockReader.read_block_loop0_loop1
        d declarations input r start i).entry q = .ok (out, rest)) :
    parse.artifact.decls.BlockReader.read_block_loop0_loop1
      d declarations input r start i = .ok out := by
  rw [Twin.Body.Kernel.parse.artifact.decls.BlockReader.read_block_loop0_loop1.eq_body] at hrun
  let Inv (s : parse.Input) : Prop :=
    ArenaWF s.env.names ∧
    (∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
    (∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
    FlatBaseOK core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord s.views.identities ∧
    (∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
  let spec (_ : Unit) (p : parse.artifact.decls.Directory × alloc.vec.Vec env.Decl ×
      parse.Input × parse.artifact.wire.Reader × Usize × Usize)
      (cursor : Cursor pureSignature)
      (res : (parse.Input × parse.artifact.wire.Reader) ⊕
        (core.result.Result Unit (error_ast.Error error.Diagnostic) ×
          parse.Input × parse.artifact.wire.Reader))
      (_ : Cursor pureSignature) : Prop :=
    let (d, declarations, input, r, start, i) := p
    Inv input → AllReplies (LegalReply pureClosures own) cursor →
      parse.artifact.decls.BlockReader.read_block_loop0_loop1
        d declarations input r start i = .ok res
  refine Body.mutual_spec (spec := spec) _ ?_ ()
    (d, declarations, input, r, start, i) q out rest hrun
    ⟨hnames, hnameMap, hdecls, hid, hclosures⟩ hq
  intro _ ⟨d, declarations, input, r, start, i⟩ calls ih cursor res tail run hinv legal
  rw [parse.artifact.decls.BlockReader.read_block_loop0_loop1.eq_def]
  obtain ⟨⟨item, remaining⟩, popped, run⟩ := bind_lift_ok run
  refine (Accessors.bind_ok_of popped).trans ?_
  cases item with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some row =>
    obtain ⟨⟨status, after⟩, _, insRun, run⟩ := bind_body_ok run
    have insEq := parse.Input.insert_decl_src
      hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2.2 legal insRun
    obtain ⟨_, pre1⟩ := body_prefix _ _ insRun
    have legal1 := allReplies_suffix (pre1 ▸ legal)
    refine (Accessors.bind_ok_of insEq).trans ?_
    cases status with
    | Err _ => exact (MBody.evalWith_lift_ok run).1
    | Ok u =>
      cases u
      have envEq := Layered.Check.insert_decl_env insEq
      have arcEq : input.env.insert_arc (alloc.sync.Arc.new row) = Result.ok (.Ok (), after.env) := by
        simpa only [env.Environment.insert, lift, bind_ok] using envEq
      obtain ⟨namesEq, mapEq, _, _⟩ := Layered.Check.env_insert_arc_name_tables arcEq
      have declsEq := Layered.Check.env_insert_decls_flat_ok envEq
      have viewsEq : after.views = input.views := congrArg (·.views) (Layered.Check.insert_decl_frame insEq).1
      have hinvAfter : Inv after :=
        ⟨namesEq.symm ▸ hinv.1, mapEq.symm ▸ hinv.2.1, declsEq.symm ▸ hinv.2.2.1,
          viewsEq.symm ▸ hinv.2.2.2.1, viewsEq.symm ▸ hinv.2.2.2.2⟩
      obtain ⟨off, offEq, run⟩ := bind_lift_ok run
      obtain ⟨disp, dispEq, run⟩ := bind_lift_ok run
      obtain ⟨input2, _, regRun, run⟩ := bind_body_ok run
      have regEq := parse.views.Input.register_artifact_declaration_src
        hinvAfter.2.1 hinvAfter.2.2.1 hinvAfter.2.2.2.1 hinvAfter.2.2.2.2 legal1 regRun
      obtain ⟨henv2, hid2, hcls2, hcur2⟩ := register_artifact_declaration_fields regEq
      obtain ⟨_, pre2⟩ := body_prefix _ _ regRun
      have hinv2 : Inv input2 :=
        ⟨henv2.symm ▸ hinvAfter.1, henv2.symm ▸ hinvAfter.2.1, henv2.symm ▸ hinvAfter.2.2.1,
          hid2.symm ▸ hinvAfter.2.2.2.1,
          fun cur hc => hcls2.symm ▸ hinvAfter.2.2.2.2 cur (hcur2.symm.trans hc)⟩
      obtain ⟨nextIdx, nextEq, run⟩ := bind_lift_ok run
      have tailEq := ih () _ _ _ _ (MBody.evalWith_call_ok run) hinv2 (allReplies_suffix (pre2 ▸ legal1))
      exact (Accessors.bind_ok_of offEq).trans
        ((Accessors.bind_ok_of dispEq).trans
          ((Accessors.bind_ok_of regEq).trans
            ((Accessors.bind_ok_of nextEq).trans tailEq)))

end Leap.Host.Transfer
