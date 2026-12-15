module

public import LeapRefinement.Transfer.AgreePost
public import LeapRefinement.Transfer.Twin.ScopeBackend
public import LeapRefinement.Host.Twin.Bodies.L001_7
public import LeapRefinement.Host.Twin.Bodies.L003_5
public import LeapRefinement.Host.Twin.Bodies.L003_7
public import LeapRefinement.Host.Twin.Bodies.L005_5
public import LeapRefinement.Host.Twin.Recovers.L001_7
public import LeapRefinement.Host.Twin.Recovers.L003_5
public import LeapRefinement.Host.Twin.Recovers.L003_7
public import LeapRefinement.Host.Twin.Recovers.L005_5
meta import LeapRefinement.Transfer.Derive

/-! Legal-reply source transfers for `parse.artifact.io.bootstrap.encode_bootstrap_registry`
and the pure/uncached read callees of `snapshot.encode.encode`. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors Leap.Host.Generated

namespace Leap.Host.Transfer

/-! ### 1. `parse.artifact.io.bootstrap.encode_bootstrap_registry_src` -/

private theorem baseIndex_L000_7_PairU32ArcStr {own : Option InputId}
    {b : storage.Base (U32 × alloc.sync.Arc Str)} {i : Usize} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i1796253244.LeapRefinement.Host.Twin.Bodies.L000_7 b i).eval
        (Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i1796253244.LeapRefinement.Host.Twin.Bodies.L000_7 b i).entry) := by
  prove_baseIndex_agree_panic i
    Twin.Body.Kernel.storage.Base.get_packed.i239373526.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body
    Twin.Body.Kernel.storage.Base.get.i1577913806.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body
    Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i1796253244.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body

private theorem baseIndex_L000_7_PairU32U32 {own : Option InputId}
    {b : storage.Base (U32 × U32)} {i : Usize} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i3745720670.LeapRefinement.Host.Twin.Bodies.L000_7 b i).eval
        (Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i3745720670.LeapRefinement.Host.Twin.Bodies.L000_7 b i).entry) := by
  prove_baseIndex_agree_panic i
    Twin.Body.Kernel.storage.Base.get_packed.i1869615108.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body
    Twin.Body.Kernel.storage.Base.get.i240141980.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body
    Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i3745720670.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body

private theorem baseIndex_L000_5_PairU32ArcInstalled {own : Option InputId}
    {b : storage.Base (U32 × alloc.sync.Arc parse.artifact.Installed)} {i : Usize} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i821467607.LeapRefinement.Host.Twin.Bodies.L000_5 b i).eval
        (Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i821467607.LeapRefinement.Host.Twin.Bodies.L000_5 b i).entry) := by
  prove_baseIndex_agree_panic i
    Twin.Body.Kernel.storage.Base.get_packed.i2505431021.LeapRefinement.Host.Twin.Bodies.L000_5.eq_body
    Twin.Body.Kernel.storage.Base.get.i2470926645.LeapRefinement.Host.Twin.Bodies.L000_5.eq_body
    Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i821467607.LeapRefinement.Host.Twin.Bodies.L000_5.eq_body

private theorem mapGet_L000_7_PairU32ArcStr {own : Option InputId}
    {m : storage.Map U32 (alloc.sync.Arc Str)} {key : U32} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.get.i2329875610.LeapRefinement.Host.Twin.Bodies.L000_7 m key).eval
        (Twin.Body.Kernel.storage.Map.get.i2329875610.LeapRefinement.Host.Twin.Bodies.L000_7 m key).entry) := by
  prove_mapGet_agree_panic baseIndex_L000_7_PairU32ArcStr
    Twin.Body.Kernel.storage.Map.get_base_loop.i3128946715.LeapRefinement.Host.Twin.Bodies.L000_7
    Twin.Body.Kernel.storage.Map.get_base_loop.i3128946715.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body
    Twin.Body.Kernel.storage.Map.get_base.i2124819790.LeapRefinement.Host.Twin.Bodies.L000_7
    Twin.Body.Kernel.storage.Map.get_base.i2124819790.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body
    Twin.Body.Kernel.storage.Map.get.i2329875610.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body

private theorem mapGet_L000_7_PairU32U32 {own : Option InputId}
    {m : storage.Map U32 U32} {key : U32} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Twin.Bodies.L000_7 m key).eval
        (Twin.Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Twin.Bodies.L000_7 m key).entry) := by
  prove_mapGet_agree_panic baseIndex_L000_7_PairU32U32
    Twin.Body.Kernel.storage.Map.get_base_loop.i4057340134.LeapRefinement.Host.Twin.Bodies.L000_7
    Twin.Body.Kernel.storage.Map.get_base_loop.i4057340134.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body
    Twin.Body.Kernel.storage.Map.get_base.i3639011747.LeapRefinement.Host.Twin.Bodies.L000_7
    Twin.Body.Kernel.storage.Map.get_base.i3639011747.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body
    Twin.Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body

private theorem mapIndex_L000_5_PairU32ArcInstalled {own : Option InputId}
    {m : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)} {key : U32} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.Insts.CoreOpsIndexIndexShared0QV.index.i1981876332.LeapRefinement.Host.Twin.Bodies.L000_5 m key).eval
        (Twin.Body.Kernel.storage.Map.Insts.CoreOpsIndexIndexShared0QV.index.i1981876332.LeapRefinement.Host.Twin.Bodies.L000_5 m key).entry) := by
  have hget : PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.get.i3282431651.LeapRefinement.Host.Twin.Bodies.L000_5 m key).eval
        (Twin.Body.Kernel.storage.Map.get.i3282431651.LeapRefinement.Host.Twin.Bodies.L000_5 m key).entry) := by
    prove_mapGet_agree_panic baseIndex_L000_5_PairU32ArcInstalled
      Twin.Body.Kernel.storage.Map.get_base_loop.i1930568146.LeapRefinement.Host.Twin.Bodies.L000_5
      Twin.Body.Kernel.storage.Map.get_base_loop.i1930568146.LeapRefinement.Host.Twin.Bodies.L000_5.eq_body
      Twin.Body.Kernel.storage.Map.get_base.i3637677487.LeapRefinement.Host.Twin.Bodies.L000_5
      Twin.Body.Kernel.storage.Map.get_base.i3637677487.LeapRefinement.Host.Twin.Bodies.L000_5.eq_body
      Twin.Body.Kernel.storage.Map.get.i3282431651.LeapRefinement.Host.Twin.Bodies.L000_5.eq_body
  rw [Twin.Body.Kernel.storage.Map.Insts.CoreOpsIndexIndexShared0QV.index.i1981876332.LeapRefinement.Host.Twin.Bodies.L000_5.eq_body]
  exact PrefixAgreement.bind hget fun _ _ _ _ => PrefixAgreement.lift

private theorem bootstrap_writable_all0_agree {own : Option InputId}
    {it : core.slice.iter.Iter (U32 × Array U8 32#usize)} {inp : parse.Input} :
    PureReplyAgreement own
      ((Twin.Body.StdModel.all.i827400028.LeapRefinement.Host.Twin.Bodies.L002_5 it inp).eval
        (Twin.Body.StdModel.all.i827400028.LeapRefinement.Host.Twin.Bodies.L002_5 it inp).entry) := by
  rw [Twin.Body.StdModel.all.i827400028.LeapRefinement.Host.Twin.Bodies.L002_5.eq_body]
  refine PrefixAgreement.mutual (fun _ _ => True) ?_ trivial
  intro i st; cases i; intro calls oracle
  refine MemberAgreement.introCore fun _ => ?_
  refine PrefixAgreement.mbind PrefixAgreement.mlift fun a _ _ _ _ => ?_
  cases a.1 with
  | none => exact PrefixAgreement.mlift
  | some val =>
    have hcl : PureReplyAgreement own
        ((Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32ArrayU832Bool.call_mut
          st.2 val).eval
          (Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32ArrayU832Bool.call_mut
          st.2 val).entry) := by
      rw [Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32ArrayU832Bool.call_mut.eq_body]
      refine PrefixAgreement.bind ?_ fun _ _ _ _ => PrefixAgreement.lift
      rw [Twin.Body.Kernel.storage.Map.contains_key.i3697110665.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body]
      exact PrefixAgreement.bind mapGet_L000_7_PairU32ArcStr fun _ _ _ _ => PrefixAgreement.lift
    refine PrefixAgreement.mbind (PrefixAgreement.membed hcl) fun _ _ _ _ _ => ?_
    exact PrefixAgreement.mdite (fun _ => PrefixAgreement.mcall (oracle () _) trivial)
      (fun _ => PrefixAgreement.mlift)

private theorem bootstrap_writable_all1_agree {own : Option InputId}
    {it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (U32 × Array U8 32#usize))}
    {inp : parse.Input} :
    PureReplyAgreement own
      ((Twin.Body.StdModel.all.i2302669535.LeapRefinement.Host.Twin.Bodies.L002_5 it inp).eval
        (Twin.Body.StdModel.all.i2302669535.LeapRefinement.Host.Twin.Bodies.L002_5 it inp).entry) := by
  rw [Twin.Body.StdModel.all.i2302669535.LeapRefinement.Host.Twin.Bodies.L002_5.eq_body]
  refine PrefixAgreement.mutual (fun _ _ => True) ?_ trivial
  intro i st; cases i; intro calls oracle
  refine MemberAgreement.introCore fun _ => ?_
  refine PrefixAgreement.mbind PrefixAgreement.mlift fun a _ _ _ _ => ?_
  cases a.1 with
  | none => exact PrefixAgreement.mlift
  | some val =>
    have hcl : PureReplyAgreement own
        ((Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PairU32ArrayU832Bool.call_mut
          st.2 val).eval
          (Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PairU32ArrayU832Bool.call_mut
          st.2 val).entry) := by
      rw [Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PairU32ArrayU832Bool.call_mut.eq_body]
      exact PrefixAgreement.bind mapGet_L000_7_PairU32U32 fun _ _ _ _ => PrefixAgreement.lift
    refine PrefixAgreement.mbind (PrefixAgreement.membed hcl) fun _ _ _ _ _ => ?_
    exact PrefixAgreement.mdite (fun _ => PrefixAgreement.mcall (oracle () _) trivial)
      (fun _ => PrefixAgreement.mlift)

private theorem bootstrap_layout_writable_agree {own : Option InputId}
    {inp : parse.Input} {sections : Slice (U32 × Array U8 32#usize)} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable inp sections).eval
        (Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable inp sections).entry) := by
  rw [Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.eq_body]
  refine PrefixAgreement.dite (fun _ => ?_) (fun _ => PrefixAgreement.lift)
  refine PrefixAgreement.dite (fun _ => ?_) (fun _ => PrefixAgreement.lift)
  refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
  refine PrefixAgreement.bind bootstrap_writable_all0_agree fun _ _ _ _ => ?_
  refine PrefixAgreement.dite (fun _ => ?_) (fun _ => PrefixAgreement.lift)
  refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
  refine PrefixAgreement.dite (fun _ => ?_) (fun _ => PrefixAgreement.lift)
  refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
  refine PrefixAgreement.dite (fun _ => ?_) (fun _ => PrefixAgreement.lift)
  refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
  refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
  refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
  refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
  refine PrefixAgreement.bind bootstrap_writable_all1_agree fun _ _ _ _ => ?_
  exact PrefixAgreement.lift

private theorem encode_bootstrap_registry_loop0_loop1_loop1_agree {own : Option InputId}
    {iter : core.slice.iter.Iter (U32 × Array U8 32#usize)}
    {inp : parse.Input} {toolchain : Array U8 32#usize} {w : parse.artifact.wire.Writer}
    {owners : alloc.vec.Vec (U32 × U32 × U32)} {s : Slice U8} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry_loop0_loop1_loop1
        iter inp toolchain w owners s).eval
        (Twin.Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry_loop0_loop1_loop1
        iter inp toolchain w owners s).entry) := by
  rw [Twin.Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry_loop0_loop1_loop1.eq_body]
  refine PrefixAgreement.mutual (fun _ _ => True) ?_ trivial
  intro i st; cases i; intro calls oracle
  refine MemberAgreement.introCore fun _ => ?_
  refine PrefixAgreement.mbind PrefixAgreement.mlift fun a _ _ _ _ => ?_
  cases a.1 with
  | none => exact PrefixAgreement.mlift
  | some _ =>
    refine PrefixAgreement.mbind (PrefixAgreement.membed mapIndex_L000_5_PairU32ArcInstalled) fun _ _ _ _ _ => ?_
    refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
    refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
    refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
    refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
    refine PrefixAgreement.mbind PrefixAgreement.mlift fun a _ _ _ _ => ?_
    cases a with
    | inl _ => exact PrefixAgreement.mlift
    | inr _ => exact PrefixAgreement.mcall (oracle () _) trivial

private theorem encode_bootstrap_registry_loop0_loop1_agree {own : Option InputId}
    {sections : Slice (U32 × Array U8 32#usize)}
    {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (U32 × Array U8 32#usize))}
    {inp : parse.Input} {toolchain : Array U8 32#usize} {w : parse.artifact.wire.Writer}
    {owners : alloc.vec.Vec (U32 × U32 × U32)} {s : Slice U8} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry_loop0_loop1
        sections iter inp toolchain w owners s).eval
        (Twin.Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry_loop0_loop1
        sections iter inp toolchain w owners s).entry) := by
  rw [Twin.Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry_loop0_loop1.eq_body]
  refine PrefixAgreement.mutual (fun _ _ => True) ?_ trivial
  intro i st; cases i; intro calls oracle
  refine MemberAgreement.introCore fun _ => ?_
  refine PrefixAgreement.mbind PrefixAgreement.mlift fun a _ _ _ _ => ?_
  cases a.1 with
  | none =>
    refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
    refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
    refine PrefixAgreement.mbind PrefixAgreement.mlift fun a2 _ _ _ _ => ?_
    cases a2.1 with
    | Err _ => exact PrefixAgreement.mlift
    | Ok _ =>
      refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
      refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
      refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
      refine PrefixAgreement.mbind (PrefixAgreement.membed encode_bootstrap_registry_loop0_loop1_loop1_agree) fun _ _ _ _ _ => ?_
      exact PrefixAgreement.mlift
  | some _ =>
    refine PrefixAgreement.mbind PrefixAgreement.mlift fun a1 _ _ _ _ => ?_
    refine PrefixAgreement.mbind ?_ fun res _ _ _ _ => ?_
    · cases a1 with
      | Err _ => exact PrefixAgreement.mlift
      | Ok _ =>
        refine PrefixAgreement.mbind (PrefixAgreement.membed mapIndex_L000_5_PairU32ArcInstalled) fun _ _ _ _ _ => ?_
        exact PrefixAgreement.mlift
    · cases res with
      | inl _ => exact PrefixAgreement.mlift
      | inr _ => exact PrefixAgreement.mcall (oracle () _) trivial

private theorem encode_bootstrap_registry_loop0_agree {own : Option InputId}
    {sections : Slice (U32 × Array U8 32#usize)}
    {iter : core.slice.iter.Iter (U32 × Array U8 32#usize)}
    {inp : parse.Input} {toolchain : Array U8 32#usize}
    {writer : parse.artifact.wire.Writer} {s : Slice U8} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry_loop0
        sections iter inp toolchain writer s).eval
        (Twin.Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry_loop0
        sections iter inp toolchain writer s).entry) := by
  rw [Twin.Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry_loop0.eq_body]
  refine PrefixAgreement.mutual (fun _ _ => True) ?_ trivial
  intro i st; cases i; intro calls oracle
  refine MemberAgreement.introCore fun _ => ?_
  refine PrefixAgreement.mbind PrefixAgreement.mlift fun a _ _ _ _ => ?_
  cases a.1 with
  | none =>
    refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
    refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
    refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
    refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
    refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
    refine PrefixAgreement.mbind (PrefixAgreement.membed encode_bootstrap_registry_loop0_loop1_agree) fun _ _ _ _ _ => ?_
    exact PrefixAgreement.mlift
  | some _ =>
    refine PrefixAgreement.mbind (PrefixAgreement.membed mapIndex_L000_5_PairU32ArcInstalled) fun _ _ _ _ _ => ?_
    refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
    refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
    refine PrefixAgreement.mbind PrefixAgreement.mlift fun res _ _ _ _ => ?_
    cases res with
    | inl _ => exact PrefixAgreement.mlift
    | inr _ => exact PrefixAgreement.mcall (oracle () _) trivial

/-- A returning twin run of `encode_bootstrap_registry` agrees unconditionally with the source
encoder (its only view-map reads are panic-decoded). -/
theorem parse.artifact.io.bootstrap.encode_bootstrap_registry_src {own : Option InputId}
    {inp : parse.Input} {sections : Slice (U32 × Array U8 32#usize)} {toolchain : Array U8 32#usize}
    {q rest : Cursor pureSignature}
    {res : core.result.Result (alloc.vec.Vec U8) (error_ast.Error error.Diagnostic)}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry inp sections toolchain).eval
      (Twin.Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry inp sections toolchain).entry q =
      .ok (res, rest)) :
    parse.artifact.io.bootstrap.encode_bootstrap_registry inp sections toolchain = .ok res := by
  have hagree : PureReplyAgreement own
      ((Twin.Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry inp sections toolchain).eval
        (Twin.Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry inp sections toolchain).entry) := by
    rw [Twin.Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry.eq_body]
    refine PrefixAgreement.bind bootstrap_layout_writable_agree fun _ _ _ _ => ?_
    refine PrefixAgreement.dite (fun _ => ?_) (fun _ => PrefixAgreement.lift)
    refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
    refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
    refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
    refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
    refine PrefixAgreement.bind PrefixAgreement.lift fun a _ _ _ => ?_
    cases a.1 with
    | Err _ => exact PrefixAgreement.lift
    | Ok _ =>
      refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
      refine PrefixAgreement.bind encode_bootstrap_registry_loop0_agree fun _ _ _ _ => ?_
      exact PrefixAgreement.lift
  exact PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry.recovers inp sections toolchain)
    hagree hrun hq

/-! ### 2. Pure and uncached read transfers for `snapshot.encode.encode` -/

derive_transfer_source scope_backend.Storage.packed_uncached_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.packed_uncached
  with "0.0.0"

derive_transfer_source scope_backend.Storage.extra_uncached_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.extra_uncached
  with "0.1.0"

derive_transfer_source scope_backend.Storage.level_args_uncached_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.level_args_uncached
  with "0.2.0"

derive_transfer_source scope_backend.Storage.wide_masks_uncached_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.wide_masks_uncached
  with "0.3.0"

derive_transfer_source scope_backend.Storage.nat_uncached_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.nat_uncached
  with "0.4.0"

derive_transfer_source scope_backend.Storage.str_uncached_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.str_uncached
  with "0.5.0"

derive_transfer_source scope_backend.Storage.unpack_uncached_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack_uncached
  with "0.0.0" "0.1.0" "0.2.0" "0.3.0" "0.4.0" "0.5.0"

derive_transfer_source storage.producer.Arena.get_uncached_names_src
  from Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.i1531538340.LeapRefinement.Host.Twin.Bodies.L005_5
  with "0.0"

derive_transfer_source storage.producer.Arena.get_uncached_name_keys_src
  from Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.i1736192178.LeapRefinement.Host.Twin.Bodies.L005_5
  with "0.0"

derive_transfer_source storage.producer.Arena.get_uncached_levels_src
  from Leap.Host.Twin.Body.Kernel.storage.producer.Arena.get_uncached.i1008706402.LeapRefinement.Host.Twin.Bodies.L005_5
  with "0.0"

derive_transfer_source storage.producer.Map.sorted_sources_uncached_decls_src
  from Leap.Host.Twin.Body.Kernel.storage.producer.Map.sorted_sources_uncached.i3050075409.LeapRefinement.Host.Twin.Bodies.L005_5
  with "0"

derive_transfer_source private_base_get_uncached_decl_src
  from Leap.Host.Twin.Body.Kernel.storage.producer.Base.get_uncached.i605055842.LeapRefinement.Host.Twin.Bodies.L005_5
  with "0"

theorem storage.producer.Map.get_sorted_value_uncached_decls_src
    {own : Option InputId}
    {self : storage.Map U32 (alloc.sync.Arc env.Decl)}
    {key : U32} {source : storage.producer.SortedSource}
    {q rest : Cursor pureSignature}
    {res : storage.producer.EntryRef (alloc.sync.Arc env.Decl)}
    (hflat : ∀ fm, self.flat = some fm → FlatBaseOK PageRecordKind.PairU32ArcDecl.record fm.entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.storage.producer.Map.get_sorted_value_uncached.i4048495468.LeapRefinement.Host.Twin.Bodies.L005_5
      self key source).eval
      (Twin.Body.Kernel.storage.producer.Map.get_sorted_value_uncached.i4048495468.LeapRefinement.Host.Twin.Bodies.L005_5
      self key source).entry q = .ok (res, rest)) :
    storage.producer.Map.get_sorted_value_uncached U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
      self key source = .ok res := by
  rw [Twin.Body.Kernel.storage.producer.Map.get_sorted_value_uncached.i4048495468.LeapRefinement.Host.Twin.Bodies.L005_5.eq_body] at hrun
  unfold storage.producer.Map.get_sorted_value_uncached
  cases source with
  | Local => exact (body_lift_ok hrun).1
  | Flat a =>
    obtain ⟨o, q1, ho, hrun1⟩ := body_bind_ok hrun
    obtain ⟨ho', hq1⟩ := body_lift_ok ho
    subst hq1
    obtain ⟨fm, q2, hfm, hrun2⟩ := body_bind_ok hrun1
    obtain ⟨hfm', hq2⟩ := body_lift_ok hfm
    subst hq2
    obtain ⟨a3, q3, ha3, hrun3⟩ := body_bind_ok hrun2
    obtain ⟨ha3', hq3⟩ := body_lift_ok ha3
    subst hq3
    obtain ⟨er, q4, her, hrun4⟩ := body_bind_ok hrun3
    obtain ⟨hfin, _⟩ := body_lift_ok hrun4
    have hflatFm : self.flat = some fm := by
      simp only [core.option.Option.as_ref] at ho'
      have hoEq := Result.ok_injective ho'
      rw [← hoEq] at hfm'
      cases hf : self.flat with
      | none => simp [hf, core.option.Option.expect] at hfm'
      | some fm' => simp [hf, core.option.Option.expect] at hfm'; exact congrArg some hfm'
    have ha3Eq : a3 = fm := by simp only [alloc.sync.Arc.deref, lift] at ha3'; exact (Result.ok_injective ha3').symm
    rw [ha3Eq] at her
    have hbase := private_base_get_uncached_decl_src (hflat fm hflatFm) hq her
    rw [← ha3Eq] at hbase
    simp only [ho', hfm', ha3', hbase, hfin, Std.bind_ok]

derive_transfer_source private_entries_cloned_loop0_src
  from Leap.Host.Twin.Body.Kernel.storage.producer.Map.entries_cloned_loop0.i3648501429.LeapRefinement.Host.Twin.Bodies.L005_5
  with "2.0"

derive_transfer_source private_entries_cloned_src
  from Leap.Host.Twin.Body.Kernel.storage.producer.Map.entries_cloned.i2748495555.LeapRefinement.Host.Twin.Bodies.L005_5
  with "0"

derive_transfer_source verified_interner.Interner.entries_u32_src
  from Leap.Host.Twin.Body.Kernel.verified_interner.Interner.entries.i163062859.LeapRefinement.Host.Twin.Bodies.L005_5
  with "0.0"

derive_transfer_source private_write_hints_fresh_loop0_loop0_src
  from Leap.Host.Twin.Body.Kernel.snapshot.encode.write_hints_fresh_loop0_loop0
  with "1.0.0.9.2.0"

derive_transfer_source snapshot.encode.write_hints_fresh_loop0_src
  from Leap.Host.Twin.Body.Kernel.snapshot.encode.write_hints_fresh_loop0
  with "1.0.0.9.2.0"

derive_transfer_source private_write_hints_fresh_closure1_src
  from Leap.Host.Twin.Body.Kernel.snapshot.encode.write_hints_fresh.closure_1.Insts.CoreOpsFunctionFnMutTupleU32TupleU32U64U32.call_mut.i1970146321.LeapRefinement.Host.Twin.Bodies.L005_5
  with "0.0.0.0.0.0" "0.0.0.0.1.0" "0.0.0.0.2.0" "0.0.0.0.3.0" "0.0.0.0.4.0" "0.0.0.0.5.0"

theorem snapshot.encode.write_hints_fresh_iterToList_src
    {own : Option InputId}
    {iter : core.iter.adapters.map.Map (alloc.vec.into_iter.IntoIter U32)
      (snapshot.encode.write_hints_fresh.closure_1 (alloc.io.buffered.bufwriter.BufWriter std.fs.File))}
    {acc : List (U32 × U64 × U32)}
    {q rest : Cursor pureSignature}
    {res : List (U32 × U64 × U32)}
    (hp : FlatBaseOK PageRecordKind.PackedNode.record iter.f.1.t.scope.packed.base)
    (he : FlatBaseOK PageRecordKind.ArrayU322.record iter.f.1.t.scope.extra.base)
    (hla : FlatBaseOK PageRecordKind.U32.record iter.f.1.t.scope.level_args.base)
    (hwm : FlatBaseOK PageRecordKind.U64.record iter.f.1.t.scope.wide_masks.base)
    (hn : FlatBaseOK PageRecordKind.ArcBigUint.record iter.f.1.t.scope.nats.base)
    (hs : FlatBaseOK PageRecordKind.ArcString.record iter.f.1.t.scope.strs.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Aeneas.Std.alloc.vec.FromIteratorVec.iterToList.i1075040158.LeapRefinement.Host.Twin.Bodies.L005_5
      iter acc).eval
      (Twin.Body.Aeneas.Std.alloc.vec.FromIteratorVec.iterToList.i1075040158.LeapRefinement.Host.Twin.Bodies.L005_5
      iter acc).entry q = .ok (res, rest)) :
    alloc.vec.FromIteratorVec.iterToList
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (core.iter.traits.iterator.IteratorVecIntoIter U32)
        (snapshot.encode.write_hints_fresh.closure_1.Insts.CoreOpsFunctionFnMutTupleU32TupleU32U64U32
          (alloc.io.buffered.bufwriter.BufWriter.Insts.CoreIoWriteWrite std.fs.File.Insts.CoreIoWriteWrite)
          (alloc.io.buffered.bufwriter.BufWriter.Insts.CoreIoSeekSeek
            std.fs.File.Insts.CoreIoWriteWrite std.fs.File.Insts.CoreIoSeekSeek)))
      iter acc = .ok res := by
  have hagree : PureReplyAgreement own
      ((Twin.Body.Aeneas.Std.alloc.vec.FromIteratorVec.iterToList.i1075040158.LeapRefinement.Host.Twin.Bodies.L005_5
        iter acc).eval
        (Twin.Body.Aeneas.Std.alloc.vec.FromIteratorVec.iterToList.i1075040158.LeapRefinement.Host.Twin.Bodies.L005_5
        iter acc).entry) := by
    rw [Twin.Body.Aeneas.Std.alloc.vec.FromIteratorVec.iterToList.i1075040158.LeapRefinement.Host.Twin.Bodies.L005_5.eq_body]
    refine (AgreePost.mutualUnit (Q := fun _ => True) (fun p => p.1.f = iter.f) ?_ rfl).agree
    intro p calls oracle hpF
    refine AgreePost.mbind (P := fun a => a.2.f = iter.f) (Q := fun _ => True)
      (AgreePost.mbind (P := fun _ => True) (AgreePost.mlift fun _ _ => trivial) fun a _ => ?_)
      fun a ha => ?_
    · cases a.1 with
      | none => exact AgreePost.mlift fun r hr => by cases Result.ok_injective hr; exact hpF
      | some val =>
        have hcl : AgreePost own
            ((Twin.Body.Kernel.snapshot.encode.write_hints_fresh.closure_1.Insts.CoreOpsFunctionFnMutTupleU32TupleU32U64U32.call_mut.i1970146321.LeapRefinement.Host.Twin.Bodies.L005_5
              p.1.f val).eval
              (Twin.Body.Kernel.snapshot.encode.write_hints_fresh.closure_1.Insts.CoreOpsFunctionFnMutTupleU32TupleU32U64U32.call_mut.i1970146321.LeapRefinement.Host.Twin.Bodies.L005_5
              p.1.f val).entry) (fun r => r.2 = iter.f) := by
          intro q' r' rest' hrun' hq'
          have hsrc := private_write_hints_fresh_closure1_src
            (hpF ▸ hp) (hpF ▸ he) (hpF ▸ hla) (hpF ▸ hwm) (hpF ▸ hn) (hpF ▸ hs) hq' hrun'
          have hagree := private_write_hints_fresh_closure1_src.agreement
            (hpF ▸ hp) (hpF ▸ he) (hpF ▸ hla) (hpF ▸ hwm) (hpF ▸ hn) (hpF ▸ hs) q' r' rest' hrun' hq'
          unfold snapshot.encode.write_hints_fresh.closure_1.Insts.CoreOpsFunctionFnMutTupleU32TupleU32U64U32.call_mut at hsrc
          obtain ⟨_, _, hsrc⟩ := bind_eq_ok hsrc
          obtain ⟨_, _, hsrc⟩ := bind_eq_ok hsrc
          obtain ⟨_, _, hsrc⟩ := bind_eq_ok hsrc
          obtain ⟨_, _, hsrc⟩ := bind_eq_ok hsrc
          obtain ⟨_, _, hsrc⟩ := bind_eq_ok hsrc
          cases Result.ok_injective hsrc
          exact ⟨hpF, hagree⟩
        refine AgreePost.mbind (AgreePost.membed hcl) fun res hres => ?_
        exact AgreePost.mlift fun r hr => by
          cases Result.ok_injective hr; exact hres
    · cases a.1 with
      | none => exact AgreePost.mlift fun _ _ => trivial
      | some val => exact AgreePost.mcall (oracle _) ha
  exact PrefixAgreement.source_eq
    (Twin.Body.Aeneas.Std.alloc.vec.FromIteratorVec.iterToList.i1075040158.LeapRefinement.Host.Twin.Bodies.L005_5.recovers
      iter acc)
    hagree hrun hq

derive_transfer_source private_write_hints_extending_loop0_loop0_src
  from Leap.Host.Twin.Body.Kernel.snapshot.encode.write_hints_extending_loop0_loop0
  with "1.0.0.9.2.0" "1.0.0.0.0" "1.0.0.1.0" "1.0.0.2.0" "1.0.0.3.0" "1.0.0.4.0" "1.0.0.5.0"

derive_transfer_source snapshot.encode.write_hints_extending_loop0_src
  from Leap.Host.Twin.Body.Kernel.snapshot.encode.write_hints_extending_loop0
  with "1.0.0.9.2.0" "1.0.0.0.0" "1.0.0.1.0" "1.0.0.2.0" "1.0.0.3.0" "1.0.0.4.0" "1.0.0.5.0"

end Leap.Host.Transfer
