#!/usr/bin/env python3
"""Regression tests for RunContracts, TransferInventory proofShape, transfer_restrictions, and other_site_contracts.

Run from kernel/verification/refinement on a warm Boat VM:
    python3 scripts/test_run_contracts.py
"""
import io
import json
import os
from contextlib import redirect_stdout
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REFINEMENT_DIR = HERE.parent
sys.path.insert(0, str(HERE))

from transfer_inventory import Body, Equation
from transfer_restrictions import check_restriction_mapping
from transfer_obligations import report_borrow_callers
from other_site_contracts import check_item, split_complete_for_body

LEAN_RUN_CONTRACT_TESTS = r'''
import Lean.Util.CollectAxioms
import Layered.Stateful.SaveDeclsBorrow
import Layered.Stateful.DeclareInstallP
import Layered.Stateful.DeclareNodeP
import Layered.Nbe.Physical.KnotDefs
import Layered.Check.VerdictProvenance

open Aeneas Aeneas.Std Result Kernel
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement

def Leap.Host.Twin.Body.Test.takeFin (_n : Fin 3) : Body pureSignature Unit :=
  Body.lift (.ok ())

def Leap.Host.Twin.Body.Test.takePairUnit (_p : U32 × U32) (_u : Unit) : Body pureSignature U32 :=
  Body.lift (.ok 0#u32)

namespace CallbackTests

-- 1. Direct indexed run (top-level Fin binder is a binder, not a callback)
theorem t_direct_indexed (i : Fin 147) (x : Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i)
    (q rest : Cursor pureSignature) (out : Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)
    (_hrun : (Body.mutual Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members i x).eval
      (Body.mutual Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members i x).entry q = .ok (out, rest)) :
    True := trivial

-- 2. Indexed callback (quantified index inside forall)
theorem t_indexed_cb
    (_hcb : ∀ (i : Fin 147) (x : Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i)
      (q rest : Cursor pureSignature) (out : Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i),
      (Body.mutual Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members i x).eval
        (Body.mutual Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members i x).entry q = .ok (out, rest) → True) :
    True := trivial

-- 3. Indexed callback with unresolved index
theorem t_indexed_unresolved (f : Nat → Fin 147)
    (_hcb : ∀ (n : Nat) (x : Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In (f n))
      (q rest : Cursor pureSignature) (out : Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out (f n)),
      (Body.mutual Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members (f n) x).eval
        (Body.mutual Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members (f n) x).entry q = .ok (out, rest) → True) :
    True := trivial

-- 3b. Direct `with_saved_decls` run + callback `∀` over `generate_auxiliary` (post-P1 3-guard shape)
theorem t_save_decls_callback_bridge {s s' : parse.Input}
    {cap cap' : inductive.generate_nested.closure_1}
    {r : core.result.Result (Bool × Bool × U32 × alloc.vec.Vec U32 × alloc.vec.Vec env.Decl)
      (error_ast.Error error.Diagnostic)}
    {own : Option Leap.EndStatement.InputId} {q rest : Cursor pureSignature}
    (_run : (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1
      s cap).eval
      (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1
      s cap).entry q = .ok ((r, s', cap'), rest))
    (_haux : ∀ saved ev reply q₁ mid r₁ s₁ checks₁,
      Leap.Host.Transfer.ArcReplyOK s.env.decls reply →
      Layered.Stateful.saveDeclsReply s.env reply = .ok (saved, ev) →
      AllReplies (LegalReply pureClosures own) q₁ →
      (Twin.Body.Kernel.inductive.generate_auxiliary
        { s with env := ev, transaction_failed := true } cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
        (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).eval
        (Twin.Body.Kernel.inductive.generate_auxiliary
        { s with env := ev, transaction_failed := true } cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
        (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).entry q₁ =
        .ok ((r₁, s₁, checks₁), mid) →
      r₁ = r →
      inductive.generate_auxiliary
        { s with env := ev, transaction_failed := true } cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
        (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2) =
        .ok (r₁, s₁, checks₁) ∧
      (∀ val, r₁ = .Ok val →
        ∀ restored, env.Environment.restore_decls s₁.env saved = .ok restored →
          (∀ m, env.Environment.impl.name_map restored = .ok m → ∀ fm, m.flat = some fm →
            Leap.Refinement.Terms.FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
          (∀ m, env.Environment.impl.decls restored = .ok m → ∀ fm, m.flat = some fm →
            Leap.Refinement.Terms.FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
          (∀ current, s₁.views.current = some current →
            Leap.Refinement.Terms.FlatBaseOK Leap.Host.Accessors.GetKind.VecU64.kind.record s₁.views.closures))) :
    True := trivial

-- 4. hgenRun: forall whose conclusion is `Exists q rest, legal ∧ run`
theorem t_hgenRun
    (_hgenRun : ∀ (s : parse.Input) (checks : nbe.Store)
      (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor) (recnames : Slice U32),
      ∃ q rest out,
        AllReplies (LegalReply pureClosures none) q ∧
        (Twin.Body.Kernel.inductive.generate_inner s checks inds ctors recnames).eval
          (Twin.Body.Kernel.inductive.generate_inner s checks inds ctors recnames).entry q = .ok (out, rest)) :
    True := trivial

-- 5. Callback-free composite
theorem t_composite (s : parse.Input) (cap : inductive.generate_nested.closure_1)
    (q rest : Cursor pureSignature) (out)
    (_hrun : (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1 s cap).eval
      (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1 s cap).entry q =
      .ok (out, rest)) :
    True := trivial

-- 6. Plain wrapper `def` wrapping a forall over a run
def AuxCallbackDef (s : parse.Input) (cap : inductive.generate_nested.closure_1) : Prop :=
  ∀ q rest out,
    (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
      (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).eval
      (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
        (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).entry q =
      .ok (out, rest) → True

theorem t_wrapper_def (s : parse.Input) (cap : inductive.generate_nested.closure_1)
    (_hw : AuxCallbackDef s cap) : True := trivial

-- 7. Structure-of-propositions field (1 level deep) wrapping a forall over a run
structure AuxCallbackStruct (s : parse.Input) (cap : inductive.generate_nested.closure_1) : Prop where
  trivialField : True
  cbField : AuxCallbackDef s cap

theorem t_struct_field (s : parse.Input) (cap : inductive.generate_nested.closure_1)
    (_hs : AuxCallbackStruct s cap) : True := trivial

-- 8. Non-callback structure (NativeVerifierRun has a plain Eq field, not a forall)
theorem t_noncb_struct {t out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {vs after : Layered.Check.NativeVerdicts} {n : U32} {owner : Option Leap.EndStatement.InputId} {used : Cursor pureSignature}
    (_h : Layered.Check.NativeVerifierRun t ev ctx vs n out after owner used) : True := trivial

-- 9. Deep conjunction (15 right-nested ∧s inside ∀) with a run at the bottom
theorem t_deep_conj (s : parse.Input) (cap : inductive.generate_nested.closure_1)
    (_h : ∀ q rest out,
      True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧
      True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧
      (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
        (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).eval
        (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
          (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).entry q =
        .ok (out, rest) → True) :
    True := trivial

-- 10. Callback over a Body.bind run (must fail closed as callback-unresolved)
theorem t_body_bind (s : parse.Input) (cap : inductive.generate_nested.closure_1)
    (_h : ∀ q rest out,
      let b := (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
        (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).bind
        (fun x => Body.lift (σ := pureSignature) (.ok x))
      b.eval b.entry q = .ok (out, rest) → True) :
    True := trivial

-- 11. Callback over a parameter body (must fail closed as callback-unresolved)
theorem t_param_body (b : Body pureSignature Unit)
    (_h : ∀ q rest out, b.eval b.entry q = .ok (out, rest) → True) :
    True := trivial

-- 12. Callback run with a variable result (not `.ok _`)
theorem t_var_result (s : parse.Input) (cap : inductive.generate_nested.closure_1)
    (_h : ∀ q r,
      (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
        (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).eval
        (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
          (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).entry q = r → True) :
    True := trivial

-- 13. Callback run under disjunction (`∨`)
theorem t_under_or (s : parse.Input) (cap : inductive.generate_nested.closure_1)
    (_h : ∀ q rest out,
      False ∨
      (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
        (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).eval
        (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
          (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).entry q =
        .ok (out, rest) → True) :
    True := trivial

-- 14. Top-level existential around a ∀-run
theorem t_top_exists (s : parse.Input) (cap : inductive.generate_nested.closure_1)
    (_h : ∃ (_ : Nat), ∀ q rest out,
      (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
        (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).eval
        (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
          (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).entry q =
        .ok (out, rest) → True) :
    True := trivial

-- 15. ∀-premise with only source equations (must report nothing)
theorem t_source_eq_only
    (_h : ∀ (s s' : parse.Input) (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
      (recs : inductive.BlockRecords) (res : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      inductive.check_block_literals s inds ctors recs = .ok (res, s') → True) :
    True := trivial

-- 16. Restricted constant argument (`true` -> split on Bool#3:Bool.true, NOT unrestricted)
theorem t_restricted_const (s : scope_backend.Storage) (node : expr_ast.Node) (leaf : Bool)
    (q rest : Cursor pureSignature) (out : Option U32 × scope_backend.Storage)
    (_hrun : (Twin.Body.Kernel.scope_backend.Storage.node s node leaf true).eval
      (Twin.Body.Kernel.scope_backend.Storage.node s node leaf true).entry q = .ok (out, rest)) :
    True := trivial

-- 17. Repeated variable (`flag flag` -> restricted, NOT split)
theorem t_restricted_repeat (s : scope_backend.Storage) (node : expr_ast.Node) (flag : Bool)
    (q rest : Cursor pureSignature) (out : Option U32 × scope_backend.Storage)
    (_hrun : (Twin.Body.Kernel.scope_backend.Storage.node s node flag flag).eval
      (Twin.Body.Kernel.scope_backend.Storage.node s node flag flag).entry q = .ok (out, rest)) :
    True := trivial

-- 18. .Ok-only returned value -> restricted
theorem t_restricted_ok_ret (s s' : parse.Input) (d : declaration.Declaration)
    (q : Cursor pureSignature)
    (_hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s d) q = .ok (.Ok (), s')) :
    True := trivial

-- 19. Unchanged-state returned value (reuses input `s` in return -> restricted)
theorem t_restricted_same_state (s : scope_backend.Storage) (node : expr_ast.Node) (leaf flag : Bool)
    (q rest : Cursor pureSignature) (res : Option U32)
    (_hrun : (Twin.Body.Kernel.scope_backend.Storage.node s node leaf flag).eval
      (Twin.Body.Kernel.scope_backend.Storage.node s node leaf flag).entry q = .ok ((res, s), rest)) :
    True := trivial

-- 20. `⟨i, hi⟩ : Fin 3` argument -> restricted (Fin is NOT flattened like Prod)
theorem t_restricted_fin_arg (i : Nat) (hi : i < 3) (q rest : Cursor pureSignature) (out : Unit)
    (_hrun : (Leap.Host.Twin.Body.Test.takeFin ⟨i, hi⟩).eval
      (Leap.Host.Twin.Body.Test.takeFin ⟨i, hi⟩).entry q = .ok (out, rest)) :
    True := trivial

-- 21. Prod.mk and Unit.unit unpacking -> unrestricted
theorem t_unrestricted_prod_unit (a b r : U32) (q rest : Cursor pureSignature)
    (_hrun : (Leap.Host.Twin.Body.Test.takePairUnit (a, b) ()).eval
      (Leap.Host.Twin.Body.Test.takePairUnit (a, b) ()).entry q = .ok (r, rest)) :
    True := trivial

-- 22. Constructor split with fixed payload (`Axiom sig true` -> restricted, NOT split)
theorem t_split_fixed_payload (s s' : parse.Input) (sig : declaration.Signature)
    (q : Cursor pureSignature) (res : core.result.Result Unit (error_ast.Error error.Diagnostic))
    (_hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s (.Axiom sig true)) q = .ok (res, s')) :
    True := trivial

-- 23. Conclusion nested conjunction with callback implication -> caught
theorem t_concl_conj_cb (s : parse.Input) (cap : inductive.generate_nested.closure_1) :
    True ∧ ((∀ q rest out,
      (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
        (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).eval
        (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
          (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).entry q =
        .ok (out, rest) → True) → True) :=
  ⟨trivial, fun _ => trivial⟩

-- 24. Wrapped callback under ∃ in conclusion -> caught
theorem t_concl_exists_wrapped_cb (s : parse.Input) (cap : inductive.generate_nested.closure_1) :
    ∃ (_ : Nat), AuxCallbackDef s cap → True :=
  ⟨0, fun _ => trivial⟩

-- 25. Callback antecedent under Iff in conclusion -> caught
theorem t_concl_iff_cb (s : parse.Input) (cap : inductive.generate_nested.closure_1) :
    True ↔ (AuxCallbackDef s cap → True) :=
  ⟨fun _ _ => trivial, fun _ => trivial⟩

-- 26. Returned run witness under Iff in conclusion -> silent
theorem t_concl_iff_witness_silent (s : parse.Input) (checks : nbe.Store)
    (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor) (recnames : Slice U32)
    (h : ∃ q rest out,
      (Twin.Body.Kernel.inductive.generate_inner s checks inds ctors recnames).eval
        (Twin.Body.Kernel.inductive.generate_inner s checks inds ctors recnames).entry q = .ok (out, rest)) :
    True ↔ (∃ q rest out,
      (Twin.Body.Kernel.inductive.generate_inner s checks inds ctors recnames).eval
        (Twin.Body.Kernel.inductive.generate_inner s checks inds ctors recnames).entry q = .ok (out, rest)) :=
  ⟨fun _ => h, fun _ => trivial⟩

-- 27. Returned run witness under And in conclusion -> silent
theorem t_concl_witness_silent (s : parse.Input) (checks : nbe.Store)
    (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor) (recnames : Slice U32)
    (h : ∃ q rest out,
      (Twin.Body.Kernel.inductive.generate_inner s checks inds ctors recnames).eval
        (Twin.Body.Kernel.inductive.generate_inner s checks inds ctors recnames).entry q = .ok (out, rest)) :
    True ∧ (∃ q rest out,
      (Twin.Body.Kernel.inductive.generate_inner s checks inds ctors recnames).eval
        (Twin.Body.Kernel.inductive.generate_inner s checks inds ctors recnames).entry q = .ok (out, rest)) :=
  ⟨trivial, h⟩

-- 28. Plain data antecedent + proved ∀ result in conclusion -> silent
theorem t_concl_data_ante_silent (s : parse.Input) (cap : inductive.generate_nested.closure_1) :
    (True ∧ (∀ (x : Nat), x = 0 → True)) ∧
    (∀ (q rest : Cursor pureSignature) (out),
      (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
        (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).eval
        (Twin.Body.Kernel.inductive.generate_auxiliary s cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
          (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).entry q =
        .ok (out, rest) → True) :=
  ⟨⟨trivial, fun _ _ => trivial⟩, fun _ _ _ _ => trivial⟩

-- 29. Remainder fixed to `[]` -> restricted (Fable #2)
theorem t_restricted_nil_rem (s : parse.Input) (cap : inductive.generate_nested.closure_1)
    (q : Cursor pureSignature) (out)
    (_hrun : (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1 s cap).eval
      (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1 s cap).entry q =
      .ok (out, [])) :
    True := trivial

-- 30. Non-entry frame -> restricted (Fable #2)
theorem t_restricted_non_entry (s : parse.Input) (cap : inductive.generate_nested.closure_1)
    (f : (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1 s cap).Frame)
    (q rest : Cursor pureSignature) (out)
    (_hrun : (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1 s cap).eval
      f q = .ok (out, rest)) :
    True := trivial

-- 31. Shaped entry cursor (`r :: q`) -> restricted (Fable #2)
theorem t_restricted_shaped_cursor (s : parse.Input) (cap : inductive.generate_nested.closure_1)
    (r : ReplyAt pureSignature) (q rest : Cursor pureSignature) (out)
    (_hrun : (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1 s cap).eval
      (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1 s cap).entry (r :: q) =
      .ok (out, rest)) :
    True := trivial

-- 32. Positive BodyRun (`used ++ rest`, standard List.append) -> unrestricted
theorem t_bodyrun_unrestricted (s : parse.Input) (cap : inductive.generate_nested.closure_1)
    (used rest : Cursor pureSignature) (out)
    (_hrun : (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1 s cap).eval
      (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1 s cap).entry (used ++ rest) =
      .ok (out, rest)) :
    True := trivial

-- 33. Wrong tail (`used ++ rest2` with returned `rest`) -> restricted
theorem t_bodyrun_wrong_tail (s : parse.Input) (cap : inductive.generate_nested.closure_1)
    (used rest rest2 : Cursor pureSignature) (out)
    (_hrun : (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1 s cap).eval
      (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1 s cap).entry (used ++ rest2) =
      .ok (out, rest)) :
    True := trivial

-- 34. Custom non-standard HAppend instance -> restricted
def bogusHAppend : HAppend (Cursor pureSignature) (Cursor pureSignature) (Cursor pureSignature) where
  hAppend _ r := r

theorem t_bodyrun_custom_append (s : parse.Input) (cap : inductive.generate_nested.closure_1)
    (used rest : Cursor pureSignature) (out)
    (_hrun : (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1 s cap).eval
      (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1 s cap).entry
      (@HAppend.hAppend _ _ _ bogusHAppend used rest) =
      .ok (out, rest)) :
    True := trivial

-- 35. MBody.evalWith must NOT allow `used ++ rest` prefix exception -> restricted
theorem t_mbody_prefix_rejected (s : parse.Input) (cap : inductive.generate_nested.closure_1)
    (calls : (i : Unit) → Unit → Cursor pureSignature → Result (Unit × Cursor pureSignature))
    (used rest : Cursor pureSignature) (out)
    (_hrun : (MBody.ofBody (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1 s cap)).evalWith
      calls
      (MBody.ofBody (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1 s cap)).entry
      (used ++ rest) = .ok (out, rest)) :
    True := trivial

end CallbackTests
'''

DECLS = [
    "CallbackTests.t_direct_indexed",
    "CallbackTests.t_indexed_cb",
    "CallbackTests.t_indexed_unresolved",
    "CallbackTests.t_save_decls_callback_bridge",
    "CallbackTests.t_hgenRun",
    "CallbackTests.t_composite",
    "CallbackTests.t_wrapper_def",
    "CallbackTests.t_struct_field",
    "CallbackTests.t_noncb_struct",
    "CallbackTests.t_deep_conj",
    "CallbackTests.t_body_bind",
    "CallbackTests.t_param_body",
    "CallbackTests.t_var_result",
    "CallbackTests.t_under_or",
    "CallbackTests.t_top_exists",
    "CallbackTests.t_source_eq_only",
    "CallbackTests.t_restricted_const",
    "CallbackTests.t_restricted_repeat",
    "CallbackTests.t_restricted_ok_ret",
    "CallbackTests.t_restricted_same_state",
    "CallbackTests.t_restricted_fin_arg",
    "CallbackTests.t_unrestricted_prod_unit",
    "CallbackTests.t_split_fixed_payload",
    "Layered.Stateful.declare_axiom_armP",
    "CallbackTests.t_concl_conj_cb",
    "CallbackTests.t_concl_exists_wrapped_cb",
    "CallbackTests.t_concl_iff_cb",
    "CallbackTests.t_concl_iff_witness_silent",
    "CallbackTests.t_concl_witness_silent",
    "CallbackTests.t_concl_data_ante_silent",
    "CallbackTests.t_restricted_nil_rem",
    "CallbackTests.t_restricted_non_entry",
    "CallbackTests.t_restricted_shaped_cursor",
    "CallbackTests.t_bodyrun_unrestricted",
    "CallbackTests.t_bodyrun_wrong_tail",
    "CallbackTests.t_bodyrun_custom_append",
    "CallbackTests.t_mbody_prefix_rejected",
]

LEAN_PROOFSHAPE_TESTS = r'''
namespace Leap.Host.Transfer.ScannerTests

open Aeneas Aeneas.Std Result Kernel
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.Refinement.Terms

axiom _root_.ScannerTestSrc.fake_src_fin : Fin 3 → Result Unit
def _root_.Leap.Host.Twin.Body.ScannerTests.takeFin (_n : Fin 3) : Body pureSignature Unit :=
  Body.lift (.ok ())

-- 1. Unrestricted specialised Map.get (static type/dict args set aside)
theorem ps_unrestricted_spec {own : Option Leap.EndStatement.InputId} {m : storage.Map U32 U32} {key : U32}
    {q rest : Cursor pureSignature} {o : Option U32}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.storage.Map.get.U32_EqU32_Blanket_PairU32U32 m key).eval
      (Twin.Body.Kernel.storage.Map.get.U32_EqU32_Blanket_PairU32U32 m key).entry q = .ok (o, rest)) :
    storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket U32) PairU32U32.Insts.Leap_kernelStoragePageRecord m key = .ok o :=
  Leap.Host.Accessors.mapGet_U32_EqU32_Blanket_PairU32U32 hq h

-- 2. Restricted-only (fixed `true` in both Twin and source)
theorem ps_restricted_const {s : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {o : Option Leap.EndStatement.InputId} {q rest : Cursor pureSignature} {out : Option U32 × scope_backend.Storage}
    (_wf : TermStoreWF s)
    (_hq : AllReplies (LegalReply pureClosures o) q)
    (_run : (Twin.Body.Kernel.scope_backend.Storage.node s node leaf true).eval
      (Twin.Body.Kernel.scope_backend.Storage.node s node leaf true).entry q = .ok (out, rest)) :
    s.node node leaf true = .ok out := sorry

-- 3. Swapped source arguments (`leaf flag` vs `flag leaf` -> mismatch)
theorem ps_swapped_args {s : scope_backend.Storage} {node : expr_ast.Node} {leaf flag : Bool}
    {o : Option Leap.EndStatement.InputId} {q rest : Cursor pureSignature} {out : Option U32 × scope_backend.Storage}
    (_wf : TermStoreWF s)
    (_hq : AllReplies (LegalReply pureClosures o) q)
    (_run : (Twin.Body.Kernel.scope_backend.Storage.node s node leaf flag).eval
      (Twin.Body.Kernel.scope_backend.Storage.node s node leaf flag).entry q = .ok (out, rest)) :
    s.node node flag leaf = .ok out := sorry

-- 4. Different fixed value between Twin and source (`true` vs `false` -> mismatch)
theorem ps_mismatched_const {s : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {o : Option Leap.EndStatement.InputId} {q rest : Cursor pureSignature} {out : Option U32 × scope_backend.Storage}
    (_wf : TermStoreWF s)
    (_hq : AllReplies (LegalReply pureClosures o) q)
    (_run : (Twin.Body.Kernel.scope_backend.Storage.node s node leaf true).eval
      (Twin.Body.Kernel.scope_backend.Storage.node s node leaf true).entry q = .ok (out, rest)) :
    s.node node leaf false = .ok out := sorry

-- 5. .Ok-only returned value -> restricted
theorem ps_ok_only_ret {s : parse.Input} {d : declaration.Declaration}
    {o : Option Leap.EndStatement.InputId} {q rest : Cursor pureSignature} {s' : parse.Input}
    (_hq : AllReplies (LegalReply pureClosures o) q)
    (_run : (Twin.Body.Kernel.declaration.Input.declare_inner s d).eval
      (Twin.Body.Kernel.declaration.Input.declare_inner s d).entry q = .ok ((.Ok (), s'), rest)) :
    declaration.Input.declare_inner s d = .ok (.Ok (), s') := sorry

-- 6. Unchanged-state returned value -> restricted (common distinctness set)
theorem ps_same_state_ret {s : scope_backend.Storage} {node : expr_ast.Node} {leaf flag : Bool}
    {o : Option Leap.EndStatement.InputId} {q rest : Cursor pureSignature} {res : Option U32}
    (_wf : TermStoreWF s)
    (_hq : AllReplies (LegalReply pureClosures o) q)
    (_run : (Twin.Body.Kernel.scope_backend.Storage.node s node leaf flag).eval
      (Twin.Body.Kernel.scope_backend.Storage.node s node leaf flag).entry q = .ok ((res, s), rest)) :
    s.node node leaf flag = .ok (res, s) := sorry

-- 7. Hypothesis-pinned variable stays `conditional` (never `clean`)
theorem ps_hyp_pinned {s : scope_backend.Storage} {node : expr_ast.Node} {leaf flag : Bool}
    {o : Option Leap.EndStatement.InputId} {q rest : Cursor pureSignature} {out : Option U32 × scope_backend.Storage}
    (_wf : TermStoreWF s) (_hpin : flag = true)
    (_hq : AllReplies (LegalReply pureClosures o) q)
    (_run : (Twin.Body.Kernel.scope_backend.Storage.node s node leaf flag).eval
      (Twin.Body.Kernel.scope_backend.Storage.node s node leaf flag).entry q = .ok (out, rest)) :
    s.node node leaf flag = .ok out := sorry

-- 8. Fin.mk argument stays `restricted`
theorem ps_fin_arg {i : Nat} {o : Option Leap.EndStatement.InputId}
    {q rest : Cursor pureSignature} {out : Unit}
    (_hq : AllReplies (LegalReply pureClosures o) q)
    (_run : (Twin.Body.ScannerTests.takeFin ⟨i % 3, Nat.mod_lt i (by decide)⟩).eval
      (Twin.Body.ScannerTests.takeFin ⟨i % 3, Nat.mod_lt i (by decide)⟩).entry q = .ok (out, rest)) :
    ScannerTestSrc.fake_src_fin ⟨i % 3, Nat.mod_lt i (by decide)⟩ = .ok out := sorry

-- 9. Stuck-match wrapper selecting Twin.Storage.node at `true` and lifting source at `false` -> mismatch (fail closed)
noncomputable def stuckNodeWrapper (s : scope_backend.Storage) (node : expr_ast.Node)
    (leaf flag : Bool) : Body pureSignature (Option U32 × scope_backend.Storage) :=
  if flag then
    Twin.Body.Kernel.scope_backend.Storage.node s node leaf true
  else
    Body.lift (s.node node leaf flag)

theorem ps_stuck_match_wrapper {s : scope_backend.Storage} {node : expr_ast.Node} {leaf flag : Bool}
    {o : Option Leap.EndStatement.InputId} {q rest : Cursor pureSignature}
    {out : Option U32 × scope_backend.Storage}
    (_wf : TermStoreWF s)
    (_hq : AllReplies (LegalReply pureClosures o) q)
    (_run : (stuckNodeWrapper s node leaf flag).eval
      (stuckNodeWrapper s node leaf flag).entry q = .ok (out, rest)) :
    s.node node leaf flag = .ok out := sorry

-- 10. Remainder fixed to `[]` -> restricted (Fable #2)
theorem ps_nil_rem {own : Option Leap.EndStatement.InputId} {m : storage.Map U32 U32} {key : U32}
    {q : Cursor pureSignature} {o : Option U32}
    (_hq : AllReplies (LegalReply pureClosures own) q)
    (_h : (Twin.Body.Kernel.storage.Map.get.U32_EqU32_Blanket_PairU32U32 m key).eval
      (Twin.Body.Kernel.storage.Map.get.U32_EqU32_Blanket_PairU32U32 m key).entry q = .ok (o, [])) :
    storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket U32) PairU32U32.Insts.Leap_kernelStoragePageRecord m key = .ok o := sorry

-- 11. Non-entry frame -> mismatch (Fable #2)
theorem ps_non_entry_frame {own : Option Leap.EndStatement.InputId} {m : storage.Map U32 U32} {key : U32}
    {f : (Twin.Body.Kernel.storage.Map.get.U32_EqU32_Blanket_PairU32U32 m key).Frame}
    {q rest : Cursor pureSignature} {o : Option U32}
    (_hq : AllReplies (LegalReply pureClosures own) q)
    (_h : (Twin.Body.Kernel.storage.Map.get.U32_EqU32_Blanket_PairU32U32 m key).eval
      f q = .ok (o, rest)) :
    storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket U32) PairU32U32.Insts.Leap_kernelStoragePageRecord m key = .ok o := sorry

-- 12. Shaped entry cursor (`r :: q`) -> restricted (Fable #2)
theorem ps_shaped_cursor {own : Option Leap.EndStatement.InputId} {m : storage.Map U32 U32} {key : U32}
    {r : ReplyAt pureSignature} {q rest : Cursor pureSignature} {o : Option U32}
    (_hq : AllReplies (LegalReply pureClosures own) (r :: q : Cursor pureSignature))
    (_h : (Twin.Body.Kernel.storage.Map.get.U32_EqU32_Blanket_PairU32U32 m key).eval
      (Twin.Body.Kernel.storage.Map.get.U32_EqU32_Blanket_PairU32U32 m key).entry
      (r :: q : Cursor pureSignature) = .ok (o, rest)) :
    storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket U32) PairU32U32.Insts.Leap_kernelStoragePageRecord m key = .ok o := sorry

-- 13. Positive BodyRun (`used ++ rest` with standard List.append) -> unrestricted
theorem ps_bodyrun_unrestricted {own : Option Leap.EndStatement.InputId} {m : storage.Map U32 U32} {key : U32}
    {used rest : Cursor pureSignature} {o : Option U32}
    (_hq : AllReplies (LegalReply pureClosures own) (used ++ rest : Cursor pureSignature))
    (_h : (Twin.Body.Kernel.storage.Map.get.U32_EqU32_Blanket_PairU32U32 m key).eval
      (Twin.Body.Kernel.storage.Map.get.U32_EqU32_Blanket_PairU32U32 m key).entry
      (used ++ rest : Cursor pureSignature) = .ok (o, rest)) :
    storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket U32) PairU32U32.Insts.Leap_kernelStoragePageRecord m key = .ok o := sorry

-- 14. Wrong tail (`used ++ rest2` with returned `rest`) -> restricted
theorem ps_bodyrun_wrong_tail {own : Option Leap.EndStatement.InputId} {m : storage.Map U32 U32} {key : U32}
    {used rest rest2 : Cursor pureSignature} {o : Option U32}
    (_hq : AllReplies (LegalReply pureClosures own) (used ++ rest2 : Cursor pureSignature))
    (_h : (Twin.Body.Kernel.storage.Map.get.U32_EqU32_Blanket_PairU32U32 m key).eval
      (Twin.Body.Kernel.storage.Map.get.U32_EqU32_Blanket_PairU32U32 m key).entry
      (used ++ rest2 : Cursor pureSignature) = .ok (o, rest)) :
    storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket U32) PairU32U32.Insts.Leap_kernelStoragePageRecord m key = .ok o := sorry

-- 15. Custom non-standard HAppend instance -> restricted
def psBogusHAppend : HAppend (Cursor pureSignature) (Cursor pureSignature) (Cursor pureSignature) where
  hAppend _ r := r

theorem ps_bodyrun_custom_append {own : Option Leap.EndStatement.InputId} {m : storage.Map U32 U32} {key : U32}
    {used rest : Cursor pureSignature} {o : Option U32}
    (_hq : AllReplies (LegalReply pureClosures own)
      (@HAppend.hAppend (Cursor pureSignature) (Cursor pureSignature) (Cursor pureSignature) psBogusHAppend used rest))
    (_h : (Twin.Body.Kernel.storage.Map.get.U32_EqU32_Blanket_PairU32U32 m key).eval
      (Twin.Body.Kernel.storage.Map.get.U32_EqU32_Blanket_PairU32U32 m key).entry
      (@HAppend.hAppend (Cursor pureSignature) (Cursor pureSignature) (Cursor pureSignature) psBogusHAppend used rest) = .ok (o, rest)) :
    storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket U32) PairU32U32.Insts.Leap_kernelStoragePageRecord m key = .ok o := sorry

end Leap.Host.Transfer.ScannerTests

run_cmd do
  let env ← Lean.getEnv
  let testNames := #[
    `Leap.Host.Transfer.ScannerTests.ps_unrestricted_spec,
    `Leap.Host.Transfer.ScannerTests.ps_restricted_const,
    `Leap.Host.Transfer.ScannerTests.ps_swapped_args,
    `Leap.Host.Transfer.ScannerTests.ps_mismatched_const,
    `Leap.Host.Transfer.ScannerTests.ps_ok_only_ret,
    `Leap.Host.Transfer.ScannerTests.ps_same_state_ret,
    `Leap.Host.Transfer.ScannerTests.ps_hyp_pinned,
    `Leap.Host.Transfer.ScannerTests.ps_fin_arg,
    `Leap.Host.Transfer.ScannerTests.ps_stuck_match_wrapper,
    `Leap.Host.Transfer.ScannerTests.ps_nil_rem,
    `Leap.Host.Transfer.ScannerTests.ps_non_entry_frame,
    `Leap.Host.Transfer.ScannerTests.ps_shaped_cursor,
    `Leap.Host.Transfer.ScannerTests.ps_bodyrun_unrestricted,
    `Leap.Host.Transfer.ScannerTests.ps_bodyrun_wrong_tail,
    `Leap.Host.Transfer.ScannerTests.ps_bodyrun_custom_append
  ]
  for declName in testNames do
    let some (.thmInfo thm) := env.find? declName | throwError "missing {declName}"
    let (pairs, covers) ← Lean.Elab.Command.liftTermElabM (TransferInventory.proofShape env thm.type)
    let shapes := String.intercalate "," (pairs.toList.map fun (_, _, s) => s)
    Lean.logInfo m!"PSTEST\t{declName}\t{covers}\t{shapes}"
'''


def test_run_contracts():
    with tempfile.TemporaryDirectory(prefix="leap-cb-test-") as td:
        tdp = Path(td)
        probe = tdp / "TestProbe.lean"
        decls_file = tdp / "decls.txt"
        rc_body = "\n".join(
            line for line in (HERE / "RunContracts.lean").read_text().splitlines()
            if not line.startswith("import ")
        )
        probe.write_text(LEAN_RUN_CONTRACT_TESTS + "\n" + rc_body + "\n")
        decls_file.write_text("\n".join(DECLS) + "\n")
        res = subprocess.run(
            ["lake", "env", "lean", "-DmaxHeartbeats=20000", str(probe)],
            cwd=REFINEMENT_DIR,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            env={**os.environ, "LEAP_RUN_CONTRACT_DECLARATIONS": str(decls_file)},
        )
        if res.returncode != 0:
            print("RUN_CONTRACTS LEAN FAILED:", res.returncode)
            print(res.stdout)
            sys.exit(1)

    results = {}
    for line in res.stdout.splitlines():
        if line.startswith("CONTRACT\t"):
            name, status, axioms, runs, callbacks = json.loads(line.split("\t", 1)[1])
            results[name] = (status, axioms, runs, callbacks)

    for d in DECLS:
        st, _, runs, cbs = results[d]
        r_preview = runs[0] if runs else None
        c_preview = cbs[0] if cbs else None
        print(f"TEST\t{d}\t{st}\truns={len(runs)}({r_preview})\tcbs={len(cbs)}({c_preview})")

    aux = "Leap.Host.Twin.Body.Kernel.inductive.generate_auxiliary"
    inner = "Leap.Host.Twin.Body.Kernel.inductive.generate_inner"
    saved = "Leap.Host.Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1"
    node = "Leap.Host.Twin.Body.Kernel.scope_backend.Storage.node"
    decl_inner = "Leap.Host.Twin.Body.Kernel.declaration.Input.declare_inner"

    assert len(results["CallbackTests.t_direct_indexed"][2]) == 147
    assert all(m == "indexed" and sh == "unrestricted" for _, m, sh, _ in results["CallbackTests.t_direct_indexed"][2])
    assert results["CallbackTests.t_direct_indexed"][3] == []

    assert results["CallbackTests.t_indexed_cb"][2] == []
    assert len(results["CallbackTests.t_indexed_cb"][3]) == 147
    assert all(m == "indexed-callback" for _, m in results["CallbackTests.t_indexed_cb"][3])

    assert results["CallbackTests.t_indexed_unresolved"][2] == []
    assert results["CallbackTests.t_indexed_unresolved"][3] == [
        ["Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members", "indexed-unresolved"]
    ]

    assert results["CallbackTests.t_save_decls_callback_bridge"][2] == [[saved, "direct", "unrestricted", None]]
    assert results["CallbackTests.t_save_decls_callback_bridge"][3] == [[aux, "callback"]]

    assert results["CallbackTests.t_hgenRun"][2] == []
    assert results["CallbackTests.t_hgenRun"][3] == [[inner, "callback"]]

    assert results["CallbackTests.t_composite"][2] == [[saved, "direct", "unrestricted", None]]
    assert results["CallbackTests.t_composite"][3] == []

    assert results["CallbackTests.t_wrapper_def"][2] == []
    assert results["CallbackTests.t_wrapper_def"][3] == [[aux, "callback"]]

    assert results["CallbackTests.t_struct_field"][2] == []
    assert results["CallbackTests.t_struct_field"][3] == [[aux, "callback"]]

    assert results["CallbackTests.t_noncb_struct"][2] == []
    assert results["CallbackTests.t_noncb_struct"][3] == []

    assert results["CallbackTests.t_deep_conj"][2] == []
    assert results["CallbackTests.t_deep_conj"][3] == [[aux, "callback"]]

    assert results["CallbackTests.t_body_bind"][2] == []
    assert results["CallbackTests.t_body_bind"][3] == [["Leap.Host.Occurrence.Body.bind", "callback-unresolved"]]

    assert results["CallbackTests.t_param_body"][2] == []
    assert results["CallbackTests.t_param_body"][3] == [["[anonymous]", "callback-unresolved"]]

    assert results["CallbackTests.t_var_result"][2] == []
    assert results["CallbackTests.t_var_result"][3] == [[aux, "callback"]]

    assert results["CallbackTests.t_under_or"][2] == []
    assert results["CallbackTests.t_under_or"][3] == [[aux, "callback"]]

    assert results["CallbackTests.t_top_exists"][2] == []
    assert results["CallbackTests.t_top_exists"][3] == [[aux, "callback"]]

    assert results["CallbackTests.t_source_eq_only"][2] == []
    assert results["CallbackTests.t_source_eq_only"][3] == []

    # Restricted-run & constructor-split tests
    rc_const = results["CallbackTests.t_restricted_const"][2]
    assert len(rc_const) == 1 and rc_const[0][0] == node and rc_const[0][2] == "split"
    assert rc_const[0][3]["inductive"] == "Bool" and rc_const[0][3]["ctor"] == "Bool.true"

    assert results["CallbackTests.t_restricted_repeat"][2] == [[node, "direct", "restricted", None]]
    assert results["CallbackTests.t_restricted_ok_ret"][2] == [[decl_inner, "direct", "restricted", None]]
    assert results["CallbackTests.t_restricted_same_state"][2] == [[node, "direct", "restricted", None]]
    assert results["CallbackTests.t_restricted_fin_arg"][2] == [["Leap.Host.Twin.Body.Test.takeFin", "direct", "restricted", None]]
    assert results["CallbackTests.t_unrestricted_prod_unit"][2] == [["Leap.Host.Twin.Body.Test.takePairUnit", "direct", "unrestricted", None]]
    assert results["CallbackTests.t_split_fixed_payload"][2] == [[decl_inner, "direct", "restricted", None]]

    arm = results["Layered.Stateful.declare_axiom_armP"][2]
    assert len(arm) == 1 and arm[0][0] == decl_inner and arm[0][2] == "split"
    assert arm[0][3]["pos"] == 1 and len(arm[0][3]["all_ctors"]) == 7

    # Conclusion-antecedent callback tests
    assert results["CallbackTests.t_concl_conj_cb"][2] == []
    assert results["CallbackTests.t_concl_conj_cb"][3] == [[aux, "callback"]]

    assert results["CallbackTests.t_concl_exists_wrapped_cb"][2] == []
    assert results["CallbackTests.t_concl_exists_wrapped_cb"][3] == [[aux, "callback"]]

    assert results["CallbackTests.t_concl_iff_cb"][2] == []
    assert results["CallbackTests.t_concl_iff_cb"][3] == [[aux, "callback"]]

    assert results["CallbackTests.t_concl_iff_witness_silent"][2] == []
    assert results["CallbackTests.t_concl_iff_witness_silent"][3] == []

    assert results["CallbackTests.t_concl_witness_silent"][2] == []
    assert results["CallbackTests.t_concl_witness_silent"][3] == []

    assert results["CallbackTests.t_concl_data_ante_silent"][2] == []
    assert results["CallbackTests.t_concl_data_ante_silent"][3] == []

    assert results["CallbackTests.t_restricted_nil_rem"][2] == [[saved, "direct", "restricted", None]]
    assert results["CallbackTests.t_restricted_non_entry"][2] == [[saved, "direct", "restricted", None]]
    assert results["CallbackTests.t_restricted_shaped_cursor"][2] == [[saved, "direct", "restricted", None]]
    assert results["CallbackTests.t_bodyrun_unrestricted"][2] == [[saved, "direct", "unrestricted", None]]
    assert results["CallbackTests.t_bodyrun_wrong_tail"][2] == [[saved, "direct", "restricted", None]]
    assert results["CallbackTests.t_bodyrun_custom_append"][2] == [[saved, "direct", "restricted", None]]
    assert results["CallbackTests.t_mbody_prefix_rejected"][2] == [[saved, "direct", "restricted", None]]

    print(f"ALL {len(DECLS)} RUN_CONTRACTS TESTS PASSED!")


def test_proof_shape():
    with tempfile.TemporaryDirectory(prefix="leap-ps-test-") as td:
        tdp = Path(td)
        probe = tdp / "ProofShapeProbe.lean"
        ti_src = (HERE / "TransferInventory.lean").read_text()
        # Strip trailing run_cmd blocks so we run only our targeted proofShape tests
        cut = ti_src.index("end TransferInventory") + len("end TransferInventory")
        ti_lib = ti_src[:cut]
        # Make proofShape accessible from our test block by removing `private ` on proofShape
        ti_lib = ti_lib.replace("private def proofShape", "def proofShape")
        probe.write_text(ti_lib + "\n" + LEAN_PROOFSHAPE_TESTS + "\n")
        res = subprocess.run(
            ["lake", "env", "lean", "-DmaxHeartbeats=20000", str(probe)],
            cwd=REFINEMENT_DIR,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        if res.returncode != 0:
            print("PROOF_SHAPE LEAN FAILED:", res.returncode)
            print(res.stdout)
            sys.exit(1)

    got = {}
    for line in res.stdout.splitlines():
        if line.startswith("PSTEST\t"):
            _, name, covers, shapes = line.split("\t")
            got[name] = (covers == "true", shapes)
            print(line)

    pfx = "Leap.Host.Transfer.ScannerTests."
    assert got[pfx + "ps_unrestricted_spec"] == (True, "unrestricted")
    assert got[pfx + "ps_restricted_const"] == (True, "restricted")
    assert got[pfx + "ps_swapped_args"] == (True, "mismatch")
    assert got[pfx + "ps_mismatched_const"] == (True, "mismatch")
    assert got[pfx + "ps_ok_only_ret"] == (True, "restricted")
    assert got[pfx + "ps_same_state_ret"] == (True, "restricted")
    assert got[pfx + "ps_hyp_pinned"] == (False, "unrestricted")
    assert got[pfx + "ps_fin_arg"] == (True, "restricted")
    assert got[pfx + "ps_stuck_match_wrapper"] == (True, "mismatch")
    assert got[pfx + "ps_nil_rem"] == (True, "restricted")
    assert got[pfx + "ps_non_entry_frame"] == (True, "mismatch")
    assert got[pfx + "ps_shaped_cursor"] == (True, "restricted")
    assert got[pfx + "ps_bodyrun_unrestricted"] == (True, "unrestricted")
    assert got[pfx + "ps_bodyrun_wrong_tail"] == (True, "restricted")
    assert got[pfx + "ps_bodyrun_custom_append"] == (True, "restricted")
    print(f"ALL {len(got)} PROOF_SHAPE TESTS PASSED!")


def test_restrictions_and_splits_python():
    def run_restr(toml_text, bodies, proved, indexed, roots=None, borrows=None):
        with tempfile.TemporaryDirectory(prefix="leap-restr-test-") as td:
            p = Path(td) / "r.toml"
            p.write_text(toml_text)
            buf = io.StringIO()
            with redirect_stdout(buf):
                acc, inv = check_restriction_mapping(
                    roots or set(), bodies, set(bodies.keys()), indexed, proved, borrows or set(), path=p
                )
            return acc, inv, buf.getvalue()

    # 1. Valid record when all callers are proved
    bodies = {
        "B": Body(calls=set()),
        "C1": Body(calls={"B"}),
        "C2": Body(calls={"B"}),
    }
    indexed = {"B": [Equation("th_B", "transfer", "clean", "restricted", ("B",), ("B",))]}
    toml = '[restrictions."B"]\ntheorem = "th_B"\nrestriction = "arg=true"\ncallers = ["C1", "C2"]\n'
    acc, inv, out = run_restr(toml, bodies, {"C1", "C2"}, indexed)
    assert "B" in acc and not inv and "call-sites:reviewed" in out

    # 2. One uncovered caller -> stays open (not accepted, not schema-invalid)
    acc, inv, out = run_restr(toml, bodies, {"C1"}, indexed)
    assert "B" not in acc and not inv and "\topen\t" in out

    # 3. Unlisted caller -> invalid
    bodies3 = {**bodies, "C3": Body(calls={"B"})}
    acc, inv, out = run_restr(toml, bodies3, {"C1", "C2", "C3"}, indexed)
    assert "B" not in acc and "B" in inv and "unlisted-caller" in out

    # 4. ENTRY reachability -> invalid
    bodies4 = {**bodies, "M": Body(entries={"B"})}
    acc, inv, out = run_restr(toml, bodies4, {"C1", "C2"}, indexed)
    assert "B" not in acc and "B" in inv and "entry-reachable" in out

    # 5. Mismatch theorem cannot be cured by a caller record
    indexed_mm = {"B": [Equation("th_B", "transfer", "clean", "mismatch", ("B",), ("B",))]}
    acc, inv, out = run_restr(toml, bodies, {"C1", "C2"}, indexed_mm)
    assert "B" not in acc and "B" in inv and "invalid-theorem" in out

    # 6. Cycle of two restriction records -> invalid (`cycle`)
    bodies_cyc = {"A": Body(calls={"B"}), "B": Body(calls={"A"})}
    idx_cyc = {
        "A": [Equation("th_A", "transfer", "clean", "restricted", ("A",), ("A",))],
        "B": [Equation("th_B", "transfer", "clean", "restricted", ("B",), ("B",))],
    }
    toml_cyc = (
        '[restrictions."A"]\ntheorem = "th_A"\nrestriction = "r"\ncallers = ["B"]\n'
        '[restrictions."B"]\ntheorem = "th_B"\nrestriction = "r"\ncallers = ["A"]\n'
    )
    acc, inv, out = run_restr(toml_cyc, bodies_cyc, set(), idx_cyc)
    assert not acc and inv == {"A", "B"} and "\tcycle\t" in out

    # 7. other_site_contracts split completeness & stale annotation
    sp_true = {"pos": 1, "inductive": "Bool", "ctor": "Bool.true", "all_ctors": ["Bool.false", "Bool.true"]}
    sp_false = {"pos": 1, "inductive": "Bool", "ctor": "Bool.false", "all_ctors": ["Bool.false", "Bool.true"]}
    checks = {
        "th_true": ("checked", [], [["B", "direct", "split", sp_true]], []),
        "th_false": ("checked", [], [["B", "direct", "split", sp_false]], []),
        "th_unr": ("checked", [], [["B", "direct", "unrestricted", None]], []),
    }
    buf = io.StringIO()
    with redirect_stdout(buf):
        st1, info1 = check_item("B", {"theorem": "th_true", "restriction": "true arm"}, checks, {"B": [("direct", "split", sp_true)]}, lambda x: x)
        st2, info2 = check_item("B", {"theorem": "th_false", "restriction": "false arm"}, checks, {"B": [("direct", "split", sp_false)]}, lambda x: x)
        st_stale, _ = check_item("B", {"theorem": "th_unr", "restriction": "unneeded"}, checks, {"B": [("direct", "unrestricted", None)]}, lambda x: x)
        assert st1 == "statement-split-arm" and st2 == "statement-split-arm"
        assert st_stale == "stale-restriction"
        assert split_complete_for_body("B", [info1, info2], False) is True
        assert split_complete_for_body("B", [info1], False) is False  # incomplete split!
        assert split_complete_for_body("B", [info1, info2], True) is False  # stale annotation blocks

    # 8. report_borrow_callers must not mark restricted-only or mismatched callers as exact
    bc_bodies = {
        "BOUND": Body(calls=set(), sites={"arcGetMut"}),
        "C_RESTR": Body(calls={"BOUND"}, sites={"arcGetMut"}),
        "C_MISM": Body(calls={"BOUND"}, sites={"arcGetMut"}),
        "C_CLEAN": Body(calls={"BOUND"}, sites={"arcGetMut"}),
    }
    bc_sites = {k: {"arcGetMut"} for k in bc_bodies}
    bc_indexed = {
        "C_RESTR": [Equation("th_r", "transfer", "clean", "restricted", ("C_RESTR",), ("C_RESTR",))],
        "C_MISM": [Equation("th_m", "transfer", "clean", "mismatch", ("C_MISM",), ("C_MISM",))],
        "C_CLEAN": [Equation("th_c", "transfer", "clean", "unrestricted", ("C_CLEAN",), ("C_CLEAN",))],
    }
    buf = io.StringIO()
    with redirect_stdout(buf):
        report_borrow_callers(bc_bodies, bc_sites, bc_indexed, {"BOUND": {"row": 4}})
    bc_out = buf.getvalue()
    assert "BORROW_CALLER\tBOUND\tC_RESTR\ttransfer\tcandidate\n" in bc_out
    assert "BORROW_CALLER\tBOUND\tC_MISM\ttransfer\tcandidate\n" in bc_out
    assert "BORROW_CALLER\tBOUND\tC_CLEAN\ttransfer\texact\tth_c\n" in bc_out

    print("ALL PYTHON RESTRICTION & SPLIT TESTS PASSED!")


def main():
    test_run_contracts()
    test_proof_shape()
    test_restrictions_and_splits_python()


if __name__ == "__main__":
    main()
