module

public import LeapRefinement.Image.Install
public import LeapRefinement.Transfer.Twin.EnvInstallM4
public import LeapRefinement.Transfer.Twin.NbeStore

/-! Source equations for the metadata install of an inductive block (m3-inductive §1.7, S7). -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms
open Leap.EndStatement Leap.Statement Leap.Host Leap.Host.Accessors Leap.Host.Occurrence Leap.Host.PureRun

namespace Leap.Host.Transfer

private theorem put_decls_flat {ev ev' : env.Environment} {d : alloc.sync.Arc env.Decl}
    (h : env.Environment.put ev d = .ok ev') : ev'.decls.flat = ev.decls.flat := by
  unfold env.Environment.put at h
  split at h
  · obtain ⟨⟨m1, back⟩, hdm, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
    obtain ⟨m2, hins, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold env.Environment.decls_mut at hdm
    obtain ⟨⟨i, i1⟩, _, hdm⟩ := bind_eq_ok hdm
    obtain ⟨⟨m0, mb⟩, hmm, hdm⟩ := bind_eq_ok hdm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hdm)
    unfold alloc.sync.Arc.make_mut at hmm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmm)
    exact Leap.Image.map_insert_flat hins
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨m1, back⟩, hdm, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
    obtain ⟨m2, hins, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold env.Environment.decls_mut at hdm
    obtain ⟨⟨i, i1⟩, _, hdm⟩ := bind_eq_ok hdm
    obtain ⟨⟨m0, mb⟩, hmm, hdm⟩ := bind_eq_ok hdm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hdm)
    unfold alloc.sync.Arc.make_mut at hmm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmm)
    exact Leap.Image.map_insert_flat hins

/-- `inductive::replace` (`inductive.rs:2173-2175`): a legal twin run gives the source's result. -/
theorem inductive.replace_src {input out : parse.Input} {d : env.Decl}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (declMap : ∀ fm, input.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.replace input d).eval
      (Leap.Host.Twin.Body.Kernel.inductive.replace input d).entry q = .ok (out, rest)) :
    inductive.replace input d = .ok out := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.replace.eq_body] at h
  obtain ⟨a, ha, h⟩ := body_bind_lift_ok h
  obtain ⟨e, mid, putRun, h⟩ := body_bind_ok h
  have putEq := env.Environment.put_src declMap legal putRun
  unfold inductive.replace
  rw [ha, bind_ok, putEq, bind_ok]
  exact (body_lift_ok h).1

private theorem replace_decls_flat {input out : parse.Input} {d : env.Decl}
    (h : inductive.replace input d = .ok out) : out.env.decls.flat = input.env.decls.flat := by
  unfold inductive.replace at h
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h
  obtain ⟨e, put, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact put_decls_flat put

/-- `install_inductive_metadata_loop`: a legal twin run gives the source's result. -/
theorem inductive.install_inductive_metadata_loop_src
    {iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32)}
    {input out : parse.Input} {recursive reflexive : Bool} {nested : Usize} {result : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (declMap : ∀ fm, input.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.install_inductive_metadata_loop iter input recursive reflexive
      nested result).eval
      (Leap.Host.Twin.Body.Kernel.inductive.install_inductive_metadata_loop iter input recursive reflexive
        nested result).entry q = .ok (out, rest)) :
    inductive.install_inductive_metadata_loop iter input recursive reflexive nested result = .ok out := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.install_inductive_metadata_loop.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32) ×
        parse.Input × Bool × Bool × Usize × U32)
      (q : Cursor pureSignature) (w : parse.Input) (mid : Cursor pureSignature) =>
      (∃ used, q = used ++ mid) ∧
        ((∀ fm, p.2.1.env.decls.deref.flat = some fm →
          FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries) →
          AllReplies (LegalReply pureClosures own) q →
          inductive.install_inductive_metadata_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 = .ok w)) _
    ?_ () (iter, input, recursive, reflexive, nested, result) q out rest h).2 declMap legal
  intro _ ⟨it, inp, rc, rf, ns, res⟩ callCore hcall q0 w0 mid0 hrun
  obtain ⟨u0, hu0⟩ := member_prefix
    (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
  refine ⟨⟨u0, hu0⟩, ?_⟩
  intro flat legal
  dsimp only at flat hrun ⊢
  rw [inductive.install_inductive_metadata_loop]
  obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
  rw [hnext, bind_ok]
  cases o with
  | none =>
    exact (MBody.evalWith_lift_ok hrun).1
  | some p =>
    obtain ⟨ind, index⟩ := p
    dsimp only at hrun ⊢
    obtain ⟨d, hd, hrun⟩ := bind_lift_ok hrun
    obtain ⟨v, hv, hrun⟩ := bind_lift_ok hrun
    obtain ⟨v1, hv1, hrun⟩ := bind_lift_ok hrun
    obtain ⟨v2, hv2, hrun⟩ := bind_lift_ok hrun
    obtain ⟨v3, hv3, hrun⟩ := bind_lift_ok hrun
    obtain ⟨a, ha, hrun⟩ := bind_lift_ok hrun
    obtain ⟨inp1, mid1, replaceRun, hrun⟩ := bind_body_ok hrun
    have replaceEq := inductive.replace_src flat legal replaceRun
    have flat1 : ∀ fm, inp1.env.decls.deref.flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries := by
      intro fm hf
      change inp1.env.decls.flat = some fm at hf
      rw [replace_decls_flat replaceEq] at hf
      exact flat fm hf
    obtain ⟨_, pre⟩ := body_prefix _ _ replaceRun
    have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 flat1
      (allReplies_suffix (pre ▸ legal))
    obtain rfl : v2 = v := Result.ok_injective (hv2.symm.trans hv)
    obtain rfl : v3 = v1 := Result.ok_injective (hv3.symm.trans hv1)
    simp only [lift, Result.ok.injEq] at ha
    subst ha
    simp [hd, hv2, hv3, lift, replaceEq]
    exact hrec

/-- `install_inductive_metadata` (`inductive.rs:3813-3847`): a legal twin run gives the source's
result. -/
theorem inductive.install_inductive_metadata_src {input out : parse.Input} {inds : Slice inductive.Ind}
    {recursive reflexive : Bool} {nested : Usize} {result : U32} {indexLevels : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (declMap : ∀ fm, input.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.install_inductive_metadata input inds recursive reflexive nested
      result indexLevels).eval
      (Leap.Host.Twin.Body.Kernel.inductive.install_inductive_metadata input inds recursive reflexive nested
        result indexLevels).entry q = .ok (out, rest)) :
    inductive.install_inductive_metadata input inds recursive reflexive nested result indexLevels = .ok out := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.install_inductive_metadata.eq_body] at h
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  obtain ⟨iter, hiter, h⟩ := body_bind_lift_ok h
  unfold inductive.install_inductive_metadata
  rw [hi, bind_ok, hiter, bind_ok]
  exact inductive.install_inductive_metadata_loop_src declMap legal h


/-- Replay each rule insertion under the declaration-map backing invariant. -/
theorem inductive.install_rules_loop_src {iter : core.slice.iter.Iter env.Decl} {input out : parse.Input}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (declMap : ∀ fm, input.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.install_rules_loop iter input).eval
      (Twin.Body.Kernel.inductive.install_rules_loop iter input).entry q = .ok (out, rest)) :
    inductive.install_rules_loop iter input = .ok out := by
  -- Follow install_inductive_metadata_loop_src with replace_src, replace_decls_flat and body_prefix.
  sorry

/-- Replay rule installation followed by the verdict-preserving store reset. -/
theorem inductive.install_rules_src {input out : parse.Input} {checks checks' : nbe.Store}
    {recs : Slice env.Decl} {own : Option InputId} {q rest : Cursor pureSignature}
    (declMap : ∀ fm, input.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.install_rules input checks recs).eval
      (Twin.Body.Kernel.inductive.install_rules input checks recs).entry q =
        .ok ((out, checks'), rest)) :
    inductive.install_rules input checks recs = .ok (out, checks') := by
  -- Follow install_inductive_metadata_src through install_rules_loop_src.
  -- Unfold reset_keeping_verdicts and use nbe.Store.Insts.CoreDefaultDefault.default_src on its subrun.
  sorry

end Leap.Host.Transfer
