module

public import LeapRefinement.Host.Accessors

/-! Transfer lemmas for the `verified_universe` sources: a twin run on a cursor of legal replies is the source
equation. -/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors

@[expose] public section

namespace Leap.Host.Transfer

/-- `verified_universe.definitely_positive` walks the level tree under `id`, reading each node from the arena.

The spec of the recursive group carries, besides the source equation at the current cursor, the fact that a run
consumes a prefix — without the legality premise, so that the recursive call's prefix is available when the caller
must establish legality of the cursor the call returns at. -/
theorem verified_universe.definitely_positive_src
    {source : Kernel.verified_arena.Arena Kernel.level_ast.Univ} {idv : U32}
    (hw : ArenaWF source) {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_universe.definitely_positive source idv).eval
      (Leap.Host.Twin.Body.Kernel.verified_universe.definitely_positive source idv).entry q = ok (r, rest)) :
    Kernel.verified_universe.definitely_positive source idv = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_universe.definitely_positive.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (ArenaWF source → AllReplies (LegalReply pureClosures own) q →
        Kernel.verified_universe.definitely_positive source idv = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (p : Kernel.verified_arena.Arena Kernel.level_ast.Univ × U32)
        (q : Cursor pureSignature) (w : Bool) (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (ArenaWF p.1 → AllReplies (LegalReply pureClosures own) q →
            Kernel.verified_universe.definitely_positive p.1 p.2 = ok w)) _ ?_ () (source, idv) q r rest h
    intro _ ⟨src, i0⟩ callCore hcall q' w' mid' hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x q0 w0 mid0 hs => (hcall j x q0 w0 mid0 hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro hw' hq'
    dsimp only at hw' hrun ⊢
    rw [Kernel.verified_universe.definitely_positive]
    obtain ⟨i, hi, hrun⟩ := bind_lift_ok hrun
    rw [hi, bind_ok]
    obtain ⟨o, mid1, hu, hrun⟩ := bind_body_ok hrun
    have hu' : verified_arena.Arena.try_get level_ast.Univ.Insts.Leap_kernelStoragePageRecord src i = ok o :=
      arena_try_get_transfer .Univ hw'.base hq' hu
    obtain ⟨pre, hpre1⟩ := body_prefix _ _ hu
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := by
      rw [hpre1] at hq'; exact allReplies_suffix hq'
    cases o with
    | none => simpa only [hi, hu', bind_ok] using (MBody.evalWith_lift_ok hrun).1
    | some node =>
      dsimp only at hrun ⊢
      cases node with
      | Zero => simpa only [hi, hu', bind_ok] using (MBody.evalWith_lift_ok hrun).1
      | Param nm => simpa only [hi, hu', bind_ok] using (MBody.evalWith_lift_ok hrun).1
      | Succ child =>
        dsimp only at hrun ⊢
        by_cases hc : child ≥ i0
        · simpa only [hi, hu', bind_ok, if_pos hc] using (MBody.evalWith_lift_ok hrun).1
        · simpa only [hi, hu', bind_ok, if_neg hc] using (MBody.evalWith_lift_ok hrun).1
      | Max a b =>
        dsimp only at hrun ⊢
        by_cases h1 : a ≥ i0
        · replace hrun := (evalWith_dite_pos h1).symm.trans hrun
          simpa only [hi, hu', bind_ok, if_pos h1] using (MBody.evalWith_lift_ok hrun).1
        · replace hrun := (evalWith_dite_neg h1).symm.trans hrun
          by_cases h2 : b ≥ i0
          · replace hrun := (evalWith_dite_pos h2).symm.trans hrun
            simpa only [hi, hu', bind_ok, if_neg h1, if_pos h2] using (MBody.evalWith_lift_ok hrun).1
          · replace hrun := (evalWith_dite_neg h2).symm.trans hrun
            obtain ⟨left, mid2, hc1, hrun⟩ := bind_call_ok hrun
            have hcA : (∃ used, mid1 = used ++ mid2) ∧
                (ArenaWF src → AllReplies (LegalReply pureClosures own) mid1 →
                  Kernel.verified_universe.definitely_positive src a = ok left) :=
              hcall () (src, a) _ _ _ hc1
            obtain ⟨⟨u2, hu2⟩, hcA'⟩ := hcA
            have hleft' : Kernel.verified_universe.definitely_positive src a = ok left := hcA' hw' hq1
            have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hu2 ▸ hq1)
            by_cases hlt : left = true
            · rw [dif_pos hlt] at hrun
              obtain ⟨right, hright, hrun⟩ := bind_lift_ok hrun
              simpa only [hi, hu', bind_ok, if_neg h1, if_neg h2, hleft', if_pos hlt, hright]
                using (MBody.evalWith_lift_ok hrun).1
            · rw [dif_neg hlt] at hrun
              obtain ⟨right, mid3, hc2, hrun⟩ := bind_call_ok hrun
              have hcB : (∃ used, mid2 = used ++ mid3) ∧
                  (ArenaWF src → AllReplies (LegalReply pureClosures own) mid2 →
                    Kernel.verified_universe.definitely_positive src b = ok right) :=
                hcall () (src, b) _ _ _ hc2
              have hright' : Kernel.verified_universe.definitely_positive src b = ok right := hcB.2 hw' hq2
              simpa only [hi, hu', bind_ok, if_neg h1, if_neg h2, hleft', if_neg hlt, hright']
                using (MBody.evalWith_lift_ok hrun).1
      | IMax a b =>
        dsimp only at hrun ⊢
        by_cases h1 : a ≥ i0
        · replace hrun := (evalWith_dite_pos h1).symm.trans hrun
          simpa only [hi, hu', bind_ok, if_pos h1] using (MBody.evalWith_lift_ok hrun).1
        · replace hrun := (evalWith_dite_neg h1).symm.trans hrun
          by_cases h2 : b ≥ i0
          · replace hrun := (evalWith_dite_pos h2).symm.trans hrun
            simpa only [hi, hu', bind_ok, if_neg h1, if_pos h2] using (MBody.evalWith_lift_ok hrun).1
          · replace hrun := (evalWith_dite_neg h2).symm.trans hrun
            have hc1 : callCore () (src, b) mid1 = ok (w', mid') := MBody.evalWith_call_ok hrun
            have hcC : (∃ used, mid1 = used ++ mid') ∧
                (ArenaWF src → AllReplies (LegalReply pureClosures own) mid1 →
                  Kernel.verified_universe.definitely_positive src b = ok w') :=
              hcall () (src, b) _ _ _ hc1
            simpa only [hi, hu', bind_ok, if_neg h1, if_neg h2] using hcC.2 hw' hq1

  exact key.2 hw hq

/-- `verified_universe.normalize` normalizes the level `id` under `choices`, reading each node from the arena. -/
theorem verified_universe.normalize_src
    {source : Kernel.verified_arena.Arena Kernel.level_ast.Univ} {idv : U32} {choices : Slice (U32 × Bool)}
    (hw : ArenaWF source) {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Option (core.result.Result (alloc.vec.Vec (Option U32 × U32)) U32)}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_universe.normalize source idv choices).eval
      (Leap.Host.Twin.Body.Kernel.verified_universe.normalize source idv choices).entry q = ok (r, rest)) :
    Kernel.verified_universe.normalize source idv choices = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_universe.normalize.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (ArenaWF source → AllReplies (LegalReply pureClosures own) q →
        Kernel.verified_universe.normalize source idv choices = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit)
        (p : Kernel.verified_arena.Arena Kernel.level_ast.Univ × U32 × Slice (U32 × Bool))
        (q : Cursor pureSignature)
        (w : Option (core.result.Result (alloc.vec.Vec (Option U32 × U32)) U32))
        (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (ArenaWF p.1 → AllReplies (LegalReply pureClosures own) q →
            Kernel.verified_universe.normalize p.1 p.2.1 p.2.2 = ok w)) _ ?_ () (source, idv, choices) q r rest h
    intro _ ⟨src, i0, ch⟩ callCore hcall q' w' mid' hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x q0 w0 mid0 hs => (hcall j x q0 w0 mid0 hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro hw' hq'
    dsimp only at hw' hrun ⊢
    rw [Kernel.verified_universe.normalize]
    obtain ⟨i, hi, hrun⟩ := bind_lift_ok hrun
    rw [hi, bind_ok]
    obtain ⟨o, mid1, hu, hrun⟩ := bind_body_ok hrun
    have hu' : verified_arena.Arena.try_get level_ast.Univ.Insts.Leap_kernelStoragePageRecord src i = ok o :=
      arena_try_get_transfer .Univ hw'.base hq' hu
    obtain ⟨pre, hpre1⟩ := body_prefix _ _ hu
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := by
      rw [hpre1] at hq'; exact allReplies_suffix hq'
    cases o with
    | none => simpa only [hi, hu', bind_ok] using (MBody.evalWith_lift_ok hrun).1
    | some node =>
      dsimp only at hrun ⊢
      cases node with
      | Zero => simpa only [hi, hu', bind_ok] using (MBody.evalWith_lift_ok hrun).1
      | Param nm => simpa only [hi, hu', bind_ok] using (MBody.evalWith_lift_ok hrun).1
      | Succ child =>
        dsimp only at hrun ⊢
        by_cases hc : child ≥ i0
        · replace hrun := (evalWith_dite_pos hc).symm.trans hrun
          simpa only [hi, hu', bind_ok, if_pos hc] using (MBody.evalWith_lift_ok hrun).1
        · replace hrun := (evalWith_dite_neg hc).symm.trans hrun
          obtain ⟨x1, mid2, hc1, hrun⟩ := bind_call_ok hrun
          have hcA : (∃ used, mid1 = used ++ mid2) ∧
              (ArenaWF src → AllReplies (LegalReply pureClosures own) mid1 →
                Kernel.verified_universe.normalize src child ch = ok x1) :=
            hcall () (src, child, ch) _ _ _ hc1
          simpa only [hi, hu', bind_ok, if_neg hc, (hcA.2 hw' hq1)]
            using (MBody.evalWith_lift_ok hrun).1
      | Max a b =>
        dsimp only at hrun ⊢
        by_cases h1 : a ≥ i0
        · replace hrun := (evalWith_dite_pos h1).symm.trans hrun
          simpa only [hi, hu', bind_ok, if_pos h1] using (MBody.evalWith_lift_ok hrun).1
        · replace hrun := (evalWith_dite_neg h1).symm.trans hrun
          by_cases h2 : b ≥ i0
          · replace hrun := (evalWith_dite_pos h2).symm.trans hrun
            simpa only [hi, hu', bind_ok, if_neg h1, if_pos h2] using (MBody.evalWith_lift_ok hrun).1
          · replace hrun := (evalWith_dite_neg h2).symm.trans hrun
            obtain ⟨x1, mid2, hc1, hrun⟩ := bind_call_ok hrun
            have hcA : (∃ used, mid1 = used ++ mid2) ∧
                (ArenaWF src → AllReplies (LegalReply pureClosures own) mid1 →
                  Kernel.verified_universe.normalize src a ch = ok x1) :=
              hcall () (src, a, ch) _ _ _ hc1
            obtain ⟨⟨u2, hu2⟩, hcA'⟩ := hcA
            have hx1 : Kernel.verified_universe.normalize src a ch = ok x1 := hcA' hw' hq1
            have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hu2 ▸ hq1)
            cases x1 with
            | none =>
              simpa only [hi, hu', bind_ok, if_neg h1, if_neg h2, hx1]
                using (MBody.evalWith_lift_ok hrun).1
            | some v1 =>
              dsimp only at hrun ⊢
              cases v1 with
              | Err e =>
                simpa only [hi, hu', bind_ok, if_neg h1, if_neg h2, hx1]
                  using (MBody.evalWith_lift_ok hrun).1
              | Ok poly =>
                dsimp only at hrun ⊢
                obtain ⟨x2, mid3, hc2, hrun⟩ := bind_call_ok hrun
                have hcB : (∃ used, mid2 = used ++ mid3) ∧
                    (ArenaWF src → AllReplies (LegalReply pureClosures own) mid2 →
                      Kernel.verified_universe.normalize src b ch = ok x2) :=
                  hcall () (src, b, ch) _ _ _ hc2
                simpa only [hi, hu', bind_ok, if_neg h1, if_neg h2, hx1, hcB.2 hw' hq2]
                  using (MBody.evalWith_lift_ok hrun).1
      | IMax a b =>
        dsimp only at hrun ⊢
        by_cases h1 : a ≥ i0
        · replace hrun := (evalWith_dite_pos h1).symm.trans hrun
          simpa only [hi, hu', bind_ok, if_pos h1] using (MBody.evalWith_lift_ok hrun).1
        · replace hrun := (evalWith_dite_neg h1).symm.trans hrun
          by_cases h2 : b ≥ i0
          · replace hrun := (evalWith_dite_pos h2).symm.trans hrun
            simpa only [hi, hu', bind_ok, if_neg h1, if_pos h2] using (MBody.evalWith_lift_ok hrun).1
          · replace hrun := (evalWith_dite_neg h2).symm.trans hrun
            obtain ⟨x1, mid2, hc1, hrun⟩ := bind_call_ok hrun
            have hcA : (∃ used, mid1 = used ++ mid2) ∧
                (ArenaWF src → AllReplies (LegalReply pureClosures own) mid1 →
                  Kernel.verified_universe.normalize src b ch = ok x1) :=
              hcall () (src, b, ch) _ _ _ hc1
            obtain ⟨⟨u2, hu2⟩, hcA'⟩ := hcA
            have hx1 : Kernel.verified_universe.normalize src b ch = ok x1 := hcA' hw' hq1
            have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hu2 ▸ hq1)
            cases x1 with
            | none =>
              simpa only [hi, hu', bind_ok, if_neg h1, if_neg h2, hx1]
                using (MBody.evalWith_lift_ok hrun).1
            | some v1 =>
              dsimp only at hrun ⊢
              cases v1 with
              | Err e =>
                simpa only [hi, hu', bind_ok, if_neg h1, if_neg h2, hx1]
                  using (MBody.evalWith_lift_ok hrun).1
              | Ok poly =>
                dsimp only at hrun ⊢
                obtain ⟨c4, hc4, hrun⟩ := bind_lift_ok hrun
                cases c4 with
                | Zero =>
                  simpa only [hi, hu', bind_ok, if_neg h1, if_neg h2, hx1, hc4]
                    using (MBody.evalWith_lift_ok hrun).1
                | Variable nm =>
                  simpa only [hi, hu', bind_ok, if_neg h1, if_neg h2, hx1, hc4]
                    using (MBody.evalWith_lift_ok hrun).1
                | Positive =>
                  obtain ⟨x2, mid3, hc2, hrun⟩ := bind_call_ok hrun
                  have hcB : (∃ used, mid2 = used ++ mid3) ∧
                      (ArenaWF src → AllReplies (LegalReply pureClosures own) mid2 →
                        Kernel.verified_universe.normalize src a ch = ok x2) :=
                    hcall () (src, a, ch) _ _ _ hc2
                  simpa only [hi, hu', bind_ok, if_neg h1, if_neg h2, hx1, hc4, hcB.2 hw' hq2]
                    using (MBody.evalWith_lift_ok hrun).1
  exact key.2 hw hq

end Leap.Host.Transfer
