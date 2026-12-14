module

public import LeapRefinement.Transfer.Twin.NbeEngineExtra
public import LeapRefinement.Transfer.Twin.NbeStringSchema
public import LeapRefinement.Transfer.Twin.NbeStringSchemaClosures
public import LeapRefinement.Host.Twin.Bodies.L001_3
public import LeapRefinement.Host.Twin.Bodies.L004_3
public import LeapRefinement.Host.Twin.Bodies.L004_4
public import LeapRefinement.Host.Twin.Bodies.L007_2
public import LeapRefinement.Host.Twin.Bodies.L009_0
public import LeapRefinement.Host.Twin.Bodies.L010_0
public import LeapRefinement.Host.Twin.Bodies.L012_0
public import LeapRefinement.Host.Twin.Bodies.L013_0
import LeapRefinement.Transfer.Twin.StringSchemaM4

/-! Pure-run transfers for `nbe.Engine.impl.string_expansion_supported` and `nbe.Engine.string_type`. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (arena_index_transfer)

namespace Leap.Host.Transfer

private theorem ite_true_eq {α : Type} (a b : α) : (if true = true then a else b) = a := rfl
private theorem ite_false_eq {α : Type} (a b : α) : (if false = true then a else b) = b := rfl

<<<<<<< HEAD
/-! ## Generic `Syntax` combinator transfer helpers -/

private theorem syntax_pi_body_src {T1 T2 : Type}
    {inst1 : core.ops.function.FnOnce T1 U32 Bool}
    {inst2 : core.ops.function.FnOnce T2 U32 Bool}
    {fB : T1 → U32 → Body pureSignature Bool}
    {gB : T2 → U32 → Body pureSignature Bool}
    {self : nbe.string_schema.Syntax} {e : U32} {a : T1} {b : T2}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hp : ArenaWF self.scope.packed) (he : ArenaWF self.scope.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hf : ∀ x q' rest' r', AllReplies (LegalReply pureClosures own) q' →
      (fB a x).eval (fB a x).entry q' = ok (r', rest') → inst1.call_once a x = ok r')
    (hg : ∀ x q' rest' r', AllReplies (LegalReply pureClosures own) q' →
      (gB b x).eval (gB b x).entry q' = ok (r', rest') → inst2.call_once b x = ok r')
    (h : ((Body.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref self)).bind fun s =>
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_node s e).bind fun nv =>
        scope_backend.NodeView.casesOn nv
          (fun _ => Body.lift (ok false))
          (fun _ => Body.lift (ok false))
          (fun _ => Body.lift (ok false))
          (fun _ _ => Body.lift (ok false))
          (fun _ _ => Body.lift (ok false))
          (fun _ _ => Body.lift (ok false))
          (fun x y =>
            (fB a x).bind fun b1 =>
              if _ : b1 = true then
                (gB b y).bind fun b2 =>
                  Body.lift (if b2 = true then ok true else ok false)
              else Body.lift (ok false))
          (fun _ _ _ => Body.lift (ok false))
          (fun _ _ _ => Body.lift (ok false))
          (Body.lift (ok false))
          (Body.lift (ok false))).eval
      ((Body.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref self)).bind fun s =>
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_node s e).bind fun nv =>
        scope_backend.NodeView.casesOn nv
          (fun _ => Body.lift (ok false))
          (fun _ => Body.lift (ok false))
          (fun _ => Body.lift (ok false))
          (fun _ _ => Body.lift (ok false))
          (fun _ _ => Body.lift (ok false))
          (fun _ _ => Body.lift (ok false))
          (fun x y =>
            (fB a x).bind fun b1 =>
              if _ : b1 = true then
                (gB b y).bind fun b2 =>
                  Body.lift (if b2 = true then ok true else ok false)
              else Body.lift (ok false))
          (fun _ _ _ => Body.lift (ok false))
          (fun _ _ _ => Body.lift (ok false))
          (Body.lift (ok false))
          (Body.lift (ok false))).entry q = ok (r, rest)) :
    nbe.string_schema.Syntax.pi inst1 inst2 self e a b = ok r := by
  unfold nbe.string_schema.Syntax.pi
  obtain ⟨s, hs, h⟩ := body_bind_lift_ok h
  rw [hs, bind_ok]
  have hse : s = self.scope := Result.ok_injective hs.symm
  obtain ⟨nv, mid0, hnv, h⟩ := body_bind_ok h
  have hnv' := scope_backend.Storage.view_node_src (hse ▸ hp) (hse ▸ he) hq hnv
  obtain ⟨u0, hu0⟩ := body_prefix _ _ hnv
  have hq0 := allReplies_suffix (hu0 ▸ hq)
  rw [hnv', bind_ok]
  cases nv with
  | Pi x y =>
    dsimp only at h ⊢
    obtain ⟨b1, mid1, hb1, h⟩ := body_bind_ok h
    have hb1' := hf x mid0 mid1 b1 hq0 hb1
    obtain ⟨u1, hu1⟩ := body_prefix _ _ hb1
    have hq1 := allReplies_suffix (hu1 ▸ hq0)
    rw [hb1', bind_ok]
    by_cases h1 : b1 = true
    · replace h := (body_dite_pos h1).symm.trans h
      simp only [h1, ↓reduceIte]
      obtain ⟨b2, mid2, hb2, h⟩ := body_bind_ok h
      have hb2' := hg y mid1 mid2 b2 hq1 hb2
      rw [hb2', bind_ok]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg h1).symm.trans h
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      exact (body_lift_ok h).1
  | _ => exact (body_lift_ok h).1

private theorem syntax_app_body_src {T1 T2 : Type}
    {inst1 : core.ops.function.FnOnce T1 U32 Bool}
    {inst2 : core.ops.function.FnOnce T2 U32 Bool}
    {fB : T1 → U32 → Body pureSignature Bool}
    {gB : T2 → U32 → Body pureSignature Bool}
    {self : nbe.string_schema.Syntax} {e : U32} {f : T1} {a : T2}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hp : ArenaWF self.scope.packed) (he : ArenaWF self.scope.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hf : ∀ x q' rest' r', AllReplies (LegalReply pureClosures own) q' →
      (fB f x).eval (fB f x).entry q' = ok (r', rest') → inst1.call_once f x = ok r')
    (hg : ∀ x q' rest' r', AllReplies (LegalReply pureClosures own) q' →
      (gB a x).eval (gB a x).entry q' = ok (r', rest') → inst2.call_once a x = ok r')
    (h : ((Body.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref self)).bind fun s =>
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_node s e).bind fun nv =>
        scope_backend.NodeView.casesOn nv
          (fun _ => Body.lift (ok false))
          (fun _ => Body.lift (ok false))
          (fun _ => Body.lift (ok false))
          (fun _ _ => Body.lift (ok false))
          (fun x y =>
            (fB f x).bind fun b1 =>
              if _ : b1 = true then
                (gB a y).bind fun b2 =>
                  Body.lift (if b2 = true then ok true else ok false)
              else Body.lift (ok false))
          (fun _ _ => Body.lift (ok false))
          (fun _ _ => Body.lift (ok false))
          (fun _ _ _ => Body.lift (ok false))
          (fun _ _ _ => Body.lift (ok false))
          (Body.lift (ok false))
          (Body.lift (ok false))).eval
      ((Body.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref self)).bind fun s =>
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_node s e).bind fun nv =>
        scope_backend.NodeView.casesOn nv
          (fun _ => Body.lift (ok false))
          (fun _ => Body.lift (ok false))
          (fun _ => Body.lift (ok false))
          (fun _ _ => Body.lift (ok false))
          (fun x y =>
            (fB f x).bind fun b1 =>
              if _ : b1 = true then
                (gB a y).bind fun b2 =>
                  Body.lift (if b2 = true then ok true else ok false)
              else Body.lift (ok false))
          (fun _ _ => Body.lift (ok false))
          (fun _ _ => Body.lift (ok false))
          (fun _ _ _ => Body.lift (ok false))
          (fun _ _ _ => Body.lift (ok false))
          (Body.lift (ok false))
          (Body.lift (ok false))).entry q = ok (r, rest)) :
    nbe.string_schema.Syntax.app inst1 inst2 self e f a = ok r := by
  unfold nbe.string_schema.Syntax.app
  obtain ⟨s, hs, h⟩ := body_bind_lift_ok h
  rw [hs, bind_ok]
  have hse : s = self.scope := Result.ok_injective hs.symm
  obtain ⟨nv, mid0, hnv, h⟩ := body_bind_ok h
  have hnv' := scope_backend.Storage.view_node_src (hse ▸ hp) (hse ▸ he) hq hnv
  obtain ⟨u0, hu0⟩ := body_prefix _ _ hnv
  have hq0 := allReplies_suffix (hu0 ▸ hq)
  rw [hnv', bind_ok]
  cases nv with
  | App x y =>
    dsimp only at h ⊢
    obtain ⟨b1, mid1, hb1, h⟩ := body_bind_ok h
    have hb1' := hf x mid0 mid1 b1 hq0 hb1
    obtain ⟨u1, hu1⟩ := body_prefix _ _ hb1
    have hq1 := allReplies_suffix (hu1 ▸ hq0)
    rw [hb1', bind_ok]
    by_cases h1 : b1 = true
    · replace h := (body_dite_pos h1).symm.trans h
      simp only [h1, ↓reduceIte]
      obtain ⟨b2, mid2, hb2, h⟩ := body_bind_ok h
      have hb2' := hg y mid1 mid2 b2 hq1 hb2
      rw [hb2', bind_ok]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg h1).symm.trans h
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      exact (body_lift_ok h).1
  | _ => exact (body_lift_ok h).1

private theorem syntax_constant_body_src {T1 : Type}
    {inst1 : core.ops.function.FnOnce T1 (Slice U32) Bool}
    {fB : T1 → Slice U32 → Body pureSignature Bool}
    {self : nbe.string_schema.Syntax} {e n : U32} {f : T1}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hp : ArenaWF self.scope.packed) (he : ArenaWF self.scope.extra)
    (ha : ArenaWF self.scope.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hf : ∀ x q' rest' r', AllReplies (LegalReply pureClosures own) q' →
      (fB f x).eval (fB f x).entry q' = ok (r', rest') → inst1.call_once f x = ok r')
    (h : ((Body.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref self)).bind fun s =>
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_node s e).bind fun nv =>
        scope_backend.NodeView.casesOn nv
          (fun _ => Body.lift (ok false))
          (fun _ => Body.lift (ok false))
          (fun _ => Body.lift (ok false))
          (fun m b =>
            if _ : b = true then
              if _ : m = n then
                (Body.lift (lift (Std.Array.empty U32).to_slice)).bind fun s1 => fB f s1
              else Body.lift (ok false)
            else
              if _ : m = n then
                (Body.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref self)).bind fun s1 =>
                  (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.const_universe_args s1 e).bind fun sv =>
                    (Body.lift (smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref
                      (ArrayT4.Insts.SmallvecArray U32) sv)).bind fun s2 => fB f s2
              else Body.lift (ok false))
          (fun _ _ => Body.lift (ok false))
          (fun _ _ => Body.lift (ok false))
          (fun _ _ => Body.lift (ok false))
          (fun _ _ _ => Body.lift (ok false))
          (fun _ _ _ => Body.lift (ok false))
          (Body.lift (ok false))
          (Body.lift (ok false))).eval
      ((Body.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref self)).bind fun s =>
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_node s e).bind fun nv =>
        scope_backend.NodeView.casesOn nv
          (fun _ => Body.lift (ok false))
          (fun _ => Body.lift (ok false))
          (fun _ => Body.lift (ok false))
          (fun m b =>
            if _ : b = true then
              if _ : m = n then
                (Body.lift (lift (Std.Array.empty U32).to_slice)).bind fun s1 => fB f s1
              else Body.lift (ok false)
            else
              if _ : m = n then
                (Body.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref self)).bind fun s1 =>
                  (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.const_universe_args s1 e).bind fun sv =>
                    (Body.lift (smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref
                      (ArrayT4.Insts.SmallvecArray U32) sv)).bind fun s2 => fB f s2
              else Body.lift (ok false))
          (fun _ _ => Body.lift (ok false))
          (fun _ _ => Body.lift (ok false))
          (fun _ _ => Body.lift (ok false))
          (fun _ _ _ => Body.lift (ok false))
          (fun _ _ _ => Body.lift (ok false))
          (Body.lift (ok false))
          (Body.lift (ok false))).entry q = ok (r, rest)) :
    nbe.string_schema.Syntax.constant inst1 self e n f = ok r := by
  unfold nbe.string_schema.Syntax.constant
  obtain ⟨s, hs, h⟩ := body_bind_lift_ok h
  rw [hs, bind_ok]
  have hse : s = self.scope := Result.ok_injective hs.symm
  obtain ⟨nv, mid0, hnv, h⟩ := body_bind_ok h
  have hnv' := scope_backend.Storage.view_node_src (hse ▸ hp) (hse ▸ he) hq hnv
  obtain ⟨u0, hu0⟩ := body_prefix _ _ hnv
  have hq0 := allReplies_suffix (hu0 ▸ hq)
  rw [hnv', bind_ok]
  cases nv with
  | Const m b =>
    dsimp only at h ⊢
    by_cases hb : b = true
    · replace h := (body_dite_pos hb).symm.trans h
      simp only [hb, ↓reduceIte]
      by_cases hmn : m = n
      · replace h := (body_dite_pos hmn).symm.trans h
        simp only [hmn, ↓reduceIte]
        obtain ⟨s1, hs1, h⟩ := body_bind_lift_ok h
        rw [hs1, bind_ok]
        exact hf s1 mid0 rest r hq0 h
      · replace h := (body_dite_neg hmn).symm.trans h
        simp only [hmn, ↓reduceIte]
        exact (body_lift_ok h).1
    · replace h := (body_dite_neg hb).symm.trans h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      by_cases hmn : m = n
      · replace h := (body_dite_pos hmn).symm.trans h
        simp only [hmn, ↓reduceIte]
        obtain ⟨s1, hs1, h⟩ := body_bind_lift_ok h
        have hs1e : s1 = self.scope := Result.ok_injective hs1.symm
        obtain ⟨sv, mid1, hsv, h⟩ := body_bind_ok h
        have hsv' := scope_backend.Storage.const_universe_args_src (hs1e ▸ hp) (hs1e ▸ ha) hq0 hsv
        obtain ⟨u1, hu1⟩ := body_prefix _ _ hsv
        have hq1 := allReplies_suffix (hu1 ▸ hq0)
        have hs1s : s1 = s := hs1e.trans hse.symm
        rw [hs1s] at hsv'
        rw [bind_ok, hsv', bind_ok]
        obtain ⟨s2, hs2, h⟩ := body_bind_lift_ok h
        rw [hs2, bind_ok]
        exact hf s2 mid1 rest r hq1 h
      · replace h := (body_dite_neg hmn).symm.trans h
        simp only [hmn, ↓reduceIte]
        exact (body_lift_ok h).1
  | _ => exact (body_lift_ok h).1

private theorem syntax_constant_lift_body_src {T1 : Type}
    {inst1 : core.ops.function.FnOnce T1 (Slice U32) Bool}
    {self : nbe.string_schema.Syntax} {e n : U32} {f : T1}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hp : ArenaWF self.scope.packed) (he : ArenaWF self.scope.extra)
    (ha : ArenaWF self.scope.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : ((Body.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref self)).bind fun s =>
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_node s e).bind fun nv =>
        scope_backend.NodeView.casesOn nv
          (fun _ => Body.lift (ok false))
          (fun _ => Body.lift (ok false))
          (fun _ => Body.lift (ok false))
          (fun m b =>
            if _ : b = true then
              Body.lift (if m = n then do
                let s1 ← lift (Std.Array.empty U32).to_slice
                inst1.call_once f s1
              else ok false)
            else
              if _ : m = n then
                (Body.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref self)).bind fun s1 =>
                  (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.const_universe_args s1 e).bind fun sv =>
                    Body.lift do
                      let s2 ← smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref
                        (ArrayT4.Insts.SmallvecArray U32) sv
                      inst1.call_once f s2
              else Body.lift (ok false))
          (fun _ _ => Body.lift (ok false))
          (fun _ _ => Body.lift (ok false))
          (fun _ _ => Body.lift (ok false))
          (fun _ _ _ => Body.lift (ok false))
          (fun _ _ _ => Body.lift (ok false))
          (Body.lift (ok false))
          (Body.lift (ok false))).eval
      ((Body.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref self)).bind fun s =>
      (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.view_node s e).bind fun nv =>
        scope_backend.NodeView.casesOn nv
          (fun _ => Body.lift (ok false))
          (fun _ => Body.lift (ok false))
          (fun _ => Body.lift (ok false))
          (fun m b =>
            if _ : b = true then
              Body.lift (if m = n then do
                let s1 ← lift (Std.Array.empty U32).to_slice
                inst1.call_once f s1
              else ok false)
            else
              if _ : m = n then
                (Body.lift (term.Terms.Insts.CoreOpsDerefDerefStorage.deref self)).bind fun s1 =>
                  (Leap.Host.Twin.Body.Kernel.scope_backend.Storage.const_universe_args s1 e).bind fun sv =>
                    Body.lift do
                      let s2 ← smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref
                        (ArrayT4.Insts.SmallvecArray U32) sv
                      inst1.call_once f s2
              else Body.lift (ok false))
          (fun _ _ => Body.lift (ok false))
          (fun _ _ => Body.lift (ok false))
          (fun _ _ => Body.lift (ok false))
          (fun _ _ _ => Body.lift (ok false))
          (fun _ _ _ => Body.lift (ok false))
          (Body.lift (ok false))
          (Body.lift (ok false))).entry q = ok (r, rest)) :
    nbe.string_schema.Syntax.constant inst1 self e n f = ok r := by
  unfold nbe.string_schema.Syntax.constant
  obtain ⟨s, hs, h⟩ := body_bind_lift_ok h
  rw [hs, bind_ok]
  have hse : s = self.scope := Result.ok_injective hs.symm
  obtain ⟨nv, mid0, hnv, h⟩ := body_bind_ok h
  have hnv' := scope_backend.Storage.view_node_src (hse ▸ hp) (hse ▸ he) hq hnv
  obtain ⟨u0, hu0⟩ := body_prefix _ _ hnv
  have hq0 := allReplies_suffix (hu0 ▸ hq)
  rw [hnv', bind_ok]
  cases nv with
  | Const m b =>
    dsimp only at h ⊢
    by_cases hb : b = true
    · replace h := (body_dite_pos hb).symm.trans h
      simp only [hb, ↓reduceIte]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hb).symm.trans h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      by_cases hmn : m = n
      · replace h := (body_dite_pos hmn).symm.trans h
        simp only [hmn, ↓reduceIte]
        obtain ⟨s1, hs1, h⟩ := body_bind_lift_ok h
        have hs1e : s1 = self.scope := Result.ok_injective hs1.symm
        obtain ⟨sv, mid1, hsv, h⟩ := body_bind_ok h
        have hsv' := scope_backend.Storage.const_universe_args_src (hs1e ▸ hp) (hs1e ▸ ha) hq0 hsv
        have hs1s : s1 = s := hs1e.trans hse.symm
        rw [hs1s] at hsv'
        rw [bind_ok, hsv', bind_ok]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hmn).symm.trans h
        simp only [hmn, ↓reduceIte]
        exact (body_lift_ok h).1
  | _ => exact (body_lift_ok h).1

/-! ## `matches_schema` closure transfers -/

private theorem closure_2_call_src {c : nbe.string_schema.matches_schema.closure_2}
    {d : env.Decl} {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hp : ArenaWF c.2.scope.packed) (he : ArenaWF c.2.scope.extra) (hl : ArenaWF c.2.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.Insts.CoreOpsFunctionFnTupleShared3DeclBool.call c d).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.Insts.CoreOpsFunctionFnTupleShared3DeclBool.call c d).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_2.Insts.CoreOpsFunctionFnTupleShared3DeclBool.call c d = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.Insts.CoreOpsFunctionFnTupleShared3DeclBool.call.eq_body] at h
  unfold nbe.string_schema.matches_schema.closure_2.Insts.CoreOpsFunctionFnTupleShared3DeclBool.call
  rcases c with ⟨c1, s⟩
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
  obtain ⟨b, hb, h⟩ := body_bind_lift_ok h
  rw [hb, bind_ok]
  by_cases hbt : b = true
  · replace h := (body_dite_pos hbt).symm.trans h
    simp only [hbt, ↓reduceIte]
    exact nbe.string_schema.Syntax.sort.matches_schema_closure_2_closure_src hp he hl hq h
  · replace h := (body_dite_neg hbt).symm.trans h
    simp only [hbt, Bool.false_eq_true, ↓reduceIte]
    exact (body_lift_ok h).1

private theorem closure_5_call_src {c : nbe.string_schema.matches_schema.closure_5}
    {args : U32 × U32} {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hp : ArenaWF c.1.scope.packed) (he : ArenaWF c.1.scope.extra)
    (hl1 : ArenaWF c.1.u.levels) (hl2 : ArenaWF c.2.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_5.Insts.CoreOpsFunctionFnPairU32U32Bool.call c args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_5.Insts.CoreOpsFunctionFnPairU32U32Bool.call c args).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_5.Insts.CoreOpsFunctionFnPairU32U32Bool.call c args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_5.Insts.CoreOpsFunctionFnPairU32U32Bool.call.eq_body] at h
  unfold nbe.string_schema.matches_schema.closure_5.Insts.CoreOpsFunctionFnPairU32U32Bool.call
  rcases c with ⟨s, t⟩
  rcases args with ⟨e, u⟩
  exact nbe.string_schema.Syntax.sort.matches_schema_closure_5_closure_src hp he hl1 hl2 hq h

private theorem closure_3_cc_src {c : nbe.string_schema.matches_schema.closure_3.closure.closure'}
    {args : Slice U32} {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hl : ArenaWF c.1.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once c args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once c args).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_3.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once c args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once.eq_body] at h
  unfold nbe.string_schema.matches_schema.closure_3.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once
  rcases c with ⟨t, i⟩
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
  by_cases hlen : Slice.len args = 1#usize
  · replace h := (body_dite_pos hlen).symm.trans h
    simp only [hlen, ↓reduceIte]
    obtain ⟨i2, hi2, h⟩ := body_bind_lift_ok h; rw [hi2, bind_ok]
    obtain ⟨i3, hi3, h⟩ := body_bind_lift_ok h; rw [hi3, bind_ok]
    obtain ⟨u, mid, hix, h⟩ := body_bind_ok h
    have hix' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        level_ast.Univ.Insts.Leap_kernelStoragePageRecord t.u.levels i3 = ok u :=
      arena_index_transfer .Univ hl.base hq hix
    rw [hix', bind_ok]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hlen).symm.trans h
    simp only [hlen, ↓reduceIte]
    exact (body_lift_ok h).1

private theorem closure_3_c_src {c : nbe.string_schema.matches_schema.closure_3.closure}
    {arg : U32} {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hp : ArenaWF c.1.scope.packed) (he : ArenaWF c.1.scope.extra)
    (ha : ArenaWF c.1.scope.level_args) (hl : ArenaWF c.2.2.1.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at h
  erw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i642112657.LeapRefinement.Host.Twin.Bodies.L004_4.eq_body] at h
  unfold nbe.string_schema.matches_schema.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
  rcases c with ⟨s, d, t, i⟩
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
  exact syntax_constant_body_src hp he ha hq (fun x q' rest' r' hq' hx => closure_3_cc_src hl hq' hx) h

private theorem closure_3_c1_src {c : nbe.string_schema.matches_schema.closure_3.closure_1}
    {arg : U32} {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hp : ArenaWF c.1.scope.packed) (he : ArenaWF c.1.scope.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_3.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at h
  unfold nbe.string_schema.matches_schema.closure_3.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
  rcases c with ⟨s, i⟩
  exact nbe.string_schema.Syntax.bound_src hp he hq h

private theorem closure_3_call_src {c : nbe.string_schema.matches_schema.closure_3}
    {args : U32 × U32 × U32} {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hp : ArenaWF c.1.scope.packed) (he : ArenaWF c.1.scope.extra)
    (ha : ArenaWF c.1.scope.level_args) (hl : ArenaWF c.2.2.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.Insts.CoreOpsFunctionFnTupleU32U32U32Bool.call c args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.Insts.CoreOpsFunctionFnTupleU32U32U32Bool.call c args).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_3.Insts.CoreOpsFunctionFnTupleU32U32U32Bool.call c args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.Insts.CoreOpsFunctionFnTupleU32U32U32Bool.call.eq_body] at h
  erw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.app.i3293640455.LeapRefinement.Host.Twin.Bodies.L005_2.eq_body] at h
  unfold nbe.string_schema.matches_schema.closure_3.Insts.CoreOpsFunctionFnTupleU32U32U32Bool.call
  rcases c with ⟨s, d, t⟩
  rcases args with ⟨e, u, i⟩
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
  exact syntax_app_body_src hp he hq
    (fun x q' rest' r' hq' hx => closure_3_c_src hp he ha hl hq' hx)
    (fun x q' rest' r' hq' hx => closure_3_c1_src hp he hq' hx) h

private theorem closure_6_cc_src {c : nbe.string_schema.matches_schema.closure_6.closure.closure'}
    {args : Slice U32} {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hl : ArenaWF c.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once c args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once c args).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_6.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once c args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once.eq_body] at h
  unfold nbe.string_schema.matches_schema.closure_6.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once
  by_cases hlen : Slice.len args = 1#usize
  · replace h := (body_dite_pos hlen).symm.trans h
    simp only [hlen, ↓reduceIte]
    obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h; rw [hi1, bind_ok]
    exact nbe.string_schema.Syntax.zero_src hl hq h
  · replace h := (body_dite_neg hlen).symm.trans h
    simp only [hlen, ↓reduceIte]
    exact (body_lift_ok h).1

private theorem closure_6_c_src {c : nbe.string_schema.matches_schema.closure_6.closure}
    {arg : U32} {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hp : ArenaWF c.1.scope.packed) (he : ArenaWF c.1.scope.extra)
    (ha : ArenaWF c.1.scope.level_args) (hl : ArenaWF c.1.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_6.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body,
      Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i1421581570.LeapRefinement.Host.Twin.Bodies.L004_4.eq_body] at h
  unfold nbe.string_schema.matches_schema.closure_6.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
  rcases c with ⟨s, d⟩
  exact syntax_constant_body_src hp he ha hq (fun x q' rest' r' hq' hx => closure_6_cc_src hl hq' hx) h

private theorem closure_6_c1_src {c : nbe.string_schema.matches_schema.closure_6.closure_1}
    {arg : U32} {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hp : ArenaWF c.1.scope.packed) (he : ArenaWF c.1.scope.extra) (ha : ArenaWF c.1.scope.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_6.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body,
      Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i1642201277.LeapRefinement.Host.Twin.Bodies.L004_4.eq_body] at h
  unfold nbe.string_schema.matches_schema.closure_6.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
  rcases c with ⟨s, d⟩
  exact syntax_constant_lift_body_src hp he ha hq h

private theorem closure_6_src {c : nbe.string_schema.matches_schema.closure_6}
    {arg : U32} {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hp : ArenaWF c.1.scope.packed) (he : ArenaWF c.1.scope.extra)
    (ha : ArenaWF c.1.scope.level_args) (hl : ArenaWF c.1.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_6.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at h
  erw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.app.i2295505036.LeapRefinement.Host.Twin.Bodies.L005_2.eq_body] at h
  unfold nbe.string_schema.matches_schema.closure_6.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
  rcases c with ⟨s, d, d1⟩
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
  exact syntax_app_body_src hp he hq
    (fun x q' rest' r' hq' hx => closure_6_c_src hp he ha hl hq' hx)
    (fun x q' rest' r' hq' hx => closure_6_c1_src hp he ha hq' hx) h

private theorem closure_7_src {c : nbe.string_schema.matches_schema.closure_7}
    {arg : U32} {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hp : ArenaWF c.1.scope.packed) (he : ArenaWF c.1.scope.extra) (ha : ArenaWF c.1.scope.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_7.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_7.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_7.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_7.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body,
      Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i3588453733.LeapRefinement.Host.Twin.Bodies.L004_4.eq_body] at h
  unfold nbe.string_schema.matches_schema.closure_7.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
  rcases c with ⟨s, d⟩
  exact syntax_constant_lift_body_src hp he ha hq h

private theorem closure_8_src {c : nbe.string_schema.matches_schema.closure_8}
    {arg : U32} {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hp : ArenaWF c.1.scope.packed) (he : ArenaWF c.1.scope.extra) (ha : ArenaWF c.1.scope.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_8.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_8.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_8.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_8.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body,
      Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i1685335279.LeapRefinement.Host.Twin.Bodies.L004_4.eq_body] at h
  unfold nbe.string_schema.matches_schema.closure_8.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
  rcases c with ⟨s, d⟩
  exact syntax_constant_lift_body_src hp he ha hq h

private theorem closure_9_src {c : nbe.string_schema.matches_schema.closure_9}
    {arg : U32} {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hp : ArenaWF c.1.scope.packed) (he : ArenaWF c.1.scope.extra) (ha : ArenaWF c.1.scope.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_9.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_9.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_9.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_9.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body,
      Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i1325717566.LeapRefinement.Host.Twin.Bodies.L004_4.eq_body] at h
  unfold nbe.string_schema.matches_schema.closure_9.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
  rcases c with ⟨s, d⟩
  exact syntax_constant_lift_body_src hp he ha hq h

private theorem closure_10_src {c : nbe.string_schema.matches_schema.closure_10}
    {arg : U32} {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hp : ArenaWF c.1.scope.packed) (he : ArenaWF c.1.scope.extra)
    (hp1 : ArenaWF c.2.2.1.scope.packed) (he1 : ArenaWF c.2.2.1.scope.extra)
    (hl1 : ArenaWF c.2.2.1.u.levels) (hl2 : ArenaWF c.2.2.2.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at h
  erw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i261694505.LeapRefinement.Host.Twin.Bodies.L005_2.eq_body] at h
  unfold nbe.string_schema.matches_schema.closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
  rcases c with ⟨s, d, s1, t⟩
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
  exact syntax_pi_body_src hp he hq
    (fun x q' rest' r' hq' hx => by
      erw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at hx
      exact closure_5_call_src hp1 he1 hl1 hl2 hq' hx)
    (fun x q' rest' r' hq' hx => by
      erw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at hx
      exact closure_5_call_src hp1 he1 hl1 hl2 hq' hx) h

private theorem closure_11_src {c : nbe.string_schema.matches_schema.closure_11}
    {arg : U32} {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hp : ArenaWF c.1.scope.packed) (he : ArenaWF c.1.scope.extra)
    (hp1 : ArenaWF c.2.2.1.1.scope.packed) (he1 : ArenaWF c.2.2.1.1.scope.extra)
    (hl1 : ArenaWF c.2.2.1.1.u.levels) (hl2 : ArenaWF c.2.2.1.2.u.levels)
    (hp2 : ArenaWF c.2.2.2.1.scope.packed) (he2 : ArenaWF c.2.2.2.1.scope.extra)
    (ha2 : ArenaWF c.2.2.2.1.scope.level_args) (hl3 : ArenaWF c.2.2.2.2.2.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at h
  erw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1687637030.LeapRefinement.Host.Twin.Bodies.L007_1.eq_body] at h
  unfold nbe.string_schema.matches_schema.closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
  rcases c with ⟨s, d, ⟨s1, t⟩, s2, d1, t1⟩
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
  exact syntax_pi_body_src hp he hq
    (fun x q' rest' r' hq' hx => by
      erw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at hx
      exact closure_5_call_src hp1 he1 hl1 hl2 hq' hx)
    (fun x q' rest' r' hq' hx => by
      erw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at hx
      exact closure_3_call_src hp2 he2 ha2 hl3 hq' hx) h

private theorem closure_12_c1_c1_src {c : nbe.string_schema.matches_schema.closure_12.closure_1.closure_1'}
    {arg : U32} {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hp : ArenaWF c.1.scope.packed) (he : ArenaWF c.1.scope.extra)
    (hp2 : ArenaWF c.2.1.1.scope.packed) (he2 : ArenaWF c.2.1.1.scope.extra)
    (ha2 : ArenaWF c.2.1.1.scope.level_args) (hl3 : ArenaWF c.2.1.2.2.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_12.closure_1.closure_1'.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at h
  erw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1704754456.LeapRefinement.Host.Twin.Bodies.L007_2.eq_body] at h
  unfold nbe.string_schema.matches_schema.closure_12.closure_1.closure_1'.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
  rcases c with ⟨s, ⟨s1, d, t⟩, i⟩
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
  exact syntax_pi_body_src hp he hq
    (fun x q' rest' r' hq' hx => by
      erw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at hx
      exact closure_3_call_src hp2 he2 ha2 hl3 hq' hx)
    (fun x q' rest' r' hq' hx => by
      erw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at hx
      exact closure_3_call_src hp2 he2 ha2 hl3 hq' hx) h

private theorem closure_12_c1_src {c : nbe.string_schema.matches_schema.closure_12.closure_1}
    {arg : U32} {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hp : ArenaWF c.1.scope.packed) (he : ArenaWF c.1.scope.extra)
    (hp2 : ArenaWF c.2.1.1.scope.packed) (he2 : ArenaWF c.2.1.1.scope.extra)
    (ha2 : ArenaWF c.2.1.1.scope.level_args) (hl3 : ArenaWF c.2.1.2.2.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_12.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at h
  erw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i67654926.LeapRefinement.Host.Twin.Bodies.L008_1.eq_body] at h
  unfold nbe.string_schema.matches_schema.closure_12.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
  rcases c with ⟨s, ⟨s1, d, t⟩, i⟩
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
  exact syntax_pi_body_src hp he hq
    (fun x q' rest' r' hq' hx => by
      rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at hx
      unfold nbe.string_schema.matches_schema.closure_12.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      exact nbe.string_schema.Syntax.bound_src hp he hq' hx)
    (fun x q' rest' r' hq' hx => closure_12_c1_c1_src hp he hp2 he2 ha2 hl3 hq' hx) h

private theorem closure_12_src {c : nbe.string_schema.matches_schema.closure_12}
    {arg : U32} {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hp : ArenaWF c.1.scope.packed) (he : ArenaWF c.1.scope.extra)
    (hp1 : ArenaWF c.2.2.1.1.scope.packed) (he1 : ArenaWF c.2.2.1.1.scope.extra)
    (hl1 : ArenaWF c.2.2.1.1.u.levels) (hl2 : ArenaWF c.2.2.1.2.u.levels)
    (hp2 : ArenaWF c.2.2.2.1.scope.packed) (he2 : ArenaWF c.2.2.2.1.scope.extra)
    (ha2 : ArenaWF c.2.2.2.1.scope.level_args) (hl3 : ArenaWF c.2.2.2.2.2.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c arg = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at h
  erw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i371800572.LeapRefinement.Host.Twin.Bodies.L009_0.eq_body] at h
  unfold nbe.string_schema.matches_schema.closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
  rcases c with ⟨s, d, ⟨s1, t⟩, s2, d1, t1⟩
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
  exact syntax_pi_body_src hp he hq
    (fun x q' rest' r' hq' hx => by
      erw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at hx
      exact closure_5_call_src hp1 he1 hl1 hl2 hq' hx)
    (fun x q' rest' r' hq' hx => closure_12_c1_src hp he hp2 he2 ha2 hl3 hq' hx) h

/-! ## `matches_schema_src`, `supported_src`, `string_expansion_supported_src`, `string_type_src` -/

private theorem option_is_some_and_body_src {T F : Type}
    (inst : core.ops.function.FnOnce F T Bool)
    {fB : F → T → Body pureSignature Bool}
    {o : Option T} {f : F}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hf : ∀ x q' rest' r', AllReplies (LegalReply pureClosures own) q' →
      (fB f x).eval (fB f x).entry q' = ok (r', rest') → inst.call_once f x = ok r')
    (h : (Option.casesOn (motive := fun _ => Body pureSignature Bool) o (Body.lift (ok false)) (fun val => fB f val)).eval
      (Option.casesOn (motive := fun _ => Body pureSignature Bool) o (Body.lift (ok false)) (fun val => fB f val)).entry q = ok (r, rest)) :
    core.option.Option.is_some_and inst o f = ok r := by
  unfold core.option.Option.is_some_and
  revert h
  cases o with
  | none => intro h; exact (body_lift_ok h).1
  | some val => intro h; exact hf val q rest r hq h

private theorem string_schema_matches_schema_src {t : term.Terms}
    {bindings : Array (Option env.Decl) 10#usize} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (hp : ArenaWF t.scope.packed) (he : ArenaWF t.scope.extra)
    (ha : ArenaWF t.scope.level_args) (hl : ArenaWF t.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema t bindings).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema t bindings).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema t bindings = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.eq_body] at h
  unfold nbe.string_schema.matches_schema
  obtain ⟨x0, hx0, h⟩ := body_bind_lift_ok h; refine (congrArg (fun x => Aeneas.Std.bind x _) hx0).trans ?_; rw [bind_ok]
  obtain ⟨x1, hx1, h⟩ := body_bind_lift_ok h; refine (congrArg (fun x => Aeneas.Std.bind x _) hx1).trans ?_; rw [bind_ok]
  obtain ⟨x2, hx2, h⟩ := body_bind_lift_ok h; refine (congrArg (fun x => Aeneas.Std.bind x _) hx2).trans ?_; rw [bind_ok]
  obtain ⟨x3, hx3, h⟩ := body_bind_lift_ok h; refine (congrArg (fun x => Aeneas.Std.bind x _) hx3).trans ?_; rw [bind_ok]
  obtain ⟨x4, hx4, h⟩ := body_bind_lift_ok h; refine (congrArg (fun x => Aeneas.Std.bind x _) hx4).trans ?_; rw [bind_ok]
  obtain ⟨x5, hx5, h⟩ := body_bind_lift_ok h; refine (congrArg (fun x => Aeneas.Std.bind x _) hx5).trans ?_; rw [bind_ok]
  obtain ⟨x6, hx6, h⟩ := body_bind_lift_ok h; refine (congrArg (fun x => Aeneas.Std.bind x _) hx6).trans ?_; rw [bind_ok]
  obtain ⟨x7, hx7, h⟩ := body_bind_lift_ok h; refine (congrArg (fun x => Aeneas.Std.bind x _) hx7).trans ?_; rw [bind_ok]
  obtain ⟨x8, hx8, h⟩ := body_bind_lift_ok h; refine (congrArg (fun x => Aeneas.Std.bind x _) hx8).trans ?_; rw [bind_ok]
  obtain ⟨x9, hx9, h⟩ := body_bind_lift_ok h; refine (congrArg (fun x => Aeneas.Std.bind x _) hx9).trans ?_; rw [bind_ok]
  cases x0 with | none => exact (body_lift_ok h).1 | some v0 =>
  cases x1 with | none => exact (body_lift_ok h).1 | some v1 =>
  cases x2 with | none => exact (body_lift_ok h).1 | some v2 =>
  cases x3 with | none => exact (body_lift_ok h).1 | some v3 =>
  cases x4 with | none => exact (body_lift_ok h).1 | some v4 =>
  cases x5 with | none => exact (body_lift_ok h).1 | some v5 =>
  cases x6 with | none => exact (body_lift_ok h).1 | some v6 =>
  cases x7 with | none => exact (body_lift_ok h).1 | some v7 =>
  cases x8 with | none => exact (body_lift_ok h).1 | some v8 =>
  cases x9 with | none => exact (body_lift_ok h).1 | some v9 =>
  dsimp only at h ⊢
  obtain ⟨ii, hii, h⟩ := body_bind_lift_ok h; refine (congrArg (fun x => Aeneas.Std.bind x _) hii).trans ?_; rw [bind_ok]
  obtain ⟨⟨safe1, safe2⟩, hsafe, h⟩ := body_bind_lift_ok h
  refine (congrArg (fun x => Aeneas.Std.bind x _) hsafe).trans ?_; rw [bind_ok]
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
  cases safe1 with
  | false =>
    replace h := (body_dite_neg (by decide : ¬ (false = true))).symm.trans h
    refine (ite_false_eq _ _).trans ?_
    exact (body_lift_ok h).1
  | true =>
    replace h := (body_dite_pos (rfl : true = true)).symm.trans h
    refine (ite_true_eq _ _).trans ?_
    obtain ⟨b, mid0, hb, h⟩ := body_bind_ok h
    have hb' := closure_2_call_src hp he hl hq hb
    obtain ⟨u0, hu0⟩ := body_prefix _ _ hb
    have hq0 := allReplies_suffix (hu0 ▸ hq)
    refine (congrArg (fun x => Aeneas.Std.bind x _) hb').trans ?_; rw [bind_ok]
    obtain ⟨b1, hb1, h⟩ := body_bind_lift_ok h
    refine (congrArg (fun x => Aeneas.Std.bind x _) hb1).trans ?_; rw [bind_ok]
    obtain ⟨b2, mid1, hb2, h⟩ := body_bind_ok h
    have hb2' : (if b1 = true then
        nbe.string_schema.Syntax.pi
          nbe.string_schema.matches_schema.closure_6.Insts.CoreOpsFunctionFnOnceTupleU32Bool
          nbe.string_schema.matches_schema.closure_7.Insts.CoreOpsFunctionFnOnceTupleU32Bool
          t v1.ty (t, v4, v2) (t, v0)
      else ok false) = ok b2 := by
      cases b1 with
      | true =>
        replace hb2 := (body_dite_pos (rfl : true = true)).symm.trans hb2
        refine (ite_true_eq _ _).trans ?_
        erw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1991755084.LeapRefinement.Host.Twin.Bodies.L010_0.eq_body] at hb2
        exact syntax_pi_body_src hp he hq0
          (fun x q' rest' r' hq' hx => closure_6_src hp he ha hl hq' hx)
          (fun x q' rest' r' hq' hx => closure_7_src hp he ha hq' hx) hb2
      | false =>
        replace hb2 := (body_dite_neg (by decide : ¬ (false = true))).symm.trans hb2
        refine (ite_false_eq _ _).trans ?_
        exact (body_lift_ok hb2).1
    obtain ⟨u1, hu1⟩ := body_prefix _ _ hb2
    have hq1 := allReplies_suffix (hu1 ▸ hq0)
    refine (congrArg (fun x => Aeneas.Std.bind x _) hb2').trans ?_; rw [bind_ok]
    obtain ⟨b3, mid2, hb3, h⟩ := body_bind_ok h
    have hb3' := closure_2_call_src hp he hl hq1 hb3
    obtain ⟨u2, hu2⟩ := body_prefix _ _ hb3
    have hq2 := allReplies_suffix (hu2 ▸ hq1)
    refine (congrArg (fun x => Aeneas.Std.bind x _) hb3').trans ?_; rw [bind_ok]
    obtain ⟨b4, hb4, h⟩ := body_bind_lift_ok h
    refine (congrArg (fun x => Aeneas.Std.bind x _) hb4).trans ?_; rw [bind_ok]
    have htail : ∀ (b5 : Bool) (q' : Cursor pureSignature),
        AllReplies (LegalReply pureClosures own) q' →
        ((Body.lift (nbe.string_schema.matches_schema.closure_4.Insts.CoreOpsFunctionFnTupleShared0DeclOptionU32.call () v4)).bind fun o =>
          (Option.casesOn (motive := fun _ => Body pureSignature Bool) o (Body.lift (ok false)) fun val =>
            Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, v4, t, t) val).bind fun b6 =>
          (Body.lift (nbe.string_schema.matches_schema.closure_4.Insts.CoreOpsFunctionFnTupleShared0DeclOptionU32.call () v5)).bind fun o1 =>
          (Option.casesOn (motive := fun _ => Body pureSignature Bool) o1 (Body.lift (ok false)) fun val =>
            Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, v5, (t, t), t, v4, t) val).bind fun b7 =>
          (Body.lift (nbe.string_schema.matches_schema.closure_4.Insts.CoreOpsFunctionFnTupleShared0DeclOptionU32.call () v6)).bind fun o2 =>
          (Option.casesOn (motive := fun _ => Body pureSignature Bool) o2 (Body.lift (ok false)) fun val =>
            Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, v6, (t, t), t, v4, t) val).bind fun b8 =>
          Body.lift do
            let ii1 ← Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
              (Array.make 7#usize [b, b2, b3, b5, b6, b7, b8])
            let (b9, _) ← core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.all
              nbe.string_schema.matches_schema.closure_13.Insts.CoreOpsFunctionFnMutTupleBoolBool ii1 ()
            ok b9).eval
        ((Body.lift (nbe.string_schema.matches_schema.closure_4.Insts.CoreOpsFunctionFnTupleShared0DeclOptionU32.call () v4)).bind fun o =>
          (Option.casesOn (motive := fun _ => Body pureSignature Bool) o (Body.lift (ok false)) fun val =>
            Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, v4, t, t) val).bind fun b6 =>
          (Body.lift (nbe.string_schema.matches_schema.closure_4.Insts.CoreOpsFunctionFnTupleShared0DeclOptionU32.call () v5)).bind fun o1 =>
          (Option.casesOn (motive := fun _ => Body pureSignature Bool) o1 (Body.lift (ok false)) fun val =>
            Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, v5, (t, t), t, v4, t) val).bind fun b7 =>
          (Body.lift (nbe.string_schema.matches_schema.closure_4.Insts.CoreOpsFunctionFnTupleShared0DeclOptionU32.call () v6)).bind fun o2 =>
          (Option.casesOn (motive := fun _ => Body pureSignature Bool) o2 (Body.lift (ok false)) fun val =>
            Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once (t, v6, (t, t), t, v4, t) val).bind fun b8 =>
          Body.lift do
            let ii1 ← Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
              (Array.make 7#usize [b, b2, b3, b5, b6, b7, b8])
            let (b9, _) ← core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.all
              nbe.string_schema.matches_schema.closure_13.Insts.CoreOpsFunctionFnMutTupleBoolBool ii1 ()
            ok b9).entry q' = ok (r, rest) →
        (do
          let o ← nbe.string_schema.matches_schema.closure_4.Insts.CoreOpsFunctionFnTupleShared0DeclOptionU32.call () v4
          let b6 ← core.option.Option.is_some_and
            nbe.string_schema.matches_schema.closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool o (t, v4, (t, t))
          let o1 ← nbe.string_schema.matches_schema.closure_4.Insts.CoreOpsFunctionFnTupleShared0DeclOptionU32.call () v5
          let b7 ← core.option.Option.is_some_and
            nbe.string_schema.matches_schema.closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool o1 (t, v5, (t, t), (t, v4, t))
          let o2 ← nbe.string_schema.matches_schema.closure_4.Insts.CoreOpsFunctionFnTupleShared0DeclOptionU32.call () v6
          let b8 ← core.option.Option.is_some_and
            nbe.string_schema.matches_schema.closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool o2 (t, v6, (t, t), (t, v4, t))
          let ii1 ← Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
            (Array.make 7#usize [b, b2, b3, b5, b6, b7, b8])
          let (b9, _) ← core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.all
            nbe.string_schema.matches_schema.closure_13.Insts.CoreOpsFunctionFnMutTupleBoolBool ii1 ()
          ok b9) = ok r := by
      intro b5 q' hq' ht
      obtain ⟨o, ho, ht⟩ := body_bind_lift_ok ht; refine (congrArg (fun x => Aeneas.Std.bind x _) ho).trans ?_; rw [bind_ok]
      obtain ⟨b6, m6, hb6, ht⟩ := body_bind_ok ht
      have hb6' := option_is_some_and_body_src
        nbe.string_schema.matches_schema.closure_10.Insts.CoreOpsFunctionFnOnceTupleU32Bool
        hq' (fun x q'' rest'' r'' hq'' hx => closure_10_src (c := (t, v4, t, t)) hp he hp he hl hl hq'' hx) hb6
      obtain ⟨u6, hu6⟩ := body_prefix _ _ hb6
      have hq6 := allReplies_suffix (hu6 ▸ hq')
      refine (congrArg (fun x => Aeneas.Std.bind x _) hb6').trans ?_; rw [bind_ok]
      obtain ⟨o1, ho1, ht⟩ := body_bind_lift_ok ht; refine (congrArg (fun x => Aeneas.Std.bind x _) ho1).trans ?_; rw [bind_ok]
      obtain ⟨b7, m7, hb7, ht⟩ := body_bind_ok ht
      have hb7' := option_is_some_and_body_src
        nbe.string_schema.matches_schema.closure_11.Insts.CoreOpsFunctionFnOnceTupleU32Bool
        hq6 (fun x q'' rest'' r'' hq'' hx => closure_11_src (c := (t, v5, (t, t), t, v4, t)) hp he hp he hl hl hp he ha hl hq'' hx) hb7
      obtain ⟨u7, hu7⟩ := body_prefix _ _ hb7
      have hq7 := allReplies_suffix (hu7 ▸ hq6)
      refine (congrArg (fun x => Aeneas.Std.bind x _) hb7').trans ?_; rw [bind_ok]
      obtain ⟨o2, ho2, ht⟩ := body_bind_lift_ok ht; refine (congrArg (fun x => Aeneas.Std.bind x _) ho2).trans ?_; rw [bind_ok]
      obtain ⟨b8, m8, hb8, ht⟩ := body_bind_ok ht
      have hb8' := option_is_some_and_body_src
        nbe.string_schema.matches_schema.closure_12.Insts.CoreOpsFunctionFnOnceTupleU32Bool
        hq7 (fun x q'' rest'' r'' hq'' hx => closure_12_src (c := (t, v6, (t, t), t, v4, t)) hp he hp he hl hl hp he ha hl hq'' hx) hb8
      refine (congrArg (fun x => Aeneas.Std.bind x _) hb8').trans ?_; rw [bind_ok]
      exact (body_lift_ok ht).1
    cases b4 with
    | true =>
      replace h := (body_dite_pos (rfl : true = true)).symm.trans h
      refine (ite_true_eq _ _).trans ?_
      obtain ⟨b5, mid3, hb5, h⟩ := body_bind_ok h
      erw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.pi.i1499751440.LeapRefinement.Host.Twin.Bodies.L010_0.eq_body] at hb5
      have hb5' := syntax_pi_body_src
        (inst1 := nbe.string_schema.matches_schema.closure_8.Insts.CoreOpsFunctionFnOnceTupleU32Bool)
        (inst2 := nbe.string_schema.matches_schema.closure_9.Insts.CoreOpsFunctionFnOnceTupleU32Bool)
        hp he hq2
        (fun x q' rest' r' hq' hx => closure_8_src hp he ha hq' hx)
        (fun x q' rest' r' hq' hx => closure_9_src hp he ha hq' hx) hb5
      obtain ⟨u3, hu3⟩ := body_prefix _ _ hb5
      have hq3 := allReplies_suffix (hu3 ▸ hq2)
      refine (congrArg (fun x => Aeneas.Std.bind x _) hb5').trans ?_; rw [bind_ok]
      exact htail b5 mid3 hq3 h
    | false =>
      replace h := (body_dite_neg (by decide : ¬ (false = true))).symm.trans h
      refine (ite_false_eq _ _).trans ?_
      exact htail false mid2 hq2 h

private theorem supported_closure_call_mut_src
    {c : nbe.string_schema.supported.closure} {arg : Option U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Option (alloc.sync.Arc env.Decl) × nbe.string_schema.supported.closure}
    (hfmD : ∀ fm, (alloc.sync.Arc.deref c.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.supported.closure.Insts.CoreOpsFunctionFnMutTupleOptionU32OptionShared0ArcDecl.call_mut c arg).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.supported.closure.Insts.CoreOpsFunctionFnMutTupleOptionU32OptionShared0ArcDecl.call_mut c arg).entry q = ok (r, rest)) :
    nbe.string_schema.supported.closure.Insts.CoreOpsFunctionFnMutTupleOptionU32OptionShared0ArcDecl.call_mut c arg = ok r ∧
    r.2 = c := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.supported.closure.Insts.CoreOpsFunctionFnMutTupleOptionU32OptionShared0ArcDecl.call_mut.eq_body] at h
  unfold nbe.string_schema.supported.closure.Insts.CoreOpsFunctionFnMutTupleOptionU32OptionShared0ArcDecl.call_mut
  obtain ⟨o, mid, ho, h⟩ := body_bind_ok h
  have ho' : core.option.Option.and_then
      nbe.string_schema.supported.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleU32OptionShared0ArcDecl arg c = ok o := by
    cases arg with
    | none => exact (body_lift_ok ho).1
    | some val =>
      dsimp only at ho
      rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.supported.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionShared0ArcDecl.call_once.eq_body] at ho
      unfold core.option.Option.and_then
      dsimp only
      unfold nbe.string_schema.supported.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleU32OptionShared0ArcDecl.call_once
      obtain ⟨m, hm, ho⟩ := body_bind_lift_ok ho
      rw [hm, bind_ok]
      cases Result.ok_injective hm
      exact Leap.Host.Accessors.mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hfmD hq ho
  rw [ho', bind_ok]
  have hok := (body_lift_ok h).1
  refine ⟨hok, ?_⟩
  cases Result.ok_injective hok
  rfl

private theorem string_schema_supported_src {t : term.Terms} {env1 : env.Environment} {known : nbe.Known}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hfmD : ∀ fm, (alloc.sync.Arc.deref env1.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hp : ArenaWF t.scope.packed) (he : ArenaWF t.scope.extra)
    (ha : ArenaWF t.scope.level_args) (hl : ArenaWF t.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.supported t env1 known).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.supported t env1 known).entry q = ok (r, rest)) :
    nbe.string_schema.supported t env1 known = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.supported.eq_body] at h
  unfold nbe.string_schema.supported
  obtain ⟨bindings, mid0, hmap, h⟩ := body_bind_ok h
  obtain ⟨u0, hu0⟩ := body_prefix _ _ hmap
  have hq0 := allReplies_suffix (hu0 ▸ hq)
  obtain ⟨xs, midA, hxs, hfrom⟩ := body_bind_ok hmap
  obtain ⟨⟨v0, c0⟩, m0, ha0, hxs⟩ := body_bind_ok hxs
  obtain ⟨ha0', ha0e⟩ := supported_closure_call_mut_src hfmD hq ha0
  obtain ⟨u1, hu1⟩ := body_prefix _ _ ha0; have hq1 := allReplies_suffix (hu1 ▸ hq)
  obtain ⟨y1, my1, hxs, hy1⟩ := body_bind_ok hxs
  obtain ⟨⟨v1, c1⟩, m1, ha1, hxs⟩ := body_bind_ok hxs
  obtain ⟨ha1', ha1e⟩ := supported_closure_call_mut_src (ha0e ▸ hfmD) hq1 ha1
  obtain ⟨u2, hu2⟩ := body_prefix _ _ ha1; have hq2 := allReplies_suffix (hu2 ▸ hq1)
  obtain ⟨y2, my2, hxs, hy2⟩ := body_bind_ok hxs
  obtain ⟨⟨v2, c2⟩, m2, ha2, hxs⟩ := body_bind_ok hxs
  obtain ⟨ha2', ha2e⟩ := supported_closure_call_mut_src (ha1e ▸ ha0e ▸ hfmD) hq2 ha2
  obtain ⟨u3, hu3⟩ := body_prefix _ _ ha2; have hq3 := allReplies_suffix (hu3 ▸ hq2)
  obtain ⟨y3, my3, hxs, hy3⟩ := body_bind_ok hxs
  obtain ⟨⟨v3, c3⟩, m3, ha3, hxs⟩ := body_bind_ok hxs
  obtain ⟨ha3', ha3e⟩ := supported_closure_call_mut_src (ha2e ▸ ha1e ▸ ha0e ▸ hfmD) hq3 ha3
  obtain ⟨u4, hu4⟩ := body_prefix _ _ ha3; have hq4 := allReplies_suffix (hu4 ▸ hq3)
  obtain ⟨y4, my4, hxs, hy4⟩ := body_bind_ok hxs
  obtain ⟨⟨v4, c4⟩, m4, ha4, hxs⟩ := body_bind_ok hxs
  obtain ⟨ha4', ha4e⟩ := supported_closure_call_mut_src (ha3e ▸ ha2e ▸ ha1e ▸ ha0e ▸ hfmD) hq4 ha4
  obtain ⟨u5, hu5⟩ := body_prefix _ _ ha4; have hq5 := allReplies_suffix (hu5 ▸ hq4)
  obtain ⟨y5, my5, hxs, hy5⟩ := body_bind_ok hxs
  obtain ⟨⟨v5, c5⟩, m5, ha5, hxs⟩ := body_bind_ok hxs
  obtain ⟨ha5', ha5e⟩ := supported_closure_call_mut_src (ha4e ▸ ha3e ▸ ha2e ▸ ha1e ▸ ha0e ▸ hfmD) hq5 ha5
  obtain ⟨u6, hu6⟩ := body_prefix _ _ ha5; have hq6 := allReplies_suffix (hu6 ▸ hq5)
  obtain ⟨y6, my6, hxs, hy6⟩ := body_bind_ok hxs
  obtain ⟨⟨v6, c6⟩, m6, ha6, hxs⟩ := body_bind_ok hxs
  obtain ⟨ha6', ha6e⟩ := supported_closure_call_mut_src (ha5e ▸ ha4e ▸ ha3e ▸ ha2e ▸ ha1e ▸ ha0e ▸ hfmD) hq6 ha6
  obtain ⟨u7, hu7⟩ := body_prefix _ _ ha6; have hq7 := allReplies_suffix (hu7 ▸ hq6)
  obtain ⟨y7, my7, hxs, hy7⟩ := body_bind_ok hxs
  obtain ⟨⟨v7, c7⟩, m7, ha7, hxs⟩ := body_bind_ok hxs
  obtain ⟨ha7', ha7e⟩ := supported_closure_call_mut_src (ha6e ▸ ha5e ▸ ha4e ▸ ha3e ▸ ha2e ▸ ha1e ▸ ha0e ▸ hfmD) hq7 ha7
  obtain ⟨u8, hu8⟩ := body_prefix _ _ ha7; have hq8 := allReplies_suffix (hu8 ▸ hq7)
  obtain ⟨y8, my8, hxs, hy8⟩ := body_bind_ok hxs
  obtain ⟨⟨v8, c8⟩, m8, ha8, hxs⟩ := body_bind_ok hxs
  obtain ⟨ha8', ha8e⟩ := supported_closure_call_mut_src (ha7e ▸ ha6e ▸ ha5e ▸ ha4e ▸ ha3e ▸ ha2e ▸ ha1e ▸ ha0e ▸ hfmD) hq8 ha8
  obtain ⟨u9, hu9⟩ := body_prefix _ _ ha8; have hq9 := allReplies_suffix (hu9 ▸ hq8)
  obtain ⟨y9, my9, hxs, hy9⟩ := body_bind_ok hxs
  obtain ⟨⟨v9, c9⟩, m9, ha9, hxs⟩ := body_bind_ok hxs
  obtain ⟨ha9', _⟩ := supported_closure_call_mut_src (ha8e ▸ ha7e ▸ ha6e ▸ ha5e ▸ ha4e ▸ ha3e ▸ ha2e ▸ ha1e ▸ ha0e ▸ hfmD) hq9 ha9
  have hy9' := (body_lift_ok hxs).1
  have hy8' := (body_lift_ok hy9).1
  have hy7' := (body_lift_ok hy8).1
  have hy6' := (body_lift_ok hy7).1
  have hy5' := (body_lift_ok hy6).1
  have hy4' := (body_lift_ok hy5).1
  have hy3' := (body_lift_ok hy4).1
  have hy2' := (body_lift_ok hy3).1
  have hy1' := (body_lift_ok hy2).1
  have hxs' := (body_lift_ok hy1).1
  have hfrom' := (body_lift_ok hfrom).1
  have hml : StdModel.mapList
      nbe.string_schema.supported.closure.Insts.CoreOpsFunctionFnMutTupleOptionU32OptionShared0ArcDecl
      [known.string, known.string_of_list, known.char_, known.char_of_nat,
       known.list, known.list_nil, known.list_cons, known.nat, known.nat_zero, known.nat_succ] env1 = ok xs := by
    dsimp only [StdModel.mapList]
    erw [ha0', bind_ok]; dsimp! (config := {zeta := true, iota := true, proj := true}) only
    erw [ha1', bind_ok]; dsimp! (config := {zeta := true, iota := true, proj := true}) only
    erw [ha2', bind_ok]; dsimp! (config := {zeta := true, iota := true, proj := true}) only
    erw [ha3', bind_ok]; dsimp! (config := {zeta := true, iota := true, proj := true}) only
    erw [ha4', bind_ok]; dsimp! (config := {zeta := true, iota := true, proj := true}) only
    erw [ha5', bind_ok]; dsimp! (config := {zeta := true, iota := true, proj := true}) only
    erw [ha6', bind_ok]; dsimp! (config := {zeta := true, iota := true, proj := true}) only
    erw [ha7', bind_ok]; dsimp! (config := {zeta := true, iota := true, proj := true}) only
    erw [ha8', bind_ok]; dsimp! (config := {zeta := true, iota := true, proj := true}) only
    erw [ha9', bind_ok]; dsimp! (config := {zeta := true, iota := true, proj := true}) only
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at hy9'
    rw [bind_ok] at hy9'
    cases Result.ok_injective hy9'
    cases Result.ok_injective hy8'
    cases Result.ok_injective hy7'
    cases Result.ok_injective hy6'
    cases Result.ok_injective hy5'
    cases Result.ok_injective hy4'
    cases Result.ok_injective hy3'
    cases Result.ok_injective hy2'
    cases Result.ok_injective hy1'
    simp only [bind_ok]
    exact hxs'
  have hmap1 : core.array.Array.map
      nbe.string_schema.supported.closure.Insts.CoreOpsFunctionFnMutTupleOptionU32OptionShared0ArcDecl
      (Array.make 10#usize [
        known.string, known.string_of_list, known.char_, known.char_of_nat,
        known.list, known.list_nil, known.list_cons, known.nat, known.nat_zero,
        known.nat_succ]) env1 = ok bindings := by
    unfold core.array.Array.map
    refine (congrArg (fun x => x >>= _) hml).trans ?_
    exact (Aeneas.Std.bind_tc_ok _ _).trans hfrom'
  refine (congrArg (fun x => Aeneas.Std.bind x _) hmap1).trans ?_; rw [bind_ok]
  obtain ⟨decls, hdecls, h⟩ := body_bind_lift_ok h
  refine (congrArg (fun x => Aeneas.Std.bind x _) hdecls).trans ?_; rw [bind_ok]
  obtain ⟨b, midB, hms, h⟩ := body_bind_ok h
  have hms' := string_schema_matches_schema_src hp he ha hl hq0 hms
  obtain ⟨uB, huB⟩ := body_prefix _ _ hms
  have hqB := allReplies_suffix (huB ▸ hq0)
  refine (congrArg (fun x => Aeneas.Std.bind x _) hms').trans ?_; rw [bind_ok]
  cases b with
  | true =>
    replace h := (body_dite_pos (rfl : true = true)).symm.trans h
    refine (ite_true_eq _ _).trans ?_
    obtain ⟨ofList, hof, h⟩ := body_bind_lift_ok h; rw [hof, bind_ok]
    cases ofList with
    | none => exact (body_lift_ok h).1
    | some val => exact nbe.string_schema.of_list_shape_src hp he ha hl hfmD hqB h
  | false =>
    replace h := (body_dite_neg (by decide : ¬ (false = true))).symm.trans h
    refine (ite_false_eq _ _).trans ?_
    exact (body_lift_ok h).1

=======
>>>>>>> origin/w2-heartbeats
/-- 14a. `nbe.Engine.impl.string_expansion_supported_src` -/
theorem nbe.Engine.impl.string_expansion_supported_src {self : nbe.Engine}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hfmD : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hp : ArenaWF self.t.scope.packed) (he : ArenaWF self.t.scope.extra)
    (ha : ArenaWF self.t.scope.level_args) (hl : ArenaWF self.t.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.string_expansion_supported self).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.string_expansion_supported self).entry q = ok (r, rest)) :
    nbe.Engine.impl.string_expansion_supported self = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.string_expansion_supported.eq_body] at h
  unfold nbe.Engine.impl.string_expansion_supported
  cases hses : self.string_expansion_supported with
  | some val =>
    rw [hses] at h
    exact (body_lift_ok h).1
  | none =>
    rw [hses] at h
    dsimp only at h ⊢
    obtain ⟨sup, mid, hsup, h⟩ := body_bind_ok h
    have hsup' := nbe.string_schema.supported_src hp he ha hl hfmD hq hsup
    rw [hsup', bind_ok]
    exact (body_lift_ok h).1

private theorem string_expansion_supported_env {self self1 : nbe.Engine} {b : Bool}
    (h : nbe.Engine.impl.string_expansion_supported self = ok (b, self1)) :
    self1.env = self.env := by
  unfold nbe.Engine.impl.string_expansion_supported at h
  cases hses : self.string_expansion_supported with
  | some val =>
    rw [hses] at h
    cases Result.ok_injective h
    rfl
  | none =>
    rw [hses] at h
    obtain ⟨sup, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rfl

/-- 14b. `nbe.Engine.string_type_src` -/
theorem nbe.Engine.string_type_src {self : nbe.Engine}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (hfmD : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hfmN : ∀ m, env.Environment.impl.name_map self.env = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnames : ArenaWF self.env.names)
    (hp : ArenaWF self.t.scope.packed) (he : ArenaWF self.t.scope.extra)
    (ha : ArenaWF self.t.scope.level_args) (hl : ArenaWF self.t.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.string_type self).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.string_type self).entry q = ok (r, rest)) :
    nbe.Engine.string_type self = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.string_type.eq_body] at h
  unfold nbe.Engine.string_type
  obtain ⟨⟨b, self1⟩, mid0, hses, h⟩ := body_bind_ok h
  have hses' := nbe.Engine.impl.string_expansion_supported_src hfmD hp he ha hl hq hses
  have haenv : self1.env = self.env := string_expansion_supported_env hses'
  obtain ⟨u0, hu0⟩ := body_prefix _ _ hses
  have hq0 := allReplies_suffix (hu0 ▸ hq)
  refine (congrArg (fun x => Aeneas.Std.bind x _) hses').trans ?_; rw [bind_ok]
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
  cases b with
  | true =>
    replace h := (body_dite_pos (rfl : true = true)).symm.trans h
    refine (ite_true_eq _ _).trans ?_
    obtain ⟨⟨kr, self2⟩, mid1, hk, h⟩ := body_bind_ok h
    have hk' := nbe.Engine.impl.known_src (haenv ▸ hfmD) (haenv ▸ hfmN) (haenv ▸ hnames) hq0 hk
    obtain ⟨u1, hu1⟩ := body_prefix _ _ hk
    have hq1 := allReplies_suffix (hu1 ▸ hq0)
    rw [hk', bind_ok]
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
    cases kr with
    | Err e => exact (body_lift_ok h).1
    | Ok val =>
      dsimp only at h ⊢
      have hkenv : self2.env = self1.env := engine_impl_known_env hk'
      obtain ⟨s, hs, h⟩ := body_bind_lift_ok h; rw [hs, bind_ok]
      obtain ⟨⟨v, self3⟩, mid2, hnm, h⟩ := body_bind_ok h
      have hnm' := nbe.Engine.named_src (hkenv ▸ haenv ▸ hfmD) (hkenv ▸ haenv ▸ hnames) hq1 hnm
      rw [hnm', bind_ok]
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
      exact (body_lift_ok h).1
  | false =>
    replace h := (body_dite_neg (by decide : ¬ (false = true))).symm.trans h
    refine (ite_false_eq _ _).trans ?_
    exact (body_lift_ok h).1

end Leap.Host.Transfer
