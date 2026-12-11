module

public import LeapRefinement.Transfer.Twin.Env
public import LeapRefinement.Transfer.Twin.Term

/-! Transfers for the `nbe.Engine` sources, bottom-up by level. `unknown_decl` is
`Environment::unknown_constant` followed by a site-free `Engine::fail`, so it goes on
`env.Environment.unknown_constant_src`. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (arena_try_get_transfer)
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `Engine::unknown_decl` on a cursor of legal replies gives the source equation. -/
theorem nbe.Engine.unknown_decl_src {self : nbe.Engine} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : nbe.Fail × nbe.Engine}
    (hw : ArenaWF self.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.unknown_decl self n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.unknown_decl self n).entry q = ok (r, rest)) :
    nbe.Engine.unknown_decl self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.unknown_decl.eq_body] at h
  unfold nbe.Engine.unknown_decl
  obtain ⟨e1, mid, he, h⟩ := body_bind_ok h
  have he' : env.Environment.unknown_constant self.env n = ok e1 :=
    env.Environment.unknown_constant_src hw hq he
  rw [he', bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `Engine::positive_under_loop` on a cursor of legal replies gives the source equation.
The loop carries its whole state in the tuple; its only read is `term.Universes::positive` on the store's universes,
and the recursive call is in tail position. -/
theorem nbe.Engine.positive_under_loop_src {s : nbe.Store} {own : Option InputId}
    {params args : Slice U32} {p : U32} {i : Usize}
    {q rest : Cursor pureSignature} {w : Sum Bool Unit}
    (hw : ArenaWF s.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.positive_under_loop params args s p i).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.positive_under_loop params args s p i).entry q =
      ok (w, rest)) :
    nbe.Engine.positive_under_loop params args s p i = ok w := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.positive_under_loop.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (x : Slice U32 × Slice U32 × nbe.Store × U32 × Usize)
      (q : Cursor pureSignature) (w : Sum Bool Unit) _ => ArenaWF x.2.2.1.u.levels →
      AllReplies (LegalReply pureClosures own) q →
      nbe.Engine.positive_under_loop x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 = ok w)
    _ ?_ () (params, args, s, p, i) q w rest h hw hq
  intro _ ⟨params', args', s', p', i'⟩ callCore hcall q' w' mid' hrun hw' hq'
  dsimp only at hrun hw' ⊢
  rw [nbe.Engine.positive_under_loop]
  by_cases hi : i' < Slice.len params'
  · replace hrun := (evalWith_dite_pos hi).symm.trans hrun
    simp only [hi, ↓reduceIte]
    obtain ⟨i2, h2, hrun⟩ := bind_lift_ok hrun
    rw [h2, bind_ok]
    by_cases hp : i2 = p'
    · replace hrun := (evalWith_dite_pos hp).symm.trans hrun
      simp only [hp, ↓reduceIte]
      obtain ⟨i3, h3, hrun⟩ := bind_lift_ok hrun
      rw [h3, bind_ok]
      obtain ⟨b, mid2, hpos, hrun⟩ := bind_body_ok hrun
      have hpos' : term.Universes.positive s'.u i3 = ok b :=
        term.Universes.positive_src (self := s'.u) (a := i3) (r := b) hw' hq' hpos
      rw [hpos', bind_ok]
      exact (MBody.evalWith_lift_ok hrun).1
    · replace hrun := (evalWith_dite_neg hp).symm.trans hrun
      simp only [hp, ↓reduceIte]
      obtain ⟨i3, h3, hrun⟩ := bind_lift_ok hrun
      rw [h3, bind_ok]
      exact hcall () (params', args', s', p', i3) _ _ _ (MBody.evalWith_call_ok hrun) hw' hq'
  · replace hrun := (evalWith_dite_neg hi).symm.trans hrun
    simp only [hi, ↓reduceIte]
    exact (MBody.evalWith_lift_ok hrun).1

/-- A returning pure run of `Engine::decl` on a cursor of legal replies gives the source equation.
The lookup is `Environment::get_opt`; a hit re-lifts `Ok val` with the engine unchanged, a miss goes
through `Engine::unknown_decl` and pairs the `Err` with its state. -/
theorem nbe.Engine.decl_src {self : nbe.Engine} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : core.result.Result env.Decl nbe.Fail × nbe.Engine}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hw : ArenaWF self.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl self n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl self n).entry q = ok (r, rest)) :
    nbe.Engine.decl self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.decl.eq_body] at h
  unfold nbe.Engine.decl
  obtain ⟨a, mid, hg, h⟩ := body_bind_ok h
  have hg' : env.Environment.get_opt self.env n = ok a :=
    env.Environment.get_opt_src hfm hq hg
  obtain ⟨u, hu⟩ := body_prefix _ _ hg
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu ▸ hq)
  rw [hg', bind_ok]
  cases a with
  | none =>
    obtain ⟨e1, mid2, hd, h⟩ := body_bind_ok h
    have hd' : nbe.Engine.unknown_decl self n = ok e1 :=
      nbe.Engine.unknown_decl_src hw hq1 hd
    rw [hd', bind_ok]
    exact (body_lift_ok h).1
  | some val =>
    exact (body_lift_ok h).1

end Leap.Host.Transfer

end
