module

public import LeapRefinement.Transfer.Twin.NbeViewImpl
public import LeapRefinement.Transfer.Twin.Synthetic

/-! Transfers for the `nbe.Engine` sources that build on `constant`, `View::class` and
`synthetic::require`: `major_function_expected` looks the constant up and reports the failure through
`Engine::diagnostic`, and `View::impl::known` resolves a name through `synthetic::require` and then
declares it. Both tails are site-free. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `Engine::major_function_expected` on a cursor of legal replies gives the
source equation: the view lift, the declaration lookup through `View::class`, and then a site-free
tail on each arm (a constant when the argument slice is empty, the rebuilt head otherwise), both
reported through the site-free `Engine::diagnostic`. -/
theorem nbe.Engine.major_function_expected_src {self : nbe.Engine} {n : U32} {levels : nbe.List}
    {args : Slice nbe.V} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : nbe.Fail × nbe.Engine}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hw : ArenaWF self.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.major_function_expected self n levels args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.major_function_expected self n levels args).entry q =
      ok (r, rest)) :
    nbe.Engine.major_function_expected self n levels args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.major_function_expected.eq_body] at h
  unfold nbe.Engine.major_function_expected
  obtain ⟨v, h1, h⟩ := body_bind_lift_ok h
  rw [h1]
  first | rw [bind_ok] | rw [Aeneas.Std.bind_tc_ok]
  obtain ⟨c, mid, hcl, h⟩ := body_bind_ok h
  have hvenv : v.env = self.env := by
    unfold nbe.Engine.view at h1
    cases Result.ok_injective h1
    rfl
  have hfmProj : ∀ m, env.Environment.impl.decls self.env = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
    intro m hm fm hfl
    unfold env.Environment.impl.decls at hm
    cases Result.ok_injective hm
    exact hfm fm hfl
  have hfmV : ∀ m, env.Environment.impl.decls v.env = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
    rw [hvenv]
    exact hfmProj
  have hcl' : nbe.View.class v n = ok c := nbe.View.class_src hfmV hq hcl
  obtain ⟨u0, hu0⟩ := body_prefix _ _ hcl
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu0 ▸ hq)
  rw [hcl']
  first | rw [bind_ok] | rw [Aeneas.Std.bind_tc_ok]
  obtain ⟨ie, hie, h⟩ := body_bind_lift_ok h
  rw [hie]
  first | rw [bind_ok] | rw [Aeneas.Std.bind_tc_ok]
  by_cases hb : ie = true
  · replace h := (body_dite_pos hb).symm.trans h
    simp only [hb, ↓reduceIte]
    obtain ⟨a, mid2, hconst, h⟩ := body_bind_ok h
    have hconst' : nbe.Engine.constant self n levels = ok a :=
      nbe.Engine.constant_src hfm hw hq1 hconst
    rw [hconst']
    first | rw [bind_ok] | rw [Aeneas.Std.bind_tc_ok]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hb).symm.trans h
    simp only [hb, ↓reduceIte, Bool.false_eq_true]
    exact (body_lift_ok h).1

/-- A returning pure run of `Engine::impl::known` on a cursor of legal replies gives the source
equation: an unnamed constant is interned through `synthetic::require` (a miss becoming the failure
`Engine::fail` builds), and the handle is then looked up through `Engine::decl`. -/
theorem nbe.Engine.impl.known_src {self : nbe.Engine} {k : Option U32} {what : Str}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result U32 nbe.Fail × nbe.Engine}
    (hfmD : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hfmN : ∀ m, env.Environment.impl.name_map self.env = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hw : ArenaWF self.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known self k what).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known self k what).entry q = ok (r, rest)) :
    nbe.Engine.impl.known self k what = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known.eq_body] at h
  unfold nbe.Engine.impl.known
  cases k with
  | none =>
    dsimp only at h ⊢
    obtain ⟨o, mid, hA, h⟩ := body_bind_ok h
    obtain ⟨u0, hu0⟩ := body_prefix _ _ hA
    have hqmid : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu0 ▸ hq)
    obtain ⟨n1, mid1, hreq, hlift⟩ := body_bind_ok hA
    have hreq' : synthetic.require self.env self.context what = ok n1 :=
      synthetic.require_src hfmN hw hq hreq
    obtain ⟨hv, -⟩ := body_lift_ok hlift
    rw [hreq']
    first | rw [bind_ok] | rw [Aeneas.Std.bind_tc_ok]
    cases n1 with
    | Ok n1' =>
      cases Result.ok_injective hv
      rw [bind_ok]
      dsimp only at h ⊢
      obtain ⟨a, mid2, hdec, h⟩ := body_bind_ok h
      have hdec' : nbe.Engine.decl self n1' = ok a :=
        nbe.Engine.decl_src hfmD hw hqmid hdec
      rw [hdec']
      first | rw [bind_ok] | rw [Aeneas.Std.bind_tc_ok]
      exact (body_lift_ok h).1
    | Err err =>
      rw [hv]
      rw [bind_ok]
      obtain ⟨⟨f, self1⟩, hf, hv'⟩ := bind_eq_ok hv
      cases Result.ok_injective hv'
      dsimp only at h ⊢
      exact (body_lift_ok h).1
  | some k1 =>
    dsimp only at h ⊢
    obtain ⟨v, hv, h⟩ := body_bind_lift_ok h
    cases Result.ok_injective hv
    rw [bind_ok]
    dsimp only at h ⊢
    obtain ⟨a, mid2, hdec, h⟩ := body_bind_ok h
    have hdec' : nbe.Engine.decl self k1 = ok a := nbe.Engine.decl_src hfmD hw hq hdec
    rw [hdec']
    first | rw [bind_ok] | rw [Aeneas.Std.bind_tc_ok]
    exact (body_lift_ok h).1

end Leap.Host.Transfer

end
