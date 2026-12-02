import Layered.Check.Ctors

/-!
# Recursor Declarations (`inductive.rs`: `recursor_declarations`)

The recursors of a block are built in a fresh local context: the block's parameters are opened as
checker locals by `binder_locals`, then the motives, the minor premises and the declarations follow.
Each phase keeps the checker invariant and opens handles that are checker locals with increasing
indices.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl} (hF : NativeAuthorizedFrame)

include hF in
/-- `Checker::pi` (`check.rs`): an accepted call reduces `e` to a Π node `w`, which is `e` or a certified
reduct of it. -/
theorem checker_pi_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e w a b : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (he : e.val < arenaLen ck.en.t.scope.nodes) (h : check.Checker.pi ck e = ok (.Ok (w, a, b), ck')) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      arenaCell ck'.en.t.scope.nodes w.val = some (.Pi a b) ∧
      (w = e ∨ WhnfCert (engineWorld ck'.en) G'.locals Δ e w) := by
  unfold check.Checker.pi at h
  obtain ⟨⟨r0, ck1⟩, hw, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r0 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok w0 =>
    obtain ⟨G1, hq, hck, hlt, hc⟩ := checker_whnf_ok hF hinv ho he hw
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨n, hn, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
    cases Result.ok_injective hs
    simp only [lift] at hi
    cases Result.ok_injective hi
    have hcell := arena_index_cell hq.outer.store.terms.nodesWF hn
    rw [cast_usize_val] at hcell
    cases n with
    | Pi a0 b0 =>
      have h' := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h'
      exact ⟨G1, hq, hck, hcell, hc⟩
    | _ =>
      all_goals
        unwind h
        all_goals cases (Prod.mk.inj (Result.ok_injective h)).1

include hF in
/-- `inductive::binder_locals` loop (`inductive.rs:1461-1469`): an accepted walk opens one checked
local per peeled Π binder, at the binder's domain stripped of gadget annotations, and instantiates the
body at it. The new handles are fresh locals with increasing indices. -/
theorem binder_locals_loop_ok :
    ∀ (iter : core.ops.range.Range Usize) (c : check.Checker) (ty : U32) (locals : alloc.vec.Vec U32)
      (out : (core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)) × check.Checker),
      inductive.binder_locals_loop iter c ty locals = ok out →
      ∀ vs ck', out = (.Ok vs, ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → c.en.«meta».val = [] →
      ty.val < arenaLen c.en.t.scope.nodes →
      ∀ qs, OpenedRun c.en.t.scope.nodes c.en.locals locals.val qs →
      ∃ G' qs', QuotePost rows G Δ c.en ck'.en G' ∧ ck'.en.«meta».val = [] ∧
        OpenedRun ck'.en.t.scope.nodes ck'.en.locals vs.val (qs ++ qs') ∧
        (∀ q ∈ qs', c.en.locals.val.length ≤ q.1.val) := by
  partial_induct inductive.binder_locals_loop
  intro loop ih iter c ty locals out h vs ck' hout G Δ hinv ho hmeta hty qs hopen
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨G, [], QuotePost.refl hinv ho, hmeta, by simpa using hopen, fun _ hq => by cases hq⟩
  | some _ =>
    obtain ⟨⟨r, ck⟩, hpi, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val =>
      obtain ⟨binder, a, b⟩ := val
      obtain ⟨G1, hq1, hck, hcell, -⟩ := checker_pi_ok hF hinv ho hty hpi
      have hm1 : ck.en.«meta».val = [] := by rw [hq1.meta]; exact hmeta
      obtain ⟨rbd, hrbd⟩ := hq1.outer.decodes (arenaCell_some_lt hq1.outer.store.terms.nodesWF hcell)
      obtain ⟨ra, rb, rfl, hra, hrb⟩ := raw_inv hcell hrbd
      obtain ⟨⟨a1, ckU⟩, hun, h⟩ := bind_eq_ok h
      try simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨g, rfl, hunr⟩ := unannotated_ok hq1.outer.store.terms.nodesWF hun
      obtain ⟨ra1, hra1, -⟩ := hunr ra hra
      obtain ⟨⟨r1, ck2⟩, hcl, h⟩ := bind_eq_ok h
      try simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases r1 with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok val1 =>
        obtain ⟨x, hxlen, hloc2, -, hx2, -, hcellx, -, -, -, -, G2, hq2, hm2⟩ :=
          checked_local_ok hF (ck := { ck with gadgets := some g }) hq1.inv hq1.outer hm1 hcl
        have hq2' : QuotePost rows G1 Δ ck.en ck2.en G2 := hq2
        have hloc2' : ck2.en.locals.val = ck.en.locals.val ++ [(a1, none)] := hloc2
        have hxlen' : x.val = ck.en.locals.val.length := hxlen
        obtain ⟨locals1, hpush, h⟩ := bind_eq_ok h
        obtain ⟨⟨ty1, t⟩, hsub, h⟩ := bind_eq_ok h
        try simp only [Aeneas.Std.uncurry_apply_pair] at h
        obtain ⟨hq3, hr3⟩ := subst_post hF hq2'.inv hq2'.outer hm2 (by rw [hloc2']; simp)
          (hrb.mono hx2) (.free hcellx) hsub
        have hq13 := (hq1.trans hq2').trans hq3
        have hlocx : ck2.en.locals.val[x.val]? = some (a1, none) := by rw [hloc2', hxlen']; simp
        have hvx : VarOK ck2.en.t.scope.nodes ck2.en.locals val1 (x, ra1) :=
          ⟨a1, none, hcellx, hlocx, hra1.mono hx2⟩
        have hcl0 : c.en.locals.val.length ≤ ck.en.locals.val.length := by
          obtain ⟨ad, had⟩ := hq1.locals
          rw [had]; simp
        have hrun1 : OpenedRun t.scope.nodes ck2.en.locals locals1.val (qs ++ [(x, ra1)]) := by
          rw [Layered.Nbe.vec_push hpush]
          refine ((hopen.grow (hq1.xN.trans hq2'.xN) (hq1.trans hq2').locals).push hvx ?_).grow hq3.xN
            ⟨[], by simp⟩
          intro p hp
          obtain ⟨v, hv⟩ := forall₂_mem_right hopen.1 hp
          have := hv.lt_len
          rw [hxlen']
          omega
        obtain ⟨n1, hn1⟩ := rtd_cell hr3
        obtain ⟨G', qs', hqR, hmR, hrunR, hfresh⟩ := ih _ _ _ _ _ h vs ck' rfl G2 Δ hq3.inv hq3.outer hm2
          (arenaCell_some_lt hq3.outer.store.terms.nodesWF hn1) _ hrun1
        refine ⟨G', (x, ra1) :: qs', hq13.trans hqR, hmR, by simpa using hrunR, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · change c.en.locals.val.length ≤ x.val
          omega
        · have := hfresh q hq
          change ck2.en.locals.val.length ≤ q.1.val at this
          rw [hloc2'] at this
          simp at this
          omega

end Layered.Check
