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

/-! ### Term writes as checker steps -/

include hF in
/-- A write that replaces only the engine's term scope, as a checker step. While the checker has no
locals, the written store must keep its metadata free of free variables. -/
theorem scope_write_post {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {t' : term.Terms}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en) (hmeta : en.«meta».val = [])
    (hsc : ScopeOnly en.t t') (hok' : StoreOK t'.u.levels t'.scope)
    (hx : ArenaExtends en.t.scope.nodes t'.scope.nodes)
    (hpin : en.locals.val = [] →
      ∀ (k : Nat) (m : scope_backend.Meta), arenaCell t'.scope.«meta» k = some m → m.free.val = 0) :
    QuotePost rows G Δ en { en with t := t' } G := by
  have hu : t'.u = en.t.u := by rw [show t' = { en.t with scope := t'.scope } from hsc]
  obtain ⟨hinv', ho', hX⟩ := hinv.term_step hF ho (lv := en.locals) (lb := en.local_binders) (xs := [])
    (by simp) hok' (by rw [hu]; exact ho.levels) (ho.inst.scope_grow hsc hx) hx
    (by rw [hu]; exact ArenaExtends.refl _)
    (fun k y hk => by
      change en.«meta».val[k]? = some y at hk
      rw [hmeta] at hk
      simp at hk)
    hpin
  exact ⟨hinv', ho', .refl _, .refl _ _, hx, by rw [hu]; exact ArenaExtends.refl _, rfl, rfl, rfl,
    ⟨[], by simp⟩, rfl, hX, rfl⟩

theorem apps_nil {t t' : term.Terms} {f i : U32} {args : Slice U32} (hargs : args.val = [])
    (h : term.Terms.apps t f args = ok (i, t')) : t' = t ∧ i = f := by
  unfold term.Terms.apps SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  cases Result.ok_injective hiter
  unfold term.Terms.apps_loop at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho, -⟩ := slice_next_rest hnext
  simp only [sliceRest, List.drop_zero, hargs, List.head?_nil] at ho
  subst ho
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨rfl, rfl⟩

include hF in
/-- `Terms::apps` on the engine's terms as a checker step: applying to arguments needs the checker's
locals only when there are arguments. -/
theorem apps_post {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {f i : U32} {args : Slice U32} {t' : term.Terms}
    {rf : RawTerm} {ras : List RawTerm}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en) (hmeta : en.«meta».val = [])
    (hloc : args.val ≠ [] → en.locals.val ≠ [])
    (hf : RawTermDenotes (arenaCell en.t.scope.nodes) f rf)
    (hargs : List.Forall₂ (RawTermDenotes (arenaCell en.t.scope.nodes)) args.val ras)
    (h : term.Terms.apps en.t f args = ok (i, t')) :
    QuotePost rows G Δ en { en with t := t' } G ∧
      RawTermDenotes (arenaCell t'.scope.nodes) i (ras.foldl .app rf) := by
  obtain ⟨hok', hx, -, hr⟩ := apps_store_ok ho.store hf hargs h
  refine ⟨scope_write_post hF hinv ho hmeta (apps_scope h) hok' hx (fun hnil => ?_), hr⟩
  by_cases hnil' : args.val = []
  · rw [(apps_nil hnil' h).1]
    exact ho.pin hnil
  · exact absurd hnil (hloc hnil')

include hF in
/-- `Terms::constant` on the engine's terms as a checker step. -/
theorem constant_post {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n i : U32} {us : Slice U32} {t' : term.Terms}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (h : term.Terms.constant en.t n us = ok (i, t')) :
    QuotePost rows G Δ en { en with t := t' } G ∧
      RawTermDenotes (arenaCell t'.scope.nodes) i (.const n us.val) := by
  unfold term.Terms.constant at h
  obtain ⟨ua, hua, h⟩ := bind_eq_ok h
  obtain ⟨hinv', ho', hX, hxN, hxL, -, hr⟩ :=
    hinv.node_step hF ho (n := .Const n ua) (r := .const n (UniverseArgs.toList ua)) rfl
      (fun _ hv => by cases hv) h
  rw [universe_args_toList hua] at hr
  exact ⟨QuotePost.of_terms hinv' ho' hxN hxL hX, hr⟩

/-! ### Instantiating parameters and opening indices -/

include hF in
/-- `inductive::instantiate_pis` loop (`inductive.rs`): an accepted walk reduces to a Π node and
instantiates its body at the next parameter handle, a checker local. -/
theorem instantiate_pis_loop_ok :
    ∀ (iter : core.slice.iter.Iter U32) (c : check.Checker) (ty : U32)
      (out : (core.result.Result U32 (error_ast.Error error.Diagnostic)) × check.Checker),
      inductive.instantiate_pis_loop iter c ty = ok out →
      ∀ ty' ck', out = (.Ok ty', ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → c.en.«meta».val = [] →
      ty.val < arenaLen c.en.t.scope.nodes →
      (∀ p ∈ sliceRest iter, ∃ q, VarOK c.en.t.scope.nodes c.en.locals p q) →
      ∃ G', QuotePost rows G Δ c.en ck'.en G' ∧ ck'.en.«meta».val = [] ∧
        ty'.val < arenaLen ck'.en.t.scope.nodes := by
  partial_induct inductive.instantiate_pis_loop
  intro loop ih iter c ty out h ty' ck' hout G Δ hinv ho hmeta hty hps
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨G, QuotePost.refl hinv ho, hmeta, hty⟩
  | some p =>
    have hcons : sliceRest iter = p :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho1; simp at ho1
      | cons y ys => rw [hr] at ho1 hrest; simp at ho1 hrest; rw [ho1, hrest]
    obtain ⟨⟨r, ck⟩, hpi, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val =>
      obtain ⟨binder, a, b⟩ := val
      obtain ⟨G1, hq1, -, hcell, -⟩ := checker_pi_ok hF hinv ho hty hpi
      have hm1 : ck.en.«meta».val = [] := by rw [hq1.meta]; exact hmeta
      obtain ⟨rbd, hrbd⟩ := hq1.outer.decodes (arenaCell_some_lt hq1.outer.store.terms.nodesWF hcell)
      obtain ⟨ra, rb, rfl, -, hrb⟩ := raw_inv hcell hrbd
      obtain ⟨⟨ty1, t⟩, hsub, h⟩ := bind_eq_ok h
      try simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨q, hq⟩ := hps p (by rw [hcons]; exact List.mem_cons_self)
      have hvq := hq.grow hq1.xN hq1.locals
      have hlt := hvq.lt_len
      obtain ⟨_, _, hcp, _, _⟩ := hvq
      obtain ⟨hq2, hr2⟩ := subst_post hF hq1.inv hq1.outer hm1
        (fun hnil => by rw [hnil] at hlt; simp at hlt) hrb (.free hcp) hsub
      obtain ⟨n2, hn2⟩ := rtd_cell hr2
      obtain ⟨G', hqR, hmR, htyR⟩ := ih _ _ _ _ h ty' ck' rfl G1 Δ hq2.inv hq2.outer hm1
        (arenaCell_some_lt hq2.outer.store.terms.nodesWF hn2)
        (fun p' hp' => by
          obtain ⟨q', hq'⟩ := hps p' (by rw [hcons]; exact List.mem_cons_of_mem _ hp')
          exact ⟨q', hq'.grow ((hq1.trans hq2).xN) (hq1.trans hq2).locals⟩)
      exact ⟨G', (hq1.trans hq2).trans hqR, hmR, htyR⟩

include hF in
/-- `inductive::index_locals` loop (`inductive.rs`): an accepted walk opens one checked local per Π
binder of the reduct, fresh and in order, and stops at a reduct that is not a Π node. -/
theorem index_locals_loop_ok :
    ∀ (c : check.Checker) (ty : U32) (indices : alloc.vec.Vec U32) (e : env.Environment)
      (c1 : synthetic.Context)
      (out : (core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)) × check.Checker),
      inductive.index_locals_loop c ty indices e c1 = ok out →
      ∀ vs ck', out = (.Ok vs, ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → c.en.«meta».val = [] →
      ty.val < arenaLen c.en.t.scope.nodes →
      ∀ qs, OpenedRun c.en.t.scope.nodes c.en.locals indices.val qs →
      ∃ G' qs', QuotePost rows G Δ c.en ck'.en G' ∧ ck'.en.«meta».val = [] ∧
        OpenedRun ck'.en.t.scope.nodes ck'.en.locals vs.val (qs ++ qs') ∧
        (∀ q ∈ qs', c.en.locals.val.length ≤ q.1.val) := by
  partial_induct inductive.index_locals_loop
  intro loop ih c ty indices e c1 out h vs ck' hout G Δ hinv ho hmeta hty qs hopen
  subst hout
  obtain ⟨⟨r, ck⟩, hw, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases r with
  | Err _ =>
    cases Result.ok_injective hs
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok w =>
    obtain ⟨G1, hq1, -, hwlt, -⟩ := checker_whnf_ok hF hinv ho hty hw
    have hm1 : ck.en.«meta».val = [] := by rw [hq1.meta]; exact hmeta
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    obtain ⟨i, hi, hs⟩ := bind_eq_ok hs
    obtain ⟨n, hn, hs⟩ := bind_eq_ok hs
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs1
    cases Result.ok_injective hs1
    simp only [lift] at hi
    cases Result.ok_injective hi
    have hcell := arena_index_cell hq1.outer.store.terms.nodesWF hn
    rw [cast_usize_val] at hcell
    cases n with
    | Pi a b =>
      obtain ⟨rbd, hrbd⟩ := hq1.outer.decodes (arenaCell_some_lt hq1.outer.store.terms.nodesWF hcell)
      obtain ⟨ra, rb, rfl, hra, hrb⟩ := raw_inv hcell hrbd
      obtain ⟨⟨a1, ckU⟩, hun, hs⟩ := bind_eq_ok hs
      try simp only [Aeneas.Std.uncurry_apply_pair] at hs
      obtain ⟨g, rfl, hunr⟩ := unannotated_ok hq1.outer.store.terms.nodesWF hun
      obtain ⟨ra1, hra1, -⟩ := hunr ra hra
      obtain ⟨⟨r1, ck2⟩, hcl, hs⟩ := bind_eq_ok hs
      try simp only [Aeneas.Std.uncurry_apply_pair] at hs
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hs
        cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok val1 =>
        obtain ⟨x, hxlen, hloc2, -, hx2, -, hcellx, -, -, -, -, G2, hq2, hm2⟩ :=
          checked_local_ok hF (ck := { ck with gadgets := some g }) hq1.inv hq1.outer hm1 hcl
        have hq2' : QuotePost rows G1 Δ ck.en ck2.en G2 := hq2
        have hloc2' : ck2.en.locals.val = ck.en.locals.val ++ [(a1, none)] := hloc2
        have hxlen' : x.val = ck.en.locals.val.length := hxlen
        obtain ⟨indices1, hpush, hs⟩ := bind_eq_ok hs
        obtain ⟨⟨ty1, t⟩, hsub, hs⟩ := bind_eq_ok hs
        try simp only [Aeneas.Std.uncurry_apply_pair] at hs
        cases Result.ok_injective hs
        obtain ⟨hq3, hr3⟩ := subst_post hF hq2'.inv hq2'.outer hm2 (by rw [hloc2']; simp)
          (hrb.mono hx2) (.free hcellx) hsub
        have hq13 := (hq1.trans hq2').trans hq3
        have hlocx : ck2.en.locals.val[x.val]? = some (a1, none) := by rw [hloc2', hxlen']; simp
        have hvx : VarOK ck2.en.t.scope.nodes ck2.en.locals val1 (x, ra1) :=
          ⟨a1, none, hcellx, hlocx, hra1.mono hx2⟩
        have hcl0 : c.en.locals.val.length ≤ ck.en.locals.val.length := by
          obtain ⟨ad, had⟩ := hq1.locals
          rw [had]; simp
        have hrun1 : OpenedRun t.scope.nodes ck2.en.locals indices1.val (qs ++ [(x, ra1)]) := by
          rw [Layered.Nbe.vec_push hpush]
          refine ((hopen.grow (hq1.xN.trans hq2'.xN) (hq1.trans hq2').locals).push hvx ?_).grow hq3.xN
            ⟨[], by simp⟩
          intro p hp
          obtain ⟨v, hv⟩ := forall₂_mem_right hopen.1 hp
          have := hv.lt_len
          rw [hxlen']
          omega
        obtain ⟨n1, hn1⟩ := rtd_cell hr3
        obtain ⟨G', qs', hqR, hmR, hrunR, hfresh⟩ := ih _ _ _ _ _ _ h vs ck' rfl G2 Δ hq3.inv hq3.outer hm2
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
    | _ =>
      all_goals
        cases Result.ok_injective hs
        have h' := Result.ok_injective h
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        exact ⟨G1, [], hq1, hm1, by simpa using hopen.grow hq1.xN hq1.locals, fun _ hq => by cases hq⟩

end Layered.Check
