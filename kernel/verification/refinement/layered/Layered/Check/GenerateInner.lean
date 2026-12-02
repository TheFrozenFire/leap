import Layered.Check.RecursorDeclarations

/-!
# Generating a Block (`inductive.rs`: `generate_inner`)

The phases of `generate_inner` on a block without nested occurrences: the type formers and the
constructors' parameter domains are checked, the formers and the constructors are declared, the
recursors are generated and declared, and their computation rules installed.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl} (hF : NativeAuthorizedFrame)

/-! ### `check_ctor_param_domains` -/

include hF in
/-- The closure of `inductive.rs:check_ctor_param_domains`: below `np` binders it returns the next
parameter after typing the binder's domain and converting it with the parameter's type; at `np` it
stops the walk. -/
theorem param_domains_closure_ok {G : Ghost} {Δ : Ctx} {np : Usize} {params : Slice U32} {c0 : inductive.Ctor}
    {ck ck' : check.Checker} {count : Usize} {a b : U32} {o : Option U32} {s' : inductive.check_ctor_param_domains.closure}
    (h : inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      (np, params, c0) (ck, count, a, b) = ok (.Ok o, ck', s'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) :
    s' = (np, params, c0) ∧ ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧
      (count = np → o = none) ∧ (count ≠ np → ∃ p, params.val[count.val]? = some p ∧ o = some p) := by
  unfold inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at h
  change (if count = np then _ else _) = _ at h
  split at h
  · rename_i heq
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨rfl, rfl, rfl⟩ := h'
    exact ⟨rfl, G, QuotePost.refl hinv ho, fun _ => rfl, fun hne => absurd heq hne⟩
  · rename_i hne
    obtain ⟨p, hp, h⟩ := bind_eq_ok h
    obtain ⟨pt, hpt, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases s1 with
    | inr x =>
      simp only at h
      cases Result.ok_injective h
      split at hs1
      · obtain ⟨⟨r0, ckI⟩, -, hs1⟩ := bind_eq_ok hs1
        cases r0 with
        | Ok _ => cases Result.ok_injective hs1
        | Err _ => cases Result.ok_injective hs1
      · cases Result.ok_injective hs1
    | inl ckB =>
      have hq0 : ∃ G0, QuotePost rows G Δ ck.en ckB.en G0 := by
        split at hs1
        · obtain ⟨⟨r0, ckI⟩, hinf, hs1'⟩ := bind_eq_ok hs1
          cases r0 with
          | Err _ => cases Result.ok_injective hs1'
          | Ok _ =>
            cases Result.ok_injective hs1'
            obtain ⟨G0, hq0, -, -⟩ := infer_sort_post hF hinv ho hinf
            exact ⟨G0, hq0⟩
        · cases Result.ok_injective hs1
          exact ⟨G, QuotePost.refl hinv ho⟩
      obtain ⟨G0, hq0⟩ := hq0
      simp only at h
      obtain ⟨⟨rd, ckD⟩, hdq, h⟩ := bind_eq_ok h
      try simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases rd with
      | Err _ => cases Result.ok_injective h
      | Ok bv =>
        cases bv with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          unwind h
          all_goals cases Result.ok_injective h
        | true =>
          simp only [↓reduceIte] at h
          have h' := Result.ok_injective h
          simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
          obtain ⟨rfl, rfl, rfl⟩ := h'
          obtain ⟨G3, -, -, hp3, -, -, -, -⟩ := checker_defeq_true (engineWorld ckB.en) hq0.outer.pinD2 hq0.inv hdq
          exact ⟨rfl, G3, hq0.trans (QuotePost.of_engine hq0.outer hp3), fun heq => absurd heq hne,
            fun _ => ⟨p, Layered.Nbe.slice_index_usize_eq hp, rfl⟩⟩

#print axioms param_domains_closure_ok

include hF in
/-- `Checker::telescope` with the closure of `check_ctor_param_domains`: an accepted walk over a
constructor type keeps the checker invariant. -/
theorem param_domains_tele_loop_ok (np : Usize) (params : Slice U32) (c0 : inductive.Ctor) :
    ∀ (self : check.Checker) (next : inductive.check_ctor_param_domains.closure) (values : alloc.vec.Vec U32)
      (body : U32)
      (out : (core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)) × check.Checker),
      check.Checker.telescope_loop inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic self next values body = ok out → next = (np, params, c0) →
      ∀ vs rest ck', out = (.Ok (vs, rest), ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld self.en) G Δ self.en → OuterOK rows self.en →
        self.en.«meta».val = [] →
      ∀ rb, RawTermDenotes (arenaCell self.en.t.scope.nodes) body rb →
      ∀ pqs, List.Forall₂ (VarOK self.en.t.scope.nodes self.en.locals) params.val pqs →
      ∀ m, m ≤ params.val.length → values.val = params.val.take m →
      ∃ G', QuotePost rows G Δ self.en ck'.en G' := by
  partial_induct check.Checker.telescope_loop
  intro loop ih self next values body out h hnext vs rest ck' hout G Δ hinv ho hmeta rb hrb pqs hps m hm hvals
  subst next hout
  obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs4
  cases Result.ok_injective hs4
  simp only [lift] at hi2
  cases Result.ok_injective hi2
  have hcell := arena_index_cell ho.store.terms.nodesWF hn
  rw [cast_usize_val] at hcell
  have hdv : (alloc.vec.Vec.deref values).val = params.val.take m := by
    rw [← hvals]; simp [alloc.vec.Vec.deref]
  have hlen : values.val.length = m := by rw [hvals]; simp; omega
  have hargs : List.Forall₂ (RawTermDenotes (arenaCell self.en.t.scope.nodes)) (alloc.vec.Vec.deref values).val
      ((pqs.take m).map fun q => RawTerm.free q.1) := by
    rw [hdv]; exact varOK_args (forall₂_take' m hps)
  have hloc : (alloc.vec.Vec.deref values).val ≠ [] → self.en.locals.val ≠ [] := by
    intro hne hnil
    rw [hdv] at hne
    obtain ⟨p, ps', hp⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨q, hq⟩ := forall₂_mem_left hps (List.mem_of_mem_take (by rw [hp]; exact List.mem_cons_self))
    have := hq.lt_len
    rw [hnil] at this
    simp at this
  cases n with
  | Pi a b =>
    obtain ⟨ra, rb1, rfl, hra, hrb1⟩ := raw_inv hcell hrb
    obtain ⟨⟨d, t⟩, hsm, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hqS, -⟩ := subst_many_post hF hinv ho hmeta hloc hra hargs hsm
    obtain ⟨⟨⟨r, self1⟩, next1⟩, hcm, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨r3, ck3, s3⟩, ho3c, hcm⟩ := bind_eq_ok hcm
    have hcm' := Result.ok_injective hcm
    simp only [Prod.mk.injEq] at hcm'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hcm'
    cases r3 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok o =>
      obtain ⟨rfl, G1, hq1, hnone, hsome⟩ := param_domains_closure_ok hF ho3c hqS.inv hqS.outer
      have hm1 : ck3.en.«meta».val = [] := by rw [hq1.meta]; exact hmeta
      cases o with
      | none =>
        simp only at h
        obtain ⟨⟨rest0, t1⟩, hsm2, h⟩ := bind_eq_ok h
        try simp only [Aeneas.Std.uncurry_apply_pair] at h
        have h' := Result.ok_injective h
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
        have hq01 := hqS.trans hq1
        obtain ⟨hqS2, -⟩ := subst_many_post hF hq1.inv hq1.outer hm1
          (fun hne => by obtain ⟨ad, had⟩ := hq01.locals; rw [had]; simp [hloc hne])
          (hrb.mono hq01.xN) (hargs.imp fun _ _ h => h.mono hq01.xN) hsm2
        exact ⟨G1, hq01.trans hqS2⟩
      | some v =>
        simp only at h
        obtain ⟨values1, hv1, h⟩ := bind_eq_ok h
        have hv1v := Layered.Nbe.vec_push hv1
        have hcnt : alloc.vec.Vec.len values ≠ np := fun heq => by cases hnone heq
        obtain ⟨p, hp, hpv⟩ := hsome hcnt
        cases hpv
        have hlv : (alloc.vec.Vec.len values).val = m := by simp [alloc.vec.Vec.len, hlen]
        rw [hlv] at hp
        obtain ⟨hlt, hpe⟩ := List.getElem?_eq_some_iff.mp hp
        have hq01 := hqS.trans hq1
        obtain ⟨G', hq'⟩ := ih _ _ _ _ _ h rfl vs rest ck' rfl G1 Δ hq1.inv hq1.outer hm1 rb1
          (hrb1.mono hq01.xN) pqs (hps.imp fun _ _ hv => hv.grow hq01.xN hq01.locals) (m + 1) (by omega)
          (by rw [hv1v, hvals, List.take_add_one, List.getElem?_eq_getElem hlt, hpe]; rfl)
        exact ⟨G', hq01.trans hq'⟩
  | _ =>
    all_goals
      obtain ⟨⟨rest0, t⟩, hsm, h⟩ := bind_eq_ok h
      try simp only [Aeneas.Std.uncurry_apply_pair] at h
      have h' := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
      obtain ⟨hqS, -⟩ := subst_many_post hF hinv ho hmeta hloc hrb hargs hsm
      exact ⟨G, hqS⟩

include hF in
/-- `inductive::check_ctor_param_domains` loop (`inductive.rs:1131-1150`): every constructor's walk
keeps the checker invariant. -/
theorem check_ctor_param_domains_loop_ok (params : Slice U32) (np : Usize) :
    ∀ (iter : core.slice.iter.Iter inductive.Ctor) (ck : check.Checker)
      (out : (core.result.Result Unit (error_ast.Error error.Diagnostic)) × check.Checker),
      inductive.check_ctor_param_domains_loop params iter ck np = ok out →
      ∀ ck', out = (.Ok (), ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld ck.en) G Δ ck.en → OuterOK rows ck.en → ck.en.«meta».val = [] →
      (∀ c ∈ sliceRest iter, c.d.ty.val < arenaLen ck.en.t.scope.nodes) →
      ∀ pqs, List.Forall₂ (VarOK ck.en.t.scope.nodes ck.en.locals) params.val pqs →
      ∃ G', QuotePost rows G Δ ck.en ck'.en G' := by
  partial_induct inductive.check_ctor_param_domains_loop
  intro loop ih iter ck out h ck' hout G Δ hinv ho hmeta htys pqs hps
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    simp only at h
    cases (Prod.mk.inj (Result.ok_injective h)).2
    exact ⟨G, QuotePost.refl hinv ho⟩
  | some c =>
    simp only at h
    obtain ⟨⟨r, ck1⟩, htel, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val =>
      obtain ⟨vs, rest⟩ := val
      simp only at h
      have hc : c ∈ sliceRest iter := by
        cases hr : sliceRest iter with
        | nil => rw [hr] at ho1; simp at ho1
        | cons x xs => rw [hr] at ho1; simp at ho1; rw [ho1]; exact List.mem_cons_self
      obtain ⟨rc, hrc⟩ := ho.decodes (htys c hc)
      unfold check.Checker.telescope at htel
      obtain ⟨G1, hq1⟩ := param_domains_tele_loop_ok hF np params c ck _ _ _ _ htel rfl vs rest ck1 rfl G Δ hinv ho
        hmeta rc hrc pqs hps 0 (Nat.zero_le _) (by simp [alloc.vec.Vec.new])
      obtain ⟨G', hq'⟩ := ih iter1 ck1 _ h ck' rfl G1 Δ hq1.inv hq1.outer (by rw [hq1.meta]; exact hmeta)
        (fun c' hc' => lt_of_lt_of_le (htys c' (by rw [hrest] at hc'; exact List.mem_of_mem_tail hc'))
          (arenaLen_le_of_extends ho.store.terms.nodesWF hq1.outer.store.terms.nodesWF hq1.xN))
        pqs (hps.imp fun _ _ hv => hv.grow hq1.xN hq1.locals)
      exact ⟨G', hq1.trans hq'⟩

include hF in
/-- `inductive::check_ctor_param_domains` (`inductive.rs:1131-1150`) keeps the checker invariant. -/
theorem check_ctor_param_domains_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {ctors : Slice inductive.Ctor}
    {params : Slice U32} {np : Usize}
    (h : inductive.check_ctor_param_domains ck ctors params np = ok (.Ok (), ck'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) (hmeta : ck.en.«meta».val = [])
    (htys : ∀ c ∈ ctors.val, c.d.ty.val < arenaLen ck.en.t.scope.nodes)
    {pqs : List (U32 × RawTerm)} (hps : List.Forall₂ (VarOK ck.en.t.scope.nodes ck.en.locals) params.val pqs) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' := by
  unfold inductive.check_ctor_param_domains at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  exact check_ctor_param_domains_loop_ok hF params np _ ck _ h ck' rfl G Δ hinv ho hmeta
    (by simpa [sliceRest] using htys) pqs hps

#print axioms param_domains_tele_loop_ok
#print axioms check_ctor_param_domains_ok

include hF in
/-- `inductive::check_formers_and_domains` (`inductive.rs:979-989`): the type formers are certified
as `check_type_formers_ok` states, read after the constructors' parameter domains are checked. -/
theorem check_formers_and_domains_ok {G : Ghost} {Δ : Ctx} {ck : check.Checker} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {np : Usize} {params : alloc.vec.Vec U32}
    {out : (core.result.Result (U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)) ×
      check.Checker × alloc.vec.Vec U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) (hmeta : ck.en.«meta».val = [])
    (htys : ∀ ind ∈ inds.val, ind.d.ty.val < arenaLen ck.en.t.scope.nodes)
    (hctys : ∀ c ∈ ctors.val, c.d.ty.val < arenaLen ck.en.t.scope.nodes)
    (hparams : params.val = [])
    (h : inductive.check_formers_and_domains ck inds ctors np params = ok out) :
    ∀ res ils, out.1 = .Ok (res, ils) →
      ∃ G' ul, QuotePost rows G Δ ck.en out.2.1.en G' ∧ LvlEval (arenaCell out.2.1.en.t.u.levels) res ul ∧
        (∀ ind ∈ inds.val,
          FormerCert (engineWorld out.2.1.en) G'.locals Δ out.2.1.en out.2.2 np.val
            ind.d.ty (np.val + ind.indices.val) ul) ∧
        (∃ pqs, OpenedRun out.2.1.en.t.scope.nodes out.2.1.en.locals out.2.2.val pqs) ∧
        (inds.val ≠ [] → out.2.2.val.length = np.val) := by
  intro res ils hout
  unfold inductive.check_formers_and_domains at h
  obtain ⟨⟨r, ck1, params1⟩, htf, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r with
  | Err _ => cases Result.ok_injective h; cases hout
  | Ok v =>
    simp only at h
    obtain ⟨⟨r1, ck2⟩, hpd, h⟩ := bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r1 with
    | Err _ => cases Result.ok_injective h; cases hout
    | Ok _ =>
      cases Result.ok_injective h
      obtain ⟨G1, ul, hq1, hres, hall, ⟨pqs, hrun⟩, hlen⟩ :=
        check_type_formers_ok hF hinv ho hmeta htys hparams htf res ils hout
      have hq01 := hq1
      obtain ⟨G2, hq2⟩ := check_ctor_param_domains_ok hF hpd hq1.inv hq1.outer (by rw [hq1.meta]; exact hmeta)
        (fun c hc => lt_of_lt_of_le (hctys c hc)
          (arenaLen_le_of_extends ho.store.terms.nodesWF hq1.outer.store.terms.nodesWF hq1.xN))
        (by simpa [alloc.vec.Vec.deref] using hrun.1)
      refine ⟨G2, ul, hq1.trans hq2, LvlEval.mono hq2.xL hres, fun ind hind => (hall ind hind).mono hq2.wx
        hq2.ghost.locals hq2.xN hq2.xL hq2.locals (List.prefix_refl _), ⟨pqs, hrun.grow hq2.xN hq2.locals⟩, hlen⟩

#print axioms check_formers_and_domains_ok

/-! ### `has_recursive_ctor` -/

/-- The domains of the Π binders a term starts with. -/
def piDoms : RawTerm → List RawTerm
  | .pi a b => a :: piDoms b
  | _ => []

/-- `inductive::has_recursive_binder` loop (`inductive.rs:1187-1195`): a walk that finds no
occurrence of `names` certifies that no leading Π domain has one. -/
theorem has_recursive_binder_loop_false (names : Slice U32) (t : term.Terms) (ev : env.Environment)
    (ctx : synthetic.Context) :
    ∀ ty, inductive.has_recursive_binder_loop names t ev ctx ty = ok false → InMemoryArenaWF t.scope.nodes →
      ∀ raw, RawTermDenotes (arenaCell t.scope.nodes) ty raw → ∀ a ∈ piDoms raw,
        ¬ Occ names.val (inductive.literal_has_occ ev ctx (Array.to_slice term.NAT_LITERAL_NAMES) names = ok true)
          (inductive.literal_has_occ ev ctx (Array.to_slice term.STRING_LITERAL_NAMES) names = ok true) a := by
  partial_induct inductive.has_recursive_binder_loop
  intro loop ih ty h hw raw hr a ha
  obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs4
  cases Result.ok_injective hs4
  simp only [lift] at hi2
  cases Result.ok_injective hi2
  have hcell := arena_index_cell hw hn
  rw [cast_usize_val] at hcell
  cases n with
  | Pi a' b' =>
    obtain ⟨ra, rb, rfl, hra, hrb⟩ := raw_inv hcell hr
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    cases b1 with
    | true => cases Result.ok_injective h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact has_occ_false hw hra hb1
      · exact ih b' h hw rb hrb a ha
  | _ =>
    all_goals
      cases hr <;> first
        | (rename_i _ _ hc; rw [hcell] at hc; cases hc; done)
        | (simp [piDoms] at ha)

/-- `inductive::has_recursive_ctor` loop (`inductive.rs:1179-1186`). -/
theorem has_recursive_ctor_loop_false (names : Slice U32) (t : term.Terms) (ev : env.Environment)
    (ctx : synthetic.Context) :
    ∀ iter, inductive.has_recursive_ctor_loop names iter t ev ctx = ok false → InMemoryArenaWF t.scope.nodes →
      ∀ c ∈ sliceRest iter, ∀ raw, RawTermDenotes (arenaCell t.scope.nodes) c.d.ty raw → ∀ a ∈ piDoms raw,
        ¬ Occ names.val (inductive.literal_has_occ ev ctx (Array.to_slice term.NAT_LITERAL_NAMES) names = ok true)
          (inductive.literal_has_occ ev ctx (Array.to_slice term.STRING_LITERAL_NAMES) names = ok true) a := by
  partial_induct inductive.has_recursive_ctor_loop
  intro loop ih iter h hw c hc raw hr a ha
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    cases hr' : sliceRest iter with
    | nil => rw [hr'] at hc; cases hc
    | cons x xs => rw [hr'] at ho1; simp at ho1
  | some c1 =>
    simp only at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b with
    | true => cases Result.ok_injective h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hr' : sliceRest iter with
      | nil => rw [hr'] at ho1; simp at ho1
      | cons x xs =>
        rw [hr'] at ho1 hc hrest
        simp at ho1
        subst ho1
        rcases List.mem_cons.mp hc with rfl | hc
        · exact has_recursive_binder_loop_false names t ev ctx _ hb hw raw hr a ha
        · exact ih iter1 h hw c (by rw [hrest]; exact hc) raw hr a ha

/-- `inductive::has_recursive_ctor` (`inductive.rs:1179-1186`): when it reports no recursive
constructor, no leading Π domain of any constructor type has an occurrence of `names`. -/
theorem has_recursive_ctor_false {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {ctors : Slice inductive.Ctor} {names : Slice U32} (hw : InMemoryArenaWF t.scope.nodes)
    (h : inductive.has_recursive_ctor t ev ctx ctors names = ok false) :
    ∀ c ∈ ctors.val, ∀ raw, RawTermDenotes (arenaCell t.scope.nodes) c.d.ty raw → ∀ a ∈ piDoms raw,
      ¬ Occ names.val (inductive.literal_has_occ ev ctx (Array.to_slice term.NAT_LITERAL_NAMES) names = ok true)
          (inductive.literal_has_occ ev ctx (Array.to_slice term.STRING_LITERAL_NAMES) names = ok true) a := by
  unfold inductive.has_recursive_ctor at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  intro c hc
  exact has_recursive_ctor_loop_false names t ev ctx _ h hw c (by simpa [sliceRest] using hc)

#print axioms has_recursive_ctor_false

end Layered.Check
