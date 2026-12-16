import Layered.Check.RecursorDeclarations
import Layered.Check.EnvOps
import Layered.Check.PackageVerdicts

/-!
# Generating a Block (`inductive.rs`: `generate_inner`)

The phases of `generate_inner` on a block without nested occurrences: the type formers and the
constructors' parameter domains are checked, the formers and the constructors are declared, the
recursors are generated and declared, and their computation rules installed.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement hiding World
open Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl}

/-! ### `check_ctor_param_domains` -/

/-- The closure of `inductive.rs:check_ctor_param_domains`: below `np` binders it returns the next
parameter after typing the binder's domain and converting it with the parameter's type; at `np` it
stops the walk. -/
theorem param_domains_closure_ok {G : Ghost} {Δ : Ctx} {np : Usize} {params : Slice U32} {c0 : inductive.Ctor}
    {ck ck' : check.Checker} {count : Usize} {a b : U32} {o : Option U32} {s' : inductive.check_ctor_param_domains.closure}
    (h : inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      (np, params, c0) (ck, count, a, b) = Result.ok (.Ok o, ck', s'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) :
    s' = (np, params, c0) ∧ ck'.gadgets = ck.gadgets ∧ ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧
      (count = np → o = none) ∧ (count ≠ np → ∃ p, params.val[count.val]? = some p ∧ o = some p) := by
  erw [inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_def] at h
  change (if count = np then _ else _) = _ at h
  split at h
  · rename_i heq
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨rfl, rfl, rfl⟩ := h'
    exact ⟨rfl, rfl, G, QuotePost.refl hinv ho, fun _ => rfl, fun hne => absurd heq hne⟩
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
      have hq0 : ∃ G0, QuotePost rows G Δ ck.en ckB.en G0 ∧ ckB.gadgets = ck.gadgets := by
        split at hs1
        · obtain ⟨⟨r0, ckI⟩, hinf, hs1'⟩ := bind_eq_ok hs1
          cases r0 with
          | Err _ => cases Result.ok_injective hs1'
          | Ok _ =>
            cases Result.ok_injective hs1'
            obtain ⟨G0, hq0, hckI, -⟩ := infer_sort_post hinv ho hinf
            exact ⟨G0, hq0, (congrArg check.Checker.gadgets hckI).trans rfl⟩
        · cases Result.ok_injective hs1
          exact ⟨G, QuotePost.refl hinv ho, rfl⟩
      obtain ⟨G0, hq0, hgB⟩ := hq0
      simp only at h
      obtain ⟨⟨rd, ckD⟩, hdq, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases rd with
      | Err _ => cases Result.ok_injective h
      | Ok bv =>
        cases bv with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          unwind h
          cases Result.ok_injective h
        | true =>
          simp only [↓reduceIte] at h
          have h' := Result.ok_injective h
          simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
          obtain ⟨rfl, rfl, rfl⟩ := h'
          obtain ⟨G3, -, -, hp3, hckD, -, -, -⟩ := checker_defeq_true (engineWorld ckB.en) hq0.inv hdq
          exact ⟨rfl, ((congrArg check.Checker.gadgets hckD).trans rfl).trans hgB, G3, hq0.trans (QuotePost.of_engine hq0.outer hp3), fun heq => absurd heq hne,
            fun _ => ⟨p, Layered.Nbe.slice_index_usize_eq hp, rfl⟩⟩

#print axioms param_domains_closure_ok

/-- `Checker::telescope` with the closure of `check_ctor_param_domains`: an accepted walk over a
constructor type keeps the checker invariant. -/
theorem param_domains_tele_loop_ok (np : Usize) (params : Slice U32) (c0 : inductive.Ctor) :
    ∀ (self : check.Checker) (next : inductive.check_ctor_param_domains.closure) (values : alloc.vec.Vec U32)
      (body : U32)
      (out : (core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)) × check.Checker),
      check.Checker.telescope_loop inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic self next values body = Result.ok out → next = (np, params, c0) →
      ∀ vs rest ck', out = (.Ok (vs, rest), ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld self.en) G Δ self.en → OuterOK rows self.en →
        ∀ rb, RawTermDenotes (termCell self.en.t.scope) body rb →
      ∀ pqs, List.Forall₂ (VarOK self.en.t.scope self.en.locals) params.val pqs →
      ∀ m, m ≤ params.val.length → values.val = params.val.take m →
      ck'.gadgets = self.gadgets ∧ ∃ G', QuotePost rows G Δ self.en ck'.en G' := by
  partial_induct check.Checker.telescope_loop
  intro loop ih self next values body out h hnext vs rest ck' hout G Δ hinv ho rb hrb pqs hps m hm hvals
  subst next hout
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
  obtain ⟨nv, hview, h⟩ := bind_eq_ok h
  obtain ⟨n, hcell⟩ := rawTermDenotes_cell hrb
  have node := view_node_cell hview hcell
  have hdv : (alloc.vec.Vec.deref values).val = params.val.take m := by
    rw [← hvals]; simp [alloc.vec.Vec.deref]
  have hlen : values.val.length = m := by rw [hvals]; simp; omega
  have hargs : List.Forall₂ (RawTermDenotes (termCell self.en.t.scope)) (alloc.vec.Vec.deref values).val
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
  cases nv with
  | Pi a b =>
    change n = .Pi a b at node
    subst n
    obtain ⟨ra, rb1, rfl, hra, hrb1⟩ := raw_inv hcell hrb
    obtain ⟨⟨d, t⟩, hsm, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hqS, -⟩ := subst_many_post hinv ho hloc hra hargs hsm
    obtain ⟨⟨⟨r, self1⟩, next1⟩, hcm, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨r3, ck3, s3⟩, ho3c, hcm⟩ := bind_eq_ok hcm
    have hcm' := Result.ok_injective hcm
    simp only [Prod.mk.injEq] at hcm'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hcm'
    cases r3 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok o =>
      obtain ⟨rfl, hg3, G1, hq1, hnone, hsome⟩ := param_domains_closure_ok ho3c hqS.inv hqS.outer
      cases o with
      | none =>
        simp only at h
        obtain ⟨⟨rest0, t1⟩, hsm2, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        have h' := Result.ok_injective h
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
        have hq01 := hqS.trans hq1
        obtain ⟨hqS2, -⟩ := subst_many_post hq1.inv hq1.outer
          (fun hne => by obtain ⟨ad, had⟩ := hq01.locals; rw [had]; simp [hloc hne])
          (hrb.mono hq01.xN.cells) (hargs.imp fun _ _ h => h.mono hq01.xN.cells) hsm2
        exact ⟨hg3, G1, hq01.trans hqS2⟩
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
        obtain ⟨hg', G', hq'⟩ := ih _ _ _ _ _ h rfl vs rest ck' rfl G1 Δ hq1.inv hq1.outer rb1
          (hrb1.mono hq01.xN.cells) pqs (hps.imp fun _ _ hv => hv.grow hq01.xN hq01.locals) (m + 1) (by omega)
          (by rw [hv1v, hvals, List.take_add_one, List.getElem?_eq_getElem hlt, hpe]; rfl)
        exact ⟨hg'.trans hg3, G', hq01.trans hq'⟩
  | _ =>
    obtain ⟨⟨rest0, t⟩, hsm, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
    obtain ⟨hqS, -⟩ := subst_many_post hinv ho hloc hrb hargs hsm
    exact ⟨rfl, G, hqS⟩

/-- `inductive::check_ctor_param_domains` loop (`inductive.rs:1131-1150`): every constructor's walk
keeps the checker invariant. -/
theorem check_ctor_param_domains_loop_ok (params : Slice U32) (np : Usize) :
    ∀ (iter : core.slice.iter.Iter inductive.Ctor) (ck : check.Checker)
      (out : (core.result.Result Unit (error_ast.Error error.Diagnostic)) × check.Checker),
      inductive.check_ctor_param_domains_loop params iter ck np = Result.ok out →
      ∀ ck', out = (.Ok (), ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld ck.en) G Δ ck.en → OuterOK rows ck.en → (∀ c ∈ sliceRest iter, c.d.ty.val < termLen ck.en.t.scope) →
      ∀ pqs, List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) params.val pqs →
      ck'.gadgets = ck.gadgets ∧ ∃ G', QuotePost rows G Δ ck.en ck'.en G' := by

  partial_induct inductive.check_ctor_param_domains_loop
  intro loop ih iter ck out h ck' hout G Δ hinv ho htys pqs hps
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    simp only at h
    cases (Prod.mk.inj (Result.ok_injective h)).2
    exact ⟨rfl, G, QuotePost.refl hinv ho⟩
  | some c =>
    simp only at h
    obtain ⟨⟨r, ck1⟩, htel, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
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
      erw [check.Checker.telescope.eq_def] at htel
      obtain ⟨hg1, G1, hq1⟩ := param_domains_tele_loop_ok np params c ck _ _ _ _ htel rfl vs rest ck1 rfl G Δ hinv ho
        rc hrc pqs hps 0 (Nat.zero_le _) (by simp [alloc.vec.Vec.new])
      obtain ⟨hg', G', hq'⟩ := ih iter1 ck1 _ h ck' rfl G1 Δ hq1.inv hq1.outer
        (fun c' hc' => lt_of_lt_of_le (htys c' (by rw [hrest] at hc'; exact List.mem_of_mem_tail hc'))
          (arenaLen_le_of_extends ho.store.terms.store.packed hq1.outer.store.terms.store.packed hq1.xN.packed))
        pqs (hps.imp fun _ _ hv => hv.grow hq1.xN hq1.locals)
      exact ⟨hg'.trans hg1, G', hq1.trans hq'⟩

/-- `inductive::check_ctor_param_domains` (`inductive.rs:1131-1150`) keeps the checker invariant. -/
theorem check_ctor_param_domains_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {ctors : Slice inductive.Ctor}
    {params : Slice U32} {np : Usize}
    (h : inductive.check_ctor_param_domains ck ctors params np = Result.ok (.Ok (), ck'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (htys : ∀ c ∈ ctors.val, c.d.ty.val < termLen ck.en.t.scope)
    {pqs : List (U32 × RawTerm)} (hps : List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) params.val pqs) :
    ck'.gadgets = ck.gadgets ∧ ∃ G', QuotePost rows G Δ ck.en ck'.en G' := by
  unfold inductive.check_ctor_param_domains at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  exact check_ctor_param_domains_loop_ok params np _ ck _ h ck' rfl G Δ hinv ho
    (by simpa [sliceRest] using htys) pqs hps

#print axioms param_domains_tele_loop_ok
#print axioms check_ctor_param_domains_ok

/-- `inductive::check_formers_and_domains` (`inductive.rs:979-989`): the type formers are certified
as `check_type_formers_ok` states, read after the constructors' parameter domains are checked. -/
theorem check_formers_and_domains_ok {G : Ghost} {Δ : Ctx} {ck : check.Checker} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {np : Usize} {params : alloc.vec.Vec U32}
    {out : (core.result.Result (U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)) ×
      check.Checker × alloc.vec.Vec U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (htys : ∀ ind ∈ inds.val, ind.d.ty.val < termLen ck.en.t.scope)
    (hctys : ∀ c ∈ ctors.val, c.d.ty.val < termLen ck.en.t.scope)
    (hcls : ∀ ind ∈ inds.val, RawScoped ck.en.t.scope ind.d.ty (fun _ => False))
    (hparams : params.val = []) (hgI : GadgetsInv ck.en.t rows ck.gadgets)
    (h : inductive.check_formers_and_domains ck inds ctors np params = Result.ok out) :
    ∀ res ils, out.1 = .Ok (res, ils) →
      ∃ G' ul, QuotePost rows G Δ ck.en out.2.1.en G' ∧ LvlEval (arenaCell out.2.1.en.t.u.levels) res ul ∧
        (∀ ind ∈ inds.val,
          FormerCert (engineWorld out.2.1.en) G'.locals Δ out.2.1.en out.2.1.gadgets out.2.2 np.val
            ind.d.ty (np.val + ind.indices.val) ul) ∧
        (∃ pqs, OpenedRun out.2.1.en.t.scope out.2.1.en.locals out.2.2.val pqs ∧
          TeleScoped (fun _ => False) pqs ∧
          ((∀ ind ∈ inds.val, RawLit ck.en.t.scope ind.d.ty) →
            (∀ n d, rows n = some d → ∀ root ∈ declRoots d, RawLit ck.en.t.scope root) →
            ∀ q ∈ pqs, ¬ RawHasLit strGate q.2) ∧
          (inds.val ≠ [] → ValueFree out.2.1.en.locals pqs)) ∧
        GadgetsInv out.2.1.en.t rows out.2.1.gadgets ∧ (∀ g, ck.gadgets = some g → out.2.1.gadgets = some g) ∧
        (inds.val ≠ [] → out.2.2.val.length = np.val) ∧ ils.val.length = inds.val.length ∧
        ∀ s (hs : s < inds.val.length), ∃ xs, xs.length = np.val + (inds.val[s]'hs).indices.val ∧
            ∃ l, (s = 0 → l = res) ∧ FormerCertCleanAt (engineWorld out.2.1.en) G'.locals Δ out.2.1.en out.2.1.gadgets out.2.2 (inds.val[s]'hs).d.ty np.val xs ul l ∧
            (∀ k (hk : k < xs.length) xi, termCell out.2.1.en.t.scope (xs[k]'hk).1.val = some (.Free xi) →
              ∀ ty val, out.2.1.en.locals.val[xi.val]? = some (ty, val) → val = none) ∧
            ∀ k (hk : k < xs.length), BinderPolarity (engineWorld out.2.1.en) G'.locals Δ out.2.1.en out.2.1.gadgets
              (decide (s = 0)) np.val k (xs[k]'hk) := by

  intro res ils hout
  unfold inductive.check_formers_and_domains at h
  obtain ⟨⟨r, ck1, params1⟩, htf, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r with
  | Err _ => cases Result.ok_injective h; cases hout
  | Ok v =>
    simp only at h
    obtain ⟨⟨r1, ck2⟩, hpd, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r1 with
    | Err _ => cases Result.ok_injective h; cases hout
    | Ok _ =>
      cases Result.ok_injective h
      obtain ⟨G1, ul, hq1, hres, hall, ⟨pqs, hrun, hTP, hlitP, hvfP⟩, hgI1, hmono1, hlen, hils, hallC⟩ :=
        check_type_formers_ok hinv ho htys hcls hparams hgI htf res ils hout
      have hq01 := hq1
      obtain ⟨hg2, G2, hq2⟩ := check_ctor_param_domains_ok hpd hq1.inv hq1.outer
        (fun c hc => lt_of_lt_of_le (hctys c hc)
          (arenaLen_le_of_extends ho.store.terms.store.packed hq1.outer.store.terms.store.packed hq1.xN.packed))
        (by simpa [alloc.vec.Vec.deref] using hrun.1)
      refine ⟨G2, ul, hq1.trans hq2, LvlEval.mono hq2.xL hres, fun ind hind => (hall ind hind).mono hq2.wx
        hq2.ghost.locals hq2.xN hq2.xL hq2.locals (List.prefix_refl _) (fun g0 h0 => hg2.trans h0),
        ⟨pqs, hrun.grow hq2.xN hq2.locals, hTP, hlitP, fun hne => (hvfP hne).grow hq2.locals fun q hq => by
          obtain ⟨v, hv⟩ := forall₂_mem_right hrun.1 hq
          exact hv.lt_len⟩, by rw [hg2]; exact hgI1.mono hq2.xN hq2.xL,
        fun g0 h0 => hg2.trans (hmono1 g0 h0), hlen, hils, fun s hs => ?_⟩
      obtain ⟨xs, hl, l, hlvl, hc, hvf, hpol⟩ := hallC s hs
      exact ⟨xs, hl, l, hlvl, hc.mono hq2.wx hq2.ghost.locals hq2.xN hq2.xL hq2.locals (List.prefix_refl _)
        (fun g0 h0 => hg2.trans h0), binders_valueFree_grow hvf hc.binder_cells hq2.xN hq2.locals,
        fun k hk => (hpol k hk).mono hq2.wx hq2.ghost.locals hq2.xN hq2.locals (fun g0 h0 => hg2.trans h0)⟩

#print axioms check_formers_and_domains_ok

#print axioms check_formers_and_domains_ok


/-! ### Declaring the formers and the constructors -/

/-- A declaration's own facts that make it admissible: its type is closed, a reserved name is safe
and total, and its name is interned. -/
def DeclFacts (t : term.Terms) (ev : env.Environment) (d : env.Decl) : Prop :=
  TermClosed t d.ty ∧
    (∀ text, arenaCell ev.names d.name.val = some text → text ∈ reservedTexts →
      d.unsafe_ = false ∧ d.«partial» = false) ∧
    d.name.val < arenaLen ev.names

/-- The row `declare_constructors` installs for a constructor. -/
def ctorRow (np : Usize) (c : inductive.Ctor) : env.Decl :=
  { c.d with kind := .Constructor c.induct np c.fields }

theorem RowOK.ctorRow {t : term.Terms} {ev : env.Environment} {np : Usize} {c : inductive.Ctor}
    (hd : DeclFacts t ev c.d) (hf : c.fields.val ≤ 2 ^ 32) : RowOK t ev (ctorRow np c) := by
  obtain ⟨hty, hsafe, hname⟩ := hd
  refine ⟨hty, ?_, ?_, ?_, ?_, hsafe, hname, ?_⟩
  · intro _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; cases hk
  · intro _ _ _ hk; cases hk; exact hf
  · intro _ hk; cases hk

/-- `inductive::declare_constructors` loop (`inductive.rs:3002-3013`): the constructor rows are
installed in order and keep the environment invariant. -/
theorem declare_constructors_loop_ok (np : Usize) {t : term.Terms} {ctx : synthetic.Context} :
    ∀ (iter : core.slice.iter.Iter inductive.Ctor) (inp : parse.Input)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.declare_constructors_loop iter inp np = Result.ok res → res.1 = .Ok () →
      ∀ rows, EnvOK t inp.env ctx rows →
      (∀ c ∈ sliceRest iter, DeclFacts t inp.env c.d ∧ c.fields.val ≤ 2 ^ 32) →
      res.2 = { inp with env := res.2.env, context := res.2.context, generations := res.2.generations } ∧
      ContextProgress res.2 inp ∧ res.2.env.names = inp.env.names ∧
        res.2.env.name_map = inp.env.name_map ∧ res.2.env.name_keys = inp.env.name_keys ∧
        res.2.env.name_intern = inp.env.name_intern ∧
        (∀ (n : U32) (d : env.Decl), rows n = some d → ((sliceRest iter).foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name
          (some (ctorRow np c))) rows) n = some d) ∧
        EnvOK t res.2.env ctx ((sliceRest iter).foldl (fun r c => Function.update r c.d.name
          (some (ctorRow np c))) rows) ∧
        (EnvOK t inp.env inp.context rows → EnvOK t inp.env synthetic.Context.LIVE rows →
          EnvOK t res.2.env res.2.context ((sliceRest iter).foldl
          (fun r c => Function.update r c.d.name (some (ctorRow np c))) rows)) := by
  partial_induct inductive.declare_constructors_loop
  intro loop ih iter inp res h hok rows hE hcs
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    simp only at h
    cases Result.ok_injective h
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho1; simp at ho1
    rw [hnil]
    exact ⟨rfl, ContextProgress.refl _, rfl, rfl, rfl, rfl, fun _ _ h => h, hE, fun h _ => h⟩
  | some c =>
    simp only at h
    obtain ⟨d, hd, h⟩ := bind_eq_ok h
    have := decl_clone_eq hd
    subst this
    obtain ⟨⟨r, input1⟩, hins, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err _ => cases Result.ok_injective h; cases hok
    | Ok _ =>
      simp only at h
      have hcons : sliceRest iter = c :: sliceRest iter1 := by
        cases hr : sliceRest iter with
        | nil => rw [hr] at ho1; simp at ho1
        | cons x xs => rw [hr] at ho1 hrest; simp at ho1; rw [ho1, hrest]; rfl
      obtain ⟨hdf, hf⟩ := hcs c (by rw [hcons]; exact List.mem_cons_self)
      have hrow : RowOK t inp.env (ctorRow np c) := RowOK.ctorRow hdf hf
      obtain ⟨hrec, hprog⟩ := insert_decl_frame hins
      have hins' := insert_decl_env hins
      have hE' := hE.insert hins' hrow
      obtain ⟨hnone, -, hnames, hmap, hkeys, hint⟩ := env_insert_rows hE.table hins'
      obtain ⟨ihrec, ihprog, hn2, hm2, hk2, hi2, hsub2, ihplain, ihcond⟩ := ih iter1 input1 res h hok _ hE' (fun c' hc' => by
        obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hcs c' (by rw [hcons]; exact List.mem_cons_of_mem _ hc')
        exact ⟨⟨h1, fun text hc ht => h2 text (by rw [← hnames]; exact hc) ht, by rw [hnames]; exact h3⟩, h4⟩)
      rw [hcons, List.foldl_cons]
      exact ⟨by rw [ihrec, hrec], ihprog.trans hprog, by rw [hn2]; exact hnames,
        by rw [hm2]; exact hmap, by rw [hk2]; exact hkeys, by rw [hi2]; exact hint,
        fun n d hn => by
          have hnone' : rows c.d.name = none := hnone
          have hne : n ≠ c.d.name := fun he => by rw [he, hnone'] at hn; cases hn
          apply hsub2 n d
          rw [Function.update_of_ne hne]
          exact hn,
        ihplain, fun hEc hLc => ihcond (insert_decl_envOK_context hins hrow hEc hLc) (hLc.insert hins' hrow)⟩

/-- `inductive::declare_constructors` (`inductive.rs:3002-3013`). -/
theorem declare_constructors_ok {t : term.Terms} {ctx : synthetic.Context} {inp inp' : parse.Input}
    {ctors : Slice inductive.Ctor} {np : Usize} {rows : U32 → Option env.Decl}
    (h : inductive.declare_constructors inp ctors np = Result.ok (.Ok (), inp')) (hE : EnvOK t inp.env ctx rows)
    (hcs : ∀ c ∈ ctors.val, DeclFacts t inp.env c.d ∧ c.fields.val ≤ 2 ^ 32) :
    inp' = { inp with env := inp'.env, context := inp'.context, generations := inp'.generations } ∧
      ContextProgress inp' inp ∧ inp'.env.names = inp.env.names ∧ inp'.env.name_map = inp.env.name_map ∧
      inp'.env.name_keys = inp.env.name_keys ∧ inp'.env.name_intern = inp.env.name_intern ∧
      (∀ (n : U32) (d : env.Decl), rows n = some d → (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow np c))) rows) n
        = some d) ∧
      EnvOK t inp'.env ctx (ctors.val.foldl (fun r c => Function.update r c.d.name (some (ctorRow np c))) rows) ∧
        (EnvOK t inp.env inp.context rows → EnvOK t inp.env synthetic.Context.LIVE rows →
          EnvOK t inp'.env inp'.context
          (ctors.val.foldl (fun r c => Function.update r c.d.name (some (ctorRow np c))) rows)) := by
  unfold inductive.declare_constructors at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  simpa [sliceRest] using declare_constructors_loop_ok np _ inp _ h rfl rows hE (by simpa [sliceRest] using hcs)

#print axioms declare_constructors_ok

theorem try_get_cell {α : Type} [Leap.EndStatement.ArenaRecord α] {a : verified_arena.Arena α} {i : Usize} {x : α}
    (h : verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a i = Result.ok (some x)) : arenaCell a i.val = some x := by
  unfold arenaCell
  split
  · dsimp only
    rename_i hle
    have hEq : Usize.ofNatCore i.val (by
        have hlt : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
          simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
          have : 0 < 2 ^ System.Platform.numBits := by positivity
          omega
        omega) = i := UScalar.eq_of_val_eq rfl
    have h' : verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a (Usize.ofNatCore i.val (by
        have hlt : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
          simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
          have : 0 < 2 ^ System.Platform.numBits := by positivity
          omega
        omega)) = Result.ok (some x) := by rw [hEq]; exact h
    split
    · rename_i hex
      have hspec := h'.symm.trans (Classical.choose_spec hex)
      exact (Result.ok_injective hspec).symm
    · rename_i hnex
      exact absurd ⟨_, h'⟩ hnex
  · rename_i hgt
    exact absurd (by scalar_tac) hgt

theorem vec_u32_ne_false {v1 v2 : alloc.vec.Vec U32}
    (h : alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32 v1 v2 = Result.ok false) : v1.val = v2.val := by
  unfold alloc.vec.partial_eq.PartialEqVec.ne at h
  split at h
  · rename_i hlen
    have hu : ∀ x y : U32, core.cmp.PartialEqU32.ne x y = Result.ok (!decide (x = y)) := fun _ _ => rfl
    have key : ∀ (xs ys : List U32), xs.length = ys.length →
        List.anyM (fun x => match x with | (x0, x1) => core.cmp.PartialEqU32.ne x0 x1) (xs.zip ys) = Result.ok false →
        xs = ys := by
      intro xs
      induction xs with
      | nil => intro ys hl _; cases ys with | nil => rfl | cons _ _ => simp at hl
      | cons x xs ih =>
        intro ys hl hany
        cases ys with
        | nil => simp at hl
        | cons y ys =>
          rw [List.zip_cons_cons, List.anyM_cons] at hany
          change (core.cmp.PartialEqU32.ne x y >>= fun b => if b = true then pure true else
            List.anyM (fun x : U32 × U32 => match x with | (x0, x1) => core.cmp.PartialEqU32.ne x0 x1)
              (xs.zip ys)) = Result.ok false at hany
          rw [hu x y, bind_tc_ok] at hany
          by_cases hxy : x = y
          · subst hxy
            simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hany
            rw [ih ys (by simpa using hl) hany]
          · simp only [hxy, decide_false, Bool.not_false, ↓reduceIte] at hany
            have hp : (pure true : Result Bool) = Result.ok true := rfl
            rw [hp] at hany
            exact absurd (Result.ok_injective hany) (by decide)
    exact key _ _ (by simpa [alloc.vec.Vec.length] using hlen) h
  · cases Result.ok_injective h


/-- `declare_checked_inductives`' loop stops early only with an error. -/
theorem declare_checked_inductives_loop_err (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (names : Slice U32) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp : parse.Input) (recursive : Bool) (result : U32)
      (out : _root_.Sum parse.Input ((core.result.Result Unit (error_ast.Error error.Diagnostic)) × parse.Input)),
      inductive.declare_checked_inductives_loop inds ctors names iter inp recursive result = Result.ok out →
      ∀ r inp', out = .inr (r, inp') → ∃ e, r = .Err e := by
  partial_induct inductive.declare_checked_inductives_loop
  intro loop ih iter inp recursive result out h0 r inp' hout
  obtain ⟨⟨o, iter1⟩, hnext, hA⟩ := bind_eq_ok h0
  simp only [Aeneas.Std.uncurry_apply_pair] at hA
  cases o with
  | none => cases Result.ok_injective hA; cases hout
  | some p =>
    obtain ⟨i1, index⟩ := p
    simp only at hA
    obtain ⟨v, -, hA⟩ := bind_eq_ok hA
    obtain ⟨b, -, hA⟩ := bind_eq_ok hA
    obtain ⟨sres, hs, hA⟩ := bind_eq_ok hA
    cases sres with
    | inl p1 =>
      obtain ⟨r1, e1⟩ := p1
      simp only at hA
      cases Result.ok_injective hA
      cases hout
      unwind hs
      all_goals cases Result.ok_injective hs
      all_goals exact ⟨_, rfl⟩
    | inr t =>
      obtain ⟨i2, b1, i3, z⟩ := t
      simp only at hA
      exact ih _ _ _ _ _ hA r inp' hout


theorem intoIter_next_cases {α : Type} {it it' : alloc.vec.into_iter.IntoIter α} {o : Option α}
    (h : alloc.vec.into_iter.IteratorIntoIter.next it = Result.ok (o, it')) :
    (o = none ∧ it.val = []) ∨ ∃ q, o = some q ∧ it.val = q :: it'.val := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next at h
  split at h
  · rename_i heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inl ⟨rfl, heq⟩
  · rename_i hd tl heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inr ⟨hd, rfl, by rw [alloc.vec.Vec.from_val]; exact heq⟩



/-! ### Declaring the recursors and installing their rules -/

/-- A declaration with the rules of a recursor dropped. -/
def clearRules (d : env.Decl) : env.Decl :=
  match d.kind with
  | .Recursor i i1 i2 i3 _ b i4 => { d with kind := .Recursor i i1 i2 i3 (alloc.vec.Vec.new env.Rule) b i4 }
  | _ => d

theorem clone_decls_val : ∀ (l : List env.Decl) out,
    List.clone env.Decl.Insts.CoreCloneClone.clone l = Result.ok out → out.val = l := by
  intro l
  induction l with
  | nil => intro out h; cases Result.ok_injective h; rfl
  | cons d rest ih =>
    intro out h
    simp only [List.clone, List.mapM_with_length] at h
    obtain ⟨tail, htail, h⟩ := bind_eq_ok h
    obtain ⟨hd, hhd, h⟩ := bind_eq_ok h
    have h1 := ih _ htail
    have h2 := decl_clone_eq hhd
    cases Result.ok_injective h
    simp only [h1, h2]

theorem without_rules_loop_val (orig : List env.Decl) :
    ∀ (iter : core.slice.iter.IterMut env.Decl) (back : core.slice.iter.IterMut env.Decl → core.slice.iter.IterMut env.Decl)
      (out : core.slice.iter.IterMut env.Decl),
      inductive.without_rules_loop iter back = Result.ok out → iter.slice.val = orig → ∀ expected,
      (∀ final : core.slice.iter.IterMut env.Decl, final.slice.val.length = orig.length →
        (∀ j (hj : j < orig.length), iter.i ≤ j → final.slice.val[j]? = some (clearRules (orig[j]'hj))) →
        (back final).slice.val = expected) →
      out.slice.val = expected := by
  partial_induct inductive.without_rules_loop
  intro loop ih iter back out h hsl expected hk
  unfold core.slice.iter.IteratorIterMut.next at h
  dsimp only at h
  split at h
  · rename_i hlt
    have hlt' : iter.i < orig.length := by rw [← hsl]; simpa [Slice.len] using hlt
    simp only [bind_ok] at h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    have hx : iter.slice[iter.i] = orig[iter.i]'hlt' := List.getElem_of_eq hsl _
    have hstep : ∀ final : core.slice.iter.IterMut env.Decl, final.slice.val.length = orig.length →
        (∀ j (hj : j < orig.length), iter.i + 1 ≤ j → final.slice.val[j]? = some (clearRules (orig[j]'hj))) →
        ∀ y, y = clearRules (orig[iter.i]'hlt') →
        (back { final with slice := final.slice.setAtNat iter.i y }).slice.val = expected := by
      intro final hlen hfin y hy
      apply hk _ (by simp [Slice.setAtNat, Slice.from_val, hlen])
      intro j hj hij
      simp only [Slice.setAtNat, Slice.from_val]
      by_cases hji : iter.i = j
      · subst hji; rw [List.getElem?_set_self (by omega), hy]
      · rw [List.getElem?_set_ne hji]; exact hfin j hj (by omega)
    revert h
    cases hk' : iter.slice[iter.i].kind with
    | Recursor i i1 i2 i3 rules b i4 =>
      intro h
      simp only [alloc.vec.Vec.clear, bind_ok] at h
      refine ih _ _ out h hsl expected fun final hlen hfin => hstep final hlen hfin _ ?_
      rw [← hx]
      simp [clearRules, hk']
    | _ =>
      intro h

      refine ih _ _ out h hsl expected fun final hlen hfin => hstep final hlen hfin _ ?_
      rw [← hx]
      simp [clearRules, hk']
  · rename_i hge
    simp only [bind_ok] at h
    cases Result.ok_injective h
    apply hk iter (by rw [hsl])
    intro j hj hij
    have : iter.i < iter.slice.len := by simp [Slice.len, hsl]; omega
    exact absurd this hge

/-- `inductive::without_rules` (`inductive.rs:1723-1731`) drops every recursor's rules. -/
theorem without_rules_val {recs : Slice env.Decl} {out : alloc.vec.Vec env.Decl}
    (h : inductive.without_rules recs = Result.ok out) : out.val = recs.val.map clearRules := by
  unfold inductive.without_rules at h
  obtain ⟨copied, hcopy, h⟩ := bind_eq_ok h
  unfold alloc.slice.Slice.to_vec Slice.clone at hcopy
  obtain ⟨sl, hsl, hcopy⟩ := bind_eq_ok hcopy
  obtain ⟨l, hl, hsl⟩ := bind_eq_ok hsl
  have hsame := clone_decls_val _ _ hl
  cases Result.ok_injective hsl
  cases Result.ok_injective hcopy
  simp only [MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
    core.slice.Slice.iter_mut, bind_ok] at h
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  simp only [bind_ok] at h
  obtain ⟨res, hloop, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have := without_rules_loop_val recs.val _ _ res hloop (by simpa [Slice.from_val] using hsame)
    (recs.val.map clearRules) (fun final hlen hfin => by
      apply List.ext_getElem?
      intro j
      by_cases hj : j < recs.val.length
      · rw [hfin j hj (Nat.zero_le _)]; simp [hj]
      · have h1 : recs.val.length ≤ j := by omega
        rw [List.getElem?_eq_none (by rw [hlen]; exact h1), List.getElem?_eq_none (by simpa using h1)])
  simpa [alloc.vec.Vec.val, alloc.vec.Vec.deref, Slice.from_val] using this

theorem RowOK.clear_rules {t : term.Terms} {ev : env.Environment} {d : env.Decl} (h : RowOK t ev d) :
    RowOK t ev (clearRules d) := by
  unfold clearRules
  split
  · rename_i i i1 i2 i3 rules b i4 hk
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    refine ⟨h1, ?_, ?_, ?_, ?_, h6, h7, ?_⟩
    · intro _ _ hk'; cases hk'
    · intro _ _ _ _ rules' _ _ r hk' hr; cases hk'; simp [alloc.vec.Vec.new] at hr
    · intro _ _ _ _ _ _ _ _ _ hk'; cases hk'
    · intro _ _ _ hk'; cases hk'
    · intro _ hk'; cases hk'
  · exact h

/-- `inductive::replace` keeps the environment invariant when the new row is admissible. -/
theorem EnvOK.replace {t : term.Terms} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    {inp inp' : parse.Input} {d : env.Decl}
    (hE : EnvOK t inp.env ctx rows) (h : inductive.replace inp d = Result.ok inp') (hrow : RowOK t inp.env d) :
    EnvOK t inp'.env ctx (Function.update rows d.name (some d)) ∧ inp' = { inp with env := inp'.env } := by
  obtain ⟨hty, hval, hrhs, hres, hfields, hsafe, hnamed, hquot⟩ := hrow
  obtain ⟨htab, hnames, hmap, -, -, -⟩ := replace_rows hE.table h
  have hflatD : inp'.env.decls.flat = inp.env.decls.flat := by
    unfold inductive.replace at h
    simp only [lift, alloc.sync.Arc.new, bind_ok] at h
    obtain ⟨e1, hpu, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact env_put_decls_flat_ok hpu
  have hinp : inp' = { inp with env := inp'.env } := by
    unfold inductive.replace at h
    simp only [lift, alloc.sync.Arc.new, bind_ok] at h
    obtain ⟨e1, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rfl
  have hres' : ∀ text, synthetic.resolve inp'.env ctx text = synthetic.resolve inp.env ctx text := by
    intro text
    unfold synthetic.resolve
    simp only [env.Environment.impl.name_map, hmap]
  have row : ∀ n d', Function.update rows d.name (some d) n = some d' →
      (n = d.name ∧ d' = d) ∨ rows n = some d' := by
    intro n d' hn
    by_cases e : n = d.name
    · subst e; simp at hn; exact .inl ⟨rfl, hn.symm⟩
    · rw [Function.update_of_ne e] at hn; exact .inr hn
  refine ⟨⟨htab, fun n d' hn => ?_, fun n d' val hints hn hk' => ?_,
    fun n d' np ni nm nmin rules k' ind r hn hk' hm => ?_,
    fun n d' np ni ctors rec refl nst all res idx hn hk' => ?_, fun n d' parent cparams fields hn hk' => ?_,
    fun n d' text hn hc ht => ?_, fun text n ht hr => ?_, fun n d' hn => ?_, hnames ▸ hE.namesWF,
    fun fm hfm => hE.declsFlat fm (hflatD ▸ hfm), hmap ▸ hE.nameMapFlat,
    fun n d' q hn hk' => ?_⟩, hinp⟩
  · rcases row n d' hn with ⟨-, rfl⟩ | e
    · exact hty
    · exact hE.tyClosed n d' e
  · rcases row n d' hn with ⟨-, rfl⟩ | e
    · exact hval val hints hk'
    · exact hE.valueClosed n d' val hints e hk'
  · rcases row n d' hn with ⟨-, rfl⟩ | e
    · exact hrhs np ni nm nmin rules k' ind r hk' hm
    · exact hE.rhsClosed n d' np ni nm nmin rules k' ind r e hk' hm
  · rcases row n d' hn with ⟨-, rfl⟩ | e
    · exact hres np ni ctors rec refl nst all res idx hk'
    · exact hE.resLevel n d' np ni ctors rec refl nst all res idx e hk'
  · rcases row n d' hn with ⟨-, rfl⟩ | e
    · exact hfields parent cparams fields hk'
    · exact hE.ctorFields n d' parent cparams fields e hk'
  · rw [hnames] at hc
    rcases row n d' hn with ⟨rfl, rfl⟩ | e
    · exact hsafe text hc ht
    · exact hE.reservedSafe n d' text e hc ht
  · rw [hres'] at hr
    rw [hnames]
    exact hE.reservedNamed text n ht hr
  · rw [hnames]
    rcases row n d' hn with ⟨rfl, -⟩ | e
    · exact hnamed
    · exact hE.rowsNamed n d' e
  · rcases row n d' hn with ⟨-, rfl⟩ | e
    · exact hquot q hk'
    · exact hE.quotKind n d' q e hk'

/-- `inductive::install_rules` loop (`inductive.rs:1734-1739`): the full recursor rows replace their
rule-free ones, keeping the environment invariant. -/
theorem install_rules_loop_ok {t : term.Terms} {ctx : synthetic.Context} :
    ∀ (iter : core.slice.iter.Iter env.Decl) (inp res : parse.Input),
      inductive.install_rules_loop iter inp = Result.ok res →
      ∀ rows, EnvOK t inp.env ctx rows → (∀ d ∈ sliceRest iter, RowOK t inp.env d) →
      res = { inp with env := res.env } ∧ res.env.names = inp.env.names ∧ res.env.name_map = inp.env.name_map ∧
        res.env.name_keys = inp.env.name_keys ∧ res.env.name_intern = inp.env.name_intern ∧ EnvOK t res.env ctx ((sliceRest iter).foldl (fun r d => Function.update r d.name (some d)) rows) := by
  partial_induct inductive.install_rules_loop
  intro loop ih iter inp res h rows hE hrows
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    simp only at h
    cases Result.ok_injective h
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho1; simp at ho1
    rw [hnil]
    exact ⟨rfl, rfl, rfl, rfl, rfl, hE⟩
  | some d =>
    have hcons : sliceRest iter = d :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho1; simp at ho1
      | cons x xs => rw [hr] at ho1 hrest; simp at ho1; rw [ho1, hrest]; rfl
    simp only at h
    obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
    have := decl_clone_eq hd1
    subst d1
    obtain ⟨inp1, hrep, h⟩ := bind_eq_ok h
    have hrow := hrows d (by rw [hcons]; exact List.mem_cons_self)
    obtain ⟨hE1, hinp1⟩ := EnvOK.replace hE hrep hrow
    obtain ⟨-, hnames, hmap, hkeys, hint, -⟩ := replace_rows hE.table hrep
    obtain ⟨hres, hn2, hm2, hk2, hi2, hE2⟩ := ih iter1 inp1 res h _ hE1 (fun d' hd' => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hrows d' (by rw [hcons]; exact List.mem_cons_of_mem _ hd')
      exact ⟨h1, h2, h3, h4, h5, fun text hc ht => h6 text (by rw [← hnames]; exact hc) ht, by rw [hnames]; exact h7,
        h8⟩)
    rw [hcons, List.foldl_cons]
    refine ⟨?_, by rw [hn2, hnames], by rw [hm2, hmap], by rw [hk2, hkeys], by rw [hi2, hint], hE2⟩
    rw [hres, hinp1]

/-- `inductive::install_rules` (`inductive.rs:1734-1739`): the full recursor rows replace their rule-free
ones and the checking store is reset, keeping its verdicts. -/
theorem install_rules_ok {t : term.Terms} {ctx : synthetic.Context} {inp inp' : parse.Input}
    {checks checks' : nbe.Store} {recs : Slice env.Decl} {rows : U32 → Option env.Decl}
    (h : inductive.install_rules inp checks recs = Result.ok (inp', checks')) (hE : EnvOK t inp.env ctx rows)
    (hrows : ∀ d ∈ recs.val, RowOK t inp.env d) :
    inp'.t = inp.t ∧ inp'.env.names = inp.env.names ∧ inp'.env.name_map = inp.env.name_map ∧
      inp'.env.name_keys = inp.env.name_keys ∧ inp'.env.name_intern = inp.env.name_intern ∧
      (∃ fresh, nbe.Store.Insts.CoreDefaultDefault.default = Result.ok fresh ∧
        checks' = { fresh with native := checks.native, verdict_known := checks.verdict_known }) ∧
      (∀ W ev, NativeOK W ⟨checks', ev⟩ → StoreInv W Ghost.init checks' ev) ∧
      EnvOK t inp'.env ctx (recs.val.foldl (fun r d => Function.update r d.name (some d)) rows) ∧
      inp' = { inp with env := inp'.env } := by

  unfold inductive.install_rules at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨inp1, hloop, h⟩ := bind_eq_ok h
  obtain ⟨hres, hn, hm, hk, hi, hE2⟩ := install_rules_loop_ok _ inp inp1 hloop rows hE (by simpa [sliceRest] using hrows)
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨fields, guarded⟩ := reset_keeping_verdicts_spec hst
  exact ⟨by rw [hres], hn, hm, hk, hi, fields, guarded, by simpa [sliceRest] using hE2, by rw [hres]⟩

theorem declare_loop_frame :
    ∀ (iter : core.slice.iter.Iter env.Decl) (inp : parse.Input)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.declare_loop iter inp = Result.ok res → res.1 = .Ok () → ∀ rows, EnvRows inp.env rows →
        res.2 = { inp with env := res.2.env, context := res.2.context, generations := res.2.generations } ∧
          ContextProgress res.2 inp ∧ res.2.env.names = inp.env.names ∧
          res.2.env.name_map = inp.env.name_map ∧ res.2.env.name_keys = inp.env.name_keys ∧
          res.2.env.name_intern = inp.env.name_intern ∧
          ∀ (n : U32) (d0 : env.Decl), rows n = some d0 → n ∉ (sliceRest iter).map (·.name) := by
  partial_induct inductive.declare_loop
  intro loop ih iter inp res h hok rows hrows
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨hnx, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    cases Result.ok_injective h
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at hnx; simp at hnx
    rw [hnil]
    exact ⟨rfl, ContextProgress.refl _, rfl, rfl, rfl, rfl, fun _ _ _ h => by cases h⟩
  | some d =>
    simp only at h
    obtain ⟨d1, hd1, hA⟩ := bind_eq_ok h
    obtain ⟨⟨r, input1⟩, hins, hB⟩ := bind_eq_ok hA
    simp only [Aeneas.Std.uncurry_apply_pair] at hB
    have := decl_clone_eq hd1
    subst d1
    cases r with
    | Err _ => cases Result.ok_injective hB; cases hok
    | Ok u =>
      cases u
      obtain ⟨hrec, hprog⟩ := insert_decl_frame hins
      have hins' := insert_decl_env hins
      obtain ⟨hnone, htab, hn, hm, hk, hint⟩ := env_insert_rows hrows hins'
      obtain ⟨ihrec, ihprog, h3, h4, h5, h6, h7⟩ := ih iter1 input1 res hB hok _ htab
      have hcons : sliceRest iter = d :: sliceRest iter1 := by
        cases hr : sliceRest iter with
        | nil => rw [hr] at hnx; simp at hnx
        | cons x xs => rw [hr] at hnx hrest; simp at hnx; rw [hnx, hrest]; rfl
      refine ⟨?_, ?_, by rw [h3]; exact hn, by rw [h4]; exact hm, by rw [h5]; exact hk, by rw [h6]; exact hint,
        fun n d0 hn0 => ?_⟩
      · rw [ihrec, hrec]
      · exact ihprog.trans hprog
      have hne : n ≠ d.name := fun he => by rw [he, hnone] at hn0; cases hn0
      rw [hcons, List.map_cons, List.mem_cons, not_or]
      exact ⟨hne, h7 n d0 ((Function.update_of_ne hne _ rows).trans hn0)⟩

/-- `inductive::declare` (`inductive.rs:3014-3019`) at the input's own context: when an inserted name is a
spelling, `insert_decl_arc` refreshes the context, and the invariant holds at the refreshed one, given that
the name map's reserved lookups are sound (`EnvOK` at `LIVE`). Only `reservedNamed` reads the context.
Route: induction as `declare_loop_envOK`, carrying both premises (each step keeps `EnvOK` at the fixed
contexts `inp.context` and `LIVE` by `declare_loop_envOK`'s step); at a refresh, `refresh_context_envOK`. -/
theorem declare_loop_envOK_context {t : term.Terms} :
    ∀ (iter : core.slice.iter.Iter env.Decl) (inp : parse.Input) (res : core.result.Result Unit
      (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.declare_loop iter inp = Result.ok res → res.1 = .Ok () →
      ∀ rows, EnvOK t inp.env inp.context rows → EnvOK t inp.env synthetic.Context.LIVE rows →
        (∀ d ∈ iter.slice.val.drop iter.i, RowOK t inp.env d) →
        EnvOK t res.2.env res.2.context ((iter.slice.val.drop iter.i).foldl
          (fun r d => Function.update r d.name (some d)) rows) := by
  partial_induct inductive.declare_loop
  intro loop ih iter inp res h hok rows hc hl hrows
  change (∀ d ∈ sliceRest iter, RowOK t inp.env d) at hrows
  change EnvOK t res.2.env res.2.context ((sliceRest iter).foldl
    (fun r d => Function.update r d.name (some d)) rows)
  obtain ⟨⟨item, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨head, tail⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases item with
  | none =>
    cases Result.ok_injective h
    have hempty : sliceRest iter = [] := by
      cases hrest : sliceRest iter with
      | nil => rfl
      | cons _ _ => simp [hrest] at head
    rw [hempty]
    exact hc
  | some d =>
    have hcons : sliceRest iter = d :: sliceRest iter1 := by
      cases hrest : sliceRest iter with
      | nil => simp [hrest] at head
      | cons x xs =>
        simp only [hrest, List.head?_cons, Option.some.injEq, List.tail_cons] at head tail
        rw [head, tail]
    dsimp only at h
    obtain ⟨d1, hclone, h⟩ := bind_eq_ok h
    have hd := decl_clone_eq hclone
    subst d1
    obtain ⟨⟨r, input1⟩, hins, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err _ =>
      cases Result.ok_injective h
      cases hok
    | Ok u =>
      have row := hrows d (hcons ▸ List.mem_cons_self)
      have henv := insert_decl_env hins
      obtain ⟨_, _, hn, _, _, _⟩ := env_insert_rows hc.table henv
      rw [hcons, List.foldl_cons]
      apply ih iter1 input1 res h hok _ (insert_decl_envOK_context hins row hc hl) (hl.insert henv row)
      intro d' hd'
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hrows d' (hcons ▸ List.mem_cons_of_mem _ hd')
      exact ⟨h1, h2, h3, h4, h5, fun text ht hmem => h6 text (by rw [← hn]; exact ht) hmem,
        by rw [hn]; exact h7, h8⟩

/-- `inductive::declare` (`inductive.rs:3014-3019`): admissible rows are installed in order, keeping
the environment invariant, and only the environment and the context fields change. Reopened for the same statement change; old proof: c5154368e0:kernel/verification/refinement/layered/Layered/Check/GenerateInner.lean. Route: the old body; `ContextProgress` from `declare_loop_frame`, and the new last conjunct from `declare_loop_envOK_context`. -/
theorem declare_ok {t : term.Terms} {ctx : synthetic.Context} {inp inp' : parse.Input} {decls : Slice env.Decl}
    {rows : U32 → Option env.Decl}
    (h : inductive.declare inp decls = Result.ok (.Ok (), inp')) (hE : EnvOK t inp.env ctx rows)
    (hrows : ∀ d ∈ decls.val, RowOK t inp.env d) :
    inp' = { inp with env := inp'.env, context := inp'.context, generations := inp'.generations } ∧
      ContextProgress inp' inp ∧ inp'.env.names = inp.env.names ∧ inp'.env.name_map = inp.env.name_map ∧
      inp'.env.name_keys = inp.env.name_keys ∧ inp'.env.name_intern = inp.env.name_intern ∧
      (∀ (n : U32) (d0 : env.Decl), rows n = some d0 → n ∉ decls.val.map (·.name)) ∧
      EnvOK t inp'.env ctx (decls.val.foldl (fun r d => Function.update r d.name (some d)) rows) ∧
        (EnvOK t inp.env inp.context rows → EnvOK t inp.env synthetic.Context.LIVE rows →
          EnvOK t inp'.env inp'.context
          (decls.val.foldl (fun r d => Function.update r d.name (some d)) rows)) := by
  unfold inductive.declare at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨h1, hprog, h2, h3, h4, h4', h5⟩ := declare_loop_frame _ inp _ h rfl rows hE.table
  exact ⟨h1, hprog, h2, h3, h4, h4', by simpa [sliceRest] using h5,
    declare_loop_envOK _ inp _ h rfl rows hE (by simpa using hrows),
    fun hc hl => declare_loop_envOK_context _ inp _ h rfl rows hc hl (by simpa using hrows)⟩

#print axioms declare_ok

#print axioms without_rules_val
#print axioms install_rules_ok
#print axioms EnvOK.replace

end Layered.Check
