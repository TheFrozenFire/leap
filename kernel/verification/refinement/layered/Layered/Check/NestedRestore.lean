import Layered.Check.NestedRestoreBasics
import Layered.Check.InputShape
import Layered.Check.PackageVerdicts

/-!
# Restoring the Nested Recursors (`inductive.rs:2330-2843`)

`Nested::restore_recursors` rewrites the recursors generated for the auxiliary block back to the nested
types: each auxiliary type applied to the parameters becomes its container application, each auxiliary
constructor the container's constructor, and each auxiliary recursor name the restored one. Every step
writes only the term scope (`Nested::bind` also runs a fresh checker, whose checking store it keeps), so
the terms grow and keep their invariants. A term that mentions only the nested pass's parameters restores
to a term that mentions only them, so binding the parameters back over a restored type or rule closes it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### `Nested::bind` -/

/-- `Nested::bind` (`inductive.rs:2392-2405`) binds the nested pass's parameters over a term that
mentions only them, on a fresh checker over its saved locals: the result is closed. -/
theorem nested_bind_ok {nst : inductive.Nested} {inp inp' : parse.Input} {e r : U32} {lambda : Bool}
    {pqs : List (U32 × RawTerm)} (hok : StoreOK inp.t.u.levels inp.t.scope)
    (hn : NestedRestoreAt inp.t.scope nst pqs) (he : RawScoped inp.t.scope e (paramsF pqs))
    (h : inductive.Nested.bind nst inp e lambda = Result.ok (r, inp')) :
    RestoreStep inp inp' ∧ RawScoped inp'.t.scope r (fun _ => False) := by
  unfold inductive.Nested.bind at h
  obtain ⟨ctx, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨t, rest⟩, ht, h⟩ := bind_eq_ok h
  cases take_terms ht
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨store, _, h⟩ := bind_eq_ok h
  obtain ⟨v, _, h⟩ := bind_eq_ok h
  obtain ⟨ck, hck, h⟩ := bind_eq_ok h
  have hckt : ck.en.t = inp.t := checker_new_terms hck
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  rw [vec_clone_ok (fun _ => rfl)] at hv1
  cases Result.ok_injective hv1
  obtain ⟨e1, he1, h⟩ := bind_eq_ok h
  unfold nbe.Engine.initialize_locals at he1
  obtain ⟨b, -, he1⟩ := bind_eq_ok he1
  obtain ⟨_, -, he1⟩ := bind_eq_ok he1
  cases Result.ok_injective he1
  obtain ⟨v2, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨e2, ck1⟩, hb, h⟩ := bind_eq_ok h
  obtain ⟨⟨t1, s2⟩, hip, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold check.Checker.into_parts nbe.Engine.into_parts at hip
  cases Result.ok_injective hip
  obtain ⟨rb, hrb, hfb⟩ := he
  obtain ⟨t', hck1, hok', hx, -, hr⟩ := checker_bind_ok (by simpa [hckt] using hok)
    (by simpa [hckt, alloc.vec.Vec.deref] using hn.2.1.1) (by simpa [alloc.vec.Vec.deref] using hn.1)
    (by simpa [hckt] using hrb) hb
  have hs := checker_bind_scopeOnly hb
  subst hck1
  simp only [hckt] at hx hs hr
  refine ⟨⟨rfl, hok', hx, hs⟩, ⟨_, hr, fun i hi => ?_⟩⟩
  exact bindRaw_scoped hn.2.2.1 (fun j hj => hfb j hj) i hi

/-! ### The `restore` block -/

/-- `restore_all`'s loop: the elements still to restore and those restored mention only parameters. -/
def RestoreAllLoopSpec
    (fn : core.slice.iter.Iter U32 → inductive.Nested → parse.Input → alloc.vec.Vec U32 →
      Result ((core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)) × parse.Input)) :
    Prop :=
  ∀ {iter : core.slice.iter.Iter U32} {nst : inductive.Nested} {inp : parse.Input} {out : alloc.vec.Vec U32}
    {r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)} {inp' : parse.Input}
    {pqs : List (U32 × RawTerm)},
    fn iter nst inp out = Result.ok (r, inp') →
    StoreOK inp.t.u.levels inp.t.scope → NestedRestoreAt inp.t.scope nst pqs →
    (∀ x ∈ sliceRest iter, RawScoped inp.t.scope x (paramsF pqs)) →
    (∀ x ∈ out.val, RawScoped inp.t.scope x (paramsF pqs)) →
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → ∀ x ∈ v.val, RawScoped inp'.t.scope x (paramsF pqs)

/-- `restore`: a term that mentions only parameters restores to one. -/
def RestoreSpec
    (fn : inductive.Nested → parse.Input → U32 →
      Result ((core.result.Result U32 (error_ast.Error error.Diagnostic)) × parse.Input)) : Prop :=
  ∀ {nst : inductive.Nested} {inp : parse.Input} {e : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {inp' : parse.Input} {pqs : List (U32 × RawTerm)},
    fn nst inp e = Result.ok (r, inp') →
    StoreOK inp.t.u.levels inp.t.scope → NestedRestoreAt inp.t.scope nst pqs →
    RawScoped inp.t.scope e (paramsF pqs) →
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → RawScoped inp'.t.scope v (paramsF pqs)

/-- `restore_all`. -/
def RestoreAllSpec
    (fn : inductive.Nested → parse.Input → Slice U32 →
      Result ((core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)) × parse.Input)) :
    Prop :=
  ∀ {nst : inductive.Nested} {inp : parse.Input} {es : Slice U32}
    {r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)} {inp' : parse.Input}
    {pqs : List (U32 × RawTerm)},
    fn nst inp es = Result.ok (r, inp') →
    StoreOK inp.t.u.levels inp.t.scope → NestedRestoreAt inp.t.scope nst pqs →
    (∀ x ∈ es.val, RawScoped inp.t.scope x (paramsF pqs)) →
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → ∀ x ∈ v.val, RawScoped inp'.t.scope x (paramsF pqs)

/-- `restore`'s loop instantiating a container template with the restored parameter arguments. -/
def RestoreLoopSpec
    (fn : inductive.Nested → parse.Input → U32 → U32 → small_args.Arguments → U32 → U32 →
      expr_ast.universe_args.UniverseArgs → U32 → U32 → U32 → U32 → Slice U32 → Slice U32 →
      core.slice.iter.Iter U32 →
      Result ((core.result.Result U32 (error_ast.Error error.Diagnostic)) × parse.Input)) : Prop :=
  ∀ {n : inductive.Nested} {inp : parse.Input} {e f : U32} {args : small_args.Arguments} {n1 n2 : U32}
    {us : expr_ast.universe_args.UniverseArgs} {aux nf template template1 : U32} {s s1 : Slice U32}
    {iter : core.slice.iter.Iter U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {inp' : parse.Input} {pqs : List (U32 × RawTerm)},
    fn n inp e f args n1 n2 us aux nf template template1 s s1 iter = Result.ok (r, inp') →
    StoreOK inp.t.u.levels inp.t.scope → NestedRestoreAt inp.t.scope n pqs →
    ArgsOK args → (∀ x ∈ argsVal args, RawScoped inp.t.scope x (paramsF pqs)) →
    (∀ x ∈ sliceRest iter, RawScoped inp.t.scope x (paramsF pqs)) →
    RawScoped inp.t.scope template1 (paramsF pqs) →
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → RawScoped inp'.t.scope v (paramsF pqs)

theorem sliceRest_tail_mem {α : Type} {it it' : core.slice.iter.Iter α} {x : α}
    (hrest : sliceRest it' = (sliceRest it).tail) (hx : x ∈ sliceRest it') : x ∈ sliceRest it := by
  rw [hrest] at hx
  exact List.mem_of_mem_tail hx

/-- A node of two restored children. -/
theorem restore_pair
    {restore : inductive.Nested → parse.Input → U32 →
      Result ((core.result.Result U32 (error_ast.Error error.Diagnostic)) × parse.Input)}
    (hr : RestoreSpec restore) (mk : U32 → U32 → expr_ast.Node) (rmk : RawTerm → RawTerm → RawTerm)
    (hmk : ∀ (nodes : Nat → Option expr_ast.Node) x y rx ry, RawTermDenotes nodes x rx → RawTermDenotes nodes y ry →
      RawOfNode nodes (mk x y) (rmk rx ry))
    (hfr : ∀ i rx ry, FreeIn i (rmk rx ry) → FreeIn i rx ∨ FreeIn i ry)
    {nst : inductive.Nested} {inp inp' : parse.Input} {a b : U32} {pqs : List (U32 × RawTerm)}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hn : NestedRestoreAt inp.t.scope nst pqs)
    (ha : RawScoped inp.t.scope a (paramsF pqs)) (hb : RawScoped inp.t.scope b (paramsF pqs))
    (h : (do
      let (r, input1) ← restore nst inp a
      match r with
      | core.result.Result.Ok val =>
        let (r1, input2) ← restore nst input1 b
        match r1 with
        | core.result.Result.Ok val1 =>
          let (i2, t1) ← term.Terms.node input2.t (mk val val1)
          Result.ok (core.result.Result.Ok i2, { input2 with t := t1 })
        | core.result.Result.Err _ => Result.ok (r1, input2)
      | core.result.Result.Err _ => Result.ok (r, input1)) = Result.ok (r, inp')) :
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → RawScoped inp'.t.scope v (paramsF pqs) := by
  obtain ⟨⟨r1, inp1⟩, hr1, h⟩ := bind_eq_ok h
  obtain ⟨hst1, hv1⟩ := hr hr1 hok hn ha
  obtain ⟨hok1, hx1, -⟩ := hst1.grow
  cases r1 with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hst1, fun v hv => by cases hv⟩
  | Ok val =>
    obtain ⟨⟨r2, inp2⟩, hr2, h⟩ := bind_eq_ok h
    obtain ⟨hst2, hv2⟩ := hr hr2 hok1 (hn.mono hx1) (hb.mono hx1 fun _ h => h)
    obtain ⟨hok2, hx2, -⟩ := hst2.grow
    cases r2 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hst1.trans hst2, fun v hv => by cases hv⟩
    | Ok val1 =>
      obtain ⟨⟨i2, t1⟩, hnode, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨rv, hrv, hfv⟩ := hv1 val rfl
      obtain ⟨rv1, hrv1, hfv1⟩ := hv2 val1 rfl
      obtain ⟨hok3, hx3, -, hraw⟩ :=
        terms_node_store_ok hok2 hnode
      refine ⟨(hst1.trans hst2).trans (RestoreStep.terms ⟨hok3, hx3, terms_node_scope hnode⟩), fun v hv => ?_⟩
      cases hv
      refine ⟨rmk rv rv1, found_raw hraw (hmk _ _ _ _ _ (hrv.mono (hx2.trans hx3).cells) (hrv1.mono hx3.cells)), fun i hi => ?_⟩
      rcases hfr i _ _ hi with hi | hi
      · exact hfv i hi
      · exact hfv1 i hi
/-- A node copied as it is. -/
theorem restore_leaf {inp inp' : parse.Input} {t : term.Terms} {n : expr_ast.Node} {raw : RawTerm}
    {pqs : List (U32 × RawTerm)} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hg : ScopeGrow inp.t t) (hraw : RawOfNode (termCell t.scope) n raw)
    (hf : ∀ i, FreeIn i raw → paramsF pqs i.val)
    (h : (do
      let (i2, t1) ← term.Terms.node t n
      Result.ok (core.result.Result.Ok i2, { inp with t := t1 })) = Result.ok (r, inp')) :
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → RawScoped inp'.t.scope v (paramsF pqs) := by
  obtain ⟨⟨i2, t1⟩, hnode, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨hok1, hx1, -, hr1⟩ := terms_node_store_ok hg.1 hnode
  refine ⟨(RestoreStep.terms hg).trans (RestoreStep.terms ⟨hok1, hx1, terms_node_scope hnode⟩), fun v hv => ?_⟩
  cases hv
  exact ⟨raw, found_raw hr1 (hraw.mono hx1.cells), hf⟩
theorem restore_ok (recmap : Slice (U32 × U32)) :
    RestoreSpec fun nst inp e => inductive.Nested.restore nst inp e recmap := by
  sorry

/-! ### Restoring the recursors -/

theorem termClosed_of_scoped {t : term.Terms} {e : U32} (h : RawScoped t.scope e (fun _ => False)) :
    TermClosed t e := by
  obtain ⟨raw, hr, hf⟩ := h
  exact ⟨raw, hr, freeBound_eq_zero_iff.mpr fun i hi => hf i hi⟩

theorem termClosed_mono {t t' : term.Terms} {e : U32} (h : TermClosed t e)
    (hx : TermArenasExtend t.scope t'.scope) : TermClosed t' e :=
  termClosed_of_scoped (RawScoped.of_closed h hx)

theorem RowOK.scope_grow {t t' : term.Terms} {ev : env.Environment} {d : env.Decl} (h : RowOK t ev d)
    (hg : ScopeGrow t t') : RowOK t' ev d := by
  obtain ⟨-, hx, hs⟩ := hg
  have hu : t'.u = t.u := by rw [hs]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨termClosed_mono h1 hx, fun val hints hk => termClosed_mono (h2 val hints hk) hx,
    fun np ni nm nmin rules k ind r hk hm => termClosed_mono (h3 np ni nm nmin rules k ind r hk hm) hx,
    fun np ni ctors rec refl nst all res idx hk => by rw [hu]; exact h4 np ni ctors rec refl nst all res idx hk,
    h5, h6, h7, h8⟩

theorem varOK_scoped {nodes : scope_backend.Storage} {locals : alloc.vec.Vec (U32 × Option U32)}
    {v : U32} {q : U32 × RawTerm} {pqs : List (U32 × RawTerm)} (hv : VarOK nodes locals v q) (hq : q ∈ pqs) :
    RawScoped nodes v (paramsF pqs) := by
  obtain ⟨ty, val, hc, -, -⟩ := hv
  refine ⟨.free q.1, .free hc, fun i hi => .inr ⟨q, hq, ?_⟩⟩
  change q.1 = i at hi
  rw [hi]

/-- `Nested::restore_binders`' loop (`inductive.rs:2833-2842`) opens the parameter binders with the
parameters, restores the body and binds the parameters back. -/
theorem restore_binders_loop_ok (recmap : Slice (U32 × U32)) (n : inductive.Nested) (lambda : Bool) :
    ∀ (iter : core.slice.iter.Iter U32) (i : parse.Input) (e : U32)
      (out : (core.result.Result U32 (error_ast.Error error.Diagnostic)) × parse.Input),
      inductive.Nested.restore_binders_loop recmap iter n i e lambda = Result.ok out →
      ∀ pqs, StoreOK i.t.u.levels i.t.scope → NestedRestoreAt i.t.scope n pqs →
      (∀ x ∈ sliceRest iter, x ∈ n.params.val) → RawScoped i.t.scope e (paramsF pqs) →
      RestoreStep i out.2 ∧ ∀ v, out.1 = .Ok v → RawScoped out.2.t.scope v (fun _ => False) := by
  sorry

/-- `Nested::restore_binders` (`inductive.rs:2826-2842`) restores a term that mentions only parameters to
a closed term. -/
theorem restore_binders_ok {nst : inductive.Nested} {inp inp' : parse.Input} {e : U32}
    {recmap : Slice (U32 × U32)} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    {pqs : List (U32 × RawTerm)} (h : inductive.Nested.restore_binders nst inp e recmap = Result.ok (r, inp'))
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hn : NestedRestoreAt inp.t.scope nst pqs)
    (he : RawScoped inp.t.scope e (paramsF pqs)) :
    RestoreStep inp inp' ∧ ∀ v, r = .Ok v → RawScoped inp'.t.scope v (fun _ => False) := by
  sorry

/-- `Nested::restore_recursor`'s loop (`inductive.rs:2783-2825`) restores each rule's right-hand side. -/
theorem restore_recursor_loop_ok (recmap : Slice (U32 × U32)) (self : inductive.Nested)
    (pqs : List (U32 × RawTerm)) :
    ∀ (iter : alloc.vec.into_iter.IntoIter env.Rule) (input : parse.Input) (newrules : alloc.vec.Vec env.Rule)
      (out : _root_.Sum (inductive.Nested × parse.Input × alloc.vec.Vec env.Rule)
        ((core.result.Result env.Decl (error_ast.Error error.Diagnostic)) × parse.Input)),
      inductive.Nested.restore_recursor_loop recmap iter self input newrules = Result.ok out →
      StoreOK input.t.u.levels input.t.scope → NestedRestoreAt input.t.scope self pqs →
      (∀ rule ∈ iter.val, TermClosed input.t rule.rhs) → (∀ rule ∈ newrules.val, TermClosed input.t rule.rhs) →
      match out with
      | .inl (_, input2, newrules') => RestoreStep input input2 ∧ ∀ rule ∈ newrules'.val, TermClosed input2.t rule.rhs
      | .inr (r, input2) => RestoreStep input input2 ∧ ∀ d, r ≠ .Ok d := by
  partial_induct inductive.Nested.restore_recursor_loop
  intro loop ih iter input newrules out h hok hn hit hnew
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases intoIter_next_cases hnext with ⟨rfl, -⟩ | ⟨rule, rfl, hval⟩
  · cases Result.ok_injective h
    exact ⟨RestoreStep.refl hok, hnew⟩
  · obtain ⟨i, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨o1, it1⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨ctor, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, input1⟩, hr, h⟩ := bind_eq_ok h
    have hmem : rule ∈ iter.val := by rw [hval]; exact List.mem_cons_self
    obtain ⟨hst1, hv1⟩ := restore_binders_ok hr hok hn (RawScoped.of_closed (hit rule hmem) (TermArenasExtend.refl _))
    obtain ⟨hok1, hx1, -⟩ := hst1.grow
    cases r with
    | Ok val =>
      obtain ⟨nr1, hpush, h⟩ := bind_eq_ok h
      have hnr := vec_push_val hpush
      have hrec := ih _ _ _ _ h hok1 (hn.mono hx1)
        (fun rl hrl => termClosed_mono (hit rl (by rw [hval]; exact List.mem_cons_of_mem _ hrl)) hx1)
        (fun rl hrl => by
          rw [hnr] at hrl
          rcases List.mem_append.mp hrl with hrl | hrl
          · exact termClosed_mono (hnew rl hrl) hx1
          · rw [List.mem_singleton.mp hrl]; exact termClosed_of_scoped (hv1 val rfl))
      rcases out with ⟨_, inp2, nr2⟩ | ⟨r2, inp2⟩
      · obtain ⟨hst2, hnr2⟩ := hrec
        exact ⟨hst1.trans hst2, hnr2⟩
      · obtain ⟨hst2, hne⟩ := hrec
        exact ⟨hst1.trans hst2, hne⟩
    | Err e =>
      cases Result.ok_injective h
      exact ⟨hst1, fun d hd => by cases hd⟩

/-- `Nested::restore_recursor` (`inductive.rs:2759-2825`) restores an admissible generated recursor to an
admissible recursor over the grown terms, renamed to an unreserved interned name. -/
theorem restore_recursor_ok {nst : inductive.Nested} {inp inp' : parse.Input} {d : env.Decl}
    {recmap : Slice (U32 × U32)} {r : core.result.Result env.Decl (error_ast.Error error.Diagnostic)}
    {pqs : List (U32 × RawTerm)} (h : inductive.Nested.restore_recursor nst inp d recmap = Result.ok (r, inp'))
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hn : NestedRestoreAt inp.t.scope nst pqs)
    (hrecmap : ∀ p ∈ recmap.val, RecGood inp.env p.2) (hd : RowOK inp.t inp.env d) :
    RestoreStep inp inp' ∧ ∀ d', r = .Ok d' → RowOK inp'.t inp.env d' := by
  unfold inductive.Nested.restore_recursor at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨⟨o, it⟩, hfind, h⟩ := bind_eq_ok h
  obtain ⟨nm, hname, h⟩ := bind_eq_ok h
  have hnm : nm = d.name ∨ ∃ p ∈ recmap.val, nm = p.2 := by
    cases o with
    | none => exact .inl (Result.ok_injective hname).symm
    | some p =>
      have hp := slice_find_mem hfind
      unfold core.slice.Slice.iter at hi
      cases Result.ok_injective hi
      obtain ⟨k, new⟩ := p
      exact .inr ⟨(k, new), by simpa [sliceRest] using hp, (Result.ok_injective hname).symm⟩
  obtain ⟨⟨r1, inp1⟩, hr1, h⟩ := bind_eq_ok h
  obtain ⟨hst1, hv1⟩ := restore_binders_ok hr1 hok hn (RawScoped.of_closed hd.1 (TermArenasExtend.refl _))
  obtain ⟨hok1, hx1, -⟩ := hst1.grow
  cases r1 with
  | Err e =>
    cases Result.ok_injective h
    exact ⟨hst1, fun d hd => by cases hd⟩
  | Ok val =>
    cases hk : d.kind with
    | Recursor params indices motives minors rules k induct =>
      rw [hk] at h
      obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
      unfold alloc.vec.IntoIteratorVec.into_iter at hiter
      cases Result.ok_injective hiter
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      have hloop := restore_recursor_loop_ok recmap nst pqs _ _ _ _ hs hok1 (hn.mono hx1)
        (fun rl hrl => termClosed_mono (hd.2.2.1 params indices motives minors rules k induct rl hk hrl) hx1)
        (fun rl hrl => by simp [alloc.vec.Vec.new] at hrl)
      rcases s with ⟨self1, inp2, newrules⟩ | ⟨r2, inp2⟩
      · obtain ⟨hst2, hnr⟩ := hloop
        obtain ⟨hok2, hx2, -⟩ := hst2.grow
        obtain ⟨i1, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨o1, it1⟩, -, h⟩ := bind_eq_ok h
        obtain ⟨induct1, -, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        refine ⟨hst1.trans hst2, fun d' hd' => ?_⟩
        cases hd'
        refine ⟨termClosed_of_scoped ((hv1 val rfl).mono hx2 fun _ h => h), fun val hints hk' => (by cases hk'),
          fun np ni nm' nmin rls k' ind rl hk' hrl => ?_, fun np ni ctors rec refl nst' all res idx hk' => (by cases hk'),
          fun parent cparams fields hk' => (by cases hk'), fun text htext hres => ?_, ?_, fun q hk' => (by cases hk')⟩
        · cases hk'
          exact hnr rl hrl
        · rcases hnm with rfl | ⟨p, hp, rfl⟩
          · exact ⟨(hd.2.2.2.2.2.1 text htext hres).1, rfl⟩
          · exact absurd hres ((hrecmap p hp).2 text htext)
        · rcases hnm with rfl | ⟨p, hp, rfl⟩
          · exact hd.2.2.2.2.2.2.1
          · exact (hrecmap p hp).1
      · obtain ⟨hst2, hne⟩ := hloop
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨hst1.trans hst2, fun d' hd' => absurd hd' (hne d')⟩
    | _ =>
      rw [hk] at h
      simp at h

/-- `Nested::restore_recursors`' loop (`inductive.rs:2337-2341`). -/
theorem restore_recursors_loop_ok (recmap : Slice (U32 × U32)) (self : inductive.Nested)
    (pqs : List (U32 × RawTerm)) :
    ∀ (iter : alloc.vec.into_iter.IntoIter env.Decl) (input : parse.Input) (restored : alloc.vec.Vec env.Decl)
      (out : (core.result.Result (alloc.vec.Vec env.Decl) (error_ast.Error error.Diagnostic)) × parse.Input),
      inductive.Nested.restore_recursors_loop recmap iter self input restored = Result.ok out →
      StoreOK input.t.u.levels input.t.scope → NestedRestoreAt input.t.scope self pqs →
      (∀ p ∈ recmap.val, RecGood input.env p.2) →
      (∀ d ∈ iter.val, RowOK input.t input.env d) → (∀ d ∈ restored.val, RowOK input.t input.env d) →
      RestoreStep input out.2 ∧ ∀ v, out.1 = .Ok v → ∀ d ∈ v.val, RowOK out.2.t input.env d := by
  partial_induct inductive.Nested.restore_recursors_loop
  intro loop ih iter input restored out h hok hn hrec hit hres
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases intoIter_next_cases hnext with ⟨rfl, -⟩ | ⟨d, rfl, hval⟩
  · cases Result.ok_injective h
    exact ⟨RestoreStep.refl hok, fun v hv => by cases hv; exact hres⟩
  · obtain ⟨⟨r, input1⟩, hr, h⟩ := bind_eq_ok h
    obtain ⟨hst1, hv1⟩ := restore_recursor_ok hr hok hn hrec (hit d (by rw [hval]; exact List.mem_cons_self))
    have hg1 := hst1.grow
    have henv : input1.env = input.env := by have e := congrArg parse.Input.env hst1.1; exact e
    cases r with
    | Ok val =>
      obtain ⟨res1, hpush, h⟩ := bind_eq_ok h
      have hr1 := vec_push_val hpush
      obtain ⟨hst2, hv2⟩ := ih _ _ _ _ h hg1.1 (hn.mono hg1.2.1) (by rw [henv]; exact hrec)
        (fun d' hd' => by
          rw [henv]
          exact (hit d' (by rw [hval]; exact List.mem_cons_of_mem _ hd')).scope_grow hg1)
        (fun d' hd' => by
          rw [henv]
          rw [hr1] at hd'
          rcases List.mem_append.mp hd' with hd' | hd'
          · exact (hres d' hd').scope_grow hg1
          · rw [List.mem_singleton.mp hd']; exact hv1 val rfl)
      refine ⟨hst1.trans hst2, fun v hv d' hd' => ?_⟩
      rw [← henv]
      exact hv2 v hv d' hd'
    | Err e =>
      cases Result.ok_injective h
      exact ⟨hst1, fun v hv => by cases hv⟩

/-- The nested pass's state over the terms `t`: its parameters and container applications are scoped as
`NestedRestoreAt` states for some parameter telescope. -/
def NestedRestoreOK (t : term.Terms) (nst : inductive.Nested) : Prop :=
  ∃ pqs, NestedRestoreAt t.scope nst pqs

theorem NestedRestoreOK.mono {t t' : term.Terms} {nst : inductive.Nested} (h : NestedRestoreOK t nst)
    (hx : TermArenasExtend t.scope t'.scope) : NestedRestoreOK t' nst := by
  obtain ⟨pqs, hn⟩ := h
  exact ⟨pqs, hn.mono hx⟩

/-- `Nested::restore_recursors` (`inductive.rs:2330-2341`) rewrites the generated recursors back to the
nested types: only the terms change, growing and keeping their invariants, and
admissible generated recursors restore to admissible recursors over the grown terms, renamed to
unreserved interned names. -/
theorem restore_recursors_ok {nst : inductive.Nested} {inp inp' : parse.Input}
    {generated restored : alloc.vec.Vec env.Decl} {recmap : Slice (U32 × U32)}
    (h : inductive.Nested.restore_recursors nst inp generated recmap = Result.ok (.Ok restored, inp'))
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hnst : NestedRestoreOK inp.t nst)
    (hrecmap : ∀ p ∈ recmap.val, RecGood inp.env p.2) (hrows : ∀ d ∈ generated.val, RowOK inp.t inp.env d) :
    inp' = { inp with t := inp'.t } ∧ TermsGrow inp.t inp'.t ∧
      ∀ d ∈ restored.val, RowOK inp'.t inp.env d := by
  obtain ⟨pqs, hn⟩ := hnst
  unfold inductive.Nested.restore_recursors at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold alloc.vec.IntoIteratorVec.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨hst, hv⟩ := restore_recursors_loop_ok recmap nst pqs _ _ _ _ h hok hn hrecmap hrows
    (fun d hd => by simp [alloc.vec.Vec.new] at hd)
  obtain ⟨he, hg⟩ := hst
  refine ⟨he, hg.termsGrow, fun d hd => ?_⟩
  exact hv _ rfl d hd

#print axioms restore_recursors_ok

end Layered.Check
