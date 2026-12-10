import Layered.Check.TypeFormers

/-!
# Recursive Arguments of an Unsafe Constructor (`inductive::recursive_argument`)

An unsafe constructor's field is not checked for positivity: `recursive_argument` (`inductive.rs:495-513`) reduces
the field type to weak head normal form, peels a Π by binding its domain (gadget annotations stripped) to a fresh
checker local, and at any other head asks whether the residual applies a block member. The walk keeps the engine
invariant, and its result names the residual and the peeled locals.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem freeIn_frees {i : U32} {qs : List (U32 × RawTerm)} {x : RawTerm}
    (hx : x ∈ qs.map fun q => RawTerm.free q.1) (h : FreeIn i x) : ∃ q ∈ qs, q.1 = i := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  exact ⟨q, hq, h⟩

theorem freeIn_spine_arg {i : U32} : ∀ {r x : RawTerm}, x ∈ (RawTerm.spine r).2 → FreeIn i x → FreeIn i r
  | .app f a, x, hx, h => by
    simp only [RawTerm.spine, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact .inl (freeIn_spine_arg hx h)
    · exact .inr h
  | .bound _, _, hx, _ | .free _, _, hx, _ | .sort _, _, hx, _ | .const _ _, _, hx, _
  | .lam _ _, _, hx, _ | .pi _ _, _, hx, _ | .letE _ _ _, _, hx, _ | .proj _ _ _, _, hx, _
  | .natLit _, _, hx, _ | .strLit _, _, hx, _ => by simp [RawTerm.spine] at hx

theorem freeIn_foldl_app {i : U32} : ∀ {xs : List RawTerm} {f : RawTerm}, FreeIn i (xs.foldl .app f) →
    FreeIn i f ∨ ∃ x ∈ xs, FreeIn i x
  | [], _, h => .inl h
  | x :: xs, f, h => by
    rcases freeIn_foldl_app (xs := xs) h with h | ⟨y, hy, h⟩
    · rcases h with h | h
      · exact .inl h
      · exact .inr ⟨x, List.mem_cons_self, h⟩
    · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h⟩

theorem freeIn_spine_head {i : U32} : ∀ {r : RawTerm}, FreeIn i (RawTerm.spine r).1 → FreeIn i r
  | .app f a, h => by
    simp only [RawTerm.spine] at h
    exact .inl (freeIn_spine_head h)
  | .bound _, h | .free _, h | .sort _, h | .const _ _, h | .lam _ _, h | .pi _ _, h | .letE _ _ _, h
  | .proj _ _ _, h | .natLit _, h | .strLit _, h => by simpa [RawTerm.spine] using h

theorem freeIn_rawLvlMap {R : U32 → U32 → Prop} {a b : RawTerm} (h : RawLvlMap R a b) {i : U32}
    (hi : FreeIn i b) : FreeIn i a := by
  induction h with
  | free => exact hi
  | app _ _ ihf iha => exact hi.imp ihf iha
  | lam _ _ iht ihb => exact hi.imp iht ihb
  | pi _ _ iht ihb => exact hi.imp iht ihb
  | letE _ _ _ iht ihv ihb => exact hi.imp iht (Or.imp ihv ihb)
  | proj _ ihs => exact ihs hi
  | bound | sort _ | const _ | natLit | strLit => simp [FreeIn] at hi

/-- A head contraction mentions only locals of the contracted term, when the definitions it unfolds
have closed values. -/
theorem freeIn_exposeStep {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {rows : U32 → Option env.Decl}
    (hrows : ∀ n d value hints V, rows n = some d → d.kind = .Definition value hints → RawTermDenotes nodes value V →
      ∀ i, ¬ FreeIn i V)
    {r r1 : RawTerm} (h : ExposeStep nodes levels rows r r1) {i : U32} (hi : FreeIn i r1) : FreeIn i r := by
  rcases h with ⟨ty, b, a, rest, hsp, rfl⟩ | ⟨ty, v, b, hsp, rfl⟩ |
    ⟨n, us, d, value, hints, vals, V, V', hsp, hd, hk, -, -, -, -, hV, hmap, rfl⟩
  · rcases freeIn_foldl_app hi with h1 | ⟨x, hx, h1⟩
    · rcases freeIn_substBlock h1 with h2 | ⟨y, hy, h2⟩
      · exact freeIn_spine_head (by rw [hsp]; exact .inr h2)
      · rw [List.mem_singleton] at hy
        rw [hy] at h2
        exact freeIn_spine_arg (r := r) (x := a) (by rw [hsp]; exact List.mem_cons_self) h2
    · exact freeIn_spine_arg (r := r) (x := x) (by rw [hsp]; exact List.mem_cons_of_mem _ hx) h1
  · rcases freeIn_foldl_app hi with h1 | ⟨x, hx, h1⟩
    · rcases freeIn_substBlock h1 with h2 | ⟨y, hy, h2⟩
      · exact freeIn_spine_head (by rw [hsp]; exact .inr (.inr h2))
      · rw [List.mem_singleton] at hy
        rw [hy] at h2
        exact freeIn_spine_head (by rw [hsp]; exact .inr (.inl h2))
    · exact freeIn_spine_arg hx h1
  · rcases freeIn_foldl_app hi with h | ⟨x, hx, h⟩
    · exact (hrows n d value hints V hd hk hV i (freeIn_rawLvlMap hmap h)).elim
    · exact freeIn_spine_arg hx h

/-- `positive`'s walk from a term mentioning only allowed locals opens a scoped telescope and ends at a
residual mentioning only the allowed and opened locals. -/
theorem PosSteps.scoped {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {rows : U32 → Option env.Decl} {Avoid Indep : RawTerm → Prop}
    (hrows : ∀ n d value hints V, rows n = some d → d.kind = .Definition value hints → RawTermDenotes nodes value V →
      ∀ i, ¬ FreeIn i V)
    {r r' : RawTerm} {ps : List (U32 × RawTerm)} (h : PosSteps nodes levels rows Avoid Indep r ps r') :
    ∀ {F : Nat → Prop}, (∀ i, FreeIn i r → F i.val) →
      TeleScoped F ps ∧ ∀ i, FreeIn i r' → addQs F ps i.val := by
  induction h with
  | refl => intro F hr; exact ⟨trivial, fun i hi => .inl (hr i hi)⟩
  | expose hs _ ih => intro F hr; exact ih fun i hi => hr i (freeIn_exposeStep hrows hs hi)
  | @peel A A1 B r' x ps _ _ hun _ ih =>
    intro F hr
    obtain ⟨un, bin, hU⟩ := hun
    obtain ⟨hT, hR⟩ := ih (F := fun j => F j ∨ j = x.val) fun i hi => by
      rcases freeIn_substBlock hi with h | ⟨a, ha, h⟩
      · exact .inl (hr i (.inr h))
      · simp only [List.mem_singleton] at ha
        subst ha
        simp only [FreeIn] at h
        exact .inr (by rw [h])
    refine ⟨⟨fun i hi => hr i (.inl (freeIn_unannotates hU hi)), hT⟩, fun i hi => ?_⟩
    rw [← addQs_cons_eq]
    exact hR i hi

/-- What an accepting `recursive_argument` started in checker `c` with handles `xs` gives in its final checker
`ck'`: the peeled locals come after `c`'s, in increasing order, and for `some (e', xs')` the residual `e'` denotes and
the handles `xs'` extend `xs` by the peeled locals. -/
def RecOutcome (c ck' : check.Checker) (xs : alloc.vec.Vec U32) (o : Option (U32 × alloc.vec.Vec U32)) : Prop :=
  ∃ ps : List (U32 × RawTerm), (ps.map (·.1.val)).Pairwise (· < ·) ∧ (∀ p ∈ ps, c.en.locals.val.length ≤ p.1.val) ∧
    ∀ e' xs', o = some (e', xs') → (∃ r', RawTermDenotes (termCell ck'.en.t.scope) e' r') ∧
      xs'.val.take xs.val.length = xs.val ∧
      List.Forall₂ (VarOK ck'.en.t.scope ck'.en.locals) (xs'.val.drop xs.val.length) ps

/-- `inductive::ind_app` reads the checker without writing it. -/
theorem ind_app_checker {ck ck' : check.Checker} {e : U32} {inds : Slice inductive.Ind} {params levels : Slice U32}
    {o : Option (Usize × alloc.vec.Vec U32)} (h : inductive.ind_app ck e inds params levels = Result.ok (o, ck')) :
    ck' = ck := by
  unfold inductive.ind_app at h
  unwind h
  all_goals (cases Result.ok_injective h; rfl)

/-- `inductive::recursive_argument`'s loop (`inductive.rs:498-512`). -/
theorem recursive_argument_loop_ok (hF : NativeAuthorizedFrame) (rows : U32 → Option env.Decl)
    (inds : Slice inductive.Ind) (params levels : Slice U32) :
    ∀ (c : check.Checker) (e : U32) (xs : alloc.vec.Vec U32) (e1 : env.Environment) (c1 : synthetic.Context)
      (r : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic))
      (ck' : check.Checker),
      inductive.recursive_argument_loop inds params levels c e xs e1 c1 = Result.ok (r, ck') →
      ∀ o, r = .Ok o →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → e.val < termLen c.en.t.scope →
        (∃ G', QuotePost rows G Δ c.en ck'.en G') ∧
        (GadgetsInv c.en.t rows c.gadgets → GadgetsInv ck'.en.t rows ck'.gadgets) ∧
        RecOutcome c ck' xs o := by
  sorry

/-- `inductive::recursive_argument` (`inductive.rs:495-513`) on a field type `e` in an invariant checker: the walk
keeps the invariant and the gadgets, and its result is a `RecOutcome` from no handles. -/
theorem recursive_argument_ok (hF : NativeAuthorizedFrame) {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e : U32} {inds : Slice inductive.Ind} {params levels : Slice U32}
    {r : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic)}
    {o : Option (U32 × alloc.vec.Vec U32)}
    (h : inductive.recursive_argument ck e inds params levels = Result.ok (r, ck')) (hro : r = .Ok o)
    {G : Ghost} {Δ : Ctx} (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) (he : e.val < termLen ck.en.t.scope) :
    (∃ G', QuotePost rows G Δ ck.en ck'.en G') ∧
      (GadgetsInv ck.en.t rows ck.gadgets → GadgetsInv ck'.en.t rows ck'.gadgets) ∧
      RecOutcome ck ck' (alloc.vec.Vec.new U32) o := by
  unfold inductive.recursive_argument at h
  exact recursive_argument_loop_ok hF rows inds params levels _ _ _ _ _ _ _ h o hro G Δ hinv ho he
/-- A recursive field's residual, when its type has its frees among the opened locals `qs`, has its frees among `qs`
and the peeled locals: what closes the field's recorded shape. -/
def ShapeScope (cB : check.Checker) (qs : List (U32 × RawTerm)) (ra : RawTerm)
    (po : Option (U32 × alloc.vec.Vec U32)) : Prop :=
  TeleScoped (fun _ => False) qs → (∀ i, FreeIn i ra → addQs (fun _ => False) qs i.val) →
    ∀ fam xs', po = some (fam, xs') → ∃ ps' raw',
      List.Forall₂ (VarOK cB.en.t.scope cB.en.locals) xs'.val ps' ∧
      RawTermDenotes (termCell cB.en.t.scope) fam raw' ∧ TeleScoped (addQs (fun _ => False) qs) ps' ∧
      ∀ i, FreeIn i raw' → addQs (addQs (fun _ => False) qs) ps' i.val

/-- A telescope scoped over `F` with increasing indices: each binder's frees are in `F` or earlier binders. -/
theorem TeleScoped.earlier : ∀ {F : Nat → Prop} {qs : List (U32 × RawTerm)}, TeleScoped F qs →
    qs.Pairwise (fun a b => a.1.val < b.1.val) →
    ∀ q ∈ qs, ∀ i, FreeIn i q.2 → F i.val ∨ ∃ q' ∈ qs, q'.1.val = i.val ∧ q'.1.val < q.1.val
  | _, [], _, _, q, hq, _, _ => absurd hq (by simp)
  | F, q0 :: rest, ⟨h1, h2⟩, hpw, q, hq, i, hi => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact .inl (h1 i hi)
    · obtain ⟨hlt, hpw'⟩ := List.pairwise_cons.mp hpw
      rcases TeleScoped.earlier h2 hpw' q hq i hi with h | ⟨q', hq', he, hl⟩
      · rcases h with h | h
        · exact .inl h
        · exact .inr ⟨q0, List.mem_cons_self, h.symm, hlt q hq⟩
      · exact .inr ⟨q', List.mem_cons_of_mem _ hq', he, hl⟩

/-- The opened locals of a run, with no values and types scoped by the earlier ones, are scoped. -/
theorem localsScoped_of_opened {nodes : scope_backend.Storage} {locals : alloc.vec.Vec (U32 × Option U32)}
    {vs : List U32} {qs : List (U32 × RawTerm)} (hopen : OpenedRun nodes locals vs qs) (hvf : ValueFree locals qs)
    (hT : TeleScoped (fun _ => False) qs) : LocalsScoped nodes locals.val (addQs (fun _ => False) qs) := by
  intro k ty val hk hFk
  rcases hFk with hf | ⟨q, hq, hqk⟩
  · exact hf.elim
  obtain ⟨v, hv⟩ := forall₂_mem_right hopen.1 hq
  obtain ⟨ty', val', -, hloc, hden⟩ := hv
  have hvn := hvf q hq ty' val' hloc
  have hsame : some (ty', val') = some (ty, val) := hloc.symm.trans (by rw [hqk]; exact hk)
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj hsame)
  subst h1 h2
  refine ⟨⟨q.2, hden, fun i hi => ?_⟩, fun e he => ?_⟩
  · rcases TeleScoped.earlier hT hopen.2 q hq i hi with h | ⟨q', hq', he', hl⟩
    · exact h.elim
    · exact ⟨.inr ⟨q', hq', he'⟩, by rw [← hqk, ← he']; exact hl⟩
  · rw [hvn] at he
    cases he

/-- `recursive_argument`'s loop keeps its residual among the scoped locals and its peels. -/
theorem recursive_argument_loop_scope (hF : NativeAuthorizedFrame) (rows : U32 → Option env.Decl)
    (inds : Slice inductive.Ind) (params levels : Slice U32) :
    ∀ (c : check.Checker) (e : U32) (xs : alloc.vec.Vec U32) (e1 : env.Environment) (c1 : synthetic.Context)
      (r : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic))
      (ck' : check.Checker),
      inductive.recursive_argument_loop inds params levels c e xs e1 c1 = Result.ok (r, ck') →
      ∀ o, r = .Ok o →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → e.val < termLen c.en.t.scope →
      ∀ F : Nat → Prop, (∀ i, F i → i < c.en.locals.val.length) → LocalsScoped c.en.t.scope c.en.locals.val F →
      RawScoped c.en.t.scope e F →
      (∃ added, ck'.en.locals.val = c.en.locals.val ++ added) ∧
      TermArenasExtend c.en.t.scope ck'.en.t.scope ∧
      ∀ fam xs', o = some (fam, xs') → ∃ ps' raw', xs'.val.take xs.val.length = xs.val ∧
        List.Forall₂ (VarOK ck'.en.t.scope ck'.en.locals) (xs'.val.drop xs.val.length) ps' ∧
        RawTermDenotes (termCell ck'.en.t.scope) fam raw' ∧ TeleScoped F ps' ∧
        ∀ i, FreeIn i raw' → addQs F ps' i.val := by
  sorry

/-- `recursive_argument`'s residual stays among the opened locals and its peels: `Checker::whnf` keeps a term's
frees (`checker_whnf_ok`'s clean conclusion, `QuotePost.scoped`) and each peel binds the next local, scoped by its
domain. The scope is read in `ck'`'s store, whose node cells later steps only extend. -/
theorem recursive_argument_scope (hF : NativeAuthorizedFrame) {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e : U32} {inds : Slice inductive.Ind} {params levels : Slice U32}
    {r : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic)}
    {o : Option (U32 × alloc.vec.Vec U32)}
    (h : inductive.recursive_argument ck e inds params levels = Result.ok (r, ck')) (hro : r = .Ok o)
    {G : Ghost} {Δ : Ctx} (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) (he : e.val < termLen ck.en.t.scope) {raw : RawTerm}
    (hr : RawTermDenotes (termCell ck.en.t.scope) e raw) {vs : List U32} {qs : List (U32 × RawTerm)}
    (hopen : OpenedRun ck.en.t.scope ck.en.locals vs qs) (hvf : ValueFree ck.en.locals qs) :
    ShapeScope ck' qs raw o := fun hT hra fam xs' hpo => by
  unfold inductive.recursive_argument at h
  have hFlt : ∀ i, addQs (fun _ => False) qs i → i < ck.en.locals.val.length := fun i hi => by
    rcases hi with hi | ⟨q, hq, rfl⟩
    · exact hi.elim
    · obtain ⟨v, hv⟩ := forall₂_mem_right hopen.1 hq
      exact hv.lt_len
  obtain ⟨ps', raw', -, hvar, hden, hT', hR⟩ := (recursive_argument_loop_scope hF rows inds params levels _ _ _ _ _ _ _
    h o hro G Δ hinv ho he _ hFlt (localsScoped_of_opened hopen hvf hT) ⟨raw, hr, hra⟩).2.2 fam xs' hpo
  exact ⟨ps', raw', by simpa using hvar, hden, hT', hR⟩
end Layered.Check
