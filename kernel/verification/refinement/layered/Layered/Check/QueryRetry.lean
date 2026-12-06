import Layered.Check.HoldsRefusal
import Layered.Check.QueryLoop
import Layered.Check.QueryRead
import Layered.Check.ValidateAllDeps

/-!
# The checker's operations on every verdict

A query pass that requests a native authorization continues with the terms and value store it ended with, whatever
its verdict was. `Checker::reduce`, `Checker::infer` and `Checker::defeq` run the engine's public operations, each
followed by `diagnostic::verdict`: an accepted result passes through, and a refusal is read back. On every verdict
each operation is a readback step of the engine (`ReadbackPostIn`), in either authorization mode.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Session

namespace Layered.Check

variable {rows : U32 → Option env.Decl} {A : Bool} {G : Ghost} {Δ : Ctx} {en out : nbe.Engine}

/-! ### The engine's public operations -/

theorem weak_head_frameIn {v : nbe.V} {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en) (hv : ValAt G Δ (EngineRd en) en.d v)
    (call : nbe.Engine.weak_head en v = Result.ok (r, out)) :
    ∃ G', ReadbackPostIn A rows G Δ en out G' ∧ ∀ w, r = .Ok w → ValAt G' Δ (EngineRd out) out.d w := by
  unfold nbe.Engine.weak_head at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  obtain ⟨a, ra, ba, aa⟩ := hv
  obtain ⟨G1, pre, result⟩ := engine_whnf_sound _ inv ra ba aa run
  obtain ⟨G', post, success⟩ := read_engine_verdictIn outer pre (fun f eq => by cases eq; exact result) diag
  refine ⟨G', post, fun w okW => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := success w okW
  obtain ⟨b, read, bound, use, _⟩ := result
  exact ⟨b, read, by rw [pre.sameD]; exact bound _ ba, use Δ aa⟩

theorem read_back_frameIn {v : nbe.V} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en) (hv : ValAt G Δ (EngineRd en) en.d v)
    (call : nbe.Engine.read_back en v = Result.ok (r, out)) :
    ∃ G', ReadbackPostIn A rows G Δ en out G' ∧ ∀ x, r = .Ok x → x.val < arenaLen out.t.scope.nodes := by
  unfold nbe.Engine.read_back at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  obtain ⟨G1, pre, hout, hf⟩ := quote_valIn inv outer hv run
  obtain ⟨G', post, success⟩ := read_verdictIn pre.inv pre.outer hf diag
  refine ⟨G', pre.trans post, fun x hx => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := success x hx
  exact hout x rfl

theorem infer_term_frameIn {e : U32} {chk : Bool} {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en)
    (call : nbe.Engine.infer_term en chk e = Result.ok (r, out)) :
    ∃ G', ReadbackPostIn A rows G Δ en out G' ∧ ∀ v, r = .Ok v → ValAt G' Δ (EngineRd out) out.d v := by
  unfold nbe.Engine.infer_term at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  have root := envRep_root_id inv.cache.substRoots
  have allows : (G.handles.env nbe.ROOT).Allows Δ := by rw [inv.cache.substRootsOrigin.1]; trivial
  obtain ⟨G1, pre, result⟩ := engine_infer_sound _ inv root CEnv.Below.root allows run
  obtain ⟨G', post, success⟩ := read_engine_verdictIn outer pre (fun f eq => by cases eq; exact result) diag
  refine ⟨G', post, fun v okV => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := success v okV
  obtain ⟨a, read, bound, use, _⟩ := result
  exact ⟨a, read, bound _ CEnv.Below.root, use Δ (evalOrigin_allows_of_env allows)⟩

/-! ### The checker's operations -/

theorem reduce_frameIn {ck ck' : check.Checker} {e : U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A ck.en) G Δ ck.en) (outer : OuterOKIn A rows ck.en) (he : e.val < arenaLen ck.en.t.scope.nodes)
    (call : check.Checker.reduce ck e = Result.ok (r, ck')) :
    ∃ G', ReadbackPostIn A rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      ∀ x, r = .Ok x → x.val < arenaLen ck'.en.t.scope.nodes := by
  unfold check.Checker.reduce at call
  obtain ⟨b, -, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨G, .refl inv outer, rfl, fun x hx => by cases hx; exact he⟩
  · obtain ⟨⟨r1, en1⟩, h1, call⟩ := bind_eq_ok call
    obtain ⟨G1, p1, v1⟩ := eval_term_frameIn inv outer h1
    cases r1 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact ⟨G1, p1, rfl, fun _ hx => by cases hx⟩
    | Ok val =>
      obtain ⟨⟨r2, en2⟩, h2, call⟩ := bind_eq_ok call
      obtain ⟨G2, p2, v2⟩ := weak_head_frameIn p1.inv p1.outer (v1 val rfl) h2
      cases r2 with
      | Err _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
        exact ⟨G2, p1.trans p2, rfl, fun _ hx => by cases hx⟩
      | Ok val1 =>
        obtain ⟨⟨r3, en3⟩, h3, call⟩ := bind_eq_ok call
        obtain ⟨G3, p3, v3⟩ := read_back_frameIn p2.inv p2.outer (v2 val1 rfl) h3
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
        exact ⟨G3, (p1.trans p2).trans p3, rfl, v3⟩

theorem infer_frameIn {ck ck' : check.Checker} {e : U32} {chk : Bool}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A ck.en) G Δ ck.en) (outer : OuterOKIn A rows ck.en)
    (call : check.Checker.infer ck e chk = Result.ok (r, ck')) :
    ∃ G', ReadbackPostIn A rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      ∀ x, r = .Ok x → x.val < arenaLen ck'.en.t.scope.nodes := by
  unfold check.Checker.infer at call
  obtain ⟨⟨r1, en1⟩, h1, call⟩ := bind_eq_ok call
  obtain ⟨G1, p1, v1⟩ := infer_term_frameIn inv outer h1
  cases r1 with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨G1, p1, rfl, fun _ hx => by cases hx⟩
  | Ok val =>
    obtain ⟨⟨r2, en2⟩, h2, call⟩ := bind_eq_ok call
    obtain ⟨G2, p2, v2⟩ := read_back_frameIn p1.inv p1.outer (v1 val rfl) h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨G2, p1.trans p2, rfl, v2⟩

theorem defeq_frameIn {ck ck' : check.Checker} {a b : U32}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A ck.en) G Δ ck.en) (outer : OuterOKIn A rows ck.en)
    (call : check.Checker.defeq ck a b = Result.ok (r, ck')) :
    ∃ G', ReadbackPostIn A rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } := by
  unfold check.Checker.defeq at call
  obtain ⟨⟨r1, en1⟩, h1, call⟩ := bind_eq_ok call
  obtain ⟨G1, p1, v1⟩ := eval_term_frameIn inv outer h1
  cases r1 with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨G1, p1, rfl⟩
  | Ok x =>
    obtain ⟨⟨r2, en2⟩, h2, call⟩ := bind_eq_ok call
    obtain ⟨G2, p2, v2⟩ := eval_term_frameIn p1.inv p1.outer h2
    cases r2 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact ⟨G2, p1.trans p2, rfl⟩
    | Ok y =>
      obtain ⟨⟨r3, en3⟩, h3, call⟩ := bind_eq_ok call
      obtain ⟨G3, p3⟩ := types_agree_frameIn p2.inv p2.outer (valAt_post p2 (v1 x rfl)) (v2 y rfl) h3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact ⟨G3, (p1.trans p2).trans p3, rfl⟩

/-! ### Declarations stay closed while the terms grow -/

theorem RawTermDenotes.child_raw {nodes : Nat → Option expr_ast.Node} {e c : U32} {x : expr_ast.Node}
    {raw : RawTerm} (h : RawTermDenotes nodes e raw) (hx : nodes e.val = some x) (hc : c ∈ nodeChildren x) :
    ∃ rc, RawTermDenotes nodes c rc := by
  cases h with
  | app hn h1 h2 | lam hn h1 h2 | pi hn h1 h2 =>
    rw [hn] at hx; cases hx
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    exacts [⟨_, h1⟩, ⟨_, h2⟩]
  | letE hn h1 h2 h3 =>
    rw [hn] at hx; cases hx
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    exacts [⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩]
  | proj hn h1 =>
    rw [hn] at hx; cases hx
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; exact ⟨_, h1⟩
  | _ => rename_i hn; rw [hn] at hx; cases hx; simp [nodeChildren] at hc

/-- A node below a root that decodes in a smaller arena, in a larger one, is below it in the smaller one and
decodes there. -/
theorem nodeBelow_back {nb na : verified_arena.Arena expr_ast.Node} (hx : ArenaExtends nb na) {root : U32}
    {raw : RawTerm} (hr : RawTermDenotes (arenaCell nb) root raw) {e : U32}
    (h : NodeBelow (arenaCell na) root e) :
    NodeBelow (arenaCell nb) root e ∧ ∃ re, RawTermDenotes (arenaCell nb) e re := by
  induction h with
  | root => exact ⟨.root, _, hr⟩
  | child _ hxe hc ih =>
    obtain ⟨hb, re, hre⟩ := ih
    obtain ⟨y, hy⟩ := rawTermDenotes_cell hre
    have hy' := hx _ _ hy
    rw [hxe] at hy'
    cases hy'
    exact ⟨.child hb hy hc, RawTermDenotes.child_raw hre hy hc⟩

/-- The roots of a declared row are closed terms. -/
theorem EnvOK.root_closed {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (hE : EnvOK t ev ctx rows) {m : U32} {d : env.Decl}
    (hd : lookupDeclInMap ev.decls m = Result.ok (some d)) {root : U32} (hroot : root ∈ declRoots d) :
    TermClosed t root := by
  have hrow : rows m = some d := by
    have := hE.table.map m
    rw [hd] at this
    exact (Result.ok_injective this).symm
  unfold declRoots at hroot
  rcases List.mem_cons.mp hroot with rfl | hroot
  · exact hE.tyClosed m d hrow
  · cases hk : d.kind <;> simp only [hk, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hroot
    case Definition v hints => rw [hroot]; exact hE.valueClosed m d v hints hrow hk
    case Recursor np ni nm nmin rules k ind =>
      obtain ⟨r, hr, rfl⟩ := hroot
      exact hE.rhsClosed m d np ni nm nmin rules k ind r hrow hk hr

/-- The declarations stay closed while the node arena grows. -/
theorem DeclsClosed.grow {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (h : DeclsClosed t ev) (hE : EnvOK t ev ctx rows)
    (hx : ArenaExtends t.scope.nodes t'.scope.nodes) : DeclsClosed t' ev where
  partialShape := h.partialShape
  consts := fun m d hd root hroot n hreach => by
    obtain ⟨raw, hraw, -⟩ := hE.root_closed hd hroot
    exact h.consts m d hd root hroot n (constReach_back hx hreach hraw)
  blockMeta := h.blockMeta
  nat := fun m d hd root hroot e k hb hc => by
    obtain ⟨raw, hraw, -⟩ := hE.root_closed hd hroot
    obtain ⟨hb', re, hre⟩ := nodeBelow_back hx hraw hb
    obtain ⟨y, hy⟩ := rawTermDenotes_cell hre
    have hy' := hx _ _ hy
    rw [hc] at hy'
    cases hy'
    exact h.nat m d hd root hroot e k hb' hy
  str := fun m d hd root hroot e k hb hc => by
    obtain ⟨raw, hraw, -⟩ := hE.root_closed hd hroot
    obtain ⟨hb', re, hre⟩ := nodeBelow_back hx hraw hb
    obtain ⟨y, hy⟩ := rawTermDenotes_cell hre
    have hy' := hx _ _ hy
    rw [hc] at hy'
    cases hy'
    exact h.str m d hd root hroot e k hb' hy

/-! ### The request of a pass -/

/-- A fresh engine requests no native operation. -/
theorem engine_new_wanted {t : term.Terms} {nodes : Option (storage.Base expr_ast.Node)}
    {metas : Option (storage.Base scope_backend.Meta)} {ev : env.Environment} {ctx : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ partial_ : Bool} {en : nbe.Engine}
    (h : nbe.Engine.new t nodes metas ev ctx s params unsafe_ partial_ = Result.ok en) : en.wanted = none := by
  unfold nbe.Engine.new at h
  rcases hls : s.last_scope with ⟨v, b, b1, scope⟩
  rw [hls] at h
  dsimp only at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _, _, _, _⟩, _, h⟩ := bind_eq_ok h
  iterate 9 obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

theorem QueryChecker.wanted {ev : env.Environment} {params : alloc.vec.Vec U32} {t : term.Terms} {s : nbe.Store}
    {ck : check.Checker} (hq : QueryChecker ev params t s ck) : ck.en.wanted = none := by
  obtain ⟨v, ck0, -, hck, rfl⟩ := hq
  unfold check.Checker.new check.Checker.with_safety at hck
  obtain ⟨store1, -, h0⟩ := bind_eq_ok hck
  obtain ⟨en, hnew, h0⟩ := bind_eq_ok h0
  cases Result.ok_injective h0
  exact (engine_new_wanted hnew :)

/-- A query pass starts with the verdict map it is given, or with an empty one. -/
theorem QueryChecker.receipts {ev : env.Environment} {params : alloc.vec.Vec U32} {t : term.Terms}
    {s : nbe.Store} {ck : check.Checker} (hq : QueryChecker ev params t s ck)
    (hv : VerdictsOK t ev synthetic.Context.LIVE s.native) :
    VerdictsOK t ev synthetic.Context.LIVE ck.en.s.native := by
  obtain ⟨v, ck0, -, hck, rfl⟩ := hq
  unfold check.Checker.new check.Checker.with_safety at hck
  obtain ⟨store1, hs1, h0⟩ := bind_eq_ok hck
  obtain ⟨en, hnew, h0⟩ := bind_eq_ok h0
  cases Result.ok_injective h0
  have hn1 : store1.native = s.native := by
    unfold nbe.Store.new_local_context at hs1
    simp only [lift, bind_ok] at hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    cases Result.ok_injective hs1
    rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, same, cleared⟩ := engine_new_fields hnew
  by_cases hk : store1.verdict_known = en.known
  · change VerdictsOK t ev _ en.s.native
    rw [same hk, hn1]
    exact hv
  · intro m hm
    change (m, true) ∈ en.s.native.contents.entries at hm
    rw [cleared hk] at hm
    simp at hm

theorem checker_local_wanted {c c' : check.Checker} {ty x : U32} {val binder : Option U32}
    (h : check.Checker.local c ty val binder = Result.ok (x, c')) : c'.en.wanted = c.en.wanted := by
  unfold check.Checker.local at h
  obtain ⟨⟨i, e⟩, hpl, h⟩ := bind_eq_ok h
  have he : e.wanted = c.en.wanted := by
    unfold nbe.Engine.push_local at hpl
    obtain ⟨_, _, hpl⟩ := bind_eq_ok hpl
    obtain ⟨_, _, hpl⟩ := bind_eq_ok hpl
    obtain ⟨_, _, hpl⟩ := bind_eq_ok hpl
    cases Result.ok_injective hpl
    rfl
  cases binder with
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact he
  | some b =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact he

theorem open_loop0_loop0_wanted (n q : Usize) :
    ∀ (c : check.Checker) (locals : alloc.vec.Vec U32) (e : U32) (i : Usize) out,
      parse.query.open_loop0_loop0 c n locals q e i = Result.ok out →
        (∀ err c', out = Sum.inl (err, c') → c'.en.wanted = c.en.wanted) ∧
        (∀ c' ls' body, out = Sum.inr (c', ls', body) → c'.en.wanted = c.en.wanted) := by
  partial_induct parse.query.open_loop0_loop0
  intro loop ih c locals e i out h
  by_cases hlt : i < n
  · simp only [hlt, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
    obtain ⟨n1, hn1, h1⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h1
    have hs : (∀ err c', s1 = Sum.inr (err, c') → c'.en.wanted = c.en.wanted) ∧
        (∀ c1 ls1 b, s1 = Sum.inl (c1, ls1, b) → c1.en.wanted = c.en.wanted) := by
      cases n1 with
      | Lam ty b =>
        by_cases hq : q = 0#usize
        · simp only [hq, ↓reduceIte] at hs1
          obtain ⟨⟨c1, ls1⟩, hin, h3⟩ := bind_eq_ok hs1
          cases Result.ok_injective h3
          obtain ⟨⟨ty1, t1⟩, -, hin1⟩ := bind_eq_ok hin
          obtain ⟨⟨x, ck⟩, hloc, hin2⟩ := bind_eq_ok hin1
          obtain ⟨ls2, -, hin3⟩ := bind_eq_ok hin2
          cases Result.ok_injective hin3
          exact ⟨(fun _ _ h => by cases h), fun _ _ _ h => by cases h; have hw := checker_local_wanted hloc; exact hw⟩
        · simp only [hq, ↓reduceIte] at hs1
          obtain ⟨_, hx, h3⟩ := bind_eq_ok hs1
          cases Result.ok_injective hx
          cases Result.ok_injective h3
          exact ⟨(fun _ _ h => by cases h), fun _ _ _ h => by cases h; rfl⟩
      | Let ty v b =>
        by_cases hq : q = 0#usize
        · simp only [hq, ↓reduceIte] at hs1
          obtain ⟨⟨c1, ls1⟩, hin, h3⟩ := bind_eq_ok hs1
          cases Result.ok_injective h3
          obtain ⟨⟨ty1, t1⟩, -, hin1⟩ := bind_eq_ok hin
          obtain ⟨⟨v1, t2⟩, -, hin2⟩ := bind_eq_ok hin1
          obtain ⟨⟨x, ck⟩, hloc, hin3⟩ := bind_eq_ok hin2
          obtain ⟨ls2, -, hin4⟩ := bind_eq_ok hin3
          cases Result.ok_injective hin4
          exact ⟨(fun _ _ h => by cases h), fun _ _ _ h => by cases h; have hw := checker_local_wanted hloc; exact hw⟩
        · simp only [hq, ↓reduceIte] at hs1
          obtain ⟨_, hx, h3⟩ := bind_eq_ok hs1
          cases Result.ok_injective hx
          cases Result.ok_injective h3
          exact ⟨(fun _ _ h => by cases h), fun _ _ _ h => by cases h; rfl⟩
      | _ =>
        iterate 6 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
        exact ⟨(fun _ _ h => by cases h; rfl), fun _ _ _ h => by cases h⟩
    cases s1 with
    | inl p =>
      obtain ⟨c1, ls1, b⟩ := p
      have hw1 := hs.2 c1 ls1 b rfl
      obtain ⟨ih1, ih2⟩ := ih _ _ _ _ _ h2
      exact ⟨fun err c' ho => (ih1 err c' ho).trans hw1, fun c' ls' body ho => (ih2 c' ls' body ho).trans hw1⟩
    | inr p =>
      obtain ⟨err, c'⟩ := p
      have hw := hs.1 err c' rfl
      cases Result.ok_injective h2
      exact ⟨(fun _ _ ho => by cases ho; exact hw), fun _ _ _ ho => by cases ho⟩
  · simp only [hlt, ↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨(fun _ _ ho => by cases ho), fun _ _ _ ho => by cases ho; rfl⟩

theorem open_loop0_wanted (n : Usize) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)) (c : check.Checker)
      (locals bodies : alloc.vec.Vec U32) out,
      parse.query.open_loop0 iter c n locals bodies = Result.ok out → out.2.en.wanted = c.en.wanted := by
  partial_induct parse.query.open_loop0
  intro loop ih iter c locals bodies out h
  obtain ⟨⟨o, iter1⟩, -, h1⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h1; rfl
  | some p =>
    obtain ⟨q, e⟩ := p
    obtain ⟨sm, hs, h2⟩ := bind_eq_ok h1
    have hw := open_loop0_loop0_wanted n q _ _ _ _ _ hs
    cases sm with
    | inl p1 =>
      obtain ⟨e1, c1⟩ := p1
      cases Result.ok_injective h2
      exact hw.1 _ _ rfl
    | inr t =>
      obtain ⟨c1, ls1, body⟩ := t
      obtain ⟨⟨i, t1⟩, -, h3⟩ := bind_eq_ok h2
      obtain ⟨bs1, -, h4⟩ := bind_eq_ok h3
      exact (ih _ _ _ _ _ h4).trans (show c1.en.wanted = c.en.wanted from hw.2 c1 ls1 body rfl)

/-- `open` requests no native operation of its own. -/
theorem open_wanted {ck ck' : check.Checker} {es : Slice U32} {n : Usize}
    {r : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    (h : parse.query.open ck es n = Result.ok (r, ck')) : ck'.en.wanted = ck.en.wanted := by
  unfold parse.query.open at h
  obtain ⟨it, -, h1⟩ := bind_eq_ok h
  obtain ⟨en, -, h2⟩ := bind_eq_ok h1
  exact open_loop0_wanted n _ _ _ _ _ h2

end Layered.Check
