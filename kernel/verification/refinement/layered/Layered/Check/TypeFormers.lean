import Layered.Check.QuoteInv
import Layered.Check.Positive

/-!
# Type Formers of an Inductive Block (`inductive.rs`: `check_type_formers`)

`check_type_formers` infers each type former's type, reduces it and walks its telescope
(`type_former_telescope`): the first family binds the block's parameters as fresh checked locals, the
others reuse them, and indices bind fresh locals. The walk's end reduces to a sort (`ensure_sort`)
whose level all families share. Every step moves the engine invariant forward in the world of the
checker's engine (`QuotePost`), and the certificates (`TeleSteps`, `FormerCert`) hold in the final
world.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl} (hF : NativeAuthorizedFrame)

/-- Handles of checker locals in the order they were opened: `Free` nodes of recorded locals whose
indices strictly increase. -/
def OpenedRun (nodes : verified_arena.Arena expr_ast.Node) (locals : alloc.vec.Vec (U32 × Option U32))
    (vs : List U32) (qs : List (U32 × RawTerm)) : Prop :=
  List.Forall₂ (VarOK nodes locals) vs qs ∧ qs.Pairwise (fun a b => a.1.val < b.1.val)

theorem VarOK.lt_len {nodes : verified_arena.Arena expr_ast.Node} {locals : alloc.vec.Vec (U32 × Option U32)}
    {v : U32} {q : U32 × RawTerm} (h : VarOK nodes locals v q) : q.1.val < locals.val.length := by
  obtain ⟨_, _, _, hl, _⟩ := h
  exact (List.getElem?_eq_some_iff.mp hl).1

theorem VarOK.grow {a b : verified_arena.Arena expr_ast.Node} {locals locals' : alloc.vec.Vec (U32 × Option U32)}
    {v : U32} {q : U32 × RawTerm} (h : VarOK a locals v q) (hx : ArenaExtends a b)
    (hl : ∃ added, locals'.val = locals.val ++ added) : VarOK b locals' v q := by
  obtain ⟨added, hl⟩ := hl
  have hlt := h.lt_len
  obtain ⟨ty, val, hc, hloc, hr⟩ := h
  exact ⟨ty, val, hx _ _ hc, by rw [hl, List.getElem?_append_left hlt]; exact hloc, hr.mono hx⟩

theorem VarOK.functional {nodes : verified_arena.Arena expr_ast.Node} {locals : alloc.vec.Vec (U32 × Option U32)}
    {v : U32} {q q' : U32 × RawTerm} (h1 : VarOK nodes locals v q) (h2 : VarOK nodes locals v q') : q = q' := by
  obtain ⟨ty, val, hc, hl, hr⟩ := h1
  obtain ⟨ty', val', hc', hl', hr'⟩ := h2
  have h1' : q.1 = q'.1 := by rw [hc] at hc'; simpa using hc'
  rw [h1', hl'] at hl
  simp only [Option.some.injEq, Prod.mk.injEq] at hl
  obtain ⟨rfl, rfl⟩ := hl
  exact Prod.ext h1' (RawTermDenotes.functional hr hr')

theorem forall₂_varOK_functional {N : verified_arena.Arena expr_ast.Node} {L : alloc.vec.Vec (U32 × Option U32)} :
    ∀ {vs : List U32} {q1 q2 : List (U32 × RawTerm)}, List.Forall₂ (VarOK N L) vs q1 →
      List.Forall₂ (VarOK N L) vs q2 → q1 = q2
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h1 t1, .cons h2 t2 => by rw [VarOK.functional h1 h2, forall₂_varOK_functional t1 t2]

theorem forall₂_take' {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β} (n : Nat), List.Forall₂ R l1 l2 → List.Forall₂ R (l1.take n) (l2.take n)
  | _, _, 0, _ => by simp
  | _, _, _ + 1, .nil => by simp
  | _, _, n + 1, .cons h t => by simp only [List.take_succ_cons]; exact .cons h (forall₂_take' n t)

theorem forall₂_append' {α β : Type} {R : α → β → Prop} {l1 m1 : List α} {l2 m2 : List β}
    (h1 : List.Forall₂ R l1 l2) (h2 : List.Forall₂ R m1 m2) : List.Forall₂ R (l1 ++ m1) (l2 ++ m2) := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact .cons hr ih

theorem OpenedRun.grow {a b : verified_arena.Arena expr_ast.Node} {locals locals' : alloc.vec.Vec (U32 × Option U32)}
    {vs : List U32} {qs : List (U32 × RawTerm)} (h : OpenedRun a locals vs qs) (hx : ArenaExtends a b)
    (hl : ∃ added, locals'.val = locals.val ++ added) : OpenedRun b locals' vs qs :=
  ⟨h.1.imp (fun _ _ hv => hv.grow hx hl), h.2⟩

theorem OpenedRun.push {a : verified_arena.Arena expr_ast.Node} {locals : alloc.vec.Vec (U32 × Option U32)}
    {vs : List U32} {qs : List (U32 × RawTerm)} {v : U32} {q : U32 × RawTerm} (h : OpenedRun a locals vs qs)
    (hv : VarOK a locals v q) (hgt : ∀ p ∈ qs, p.1.val < q.1.val) :
    OpenedRun a locals (vs ++ [v]) (qs ++ [q]) :=
  ⟨forall₂_append' h.1 (.cons hv .nil), List.pairwise_append.mpr ⟨h.2, by simp, fun p hp b hb => by
    simp only [List.mem_singleton] at hb
    subst hb
    exact hgt p hp⟩⟩

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {b : β} (hb : b ∈ l2) : ∃ a, R a b := by
  induction h with
  | nil => cases hb
  | cons hr _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, hr⟩
    · exact ih hb

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {a : α} (ha : a ∈ l1) : ∃ b, R a b := by
  induction h with
  | nil => cases ha
  | cons hr _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, hr⟩
    · exact ih ha

/-- Every handle of an opened run is a node of the arena. -/
theorem OpenedRun.lt_arena {nodes : verified_arena.Arena expr_ast.Node} {locals : alloc.vec.Vec (U32 × Option U32)}
    {vs : List U32} {qs : List (U32 × RawTerm)} (h : OpenedRun nodes locals vs qs) (hw : InMemoryArenaWF nodes) :
    ∀ v ∈ vs, v.val < arenaLen nodes := fun v hv => by
  obtain ⟨q, hq⟩ := forall₂_mem_left h.1 hv
  obtain ⟨_, _, hc, _, _⟩ := hq
  exact arenaCell_some_lt hw hc

include hF in
/-- `Checker::ensure_sort` (`check.rs:340-351`): the weak head normal form of `e` is a sort node, and
either `e` itself or a certified reduct of it. -/
theorem ensure_sort_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e l : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (he : e.val < arenaLen ck.en.t.scope.nodes) (h : check.Checker.ensure_sort ck e = ok (.Ok l, ck')) :
    ∃ G' w, QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      arenaCell ck'.en.t.scope.nodes w.val = some (.«Sort» l) ∧
      (w = e ∨ WhnfCert (engineWorld ck'.en) G'.locals Δ e w) := by
  unfold check.Checker.ensure_sort at h
  obtain ⟨⟨r0, ck1⟩, hw, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ =>
    have := (Prod.mk.inj (Result.ok_injective h)).1
    cases this
  | Ok w =>
    obtain ⟨G1, hq, hck, hlt, hc, -⟩ := checker_whnf_ok hF hinv ho he hw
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
    | «Sort» l0 =>
      obtain ⟨hl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases hl
      exact ⟨G1, w, hq, hck, hcell, hc⟩
    | _ =>
      all_goals
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        have := (Prod.mk.inj (Result.ok_injective h)).1
        cases this

include hF in
/-- `Checker::local` (`check.rs`): appending a checker local writes its free variable; the engine
invariant moves to the world of the written engine. -/
theorem checker_local_inv {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {ty r : U32}
    {val binder : Option U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) (hmeta : ck.en.«meta».val = [])
    (h : check.Checker.local ck ty val binder = ok (r, ck')) :
    ∃ x : U32, x.val = ck.en.locals.val.length ∧ ck'.en.locals.val = ck.en.locals.val ++ [(ty, val)] ∧
      ArenaExtends ck.en.t.scope.nodes ck'.en.t.scope.nodes ∧ ScopeOnly ck.en.t ck'.en.t ∧
      arenaCell ck'.en.t.scope.nodes r.val = some (.Free x) ∧
      ck' = { ck with en := { ck.en with t := ck'.en.t, locals := ck'.en.locals, local_binders := ck'.en.local_binders } } ∧
      Inv (engineWorld ck'.en) G Δ ck'.en ∧ OuterOK rows ck'.en ∧ ck'.en.«meta».val = [] := by
  have hsc := checker_local_scope h
  obtain ⟨x, t', lv, lb, rfl, hx, hlv, hst, hxt, hu, hcell⟩ := checker_local_ok ho.store h
  obtain ⟨hinv', ho', -⟩ := hinv.term_step hF ho hlv hst (by rw [hu]; exact ho.levels)
    (ho.inst.scope_grow hsc hxt) hxt (by rw [hu]; exact ArenaExtends.refl _)
    (fun k y hk => by
      change ck.en.«meta».val[k]? = some y at hk
      rw [hmeta] at hk
      simp at hk)
    (fun hnil => by rw [hlv] at hnil; simp at hnil)
  exact ⟨x, hx, hlv, hxt, hsc, hcell, rfl, hinv', ho', hmeta⟩

/-- `Terms::max` (`term.rs`) interns the maximum of two levels. -/
theorem terms_max_ok {t t' : term.Terms} {a b i : U32} {u v : Lvl} (hw : LevelArenaWF t.u.levels)
    (ha : LvlEval (arenaCell t.u.levels) a u) (hb : LvlEval (arenaCell t.u.levels) b v)
    (h : term.Terms.max t a b = ok (i, t')) :
    t' = { t with u := t'.u } ∧ LevelArenaWF t'.u.levels ∧ ArenaExtends t.u.levels t'.u.levels ∧
      LvlEval (arenaCell t'.u.levels) i (u.max v) := by
  unfold term.Terms.max at h
  obtain ⟨⟨i0, u0⟩, hu, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold term.Universes.max at hu
  obtain ⟨⟨o, a1, mp⟩, hmm, hu⟩ := bind_eq_ok hu
  obtain ⟨i1, hexp, hu⟩ := bind_eq_ok hu
  cases Result.ok_injective hu
  cases o with
  | none => simp [core.option.Option.expect] at hexp
  | some idx =>
    simp only [core.option.Option.expect] at hexp
    cases Result.ok_injective hexp
    obtain ⟨hw', hx, he⟩ := make_max_lvlEval hw ha hb hmm
    exact ⟨rfl, hw', hx, he⟩

include hF in
/-- Interning levels only: the term scope is unchanged and the level arena only grows. -/
theorem _root_.Layered.Nbe.Physical.Inv.levels_step {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    {t' : term.Terms} (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (hs : t'.scope = en.t.scope) (hw : LevelArenaWF t'.u.levels)
    (hx : ArenaExtends en.t.u.levels t'.u.levels) (hinst : InstOK t') :
    Inv (engineWorld { en with t := t' }) G Δ { en with t := t' } ∧ OuterOK rows { en with t := t' } ∧
      WorldExtends (engineWorld en) (engineWorld { en with t := t' }) := by
  have hok : StoreOK t'.u.levels t'.scope := by rw [hs]; exact ho.store.mono_levels hx hw.mem
  exact hinv.term_step hF ho (lv := en.locals) (lb := en.local_binders) (xs := []) (by simp) hok hw hinst
    (by rw [hs]; exact ArenaExtends.refl _) hx
    (fun k y hk => by rw [hs]; exact ho.metas k y hk) (fun hnil => by rw [hs]; exact ho.pin hnil)

include hF in
/-- `Checker::local` as a checker step. -/
theorem checker_local_post {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {ty r : U32}
    {val binder : Option U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) (hmeta : ck.en.«meta».val = [])
    (h : check.Checker.local ck ty val binder = ok (r, ck')) :
    ∃ x : U32, x.val = ck.en.locals.val.length ∧ ck'.en.locals.val = ck.en.locals.val ++ [(ty, val)] ∧
      arenaCell ck'.en.t.scope.nodes r.val = some (.Free x) ∧ ck'.gadgets = ck.gadgets ∧
      QuotePost rows G Δ ck.en ck'.en G ∧ ck'.en.«meta».val = [] := by
  have hsc := checker_local_scope h
  obtain ⟨x, t', lv, lb, rfl, hx, hlv, hst, hxt, hu, hcell⟩ := checker_local_ok ho.store h
  obtain ⟨hinv', ho', hX⟩ := hinv.term_step hF ho hlv hst (by rw [hu]; exact ho.levels)
    (ho.inst.scope_grow hsc hxt) hxt (by rw [hu]; exact ArenaExtends.refl _)
    (fun k y hk => by
      change ck.en.«meta».val[k]? = some y at hk
      rw [hmeta] at hk
      simp at hk)
    (fun hnil => by rw [hlv] at hnil; simp at hnil)
  exact ⟨x, hx, hlv, hcell, rfl, ⟨hinv', ho', .refl _, .refl _ _, hxt, by rw [hu]; exact ArenaExtends.refl _,
    rfl, rfl, rfl, ⟨_, hlv⟩, rfl, hX, rfl⟩, hmeta⟩

include hF in
/-- `Terms::subst` on the engine's terms as a checker step, while the checker has locals. -/
theorem subst_post {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {e v r : U32} {t' : term.Terms}
    {te tv : RawTerm} (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (hmeta : en.«meta».val = []) (hloc : en.locals.val ≠ [])
    (he : RawTermDenotes (arenaCell en.t.scope.nodes) e te) (hv : RawTermDenotes (arenaCell en.t.scope.nodes) v tv)
    (h : term.Terms.subst en.t e v = ok (r, t')) :
    QuotePost rows G Δ en { en with t := t' } G ∧
      RawTermDenotes (arenaCell t'.scope.nodes) r (te.substOne tv 0) := by
  obtain ⟨hso, hok', hx, hr⟩ := terms_subst_ok ho.store he hv h
  have hu : t'.u = en.t.u := by rw [hso]
  have hsc : ScopeOnly en.t t' := hso
  obtain ⟨hinv', ho', hX⟩ := hinv.term_step hF ho (lv := en.locals) (lb := en.local_binders) (xs := [])
    (by simp) hok' (by rw [hu]; exact ho.levels) (ho.inst.scope_grow hsc hx) hx (by rw [hu]; exact ArenaExtends.refl _)
    (fun k y hk => by
      change en.«meta».val[k]? = some y at hk
      rw [hmeta] at hk
      simp at hk)
    (fun hnil => absurd hnil hloc)
  exact ⟨⟨hinv', ho', .refl _, .refl _ _, hx, by rw [hu]; exact ArenaExtends.refl _, rfl, rfl, rfl,
    ⟨[], by simp⟩, rfl, hX, rfl⟩, hr⟩

theorem WhnfCert.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {e w : U32} (h : WhnfCert W T Δ e w)
    (hX : WorldExtends W W') (hg : LocalTable.Grows T T') : WhnfCert W' T' Δ e w := by
  obtain ⟨τe, ue, τw, uw, a, b, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨τe, ue, τw, uw, a, b, h1.mono hX hg, h2.mono hX hg, h3.mono hX hg, h4.mono hX hg, h5.mono hX hg,
    h6.mono hX hg, h7.mono hX hg⟩

/-- How a type former's telescope peels in the term store `nodes`: each step reads a Π node at the
current reduct, binds the local term `x` for its domain, and reduces the instantiated body to the
next reduct, which is either the body itself or a certified reduct of it. The walk ends at a reduct
that is not a Π node. -/
inductive TeleSteps (W : World) (T : LocalTable) (Δ : Ctx) (nodes : Nat → Option expr_ast.Node) :
    U32 → List (U32 × U32) → U32 → Prop
  | stop {e : U32} {n : expr_ast.Node} : nodes e.val = some n → (∀ a b, n ≠ .Pi a b) →
      TeleSteps W T Δ nodes e [] e
  | pi {e a b x e2 e3 ef : U32} {xs : List (U32 × U32)} {rb rx : RawTerm} :
      nodes e.val = some (.Pi a b) →
      RawTermDenotes nodes b rb → RawTermDenotes nodes x rx → RawTermDenotes nodes e2 (rb.substOne rx 0) →
      (e3 = e2 ∨ WhnfCert W T Δ e2 e3) →
      TeleSteps W T Δ nodes e3 xs ef → TeleSteps W T Δ nodes e ((x, a) :: xs) ef

theorem TeleSteps.last_cell {W : World} {T : LocalTable} {Δ : Ctx} {nodes : Nat → Option expr_ast.Node}
    {e ef : U32} {xs : List (U32 × U32)} (h : TeleSteps W T Δ nodes e xs ef) :
    ∃ n, nodes ef.val = some n ∧ ∀ a b, n ≠ .Pi a b := by
  induction h with
  | stop hc hnp => exact ⟨_, hc, hnp⟩
  | pi _ _ _ _ _ _ ih => exact ih

theorem usize_sub_val {a b c : Usize} (h : a - b = ok c) (hle : b.val ≤ a.val) : c.val = a.val - b.val := by
  have hsp := UScalar.sub_spec (x := a) (y := b) hle
  rw [h, WP.spec_ok] at hsp
  exact hsp.1

theorem TeleSteps.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx}
    {a b : verified_arena.Arena expr_ast.Node} {e ef : U32} {xs : List (U32 × U32)}
    (h : TeleSteps W T Δ (arenaCell a) e xs ef) (hX : WorldExtends W W') (hg : LocalTable.Grows T T')
    (hn : ArenaExtends a b) : TeleSteps W' T' Δ (arenaCell b) e xs ef := by
  induction h with
  | stop hc hnp => exact .stop (hn _ _ hc) hnp
  | pi hc hb hx he2 hw _ ih =>
    exact .pi (hn _ _ hc) (hb.mono hn) (hx.mono hn) (he2.mono hn) (hw.imp id (·.mono hX hg)) ih

/-- `Checker::annotation` (`check.rs`): the term `p` is a checker local's free variable, and the
annotation is that local's type. -/
theorem annotation_ok {ck : check.Checker} {p pt : U32} (hwf : InMemoryArenaWF ck.en.t.scope.nodes)
    (h : check.Checker.annotation ck p = ok pt) :
    ∃ (i : U32) (o : Option U32), arenaCell ck.en.t.scope.nodes p.val = some (.Free i) ∧
      ck.en.locals.val[i.val]? = some (pt, o) := by
  unfold check.Checker.annotation at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨⟨i2, o⟩, hidx, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold nbe.Engine.impl.locals at hs
  cases Result.ok_injective hs
  simp only [lift] at hi1
  cases Result.ok_injective hi1
  have hl := slice_index_usize_eq hidx
  rw [cast_usize_val] at hl
  unfold check.Checker.free at hi
  obtain ⟨s', hs', hi⟩ := bind_eq_ok hi
  obtain ⟨j, hj, hi⟩ := bind_eq_ok hi
  obtain ⟨n, hn, hi⟩ := bind_eq_ok hi
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs'
  cases Result.ok_injective hs'
  simp only [lift] at hj
  cases Result.ok_injective hj
  have hcell := arena_index_cell hwf hn
  rw [cast_usize_val] at hcell
  cases n with
  | Free i3 =>
    cases Result.ok_injective hi
    exact ⟨i, o, hcell, by simpa [alloc.vec.Vec.deref] using hl⟩
  | _ => all_goals simp at hi

theorem rtd_cell {nodes : Nat → Option expr_ast.Node} {e : U32} {r : RawTerm}
    (h : RawTermDenotes nodes e r) : ∃ n, nodes e.val = some n := by
  cases h <;> exact ⟨_, ‹_›⟩

theorem QuotePost.lvl {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (h : QuotePost rows G Δ en en' G')
    {m : U32} {u : Lvl} (hm : LvlEval (arenaCell en.t.u.levels) m u) :
    LvlEval (arenaCell en'.t.u.levels) m u :=
  LvlEval.mono h.xL hm

/-- A constructor's parameter domain `d` converts with the type of the block's parameter `p`, a checker
local. -/
def ParamCert (W : World) (T : LocalTable) (Δ : Ctx) (en : nbe.Engine) (d p : U32) : Prop :=
  ∃ (i pt : U32) (o : Option U32) (va vb : CVal), arenaCell en.t.scope.nodes p.val = some (.Free i) ∧
    en.locals.val[i.val]? = some (pt, o) ∧ Replays W T Δ (.eval CEnv.empty d va) ∧
    Replays W T Δ (.eval CEnv.empty pt vb) ∧ ConvReplays W T Δ va vb

theorem ParamCert.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {en en' : nbe.Engine} {d p : U32}
    (h : ParamCert W T Δ en d p) (hX : WorldExtends W W') (hg : LocalTable.Grows T T')
    (hn : ArenaExtends en.t.scope.nodes en'.t.scope.nodes)
    (hloc : ∃ added, en'.locals.val = en.locals.val ++ added) : ParamCert W' T' Δ en' d p := by
  obtain ⟨added, hadd⟩ := hloc
  obtain ⟨i, pt, o, va, vb, hc, hl, hRa, hRb, hcv⟩ := h
  refine ⟨i, pt, o, va, vb, hn _ _ hc, ?_, hRa.mono hX hg, hRb.mono hX hg, hcv.mono hX hg⟩
  rw [hadd, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hl).1]
  exact hl

/-- Two certified handles of the same node name the same local. -/
theorem VarOK.idx_eq {a b : verified_arena.Arena expr_ast.Node} {l l' : alloc.vec.Vec (U32 × Option U32)}
    {v : U32} {q q' : U32 × RawTerm} (h : VarOK a l v q) (h' : VarOK b l' v q') (hx : ArenaExtends a b) :
    q.1 = q'.1 := by
  obtain ⟨_, _, hc, -, -⟩ := h
  obtain ⟨_, _, hc', -, -⟩ := h'
  have := hx _ _ hc
  rw [hc'] at this
  simpa using this.symm

/-- What a type former's telescope binds for the binder `xa = (x, a)` at position `k`: a checker local
`x`, which is the block's `k`-th parameter when `k < np`, either opened fresh at the domain `a`
stripped of gadget annotations or a parameter whose type converts with `a`. -/
def BinderFact (W : World) (T : LocalTable) (Δ : Ctx) (en : nbe.Engine) (gs : Option inductive.Gadgets)
    (params : alloc.vec.Vec U32) (np k : Nat) (xa : U32 × U32) : Prop :=
  ∃ q, VarOK en.t.scope.nodes en.locals xa.1 q ∧ (k < np → params.val[k]? = some xa.1) ∧
    ((∃ ra g ty, gs = some g ∧ RawTermDenotes (arenaCell en.t.scope.nodes) xa.2 ra ∧
        Unannotates g.unary.val g.binary.val ra q.2 ∧ en.locals.val[q.1.val]? = some (ty, none)) ∨
      ParamCert W T Δ en xa.2 xa.1)

theorem BinderFact.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {en en' : nbe.Engine}
    {gs gs' : Option inductive.Gadgets} {params params' : alloc.vec.Vec U32} {np k : Nat} {xa : U32 × U32}
    (h : BinderFact W T Δ en gs params np k xa) (hX : WorldExtends W W') (hg : LocalTable.Grows T T')
    (hn : ArenaExtends en.t.scope.nodes en'.t.scope.nodes)
    (hloc : ∃ added, en'.locals.val = en.locals.val ++ added) (hp : params.val <+: params'.val)
    (hgs : ∀ g, gs = some g → gs' = some g) :
    BinderFact W' T' Δ en' gs' params' np k xa := by
  obtain ⟨q, hv, hk, hor⟩ := h
  refine ⟨q, hv.grow hn hloc, fun hlt => ?_, ?_⟩
  · obtain ⟨tl, htl⟩ := hp
    rw [← htl, List.getElem?_append_left (List.getElem?_eq_some_iff.mp (hk hlt)).1]
    exact hk hlt
  · rcases hor with ⟨ra, g, ty, hgs0, hr, hu, hl⟩ | hpc
    · obtain ⟨added, hadd⟩ := hloc
      refine .inl ⟨ra, g, ty, hgs g hgs0, hr.mono hn, hu, ?_⟩
      rw [hadd, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hl).1]
      exact hl
    · exact .inr (hpc.mono hX hg hn hloc)

include hF in
/-- `inductive::type_former_telescope` loop (`inductive.rs:1417-1451`): an accepted walk peels Π
binders off the reduct of a type former, binding the parameters (fresh checked locals for the first
family, the first family's locals for the others) and the indices (fresh locals) and reducing each
instantiated body; it stops at a reduct that is not a Π node. -/
theorem former_tele_loop_ok :
    ∀ (ck : check.Checker) (ty : U32) (np : Usize) (first : Bool) (params : alloc.vec.Vec U32) (ty1 : U32)
      (count : Usize) (il : Option U32)
      (out : _root_.Sum (Usize × U32 × U32 × check.Checker × alloc.vec.Vec U32)
        ((core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic)) × check.Checker ×
          alloc.vec.Vec U32)),
      inductive.type_former_telescope_loop ck ty np first params ty1 count il = ok out →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld ck.en) G Δ ck.en → OuterOK rows ck.en →
        ck.en.«meta».val = [] → ty1.val < arenaLen ck.en.t.scope.nodes →
        ∀ pqs, OpenedRun ck.en.t.scope.nodes ck.en.locals params.val pqs →
        (first = true → count.val ≤ np.val → params.val.length = count.val) →
        (∀ m, il = some m → ∃ u, LvlEval (arenaCell ck.en.t.u.levels) m u) →
        GadgetsInv ck.en.t rows ck.gadgets →
        match out with
        | .inl (cnt, tyF, ilF, ckF, pF) => ∃ G' xs, QuotePost rows G Δ ck.en ckF.en G' ∧
            TeleSteps (engineWorld ckF.en) G'.locals Δ (arenaCell ckF.en.t.scope.nodes) ty1 xs tyF ∧
            cnt.val = count.val + xs.length ∧ (∃ u, LvlEval (arenaCell ckF.en.t.u.levels) ilF u) ∧
            (∃ pqs', OpenedRun ckF.en.t.scope.nodes ckF.en.locals pF.val pqs') ∧
            ((first = false ∨ np.val ≤ count.val) → pF = params) ∧
            (first = true → count.val ≤ np.val →
              pF.val.length = params.val.length + min (np.val - count.val) xs.length) ∧
            params.val <+: pF.val ∧
            GadgetsInv ckF.en.t rows ckF.gadgets ∧ (∀ g, ck.gadgets = some g → ckF.gadgets = some g) ∧
            (∀ k (hk : k < xs.length),
              BinderFact (engineWorld ckF.en) G'.locals Δ ckF.en ckF.gadgets pF np.val (count.val + k) (xs[k]'hk)) ∧
            ∃ qs, List.Forall₂ (VarOK ckF.en.t.scope.nodes ckF.en.locals) (xs.map (·.1)) qs ∧
              (∀ k k' (hk : k < qs.length) (hk' : k' < qs.length), np.val ≤ count.val + k' → k < k' →
                (qs[k]'hk).1.val < (qs[k']'hk').1.val) ∧
              (∀ k' (hk' : k' < qs.length), np.val ≤ count.val + k' →
                ck.en.locals.val.length ≤ (qs[k']'hk').1.val) ∧
              ∀ F, (∀ i, F i → i < ck.en.locals.val.length) → LocalsScoped ck.en.t.scope.nodes ck.en.locals.val F →
                RawScoped ck.en.t.scope.nodes ty1 F →
                (∀ h ∈ params.val, ∀ q, VarOK ck.en.t.scope.nodes ck.en.locals h q → F q.1.val) →
                TeleScoped F qs ∧ LocalsScoped ckF.en.t.scope.nodes ckF.en.locals.val (addQs F qs)
        | .inr q => ∃ e, q.1 = .Err e := by
  partial_induct inductive.type_former_telescope_loop
  intro loop ih ck ty np first params ty1 count il out h0 G Δ hinv ho hmeta hty1 pqs hparams hlen0 hil hgI
  obtain ⟨s, hs, hA⟩ := bind_eq_ok h0
  obtain ⟨i, hi, hB⟩ := bind_eq_ok hA
  obtain ⟨n, hn, hC⟩ := bind_eq_ok hB
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  simp only [lift] at hi
  cases Result.ok_injective hi
  have hcell := arena_index_cell ho.store.terms.nodesWF hn
  rw [cast_usize_val] at hcell
  cases n with
  | Pi a b =>
    obtain ⟨rty, hrty⟩ := ho.decodes hty1
    obtain ⟨ra, rb, hrpi, hra, hrb⟩ := raw_inv hcell hrty
    obtain ⟨s1, hs1, hD⟩ := bind_eq_ok hC
    have hdom : ∀ (ck1 : check.Checker) (params1 : alloc.vec.Vec U32) (il1 : Option U32) (b1 x : U32),
        s1 = .inl (ck1, params1, il1, b1, x) →
        ∃ G1, QuotePost rows G Δ ck.en ck1.en G1 ∧ ck1.en.locals.val ≠ [] ∧ b1 = b ∧
          x.val < arenaLen ck1.en.t.scope.nodes ∧
          (∃ pqs1, OpenedRun ck1.en.t.scope.nodes ck1.en.locals params1.val pqs1) ∧
          ((first = false ∨ np.val ≤ count.val) → params1 = params) ∧
          (first = true → count.val < np.val → params1.val = params.val ++ [x]) ∧
          GadgetsInv ck1.en.t rows ck1.gadgets ∧ (∀ g, ck.gadgets = some g → ck1.gadgets = some g) ∧
          BinderFact (engineWorld ck1.en) G1.locals Δ ck1.en ck1.gadgets params1 np.val count.val (x, a) ∧
          ((∃ q added tyl, VarOK ck1.en.t.scope.nodes ck1.en.locals x q ∧ (∀ i, FreeIn i q.2 → FreeIn i ra) ∧
              ck1.en.locals.val = ck.en.locals.val ++ added ++ [(tyl, none)] ∧
              q.1.val = (ck.en.locals.val ++ added).length ∧
              RawTermDenotes (arenaCell ck1.en.t.scope.nodes) tyl q.2) ∨ x ∈ params.val) ∧
          (np.val ≤ count.val → ∀ q, VarOK ck1.en.t.scope.nodes ck1.en.locals x q →
            ck.en.locals.val.length ≤ q.1.val) ∧
          (∀ m, il1 = some m → ∃ u, LvlEval (arenaCell ck1.en.t.u.levels) m u) := by
      intro ck1 params1 il1 b1 x hs1eq
      rw [hs1eq] at hs1
      split at hs1
      · rename_i hcnt
        obtain ⟨s2, hs2, hE⟩ := bind_eq_ok hs1
        cases s2 with
        | inr p =>
          simp only [bind_ok] at hE
          cases Result.ok_injective hE
        | inl t' =>
          obtain ⟨ckA, paramsA, xA⟩ := t'
          obtain ⟨s3', hs3e, hE'⟩ := bind_eq_ok hE
          have hs3eq := (Result.ok_injective hs3e).symm
          subst hs3eq
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : ckA = ck1 ∧ paramsA = params1 ∧ il = il1 ∧ b = b1 ∧ xA = x := by
            have := Result.ok_injective hE'
            simp only [Sum.inl.injEq, Prod.mk.injEq] at this
            exact this
          split at hs2
          · rename_i hfst
            obtain ⟨⟨a1, ckg⟩, hun, hF1⟩ := bind_eq_ok hs2
            obtain ⟨⟨r, ck2⟩, hcl, hF2⟩ := bind_eq_ok hF1
            obtain ⟨g, rfl, hsome, hgOK, hunr⟩ :=
              unannotated_gadgets ho.env.table ho.store.terms.nodesWF ho.levels.mem hgI hun
            obtain ⟨ra1, hra1, hUn⟩ := hunr ra hra
            cases r with
            | Err _ =>
              cases Result.ok_injective hF2
            | Ok val =>
              obtain ⟨params', hpush, hF3⟩ := bind_eq_ok hF2
              obtain ⟨rfl, rfl, rfl⟩ : ck2 = ckA ∧ params' = paramsA ∧ val = xA := by
                have := Result.ok_injective hF3
                simp only [Sum.inl.injEq, Prod.mk.injEq] at this
                exact this
              obtain ⟨xi, hxi, hloc2, -, hx2, -, hcellv, -, -, -, hgad2, G1, hq, -⟩ :=
                checked_local_ok hF (ck := { ck with gadgets := some g }) hinv ho hmeta hcl
              have hpv := Layered.Nbe.vec_push hpush
              have hxi' : xi.val = ck.en.locals.val.length := hxi
              have hpl : params.val.length = count.val := hlen0 hfst (Nat.le_of_lt hcnt)
              refine ⟨G1, hq, by rw [hloc2]; simp, rfl, arenaCell_some_lt hq.outer.store.terms.nodesWF hcellv,
                ⟨pqs ++ [(xi, ra1)], ?_⟩, fun h => ?_, fun _ _ => hpv,
                by rw [hgad2]; exact hgOK.mono hq.xN hq.xL, fun g0 h0 => by rw [hgad2, hsome g0 h0],
                ⟨(xi, ra1), ⟨a1, none, hcellv, ?_, hra1.mono hx2⟩, fun _ => ?_,
                  .inl ⟨ra, g, a1, hgad2, hra.mono hx2, hUn, ?_⟩⟩,
                .inl ⟨(xi, ra1), [], a1, ⟨a1, none, hcellv, by rw [hloc2, hxi]; simp, hra1.mono hx2⟩,
                  fun i hi => freeIn_unannotates hUn hi, by rw [hloc2]; simp, by rw [hxi']; simp, hra1.mono hx2⟩,
                fun h => absurd hcnt (Nat.not_lt.mpr h),
                fun m hm => ?_⟩
              · rw [hpv]
                refine (hparams.grow hq.xN hq.locals).push ⟨a1, none, hcellv, ?_, hra1.mono hx2⟩ ?_
                · rw [hloc2, hxi]
                  simp
                · intro p hp
                  obtain ⟨v, hv⟩ := forall₂_mem_right hparams.1 hp
                  have := hv.lt_len
                  change p.1.val < xi.val
                  omega
              · rcases h with h | h
                · rw [hfst] at h; cases h
                · exact absurd hcnt (Nat.not_lt.mpr h)
              · rw [hloc2, hxi]
                simp
              · rw [hpv, List.getElem?_append_right (by omega)]
                simp [hpl]
              · rw [hloc2, hxi]
                simp
              · obtain ⟨u, hu⟩ := hil m hm
                exact ⟨u, hq.lvl hu⟩
          · rename_i hfst
            obtain ⟨p, hp, hF1⟩ := bind_eq_ok hs2
            obtain ⟨pt, hpt, hF2⟩ := bind_eq_ok hF1
            obtain ⟨s3, hs3, hF3⟩ := bind_eq_ok hF2
            obtain ⟨s4, hs4, hF4⟩ := bind_eq_ok hF3
            cases s4 with
            | inl p1 =>
              cases Result.ok_injective hF4
            | inr t4 =>
              obtain ⟨ck2, params2, p2⟩ := t4
              obtain ⟨rfl, rfl, rfl⟩ : ck2 = ckA ∧ params2 = paramsA ∧ p2 = xA := by
                have := Result.ok_injective hF4
                simp only [Sum.inl.injEq, Prod.mk.injEq] at this
                exact this
              obtain ⟨li, lo, hcli, hli⟩ := annotation_ok ho.store.terms.nodesWF hpt
              have hpmem : p ∈ params.val := List.mem_of_getElem? (vec_index hp)
              cases s3 with
              | inr p1 =>
                cases Result.ok_injective hs4
              | inl ckB =>
                have hq0 : ∃ G0, QuotePost rows G Δ ck.en ckB.en G0 ∧ ckB.gadgets = ck.gadgets := by
                  split at hs3
                  · obtain ⟨⟨r, ckI⟩, hinf, hs3'⟩ := bind_eq_ok hs3
                    cases r with
                    | Err _ => cases Result.ok_injective hs3'
                    | Ok _ =>
                      cases Result.ok_injective hs3'
                      obtain ⟨G0, hq0, hckI, -⟩ := infer_sort_post hF hinv ho hinf
                      exact ⟨G0, hq0, (congrArg check.Checker.gadgets hckI).trans rfl⟩
                  · cases Result.ok_injective hs3
                    exact ⟨G, QuotePost.refl hinv ho, rfl⟩
                obtain ⟨G0, hq0, hgB⟩ := hq0
                obtain ⟨⟨r, ckC⟩, hdq, hG1⟩ := bind_eq_ok hs4
                obtain ⟨s5, hs5, hG2⟩ := bind_eq_ok hG1
                have hs5eq : s5 = .inr (ck2, params2, p2) := by
                  cases s5 <;> exact Result.ok_injective hG2
                subst hs5eq
                cases r with
                | Err _ =>
                  cases Result.ok_injective hs5
                | Ok bv =>
                  cases bv with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hs5
                    obtain ⟨_, _, hs5'⟩ := bind_eq_ok hs5
                    cases Result.ok_injective hs5'
                  | true =>
                    simp only [↓reduceIte] at hs5
                    obtain ⟨rfl, rfl, rfl⟩ : ckC = ck2 ∧ params = params2 ∧ p = p2 := by
                      have := Result.ok_injective hs5
                      simp only [Sum.inr.injEq, Prod.mk.injEq] at this
                      exact this
                    obtain ⟨G3, va, vb, hp3, hckC, hRa, hRb, hconv⟩ :=
                      checker_defeq_true (engineWorld ckB.en) hq0.outer.pinD2 hq0.inv hdq
                    have hgadA : ckC.gadgets = ck.gadgets := ((congrArg check.Checker.gadgets hckC).trans rfl).trans hgB
                    have hq03 := QuotePost.of_engine hq0.outer hp3
                    have hq3 := hq0.trans hq03
                    obtain ⟨qp, hqp⟩ := forall₂_mem_left hparams.1 hpmem
                    obtain ⟨added3, hadd3⟩ := hq3.locals
                    refine ⟨G3, hq3, ?_, rfl, hq3.lt ho (hparams.lt_arena ho.store.terms.nodesWF p hpmem),
                      ⟨pqs, hparams.grow hq3.xN hq3.locals⟩, fun _ => rfl, fun h _ => absurd h hfst,
                      by rw [hgadA]; exact hgI.mono hq3.xN hq3.xL, fun g0 h0 => by rw [hgadA]; exact h0,
                      ⟨qp, hqp.grow hq3.xN hq3.locals, fun _ => vec_index hp,
                        .inr ⟨li, pt, lo, va, vb, hq3.xN _ _ hcli, by
                          rw [hadd3, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hli).1]; exact hli,
                          hRa.mono hq03.wx (fun _ _ _ h => h), hRb.mono hq03.wx (fun _ _ _ h => h),
                          hconv.mono hq03.wx (fun _ _ _ h => h)⟩⟩, .inr hpmem, fun h => absurd hcnt (Nat.not_lt.mpr h),
                      fun m hm => ?_⟩
                    · obtain ⟨added, hadd⟩ := hq3.locals
                      rw [hadd]
                      intro hnil
                      have := List.append_eq_nil_iff.mp hnil
                      rw [this.1] at hli
                      simp at hli
                    · obtain ⟨u, hu⟩ := hil m hm
                      exact ⟨u, hq3.lvl hu⟩
      · rename_i hcnt
        obtain ⟨⟨r, ckI⟩, hinf, hE⟩ := bind_eq_ok hs1
        cases r with
        | Err _ =>
          cases Result.ok_injective hE
        | Ok l =>
          obtain ⟨G1, hqI, hckI, τ, u, hlv, -, -⟩ := infer_sort_post hF hinv ho hinf
          have hgI' : ckI.gadgets = ck.gadgets := (congrArg check.Checker.gadgets hckI).trans rfl
          obtain ⟨⟨ckM, i1⟩, hmx, hE1⟩ := bind_eq_ok hE
          obtain ⟨⟨a1, ckU⟩, hun, hE2⟩ := bind_eq_ok hE1
          obtain ⟨⟨xv, ckL⟩, hloc, hE3⟩ := bind_eq_ok hE2
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : ckL = ck1 ∧ params = params1 ∧ some i1 = il1 ∧ b = b1 ∧ xv = x := by
            have := Result.ok_injective hE3
            simp only [Sum.inl.injEq, Prod.mk.injEq] at this
            exact this
          have hqM : ∃ uM, QuotePost rows G Δ ck.en ckM.en G1 ∧ LvlEval (arenaCell ckM.en.t.u.levels) i1 uM ∧
              ckM.gadgets = ck.gadgets := by
            cases il with
            | none =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmx)
              exact ⟨u, hqI, hlv, hgI'⟩
            | some m =>
              obtain ⟨⟨val1, t⟩, hmax, hmx'⟩ := bind_eq_ok hmx
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmx')
              obtain ⟨um, hum⟩ := hil m rfl
              obtain ⟨ht, hw, hx, hev⟩ := terms_max_ok hqI.outer.levels (hqI.lvl hum) hlv hmax
              have hsc : t.scope = ckI.en.t.scope := by rw [ht]
              have hinst : InstOK t := by rw [ht]; exact hqI.outer.inst.level_grow hx
              obtain ⟨hinvM, hoM, hXM⟩ := hqI.inv.levels_step hF hqI.outer hsc hw hx hinst
              exact ⟨_, hqI.trans (QuotePost.of_terms hinvM hoM (by rw [hsc]; exact ArenaExtends.refl _) hx hXM), hev,
                hgI'⟩
          obtain ⟨uM, hqM, hevM, hgM⟩ := hqM
          obtain ⟨g, rfl, hsome, hgOK, hunr⟩ := unannotated_gadgets hqM.outer.env.table hqM.outer.store.terms.nodesWF
            hqM.outer.levels.mem (by rw [hgM]; exact hgI.mono hqM.xN hqM.xL) hun
          obtain ⟨ra1, hra1, hUn⟩ := hunr ra (hra.mono hqM.xN)
          obtain ⟨xi, hxi, hlocL, hcellL, hgadL, hqL, -⟩ := checker_local_post hF (ck := { ckM with gadgets := some g })
            hqM.inv hqM.outer (by rw [hqM.meta]; exact hmeta) hloc
          have hq := hqM.trans hqL
          obtain ⟨addM, haddM⟩ := hqM.locals
          refine ⟨G1, hq, by rw [hlocL]; simp, rfl, arenaCell_some_lt hq.outer.store.terms.nodesWF hcellL,
            ⟨pqs, hparams.grow hq.xN hq.locals⟩, fun _ => rfl, fun _ h => absurd h hcnt,
            by rw [hgadL]; exact hgOK.mono hqL.xN hqL.xL,
            fun g0 h0 => by rw [hgadL, hsome g0 (by rw [hgM]; exact h0)],
            ⟨(xi, ra1), ⟨a1, none, hcellL, by rw [hlocL, hxi]; simp, hra1.mono hqL.xN⟩, fun h => absurd h hcnt,
              .inl ⟨ra, g, a1, hgadL, hra.mono hq.xN, hUn, by rw [hlocL, hxi]; simp⟩⟩,
            .inl ⟨(xi, ra1), addM, a1, ⟨a1, none, hcellL, by rw [hlocL, hxi]; simp, hra1.mono hqL.xN⟩,
              fun i hi => freeIn_unannotates hUn hi, by rw [hlocL]; exact congrArg (· ++ [(a1, none)]) haddM,
              by rw [← haddM]; exact hxi, hra1.mono hqL.xN⟩, fun _ q hq' => ?_,
              fun m hm => ?_⟩
          · obtain ⟨_, _, hc, -, -⟩ := hq'
            rw [hcellL] at hc
            have hq1 : xi = q.1 := by simpa using hc
            have h1 : xi.val = ckM.en.locals.val.length := hxi
            obtain ⟨added, hadd⟩ := hqM.locals
            rw [← hq1, h1, hadd, List.length_append]
            omega
          simp only [Option.some.injEq] at hm
          subst hm
          exact ⟨uM, hqL.lvl hevM⟩
    have hdomErr : ∀ r0 c0, s1 = .inr (r0, c0) → ∃ e, r0 = .Err e := by
      intro r0 c0 hs1eq
      rw [hs1eq] at hs1
      unwind hs1
      all_goals
        first
          | (have hq := Result.ok_injective hs1
             simp only [Sum.inr.injEq, Prod.mk.injEq] at hq
             obtain ⟨rfl, -⟩ := hq
             exact ⟨_, rfl⟩)
          | (have hq := Result.ok_injective hs1
             simp at hq)
    revert hD
    cases s1 with
    | inr p =>
      intro hD
      obtain ⟨r0, c0⟩ := p
      obtain ⟨e0, rfl⟩ := hdomErr r0 c0 rfl
      simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at hD
      cases Result.ok_injective hD
      exact ⟨_, rfl⟩
    | inl t =>
      intro hD
      obtain ⟨ck1, params1, il1, b1, x⟩ := t
      obtain ⟨G1, hq1, hloc1, rfl, hx1, ⟨pqs1, hp1⟩, hkeep1, hpush1, hgI1, hmono1, hbf1, hnew1, hfresh1, hil1⟩ :=
        hdom _ _ _ _ _ rfl
      obtain ⟨s2, hs2', hK⟩ := bind_eq_ok hD
      obtain ⟨⟨ty2, t1⟩, hsub, hL⟩ := bind_eq_ok hs2'
      obtain ⟨rx, hrx⟩ := hq1.outer.decodes hx1
      obtain ⟨hq2, hr2⟩ := subst_post hF hq1.inv hq1.outer (by rw [hq1.meta]; exact hmeta) hloc1
        (hrb.mono hq1.xN) hrx hsub
      obtain ⟨⟨r2, ck2⟩, hwh, hM⟩ := bind_eq_ok hL
      cases r2 with
      | Err _ =>
        have hs2eq := (Result.ok_injective hM).symm
        subst hs2eq
        obtain ⟨s3, hs3', hO⟩ := bind_eq_ok hK
        have hs3eq := (Result.ok_injective hs3').symm
        subst hs3eq
        cases Result.ok_injective hO
        exact ⟨_, rfl⟩
      | Ok val =>
        obtain ⟨count1, hc1, hM'⟩ := bind_eq_ok hM
        have hs2eq := (Result.ok_injective hM').symm
        subst hs2eq
        obtain ⟨s3, hs3', hO⟩ := bind_eq_ok hK
        have hs3eq := (Result.ok_injective hs3').symm
        subst hs3eq
        have hJ : loop ck2 ty np first params1 val count1 il1 = ok out := hO
        have hty2 : ty2.val < arenaLen t1.scope.nodes := by
          obtain ⟨n0, hc0⟩ := rtd_cell hr2
          exact arenaCell_some_lt hq2.outer.store.terms.nodesWF hc0
        obtain ⟨G2, hq3, hck2, hlt2, hcert, hclw⟩ := checker_whnf_ok hF hq2.inv hq2.outer hty2 hwh
        have hgad2 : ck2.gadgets = ck1.gadgets := (congrArg check.Checker.gadgets hck2).trans rfl
        have hq13 := (hq1.trans hq2).trans hq3
        have hrec := ih ck2 ty np first params1 val count1 il1 out hJ G2 Δ hq3.inv hq3.outer
          (by rw [hq13.meta]; exact hmeta) hlt2 pqs1 (hp1.grow (hq2.trans hq3).xN (hq2.trans hq3).locals)
          (fun hf hle => by
            have hc1v' : count1.val = count.val + 1 := by
              have := usize_add_val hc1
              simpa using this
            rw [hpush1 hf (by omega), List.length_append, hlen0 hf (by omega)]
            simp [hc1v'])
          (fun m hm => by obtain ⟨u, hu⟩ := hil1 m hm; exact ⟨u, (hq2.trans hq3).lvl hu⟩)
          (by rw [hgad2]; exact hgI1.mono (hq2.trans hq3).xN (hq2.trans hq3).xL)
        cases out with
        | inr _ => exact hrec
        | inl q =>
          obtain ⟨cnt, tyF, ilF, ckF, pF⟩ := q
          obtain ⟨G3, xs, hq4, hts, hcnt, hlv, hpF, hkeepF, hlenF, hpreF, hgIF, hmonoF, hbfs, qs', hqs', hpw', hfr',
            hsc'⟩ := hrec
          have hall := hq13.trans hq4
          have hc1v : count1.val = count.val + 1 := by
            have := usize_add_val hc1
            simpa using this
          have hpre1 : params.val <+: params1.val := by
            by_cases hlt : count.val < np.val
            · cases first with
              | true => rw [hpush1 rfl hlt]; exact List.prefix_append _ _
              | false => rw [hkeep1 (.inl rfl)]
            · rw [hkeep1 (.inr (Nat.le_of_not_lt hlt))]
          have hq1F := (hq2.trans hq3).trans hq4
          obtain ⟨q0, hv0, -⟩ := id hbf1
          have h12 := (hq2.trans hq3).locals
          have h02 := hq13.locals
          have hv0F := hv0.grow hq1F.xN hq1F.locals
          refine ⟨G3, (x, a) :: xs, hall, ?_, ?_, hlv, hpF, fun h => ?_, fun hf hle => ?_, hpre1.trans hpreF,
            hgIF, fun g0 h0 => hmonoF g0 (by rw [hgad2]; exact hmono1 g0 h0), fun k hk => ?_, q0 :: qs', .cons hv0F hqs', fun k k' hk hk' hnk hkk => ?_, fun k' hk' hnk => ?_,
            fun F hF hL hR hP => ?_⟩
          · exact .pi (hall.xN _ _ hcell) (hrb.mono hall.xN) (hrx.mono ((hq2.trans hq3).trans hq4).xN)
              (hr2.mono (hq3.trans hq4).xN) (hcert.imp id (·.mono hq4.wx hq4.ghost.locals)) hts
          · rw [hcnt, hc1v]
            simp
            omega
          · rw [hkeepF (h.imp id (fun h' => by omega)), hkeep1 h]
          · by_cases hlt : count.val < np.val
            · rw [hlenF hf (by omega), hpush1 hf hlt]
              simp only [List.length_append, List.length_cons, List.length_nil, Nat.min_def]
              split <;> split <;> omega
            · have hnp : np.val ≤ count.val := Nat.le_of_not_lt hlt
              rw [hkeepF (.inr (by omega)), hkeep1 (.inr hnp)]
              simp only [List.length_cons, Nat.min_def]
              split <;> omega
          · cases k with
            | zero =>
              simpa using hbf1.mono hq1F.wx hq1F.ghost.locals hq1F.xN hq1F.locals hpreF
                (fun g0 h0 => hmonoF g0 (by rw [hgad2]; exact h0))
            | succ k =>
              have h1 := hbfs k (by simpa using hk)
              rw [show count1.val + k = count.val + (k + 1) by omega] at h1
              simpa using h1
          · cases k' with
            | zero => omega
            | succ j =>
              have hj : j < qs'.length := by simpa using hk'
              cases k with
              | zero =>
                have hf := hfr' j hj (by omega)
                have hl := hv0.lt_len
                obtain ⟨ad, had⟩ := h12
                have : ck1.en.locals.val.length ≤ ck2.en.locals.val.length := by rw [had]; simp
                simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                omega
              | succ i =>
                simpa using hpw' i j (by simpa using hk) hj (by omega) (by omega)
          · cases k' with
            | zero =>
              exact hfresh1 (by omega) q0 hv0
            | succ j =>
              have hf := hfr' j (by simpa using hk') (by omega)
              obtain ⟨ad, had⟩ := h02
              have : ck.en.locals.val.length ≤ ck2.en.locals.val.length := by rw [had]; simp
              simp only [List.getElem_cons_succ]
              omega
          · -- the bound local is scoped, and so are the instantiated body and its reduct
            have hpi : ∀ i, FreeIn i (.pi ra rb) → F i.val := by rw [← hrpi]; exact hR.of_raw hrty
            have hl01 : ck.en.locals.val.length ≤ ck1.en.locals.val.length := hq1.locals_le
            have hq0lt : q0.1.val < ck1.en.locals.val.length := hv0.lt_len
            have hF1 : ∀ i, (F i ∨ i = q0.1.val) → i < ck1.en.locals.val.length := fun i hi => by
              rcases hi with hi | rfl
              · exact lt_of_lt_of_le (hF i hi) hl01
              · exact hq0lt
            obtain ⟨hq0F, hL1⟩ : (∀ i, FreeIn i q0.2 → F i.val) ∧
                LocalsScoped ck1.en.t.scope.nodes ck1.en.locals.val (fun i => F i ∨ i = q0.1.val) := by
              rcases hnew1 with ⟨q, added, tyl, hvq, hfq, hlocq, hq1v, htyl⟩ | hxp
              · obtain rfl := VarOK.functional hvq hv0
                have hqF : ∀ i, FreeIn i q.2 → F i.val := fun i hi => hpi i (.inl (hfq i hi))
                have hpush := ((hL.grow hq1.xN ⟨added, rfl⟩ hF).push (ty := tyl)
                  (fun i hi => by have := hF i hi; simp; omega) ⟨q.2, htyl, hqF⟩)
                rw [← hlocq, ← hq1v] at hpush
                exact ⟨hqF, hpush⟩
              · obtain ⟨qp, hqp⟩ := forall₂_mem_left hparams.1 hxp
                obtain rfl := VarOK.functional (hqp.grow hq1.xN hq1.locals) hv0
                have hFq : F qp.1.val := hP x hxp qp hqp
                obtain ⟨tyq, valq, -, hlq, hrq⟩ := hqp
                have hqF : ∀ i, FreeIn i qp.2 → F i.val := fun i hi =>
                  ((hL qp.1.val tyq valq hlq hFq).1.of_raw hrq i hi).1
                have hFeq : (fun i => F i ∨ i = qp.1.val) = F :=
                  funext fun i => propext ⟨fun h => h.elim id (fun e => e ▸ hFq), .inl⟩
                rw [hFeq]
                exact ⟨hqF, hL.grow hq1.xN hq1.locals hF⟩
            have hrx0 : rx = .free q0.1 := by
              obtain ⟨-, -, hc0, -, -⟩ := hv0
              exact RawTermDenotes.functional hrx (.free hc0)
            have hR2 : RawScoped t1.scope.nodes ty2 (fun i => F i ∨ i = q0.1.val) := ⟨_, hr2, fun i hi => by
              rcases freeIn_substBlock hi with h | ⟨a', ha', h⟩
              · exact .inl (hpi i (.inr h))
              · simp only [List.mem_singleton] at ha'
                subst ha'
                rw [hrx0] at h
                simp only [FreeIn] at h
                exact .inr (by rw [h])⟩
            have hRv := hq3.scoped hclw hlt2 (fun i hi => lt_of_lt_of_le (hF1 i hi) hq2.locals_le)
              (hL1.grow hq2.xN hq2.locals hF1) hR2
            have hq23 := hq2.trans hq3
            obtain ⟨hT', hLF⟩ := hsc' _ (fun i hi => lt_of_lt_of_le (hF1 i hi) hq23.locals_le)
              (hL1.grow hq23.xN hq23.locals hF1) hRv (fun h hh q hq => by
                by_cases hc : first = true ∧ count.val < np.val
                · rw [hpush1 hc.1 hc.2] at hh
                  rcases List.mem_append.mp hh with hh | hh
                  · obtain ⟨qp, hqp⟩ := forall₂_mem_left hparams.1 hh
                    obtain rfl := VarOK.functional (hqp.grow (hq1.xN.trans hq23.xN) (hq1.trans hq23).locals) hq
                    exact .inl (hP h hh _ hqp)
                  · simp only [List.mem_singleton] at hh
                    subst hh
                    obtain rfl := VarOK.functional (hv0.grow hq23.xN hq23.locals) hq
                    exact .inr rfl
                · have hk : first = false ∨ np.val ≤ count.val := by
                    cases first
                    · exact .inl rfl
                    · exact .inr (Nat.le_of_not_lt fun h => hc ⟨rfl, h⟩)
                  rw [hkeep1 hk] at hh
                  obtain ⟨qp, hqp⟩ := forall₂_mem_left hparams.1 hh
                  obtain rfl := VarOK.functional (hqp.grow (hq1.xN.trans hq23.xN) (hq1.trans hq23).locals) hq
                  exact .inl (hP h hh _ hqp))
            refine ⟨⟨hq0F, hT'⟩, ?_⟩
            rw [← addQs_cons_eq]
            exact hLF
  | _ =>
    all_goals
      obtain ⟨i1, hi1, hD⟩ := bind_eq_ok hC
      cases Result.ok_injective hD
      refine ⟨G, [], QuotePost.refl hinv ho, .stop hcell (fun _ _ hc => by cases hc), by simp, ?_, ⟨pqs, hparams⟩,
        fun _ => rfl, fun _ _ => by simp, List.prefix_refl _, hgI, fun _ h => h, fun k hk => absurd hk (by simp),
        [], .nil,
        fun _ _ _ hk' => absurd hk' (by simp), fun _ hk' => absurd hk' (by simp),
        fun F _ hL _ _ => ⟨trivial, by rw [addQs_nil]; exact hL⟩⟩
      cases il with
      | none =>
        simp only [lift, core.option.Option.unwrap_or] at hi1
        cases Result.ok_injective hi1
        exact ⟨_, .zero ho.levels.zeroAt0⟩
      | some _ =>
        simp only [lift, core.option.Option.unwrap_or] at hi1
        cases Result.ok_injective hi1
        exact hil _ rfl

/-- The locals a former's telescope binds are opened in order: binders at or past the parameters are
ordered after every earlier binder, and the parameter binders are the parameters' locals, which are
opened in order. -/
theorem former_pairwise {W : World} {T : LocalTable} {Δ : Ctx} {en : nbe.Engine} {gs : Option inductive.Gadgets}
    {params : alloc.vec.Vec U32}
    {np : Nat} {xs : List (U32 × U32)} {qs pqs : List (U32 × RawTerm)}
    (hqs : List.Forall₂ (VarOK en.t.scope.nodes en.locals) (xs.map (·.1)) qs)
    (hp : OpenedRun en.t.scope.nodes en.locals params.val pqs)
    (hbfs : ∀ k (hk : k < xs.length), BinderFact W T Δ en gs params np k (xs[k]'hk))
    (hpw : ∀ k k' (hk : k < qs.length) (hk' : k' < qs.length), np ≤ k' → k < k' →
      (qs[k]'hk).1.val < (qs[k']'hk').1.val) :
    ∀ k k' (hk : k < qs.length) (hk' : k' < qs.length), k < k' → (qs[k]'hk).1.val < (qs[k']'hk').1.val := by
  intro k k' hk hk' hkk
  by_cases hn : np ≤ k'
  · exact hpw k k' hk hk' hn hkk
  have hlen : qs.length = xs.length := by simpa using hqs.length_eq.symm
  have hpar : ∀ j (hj : j < qs.length), j < np → ∃ (hjp : j < pqs.length), (qs[j]'hj).1 = (pqs[j]'hjp).1 := by
    intro j hj hjn
    have hjx : j < xs.length := hlen ▸ hj
    obtain ⟨q, -, hpk, -⟩ := hbfs j hjx
    have hpj := hpk hjn
    have hjl : j < params.val.length := (List.getElem?_eq_some_iff.mp hpj).1
    have hpl : params.val.length = pqs.length := hp.1.length_eq
    have hjp : j < pqs.length := hpl ▸ hjl
    have hv1 : VarOK en.t.scope.nodes en.locals (xs[j]'hjx).1 (qs[j]'hj) := by
      have := (List.forall₂_iff_get.mp hqs).2 j (by simpa using hjx) hj
      simpa using this
    have hv2 : VarOK en.t.scope.nodes en.locals (params.val[j]'hjl) (pqs[j]'hjp) := by
      have := (List.forall₂_iff_get.mp hp.1).2 j hjl hjp
      simpa using this
    have hpe : params.val[j]'hjl = (xs[j]'hjx).1 := by
      rw [List.getElem?_eq_getElem hjl] at hpj; exact Option.some.inj hpj
    rw [hpe] at hv2
    exact ⟨hjp, VarOK.idx_eq hv1 hv2 (ArenaExtends.refl _)⟩
  obtain ⟨hkp, hq⟩ := hpar k hk (by omega)
  obtain ⟨hkp', hq'⟩ := hpar k' hk' (by omega)
  rw [hq, hq']
  exact List.pairwise_iff_getElem.mp hp.2 k k' hkp hkp' hkk

include hF in
/-- `inductive::type_former_telescope` (`inductive.rs:1407-1451`): the type former reduces to a
reduct whose telescope walk ends at a non-Π reduct after `cnt` peels. -/
theorem former_tele_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {ty : U32} {np : Usize} {first : Bool}
    {params params' : alloc.vec.Vec U32} {cnt : Usize} {tyF il : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) (hmeta : ck.en.«meta».val = [])
    (hty : ty.val < arenaLen ck.en.t.scope.nodes) {pqs : List (U32 × RawTerm)}
    (hparams : OpenedRun ck.en.t.scope.nodes ck.en.locals params.val pqs) (hfst0 : first = true → params.val = [])
    (hgI : GadgetsInv ck.en.t rows ck.gadgets)
    (h : inductive.type_former_telescope ck ty np first params = ok (.Ok (cnt, tyF, il), ck', params')) :
    ∃ G' w xs, QuotePost rows G Δ ck.en ck'.en G' ∧
      (w = ty ∨ WhnfCert (engineWorld ck'.en) G'.locals Δ ty w) ∧
      TeleSteps (engineWorld ck'.en) G'.locals Δ (arenaCell ck'.en.t.scope.nodes) w xs tyF ∧
      cnt.val = xs.length ∧ (∃ u, LvlEval (arenaCell ck'.en.t.u.levels) il u) ∧
      (∃ pqs', OpenedRun ck'.en.t.scope.nodes ck'.en.locals params'.val pqs' ∧
        (first = true → RawScoped ck.en.t.scope.nodes ty (fun _ => False) → TeleScoped (fun _ => False) pqs')) ∧
      (first = false → params' = params) ∧
      (first = true → params'.val.length = params.val.length + min np.val xs.length) ∧
      params.val <+: params'.val ∧
      GadgetsInv ck'.en.t rows ck'.gadgets ∧ (∀ g, ck.gadgets = some g → ck'.gadgets = some g) ∧
      (∀ k (hk : k < xs.length),
        BinderFact (engineWorld ck'.en) G'.locals Δ ck'.en ck'.gadgets params' np.val k (xs[k]'hk)) ∧
      ∃ qs, List.Forall₂ (VarOK ck'.en.t.scope.nodes ck'.en.locals) (xs.map (·.1)) qs ∧
        ∀ k k' (hk : k < qs.length) (hk' : k' < qs.length), k < k' →
          (qs[k]'hk).1.val < (qs[k']'hk').1.val := by
  unfold inductive.type_former_telescope at h
  obtain ⟨⟨r0, ck1⟩, hw, hA⟩ := bind_eq_ok h
  cases r0 with
  | Err _ =>
    have := (Prod.mk.inj (Result.ok_injective hA)).1
    cases this
  | Ok w =>
    obtain ⟨G1, hq1, hck1, hlt, hc, hclw⟩ := checker_whnf_ok hF hinv ho hty hw
    have hg1 : ck1.gadgets = ck.gadgets := (congrArg check.Checker.gadgets hck1).trans rfl
    obtain ⟨s, hs, hB⟩ := bind_eq_ok hA
    have hrec := former_tele_loop_ok hF ck1 ty np first params w 0#usize none s hs G1 Δ hq1.inv hq1.outer
      (by rw [hq1.meta]; exact hmeta) hlt pqs (hparams.grow hq1.xN hq1.locals)
      (fun hf _ => by rw [hfst0 hf]; rfl) (fun _ hm => by cases hm) (by rw [hg1]; exact hgI.mono hq1.xN hq1.xL)
    cases s with
    | inr p =>
      cases Result.ok_injective hB
      obtain ⟨_, he⟩ := hrec
      cases he
    | inl t =>
      obtain ⟨c0, t1, i0, c, p0⟩ := t
      simp only at hB
      obtain ⟨G2, xs, hq2, hts, hcnt, hlv, hpF, hkeep, hlen, hpre, hgIF, hmonoF, hbfs, qs, hqs, hpw, -, hsc⟩ := hrec
      have hB' := Result.ok_injective hB
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hB'
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩ := hB'
      obtain ⟨pqs', hp'⟩ := hpF
      -- the first family's parameters are the first binders of its closed type's telescope
      have hscP : first = true → RawScoped ck.en.t.scope.nodes ty (fun _ => False) →
          TeleScoped (fun _ => False) pqs' := fun hf hR => by
        have hRw : RawScoped ck1.en.t.scope.nodes w (fun _ => False) :=
          hq1.scoped hclw hlt (fun _ h => h.elim) (fun _ _ _ _ h => h.elim) hR
        have hT := (hsc (fun _ => False) (fun _ h => h.elim) (fun _ _ _ _ h => h.elim) hRw
          (fun h hh => by rw [hfst0 hf] at hh; cases hh)).1
        have hlen' : p0.val.length = min np.val xs.length := by
          have := hlen hf (Nat.zero_le _)
          rw [hfst0 hf] at this
          simpa using this
        have hpe : p0.val = (xs.map (·.1)).take np.val := by
          refine List.ext_getElem? fun k => ?_
          by_cases hk : k < min np.val xs.length
          · have hkx : k < xs.length := by omega
            obtain ⟨q, -, hk2, -⟩ := hbfs k hkx
            have hk3 : p0.val[k]? = some (xs[k]'hkx).1 := by simpa using hk2 (by simp; omega)
            rw [hk3]
            simp [show k < np.val by omega, hkx]
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
        have hpq : pqs' = qs.take np.val :=
          forall₂_varOK_functional hp'.1 (by rw [hpe]; exact forall₂_take' np.val hqs)
        rw [hpq]
        exact hT.take np.val
      exact ⟨G2, w, xs, hq1.trans hq2, hc.imp id (·.mono hq2.wx hq2.ghost.locals), hts, by rw [hcnt]; simp, hlv,
        ⟨pqs', hp', hscP⟩, fun h => hkeep (.inl h), fun h => by simpa using hlen h (Nat.zero_le _), hpre,
        hgIF, fun g0 h0 => hmonoF g0 (by rw [hg1]; exact h0), fun k hk => by simpa using hbfs k hk, qs, hqs,
        former_pairwise hqs hp' (fun k hk => by simpa using hbfs k hk)
          (fun k k' hk hk' hnk hkk => hpw k k' hk hk' (by simpa using hnk) hkk)⟩

/-- What `check_type_formers` certifies for one type former `ty` of arity `n` whose sort is `ul`: the
type infers to a type whose weak head is a sort; its reduct's telescope walk binds `n` locals and ends
at a reduct whose weak head normal form is a sort node of level `ul`. -/
def FormerCert (W : World) (T : LocalTable) (Δ : Ctx) (en : nbe.Engine) (gs : Option inductive.Gadgets)
    (params : alloc.vec.Vec U32) (np : Nat) (ty : U32) (n : Nat) (ul : Lvl) : Prop :=
  ∃ τ u w xs tyF s l, Replays W T Δ (.infer .full CEnv.empty ty τ) ∧ Replays W T Δ (.whnf τ (.sort u)) ∧
    (w = ty ∨ WhnfCert W T Δ ty w) ∧ TeleSteps W T Δ (arenaCell en.t.scope.nodes) w xs tyF ∧ xs.length = n ∧
    (s = tyF ∨ WhnfCert W T Δ tyF s) ∧ arenaCell en.t.scope.nodes s.val = some (.«Sort» l) ∧
    LvlEval (arenaCell en.t.u.levels) l ul ∧
    (∀ k (hk : k < xs.length), BinderFact W T Δ en gs params np k (xs[k]'hk)) ∧
    ∃ qs, List.Forall₂ (VarOK en.t.scope.nodes en.locals) (xs.map (·.1)) qs ∧
      ∀ k k' (hk : k < qs.length) (hk' : k' < qs.length), k < k' → (qs[k]'hk).1.val < (qs[k']'hk').1.val

theorem FormerCert.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {en en' : nbe.Engine}
    {gs gs' : Option inductive.Gadgets} {params params' : alloc.vec.Vec U32} {np : Nat} {ty : U32} {n : Nat}
    {ul : Lvl} (h : FormerCert W T Δ en gs params np ty n ul) (hX : WorldExtends W W') (hg : LocalTable.Grows T T')
    (hn : ArenaExtends en.t.scope.nodes en'.t.scope.nodes) (hl : ArenaExtends en.t.u.levels en'.t.u.levels)
    (hloc : ∃ added, en'.locals.val = en.locals.val ++ added) (hp : params.val <+: params'.val)
    (hgs : ∀ g, gs = some g → gs' = some g) :
    FormerCert W' T' Δ en' gs' params' np ty n ul := by
  obtain ⟨τ, u, w, xs, tyF, s, l, h1, h2, h3, h4, h5, h6, h7, h8, h9, qs, hqs, hpw⟩ := h
  exact ⟨τ, u, w, xs, tyF, s, l, h1.mono hX hg, h2.mono hX hg, h3.imp id (·.mono hX hg), h4.mono hX hg hn, h5,
    h6.imp id (·.mono hX hg), hn _ _ h7, LvlEval.mono hl h8, fun k hk => (h9 k hk).mono hX hg hn hloc hp hgs,
    qs, hqs.imp fun _ _ hv => hv.grow hn hloc, hpw⟩

theorem enumerate_next_cases' {α : Type}
    {iter iter' : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter α)}
    {o : Option (Usize × α)}
    (h : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter α) iter = ok (o, iter')) :
    (iter.iter.slice.val.length ≤ iter.iter.i ∧ o = none) ∨
    (∃ hlt : iter.iter.i < iter.iter.slice.val.length,
      o = some (iter.count, iter.iter.slice.val[iter.iter.i]'hlt) ∧
      iter'.iter.slice = iter.iter.slice ∧
      iter'.iter.i = iter.iter.i + 1 ∧
      iter'.count.val = iter.count.val + 1) := by
  have hs := enumerate_slice_next_spec h
  by_cases hlt : iter.iter.i < iter.iter.slice.val.length
  · obtain ⟨x, hx, ho, hsl, hi, hc⟩ := hs.1 hlt
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hx
    subst hx
    exact .inr ⟨hlt, ho, hsl, hi, hc⟩
  · have hge : iter.iter.slice.val.length ≤ iter.iter.i := Nat.le_of_not_lt hlt
    exact .inl ⟨hge, hs.2 hge⟩

include hF in
/-- `inductive::check_type_formers` loop (`inductive.rs:1453-1490`): every remaining type former is
certified, all with the sort level of the first family. -/
theorem check_type_formers_loop_ok (np : Usize) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind)) (ck : check.Checker)
      (params : alloc.vec.Vec U32) (result : U32) (ils : alloc.vec.Vec U32)
      (out : (core.result.Result (U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)) ×
        check.Checker × alloc.vec.Vec U32),
      inductive.check_type_formers_loop iter ck np params result ils = ok out →
      ∀ (G : Ghost) (Δ : Ctx) (ul : Lvl), Inv (engineWorld ck.en) G Δ ck.en → OuterOK rows ck.en →
        ck.en.«meta».val = [] →
        (∀ ind ∈ iter.iter.slice.val.drop iter.iter.i, ind.d.ty.val < arenaLen ck.en.t.scope.nodes) →
        ∀ pqs, OpenedRun ck.en.t.scope.nodes ck.en.locals params.val pqs → TeleScoped (fun _ => False) pqs →
        (∀ ind ∈ iter.iter.slice.val.drop iter.iter.i, RawScoped ck.en.t.scope.nodes ind.d.ty (fun _ => False)) →
        (iter.count.val = 0 → params.val = []) → (0 < iter.count.val → params.val.length = np.val) →
        LvlEval (arenaCell ck.en.t.u.levels) result ul → GadgetsInv ck.en.t rows ck.gadgets →
        ∀ res ils', out.1 = .Ok (res, ils') →
          ∃ G' ul', QuotePost rows G Δ ck.en out.2.1.en G' ∧ (0 < iter.count.val → ul' = ul) ∧
            LvlEval (arenaCell out.2.1.en.t.u.levels) res ul' ∧
            (∀ ind ∈ iter.iter.slice.val.drop iter.iter.i,
              FormerCert (engineWorld out.2.1.en) G'.locals Δ out.2.1.en out.2.1.gadgets out.2.2 np.val
                ind.d.ty (np.val + ind.indices.val) ul') ∧
            (∃ pqs', OpenedRun out.2.1.en.t.scope.nodes out.2.1.en.locals out.2.2.val pqs' ∧
              TeleScoped (fun _ => False) pqs') ∧
            params.val <+: out.2.2.val ∧
            GadgetsInv out.2.1.en.t rows out.2.1.gadgets ∧ (∀ g, ck.gadgets = some g → out.2.1.gadgets = some g) ∧
            ((0 < iter.count.val ∨ iter.iter.slice.val.drop iter.iter.i ≠ []) → out.2.2.val.length = np.val) ∧
            ils'.val.length = ils.val.length + (iter.iter.slice.val.drop iter.iter.i).length := by
  partial_induct inductive.check_type_formers_loop
  intro loop ih iter ck params result ils out h0 G Δ ul hinv ho hmeta htys pqs hparams hTP hcls hp0 hpn hres hgI res ils'
    hout
  obtain ⟨⟨o, iter1⟩, hnext, hA⟩ := bind_eq_ok h0
  rcases enumerate_next_cases' hnext with ⟨hge, rfl⟩ | ⟨hlt, rfl, hsl, hi1, hc1⟩
  · cases Result.ok_injective hA
    simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hout
    obtain ⟨rfl, rfl⟩ := hout
    refine ⟨G, ul, QuotePost.refl hinv ho, fun _ => rfl, hres, fun ind hind => ?_, ⟨pqs, hparams, hTP⟩,
      List.prefix_refl _, hgI, fun _ h => h, fun h => ?_, by rw [List.drop_eq_nil_of_le hge]; rfl⟩
    · rw [List.drop_eq_nil_of_le hge] at hind
      cases hind
    · rcases h with h | h
      · exact hpn h
      · exact absurd (List.drop_eq_nil_of_le hge) h
  · have hrem : iter.iter.slice.val.drop iter.iter.i =
        iter.iter.slice.val[iter.iter.i] :: iter.iter.slice.val.drop (iter.iter.i + 1) :=
      List.drop_eq_getElem_cons hlt
    have hrem1 : iter1.iter.slice.val.drop iter1.iter.i = iter.iter.slice.val.drop (iter.iter.i + 1) := by
      rw [hsl, hi1]
    have hind : iter.iter.slice.val[iter.iter.i] ∈ iter.iter.slice.val.drop iter.iter.i := by
      rw [hrem]; exact List.mem_cons_self
    have htail : ∀ ind ∈ iter1.iter.slice.val.drop iter1.iter.i, ind ∈ iter.iter.slice.val.drop iter.iter.i := by
      intro ind hm; rw [hrem1] at hm; rw [hrem]; exact List.mem_cons_of_mem _ hm
    obtain ⟨⟨r, ck1⟩, hinf, hB⟩ := bind_eq_ok hA
    cases r with
    | Err _ =>
      cases Result.ok_injective hB
      cases hout
    | Ok _ =>
      obtain ⟨G1, hq1, hck1, τ, u, -, hre1, hre2⟩ := infer_sort_post hF hinv ho hinf
      have hg1 : ck1.gadgets = ck.gadgets := (congrArg check.Checker.gadgets hck1).trans rfl
      obtain ⟨⟨r1, ck2, params1⟩, htel, hC⟩ := bind_eq_ok hB
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hC
        cases hout
      | Ok val =>
        obtain ⟨cnt, tyF, il⟩ := val
        obtain ⟨G2, w, xs, hq2, hcw, hts, hcnt, -, ⟨pqs2, hp2, hsc2⟩, hkeep2, hlen2, hpre2, hgI2, hmono2, hbfs2, qsF, hqsF,
            hpwF⟩ :=
          former_tele_ok hF
          hq1.inv hq1.outer (by rw [hq1.meta]; exact hmeta) (hq1.lt ho (htys _ hind)) (hparams.grow hq1.xN hq1.locals)
          (fun hf => hp0 (by simp only [decide_eq_true_eq] at hf; rw [hf]; rfl))
          (by rw [hg1]; exact hgI.mono hq1.xN hq1.xL) htel
        obtain ⟨ils1, hpush, hD⟩ := bind_eq_ok hC
        have hils : ∀ (o : alloc.vec.Vec U32),
            o.val.length = ils1.val.length + (iter1.iter.slice.val.drop iter1.iter.i).length →
            o.val.length = ils.val.length + (iter.iter.slice.val.drop iter.iter.i).length := fun o ho' => by
          rw [ho', hrem1, Layered.Nbe.vec_push hpush, hrem]
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        split at hD
        · obtain ⟨_, _, hD'⟩ := bind_eq_ok hD
          cases Result.ok_injective hD'
          cases hout
        · rename_i hcge
          obtain ⟨i1, hsub, hE⟩ := bind_eq_ok hD
          split at hE
          · obtain ⟨_, _, hE'⟩ := bind_eq_ok hE
            cases Result.ok_injective hE'
            cases hout
          · rename_i hidx
            obtain ⟨⟨r2, ck3⟩, hens, hG⟩ := bind_eq_ok hE
            cases r2 with
            | Err _ =>
              cases Result.ok_injective hG
              cases hout
            | Ok l =>
              obtain ⟨n0, hc0, -⟩ := hts.last_cell
              obtain ⟨G3, s, hq3, hck3, hcs, hscert⟩ := ensure_sort_ok hF hq2.inv hq2.outer
                (arenaCell_some_lt hq2.outer.store.terms.nodesWF hc0) hens
              obtain ⟨ul1, hul1⟩ : ∃ ul1, LvlEval (arenaCell ck3.en.t.u.levels) l ul1 := by
                obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hq3.inv.world.levelDefined s l hcs)
                exact ⟨x, engineWorld_level.mp hx⟩
              have hq13 := (hq1.trans hq2).trans hq3
              have hg3 : ck3.gadgets = ck2.gadgets := (congrArg check.Checker.gadgets hck3).trans rfl
              have hgI3 : GadgetsInv ck3.en.t rows ck3.gadgets := by rw [hg3]; exact hgI2.mono hq3.xN hq3.xL
              have hmono3 : ∀ g, ck.gadgets = some g → ck3.gadgets = some g := fun g0 h0 =>
                hg3.trans (hmono2 g0 (hg1.trans h0))
              have hge : np.val ≤ cnt.val := Nat.le_of_not_lt hcge
              have hlen : xs.length = np.val + (iter.iter.slice.val[iter.iter.i]).indices.val := by
                have hi1v := usize_sub_val hsub hge
                simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hidx
                rw [hidx] at hi1v
                omega
              have hcert3 : FormerCert (engineWorld ck3.en) G3.locals Δ ck3.en ck3.gadgets params1 np.val
                  (iter.iter.slice.val[iter.iter.i]).d.ty (np.val + (iter.iter.slice.val[iter.iter.i]).indices.val) ul1 :=
                ⟨τ, u, w, xs, tyF, s, l, hre1.mono (hq2.trans hq3).wx (hq2.trans hq3).ghost.locals,
                  hre2.mono (hq2.trans hq3).wx (hq2.trans hq3).ghost.locals,
                  hcw.imp id (·.mono hq3.wx hq3.ghost.locals), hts.mono hq3.wx hq3.ghost.locals hq3.xN, hlen,
                  hscert, hcs, hul1, fun k hk => (hbfs2 k hk).mono hq3.wx hq3.ghost.locals hq3.xN hq3.locals
                    (List.prefix_refl _) (fun g0 h0 => hg3.trans h0), qsF, hqsF.imp fun _ _ hv => hv.grow hq3.xN hq3.locals, hpwF⟩
              have hcount1 : 0 < iter1.count.val := by rw [hc1]; omega
              have hlenP : params1.val.length = np.val := by
                by_cases h0 : iter.count.val = 0
                · have hf : decide (iter.count = 0#usize) = true := by
                    simp only [decide_eq_true_eq]; exact UScalar.eq_of_val_eq (by simp [h0])
                  rw [hlen2 hf, hp0 h0]
                  simp only [List.length_nil, Nat.zero_add]
                  omega
                · have hf : decide (iter.count = 0#usize) = false := by
                    simp only [decide_eq_false_iff_not]
                    intro h; apply h0; rw [h]; rfl
                  rw [hkeep2 hf]
                  exact hpn (by omega)
              have hTP2 : TeleScoped (fun _ => False) pqs2 := by
                by_cases h0 : iter.count.val = 0
                · have hf : decide (iter.count = 0#usize) = true := by
                    simp only [decide_eq_true_eq]; exact UScalar.eq_of_val_eq (by simp [h0])
                  exact hsc2 hf ((hcls _ hind).mono hq1.xN fun _ h => h)
                · have hf : decide (iter.count = 0#usize) = false := by
                    simp only [decide_eq_false_iff_not]
                    intro h; apply h0; rw [h]; rfl
                  have hpq : pqs2 = pqs := by
                    rw [hkeep2 hf] at hp2
                    exact forall₂_varOK_functional hp2.1 (hparams.grow (hq1.xN.trans hq2.xN) (hq1.trans hq2).locals).1
                  rw [hpq]
                  exact hTP
              split at hG
              · rename_i h0c
                obtain ⟨G4, ul', hq4, hul', hres', hall, hpF, hpreF, hgIF, hmonoF, hlenF, hilsF⟩ :=
                  ih iter1 ck3 params1 l ils1 out hG G3 Δ ul1 hq3.inv hq3.outer (by rw [hq13.meta]; exact hmeta)
                    (fun ind hm => hq13.lt ho (htys ind (htail ind hm))) pqs2 (hp2.grow hq3.xN hq3.locals) hTP2
                    (fun ind hm => (hcls ind (htail ind hm)).mono hq13.xN fun _ h => h)
                    (fun h => absurd h (by omega)) (fun _ => hlenP) hul1 hgI3 res ils' hout
                have hu := hul' hcount1
                subst hu
                refine ⟨G4, ul', hq13.trans hq4, fun hc => ?_, hres', fun ind hm => ?_, hpF, hpre2.trans hpreF,
                  hgIF, fun g0 h0 => hmonoF g0 (hmono3 g0 h0), fun _ => hlenF (.inl hcount1), hils _ hilsF⟩
                · rw [h0c] at hc; simp at hc
                · rw [hrem] at hm
                  rcases List.mem_cons.mp hm with rfl | hm
                  · exact hcert3.mono hq4.wx hq4.ghost.locals hq4.xN hq4.xL hq4.locals hpreF hmonoF
                  · exact hall ind (by rw [hrem1]; exact hm)
              · obtain ⟨b, hle, hH⟩ := bind_eq_ok hG
                cases b with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hH
                  obtain ⟨_, _, hH'⟩ := bind_eq_ok hH
                  cases Result.ok_injective hH'
                  cases hout
                | true =>
                  simp only [↓reduceIte] at hH
                  have hresM := hq13.lvl hres
                  have hu1 : ul1 = ul := by
                    unfold universe.Terms.level_eq term.Universes.level_eq at hle
                    exact verified_universe_equivalent_sound_lvlEval hq3.outer.levels.mem hul1 hresM hle
                  subst hu1
                  obtain ⟨G4, ul', hq4, hul', hres', hall, hpF, hpreF, hgIF, hmonoF, hlenF, hilsF⟩ :=
                    ih iter1 ck3 params1 result ils1 out hH G3 Δ ul1 hq3.inv hq3.outer (by rw [hq13.meta]; exact hmeta)
                      (fun ind hm => hq13.lt ho (htys ind (htail ind hm))) pqs2 (hp2.grow hq3.xN hq3.locals) hTP2
                      (fun ind hm => (hcls ind (htail ind hm)).mono hq13.xN fun _ h => h)
                      (fun h => absurd h (by omega)) (fun _ => hlenP) hresM hgI3 res ils' hout
                  have hu := hul' hcount1
                  subst hu
                  refine ⟨G4, ul', hq13.trans hq4, fun _ => rfl, hres', fun ind hm => ?_, hpF, hpre2.trans hpreF,
                    hgIF, fun g0 h0 => hmonoF g0 (hmono3 g0 h0), fun _ => hlenF (.inl hcount1), hils _ hilsF⟩
                  rw [hrem] at hm
                  rcases List.mem_cons.mp hm with rfl | hm
                  · exact hcert3.mono hq4.wx hq4.ghost.locals hq4.xN hq4.xL hq4.locals hpreF hmonoF
                  · exact hall ind (by rw [hrem1]; exact hm)


include hF in
/-- `inductive::check_type_formers` (`inductive.rs:1453-1490`): every type former of the block is
certified, all with the sort level the result denotes. -/
theorem check_type_formers_ok {G : Ghost} {Δ : Ctx} {ck : check.Checker} {inds : Slice inductive.Ind}
    {np : Usize} {params : alloc.vec.Vec U32}
    {out : (core.result.Result (U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)) ×
      check.Checker × alloc.vec.Vec U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) (hmeta : ck.en.«meta».val = [])
    (htys : ∀ ind ∈ inds.val, ind.d.ty.val < arenaLen ck.en.t.scope.nodes)
    (hcls : ∀ ind ∈ inds.val, RawScoped ck.en.t.scope.nodes ind.d.ty (fun _ => False))
    (hparams : params.val = []) (hgI : GadgetsInv ck.en.t rows ck.gadgets)
    (h : inductive.check_type_formers ck inds np params = ok out) :
    ∀ res ils, out.1 = .Ok (res, ils) →
      ∃ G' ul, QuotePost rows G Δ ck.en out.2.1.en G' ∧ LvlEval (arenaCell out.2.1.en.t.u.levels) res ul ∧
        (∀ ind ∈ inds.val,
          FormerCert (engineWorld out.2.1.en) G'.locals Δ out.2.1.en out.2.1.gadgets out.2.2 np.val
            ind.d.ty (np.val + ind.indices.val) ul) ∧
        (∃ pqs, OpenedRun out.2.1.en.t.scope.nodes out.2.1.en.locals out.2.2.val pqs ∧
          TeleScoped (fun _ => False) pqs) ∧
        GadgetsInv out.2.1.en.t rows out.2.1.gadgets ∧ (∀ g, ck.gadgets = some g → out.2.1.gadgets = some g) ∧
        (inds.val ≠ [] → out.2.2.val.length = np.val) ∧ ils.val.length = inds.val.length := by
  intro res ils hout
  unfold inductive.check_type_formers at h
  obtain ⟨it, hit, hA⟩ := bind_eq_ok h
  obtain ⟨it2, hit2, hB⟩ := bind_eq_ok hA
  simp only [core.slice.Slice.iter] at hit
  cases Result.ok_injective hit
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] at hit2
  cases Result.ok_injective hit2
  obtain ⟨G', ul', hq, -, hres, hall, hpF, -, hgIF, hmonoF, hlenF, hilsF⟩ :=
    check_type_formers_loop_ok hF np _ ck params 0#u32 _ out hB
    G Δ Lvl.zero hinv ho hmeta (fun ind hm => htys ind (by simpa using hm)) [] (by rw [hparams]; exact ⟨.nil, .nil⟩)
    trivial (fun ind hm => hcls ind (by simpa using hm)) (fun _ => hparams) (fun h => by simp at h) (.zero ho.levels.zeroAt0) hgI res ils hout
  exact ⟨G', ul', hq, hres, fun ind hm => hall ind (by simpa using hm), hpF, hgIF, hmonoF,
    fun hne => hlenF (.inr (by simpa using hne)), by simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using hilsF⟩

#print axioms check_type_formers_ok

#print axioms ensure_sort_ok

end Layered.Check
