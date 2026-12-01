import Layered.Check.QuoteInv
import Layered.Check.Positive

/-!
# Type Formers of an Inductive Block (`inductive.rs`: `check_type_formers`)

`Checker::ensure_sort` reduces a type to weak head normal form and reads a sort off it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl} (hF : NativeAuthorizedFrame)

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
    rfl, rfl, rfl, ⟨_, hlv⟩, rfl, hX⟩, hmeta⟩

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
    ⟨[], by simp⟩, rfl, hX⟩, hr⟩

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

theorem TeleSteps.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx}
    {a b : verified_arena.Arena expr_ast.Node} {e ef : U32} {xs : List (U32 × U32)}
    (h : TeleSteps W T Δ (arenaCell a) e xs ef) (hX : WorldExtends W W') (hg : LocalTable.Grows T T')
    (hn : ArenaExtends a b) : TeleSteps W' T' Δ (arenaCell b) e xs ef := by
  induction h with
  | stop hc hnp => exact .stop (hn _ _ hc) hnp
  | pi hc hb hx he2 hw _ ih =>
    exact .pi (hn _ _ hc) (hb.mono hn) (hx.mono hn) (he2.mono hn) (hw.imp id (·.mono hX hg)) ih

#print axioms ensure_sort_ok

end Layered.Check
