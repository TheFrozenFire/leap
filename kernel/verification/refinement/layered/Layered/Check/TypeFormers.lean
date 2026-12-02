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
        (∀ p ∈ params.val, p.val < arenaLen ck.en.t.scope.nodes) →
        (∀ m, il = some m → ∃ u, LvlEval (arenaCell ck.en.t.u.levels) m u) →
        match out with
        | .inl (cnt, tyF, ilF, ckF, _) => ∃ G' xs, QuotePost rows G Δ ck.en ckF.en G' ∧
            TeleSteps (engineWorld ckF.en) G'.locals Δ (arenaCell ckF.en.t.scope.nodes) ty1 xs tyF ∧
            cnt.val = count.val + xs.length ∧ ∃ u, LvlEval (arenaCell ckF.en.t.u.levels) ilF u
        | .inr q => ∃ e, q.1 = .Err e := by
  partial_induct inductive.type_former_telescope_loop
  intro loop ih ck ty np first params ty1 count il out h0 G Δ hinv ho hmeta hty1 hparams hil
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
          x.val < arenaLen ck1.en.t.scope.nodes ∧ (∀ p ∈ params1.val, p.val < arenaLen ck1.en.t.scope.nodes) ∧
          (∀ m, il1 = some m → ∃ u, LvlEval (arenaCell ck1.en.t.u.levels) m u) := by
      intro ck1 params1 il1 b1 x hs1eq
      rw [hs1eq] at hs1
      split at hs1
      · obtain ⟨s2, hs2, hE⟩ := bind_eq_ok hs1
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
          · obtain ⟨⟨a1, ckg⟩, hun, hF1⟩ := bind_eq_ok hs2
            obtain ⟨⟨r, ck2⟩, hcl, hF2⟩ := bind_eq_ok hF1
            obtain ⟨g, rfl, -⟩ := unannotated_ok ho.store.terms.nodesWF hun
            cases r with
            | Err _ =>
              cases Result.ok_injective hF2
            | Ok val =>
              obtain ⟨params', hpush, hF3⟩ := bind_eq_ok hF2
              obtain ⟨rfl, rfl, rfl⟩ : ck2 = ckA ∧ params' = paramsA ∧ val = xA := by
                have := Result.ok_injective hF3
                simp only [Sum.inl.injEq, Prod.mk.injEq] at this
                exact this
              obtain ⟨xi, -, hloc2, -, -, -, hcellv, -, -, -, -, G1, hq, -⟩ :=
                checked_local_ok hF (ck := { ck with gadgets := some g }) hinv ho hmeta hcl
              have hpv := Layered.Nbe.vec_push hpush
              refine ⟨G1, hq, by rw [hloc2]; simp, rfl, arenaCell_some_lt hq.outer.store.terms.nodesWF hcellv,
                fun p hp => ?_, fun m hm => ?_⟩
              · rw [hpv] at hp
                rcases List.mem_append.mp hp with hp | hp
                · exact hq.lt ho (hparams p hp)
                · simp at hp
                  subst hp
                  exact arenaCell_some_lt hq.outer.store.terms.nodesWF hcellv
              · obtain ⟨u, hu⟩ := hil m hm
                exact ⟨u, hq.lvl hu⟩
          · obtain ⟨p, hp, hF1⟩ := bind_eq_ok hs2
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
              obtain ⟨li, lo, -, hli⟩ := annotation_ok ho.store.terms.nodesWF hpt
              have hpmem : p ∈ params.val := List.mem_of_getElem? (vec_index hp)
              cases s3 with
              | inr p1 =>
                cases Result.ok_injective hs4
              | inl ckB =>
                have hq0 : ∃ G0, QuotePost rows G Δ ck.en ckB.en G0 := by
                  split at hs3
                  · obtain ⟨⟨r, ckI⟩, hinf, hs3'⟩ := bind_eq_ok hs3
                    cases r with
                    | Err _ => cases Result.ok_injective hs3'
                    | Ok _ =>
                      cases Result.ok_injective hs3'
                      obtain ⟨G0, hq0, -, -⟩ := infer_sort_post hF hinv ho hinf
                      exact ⟨G0, hq0⟩
                  · cases Result.ok_injective hs3
                    exact ⟨G, QuotePost.refl hinv ho⟩
                obtain ⟨G0, hq0⟩ := hq0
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
                    obtain ⟨G3, -, -, hp3, -, -⟩ :=
                      checker_defeq_true (engineWorld ckB.en) hq0.outer.pinD2 hq0.inv hdq
                    have hq3 := hq0.trans (QuotePost.of_engine hq0.outer hp3)
                    refine ⟨G3, hq3, ?_, rfl, hq3.lt ho (hparams p hpmem), fun q hq => hq3.lt ho (hparams q hq),
                      fun m hm => ?_⟩
                    · obtain ⟨added, hadd⟩ := hq3.locals
                      rw [hadd]
                      intro hnil
                      have := List.append_eq_nil_iff.mp hnil
                      rw [this.1] at hli
                      simp at hli
                    · obtain ⟨u, hu⟩ := hil m hm
                      exact ⟨u, hq3.lvl hu⟩
      · obtain ⟨⟨r, ckI⟩, hinf, hE⟩ := bind_eq_ok hs1
        cases r with
        | Err _ =>
          cases Result.ok_injective hE
        | Ok l =>
          obtain ⟨G1, hqI, -, τ, u, hlv, -, -⟩ := infer_sort_post hF hinv ho hinf
          obtain ⟨⟨ckM, i1⟩, hmx, hE1⟩ := bind_eq_ok hE
          obtain ⟨⟨a1, ckU⟩, hun, hE2⟩ := bind_eq_ok hE1
          obtain ⟨⟨xv, ckL⟩, hloc, hE3⟩ := bind_eq_ok hE2
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : ckL = ck1 ∧ params = params1 ∧ some i1 = il1 ∧ b = b1 ∧ xv = x := by
            have := Result.ok_injective hE3
            simp only [Sum.inl.injEq, Prod.mk.injEq] at this
            exact this
          have hqM : ∃ uM, QuotePost rows G Δ ck.en ckM.en G1 ∧ LvlEval (arenaCell ckM.en.t.u.levels) i1 uM := by
            cases il with
            | none =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmx)
              exact ⟨u, hqI, hlv⟩
            | some m =>
              obtain ⟨⟨val1, t⟩, hmax, hmx'⟩ := bind_eq_ok hmx
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmx')
              obtain ⟨um, hum⟩ := hil m rfl
              obtain ⟨ht, hw, hx, hev⟩ := terms_max_ok hqI.outer.levels (hqI.lvl hum) hlv hmax
              have hsc : t.scope = ckI.en.t.scope := by rw [ht]
              have hinst : InstOK t := by rw [ht]; exact hqI.outer.inst.level_grow hx
              obtain ⟨hinvM, hoM, hXM⟩ := hqI.inv.levels_step hF hqI.outer hsc hw hx hinst
              exact ⟨_, hqI.trans (QuotePost.of_terms hinvM hoM (by rw [hsc]; exact ArenaExtends.refl _) hx hXM), hev⟩
          obtain ⟨uM, hqM, hevM⟩ := hqM
          obtain ⟨g, rfl, -⟩ := unannotated_ok hqM.outer.store.terms.nodesWF hun
          obtain ⟨xi, -, hlocL, hcellL, -, hqL, -⟩ := checker_local_post hF (ck := { ckM with gadgets := some g })
            hqM.inv hqM.outer (by rw [hqM.meta]; exact hmeta) hloc
          have hq := hqM.trans hqL
          refine ⟨G1, hq, by rw [hlocL]; simp, rfl, arenaCell_some_lt hq.outer.store.terms.nodesWF hcellL,
            fun p hp => hq.lt ho (hparams p hp), fun m hm => ?_⟩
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
      obtain ⟨G1, hq1, hloc1, rfl, hx1, hp1, hil1⟩ := hdom _ _ _ _ _ rfl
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
        obtain ⟨G2, hq3, -, hlt2, hcert⟩ := checker_whnf_ok hF hq2.inv hq2.outer hty2 hwh
        have hq13 := (hq1.trans hq2).trans hq3
        have hrec := ih ck2 ty np first params1 val count1 il1 out hJ G2 Δ hq3.inv hq3.outer
          (by rw [hq13.meta]; exact hmeta) hlt2 (fun p hp => (hq2.trans hq3).lt hq1.outer (hp1 p hp))
          (fun m hm => by obtain ⟨u, hu⟩ := hil1 m hm; exact ⟨u, (hq2.trans hq3).lvl hu⟩)
        cases out with
        | inr _ => exact hrec
        | inl q =>
          obtain ⟨cnt, tyF, ilF, ckF, pF⟩ := q
          obtain ⟨G3, xs, hq4, hts, hcnt, hlv⟩ := hrec
          have hall := hq13.trans hq4
          refine ⟨G3, (x, a) :: xs, hall, ?_, ?_, hlv⟩
          · exact .pi (hall.xN _ _ hcell) (hrb.mono hall.xN) (hrx.mono ((hq2.trans hq3).trans hq4).xN)
              (hr2.mono (hq3.trans hq4).xN) (hcert.imp id (·.mono hq4.wx hq4.ghost.locals)) hts
          · rw [hcnt, usize_add_val hc1]
            simp
            omega
  | _ =>
    all_goals
      obtain ⟨i1, hi1, hD⟩ := bind_eq_ok hC
      cases Result.ok_injective hD
      refine ⟨G, [], QuotePost.refl hinv ho, .stop hcell (fun _ _ hc => by cases hc), by simp, ?_⟩
      cases il with
      | none =>
        simp only [lift, core.option.Option.unwrap_or] at hi1
        cases Result.ok_injective hi1
        exact ⟨_, .zero ho.levels.zeroAt0⟩
      | some _ =>
        simp only [lift, core.option.Option.unwrap_or] at hi1
        cases Result.ok_injective hi1
        exact hil _ rfl

include hF in
/-- `inductive::type_former_telescope` (`inductive.rs:1407-1451`): the type former reduces to a
reduct whose telescope walk ends at a non-Π reduct after `cnt` peels. -/
theorem former_tele_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {ty : U32} {np : Usize} {first : Bool}
    {params params' : alloc.vec.Vec U32} {cnt : Usize} {tyF il : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) (hmeta : ck.en.«meta».val = [])
    (hty : ty.val < arenaLen ck.en.t.scope.nodes) (hparams : ∀ p ∈ params.val, p.val < arenaLen ck.en.t.scope.nodes)
    (h : inductive.type_former_telescope ck ty np first params = ok (.Ok (cnt, tyF, il), ck', params')) :
    ∃ G' w xs, QuotePost rows G Δ ck.en ck'.en G' ∧
      (w = ty ∨ WhnfCert (engineWorld ck'.en) G'.locals Δ ty w) ∧
      TeleSteps (engineWorld ck'.en) G'.locals Δ (arenaCell ck'.en.t.scope.nodes) w xs tyF ∧
      cnt.val = xs.length ∧ ∃ u, LvlEval (arenaCell ck'.en.t.u.levels) il u := by
  unfold inductive.type_former_telescope at h
  obtain ⟨⟨r0, ck1⟩, hw, hA⟩ := bind_eq_ok h
  cases r0 with
  | Err _ =>
    have := (Prod.mk.inj (Result.ok_injective hA)).1
    cases this
  | Ok w =>
    obtain ⟨G1, hq1, -, hlt, hc⟩ := checker_whnf_ok hF hinv ho hty hw
    obtain ⟨s, hs, hB⟩ := bind_eq_ok hA
    have hrec := former_tele_loop_ok hF ck1 ty np first params w 0#usize none s hs G1 Δ hq1.inv hq1.outer
      (by rw [hq1.meta]; exact hmeta) hlt (fun p hp => hq1.lt ho (hparams p hp)) (fun _ hm => by cases hm)
    cases s with
    | inr p =>
      cases Result.ok_injective hB
      obtain ⟨_, he⟩ := hrec
      cases he
    | inl t =>
      obtain ⟨c0, t1, i0, c, p0⟩ := t
      simp only at hB
      obtain ⟨G2, xs, hq2, hts, hcnt, hlv⟩ := hrec
      have hB' := Result.ok_injective hB
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hB'
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩ := hB'
      exact ⟨G2, w, xs, hq1.trans hq2, hc.imp id (·.mono hq2.wx hq2.ghost.locals), hts, by rw [hcnt]; simp, hlv⟩

#print axioms ensure_sort_ok

end Layered.Check
