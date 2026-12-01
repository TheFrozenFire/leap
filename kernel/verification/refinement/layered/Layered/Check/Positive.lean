import Layered.Check.Unannotate
import Layered.Check.Independent
import Layered.Check.IndApp
import Layered.Check.Local
import Layered.Check.QuotientSteps

/-!
# Positivity of a Field (`inductive::positive`)

`positive` walks a constructor field's type: while the residual mentions the block's families it
contracts the head by source β, ζ or δ, and peels a Π whose domain avoids the block and is
independent of the earlier fields, binding the domain (gadget annotations stripped) to a fresh
checker local. It accepts a residual that avoids the block, or an application of a block member
whose indices avoid it. `PosSteps` records that walk on decoded terms.

The checker local of each peel is typed by `Engine::infer_term`; `InferTermFrame` is the property
of the engine that its inference leaves the checker's terms, locals, environment and known
constants unchanged.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `Engine::infer_term` leaves the terms, checker locals, environment, context and known constants
of the engine unchanged. -/
def InferTermFrame : Prop :=
  ∀ (en en' : nbe.Engine) (c : Bool) (e : U32) (r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)),
    nbe.Engine.infer_term en c e = ok (r, en') →
    en'.t = en.t ∧ en'.locals = en.locals ∧ en'.local_binders = en.local_binders ∧ en'.env = en.env ∧
      en'.context = en.context ∧ en'.known = en.known

theorem ExposeStep.mono {a b : verified_arena.Arena expr_ast.Node} {la lb : verified_arena.Arena level_ast.Univ}
    {rows : U32 → Option env.Decl} {raw raw' : RawTerm}
    (hn : ArenaExtends a b) (hl : ArenaExtends la lb)
    (h : ExposeStep (arenaCell a) (arenaCell la) rows raw raw') :
    ExposeStep (arenaCell b) (arenaCell lb) rows raw raw' := by
  rcases h with h | h | ⟨n, us, d, value, hints, vals, V, V', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ⟨n, us, d, value, hints, vals, V, V', h1, h2, h3, h4, h5,
      h6.imp (fun _ _ hv => hv.mono hl), h7, ?_, h9.mono (fun _ _ hs => hs.mono hl), h10⟩)
    exact h8.mono hn

/-- How `positive` walks a field type from `raw` to the residual `raw'`, binding the checker locals
`xs` in order: head contractions, and Π peels whose domains avoid the block, are independent of the
earlier fields, and bind the next local. -/
inductive PosSteps (nodes : Nat → Option expr_ast.Node) (levels : Nat → Option level_ast.Univ)
    (rows : U32 → Option env.Decl) (Avoid Indep : RawTerm → Prop) :
    RawTerm → List U32 → RawTerm → Prop
  | refl {r : RawTerm} : PosSteps nodes levels rows Avoid Indep r [] r
  | expose {r r1 r' : RawTerm} {xs : List U32} : ExposeStep nodes levels rows r r1 →
      PosSteps nodes levels rows Avoid Indep r1 xs r' → PosSteps nodes levels rows Avoid Indep r xs r'
  | peel {A B r' : RawTerm} {x : U32} {xs : List U32} : Avoid A → Indep A →
      PosSteps nodes levels rows Avoid Indep (B.substOne (.free x) 0) xs r' →
      PosSteps nodes levels rows Avoid Indep (.pi A B) (x :: xs) r'

/-- `Checker::checked_local` (`check.rs:240-243`) under `InferTermFrame`: a successful call
appends the local `(ty, none)` and returns a fresh `Free` node for it. -/
theorem checked_local_ok (hframe : InferTermFrame) {ck ck' : check.Checker} {ty r : U32}
    {binder : Option U32} (hok : StoreOK ck.en.t.u.levels ck.en.t.scope)
    (h : check.Checker.checked_local ck ty binder = ok (.Ok r, ck')) :
    ∃ x : U32, x.val = ck.en.locals.val.length ∧ ck'.en.locals.val = ck.en.locals.val ++ [(ty, none)] ∧
      StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ ArenaExtends ck.en.t.scope.nodes ck'.en.t.scope.nodes ∧
      ScopeOnly ck.en.t ck'.en.t ∧ arenaCell ck'.en.t.scope.nodes r.val = some (.Free x) ∧
      ck'.en.env = ck.en.env ∧ ck'.en.context = ck.en.context ∧ ck'.en.known = ck.en.known ∧
      ck'.gadgets = ck.gadgets := by
  unfold check.Checker.checked_local at h
  obtain ⟨⟨rr, en1⟩, hi, h⟩ := bind_eq_ok h
  obtain ⟨ht, hl, _, henv, hctx, hkn⟩ := hframe _ _ _ _ _ hi
  cases rr with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
    obtain ⟨⟨i, self1⟩, hloc, h⟩ := bind_eq_ok h
    obtain ⟨hri, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases hri
    have hok1 : StoreOK ({ ck with en := en1 } : check.Checker).en.t.u.levels
        ({ ck with en := en1 } : check.Checker).en.t.scope := by
      change StoreOK en1.t.u.levels en1.t.scope; rw [ht]; exact hok
    have hsc := checker_local_scope hloc
    obtain ⟨x, t', lv, lb, rfl, hx, hlv, hst, hxt, hu, hcell⟩ := checker_local_ok hok1 hloc
    refine ⟨x, ?_, ?_, hst, ?_, ?_, hcell, henv, hctx, hkn, rfl⟩
    · rw [← hl]; exact hx
    · change lv.val = _; rw [hlv]; change en1.locals.val ++ _ = _; rw [hl]
    · change ArenaExtends ck.en.t.scope.nodes t'.scope.nodes; rw [← ht]; exact hxt
    · change ScopeOnly ck.en.t t'; rw [← ht]; exact hsc

/-- What an accepting `positive` certifies about the walk from `raw`, read in the final checker
`ck'`: a clean residual for `none`, and for `some (e', xs')` a residual `e'` that applies a block
member to the parameters and to indices avoiding the block. -/
def PosOutcome (ck' : check.Checker) (rows : U32 → Option env.Decl) (Avoid Indep : RawTerm → Prop)
    (inds : Slice inductive.Ind) (params levels : Slice U32) (raw : RawTerm)
    (o : Option (U32 × alloc.vec.Vec U32)) : Prop :=
  ∃ raw' vs, PosSteps (arenaCell ck'.en.t.scope.nodes) (arenaCell ck'.en.t.u.levels) rows Avoid Indep raw vs raw' ∧
    (o = none → Avoid raw' ∧ Indep raw') ∧
    (∀ e' xs', o = some (e', xs') → RawTermDenotes (arenaCell ck'.en.t.scope.nodes) e' raw' ∧ Indep raw' ∧
      ∃ (i : Nat) (ind : inductive.Ind), inds.val[i]? = some ind ∧
        (RawTerm.spine raw').1 = .const ind.d.name levels.val ∧
        (RawTerm.spine raw').2.length = params.val.length + ind.indices.val ∧
        List.Forall₂ (RawTermDenotes (arenaCell ck'.en.t.scope.nodes)) params.val
          ((RawTerm.spine raw').2.take params.val.length) ∧
        ∀ r ∈ (RawTerm.spine raw').2.drop params.val.length, Avoid r)

/-- The checker state `positive` keeps: the term store invariants, the environment, and arenas that
only grow. -/
def PosState (c ck' : check.Checker) (rows : U32 → Option env.Decl) : Prop :=
  StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
    EnvOK ck'.en.t ck'.en.env ck'.en.context rows ∧
    ArenaExtends c.en.t.scope.nodes ck'.en.t.scope.nodes ∧ ArenaExtends c.en.t.u.levels ck'.en.t.u.levels ∧
    ck'.en.env = c.en.env ∧ ck'.en.context = c.en.context

macro "pos_err" hs:ident h:ident hro:ident : tactic => `(tactic| (
  unwind $hs:ident
  all_goals (
    cases Result.ok_injective $hs:ident
    simp only at $h:ident
    have hbad := (Prod.mk.inj (Result.ok_injective $h:ident)).1
    first | cases hbad.trans $hro:ident | cases hbad)))

/-- `inductive::positive` loop (`inductive.rs:253-288`). -/
theorem positive_loop_ok (hframe : InferTermFrame) (rows : U32 → Option env.Decl)
    (ev : env.Environment) (cx : synthetic.Context) (nodes0 : verified_arena.Arena expr_ast.Node)
    (inds : Slice inductive.Ind) (params levels earlier : Slice U32) (argument : U32 × Usize)
    (names : alloc.vec.Vec U32) (hnames : names.val = inds.val.map (·.d.name)) :
    ∀ (c : check.Checker) (e : U32) (xs : alloc.vec.Vec U32)
      (r : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic))
      (ck' : check.Checker),
      inductive.positive_loop inds params levels earlier c e xs argument names = ok (r, ck') →
      ∀ o, r = .Ok o → c.en.env = ev → c.en.context = cx →
      StoreOK c.en.t.u.levels c.en.t.scope → LevelArenaWF c.en.t.u.levels → InstOK c.en.t →
      EnvOK c.en.t ev cx rows → ArenaExtends nodes0 c.en.t.scope.nodes →
      ∀ raw, RawTermDenotes (arenaCell c.en.t.scope.nodes) e raw →
        PosState c ck' rows ∧
        PosOutcome ck' rows
          (fun a => ¬ Occ (alloc.vec.Vec.deref names).val
            (inductive.literal_has_occ ev cx (Array.to_slice term.NAT_LITERAL_NAMES)
              (alloc.vec.Vec.deref names) = ok true)
            (inductive.literal_has_occ ev cx (Array.to_slice term.STRING_LITERAL_NAMES)
              (alloc.vec.Vec.deref names) = ok true) a)
          (fun a => ∀ x ∈ earlier.val, ∀ i, arenaCell nodes0 x.val = some (.Free i) → ¬ FreeIn i a)
          inds params levels raw o := by
  partial_induct inductive.positive_loop
  intro loop ih c e xs r ck' h o hro hev hcx hok hlw hinst hE hx0 raw hr
  dsimp only at h
  obtain ⟨occurs, hocc, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases s1 with
  | inr p =>
    simp only at h
    cases Result.ok_injective h
    cases occurs with
    | true =>
      simp only [↓reduceIte] at hs1
      cases Result.ok_injective hs1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1
      obtain ⟨ri, hri, hs1⟩ := bind_eq_ok hs1
      obtain ⟨bb, hbb, hs1⟩ := bind_eq_ok hs1
      cases bb with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs1
        cases Result.ok_injective hs1
      | true =>
        simp only [↓reduceIte] at hs1
        cases Result.ok_injective hs1
        cases hro
        cases ri with
        | Err _ => simp [core.result.Result.is_ok] at hbb
        | Ok u =>
          have havoid := has_occ_false hok.terms.nodesWF hr hocc
          rw [hev, hcx] at havoid
          have hind := independent_sound hok.terms hr hri
          refine ⟨⟨hok, hlw, hinst, by rw [hev, hcx]; exact hE, ArenaExtends.refl _, ArenaExtends.refl _, rfl, rfl⟩,
            raw, [], .refl, fun _ => ⟨havoid, fun x hx i hi => hind x hx i (hx0 _ _ hi)⟩,
            fun _ _ hs => by cases hs⟩
  | inl _ =>
    simp only at h
    obtain ⟨⟨o1, ck1⟩, hexp, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hck1, hx1, hl1, hok1, hlw1, hinst1, hexpo⟩ :=
      expose_head_ok (ctx := cx) (rows := rows) hok hlw hinst (by rw [hev]; exact hE) hr hexp
    have henv1 : ck1.en.env = c.en.env := by rw [hck1]
    have hctx1 : ck1.en.context = c.en.context := by rw [hck1]
    have hE1 : EnvOK ck1.en.t ev cx rows := hE.grow hx1 hlw.mem hlw1.mem hl1
    have hr1 : RawTermDenotes (arenaCell ck1.en.t.scope.nodes) e raw := hr.mono hx1
    have hx01 : ArenaExtends nodes0 ck1.en.t.scope.nodes := hx0.trans hx1
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    cases o1 with
    | some contractum =>
      obtain ⟨raw1, hraw1, hstep⟩ := hexpo contractum rfl
      obtain ⟨⟨rb, bud⟩, hbeat, hs2⟩ := bind_eq_ok hs2
      simp only [Aeneas.Std.uncurry_apply_pair] at hs2
      cases rb with
      | Err _ =>
        cases Result.ok_injective hs2
        simp only at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        cases hro
      | Ok _ =>
        cases Result.ok_injective hs2
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        obtain ⟨⟨hsok, hslw, hsinst, hsE, hsx, hsl, hsenv, hsctx⟩, raw', vs, hsteps, hnone, hsome⟩ :=
          ih _ _ _ _ _ h o hro (henv1.trans hev) (hctx1.trans hcx) hok1 hlw1 hinst1 hE1 hx01 raw1 hraw1
        exact ⟨⟨hsok, hslw, hsinst, hsE, hx1.trans hsx, hl1.trans hsl, hsenv.trans henv1, hsctx.trans hctx1⟩,
          raw', vs, .expose (hstep.mono hsx hsl) hsteps, hnone, hsome⟩
    | none =>
      simp only at hs2
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs2
      simp only [lift, bind_ok] at hs2
      obtain ⟨n, hn, hs2⟩ := bind_eq_ok hs2
      have hcell := arena_index_cell hok1.terms.nodesWF hn
      rw [cast_usize_val] at hcell
      have hraw := raw_inv hcell hr1
      split at hs2
      · -- `Π a b`: peel a clean domain
        rename_i a b
        simp only [RawOfNode] at hraw
        obtain ⟨ra, rb, rfl, hra, hrb⟩ := hraw
        obtain ⟨b1, hb1, hs2⟩ := bind_eq_ok hs2
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hs2
          pos_err hs2 h hro
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs2
          obtain ⟨ri, hri, hs2⟩ := bind_eq_ok hs2
          cases ri with
          | Err _ =>
            cases Result.ok_injective hs2
            simp only at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            cases hro
          | Ok u =>
            simp only at hs2
            obtain ⟨⟨a1, ckg⟩, hun, hs2⟩ := bind_eq_ok hs2
            simp only [Aeneas.Std.uncurry_apply_pair] at hs2
            obtain ⟨g, rfl, -⟩ := unannotated_ok hok1.terms.nodesWF hun
            obtain ⟨⟨r1, ck2⟩, hcl, hs2⟩ := bind_eq_ok hs2
            simp only [Aeneas.Std.uncurry_apply_pair] at hs2
            cases r1 with
            | Err _ =>
              cases Result.ok_injective hs2
              simp only at h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              cases hro
            | Ok val =>
              obtain ⟨x, -, -, hok2, hx2, hsc2, hcellv, henv2, hctx2, -, -⟩ :=
                checked_local_ok hframe (ck := { ck1 with gadgets := some g }) hok1 hcl
              obtain ⟨xs1, -, hs2⟩ := bind_eq_ok hs2
              obtain ⟨⟨e1, t3⟩, hsub, hs2⟩ := bind_eq_ok hs2
              simp only [Aeneas.Std.uncurry_apply_pair] at hs2
              cases Result.ok_injective hs2
              simp only [Aeneas.Std.uncurry_apply_pair] at h
              obtain ⟨hso, hok3, hx3, hsubraw⟩ :=
                terms_subst_ok hok2 (hrb.mono hx2) (.free hcellv) hsub
              have hu3 : t3.u = ck1.en.t.u := by
                rw [hso]; change ck2.en.t.u = ck1.en.t.u; rw [hsc2]
              have hlw3 : LevelArenaWF t3.u.levels := by rw [hu3]; exact hlw1
              have hinst3 : InstOK t3 :=
                (hinst1.scope_grow hsc2 hx2).scope_grow hso hx3
              have hx13 : ArenaExtends ck1.en.t.scope.nodes t3.scope.nodes := hx2.trans hx3
              have hl13 : ArenaExtends ck1.en.t.u.levels t3.u.levels := by rw [hu3]; exact ArenaExtends.refl _
              have hE3 : EnvOK t3 ev cx rows := hE1.grow hx13 hlw1.mem hlw3.mem hl13
              have havoidA := has_occ_false hok1.terms.nodesWF hra hb1
              rw [henv1, hctx1, hev, hcx] at havoidA
              have hindA := independent_sound hok1.terms hra hri
              obtain ⟨⟨hsok, hslw, hsinst, hsE, hsx, hsl, hsenv, hsctx⟩, raw', vs, hsteps, hnone, hsome⟩ :=
                ih _ _ _ _ _ h o hro (henv2.trans (henv1.trans hev)) (hctx2.trans (hctx1.trans hcx)) hok3 hlw3
                  hinst3 hE3 (hx01.trans hx13) _ hsubraw
              exact ⟨⟨hsok, hslw, hsinst, hsE, hx1.trans (hx13.trans hsx), hl1.trans (hl13.trans hsl),
                hsenv.trans (henv2.trans henv1), hsctx.trans (hctx2.trans hctx1)⟩,
                raw', x :: vs, .peel havoidA (fun y hy i hi => hindA y hy i (hx01 _ _ hi)) hsteps, hnone, hsome⟩
      · -- any other head: an application of a block member
        obtain ⟨⟨o2, ck3⟩, hia, hs3⟩ := bind_eq_ok hs2
        clear hs2
        simp only [Aeneas.Std.uncurry_apply_pair] at hs3
        split at hs3
        case isFalse => pos_err hs3 h hro
        rename_i hc
        cases o2 with
        | none => cases hc
        | some p =>
          obtain ⟨i, idxs⟩ := p
          obtain ⟨rfl, ind, hind, hhead, hlen, hpar, -, ns, hns, havoid⟩ :=
            ind_app_some hok1.terms.nodesWF hr1 hia
          obtain ⟨ri, hri, hs3⟩ := bind_eq_ok hs3
          cases ri with
          | Err _ =>
            cases Result.ok_injective hs3
            simp only at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            cases hro
          | Ok u =>
            cases Result.ok_injective hs3
            simp only at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            cases hro
            have hind' := independent_sound hok1.terms hr1 hri
            have hnsEq : ns = alloc.vec.Vec.deref names :=
              Slice.ext _ _ (by rw [hns]; simp [alloc.vec.Vec.deref, hnames])
            rw [hnsEq, henv1, hctx1, hev, hcx] at havoid
            refine ⟨⟨hok1, hlw1, hinst1, by rw [henv1, hctx1, hev, hcx]; exact hE1, hx1, hl1, henv1, hctx1⟩,
              raw, [], .refl, fun hn => by simp at hn, fun e' xs' hs => ?_⟩
            cases hs
            exact ⟨hr1, fun y hy j hj => hind' y hy j (hx01 _ _ hj), i.val, ind, hind, hhead, hlen, hpar, havoid⟩

/-- `inductive::positive` (`inductive.rs:241-289`). -/
theorem positive_ok (hframe : InferTermFrame) {rows : U32 → Option env.Decl} {ck ck' : check.Checker} {e : U32}
    {inds : Slice inductive.Ind} {params levels earlier : Slice U32} {xs : alloc.vec.Vec U32}
    {argument : U32 × Usize}
    {r : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic)}
    {o : Option (U32 × alloc.vec.Vec U32)}
    (h : inductive.positive ck e inds params levels earlier xs argument = ok (r, ck')) (hro : r = .Ok o)
    (hok : StoreOK ck.en.t.u.levels ck.en.t.scope) (hlw : LevelArenaWF ck.en.t.u.levels) (hinst : InstOK ck.en.t)
    (hE : EnvOK ck.en.t ck.en.env ck.en.context rows) {raw : RawTerm}
    (hr : RawTermDenotes (arenaCell ck.en.t.scope.nodes) e raw) :
    PosState ck ck' rows ∧ ∃ names : alloc.vec.Vec U32, names.val = inds.val.map (·.d.name) ∧
      PosOutcome ck' rows
        (fun a => ¬ Occ (alloc.vec.Vec.deref names).val
          (inductive.literal_has_occ ck.en.env ck.en.context (Array.to_slice term.NAT_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = ok true)
          (inductive.literal_has_occ ck.en.env ck.en.context (Array.to_slice term.STRING_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = ok true) a)
        (fun a => ∀ x ∈ earlier.val, ∀ i, arenaCell ck.en.t.scope.nodes x.val = some (.Free i) → ¬ FreeIn i a)
        inds params levels raw o := by
  unfold inductive.positive at h
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.map.default, bind_ok] at h
  obtain ⟨names, hnames, h⟩ := bind_eq_ok h
  have hnv : names.val = inds.val.map (·.d.name) := by
    unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
      alloc.vec.FromIteratorVec.from_iter at hnames
    simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at hnames
    obtain ⟨l, hl, hnames⟩ := bind_eq_ok hnames
    have hl' := iterToList_spec (map_pops
      (f := inductive.positive.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndU32) slice_pops
      (g := fun _ (x : inductive.Ind) => x.d.name)
      (fun _ _ _ _ hc => ⟨(Prod.mk.inj (Result.ok_injective hc)).1.symm,
        (Prod.mk.inj (Result.ok_injective hc)).2.symm⟩)) _ _ _ hl
    split at hnames
    · cases Result.ok_injective hnames
      rw [alloc.vec.Vec.from_val, hl']
      simp [sliceRest]
    · simp at hnames
  obtain ⟨hst, hout⟩ := positive_loop_ok hframe rows ck.en.env ck.en.context ck.en.t.scope.nodes inds params
    levels earlier argument names hnv ck e xs r ck' h o hro rfl rfl hok hlw hinst hE (ArenaExtends.refl _) raw hr
  exact ⟨hst, names, hnv, hout⟩

#print axioms positive_ok

end Layered.Check
