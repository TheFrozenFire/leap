import Layered.Check.Unannotate
import Layered.Check.Independent
import Layered.Check.IndApp
import Layered.Check.Local
import Layered.Check.QuotientSteps
import Layered.Check.QuoteInv

/-!
# Positivity of a Field (`inductive::positive`)

`positive` walks a constructor field's type: while the residual mentions the block's families it
contracts the head by source β, ζ or δ, and peels a Π whose domain avoids the block and is
independent of the earlier fields, binding the domain (gadget annotations stripped) to a fresh
checker local. It accepts a residual that avoids the block, or an application of a block member
whose indices avoid it. `PosSteps` records that walk on decoded terms.

The walk keeps the engine invariant in the world of the checker's engine: the checker local of each
peel is typed by `Engine::infer_term` in that world, and each term store write moves the invariant
forward (`Inv.term_step`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem QuotePost.with_budget {rows : U32 → Option env.Decl} {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    (h : QuotePost rows G Δ en en' G') (b : limits.Budget) : QuotePost rows G Δ en { en' with budget := b } G' := by
  have hW : engineWorld { en' with budget := b } = engineWorld en' := engineWorld_congr rfl rfl rfl rfl
  refine ⟨?_, h.outer.with_budget b, h.ext, h.ghost, h.xN, h.xL, h.env, h.context, h.known, h.locals, h.d, ?_, h.generation, h.native,
    h.verdictKnown⟩
  · rw [hW]; exact h.inv.with_budget b
  · rw [hW]; exact h.wx
theorem ExposeStep.mono {a b : scope_backend.Storage} {la lb : verified_arena.Arena level_ast.Univ}
    {rows : U32 → Option env.Decl} {raw raw' : RawTerm}
    (hn : TermArenasExtend a b) (hl : ArenaExtends la lb)
    (h : ExposeStep (termCell a) (arenaCell la) rows raw raw') :
    ExposeStep (termCell b) (arenaCell lb) rows raw raw' := by
  rcases h with h | h | ⟨n, us, d, value, hints, vals, V, V', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ⟨n, us, d, value, hints, vals, V, V', h1, h2, h3, h4, h5,
      h6.imp (fun _ _ hv => hv.mono hl), h7, ?_, h9.mono (fun _ _ hs => hs.mono hl), h10⟩)
    exact h8.mono hn.cells

/-- How `positive` walks a field type from `raw` to the residual `raw'`, binding checker locals in
order: head contractions, and Π peels whose domains avoid the block and are independent of the
earlier fields, each binding the next local `x` at the domain `A1` stripped of gadget annotations. -/
inductive PosSteps (nodes : Nat → Option expr_ast.Node) (levels : Nat → Option level_ast.Univ)
    (rows : U32 → Option env.Decl) (Avoid Indep : RawTerm → Prop) :
    RawTerm → List (U32 × RawTerm) → RawTerm → Prop
  | refl {r : RawTerm} : PosSteps nodes levels rows Avoid Indep r ([] : List _) r
  | expose {r r1 r' : RawTerm} {ps : List (U32 × RawTerm)} : ExposeStep nodes levels rows r r1 →
      PosSteps nodes levels rows Avoid Indep r1 ps r' → PosSteps nodes levels rows Avoid Indep r ps r'
  | peel {A A1 B r' : RawTerm} {x : U32} {ps : List (U32 × RawTerm)} : Avoid A → Indep A →
      (∃ unary binary, Unannotates unary binary A A1) →
      PosSteps nodes levels rows Avoid Indep (B.substOne (.free x) 0) ps r' →
      PosSteps nodes levels rows Avoid Indep (.pi A B) ((x, A1) :: ps) r'

/-- A positivity walk over the handles `positive` builds in the term store `t`: each contracted head
and each peeled Π domain, the opened body, and the gadgets that strip the peeled domain's annotation. -/
inductive PosWalk (t : term.Terms) (rows : U32 → Option env.Decl) (Avoid Indep : RawTerm → Prop) :
    U32 → RawTerm → List (U32 × RawTerm) → U32 → RawTerm → Prop
  | refl {e : U32} {r : RawTerm} : RawTermDenotes (termCell t.scope) e r →
      PosWalk t rows Avoid Indep e r ([] : List _) e r
  | expose {e1 e2 ef : U32} {r1 r2 rf : RawTerm} {qs : List (U32 × RawTerm)} :
      RawTermDenotes (termCell t.scope) e1 r1 → RawTermDenotes (termCell t.scope) e2 r2 →
      ExposeStep (termCell t.scope) (arenaCell t.u.levels) rows r1 r2 →
      PosWalk t rows Avoid Indep e2 r2 qs ef rf → PosWalk t rows Avoid Indep e1 r1 qs ef rf
  | peel {e a b eo ef : U32} {rA rA1 rB rf : RawTerm} {xi : U32} {qs : List (U32 × RawTerm)} :
      termCell t.scope e.val = some (.Pi a b) → RawTermDenotes (termCell t.scope) a rA →
      RawTermDenotes (termCell t.scope) b rB →
      RawTermDenotes (termCell t.scope) eo (rB.substOne (.free xi) 0) → Avoid rA → Indep rA →
      (∃ g, GadgetsOK t rows g ∧ Unannotates g.unary.val g.binary.val rA rA1) →
      PosWalk t rows Avoid Indep eo (rB.substOne (.free xi) 0) qs ef rf →
      PosWalk t rows Avoid Indep e (.pi rA rB) ((xi, rA1) :: qs) ef rf

/-- A positivity walk over handles forgets to one over raw terms. -/
theorem PosWalk.toPosSteps {t : term.Terms} {rows : U32 → Option env.Decl} {Avoid Indep : RawTerm → Prop}
    {e ef : U32} {r rf : RawTerm} {qs : List (U32 × RawTerm)} (h : PosWalk t rows Avoid Indep e r qs ef rf) :
    PosSteps (termCell t.scope) (arenaCell t.u.levels) rows Avoid Indep r qs rf ∧
      RawTermDenotes (termCell t.scope) ef rf := by
  induction h with
  | refl hr => exact ⟨.refl, hr⟩
  | expose _ _ hexp _ ih => exact ⟨.expose hexp ih.1, ih.2⟩
  | peel _ _ _ _ hAv hInd hg _ ih =>
    obtain ⟨g, _, hUn⟩ := hg
    exact ⟨.peel hAv hInd ⟨_, _, hUn⟩ ih.1, ih.2⟩

theorem PosWalk.mono {t t' : term.Terms} {rows : U32 → Option env.Decl} {Avoid Indep : RawTerm → Prop}
    (hn : TermArenasExtend t.scope t'.scope) (hl : ArenaExtends t.u.levels t'.u.levels) :
    ∀ {e ef : U32} {r rf : RawTerm} {qs : List (U32 × RawTerm)},
      PosWalk t rows Avoid Indep e r qs ef rf → PosWalk t' rows Avoid Indep e r qs ef rf := by
  intro e ef r rf qs h
  induction h with
  | refl hr => exact .refl (hr.mono hn.cells)
  | expose h1 h2 hexp _ ih => exact .expose (h1.mono hn.cells) (h2.mono hn.cells) (hexp.mono hn hl) ih
  | peel hc ha hb ho hAv hInd hg _ ih =>
    obtain ⟨g, hgOK, hUn⟩ := hg
    exact .peel (hn.cells _ _ hc) (ha.mono hn.cells) (hb.mono hn.cells) (ho.mono hn.cells) hAv hInd ⟨g, hgOK.mono hn hl, hUn⟩ ih

/-- `Checker::checked_local` (`check.rs:240-243`): an accepted call infers the local's type in the
world of the checker's engine and appends the local; the engine invariant moves to the world of the
written engine. -/
theorem checked_local_ok (hF : NativeAuthorizedFrame) {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {ck ck' : check.Checker} {ty r : U32} {binder : Option U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (h : check.Checker.checked_local ck ty binder = Result.ok (.Ok r, ck')) :
    ∃ x : U32, x.val = ck.en.locals.val.length ∧ ck'.en.locals.val = ck.en.locals.val ++ [(ty, none)] ∧
      StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ TermArenasExtend ck.en.t.scope ck'.en.t.scope ∧
      ScopeOnly ck.en.t ck'.en.t ∧ termCell ck'.en.t.scope r.val = some (.Free x) ∧
      ck'.en.env = ck.en.env ∧ ck'.en.context = ck.en.context ∧ ck'.en.known = ck.en.known ∧
      ck'.gadgets = ck.gadgets ∧ ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ∃ τ, Replays (engineWorld ck'.en) G'.locals Δ (.infer .full CEnv.empty ty τ) := by
  unfold check.Checker.checked_local at h
  obtain ⟨⟨rr, en1⟩, hi, h⟩ := bind_eq_ok h
  cases rr with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
    unfold nbe.Engine.infer_term at hi
    obtain ⟨⟨ri, eni⟩, hinf, hi⟩ := bind_eq_ok hi
    have hroot : EnvRep (EngineRd ck.en) nbe.ROOT CEnv.empty := envRep_root_id hinv.cache.substRoots
    have hrootA : (G.handles.env nbe.ROOT).Allows Δ := by rw [hinv.cache.substRootsOrigin.1]; trivial
    obtain ⟨G1, hp1, hinfOut⟩ :=
      engine_infer_sound (engineWorld ck.en) hinv hroot CEnv.Below.root hrootA hinf
    cases ri with
    | Err e =>
      obtain ⟨_, he⟩ := verdict_err (f := e) hi
      cases he
    | Ok val =>
      obtain ⟨-, rfl⟩ := verdict_ok hi
      obtain ⟨τ, -, -, -, hvEv⟩ := hinfOut
      have hvEv' : ScopedEvidence (engineWorld ck.en) G1 (evalOrigin (engineWorld ck.en) Δ G.handles nbe.ROOT ty)
          Δ.scope (.infer .full CEnv.empty ty τ) := hvEv
      have hR : Replays (engineWorld ck.en) G1.locals Δ (.infer .full CEnv.empty ty τ) :=
        Replays.of_frames (fun Δ' hf => ScopedEvidence.oreplay hp1.inv.frame.scopeEntry hvEv' (.refl _)
          (fun _ _ _ h => h) Δ' hf) (evalOrigin_allows_of_env hrootA)
      obtain ⟨ho1, hW1⟩ := ho.of_post hp1
      have hinv1 : Inv (engineWorld en1) G1 Δ en1 := hW1 ▸ hp1.inv
      obtain ⟨⟨i, self1⟩, hloc, h⟩ := bind_eq_ok h
      obtain ⟨hri, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases hri
      have hsc := checker_local_scope hloc
      obtain ⟨x, t', lv, lb, rfl, hx, hlv, hst, hxt, hu, hcell⟩ :=
        checker_local_ok (ck := { ck with en := en1 }) ho1.store hloc
      obtain ⟨hinv2, ho2, hX2⟩ := hinv1.term_step hF ho1 hlv hst (by rw [hu]; exact ho1.levels)
        (ho1.inst.scope_grow hsc hxt) hxt (by rw [hu]; exact ArenaExtends.refl _)
      have hq2 : QuotePost rows G1 Δ en1 { en1 with t := t', locals := lv, local_binders := lb } G1 :=
        ⟨hinv2, ho2, .refl _, .refl _ _, hxt, by rw [hu]; exact ArenaExtends.refl _, rfl, rfl, rfl, ⟨_, hlv⟩, rfl,
          hX2, rfl, rfl, rfl⟩
      have hq := (QuotePost.of_engine ho hp1).trans hq2
      refine ⟨x, ?_, ?_, hst, ?_, ?_, hcell, hp1.sameEnv, hp1.sameSynContext, hp1.sameKnown, rfl,
        G1, hq, τ, hR.mono hq.wx (fun _ _ _ h => h)⟩
      · rw [hx]; change en1.locals.val.length = _; rw [hp1.sameLocalsVec]
      · change lv.val = _; rw [hlv]; change en1.locals.val ++ _ = _; rw [hp1.sameLocalsVec]
      · change TermArenasExtend ck.en.t.scope t'.scope; rw [← hp1.sameT]; exact hxt
      · change ScopeOnly ck.en.t t'; rw [← hp1.sameT]; exact hsc
/-- What an accepting `positive` started in checker `c` with handles `xs` certifies about the walk
from `raw`, read in the final checker `ck'`: the peeled locals are the next ones after `c`'s, a
clean residual for `none`, and for `some (e', xs')` the handles `xs'` extending `xs` by the peeled
locals and a residual `e'` that applies a block member to the parameters and to indices avoiding the
block. -/
def PosOutcome (c ck' : check.Checker) (rows : U32 → Option env.Decl) (Avoid Indep : RawTerm → Prop)
    (inds : Slice inductive.Ind) (params levels : Slice U32) (e : U32) (raw : RawTerm) (xs : alloc.vec.Vec U32)
    (o : Option (U32 × alloc.vec.Vec U32)) : Prop :=
  ∃ raw' ps, PosSteps (termCell ck'.en.t.scope) (arenaCell ck'.en.t.u.levels) rows Avoid Indep raw ps raw' ∧
    (∀ k (hk : k < ps.length), (ps[k]'hk).1.val = c.en.locals.val.length + k) ∧
    (o = none → Avoid raw' ∧ Indep raw') ∧
    (∀ e' xs', o = some (e', xs') → RawTermDenotes (termCell ck'.en.t.scope) e' raw' ∧ Indep raw' ∧
      xs'.val.take xs.val.length = xs.val ∧
      List.Forall₂ (VarOK ck'.en.t.scope ck'.en.locals) (xs'.val.drop xs.val.length) ps ∧
      ∃ (i : Nat) (ind : inductive.Ind), inds.val[i]? = some ind ∧
        (RawTerm.spine raw').1 = .const ind.d.name levels.val ∧
        (RawTerm.spine raw').2.length = params.val.length + ind.indices.val ∧
        List.Forall₂ (RawTermDenotes (termCell ck'.en.t.scope)) params.val
          ((RawTerm.spine raw').2.take params.val.length) ∧
        ∀ r ∈ (RawTerm.spine raw').2.drop params.val.length, Avoid r) ∧
    (GadgetsInv c.en.t rows c.gadgets → ∃ ef, PosWalk ck'.en.t rows Avoid Indep e raw ps ef raw' ∧
      ∀ e' xs', o = some (e', xs') → ef = e')

/-- The checker state `positive` keeps: the term store invariants, the environment, context and known
constants, arenas that only grow, and checker locals that are only appended to. -/
def PosState (c ck' : check.Checker) (rows : U32 → Option env.Decl) : Prop :=
  StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
    EnvOK ck'.en.t ck'.en.env ck'.en.context rows ∧
    TermArenasExtend c.en.t.scope ck'.en.t.scope ∧ ArenaExtends c.en.t.u.levels ck'.en.t.u.levels ∧
    ck'.en.env = c.en.env ∧ ck'.en.context = c.en.context ∧ ck'.en.known = c.en.known ∧
    (GadgetsInv c.en.t rows c.gadgets → GadgetsInv ck'.en.t rows ck'.gadgets) ∧
    ∃ added, ck'.en.locals.val = c.en.locals.val ++ added

macro "pos_err" hs:ident h:ident hro:ident : tactic => `(tactic| (
  unwind $hs:ident
  all_goals (
    cases Result.ok_injective $hs:ident
    simp only at $h:ident
    have hbad := (Prod.mk.inj (Result.ok_injective $h:ident)).1
    first | cases hbad.trans $hro:ident | cases hbad)))

/-- `inductive::positive` loop (`inductive.rs:253-288`). -/
theorem positive_loop_ok (hF : NativeAuthorizedFrame) (rows : U32 → Option env.Decl)
    (ev : env.Environment) (cx : synthetic.Context) (nodes0 : scope_backend.Storage)
    (inds : Slice inductive.Ind) (params levels earlier : Slice U32) (argument : U32 × Usize)
    (names : alloc.vec.Vec U32) (hnames : names.val = inds.val.map (·.d.name)) :
    ∀ (c : check.Checker) (e : U32) (xs : alloc.vec.Vec U32)
      (r : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic))
      (ck' : check.Checker),
      inductive.positive_loop inds params levels earlier c e xs argument names = Result.ok (r, ck') →
      ∀ o, r = .Ok o → c.en.env = ev → c.en.context = cx →
      StoreOK c.en.t.u.levels c.en.t.scope → LevelArenaWF c.en.t.u.levels → InstOK c.en.t →
      EnvOK c.en.t ev cx rows → TermArenasExtend nodes0 c.en.t.scope →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → ∀ raw, RawTermDenotes (termCell c.en.t.scope) e raw →
        (∃ G', QuotePost rows G Δ c.en ck'.en G') ∧
        PosState c ck' rows ∧
        PosOutcome c ck' rows
          (fun a => ¬ Occ (alloc.vec.Vec.deref names).val
            (inductive.literal_has_occ ev (Array.to_slice term.NAT_LITERAL_NAMES)
              (alloc.vec.Vec.deref names) = Result.ok true)
            (inductive.literal_has_occ ev (Array.to_slice term.STRING_LITERAL_NAMES)
              (alloc.vec.Vec.deref names) = Result.ok true) a)
          (fun a => ∀ x ∈ earlier.val, ∀ i, termCell nodes0 x.val = some (.Free i) → ¬ FreeIn i a)
          inds params levels e raw xs o := by
  sorry

/-- `inductive::positive` (`inductive.rs:241-289`). -/
theorem positive_ok (hF : NativeAuthorizedFrame) {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e : U32}
    {inds : Slice inductive.Ind} {params levels earlier : Slice U32} {xs : alloc.vec.Vec U32}
    {argument : U32 × Usize}
    {r : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic)}
    {o : Option (U32 × alloc.vec.Vec U32)}
    (h : inductive.positive ck e inds params levels earlier xs argument = Result.ok (r, ck')) (hro : r = .Ok o)
    (hok : StoreOK ck.en.t.u.levels ck.en.t.scope) (hlw : LevelArenaWF ck.en.t.u.levels) (hinst : InstOK ck.en.t)
    (hE : EnvOK ck.en.t ck.en.env ck.en.context rows) {G : Ghost} {Δ : Ctx}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    {raw : RawTerm} (hr : RawTermDenotes (termCell ck.en.t.scope) e raw) :
    (∃ G', QuotePost rows G Δ ck.en ck'.en G') ∧
    PosState ck ck' rows ∧ ∃ names : alloc.vec.Vec U32, names.val = inds.val.map (·.d.name) ∧
      PosOutcome ck ck' rows
        (fun a => ¬ Occ (alloc.vec.Vec.deref names).val
          (inductive.literal_has_occ ck.en.env (Array.to_slice term.NAT_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = Result.ok true)
          (inductive.literal_has_occ ck.en.env (Array.to_slice term.STRING_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = Result.ok true) a)
        (fun a => ∀ x ∈ earlier.val, ∀ i, termCell ck.en.t.scope x.val = some (.Free i) → ¬ FreeIn i a)
        inds params levels e raw xs o := by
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
  obtain ⟨hInv, hst, hout⟩ := positive_loop_ok hF rows ck.en.env ck.en.context ck.en.t.scope inds
    params levels earlier argument names hnv ck e xs r ck' h o hro rfl rfl hok hlw hinst hE (TermArenasExtend.refl _)
    G Δ hinv ho raw hr
  exact ⟨hInv, hst, names, hnv, hout⟩
#print axioms positive_ok

end Layered.Check
