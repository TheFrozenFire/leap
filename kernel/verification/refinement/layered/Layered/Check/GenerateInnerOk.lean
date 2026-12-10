import Layered.Check.GenerateStages
import Layered.Check.StageObligations
import Layered.Check.StageKnown
import Layered.Check.RecursorCounts

/-!
# `generate_inner` End to End

`inductive.rs:generate_inner` on a block without nested occurrences, from the input's invariants.
The phases run on checkers built over the input; between phases the checker is taken apart, the
input's environment gains the block's rows, and the next checker continues from the earlier one's
store.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement hiding World
open Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl} (hF : NativeAuthorizedFrame)


/-- A continuing checker caches no gadgets. -/
theorem checker_continuing_gadgets {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {locals : alloc.vec.Vec (U32 × Option U32)}
    {lb : alloc.vec.Vec (U32 × U32)} {ck : check.Checker}
    (h : check.Checker.continuing t ev ctx s params unsafe_ locals lb = Result.ok ck) : ck.gadgets = none := by
  unfold check.Checker.continuing at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

include hF in
/-- The second phase of `generate_inner` (`inductive.rs:1020-1035`): a checker continuing from the first
phase's locals over the environment with the formers, at the captured context `ctx` and the selected store
`s`, checks the constructors, which are declared. -/
theorem generate_phase2 {ctxW : synthetic.Context} {rows1 : U32 → Option env.Decl}
    {ck1 : check.Checker} {G1 : Ghost} {Δ1 : Ctx} {inp : parse.Input} {rest : nbe.Store} {ctx : synthetic.Context}
    {s : nbe.Store} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {params levels names : Slice U32} {np : Usize} {v : alloc.vec.Vec U32}
    {unsafe_ : Bool}
    (hinv1 : Inv (engineWorld ck1.en) G1 Δ1 ck1.en) (ho1 : OuterOK rows ck1.en)
    (hEL : EnvOK ck1.en.t inp.env ctxW rows1) (hE1 : EnvOK ck1.en.t inp.env ctx rows1)
    (hsub1 : ∀ n d, rows n = some d → rows1 n = some d)
    (hnames : ArenaExtends ck1.en.env.names inp.env.names)
    {kn2 : nbe.Known} (hkn : nbe.Known.new inp.env ctx = Result.ok kn2) (hKO : KnownOK inp.env ctx kn2)
    (hreuse : (ck1.en.s.generation = none ∨ ck1.en.s.generation = some ctx.generation) → kn2 = ck1.en.known ∧
      ∀ n, NativeMatch ck1.en.t ck1.en.env ck1.en.context n → NativeMatch ck1.en.t inp.env ctx n)
    (hsel : parse.Input.stage_store inp ck1.en.s ctx = Result.ok (s, rest))
    {ck2 : check.Checker}
    (hc2 : check.Checker.continuing ck1.en.t inp.env ctx s v unsafe_ ck1.en.locals
      ck1.en.local_binders = Result.ok ck2)
    (native : NativeOK (engineWorld ck2.en) ⟨s, inp.env⟩)
    (nativeOld : synthetic.Context.impl.known ctx = Result.ok ck1.en.s.verdict_known →
      NativeOK (engineWorld ck2.en) ⟨ck1.en.s, inp.env⟩)
    (hNat : ∀ n, (engineWorld ck2.en).authorized n → NatReservedOK (engineWorld ck2.en))
    (hsafe : ∀ c ∈ ctors.val, c.d.unsafe_ = unsafe_)
    (hctys : ∀ c ∈ ctors.val, c.d.ty.val < termLen ck1.en.t.scope)
    {res : U32} {ul : Lvl} (hrl : LvlEval (arenaCell ck1.en.t.u.levels) res ul)
    {pqs : List (U32 × RawTerm)} (hps : OpenedRun ck1.en.t.scope ck1.en.locals params.val pqs)
    (hvfp : ValueFree ck1.en.locals pqs) {refl : Bool} {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))} {ck3 : check.Checker}
    (hcc : inductive.check_ctors ck2 ctors inds params levels res names .Positive = Result.ok (.Ok (refl, shapes), ck3))
    {inp2 : parse.Input}
    (hdc : inductive.declare_constructors { inp with t := ck3.en.t } ctors np = Result.ok (.Ok (), inp2))
    (hfs : ∀ c ∈ ctors.val, DeclFacts ck1.en.t inp.env c.d ∧ c.fields.val ≤ 2 ^ 32) :
    ∃ (G3 : Ghost) (Δ2 : Ctx), Inv (engineWorld ck3.en) G3 Δ2 ck3.en ∧ OuterOK rows1 ck3.en ∧
      ((ck1.en.s.generation = none ∨ ck1.en.s.generation = some ctx.generation) →
        WorldExtends (engineWorld ck1.en) (engineWorld ck3.en)) ∧
      ck3.en.env = inp.env ∧ ck3.en.context = ctx ∧ ck3.en.known = kn2 ∧ Δ2.params = v.val ∧ Δ2.unsafe_ = unsafe_ ∧ Δ2.partial_ = false ∧
      TermArenasExtend ck1.en.t.scope ck3.en.t.scope ∧ ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels ∧
      (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added) ∧
      List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = inp.env ∧ ck0.en.context = ctx ∧
        CtorCert rows1 (engineWorld ck3.en) G3.locals Δ2 ck0 ck3 x inds params levels ul .Positive sh)
        ctors.val shapes.val ∧
      inp2 = { inp with t := ck3.en.t, env := inp2.env, context := inp2.context, generations := inp2.generations } ∧
      ContextProgress inp2 inp ∧ inp2.env.names = inp.env.names ∧
      inp2.env.name_map = inp.env.name_map ∧ inp2.env.name_keys = inp.env.name_keys ∧
      inp2.env.name_intern = inp.env.name_intern ∧
      (∀ (n : U32) (d : env.Decl), rows1 n = some d → (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow np c)))
          rows1) n = some d) ∧
      EnvOK ck3.en.t inp2.env ctx (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow np c)))
          rows1) ∧
      EnvOK ck3.en.t inp2.env ctxW (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow np c)))
          rows1) ∧
      (EnvOK ck3.en.t inp.env inp.context rows1 → EnvOK ck3.en.t inp.env synthetic.Context.LIVE rows1 →
        EnvOK ck3.en.t inp2.env inp2.context (ctors.val.foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow np c)))
            rows1)) ∧
      ck3.en.s.generation = s.generation ∧ ck3.en.s.native = ck2.en.s.native ∧
      ck3.en.s.verdict_known = ck2.en.s.verdict_known := by
  have hk2 : ck2.en.known = kn2 := Result.ok_injective ((checker_continuing_fields hc2).2.2.2.symm.trans hkn)
  obtain ⟨G2, Δ2', hinv2, hX2, ho2, hloc2, ht2, hev2, hctx2, hpar2, huns2, hpart2⟩ :
      ∃ G2 Δ2', Inv (engineWorld ck2.en) G2 Δ2' ck2.en ∧
        ((ck1.en.s.generation = none ∨ ck1.en.s.generation = some ctx.generation) →
          WorldExtends (engineWorld ck1.en) (engineWorld ck2.en)) ∧ OuterOK rows1 ck2.en ∧ ck2.en.locals = ck1.en.locals ∧
        ck2.en.t = ck1.en.t ∧ ck2.en.env = inp.env ∧ ck2.en.context = ctx ∧ Δ2'.params = v.val ∧ Δ2'.unsafe_ = unsafe_ ∧ Δ2'.partial_ = false := by
    by_cases hr : ck1.en.s.generation = none ∨ ck1.en.s.generation = some ctx.generation
    · obtain ⟨rfl, hauth⟩ := hreuse hr
      obtain ⟨G2, Δ2', hinv2, ho2, hX, -, hloc2, -, ht2, hev2, hctx2, -, hpar2, huns2, hpart2⟩ :=
        phase_selected hinv1 ho1 hE1 hsub1 hnames hkn hKO hauth hsel native nativeOld hNat hc2
      exact ⟨G2, Δ2', hinv2, fun _ => hX, ho2, hloc2, ht2, hev2, hctx2, hpar2, huns2, hpart2⟩
    · obtain ⟨g, hg, hne⟩ : ∃ g, ck1.en.s.generation = some g ∧ g ≠ ctx.generation := by
        cases hgen : ck1.en.s.generation with
        | none => exact absurd (.inl hgen) hr
        | some g => exact ⟨g, rfl, fun e => hr (.inr (by rw [hgen, e]))⟩
      obtain ⟨G2, Δ2', hinv2, ho2, -, hloc2, -, ht2, hev2, hctx2, -, -, hpar2, huns2, hpart2⟩ :=
        phase_selected_reset ho1 hE1 hkn hKO hg hne hsel native nativeOld hNat hc2
      exact ⟨G2, Δ2', hinv2, fun h => absurd h hr, ho2, hloc2, ht2, hev2, hctx2, hpar2, huns2, hpart2⟩
  obtain ⟨G3, hq3, -, hcerts⟩ := check_ctors_ok hF hcc
    (fun x hx => ⟨(hsafe x hx).trans huns2.symm, ho2.decodes (by rw [ht2]; exact hctys x hx)⟩) hinv2 ho2
    (by rw [ht2]; exact hrl) (by rw [ht2, hloc2]; exact hps) (by rw [hloc2]; exact hvfp)
    (fun g hg => by rw [checker_continuing_gadgets hc2] at hg; cases hg)
  have hev3 : ck3.en.env = inp.env := by rw [hq3.env, hev2]
  have hctx3 : ck3.en.context = ctx := by rw [hq3.context, hctx2]
  have hE3 : EnvOK ck3.en.t inp.env ctx rows1 := by
    have := hq3.outer.env; rw [hev3, hctx3] at this; exact this
  have hxN3 : TermArenasExtend ck1.en.t.scope ck3.en.t.scope := by
    have := hq3.xN; rw [ht2] at this; exact this
  have hxL3 : ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels := by
    have := hq3.xL; rw [ht2] at this; exact this
  have hEL3 : EnvOK ck3.en.t inp.env ctxW rows1 :=
    hEL.grow hxN3 ho1.levels.mem hq3.outer.levels.mem hxL3
  have hcs : ∀ c ∈ ctors.val, DeclFacts ck3.en.t inp.env c.d ∧ c.fields.val ≤ 2 ^ 32 := fun c hc => by
    obtain ⟨⟨⟨raw, hr, h0⟩, h2, h3⟩, h4⟩ := hfs c hc
    exact ⟨⟨⟨raw, hr.mono hxN3.cells, h0⟩, h2, h3⟩, h4⟩
  obtain ⟨hinp2, hprogress, hn2, hm2', hk2', hi2', hsub2, hE2, hnext⟩ := declare_constructors_ok hdc hE3 hcs
  obtain ⟨-, -, -, -, -, -, -, hEL2, -⟩ := declare_constructors_ok hdc hEL3 hcs
  obtain ⟨added, hadd⟩ := hq3.locals
  refine ⟨G3, Δ2', hq3.inv, hq3.outer, fun h => (hX2 h).trans hq3.wx, hev3, hctx3, by rw [hq3.known]; exact hk2,
    hpar2, huns2, hpart2, hxN3, hxL3, ⟨added, by rw [hadd, hloc2]⟩,
    hcerts.imp fun _ _ ⟨ck0, he, hc, hcert⟩ => ⟨ck0, by rw [he, hev2], by rw [hc, hctx2], hcert⟩,
    hinp2, hprogress, hn2, hm2', hk2', hi2', hsub2, hE2, hEL2, hnext,
    hq3.generation.trans (checker_continuing_generation hc2), hq3.native, hq3.verdictKnown⟩

#print axioms generate_phase2

include hF in
/-- The third phase of `generate_inner` (`inductive.rs:1036-1048`): a checker continuing from the second
phase's locals over the environment with the constructors, at the captured context `ctx` and the selected
store `s`, decides whether the family eliminates only
into `Prop`. -/
theorem generate_phase3 {rows1 rows2 : U32 → Option env.Decl} {ck3 : check.Checker} {G3 : Ghost} {Δ3 : Ctx}
    {inp : parse.Input} {rest : nbe.Store} {ctx : synthetic.Context} {s : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {params : Slice U32}
    {v : alloc.vec.Vec U32} {unsafe_ : Bool}
    (hinv3 : Inv (engineWorld ck3.en) G3 Δ3 ck3.en) (ho3 : OuterOK rows1 ck3.en)
    (hE2 : EnvOK ck3.en.t inp.env ctx rows2) (hsub2 : ∀ n d, rows1 n = some d → rows2 n = some d)
    (hnames : ArenaExtends ck3.en.env.names inp.env.names)
    {kn4 : nbe.Known} (hkn : nbe.Known.new inp.env ctx = Result.ok kn4) (hKO : KnownOK inp.env ctx kn4)
    (hreuse : (ck3.en.s.generation = none ∨ ck3.en.s.generation = some ctx.generation) → kn4 = ck3.en.known ∧
      ∀ n, NativeMatch ck3.en.t ck3.en.env ck3.en.context n → NativeMatch ck3.en.t inp.env ctx n)
    (hsel : parse.Input.stage_store inp ck3.en.s ctx = Result.ok (s, rest))
    {ck4 : check.Checker}
    (hc4 : check.Checker.continuing ck3.en.t inp.env ctx s v unsafe_ ck3.en.locals
      ck3.en.local_binders = Result.ok ck4)
    (native : NativeOK (engineWorld ck4.en) ⟨s, inp.env⟩)
    (nativeOld : synthetic.Context.impl.known ctx = Result.ok ck3.en.s.verdict_known →
      NativeOK (engineWorld ck4.en) ⟨ck3.en.s, inp.env⟩)
    (hNat : ∀ n, (engineWorld ck4.en).authorized n → NatReservedOK (engineWorld ck4.en))
    {res : U32} {b : Bool} {ck5 : check.Checker}
    (heo : inductive.eliminates_only_into_prop ck4 inds ctors params res = Result.ok (.Ok b, ck5))
    (hctys : ∀ c ∈ ctors.val, c.d.ty.val < termLen ck3.en.t.scope)
    {pqs : List (U32 × RawTerm)} (hps : List.Forall₂ (VarOK ck3.en.t.scope ck3.en.locals) params.val pqs) :
    ∃ (G5 : Ghost) (Δ4 : Ctx), Inv (engineWorld ck5.en) G5 Δ4 ck5.en ∧ OuterOK rows2 ck5.en ∧
      ((ck3.en.s.generation = none ∨ ck3.en.s.generation = some ctx.generation) →
        WorldExtends (engineWorld ck3.en) (engineWorld ck5.en)) ∧
      ck5.en.env = inp.env ∧ ck5.en.context = ctx ∧ ck5.en.known = kn4 ∧ Δ4.params = v.val ∧ Δ4.unsafe_ = unsafe_ ∧ Δ4.partial_ = false ∧
      TermArenasExtend ck3.en.t.scope ck5.en.t.scope ∧ ArenaExtends ck3.en.t.u.levels ck5.en.t.u.levels ∧
      (b = false → term.Terms.positive ck3.en.t res = Result.ok true ∨ (inds.val.length = 1 ∧ ctors.val = []) ∨
        (inds.val.length = 1 ∧ ∃ c0 rc, ctors.val = [c0] ∧
          RawTermDenotes (termCell ck3.en.t.scope) c0.d.ty rc ∧
          FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ4 ck5.en rc params.val.length pqs)) ∧
      ck5.en.s.generation = s.generation ∧ ck5.en.s.native = ck4.en.s.native ∧
      ck5.en.s.verdict_known = ck4.en.s.verdict_known := by
  have hk4 : ck4.en.known = kn4 := Result.ok_injective ((checker_continuing_fields hc4).2.2.2.symm.trans hkn)
  obtain ⟨G4, Δ4, hinv4, hX4, ho4, hloc4, ht4, hev4, hctx4, hpar4, huns4, hpart4⟩ :
      ∃ G4 Δ4, Inv (engineWorld ck4.en) G4 Δ4 ck4.en ∧
        ((ck3.en.s.generation = none ∨ ck3.en.s.generation = some ctx.generation) →
          WorldExtends (engineWorld ck3.en) (engineWorld ck4.en)) ∧ OuterOK rows2 ck4.en ∧ ck4.en.locals = ck3.en.locals ∧
        ck4.en.t = ck3.en.t ∧ ck4.en.env = inp.env ∧ ck4.en.context = ctx ∧ Δ4.params = v.val ∧ Δ4.unsafe_ = unsafe_ ∧ Δ4.partial_ = false := by
    by_cases hr : ck3.en.s.generation = none ∨ ck3.en.s.generation = some ctx.generation
    · obtain ⟨rfl, hauth⟩ := hreuse hr
      obtain ⟨G4, Δ4, hinv4, ho4, hX, -, hloc4, -, ht4, hev4, hctx4, -, hpar4, huns4, hpart4⟩ :=
        phase_selected hinv3 ho3 hE2 hsub2 hnames hkn hKO hauth hsel native nativeOld hNat hc4
      exact ⟨G4, Δ4, hinv4, fun _ => hX, ho4, hloc4, ht4, hev4, hctx4, hpar4, huns4, hpart4⟩
    · obtain ⟨g, hg, hne⟩ : ∃ g, ck3.en.s.generation = some g ∧ g ≠ ctx.generation := by
        cases hgen : ck3.en.s.generation with
        | none => exact absurd (.inl hgen) hr
        | some g => exact ⟨g, rfl, fun e => hr (.inr (by rw [hgen, e]))⟩
      obtain ⟨G4, Δ4, hinv4, ho4, -, hloc4, -, ht4, hev4, hctx4, -, -, hpar4, huns4, hpart4⟩ :=
        phase_selected_reset ho3 hE2 hkn hKO hg hne hsel native nativeOld hNat hc4
      exact ⟨G4, Δ4, hinv4, fun h => absurd h hr, ho4, hloc4, ht4, hev4, hctx4, hpar4, huns4, hpart4⟩
  obtain ⟨G5, hq5, hb⟩ := eliminates_only_into_prop_ok heo hinv4 ho4
    (fun c hc => by rw [ht4]; exact hctys c hc) (by rw [ht4, hloc4]; exact hps)
  have hxN : TermArenasExtend ck3.en.t.scope ck5.en.t.scope := by
    have := hq5.xN; rw [ht4] at this; exact this
  have hxL : ArenaExtends ck3.en.t.u.levels ck5.en.t.u.levels := by
    have := hq5.xL; rw [ht4] at this; exact this
  refine ⟨G5, Δ4, hq5.inv, hq5.outer, fun h => (hX4 h).trans hq5.wx, by rw [hq5.env, hev4], by rw [hq5.context, hctx4],
    by rw [hq5.known]; exact hk4, hpar4, huns4, hpart4, hxN, hxL,
    fun hb0 => ?_, hq5.generation.trans (checker_continuing_generation hc4), hq5.native, hq5.verdictKnown⟩
  rcases hb hb0 with h | h | ⟨h1, c0, rc, hc0, hr, hf⟩
  · left; rw [ht4] at h; exact h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨h1, c0, rc, hc0, by rw [ht4] at hr; exact hr, hf⟩)

#print axioms generate_phase3

/-- A telescope walk of `check_ctor` appends one bound handle per step. -/
theorem ctorTele_grow {nodes : Nat → Option expr_ast.Node} {W : World} {T : LocalTable} {Δ : Ctx}
    {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl} {f : inductive.Fields}
    {inds : Slice inductive.Ind} {lvls : Slice U32}
    {s s'' : List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))} {e ef : U32}
    {xs : List U32} (h : CtorTele nodes (CtorStep rows W T Δ ckF np ps ul f inds lvls) s e xs s'' ef) :
    ∃ rest, s''.1 = s.1 ++ rest := by
  induction h with
  | stop => exact ⟨[], by simp⟩
  | pi _ hp _ ih =>
    obtain ⟨_, q, _, _, hs', -⟩ := hp
    obtain ⟨rest, hr⟩ := ih
    exact ⟨q :: rest, by rw [hr, hs']; simp⟩

/-- A `Positive` telescope walk of `check_ctor` over a closed constructor type, after the block's scoped
parameters, records shapes that each denote a closed raw term: a recursive field's shape binds the
parameters, the earlier fields and its arguments over its family. -/
theorem ctorTele_shapes {W : World} {T : LocalTable} {Δ : Ctx}
    {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl} {inds : Slice inductive.Ind}
    {lvls : Slice U32} {pqs : List (U32 × RawTerm)}
    (hps : List.Forall₂ (VarOK ckF.en.t.scope ckF.en.locals) ps.val pqs)
    (hTP : TeleScoped (fun _ => False) pqs)
    {s s'' : List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))} {e ef : U32}
    {xs : List U32}
    (h : CtorTele (termCell ckF.en.t.scope) (CtorStep rows W T Δ ckF np ps ul .Positive inds lvls)
      s e xs s'' ef) :
    ∀ re, RawTermDenotes (termCell ckF.en.t.scope) e re → (∀ i, ¬ FreeIn i re) →
      TeleScoped (fun _ => False) s.1 → (s.1.length ≤ np.val → s.1 = pqs.take s.1.length) →
      (∀ rest, s''.1 = s.1 ++ rest → List.Forall₂ (VarOK ckF.en.t.scope ckF.en.locals) xs rest) →
      ∀ rs, List.Forall₂ (ShapeDen ckF.en.t.scope) s.2.2.val rs →
        (∀ rsh n, some (rsh, n) ∈ rs → ∀ i, ¬ FreeIn i rsh) →
        ∃ rs', List.Forall₂ (ShapeDen ckF.en.t.scope) s''.2.2.val rs' ∧
          ∀ rsh n, some (rsh, n) ∈ rs' → ∀ i, ¬ FreeIn i rsh := by
  induction h with
  | stop => exact fun _ _ _ _ _ _ rs h hc => ⟨rs, h, hc⟩
  | @pi s s' s'' e a b x ef xs hc hp ht ih =>
    intro re hre hcl hTs hpre hrest rs hrs hrsc
    obtain ⟨ck0, q, ra, d, hs', -, -, -, -, hra, -, hP, hFd⟩ := hp
    obtain ⟨ra0, rb0, hre0, hra0, hrb0⟩ := raw_inv hc hre
    subst hre0
    obtain rfl := RawTermDenotes.functional hra hra0
    -- the bound handle's local
    obtain ⟨r', hr'⟩ := ctorTele_grow ht
    have hvq : VarOK ckF.en.t.scope ckF.en.locals x q ∧
        ∀ rest, s''.1 = s'.1 ++ rest → List.Forall₂ (VarOK ckF.en.t.scope ckF.en.locals) xs rest := by
      have h1 := hrest (q :: r') (by rw [hr', hs']; simp)
      cases h1 with
      | cons hx hxs =>
        refine ⟨hx, fun rest hrs' => ?_⟩
        have : rest = r' := by
          rw [hr'] at hrs'
          exact (List.append_cancel_left hrs').symm
        rw [this]
        exact hxs
    have hraS : ∀ i, FreeIn i (ra.substBlock (s.1.map fun q => RawTerm.free q.1) 0) →
        addQs (fun _ => False) s.1 i.val := fun i hi => by
      rcases freeIn_substBlock hi with h | ⟨y, hy, h⟩
      · exact (hcl i (.inl h)).elim
      · obtain ⟨p, hp, rfl⟩ := freeIn_frees hy h
        exact .inr ⟨p, hp, rfl⟩
    have hrb0c : ∀ i, ¬ FreeIn i rb0 := fun i hi => hcl i (.inr hi)
    by_cases hlt : s.1.length < np.val
    · -- a parameter: the block's next parameter
      obtain ⟨hpx, -, hsh, -⟩ := hP hlt
      have hpl : s.1.length < pqs.length := by
        rw [← hps.length_eq]; exact (List.getElem?_eq_some_iff.mp hpx).1
      obtain ⟨qp, hqp, hvp⟩ := forall₂_getElem?_some hps hpx
      obtain rfl := VarOK.functional hvq.1 hvp
      have hs1 : s'.1 = pqs.take s'.1.length := by
        rw [hs', hpre (Nat.le_of_lt hlt), List.length_append, List.length_take, List.length_singleton,
          Nat.min_eq_left (Nat.le_of_lt hpl), List.take_add_one, hqp]
        simp
      exact ih rb0 hrb0 hrb0c (by rw [hs1]; exact hTP.take _) (fun _ => hs1) hvq.2 rs (by rw [hsh]; exact hrs)
        hrsc
    · obtain ⟨-, -, -, ⟨g, -, hUn⟩, -, hpos⟩ := hFd (Nat.le_of_not_lt hlt)
      have hqS : ∀ i, FreeIn i q.2 → addQs (fun _ => False) s.1 i.val := fun i hi =>
        hraS i (freeIn_unannotates hUn hi)
      have hTs' : TeleScoped (fun _ => False) s'.1 := by
        rw [hs']; exact hTs.append ⟨hqS, trivial⟩
      have hpre' : s'.1.length ≤ np.val → s'.1 = pqs.take s'.1.length := fun hle => by
        rw [hs', List.length_append, List.length_singleton] at hle
        omega
      obtain ⟨cA, cB, nm, po, -, -, -, -, -, -, -, -, -, hxN, -, hlB, ⟨-, hscope⟩, hsh⟩ := hpos rfl
      rcases hsh with ⟨-, hsh, -⟩ | ⟨fam, xs', i3, pps, rfam, hpo, hsh, -, hpps, hfam, hi3⟩
      · exact ih rb0 hrb0 hrb0c hTs' hpre' hvq.2 (rs ++ [none])
          (by rw [hsh]; exact List.rel_append hrs (.cons trivial .nil))
          (fun rsh n hm i => by
            rcases List.mem_append.mp hm with hm | hm
            · exact hrsc rsh n hm i
            · simp at hm)
      · -- a recursive field: its shape is closed
        obtain ⟨ps', raw', hxs', hfam', hT, hR⟩ := hscope hTs hraS fam xs' hpo
        obtain rfl := RawTermDenotes.functional hfam (hfam'.mono hxN.cells)
        have hpq : pps = ps' :=
          forall₂_varOK_functional hpps (by simpa using hxs'.imp fun _ _ hv => hv.grow hxN hlB)
        subst hpq
        have hclosed : ∀ i, ¬ FreeIn i (bindRaw false (s.1 ++ pps) rfam) := by
          intro i hi
          rw [bindRaw_append] at hi
          exact bindRaw_scoped hTs (fun j hj => bindRaw_scoped hT hR j hj) i hi
        exact ih rb0 hrb0 hrb0c hTs' hpre' hvq.2 (rs ++ [some (bindRaw false (s.1 ++ pps) rfam, xs'.len.val)])
          (by rw [hsh]; exact List.rel_append hrs (.cons ⟨hi3, rfl⟩ .nil))
          (fun rsh n hm i => by
            rcases List.mem_append.mp hm with hm | hm
            · exact hrsc rsh n hm i
            · simp only [List.mem_singleton, Option.some.injEq, Prod.mk.injEq] at hm
              obtain ⟨rfl, -⟩ := hm
              exact hclosed i)

/-- The constructors' certificates of `check_ctors` over closed constructor types, after the block's
scoped parameters, give the raw constructors `recursor_declarations` reads, with closed types and
shapes. -/
theorem ctorRaw_of_certs {W : World} {T : LocalTable} {Δ : Ctx} {ck' : check.Checker}
    {inds : Slice inductive.Ind} {params levels : Slice U32} {ul : Lvl} {Q : check.Checker → Prop}
    {pqs : List (U32 × RawTerm)} (hps : List.Forall₂ (VarOK ck'.en.t.scope ck'.en.locals) params.val pqs)
    (hTP : TeleScoped (fun _ => False) pqs) :
    ∀ {cs : List inductive.Ctor} {shs : List (alloc.vec.Vec (Option (U32 × Usize)))},
      List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, Q ck0 ∧
        CtorCert rows W T Δ ck0 ck' x inds params levels ul .Positive sh) cs shs →
      (∀ c ∈ cs, ∃ raw, RawTermDenotes (termCell ck'.en.t.scope) c.d.ty raw ∧ ∀ i, ¬ FreeIn i raw) →
      ∃ crs, List.Forall₂ (CtorRaw ck'.en.t.scope) (cs.zip shs) crs ∧
        ∀ cr ∈ crs, (∀ i, ¬ FreeIn i cr.2.1) ∧ ∀ rsh n, some (rsh, n) ∈ cr.2.2 → ∀ i, ¬ FreeIn i rsh
  | _, _, .nil, _ => ⟨[], .nil, fun _ h => by cases h⟩
  | c :: cs, sh :: shs, .cons ⟨_, _, i0, xs, qsF, _, _, _, hi0, _, hrun, _, hT, _⟩ t, hty => by
    obtain ⟨raw, hr, hcl⟩ := hty c List.mem_cons_self
    obtain ⟨rs, hrs, hrsc⟩ := ctorTele_shapes hps hTP hT raw hr hcl trivial
      (fun _ => by simp) (fun rest he => by simp only [List.nil_append] at he; rw [← he]; exact hrun.1) ([] : List _) .nil
      (fun _ _ h => by cases h)
    obtain ⟨crs, hcrs, hcrsc⟩ := ctorRaw_of_certs hps hTP t fun c' hc' => hty c' (List.mem_cons_of_mem _ hc')
    refine ⟨(c, raw, rs) :: crs, .cons ⟨rfl, hr, hrs⟩ hcrs, fun cr hcr => ?_⟩
    rcases List.mem_cons.mp hcr with rfl | hcr
    · exact ⟨hcl, hrsc⟩
    · exact hcrsc cr hcr

/-- The eliminator universe of a family that may eliminate into any sort (`inductive.rs:1049-1056`):
a fresh universe name, interned into the environment, and its level, interned into the term store. -/
theorem elim_universe_ok {ctx : synthetic.Context} {rows' : U32 → Option env.Decl} {t t' : term.Terms} {ev ev' : env.Environment}
    {ps : Slice U32} {n elim : U32}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (hE : EnvOK t ev ctx rows') (hfu : inductive.fresh_universe ev ps = Result.ok (n, ev'))
    (hl : term.Terms.level t (level_ast.Univ.Param n) = Result.ok (elim, t')) :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧ t'.scope = t.scope ∧
      ArenaExtends t.u.levels t'.u.levels ∧ arenaCell t'.u.levels elim.val = some (level_ast.Univ.Param n) ∧
      EnvOK t' ev' ctx rows' ∧ ArenaExtends ev.names ev'.names := by
  obtain ⟨hk, hg, hkeep, hc⟩ := fresh_universe_interns hfu
  obtain ⟨ht', hok', hlw', hinst', hxL, hcell⟩ := terms_level_ok hok hlw hinst hl
  have hsc : t'.scope = t.scope := by rw [ht']
  refine ⟨hok', hlw', hinst', hsc, hxL, hcell, ?_, (hkeep hE.namesWF).2⟩
  exact (hE.intern hk hg hkeep hc).grow (by rw [hsc]; exact TermArenasExtend.refl _) hlw.mem hlw'.mem hxL

/-- The fourth phase of `generate_inner` (`inductive.rs:1057-1060`): a fresh checker over the term store
and the environment with the eliminator universe, under the recursors' universe parameters, at the
captured context `ctx` and the selected store `s`. -/
theorem generate_phase4 {rows2 : U32 → Option env.Decl} {ck5 : check.Checker} {G5 : Ghost} {Δ5 : Ctx}
    {inp : parse.Input} {rest : nbe.Store} {ctx : synthetic.Context} {s : nbe.Store}
    {v1 : alloc.vec.Vec U32} {unsafe_ : Bool} {ck7 : check.Checker}
    (hinv5 : Inv (engineWorld ck5.en) G5 Δ5 ck5.en) (ho5 : OuterOK rows2 ck5.en)
    (hok7 : StoreOK inp.t.u.levels inp.t.scope) (hlw7 : LevelArenaWF inp.t.u.levels) (hinst7 : InstOK inp.t)
    (hE7 : EnvOK inp.t inp.env ctx rows2)
    (hxN7 : TermArenasExtend ck5.en.t.scope inp.t.scope)
    (hxL7 : ArenaExtends ck5.en.t.u.levels inp.t.u.levels)
    (hnames7 : ArenaExtends ck5.en.env.names inp.env.names)
    {kn7 : nbe.Known} (hkn7 : nbe.Known.new inp.env ctx = Result.ok kn7) (hKO7 : KnownOK inp.env ctx kn7)
    (hreuse : (ck5.en.s.generation = none ∨ ck5.en.s.generation = some ctx.generation) → kn7 = ck5.en.known ∧
      ∀ n, NativeMatch ck5.en.t ck5.en.env ck5.en.context n → NativeMatch inp.t inp.env ctx n)
    (hsel : parse.Input.stage_store inp ck5.en.s ctx = Result.ok (s, rest))
    (hws : check.Checker.with_safety inp.t inp.env ctx s v1 unsafe_ = Result.ok ck7)
    (native : NativeOK (engineWorld ck7.en) ⟨s, inp.env⟩)
    (nativeOld : synthetic.Context.impl.known ctx = Result.ok ck5.en.s.verdict_known →
      NativeOK (engineWorld ck7.en) ⟨ck5.en.s, inp.env⟩)
    (hNat : ∀ n, (engineWorld ck7.en).authorized n → NatReservedOK (engineWorld ck7.en)) :
    ∃ (G7 : Ghost) (Δ7 : Ctx), Inv (engineWorld ck7.en) G7 Δ7 ck7.en ∧ OuterOK rows2 ck7.en ∧
      ((ck5.en.s.generation = none ∨ ck5.en.s.generation = some ctx.generation) →
        WorldExtends (engineWorld ck5.en) (engineWorld ck7.en)) ∧
      StoreInv (engineWorld ck7.en) G7 ck7.en.s inp.env ∧
      ck7.en.t = inp.t ∧ ck7.en.env = inp.env ∧ ck7.en.context = ctx ∧ ck7.en.known = kn7 ∧
      ck7.en.locals.val = [] ∧ Δ7.params = v1.val ∧ Δ7.unsafe_ = unsafe_ ∧
      Δ7.partial_ = false := by
  by_cases hr : ck5.en.s.generation = none ∨ ck5.en.s.generation = some ctx.generation
  · obtain ⟨rfl, hauth7⟩ := hreuse hr
    obtain ⟨G7, Δ7, hinv7, ho7, hX7, hst7, ht7, hev7, hctx7, hkn7', hloc7, hp7, hu7, hpa7, -⟩ :=
      phase_selected_fresh hinv5 ho5 hok7 hlw7 hinst7 hE7 (fun _ _ h => h) hxN7 hxL7 hnames7 hkn7 hKO7 hauth7
        hsel native nativeOld hNat hws
    exact ⟨G7, Δ7, hinv7, ho7, fun _ => hX7, hst7, ht7, hev7, hctx7, hkn7', hloc7, hp7, hu7, hpa7⟩
  · obtain ⟨g, hg, hne⟩ : ∃ g, ck5.en.s.generation = some g ∧ g ≠ ctx.generation := by
      cases hgen : ck5.en.s.generation with
      | none => exact absurd (.inl hgen) hr
      | some g => exact ⟨g, rfl, fun e => hr (.inr (by rw [hgen, e]))⟩
    obtain ⟨G7, Δ7, hinv7, ho7, hst7, ht7, hev7, hctx7, hkn7', hloc7, hp7, hu7, hpa7, -⟩ :=
      phase_selected_fresh_reset hok7 hlw7 hinst7 hE7 hkn7 hKO7 hg hne hsel native nativeOld hNat hws
    exact ⟨G7, Δ7, hinv7, ho7, fun h => absurd h hr, hst7, ht7, hev7, hctx7, hkn7', hloc7, hp7, hu7, hpa7⟩
#print axioms generate_phase4

/-- The last phase of `generate_inner` (`inductive.rs:1061-1072`): the generated recursors are declared
without their rules, the computation rules are checked, and the rules are installed, resetting the
checking store but its verdict map and key, whose positive entries come from the store handed to the phase or
the input's base verdicts. -/
theorem generate_phase5 {ctx : synthetic.Context} (hccr : ComputationRulesFrame) {rows2 : U32 → Option env.Decl} {inpD : parse.Input}
    {t9 : term.Terms} {e : env.Environment} {decls : Slice env.Decl}
    {v2 : alloc.vec.Vec env.Decl} {inp3 inp4 inp5 : parse.Input}
    (hok9 : StoreOK t9.u.levels t9.scope) (hlw9 : LevelArenaWF t9.u.levels) (hinst9 : InstOK t9)
    (hE9 : EnvOK t9 e ctx rows2) (hrows : ∀ d ∈ decls.val, RowOK t9 e d)
    (hwr : inductive.without_rules decls = Result.ok v2)
    (htD : inpD.t = t9) (heD : inpD.env = e)
    (hdc : inductive.declare inpD (alloc.vec.Vec.deref v2) = Result.ok (.Ok (), inp3))
    {checks checks4 checks5 : nbe.Store}
    (hEntry : GenerationCheckInput inp3 checks
      ((decls.val.map clearRules).foldl (fun r d => Function.update r d.name (some d)) rows2))
    (hcr : inductive.check_computation_rules inp3 checks decls = Result.ok (.Ok (), inp4, checks4))
    (hir : inductive.install_rules inp4 checks4 decls = Result.ok (inp5, checks5)) :
    StoreOK inp5.t.u.levels inp5.t.scope ∧ LevelArenaWF inp5.t.u.levels ∧ InstOK inp5.t ∧
      TermArenasExtend t9.scope inp5.t.scope ∧ ArenaExtends t9.u.levels inp5.t.u.levels ∧
      inp5.env.names = e.names ∧ inp5.env.name_map = e.name_map ∧ inp5.env.name_keys = e.name_keys ∧
      inp5.env.name_intern = e.name_intern ∧
      (∀ W, NativeOK W ⟨checks5, inp5.env⟩ → StoreInv W Ghost.init checks5 inp5.env) ∧
      (∀ (n : U32) (d0 : env.Decl), rows2 n = some d0 →
        (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows2) n
          = some d0) ∧
      EnvOK inp5.t inp5.env ctx
        (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows2) ∧
      VerdictsFrom checks5 checks inpD.base_verdicts ∧
      inp5 = { inpD with t := inp5.t, env := inp5.env, context := inp5.context, generations := inp5.generations } ∧ ContextProgress inp5 inpD := by
  have hv := without_rules_val hwr
  have hslice : (alloc.vec.Vec.deref v2).val = decls.val.map clearRules :=
    (vec_deref_val v2).trans hv
  have hRowsWithout : ∀ d ∈ (alloc.vec.Vec.deref v2).val, RowOK t9 inpD.env d := by
    rw [hslice]
    intro d hd
    obtain ⟨orig, hmem, rfl⟩ := List.mem_map.mp hd
    rw [heD]
    exact (hrows orig hmem).clear_rules
  obtain ⟨h3, hp3, hn3, hm3, hk3, hi3, hFresh, hE3, _⟩ :=
    declare_ok hdc (heD.symm ▸ hE9) hRowsWithout
  rw [hslice] at hE3 hFresh
  have ht3 : inp3.t = t9 := (congrArg parse.Input.t h3).trans htD
  have hRows3 : ∀ d ∈ decls.val, RowOK inp3.t inp3.env d := by
    simpa only [RowOK, ht3, hn3, heD] using hrows
  obtain ⟨h4, hs4, hl4, hi4, hN, hL, hprov, _⟩ :=
    hccr _ _ _ _ _ _ hcr hEntry (fun d hd => (hRows3 d hd).computationHandles hEntry.storeOK.terms.store)
  have he4 : inp4.env = inp3.env := by simpa only using congrArg parse.Input.env h4
  have hE4 : EnvOK inp4.t inp4.env ctx
      ((decls.val.map clearRules).foldl (fun r d => Function.update r d.name (some d)) rows2) := by
    rw [he4]
    exact (ht3.symm ▸ hE3).grow hN hEntry.levelWF.mem hl4.mem hL
  have hRows4 : ∀ d ∈ decls.val, RowOK inp4.t inp4.env d :=
    fun d hd => (hRows3 d hd).mono hN hEntry.levelWF.mem hl4.mem hL (congrArg env.Environment.names he4)
  obtain ⟨ht5, hn5, hm5, hk5, hi5, ⟨fresh, _, h5store⟩, hReset, hE5, h5⟩ :=
    install_rules_ok hir hE4 hRows4
  have hp4 : ContextProgress inp4 inp3 := ContextProgress.of_eq
    (by simpa only using congrArg parse.Input.context h4)
    (by simpa only using congrArg parse.Input.generations h4)
  have hp5 : ContextProgress inp5 inp4 := ContextProgress.of_eq
    (by simpa only using congrArg parse.Input.context h5)
    (by simpa only using congrArg parse.Input.generations h5)
  have hbase : inp3.base_verdicts = inpD.base_verdicts := by
    simpa only using congrArg parse.Input.base_verdicts h3
  rw [hbase] at hprov
  refine ⟨ht5.symm ▸ hs4, ht5.symm ▸ hl4, ht5.symm ▸ hi4, by rw [ht5, ← ht3]; exact hN,
    by rw [ht5, ← ht3]; exact hL, by rw [hn5, he4, hn3, heD], by rw [hm5, he4, hm3, heD],
    by rw [hk5, he4, hk3, heD], by rw [hi5, he4, hi3, heD], fun W => hReset W inp5.env,
    ?_, ?_, (VerdictsFrom.of_eq _ (congrArg nbe.Store.native h5store)
      (congrArg nbe.Store.verdict_known h5store)).trans hprov, ?_, hp5.trans (hp4.trans hp3)⟩
  · intro n d hd
    have hf : n ∉ decls.val.map (·.name) := by
      simpa only [List.map_map, Function.comp_def, clearRules_name] using hFresh n d hd
    exact (foldl_update_not_mem _ _ hf).trans hd
  · rw [foldl_update_clearRules] at hE5
    rw [ht5]
    exact hE5
  · rw [h5, h4, h3]


#print axioms generate_phase5

/-- A recursor row whose type and rule right-hand sides are closed is admissible when its name is an
interned name, reserved names are safe, and it is not partial. -/
theorem RowOK.recursor {t : term.Terms} {ev : env.Environment} {d : env.Decl} {np ni nm nmin : Usize}
    {rules : alloc.vec.Vec env.Rule} {k : Bool} {ind : U32}
    (hk : d.kind = .Recursor np ni nm nmin rules k ind) (hty : TermClosed t d.ty)
    (hrhs : ∀ r ∈ rules.val, TermClosed t r.rhs)
    (hres : ∀ text, arenaCell ev.names d.name.val = some text → text ∈ reservedTexts → d.unsafe_ = false)
    (hpart : d.«partial» = false) (hname : d.name.val < arenaLen ev.names) : RowOK t ev d := by
  refine ⟨hty, ?_, ?_, ?_, ?_, fun text hc ht => ⟨hres text hc ht, hpart⟩, hname, ?_⟩
  · intro _ _ h; rw [hk] at h; cases h
  · intro _ _ _ _ _ _ _ r h hm
    rw [hk] at h
    cases h
    exact hrhs r hm
  · intro _ _ _ _ _ _ _ _ _ h; rw [hk] at h; cases h
  · intro _ _ _ h; rw [hk] at h; cases h
  · intro _ h; rw [hk] at h; cases h

theorem mem_zipIdx_get {α : Type} : ∀ {l : List α} {k : Nat} {x : α × Nat}, x ∈ l.zipIdx k →
    k ≤ x.2 ∧ l[x.2 - k]? = some x.1
  | [], _, _, h => by cases h
  | a :: l, k, x, h => by
    rw [List.zipIdx_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · obtain ⟨h1, h2⟩ := mem_zipIdx_get h
      refine ⟨by omega, ?_⟩
      rw [show x.2 - k = (x.2 - (k + 1)) + 1 by omega, List.getElem?_cons_succ]
      exact h2

/-- The generated recursor rows are admissible when their types and rule right-hand sides are closed,
their names are interned, and a recursor with a reserved name belongs to a safe family. -/
theorem declOut_rowOK {self : inductive.Recursors} {inds : List inductive.Ind}
    {N : scope_backend.Storage} {Pv Mv Miv : List (U32 × RawTerm)} {P M Mi : List RawTerm}
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
    {Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))} {np nInds : Usize} {k : Bool}
    {t : term.Terms} {ev : env.Environment} {decls : List env.Decl}
    (hd : List.Forall₂ (DeclOut self inds N Pv Mv Miv P M Mi Rs Is np nInds k) decls (inds.zipIdx 0))
    (hcl : ∀ d ∈ decls, TermClosed t d.ty ∧ ∀ np ni nm nmin (rules : alloc.vec.Vec env.Rule) k ind,
      d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, TermClosed t r.rhs)
    (hnm : ∀ n ∈ self.names.val, n.val < arenaLen ev.names)
    (hrsv : ∀ (i : Nat) (n : U32) (ind : inductive.Ind), self.names.val[i]? = some n → inds[i]? = some ind →
      ∀ text, arenaCell ev.names n.val = some text → text ∈ reservedTexts → ind.d.unsafe_ = false) :
    ∀ d ∈ decls, RowOK t ev d := by
  intro d hdm
  have hd' := forall₂_imp_mem
    (S := fun a b => b ∈ inds.zipIdx 0 ∧ DeclOut self inds N Pv Mv Miv P M Mi Rs Is np nInds k a b) hd
    fun _ _ hab hb => ⟨hb, hab⟩
  obtain ⟨ik, hik, hD⟩ := forall₂_mem_left hd' hdm
  obtain ⟨iq, -, hname, -, hunsafe, hpart, -, rules, hk, -⟩ := hD
  obtain ⟨-, hget⟩ := mem_zipIdx_get hik
  rw [Nat.sub_zero] at hget
  obtain ⟨hty, hrhs⟩ := hcl d hdm
  exact RowOK.recursor hk hty (hrhs _ _ _ _ _ _ _ hk)
    (fun text hc ht => by rw [hunsafe]; exact hrsv ik.2 d.name ik.1 hname hget text hc ht) hpart
    (hnm _ (List.mem_of_getElem? hname))

#print axioms declOut_rowOK

include hF in
/-- `inductive::generate_inner` (`inductive.rs:991-1085`) on a non-nested block, along the calls of its run (`generate_inner_calls`). The input's cached context was captured fresh (`T`), its checking store and base verdicts hold their receipts, and its checking store satisfies the store invariant at the cached context. Each stage captures the context: the first capture returns the cached one, and every stage entry keeps a clean cache (`CacheTracked`), so each stage checker runs at a captured context whose known constants resolve as recorded and whose reserved `Nat` constructors are safe rows. A stage reuses the previous checker's store exactly when the two contexts share a generation, which makes them one context; otherwise its store starts afresh in its own world. Over an input whose term store and environment satisfy the invariants, the formers are checked and declared (phase 1), the constructors are checked and declared (phase 2), and whether the family eliminates only into `Prop` is decided (phase 3), with their certificates. The recursors' checker satisfies the premises of `recursor_declarations_ok` and runs `recursor_declarations` to the generated rows, whose types and rule right-hand sides are closed; the output's term store and environment satisfy the invariants, the positive verdicts of its checking store come from the input's checking store or its base verdicts, each under a key equal to the output's (`VerdictsFrom`), its name keys extend the input's, and its environment holds exactly the input's rows, the formers', the constructors' and the generated recursors'. The phase-5 entry package uses the stage-4 checker's store invariant over
the recursor declaration postcondition, with receipts transported from the entry and base holders along
the stage selections. A spelling refresh at `inductive.declare` selects a new generation. The same-context
branch transports the retained store over the rule-free rows. -/
theorem generate_inner_ok {ctx : synthetic.Context} (hauth : AuthorizedMono) (hccr : ComputationRulesFrame)
    {inp : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {G : Ghost}
    (hokI : StoreOK inp.t.u.levels inp.t.scope) (hlwI : LevelArenaWF inp.t.u.levels) (hinstI : InstOK inp.t)
    (hEI : EnvOK inp.t inp.env ctx rows)
    (hntI : NameTablesOK inp.env) (hcI : inp.env.compact_name_intern = none)
    (htys : ∀ i ∈ inds.val, i.d.ty.val < termLen inp.t.scope)
    (hctys : ∀ c ∈ ctors.val, c.d.ty.val < termLen inp.t.scope)
    (hfs : ∀ i ∈ inds.val, DeclFacts inp.t inp.env i.d)
    (hcfs : ∀ c ∈ ctors.val, DeclFacts inp.t inp.env c.d ∧ c.fields.val ≤ 2 ^ 32)
    (hflags : ∀ c ∈ ctors.val, ∀ i ∈ inds.val, c.d.unsafe_ = i.d.unsafe_)
    (hrlen : inds.val.length ≤ recnames.val.length) (hrn : ∀ n ∈ recnames.val, n.val < arenaLen inp.env.names)
    (hrsv : ∀ (i : Nat) (n : U32) (ind : inductive.Ind), recnames.val[i]? = some n → inds.val[i]? = some ind →
      ∀ text, arenaCell inp.env.names n.val = some text → text ∈ reservedTexts → ind.d.unsafe_ = false)
    -- the calls of the run
    {t : term.Terms} {i0 : inductive.Ind} {levels params names recps : alloc.vec.Vec U32}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))} {res elim : U32} {ils : alloc.vec.Vec U32}
    {recursive reflexive b k : Bool} {decls : alloc.vec.Vec env.Decl}
    {ck0 ck1 ck2 ck3 ck4 ck5 ck7 ck8 : check.Checker} {before2 before3 : parse.Input} {t7 : term.Terms}
    {e7 : env.Environment} {checksIn : nbe.Store} (p1 : PackageCapture { inp with t } checksIn)
    (p2 : PackageCapture before2 ck1.en.s) (p3 : PackageCapture before3 ck3.en.s)
    (p4 : PackageCapture { before3 with t := t7, env := e7 } ck5.en.s)
    {depCtx : synthetic.Context} {declared checked out : parse.Input} {rulesChecks checksOut : nbe.Store}
    {without : alloc.vec.Vec env.Decl}
    (hi0 : inds.val[0]? = some i0)
    (hpl : term.Terms.param_levels inp.t (alloc.vec.Vec.deref i0.d.params) = Result.ok (levels, t))
    (hws : check.Checker.with_safety t inp.env p1.ctx p1.selected i0.d.params i0.d.unsafe_ = Result.ok ck0)
    (hfd : inductive.check_formers_and_domains ck0 inds ctors i0.params (alloc.vec.Vec.new U32) =
      Result.ok (.Ok (res, ils), ck1, params))
    (hrec : inductive.has_recursive_ctor ck1.en.t inp.env ctors (alloc.vec.Vec.deref names) = Result.ok recursive)
    (hdci : inductive.declare_checked_inductives { inp with t := ck1.en.t } inds ctors
      (alloc.vec.Vec.deref names) recursive res (alloc.vec.Vec.deref ils) = Result.ok (.Ok (), before2))
    (hc2 : check.Checker.continuing before2.t before2.env p2.ctx p2.selected i0.d.params i0.d.unsafe_
      ck1.en.locals ck1.en.local_binders = Result.ok ck2)
    (hcc : inductive.check_ctors ck2 ctors inds (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) res
      (alloc.vec.Vec.deref names) .Positive = Result.ok (.Ok (reflexive, shapes), ck3))
    (hdc : inductive.declare_constructors { before2 with t := ck3.en.t } ctors i0.params =
      Result.ok (.Ok (), before3))
    (hc4 : check.Checker.continuing before3.t before3.env p3.ctx p3.selected i0.d.params i0.d.unsafe_
      ck3.en.locals ck3.en.local_binders = Result.ok ck4)
    (heo : inductive.eliminates_only_into_prop ck4 inds ctors (alloc.vec.Vec.deref params) res = Result.ok (.Ok b, ck5))
    (hk : (if Slice.len inds = 1#usize then do
          let isZero ← universe.Terms.level_eq ck5.en.t res 0#u32
          if isZero then
            if Slice.len ctors = 1#usize then do
              let ctor ← Slice.index_usize ctors 0#usize
              Result.ok (ck5, decide (ctor.fields = 0#usize))
            else Result.ok (ck5, false)
          else Result.ok (ck5, false)
        else Result.ok (ck5, false)) = Result.ok (ck5, k))
    (hbr : (if b then Result.ok (ck5.en.t, before3.env, i0.d.params, 0#u32) else do
          let (freshName, nextEnv) ← inductive.fresh_universe before3.env (alloc.vec.Vec.deref i0.d.params)
          let recParams ← alloc.vec.Vec.insert i0.d.params 0#usize freshName
          let (elimLevel, nextTerms) ← term.Terms.level ck5.en.t (.Param freshName)
          Result.ok (nextTerms, nextEnv, recParams, elimLevel)) = Result.ok (t7, e7, recps, elim))
    (hws7 : check.Checker.with_safety t7 e7 p4.ctx p4.selected recps i0.d.unsafe_ = Result.ok ck7)
    (hrd : inductive.recursor_declarations ck7 inds ctors (alloc.vec.Vec.deref shapes) recnames
      (alloc.vec.Vec.deref recps) (alloc.vec.Vec.deref levels) k elim = Result.ok (.Ok decls, ck8))
    (hdep : parse.views.Input.context { before3 with t := ck8.en.t, env := e7 } = Result.ok depCtx)
    (hwr : inductive.without_rules (alloc.vec.Vec.deref decls) = Result.ok without)
    (hdcl : inductive.declare { before3 with t := ck8.en.t, env := e7 } (alloc.vec.Vec.deref without) =
      Result.ok (.Ok (), declared))
    (hcr : inductive.check_computation_rules declared ck8.en.s (alloc.vec.Vec.deref decls) =
      Result.ok (.Ok (), checked, rulesChecks))
    (hir : inductive.install_rules checked rulesChecks (alloc.vec.Vec.deref decls) = Result.ok (out, checksOut))
    -- the entry: a fresh capture, its verdict holders and its store at the captured context
    (T : CacheTrack inp inp)
    (holder : HolderOK inp.t inp.env checksIn.verdict_known checksIn.native)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (hst : StoreInv (staticWorld inp.t inp.env inp.context inp.context.known) G checksIn inp.env) :
    ∃ (G1 : Ghost) (Δ1 : Ctx) (ul : Lvl) (pqs : List (U32 × RawTerm)) (ds : List env.Decl)
      (G3 : Ghost) (Δ3 : Ctx) (G5 : Ghost) (Δ5 : Ctx) (G7 : Ghost) (Δ7 : Ctx),
      Inv (engineWorld ck1.en) G1 Δ1 ck1.en ∧ WorldExtends (staticWorld inp.t inp.env inp.context inp.context.known) (engineWorld ck1.en) ∧
      EnvOK ck1.en.t ck1.en.env ck1.en.context rows ∧
      (ck1.en.env = inp.env ∧ ck3.en.env.name_map = inp.env.name_map) ∧
      Δ1.params = i0.d.params.val ∧ Δ1.unsafe_ = i0.d.unsafe_ ∧ Δ1.partial_ = false ∧
      LvlEval (arenaCell ck1.en.t.u.levels) res ul ∧
      List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val) ∧
      List.Forall₂ (fun l p => arenaCell ck1.en.t.u.levels l.val = some (.Param p)) levels.val i0.d.params.val ∧
      (∀ ind ∈ inds.val, FormerCert (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params i0.params.val
        ind.d.ty (i0.params.val + ind.indices.val) ul) ∧
      (∀ S, NamesFresh (staticWorld inp.t inp.env inp.context inp.context.known) S → (∀ ind ∈ inds.val, RawNamed inp.t.scope ind.d.ty S) →
        ∀ s (hs : s < inds.val.length), ∃ xs, xs.length = i0.params.val + (inds.val[s]'hs).indices.val ∧
          FormerCertClean (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params (fun c => S c = false)
            (inds.val[s]'hs).d.ty i0.params.val xs ul ∧
          (∀ k (hk : k < xs.length) xi, termCell ck1.en.t.scope (xs[k]'hk).1.val = some (.Free xi) →
            ∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val → l.ty.Below 0 ∧ l.value = none) ∧
          ∀ k (hk : k < xs.length), BinderPolarity (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets
            (decide (s = 0)) i0.params.val k (xs[k]'hk)) ∧ GadgetsInv ck1.en.t rows ck1.gadgets ∧
      OpenedRun ck1.en.t.scope ck1.en.locals params.val pqs ∧
      ((∀ ind ∈ inds.val, RawLit inp.t.scope ind.d.ty) →
        (∀ n d, rows n = some d → ∀ root ∈ declRoots d, RawLit inp.t.scope root) →
        ∀ q ∈ pqs, ¬ RawHasLit strGate q.2) ∧ TeleScoped (fun _ => False) pqs ∧ ValueFree ck1.en.locals pqs ∧
      params.val.length = i0.params.val ∧
      (recursive = false → ∀ c ∈ ctors.val, ∀ raw, RawTermDenotes (termCell ck1.en.t.scope) c.d.ty raw →
        ∀ a ∈ piDoms raw, ¬ Occ (alloc.vec.Vec.deref names).val
          (inductive.literal_has_occ inp.env (Array.to_slice term.NAT_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = Result.ok true)
          (inductive.literal_has_occ inp.env (Array.to_slice term.STRING_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = Result.ok true) a) ∧
      (∀ i ∈ inds.val.take ils.val.length,
        i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name)) ∧
      List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds ∧
      ils.val.length = inds.val.length ∧
      (Inv (engineWorld ck3.en) G3 Δ3 ck3.en ∧ OuterOK (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) ck3.en ∧ ck3.en.context = p2.ctx ∧ ck3.en.known = p2.ctx.known ∧ ck3.en.env.names = ck1.en.env.names ∧ (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added)) ∧
      ((∀ (i : Nat) (text : Str) (o : Option U32), (knownTexts.map toStr)[i]? = some text →
          (knownOptions ck1.en.known)[i]? = some o → parse.views.Input.spelling inp text = Result.ok o) ∧
        (∀ (i : Nat) (text : Str) (o1 o3 : Option U32), (knownTexts.map toStr)[i]? = some text →
          (knownOptions ck1.en.known)[i]? = some o1 → (knownOptions ck3.en.known)[i]? = some o3 →
          o3 = o1 ∨ (o1 = none ∧ ∃ n ∈ ds.map (·.name), o3 = some n ∧ arenaCell inp.env.names n.val = some text)) ∧
        ∀ (i : Nat) (text : Str) (m : U32), (knownTexts.map toStr)[i]? = some text →
          (knownOptions ck3.en.known)[i]? = some (some m) →
          nameGet ck3.en.env text = Result.ok (some m) ∧ ((ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) m).isSome) ∧
      NameTablesOK ck3.en.env ∧
      LevelArenaWF ck3.en.t.u.levels ∧
      (p2.ctx = p1.ctx → WorldExtends (engineWorld ck1.en) (engineWorld ck3.en)) ∧
      WorldExtends (engineWorld ck1.en) (engineWorld { ck3.en with known := ck1.en.known }) ∧
      TermArenasExtend inp.t.scope ck1.en.t.scope ∧
      TermArenasExtend ck1.en.t.scope ck3.en.t.scope ∧
      ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels ∧
      Δ3.params = i0.d.params.val ∧ Δ3.unsafe_ = i0.d.unsafe_ ∧ Δ3.partial_ = false ∧
      List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = ck3.en.env ∧
        ck0.en.context = p2.ctx ∧
        CtorCert (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
          (engineWorld ck3.en) G3.locals Δ3 ck0 ck3 x inds (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels)
          ul .Positive sh) ctors.val shapes.val ∧
      Inv (engineWorld ck5.en) G5 Δ5 ck5.en ∧
      LevelArenaWF ck5.en.t.u.levels ∧
      (p3.ctx = p2.ctx → WorldExtends (engineWorld ck3.en) (engineWorld ck5.en)) ∧
      TermArenasExtend ck3.en.t.scope ck5.en.t.scope ∧
      ArenaExtends ck3.en.t.u.levels ck5.en.t.u.levels ∧
      Δ5.params = i0.d.params.val ∧ Δ5.unsafe_ = i0.d.unsafe_ ∧ Δ5.partial_ = false ∧
      (b = false → term.Terms.positive ck3.en.t res = Result.ok true ∨ (inds.val.length = 1 ∧ ctors.val = []) ∨
        (inds.val.length = 1 ∧ ∃ c0 rc, ctors.val = [c0] ∧
          RawTermDenotes (termCell ck3.en.t.scope) c0.d.ty rc ∧
          FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs)) ∧
      t7.scope = ck5.en.t.scope ∧ t7.instance_params = ck5.en.t.instance_params ∧
      ArenaExtends ck5.en.t.u.levels t7.u.levels ∧
      Inv (engineWorld ck7.en) G7 Δ7 ck7.en ∧ WorldExtends (engineWorld ck5.en) (engineWorld ck7.en) ∧
      OuterOK (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i0.params c)))
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))
        ck7.en ∧
      ck7.en.t = t7 ∧
      ck7.en.env = e7 ∧ ck7.en.context = p4.ctx ∧
      (b = true → e7 = ck5.en.env ∧ t7 = ck5.en.t) ∧
      (b = false → ∃ n, inductive.fresh_universe ck5.en.env (alloc.vec.Vec.deref i0.d.params) = Result.ok (n, e7) ∧
        term.Terms.level ck5.en.t (level_ast.Univ.Param n) = Result.ok (elim, t7)) ∧
      Δ7.params = recps.val ∧ (∀ i ∈ inds.val, i.d.ty.val < termLen ck7.en.t.scope) ∧
      (∀ i ∈ inds.val, RawScoped ck7.en.t.scope i.d.ty (fun _ => False)) ∧
      (∃ crs, List.Forall₂ (CtorRaw ck7.en.t.scope) (ctors.val.zip shapes.val) crs) ∧
      ctors.val.length = shapes.val.length ∧
      (k = true ↔ inds.val.length = 1 ∧ universe.Terms.level_eq ck5.en.t res 0#u32 = Result.ok true ∧
        ∃ c, ctors.val = [c] ∧ c.fields = 0#usize) ∧
      (b = true → elim = 0#u32 ∧ recps = i0.d.params) ∧
      (b = false → ∃ n, arenaCell ck7.en.t.u.levels elim.val = some (level_ast.Univ.Param n) ∧
        recps.val = n :: i0.d.params.val ∧ n ∉ i0.d.params.val) ∧
      StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
      res.val < arenaLen out.t.u.levels ∧
      TermArenasExtend inp.t.scope out.t.scope ∧ ArenaExtends inp.t.u.levels out.t.u.levels ∧
      TermArenasExtend ck5.en.t.scope out.t.scope ∧ ArenaExtends ck5.en.t.u.levels out.t.u.levels ∧
      TermArenasExtend ck8.en.t.scope out.t.scope ∧ ArenaExtends ck8.en.t.u.levels out.t.u.levels ∧
      ArenaExtends ck7.en.t.u.levels ck8.en.t.u.levels ∧
      ArenaExtends inp.env.names out.env.names ∧ NameTablesOK out.env ∧
      nbe.Known.new out.env ctx = nbe.Known.new inp.env ctx ∧
      (∀ W', NativeOK W' ⟨checksOut, out.env⟩ → StoreInv W' Ghost.init checksOut out.env) ∧
      (∀ d ∈ decls.val, RowOK out.t out.env d) ∧
      (∀ (n : U32) (d0 : env.Decl), rows n = some d0 → (decls.val.foldl
        (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (ctors.val.foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
            Function.update r c.d.name (some (ctorRow i0.params c)))
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            rows))) n = some d0) ∧
      EnvOK out.t out.env ctx (decls.val.foldl
        (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (ctors.val.foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
            Function.update r c.d.name (some (ctorRow i0.params c)))
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            rows))) ∧
      (∀ d ∈ decls.val, ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind) ∧
      (∀ (j : Nat) (hj : j < decls.val.length), recnames.val[j]? = some (decls.val[j]'hj).name) ∧
      VerdictsFrom checksOut checksIn inp.base_verdicts ∧
      IndexExtends inp.env.name_keys out.env.name_keys ∧
      out = { before3 with t := out.t, env := out.env, context := out.context, generations := out.generations } ∧
      ContextProgress out before3 ∧
      (∀ d ∈ decls.val, CountsBelow d) ∧
      SpellingAgrees { inp with t } p1.ctx ∧ SpellingAgrees before2 p2.ctx ∧
      SpellingAgrees before3 p3.ctx ∧ SpellingAgrees { before3 with t := t7, env := e7 } p4.ctx := by
  sorry

#print axioms generate_inner_ok
#print axioms ctorRaw_of_certs
#print axioms elim_universe_ok
#print axioms known_new_name_map

end Layered.Check
