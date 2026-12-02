import Layered.Check.GenerateInner
import Layered.Check.FreshEngine

/-!
# `generate_inner` End to End

`inductive.rs:generate_inner` on a block without nested occurrences, from the input's invariants.
The phases run on checkers built over the input; between phases the checker is taken apart, the
input's environment gains the block's rows, and the next checker continues from the earlier one's
store.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl} (hF : NativeAuthorizedFrame)

/-- The native-arithmetic authorization of a name persists when the terms and the environment grow. -/
def AuthorizedMono : Prop :=
  ∀ (t t' : term.Terms) (ev ev' : env.Environment) (rs rs' : U32 → Option env.Decl) (n : U32),
    ArenaExtends t.scope.nodes t'.scope.nodes → ArenaExtends t.u.levels t'.u.levels →
    EnvRows ev rs → EnvRows ev' rs' → (∀ m d, rs m = some d → rs' m = some d) →
    ArenaExtends ev.names ev'.names →
    native.authorized t ev synthetic.Context.LIVE n = ok true →
    native.authorized t' ev' synthetic.Context.LIVE n = ok true

include hF in
/-- The first phase of `generate_inner` (`inductive.rs:997-1020`): over the input with its universe
parameters interned, the type formers and the constructors' parameter domains are checked, and the
formers are declared. -/
theorem generate_phase1 {inp : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {kn : nbe.Known} {W : World} {G : Ghost}
    (hokI : StoreOK inp.t.u.levels inp.t.scope) (hlwI : LevelArenaWF inp.t.u.levels) (hinstI : InstOK inp.t)
    (hpinI : ∀ (k : Nat) (m : scope_backend.Meta), arenaCell inp.t.scope.«meta» k = some m → m.free.val = 0)
    (hEI : EnvOK inp.t inp.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new inp.env synthetic.Context.LIVE = ok kn) (hWI : WorldOf inp.t inp.env kn W)
    (hNatI : NatReservedOK W) (hPinI : PinD2StringFallback W) (hstI : StoreInv W G inp.checks inp.env)
    (hauth : AuthorizedMono) (hkstr : ∀ n, kn.string = some n → (W.decl n).isSome)
    (htys : ∀ i ∈ inds.val, i.d.ty.val < arenaLen inp.t.scope.nodes)
    (hctys : ∀ c ∈ ctors.val, c.d.ty.val < arenaLen inp.t.scope.nodes)
    (hfs : ∀ i ∈ inds.val, DeclFacts inp.t inp.env i.d)
    {i0 : inductive.Ind} (hi0 : inds.val[0]? = some i0)
    {levels : alloc.vec.Vec U32} {t : term.Terms}
    (hpl : term.Terms.param_levels inp.t (alloc.vec.Vec.deref i0.d.params) = ok (levels, t))
    {ck : check.Checker}
    (hws : check.Checker.with_safety t inp.env synthetic.Context.LIVE inp.checks i0.d.params i0.d.unsafe_ = ok ck)
    {res : U32} {ils : alloc.vec.Vec U32} {ck1 : check.Checker} {params : alloc.vec.Vec U32}
    (hfd : inductive.check_formers_and_domains ck inds ctors i0.params (alloc.vec.Vec.new U32) =
      ok (.Ok (res, ils), ck1, params))
    {names : alloc.vec.Vec U32}
    {recursive : Bool}
    (hrec : inductive.has_recursive_ctor ck1.en.t inp.env synthetic.Context.LIVE ctors
      (alloc.vec.Vec.deref names) = ok recursive)
    {inp1 : parse.Input}
    (hdci : inductive.declare_checked_inductives { inp with t := ck1.en.t, checks := ck1.en.s } inds ctors
      (alloc.vec.Vec.deref names) recursive res (alloc.vec.Vec.deref ils) = ok (.Ok (), inp1)) :
    ∃ (G1 : Ghost) (Δ1 : Ctx) (ul : Lvl) (ds : List env.Decl),
      Inv (engineWorld ck1.en) G1 Δ1 ck1.en ∧ OuterOK rows ck1.en ∧ WorldExtends W (engineWorld ck1.en) ∧
      ck1.en.env = inp.env ∧ ck1.en.context = synthetic.Context.LIVE ∧ ck1.en.known = kn ∧
      ck1.en.«meta».val = [] ∧ ArenaExtends inp.t.scope.nodes ck1.en.t.scope.nodes ∧
      ArenaExtends inp.t.u.levels ck1.en.t.u.levels ∧
      LvlEval (arenaCell ck1.en.t.u.levels) res ul ∧
      (∀ ind ∈ inds.val, FormerCert (engineWorld ck1.en) G1.locals Δ1 ck1.en params i0.params.val
        ind.d.ty (i0.params.val + ind.indices.val) ul) ∧
      (∃ pqs, OpenedRun ck1.en.t.scope.nodes ck1.en.locals params.val pqs) ∧ params.val.length = i0.params.val ∧
      (recursive = false → ∀ c ∈ ctors.val, ∀ raw, RawTermDenotes (arenaCell ck1.en.t.scope.nodes) c.d.ty raw →
        ∀ a ∈ piDoms raw, ¬ Occ (alloc.vec.Vec.deref names).val
          (inductive.literal_has_occ inp.env synthetic.Context.LIVE (Array.to_slice term.NAT_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = ok true)
          (inductive.literal_has_occ inp.env synthetic.Context.LIVE (Array.to_slice term.STRING_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = ok true) a) ∧
      inp1 = { inp with t := ck1.en.t, checks := ck1.en.s, env := inp1.env } ∧ inp1.env.names = inp.env.names ∧
      inp1.env.name_map = inp.env.name_map ∧ res.val < arenaLen ck1.en.t.u.levels ∧
      (∀ i ∈ inds.val.take ils.val.length,
        i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name)) ∧
      List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds ∧
      (∀ (n : U32) (d0 : env.Decl), rows n = some d0 →
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) n = some d0) ∧
      EnvOK ck1.en.t inp1.env synthetic.Context.LIVE (ds.foldl (fun r d => Function.update r d.name (some d)) rows) := by
  -- the universe parameters
  obtain ⟨hsc, hokT, hlwT, hinstT, hxLT⟩ := (terms_param_levels_steps hpl).ok hokI hlwI hinstI
  have hxNT : ArenaExtends inp.t.scope.nodes t.scope.nodes := by rw [hsc]; exact ArenaExtends.refl _
  have hET : EnvOK t inp.env synthetic.Context.LIVE rows :=
    hEI.grow hxNT hlwI.mem hlwT.mem hxLT
  -- the input's world as an engine
  obtain ⟨htc, hevc, hctxc, hknc, hnc, hmc, hlc⟩ := checker_with_safety_fields hws
  have hknc' : ck.en.known = kn := Result.ok_injective (hknc.symm.trans hKI)
  have hWM : engineWorld { ck.en with t := inp.t } = W := hWI _ rfl hevc hctxc hknc'
  obtain ⟨hoM, -⟩ := fresh_engine_outer (rows := rows) (en := { ck.en with t := inp.t }) rfl hevc hctxc hknc'
    hnc hmc hokI hlwI hinstI (fun _ => hpinI) hEI hKI hWI (fun _ _ => hNatI) hPinI
  obtain ⟨G0, Δ0, hinv0, ho0, hX0, -, -, hev0, hctx0, hkn0, -, hm0, -, -, -, -⟩ :=
    checker_with_safety_extends (rows := rows) (rows' := rows) (M := { ck.en with t := inp.t })
      (by rw [hWM]; change StoreInv W G inp.checks ck.en.env; rw [hevc]; exact hstI) hoM hws hokT hlwT hinstT (by rw [hsc]; exact hpinI) hET (fun _ _ h => h)
      hxNT hxLT (by change ArenaExtends ck.en.env.names inp.env.names; rw [hevc]; exact ArenaExtends.refl _)
      (by rw [hknc']; exact hKI)
      (fun n ha => hauth _ _ _ _ rows rows n hxNT hxLT hEI.table hEI.table (fun _ _ h => h) (ArenaExtends.refl _)
        (by simpa [hctxc, hevc] using ha))
      (fun n hn _ => by rw [hWM]; exact hkstr n (by simpa [hknc'] using hn))
      (by rw [hWM]; exact hNatI)
  rw [hWM] at hX0
  -- the type formers and the parameter domains
  obtain ⟨G1, ul, hq1, hres, hall, ⟨pqs, hrun⟩, hlen⟩ :=
    check_formers_and_domains_ok hF hinv0 ho0 hm0
      (fun i hi => lt_of_lt_of_le (htys i hi) (by rw [htc, hsc]))
      (fun c hc => lt_of_lt_of_le (hctys c hc) (by rw [htc, hsc]))
      (by simp [alloc.vec.Vec.new]) hfd res ils rfl
  simp only at hq1 hres hall hrun hlen
  have hX1 := hX0.trans hq1.wx
  have hev1 : ck1.en.env = inp.env := by rw [hq1.env, hev0]
  have hctx1 : ck1.en.context = synthetic.Context.LIVE := by rw [hq1.context, hctx0]
  have hkn1 : ck1.en.known = kn := by rw [hq1.known, hkn0, hknc']
  have hxN1 : ArenaExtends inp.t.scope.nodes ck1.en.t.scope.nodes := by
    have := hq1.xN; rw [htc] at this; exact hxNT.trans this
  have hxL1 : ArenaExtends inp.t.u.levels ck1.en.t.u.levels := by
    have := hq1.xL; rw [htc] at this; exact hxLT.trans this
  have hE1 : EnvOK ck1.en.t inp.env synthetic.Context.LIVE rows := by
    have := hq1.outer.env; rw [hev1, hctx1] at this; exact this
  -- the recursive constructors and the formers' rows
  have hnil : inds.val ≠ [] := by intro h; rw [h] at hi0; simp at hi0
  obtain ⟨hinp1, hn1, hm1, hres1, hcs, ds, hds, hsub, hE2⟩ := declare_checked_inductives_ok hdci hE1 hq1.outer.levels.mem hi0
    (fun i hi => by
      obtain ⟨⟨raw, hr, h0⟩, h2, h3⟩ := hfs i hi
      exact ⟨⟨raw, hr.mono hxN1, h0⟩, h2, h3⟩)
  refine ⟨G1, _, ul, ds, hq1.inv, hq1.outer, hX1, hev1, hctx1, hkn1, by rw [hq1.meta]; exact hm0, hxN1, hxL1,
    hres, hall, ⟨pqs, hrun⟩, hlen hnil, fun hrf => ?_, by rw [hinp1], hn1, hm1, hres1,
    by simpa [alloc.vec.Vec.deref] using hcs, by simpa [alloc.vec.Vec.deref] using hds, hsub, hE2⟩
  rw [hrf] at hrec
  exact has_recursive_ctor_false hq1.outer.store.terms.nodesWF hrec

#print axioms generate_phase1

include hF in
/-- The second phase of `generate_inner` (`inductive.rs:1020-1035`): a checker continuing from the first
phase's locals over the environment with the formers checks the constructors, which are declared. -/
theorem generate_phase2 (hEH : ExposeHeadPreservesHpin) {rows1 : U32 → Option env.Decl}
    {ck1 : check.Checker} {G1 : Ghost} {Δ1 : Ctx} {inp1 : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {params levels names : Slice U32} {np : Usize} {v : alloc.vec.Vec U32}
    {unsafe_ : Bool}
    (hinv1 : Inv (engineWorld ck1.en) G1 Δ1 ck1.en) (ho1 : OuterOK rows ck1.en)
    (hE1 : EnvOK ck1.en.t inp1.env synthetic.Context.LIVE rows1) (hsub1 : ∀ n d, rows n = some d → rows1 n = some d)
    (hn1 : inp1.env.names = ck1.en.env.names)
    (hkn1 : nbe.Known.new inp1.env synthetic.Context.LIVE = ok ck1.en.known)
    (hauth : AuthorizedMono) (hctx1 : ck1.en.context = synthetic.Context.LIVE)
    (hnat1 : NatReservedOK (engineWorld ck1.en))
    (hold : ∀ n, ck1.en.known.string = some n → ((engineWorld ck1.en).decl n).isSome)
    {ck2 : check.Checker}
    (hc2 : check.Checker.continuing ck1.en.t inp1.env synthetic.Context.LIVE ck1.en.s v unsafe_ ck1.en.locals
      ck1.en.local_binders = ok ck2)
    (hsafe : ∀ c ∈ ctors.val, c.d.unsafe_ = false)
    (hctys : ∀ c ∈ ctors.val, c.d.ty.val < arenaLen ck1.en.t.scope.nodes)
    {res : U32} {ul : Lvl} (hrl : LvlEval (arenaCell ck1.en.t.u.levels) res ul)
    {pqs : List (U32 × RawTerm)} (hps : OpenedRun ck1.en.t.scope.nodes ck1.en.locals params.val pqs)
    {refl : Bool} {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))} {ck3 : check.Checker}
    (hcc : inductive.check_ctors ck2 ctors inds params levels res names .Positive = ok (.Ok (refl, shapes), ck3))
    {inp2 : parse.Input}
    (hdc : inductive.declare_constructors { inp1 with t := ck3.en.t, checks := ck3.en.s } ctors np = ok (.Ok (), inp2))
    (hfs : ∀ c ∈ ctors.val, DeclFacts ck1.en.t inp1.env c.d ∧ c.fields.val ≤ 2 ^ 32) :
    ∃ (G3 : Ghost) (Δ2 : Ctx), Inv (engineWorld ck3.en) G3 Δ2 ck3.en ∧ OuterOK rows1 ck3.en ∧
      WorldExtends (engineWorld ck1.en) (engineWorld ck3.en) ∧ ck3.en.env = inp1.env ∧
      ck3.en.context = synthetic.Context.LIVE ∧ ck3.en.known = ck1.en.known ∧ ck3.en.«meta».val = [] ∧
      ArenaExtends ck1.en.t.scope.nodes ck3.en.t.scope.nodes ∧ ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels ∧
      (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added) ∧
      List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = inp1.env ∧
        ck0.en.context = synthetic.Context.LIVE ∧
        CtorCert rows1 (engineWorld ck3.en) G3.locals Δ2 ck0 ck3 x inds params levels ul .Positive sh)
        ctors.val shapes.val ∧
      inp2 = { inp1 with t := ck3.en.t, checks := ck3.en.s, env := inp2.env } ∧ inp2.env.names = inp1.env.names ∧
      inp2.env.name_map = inp1.env.name_map ∧
      (∀ (n : U32) (d : env.Decl), rows1 n = some d → (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow np c)))
          rows1) n = some d) ∧
      EnvOK ck3.en.t inp2.env synthetic.Context.LIVE (ctors.val.foldl
        (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow np c)))
          rows1) := by
  obtain ⟨G2, Δ2', hinv2, ho2, hX2, -, hloc2, -, ht2, hev2, hctx2, hm2, -⟩ :=
    phase_continuing (rows := rows) (rows' := rows1) hinv1 ho1 hE1 hsub1 (by rw [hn1]; exact ArenaExtends.refl _)
      hkn1 (fun n ha => hauth _ _ _ _ rows rows1 n (ArenaExtends.refl _) (ArenaExtends.refl _) ho1.env.table
        hE1.table hsub1 (by rw [hn1]; exact ArenaExtends.refl _) (by rw [← hctx1]; exact ha))
      hnat1 (fun n hn _ => hold n hn) hc2
  obtain ⟨G3, hq3, hm3, hcerts⟩ := check_ctors_ok hF hEH hcc
    (fun x hx => ⟨hsafe x hx, ho2.decodes (by rw [ht2]; exact hctys x hx)⟩) hinv2 ho2 hm2
    (by rw [ht2]; exact hrl) (by rw [ht2, hloc2]; exact hps)
  have hev3 : ck3.en.env = inp1.env := by rw [hq3.env, hev2]
  have hctx3 : ck3.en.context = synthetic.Context.LIVE := by rw [hq3.context, hctx2]
  have hE3 : EnvOK ck3.en.t inp1.env synthetic.Context.LIVE rows1 := by
    have := hq3.outer.env; rw [hev3, hctx3] at this; exact this
  have hxN3 : ArenaExtends ck1.en.t.scope.nodes ck3.en.t.scope.nodes := by
    have := hq3.xN; rw [ht2] at this; exact this
  have hxL3 : ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels := by
    have := hq3.xL; rw [ht2] at this; exact this
  obtain ⟨hinp2, hn2, hm2', hsub2, hE2⟩ := declare_constructors_ok hdc hE3 (fun c hc => by
    obtain ⟨⟨⟨raw, hr, h0⟩, h2, h3⟩, h4⟩ := hfs c hc
    exact ⟨⟨⟨raw, hr.mono hxN3, h0⟩, h2, h3⟩, h4⟩)
  obtain ⟨added, hadd⟩ := hq3.locals
  refine ⟨G3, Δ2', hq3.inv, hq3.outer, hX2.trans hq3.wx, hev3, hctx3, by rw [hq3.known]; exact hX2.known, hm3,
    hxN3, hxL3, ⟨added, by rw [hadd, hloc2]⟩,
    hcerts.imp fun _ _ ⟨ck0, he, hc, hcert⟩ => ⟨ck0, by rw [he, hev2], by rw [hc, hctx2], hcert⟩,
    by rw [hinp2], hn2, hm2', hsub2, hE2⟩

#print axioms generate_phase2

include hF in
/-- The third phase of `generate_inner` (`inductive.rs:1036-1048`): a checker continuing from the second
phase's locals over the environment with the constructors decides whether the family eliminates only
into `Prop`. -/
theorem generate_phase3 {rows1 rows2 : U32 → Option env.Decl} {ck3 : check.Checker} {G3 : Ghost} {Δ3 : Ctx}
    {ev2 : env.Environment} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {params : Slice U32}
    {v : alloc.vec.Vec U32} {unsafe_ : Bool}
    (hinv3 : Inv (engineWorld ck3.en) G3 Δ3 ck3.en) (ho3 : OuterOK rows1 ck3.en)
    (hE2 : EnvOK ck3.en.t ev2 synthetic.Context.LIVE rows2) (hsub2 : ∀ n d, rows1 n = some d → rows2 n = some d)
    (hn2 : ev2.names = ck3.en.env.names) (hkn2 : nbe.Known.new ev2 synthetic.Context.LIVE = ok ck3.en.known)
    (hauth : AuthorizedMono) (hctx3 : ck3.en.context = synthetic.Context.LIVE)
    (hnat3 : NatReservedOK (engineWorld ck3.en))
    (hold : ∀ n, ck3.en.known.string = some n → ((engineWorld ck3.en).decl n).isSome)
    {ck4 : check.Checker}
    (hc4 : check.Checker.continuing ck3.en.t ev2 synthetic.Context.LIVE ck3.en.s v unsafe_ ck3.en.locals
      ck3.en.local_binders = ok ck4)
    {res : U32} {b : Bool} {ck5 : check.Checker}
    (heo : inductive.eliminates_only_into_prop ck4 inds ctors params res = ok (.Ok b, ck5))
    (hctys : ∀ c ∈ ctors.val, c.d.ty.val < arenaLen ck3.en.t.scope.nodes)
    {pqs : List (U32 × RawTerm)} (hps : List.Forall₂ (VarOK ck3.en.t.scope.nodes ck3.en.locals) params.val pqs) :
    ∃ (G5 : Ghost) (Δ4 : Ctx), Inv (engineWorld ck5.en) G5 Δ4 ck5.en ∧ OuterOK rows2 ck5.en ∧
      WorldExtends (engineWorld ck3.en) (engineWorld ck5.en) ∧ ck5.en.env = ev2 ∧
      ck5.en.context = synthetic.Context.LIVE ∧ ck5.en.known = ck3.en.known ∧ ck5.en.«meta».val = [] ∧
      ArenaExtends ck3.en.t.scope.nodes ck5.en.t.scope.nodes ∧ ArenaExtends ck3.en.t.u.levels ck5.en.t.u.levels ∧
      (b = false → term.Terms.positive ck3.en.t res = ok true ∨ (inds.val.length = 1 ∧ ctors.val = []) ∨
        (inds.val.length = 1 ∧ ∃ c0 rc, ctors.val = [c0] ∧
          RawTermDenotes (arenaCell ck3.en.t.scope.nodes) c0.d.ty rc ∧
          FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ4 ck5.en rc params.val.length pqs)) := by
  obtain ⟨G4, Δ4, hinv4, ho4, hX4, -, hloc4, -, ht4, hev4, hctx4, hm4, -⟩ :=
    phase_continuing (rows := rows1) (rows' := rows2) hinv3 ho3 hE2 hsub2
      (by rw [hn2]; exact ArenaExtends.refl _) hkn2
      (fun n ha => hauth _ _ _ _ rows1 rows2 n (ArenaExtends.refl _) (ArenaExtends.refl _) ho3.env.table
        hE2.table hsub2 (by rw [hn2]; exact ArenaExtends.refl _) (by rw [← hctx3]; exact ha))
      hnat3 (fun n hn _ => hold n hn) hc4
  obtain ⟨G5, hq5, hb⟩ := eliminates_only_into_prop_ok hF heo hinv4 ho4 hm4
    (fun c hc => by rw [ht4]; exact hctys c hc) (by rw [ht4, hloc4]; exact hps)
  have hxN : ArenaExtends ck3.en.t.scope.nodes ck5.en.t.scope.nodes := by
    have := hq5.xN; rw [ht4] at this; exact this
  have hxL : ArenaExtends ck3.en.t.u.levels ck5.en.t.u.levels := by
    have := hq5.xL; rw [ht4] at this; exact this
  refine ⟨G5, Δ4, hq5.inv, hq5.outer, hX4.trans hq5.wx, by rw [hq5.env, hev4], by rw [hq5.context, hctx4],
    by rw [hq5.known]; exact hX4.known, by rw [hq5.«meta»]; exact hm4, hxN, hxL, fun hb0 => ?_⟩
  rcases hb hb0 with h | h | ⟨h1, c0, rc, hc0, hr, hf⟩
  · left; rw [ht4] at h; exact h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨h1, c0, rc, hc0, by rw [ht4] at hr; exact hr, hf⟩)

#print axioms generate_phase3

/-- A `Positive` telescope walk of `check_ctor` records shapes that each denote: a recursive field's
family handle denotes a raw term and its count is its index arity. -/
theorem ctorTele_shapes {nodes : Nat → Option expr_ast.Node} {W : World} {T : LocalTable} {Δ : Ctx}
    {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl} {inds : Slice inductive.Ind}
    {lvls : Slice U32}
    {s s'' : List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))} {e ef : U32}
    {xs : List U32} (h : CtorTele nodes (CtorStep rows W T Δ ckF np ps ul .Positive inds lvls) s e xs s'' ef) :
    ∀ rs, List.Forall₂ (ShapeDen ckF.en.t.scope.nodes) s.2.2.val rs →
      ∃ rs', List.Forall₂ (ShapeDen ckF.en.t.scope.nodes) s''.2.2.val rs' := by
  induction h with
  | stop => exact fun rs h => ⟨rs, h⟩
  | @pi s s' s'' e a b x ef xs hc hp ht ih =>
    intro rs hrs
    obtain ⟨ck0, q, ra, d, -, -, -, -, -, -, -, hP, hFd⟩ := hp
    by_cases hlt : s.1.length < np.val
    · obtain ⟨-, -, hsh, -⟩ := hP hlt
      exact ih rs (by rw [hsh]; exact hrs)
    · obtain ⟨-, -, -, -, -, hpos⟩ := hFd (Nat.le_of_not_lt hlt)
      obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, hsh⟩ := hpos rfl
      rcases hsh with ⟨-, hsh, -⟩ | ⟨fam, xs', i3, pps, rfam, -, hsh, -, -, -, hi3⟩
      · exact ih (rs ++ [none]) (by rw [hsh]; exact List.rel_append hrs (.cons trivial .nil))
      · exact ih (rs ++ [some (_, xs'.len.val)])
          (by rw [hsh]; exact List.rel_append hrs (.cons ⟨hi3, rfl⟩ .nil))

/-- The constructors' certificates of `check_ctors` and their types' raw terms give the raw
constructors `recursor_declarations` reads. -/
theorem ctorRaw_of_certs {W : World} {T : LocalTable} {Δ : Ctx} {ck' : check.Checker}
    {inds : Slice inductive.Ind} {params levels : Slice U32} {ul : Lvl} {Q : check.Checker → Prop} :
    ∀ {cs : List inductive.Ctor} {shs : List (alloc.vec.Vec (Option (U32 × Usize)))},
      List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, Q ck0 ∧
        CtorCert rows W T Δ ck0 ck' x inds params levels ul .Positive sh) cs shs →
      (∀ c ∈ cs, ∃ raw, RawTermDenotes (arenaCell ck'.en.t.scope.nodes) c.d.ty raw) →
      ∃ crs, List.Forall₂ (CtorRaw ck'.en.t.scope.nodes) (cs.zip shs) crs
  | _, _, .nil, _ => ⟨[], .nil⟩
  | c :: cs, sh :: shs, .cons ⟨_, _, _, _, _, _, _, _, _, _, _, _, hT, _⟩ t, hty => by
    obtain ⟨raw, hr⟩ := hty c List.mem_cons_self
    obtain ⟨rs, hrs⟩ := ctorTele_shapes hT [] .nil
    obtain ⟨crs, hcrs⟩ := ctorRaw_of_certs t fun c' hc' => hty c' (List.mem_cons_of_mem _ hc')
    exact ⟨(c, raw, rs) :: crs, .cons ⟨rfl, hr, hrs⟩ hcrs⟩

/-- The eliminator universe of a family that may eliminate into any sort (`inductive.rs:1049-1056`):
a fresh universe name, interned into the environment, and its level, interned into the term store. -/
theorem elim_universe_ok {rows' : U32 → Option env.Decl} {t t' : term.Terms} {ev ev' : env.Environment}
    {ps : Slice U32} {n elim : U32}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (hE : EnvOK t ev synthetic.Context.LIVE rows') (hfu : inductive.fresh_universe ev ps = ok (n, ev'))
    (hl : term.Terms.level t (level_ast.Univ.Param n) = ok (elim, t')) :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧ t'.scope = t.scope ∧
      ArenaExtends t.u.levels t'.u.levels ∧ arenaCell t'.u.levels elim.val = some (level_ast.Univ.Param n) ∧
      EnvOK t' ev' synthetic.Context.LIVE rows' ∧ ArenaExtends ev.names ev'.names := by
  obtain ⟨hk, hg, hkeep, hc⟩ := fresh_universe_interns hfu
  obtain ⟨ht', hok', hlw', hinst', hxL, hcell⟩ := terms_level_ok hok hlw hinst hl
  have hsc : t'.scope = t.scope := by rw [ht']
  refine ⟨hok', hlw', hinst', hsc, hxL, hcell, ?_, (hkeep hE.namesWF).2⟩
  exact (hE.intern hk hg hkeep hc).grow (by rw [hsc]; exact ArenaExtends.refl _) hlw.mem hlw'.mem hxL

/-- The fourth phase of `generate_inner` (`inductive.rs:1057-1060`): a fresh checker over the term store
and the environment with the eliminator universe, under the recursors' universe parameters. -/
theorem generate_phase4 {rows2 : U32 → Option env.Decl} {ck5 : check.Checker} {G5 : Ghost} {Δ5 : Ctx}
    {t7 : term.Terms} {e : env.Environment} {v1 : alloc.vec.Vec U32} {unsafe_ : Bool} {ck7 : check.Checker}
    (hinv5 : Inv (engineWorld ck5.en) G5 Δ5 ck5.en) (ho5 : OuterOK rows2 ck5.en)
    (hnat5 : NatReservedOK (engineWorld ck5.en))
    (hold5 : ∀ n, ck5.en.known.string = some n → ((engineWorld ck5.en).decl n).isSome)
    (hauth : AuthorizedMono) (hctx5 : ck5.en.context = synthetic.Context.LIVE)
    (hok7 : StoreOK t7.u.levels t7.scope) (hlw7 : LevelArenaWF t7.u.levels) (hinst7 : InstOK t7)
    (hpin7 : ∀ (k : Nat) (m : scope_backend.Meta), arenaCell t7.scope.«meta» k = some m → m.free.val = 0)
    (hE7 : EnvOK t7 e synthetic.Context.LIVE rows2)
    (hxN7 : ArenaExtends ck5.en.t.scope.nodes t7.scope.nodes) (hxL7 : ArenaExtends ck5.en.t.u.levels t7.u.levels)
    (hnames7 : ArenaExtends ck5.en.env.names e.names)
    (hkn7 : nbe.Known.new e synthetic.Context.LIVE = ok ck5.en.known)
    (hws : check.Checker.with_safety t7 e synthetic.Context.LIVE ck5.en.s v1 unsafe_ = ok ck7) :
    ∃ (G7 : Ghost) (Δ7 : Ctx), Inv (engineWorld ck7.en) G7 Δ7 ck7.en ∧ OuterOK rows2 ck7.en ∧
      WorldExtends (engineWorld ck5.en) (engineWorld ck7.en) ∧ StoreInv (engineWorld ck7.en) G7 ck7.en.s e ∧
      ck7.en.t = t7 ∧ ck7.en.env = e ∧ ck7.en.context = synthetic.Context.LIVE ∧ ck7.en.known = ck5.en.known ∧
      ck7.en.locals.val = [] ∧ ck7.en.«meta».val = [] ∧ Δ7.params = v1.val ∧ Δ7.unsafe_ = unsafe_ ∧
      Δ7.partial_ = false := by
  obtain ⟨G7, Δ7, hinv7, ho7, hX7, hst7, ht7, hev7, hctx7, hkn7', hloc7, hm7, hp7, hu7, hpa7, -⟩ :=
    checker_with_safety_extends hinv5.toStoreInv ho5 hws hok7 hlw7 hinst7 hpin7 hE7 (fun _ _ h => h) hxN7 hxL7
      hnames7 hkn7
      (fun n ha => hauth _ _ _ _ rows2 rows2 n hxN7 hxL7 ho5.env.table hE7.table (fun _ _ h => h) hnames7
        (by rw [← hctx5]; exact ha))
      (fun n hn _ => hold5 n hn) hnat5
  exact ⟨G7, Δ7, hinv7, ho7, hX7, hst7, ht7, hev7, hctx7, hkn7', hloc7, hm7, hp7, hu7, hpa7⟩

#print axioms generate_phase4

/-- The known constants of an environment depend only on its name map. -/
theorem known_new_name_map {ev ev' : env.Environment} (h : ev'.name_map = ev.name_map) (ctx : synthetic.Context) :
    nbe.Known.new ev' ctx = nbe.Known.new ev ctx := by
  have hc : ∀ text, synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev' text =
      synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev text := fun text => by
    unfold synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call env.Environment.impl.name_map
    rw [h]
  unfold nbe.Known.new synthetic.known nbe.Known.resolved
  simp only [hc]

/-- `inductive::check_computation_rules` (`inductive.rs:1742-1747`) changes only the term store and the
checking store, growing the term store and keeping its invariants. -/
def ComputationRulesFrame : Prop :=
  ∀ (inp inp' : parse.Input) (recs : Slice env.Decl),
    inductive.check_computation_rules inp recs = ok (.Ok (), inp') →
    StoreOK inp.t.u.levels inp.t.scope → LevelArenaWF inp.t.u.levels → InstOK inp.t →
    inp' = { inp with t := inp'.t, checks := inp'.checks } ∧ StoreOK inp'.t.u.levels inp'.t.scope ∧
      LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧ ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧
      ArenaExtends inp.t.u.levels inp'.t.u.levels

/-- An admissible row stays admissible over a larger term store and an environment with the same names. -/
theorem RowOK.mono {t t' : term.Terms} {ev ev' : env.Environment} {d : env.Decl} (h : RowOK t ev d)
    (hn : ArenaExtends t.scope.nodes t'.scope.nodes) (hlw : InMemoryArenaWF t.u.levels)
    (hlw' : InMemoryArenaWF t'.u.levels) (hl : ArenaExtends t.u.levels t'.u.levels) (hnm : ev'.names = ev.names) :
    RowOK t' ev' d := by
  obtain ⟨⟨r1, hr1, h1⟩, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨⟨r1, hr1.mono hn, h1⟩, fun val hints hk => ?_, fun np ni nm nmin rules k ind r hk hm => ?_,
    fun np ni ctors rec refl nst all res idx hk =>
      Nat.lt_of_lt_of_le (h4 np ni ctors rec refl nst all res idx hk) (arenaLen_le_of_extends hlw hlw' hl),
    h5, by rw [hnm]; exact h6, by rw [hnm]; exact h7, h8⟩
  · obtain ⟨r, hr, h0⟩ := h2 val hints hk
    exact ⟨r, hr.mono hn, h0⟩
  · obtain ⟨r', hr, h0⟩ := h3 np ni nm nmin rules k ind r hk hm
    exact ⟨r', hr.mono hn, h0⟩

theorem foldl_update_not_mem {n : U32} :
    ∀ (ds : List env.Decl) (r : U32 → Option env.Decl), n ∉ ds.map (·.name) →
      ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r n = r n
  | [], _, _ => rfl
  | d :: ds, r, hn => by
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    rw [List.foldl_cons, foldl_update_not_mem ds _ hn.2, Function.update_of_ne hn.1]

theorem foldl_update_congr :
    ∀ (ds : List env.Decl) (r r' : U32 → Option env.Decl), (∀ n, n ∉ ds.map (·.name) → r n = r' n) →
      ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r =
        ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r'
  | [], _, _, h => funext fun n => h n List.not_mem_nil
  | d :: ds, r, r', h => by
    rw [List.foldl_cons, List.foldl_cons]
    refine foldl_update_congr ds _ _ fun n hn => ?_
    by_cases hd : n = d.name
    · subst hd; simp only [Function.update_self]
    · rw [Function.update_of_ne hd, Function.update_of_ne hd]
      exact h n (by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hd, hn⟩)

theorem clearRules_name (d : env.Decl) : (clearRules d).name = d.name := by
  unfold clearRules; split <;> rfl

/-- Installing the full rows over their rule-free ones leaves the full rows. -/
theorem foldl_update_clearRules (ds : List env.Decl) (r : U32 → Option env.Decl) :
    ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        ((ds.map clearRules).foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r) =
      ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r :=
  foldl_update_congr ds _ _ fun n hn => foldl_update_not_mem _ r (by
    rw [List.map_map]; simpa only [Function.comp_def, clearRules_name] using hn)

/-- The last phase of `generate_inner` (`inductive.rs:1061-1072`): the generated recursors are declared
without their rules, the computation rules are checked, and the rules are installed, resetting the
checking store. -/
theorem generate_phase5 (hccr : ComputationRulesFrame) {rows2 : U32 → Option env.Decl} {inp2 : parse.Input}
    {t9 : term.Terms} {e : env.Environment} {s20 : nbe.Store} {decls : Slice env.Decl}
    {v2 : alloc.vec.Vec env.Decl} {inp3 inp4 inp5 : parse.Input}
    (hok9 : StoreOK t9.u.levels t9.scope) (hlw9 : LevelArenaWF t9.u.levels) (hinst9 : InstOK t9)
    (hE9 : EnvOK t9 e synthetic.Context.LIVE rows2) (hrows : ∀ d ∈ decls.val, RowOK t9 e d)
    (hwr : inductive.without_rules decls = ok v2)
    (hdc : inductive.declare { inp2 with t := t9, env := e, checks := s20 } (alloc.vec.Vec.deref v2) =
      ok (.Ok (), inp3))
    (hcr : inductive.check_computation_rules inp3 decls = ok (.Ok (), inp4))
    (hir : inductive.install_rules inp4 decls = ok inp5) :
    StoreOK inp5.t.u.levels inp5.t.scope ∧ LevelArenaWF inp5.t.u.levels ∧ InstOK inp5.t ∧
      ArenaExtends t9.scope.nodes inp5.t.scope.nodes ∧ ArenaExtends t9.u.levels inp5.t.u.levels ∧
      inp5.env.names = e.names ∧ inp5.env.name_map = e.name_map ∧ (∀ W, StoreInv W Ghost.init inp5.checks inp5.env) ∧
      EnvOK inp5.t inp5.env synthetic.Context.LIVE
        (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows2) := by
  have hv2 : (alloc.vec.Vec.deref v2).val = decls.val.map clearRules := by
    rw [← without_rules_val hwr]; simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  obtain ⟨hinp3, hn3, hm3, hE3⟩ := declare_ok hdc hE9 (fun d hd => by
    rw [hv2] at hd
    obtain ⟨d0, hd0, rfl⟩ := List.mem_map.mp hd
    exact (hrows d0 hd0).clear_rules)
  have ht3 : inp3.t = t9 := by rw [hinp3]
  obtain ⟨hinp4, hok4, hlw4, hinst4, hxN4, hxL4⟩ :=
    hccr inp3 inp4 decls hcr (by rw [ht3]; exact hok9) (by rw [ht3]; exact hlw9) (by rw [ht3]; exact hinst9)
  rw [ht3] at hxN4 hxL4
  have hev4 : inp4.env = inp3.env := by rw [hinp4]
  have hE4 : EnvOK inp4.t inp4.env synthetic.Context.LIVE
      ((alloc.vec.Vec.deref v2).val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows2) := by
    rw [hev4]; exact hE3.grow hxN4 hlw9.mem hlw4.mem hxL4
  obtain ⟨ht5, hn5, hm5, hst5, hE5⟩ := install_rules_ok hir hE4 (fun d hd =>
    (hrows d hd).mono hxN4 hlw9.mem hlw4.mem hxL4 (by rw [hev4, hn3]))
  have hfold := foldl_update_clearRules decls.val rows2
  rw [hv2, hfold] at hE5
  refine ⟨by rw [ht5]; exact hok4, by rw [ht5]; exact hlw4, by rw [ht5]; exact hinst4, by rw [ht5]; exact hxN4,
    by rw [ht5]; exact hxL4, by rw [hn5, hev4, hn3], by rw [hm5, hev4, hm3], fun W => (store_default_inv hst5).1, by rw [ht5]; exact hE5⟩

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
    {N : verified_arena.Arena expr_ast.Node} {Pv Mv Miv : List (U32 × RawTerm)} {P M Mi : List RawTerm}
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

end Layered.Check
