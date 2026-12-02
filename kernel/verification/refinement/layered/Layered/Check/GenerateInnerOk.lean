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
      res.val < arenaLen ck1.en.t.u.levels ∧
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
  obtain ⟨hinp1, hn1, hres1, hcs, ds, hds, hsub, hE2⟩ := declare_checked_inductives_ok hdci hE1 hq1.outer.levels.mem hi0
    (fun i hi => by
      obtain ⟨⟨raw, hr, h0⟩, h2, h3⟩ := hfs i hi
      exact ⟨⟨raw, hr.mono hxN1, h0⟩, h2, h3⟩)
  refine ⟨G1, _, ul, ds, hq1.inv, hq1.outer, hX1, hev1, hctx1, hkn1, by rw [hq1.meta]; exact hm0, hxN1, hxL1,
    hres, hall, ⟨pqs, hrun⟩, hlen hnil, fun hrf => ?_, by rw [hinp1], hn1, hres1,
    by simpa [alloc.vec.Vec.deref] using hcs, by simpa [alloc.vec.Vec.deref] using hds, hsub, hE2⟩
  rw [hrf] at hrec
  exact has_recursive_ctor_false hq1.outer.store.terms.nodesWF hrec

#print axioms generate_phase1

end Layered.Check
