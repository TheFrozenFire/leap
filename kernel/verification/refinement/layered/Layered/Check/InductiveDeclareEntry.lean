import Layered.Check.DeclareFrames
import Layered.Check.InductiveEndToEnd

/-!
# Per-call Entry Point for Inductive Declarations

Composes `declaration.Input.declare` on an inductive block (`declare_ok_dispatch_with`,
`inductive_add_typed_outer_eq`, `finish_package_ok`) with `inductive_add_typed_metalean_sound`.
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes)
open Metalean.Checker.Value (GenericProjOK HeadSpec quotHeadSpec KQuotKind)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check Layered.Builtins

namespace Layered.Check

/-- Splitting `declaration.Input.declare` on a fresh inductive block into `inductive.add_typed`
and `parse.Input.finish_package`, exporting the outer frame and checking-store invariants. -/
theorem inductive_declare_entry_ok
    {inp inp' : parse.Input} {block : declaration.InductiveBlock}
    (hNoMod : inp.views.current = none)
    (hFresh : declaration.identical.Input.identical_redeclaration inp (.Inductive block) = Result.ok (.Ok false))
    (h : declaration.Input.declare inp (.Inductive block) = Result.ok (.Ok (), inp')) :
    ∃ inp1 : parse.Input,
      inductive.add_typed inp block = Result.ok (.Ok (), inp1) ∧
      parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp') ∧
      inp'.t = inp1.t ∧
      inp'.env = inp1.env ∧
      InputOuterEq inp' inp ∧
      inp'.transaction_failed = false ∧
      inp'.context = inp1.context ∧
      inp'.generations = inp1.generations ∧
      inp'.context_reset = inp1.context_reset ∧
      inp'.checks.native = inp1.checks.native ∧
      inp'.checks.verdict_known = inp1.checks.verdict_known ∧
      (∀ W' ev', NativeOK W' ⟨inp'.checks, ev'⟩ → StoreInv W' Ghost.init inp'.checks ev') ∧
      (HolderOK inp1.t inp1.env inp1.checks.verdict_known inp1.checks.native →
        HolderOK inp'.t inp'.env inp'.checks.verdict_known inp'.checks.native) := by
  have hIF : ∀ inp1, declaration.Input.declare_inner inp (.Inductive block) = Result.ok (.Ok (), inp1) →
      inp1.views.current = none ∧ inp1.transaction_failed = inp.transaction_failed := by
    intro inp1 hdi
    unfold declaration.Input.declare_inner at hdi
    obtain ⟨rid, _, hdi⟩ := bind_eq_ok hdi
    cases rid with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective hdi)).1
    | Ok same =>
      cases same with
      | true =>
        simp only [↓reduceIte] at hdi
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hdi)
        exact ⟨hNoMod, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hdi
        obtain ⟨⟨_, inp0⟩, hadd, hfp⟩ := bind_eq_ok hdi
        obtain ⟨rfl, -, -, -, -, -, -, hvw, -, htf, -, -, -, -, -, -, -⟩ := finish_package_ok hfp
        have hO := inductive_add_typed_outer_eq hadd
        exact ⟨by rw [hvw, hO.2.2.2.2.1]; exact hNoMod, htf.trans hO.2.2.2.2.2.2.1⟩
  obtain ⟨_, htfOut, _, hCases⟩ := declare_ok_dispatch_with hIF h
  rcases hCases with ⟨hid, _⟩ | ⟨_, inp1, hadd, hfp⟩
  · rw [hFresh] at hid; cases Result.ok_injective hid
  · obtain ⟨-, htEq, hevEq, hjb, hpd, hpb, hst, hvw, htr, htf, hctx, hgenEq, hrst, hnat, hvk,
      hstOut, hholdOut⟩ := finish_package_ok hfp
    have hO := inductive_add_typed_outer_eq hadd
    have hO' : InputOuterEq inp' inp := by
      have hfpO : InputOuterEq inp' inp1 := by
        unfold parse.Input.finish_package at hfp
        obtain ⟨s, -, hfp⟩ := bind_eq_ok hfp
        obtain ⟨i, -, hfp⟩ := bind_eq_ok hfp
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hfp)
        exact InputOuterEq.refl _
      exact hfpO.trans hO
    exact ⟨inp1, hadd, hfp, htEq, hevEq, hO', htfOut, hctx, hgenEq, hrst, hnat, hvk, hstOut, hholdOut⟩

/-- Per-call entry-point soundness for `declaration.Input.declare` on a fresh safe inductive block,
composing `inductive_declare_entry_ok` with `inductive_add_typed_metalean_sound`. -/
theorem inductive_declare_entry_sound
    (hNP : NestedPassFrame) (hRA : RecursorNamesAuthFrame) (hbv : BuiltinsValidateFrame)
    (hccr : ComputationRulesFrame)
    {rows : U32 → Option env.Decl} {inp inp' : parse.Input} {block : declaration.InductiveBlock}
    {kn knOut : nbe.Known}
    (vf : VerifierFrame)
    (hokI : StoreOK inp.t.u.levels inp.t.scope)
    (hlwI : LevelArenaWF inp.t.u.levels)
    (hinstI : InstOK inp.t)
    (hntI : NameTablesOK inp.env)
    (hEI : EnvOK inp.t inp.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new inp.env synthetic.Context.LIVE = Result.ok kn)
    (cached : CachedContextOK inp)
    (hclosed : DeclsClosed inp.t inp.env)
    (unpacked : inp.env.name_map.flat = none)
    (hNoMod : inp.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.local = Result.ok 0#usize)
    (checks : HolderOK inp.t inp.env inp.checks.verdict_known inp.checks.native)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (guard : ∀ W' ev', NativeOK W' ⟨inp.checks, ev'⟩ → StoreInv W' Ghost.init inp.checks ev')
    (hSafeBlock : (∀ tyb ∈ block.types.val, tyb.unsafe_ = false) ∧
      (∀ tyb ∈ block.types.val, ∀ cb ∈ tyb.constructors.val, cb.unsafe_ = false))
    (hFresh : declaration.identical.Input.identical_redeclaration inp (.Inductive block) = Result.ok (.Ok false))
    (h : declaration.Input.declare inp (.Inductive block) = Result.ok (.Ok (), inp'))
    (hKOut : nbe.Known.new inp'.env synthetic.Context.LIVE = Result.ok knOut)
    {g₀ : GenContextC} {K₀ : U32 → Prop} {L₀ : LogicalWorld}
    (hL₀ : WorldAgreesC (staticWorld inp.t inp.env synthetic.Context.LIVE kn) g₀ K₀ L₀)
    (hL₀nd : L₀.nodes = arenaCell inp.t.scope.nodes)
    (hL₀src : L₀.srcLevels = arenaCell inp.t.u.levels) :
    ∃ inp1 : parse.Input,
      inductive.add_typed inp block = Result.ok (.Ok (), inp1) ∧
      parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp') ∧
      inp'.t = inp1.t ∧
      inp'.env = inp1.env ∧
      InputOuterEq inp' inp ∧
      inp'.transaction_failed = false ∧
      inp'.context = inp1.context ∧
      inp'.generations = inp1.generations ∧
      inp'.context_reset = inp1.context_reset ∧
      inp'.checks.native = inp1.checks.native ∧
      inp'.checks.verdict_known = inp1.checks.verdict_known ∧
      (∀ W' ev', NativeOK W' ⟨inp'.checks, ev'⟩ → StoreInv W' Ghost.init inp'.checks ev') ∧
      (HolderOK inp1.t inp1.env inp1.checks.verdict_known inp1.checks.native →
        HolderOK inp'.t inp'.env inp'.checks.verdict_known inp'.checks.native) ∧
      nbe.Known.new inp1.env synthetic.Context.LIVE = Result.ok knOut ∧
          ∃ (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
            (header : inductive.BlockHeader) (input1 recorded input3 : parse.Input)
            (recnames : alloc.vec.Vec U32) (nst1 : inductive.Nested) (inp2 out4 : parse.Input)
            (decls : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize) (res : U32)
            (ils : alloc.vec.Vec U32) (i0 : inductive.Ind),
            -- the block, its header and the check-block front:
            (inductive.check_block input1 inds ctors header .Generated = Result.ok (.Ok (), inp1) ∧
            (∀ ind ∈ inds.val, ∃ tyb ∈ block.types.val, IndFromBlock inp block.params tyb ind) ∧
            (∀ c ∈ ctors.val, ∃ tyb ∈ block.types.val, ∃ cb ∈ tyb.constructors.val,
              CtorFromBlock inp block.params tyb.signature.name cb c) ∧
            header.names.val = inds.val.map (·.d.name) ∧
            header.np.val < 2 ^ 32 ∧
            input1 = { inp with t := input1.t } ∧
            ArenaExtends inp.t.scope.nodes input1.t.scope.nodes ∧
            ArenaExtends inp.t.u.levels input1.t.u.levels ∧
            parse.Input.record_package_verdicts input1 = Result.ok recorded ∧ recorded.env = input1.env ∧
            arenaCell recorded.t.scope.nodes = arenaCell input1.t.scope.nodes ∧
            arenaCell recorded.t.u.levels = arenaCell input1.t.u.levels ∧
            inds.val[0]? = some i0 ∧
            (∀ i ∈ inds.val, TermClosed input1.t i.d.ty) ∧ (∀ c ∈ ctors.val, TermClosed input1.t c.d.ty) ∧
            (blockNames inds.val ctors.val ([])).Nodup ∧
            (∀ n ∈ blockNames inds.val ctors.val ([]), env.Environment.taken input1.env n = Result.ok false) ∧
            (∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = header.np ∧ i.d.params.val = header.ps.val ∧
              i.all.val = header.names.val) ∧
            (∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = header.ps.val ∧ c.params = header.np ∧
              ∀ raw, RawTermDenotes (arenaCell input1.t.scope.nodes) c.d.ty raw →
                Uniform header.names.val header.levels.val header.np.val
                  (inductive.literal_has_occ input1.env (Array.to_slice term.NAT_LITERAL_NAMES)
                    (alloc.vec.Vec.deref header.names) = Result.ok false)
                  (inductive.literal_has_occ input1.env (Array.to_slice term.STRING_LITERAL_NAMES)
                    (alloc.vec.Vec.deref header.names) = Result.ok false) 0 raw) ∧
            recnames.val.length = header.names.val.length ∧
            (∀ rn ∈ recnames.val, env.Environment.taken input3.env rn = Result.ok false ∧ rn ∉ header.names.val ∧
              ∀ c ∈ ctors.val, c.d.name ≠ rn) ∧
            input3.t = recorded.t ∧ input3.checks = recorded.checks ∧ ArenaExtends input1.env.names input3.env.names ∧
            EnvOK recorded.t input3.env synthetic.Context.LIVE rows ∧
            nbe.Known.new input3.env synthetic.Context.LIVE = Result.ok kn ∧
            CachedContextOK input3 ∧ input3.context_reset = false ∧
            input3.context_source = (input3.env.synthetic_installs, input3.views.current, input3.views.generation) ∧
            input3.env.name_map.flat = none ∧ input3.views.current = none ∧
            storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
              U32.Insts.Leap_kernelStorageStableHash input3.views.local = Result.ok 0#usize ∧
            HolderOK input3.t input3.env input3.checks.verdict_known input3.checks.native ∧
            HolderOK input3.t input3.env input3.base_verdicts.1 input3.base_verdicts.2 ∧
            NameTablesOK input3.env ∧ (∀ rn ∈ recnames.val, RecGood input3.env rn) ∧
            StoreOK input3.t.u.levels input3.t.scope ∧ LevelArenaWF input3.t.u.levels ∧ InstOK input3.t ∧
            ArenaExtends input1.t.scope.nodes input3.t.scope.nodes ∧ ArenaExtends input1.t.u.levels input3.t.u.levels ∧
            (∃ input1' : parse.Input, input1'.t = recorded.t ∧ input1'.env = input1.env ∧ input1'.checks = recorded.checks ∧
              inductive.reserved_recursor_names input1' (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3)) ∧
            inductive.generate_nested input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
              (alloc.vec.Vec.deref recnames) .Generated = Result.ok (.Ok (decls, recursive, reflexive, nested, res, ils), out4) ∧
            (∃ (nst : inductive.Nested) (inp1' : parse.Input),
              inductive.Nested.new input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) = Result.ok (.Ok nst, inp1') ∧
              inductive.Nested.replace_ctors nst inp1' = Result.ok (.Ok (), nst1, inp2))) ∧
            (nst1.mapping.val = [] → nested = 0#usize ∧
              inductive.generate_inner inp2 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
                (alloc.vec.Vec.deref recnames) = Result.ok (.Ok (decls, recursive, reflexive, res, ils), out4) ∧
                inp2 = { input3 with t := inp2.t, checks := inp2.checks } ∧
                ArenaExtends input3.t.scope.nodes inp2.t.scope.nodes ∧ ArenaExtends input3.t.u.levels inp2.t.u.levels ∧
                StoreOK inp2.t.u.levels inp2.t.scope ∧ LevelArenaWF inp2.t.u.levels ∧ InstOK inp2.t ∧
                HolderOK inp2.t input3.env inp2.checks.verdict_known inp2.checks.native ∧
                ∃ G', StoreInv (staticWorld inp2.t input3.env input3.context input3.context.known) G' inp2.checks
                  input3.env ∧

        ∃ (t : term.Terms) (levels params names recps : alloc.vec.Vec U32)
            (shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))) (elim : U32) (b k : Bool)
            (ck0 ck1 ck2 ck3 ck4 ck5 ck7 ck8 : check.Checker) (before2 before3 : parse.Input) (t7 : term.Terms)
            (e7 : env.Environment) (p1 : PackageCapture { inp2 with t }) (p2 : PackageCapture before2)
            (p3 : PackageCapture before3) (p4 : PackageCapture { p3.taken with t := t7, env := e7, checks := ck5.en.s })
            (depCtx : synthetic.Context) (depInput declared checked : parse.Input) (without : alloc.vec.Vec env.Decl)
            (known : nbe.Known),
            -- the run of `generate_inner` at its captured stages:
            (names.val = inds.val.map (·.d.name) ∧
            term.Terms.param_levels inp2.t (alloc.vec.Vec.deref i0.d.params) = Result.ok (levels, t) ∧
            check.Checker.with_safety p1.taken.t p1.taken.env p1.ctx p1.selected i0.d.params i0.d.unsafe_ = Result.ok ck0 ∧
            inductive.check_formers_and_domains ck0 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) i0.params (alloc.vec.Vec.new U32) =
              Result.ok (.Ok (res, ils), ck1, params) ∧
            inductive.has_recursive_ctor ck1.en.t p1.taken.env (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref names) = Result.ok recursive ∧
            inductive.declare_checked_inductives { p1.taken with t := ck1.en.t, checks := ck1.en.s } (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
              (alloc.vec.Vec.deref names) recursive res (alloc.vec.Vec.deref ils) = Result.ok (.Ok (), before2) ∧
            check.Checker.continuing p2.taken.t p2.taken.env p2.ctx p2.selected i0.d.params i0.d.unsafe_
              ck1.en.locals ck1.en.local_binders = Result.ok ck2 ∧
            inductive.check_ctors ck2 (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) res
              (alloc.vec.Vec.deref names) .Positive = Result.ok (.Ok (reflexive, shapes), ck3) ∧
            inductive.declare_constructors { p2.taken with t := ck3.en.t, checks := ck3.en.s } (alloc.vec.Vec.deref ctors) i0.params =
              Result.ok (.Ok (), before3) ∧
            check.Checker.continuing p3.taken.t p3.taken.env p3.ctx p3.selected i0.d.params i0.d.unsafe_
              ck3.en.locals ck3.en.local_binders = Result.ok ck4 ∧
            inductive.eliminates_only_into_prop ck4 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref params) res = Result.ok (.Ok b, ck5) ∧
            (if Slice.len (alloc.vec.Vec.deref inds) = 1#usize then do
                  let isZero ← universe.Terms.level_eq ck5.en.t res 0#u32
                  if isZero then
                    if Slice.len (alloc.vec.Vec.deref ctors) = 1#usize then do
                      let ctor ← Slice.index_usize (alloc.vec.Vec.deref ctors) 0#usize
                      Result.ok (ck5, decide (ctor.fields = 0#usize))
                    else Result.ok (ck5, false)
                  else Result.ok (ck5, false)
                else Result.ok (ck5, false)) = Result.ok (ck5, k) ∧
            (if b then Result.ok (ck5.en.t, p3.taken.env, i0.d.params, 0#u32) else do
                  let (freshName, nextEnv) ← inductive.fresh_universe p3.taken.env (alloc.vec.Vec.deref i0.d.params)
                  let recParams ← alloc.vec.Vec.insert i0.d.params 0#usize freshName
                  let (elimLevel, nextTerms) ← term.Terms.level ck5.en.t (.Param freshName)
                  Result.ok (nextTerms, nextEnv, recParams, elimLevel)) = Result.ok (t7, e7, recps, elim) ∧
            check.Checker.with_safety p4.taken.t p4.taken.env p4.ctx p4.selected recps i0.d.unsafe_ = Result.ok ck7 ∧
            inductive.recursor_declarations ck7 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref shapes) (alloc.vec.Vec.deref recnames)
              (alloc.vec.Vec.deref recps) (alloc.vec.Vec.deref levels) k elim = Result.ok (.Ok decls, ck8) ∧
            parse.views.Input.context { p4.taken with t := ck8.en.t, checks := ck8.en.s } = Result.ok (depCtx, depInput) ∧
            synthetic.Context.impl.known depCtx = Result.ok known ∧
            inductive.dependencies.check depInput known (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
              (alloc.vec.Vec.deref decls) = Result.ok (.Ok ()) ∧
            inductive.without_rules (alloc.vec.Vec.deref decls) = Result.ok without ∧
            inductive.declare depInput (alloc.vec.Vec.deref without) = Result.ok (.Ok (), declared) ∧
            inductive.check_computation_rules declared (alloc.vec.Vec.deref decls) = Result.ok (.Ok (), checked) ∧
            inductive.install_rules checked (alloc.vec.Vec.deref decls) = Result.ok out4) ∧
        ∃ (G1 : Ghost) (Δ1 : Ctx) (ul : Lvl) (pqs : List (U32 × RawTerm)) (ds : List env.Decl)
            (G3 : Ghost) (Δ3 : Ctx) (G5 : Ghost) (Δ5 : Ctx) (G7 : Ghost) (Δ7 : Ctx),
            -- the certificates of `generate_inner_ok`:
            (Inv (engineWorld ck1.en) G1 Δ1 ck1.en ∧ WorldExtends (staticWorld inp2.t inp2.env inp2.context inp2.context.known) (engineWorld ck1.en) ∧
            EnvOK ck1.en.t ck1.en.env ck1.en.context rows ∧
            (ck1.en.env = inp2.env ∧ ck3.en.env.name_map = inp2.env.name_map) ∧
            Δ1.params = i0.d.params.val ∧ Δ1.unsafe_ = i0.d.unsafe_ ∧ Δ1.partial_ = false ∧
            LvlEval (arenaCell ck1.en.t.u.levels) res ul ∧
            List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val) ∧
            List.Forall₂ (fun l p => arenaCell ck1.en.t.u.levels l.val = some (.Param p)) levels.val i0.d.params.val ∧
            (∀ ind ∈ inds.val, FormerCert (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params i0.params.val
              ind.d.ty (i0.params.val + ind.indices.val) ul) ∧
            (∀ S, NamesFresh (engineWorld ck1.en) S →
              (∀ ind ∈ inds.val, ∀ c, CTermNames (engineWorld ck1.en).node ind.d.ty c → S c = false) →
              ∀ (s : Fin inds.val.length),
              ∃ xs, xs.length = i0.params.val + (inds.val[s.val]'s.isLt).indices.val ∧
                FormerCertClean (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params (fun c => S c = false)
                  (inds.val[s.val]'s.isLt).d.ty i0.params.val xs ul ∧
                (∀ k (hk : k < xs.length) xi, arenaCell ck1.en.t.scope.nodes (xs[k]'hk).1.val = some (.Free xi) →
                  ∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val → l.ty.Below 0 ∧ l.value = none) ∧
                ∀ k (hk : k < xs.length), BinderPolarity (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets
                  (decide (s.val = 0)) i0.params.val k (xs[k]'hk)) ∧
            (∀ (s : Fin inds.val.length),
              ∀ i, ¬ CTermFrees (engineWorld ck1.en).node (inds.val[s.val]'s.isLt).d.ty i) ∧
            GadgetsInv ck1.en.t rows ck1.gadgets ∧
            OpenedRun ck1.en.t.scope.nodes ck1.en.locals params.val pqs ∧ params.val.length = i0.params.val ∧
            (recursive = false → ∀ c ∈ ctors.val, ∀ raw, RawTermDenotes (arenaCell ck1.en.t.scope.nodes) c.d.ty raw →
              ∀ a ∈ piDoms raw, ¬ Occ (alloc.vec.Vec.deref names).val
                (inductive.literal_has_occ inp2.env (Array.to_slice term.NAT_LITERAL_NAMES)
                  (alloc.vec.Vec.deref names) = Result.ok true)
                (inductive.literal_has_occ inp2.env (Array.to_slice term.STRING_LITERAL_NAMES)
                  (alloc.vec.Vec.deref names) = Result.ok true) a) ∧
            (∀ i ∈ inds.val.take ils.val.length,
              i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name)) ∧
            List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds ∧
            ils.val.length = inds.val.length ∧
            (Inv (engineWorld ck3.en) G3 Δ3 ck3.en ∧ OuterOK (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) ck3.en ∧ ck3.en.context = p2.ctx ∧ ck3.en.known = p2.ctx.known ∧ ck3.en.env.names = ck1.en.env.names ∧ (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added)) ∧
            LevelArenaWF ck3.en.t.u.levels ∧
            (p2.ctx = p1.ctx → WorldExtends (engineWorld ck1.en) (engineWorld ck3.en)) ∧
            ArenaExtends ck1.en.t.scope.nodes ck3.en.t.scope.nodes ∧
            ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels ∧
            Δ3.params = i0.d.params.val ∧ Δ3.unsafe_ = i0.d.unsafe_ ∧ Δ3.partial_ = false ∧
            List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = ck3.en.env ∧
              ck0.en.context = p2.ctx ∧
              CtorCert (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
                (engineWorld ck3.en) G3.locals Δ3 ck0 ck3 x (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels)
                ul .Positive sh) ctors.val shapes.val ∧
            Inv (engineWorld ck5.en) G5 Δ5 ck5.en ∧
            LevelArenaWF ck5.en.t.u.levels ∧
            (p3.ctx = p2.ctx → WorldExtends (engineWorld ck3.en) (engineWorld ck5.en)) ∧
            ArenaExtends ck3.en.t.scope.nodes ck5.en.t.scope.nodes ∧
            ArenaExtends ck3.en.t.u.levels ck5.en.t.u.levels ∧
            Δ5.params = i0.d.params.val ∧ Δ5.unsafe_ = i0.d.unsafe_ ∧ Δ5.partial_ = false ∧
            (b = false → term.Terms.positive ck3.en.t res = Result.ok true ∨ (inds.val.length = 1 ∧ ctors.val = []) ∨
              (inds.val.length = 1 ∧ ∃ c0 rc, ctors.val = [c0] ∧
                RawTermDenotes (arenaCell ck3.en.t.scope.nodes) c0.d.ty rc ∧
                FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs)) ∧
            t7.scope = ck5.en.t.scope ∧ t7.instance_params = ck5.en.t.instance_params ∧
            ArenaExtends ck5.en.t.u.levels t7.u.levels ∧
            Inv (engineWorld ck7.en) G7 Δ7 ck7.en ∧ WorldExtends (engineWorld ck5.en) (engineWorld ck7.en) ∧
            OuterOK (ctors.val.foldl
              (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i0.params c)))
              (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))
              ck7.en) ∧
            (ck7.en.«meta».val = [] ∧ ck7.en.t = t7 ∧
            ck7.en.env = e7 ∧ ck7.en.context = p4.ctx ∧
            (b = true → e7 = ck5.en.env ∧ t7 = ck5.en.t) ∧
            (b = false → ∃ n, inductive.fresh_universe ck5.en.env (alloc.vec.Vec.deref i0.d.params) = Result.ok (n, e7) ∧
              term.Terms.level ck5.en.t (level_ast.Univ.Param n) = Result.ok (elim, t7)) ∧
            Δ7.params = recps.val ∧ (∀ i ∈ inds.val, i.d.ty.val < arenaLen ck7.en.t.scope.nodes) ∧
            (∀ i ∈ inds.val, RawScoped ck7.en.t.scope.nodes i.d.ty (fun _ => False)) ∧
            (∃ crs, List.Forall₂ (CtorRaw ck7.en.t.scope.nodes) (ctors.val.zip shapes.val) crs) ∧
            ctors.val.length = shapes.val.length ∧
            (k = true ↔ inds.val.length = 1 ∧ universe.Terms.level_eq ck5.en.t res 0#u32 = Result.ok true ∧
              ∃ c, ctors.val = [c] ∧ c.fields = 0#usize) ∧
            (b = true → elim = 0#u32 ∧ recps = i0.d.params) ∧
            (b = false → ∃ n, arenaCell ck7.en.t.u.levels elim.val = some (level_ast.Univ.Param n) ∧
              recps.val = n :: i0.d.params.val ∧ n ∉ i0.d.params.val) ∧
            StoreOK out4.t.u.levels out4.t.scope ∧ LevelArenaWF out4.t.u.levels ∧ InstOK out4.t ∧
            res.val < arenaLen out4.t.u.levels ∧
            ArenaExtends inp2.t.scope.nodes out4.t.scope.nodes ∧ ArenaExtends inp2.t.u.levels out4.t.u.levels ∧
            ArenaExtends ck5.en.t.scope.nodes out4.t.scope.nodes ∧ ArenaExtends ck5.en.t.u.levels out4.t.u.levels ∧
            ArenaExtends ck8.en.t.scope.nodes out4.t.scope.nodes ∧ ArenaExtends ck8.en.t.u.levels out4.t.u.levels ∧
            ArenaExtends ck7.en.t.u.levels ck8.en.t.u.levels ∧
            ArenaExtends inp2.env.names out4.env.names ∧ NameTablesOK out4.env ∧
            nbe.Known.new out4.env synthetic.Context.LIVE = nbe.Known.new inp2.env synthetic.Context.LIVE ∧
            (∀ W', NativeOK W' ⟨out4.checks, out4.env⟩ → StoreInv W' Ghost.init out4.checks out4.env) ∧
            (∀ d ∈ decls.val, RowOK out4.t out4.env d) ∧
            (∀ (n : U32) (d0 : env.Decl), rows n = some d0 → (decls.val.foldl
              (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
              (ctors.val.foldl
                (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                  Function.update r c.d.name (some (ctorRow i0.params c)))
                (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                  rows))) n = some d0) ∧
            EnvOK out4.t out4.env synthetic.Context.LIVE (decls.val.foldl
              (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
              (ctors.val.foldl
                (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                  Function.update r c.d.name (some (ctorRow i0.params c)))
                (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                  rows))) ∧
            (∀ d ∈ decls.val, ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind) ∧
            (∀ (j : Nat) (hj : j < decls.val.length), recnames.val[j]? = some (decls.val[j]'hj).name) ∧
            VerdictsFrom out4.checks inp2.checks inp2.base_verdicts ∧
            IndexExtends inp2.env.name_keys out4.env.name_keys ∧
            out4 = { depInput with
              t := out4.t
              env := out4.env
              checks := out4.checks
              context := out4.context
              context_source := out4.context_source
              context_reset := out4.context_reset
              generations := out4.generations }) ∧
            (∃ (selfRec : inductive.Recursors) (Pv Mv Miv : List (U32 × RawTerm))
                (Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec))
                (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))),
              selfRec.names = recnames.slice ∧ selfRec.universes = recps.slice ∧ selfRec.k = k ∧
              RecDeclCerts rows ds ck5 ck7 ck8 selfRec out4.t.scope.nodes out4.t.u.levels Δ7 inds.val ctors.val i0
                (alloc.vec.Vec.deref levels) elim Pv Mv Miv Rs Is ∧
              List.Forall₂ (DeclOut selfRec inds.val ck8.en.t.scope.nodes Pv Mv Miv
                (Pv.map fun q => RawTerm.free q.1) (Mv.map fun q => RawTerm.free q.1)
                (Miv.map fun q => RawTerm.free q.1) Rs Is i0.params (Slice.len inds.slice) k)
                decls.val (inds.val.zipIdx 0) ∧
                      (∃ dsMeta,
                          let rows4 := decls.val.foldl
                            (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                            (ctors.val.foldl
                              (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                                Function.update r c.d.name (some (ctorRow i0.params c)))
                              (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))
                          let rowsFinal := dsMeta.foldl
                            (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows4
                          (DepClosed inp → DepClosed inp1 ∧ inp1.recording_deps = inp.recording_deps ∧
                            (inp.recording_deps = false → inp1.dep_graph.owner = inp.dep_graph.owner)) ∧
                          List.Forall₂ (MetaRow recursive reflexive 0#usize res) (inds.val.zip ils.val) dsMeta ∧
                          StoreOK inp1.t.u.levels inp1.t.scope ∧ LevelArenaWF inp1.t.u.levels ∧ InstOK inp1.t ∧
                          NameTablesOK inp1.env ∧
                          ArenaExtends inp.t.scope.nodes inp1.t.scope.nodes ∧
                          ArenaExtends inp.t.u.levels inp1.t.u.levels ∧
                          ArenaExtends inp.env.names inp1.env.names ∧
                          ArenaExtends out4.t.scope.nodes inp1.t.scope.nodes ∧
                          ArenaExtends out4.t.u.levels inp1.t.u.levels ∧
                          (inp1.checks = out4.checks ∧
                            nbe.Known.new inp1.env synthetic.Context.LIVE = nbe.Known.new inp.env synthetic.Context.LIVE) ∧
                          (∀ W', NativeOK W' ⟨inp1.checks, inp1.env⟩ → StoreInv W' Ghost.init inp1.checks inp1.env) ∧
                          HolderOK inp1.t inp1.env inp1.checks.verdict_known inp1.checks.native ∧
                          EnvOK inp1.t inp1.env synthetic.Context.LIVE rowsFinal ∧
                          (∀ n, n ∈ blockNames inds.val ctors.val ([]) ∨ n ∈ decls.val.map (·.name) →
                            ∃ d, rowsFinal n = some d ∧
                              (∀ text, arenaCell inp1.env.names n.val = some text → text ∈ reservedTexts →
                                d.unsafe_ = false ∧ d.«partial» = false) ∧
                              ∃ (t t' : term.Terms) (ctx : synthetic.Context),
                                builtins.validate t inp1.env ctx d = Result.ok (.Ok (), t')) ∧
                          nbe.Known.new inp1.env synthetic.Context.LIVE = Result.ok knOut ∧
                          ∀ {g₁ g_ck1 : GenContextC} {K₁ : U32 → Prop}
                            (hnd0 : i0.d.params.val.Nodup),
                            GenKnownMatch (engineWorld ck1.en) g_ck1 →
                            WorldAgreesC (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ)
                              (LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
                                (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false) →
                            (∀ ind ∈ inds.val, ∀ c, CTermNames (engineWorld ck1.en).node ind.d.ty c →
                              CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c) →
                            ∀ {ι : IndSig} (I : Inductive L₀.ζ ι)
                              (h0 : ι.nnested = 0)
                              (hnsorts : ι.nsorts = inds.val.length)
                              (hnparams : ι.nparams = i0.params.val)
                              (hnlevels : ι.nlevels = i0.d.params.val.length)
                              (hnindices : ∀ s : Fin ι.nsorts, ι.nindices s = (inds.val[s.val]'(hnsorts ▸ s.isLt)).indices.val),
                            Fin.sum ι.nctors = ctors.val.length →
                            (inds.val.length = 1 → ctors.val = [] → ∀ s : Fin ι.nsorts, ι.nctors s = 0) →
                            (∀ (h0' : 0 < ι.nsorts) (c : inductive.Ctor),
                              inds.val.length = 1 → ctors.val = [c] →
                              ι.nctors ⟨0, h0'⟩ = 1 ∧
                                ∀ hc0 : 0 < ι.nctors ⟨0, h0'⟩, ι.allCtorArity (.inl ⟨0, h0'⟩) ⟨0, hc0⟩ = c.fields.val) →
                            (∀ c0 rc, b = false → inds.val.length = 1 → ctors.val = [c0] →
                              RawTermDenotes (arenaCell ck3.en.t.scope.nodes) c0.d.ty rc →
                              FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs →
                              (∀ s : Fin ι.nsorts, ι.nctors s ≤ 1) ∧
                              (∀ s c (f : Fin (ι.ctors s c).nfields),
                                ((I.ctors s c).ordinary f).level = .zero ∨
                                  ∃ i, ((I.ctors s c).targetIndices i).isVar = some (ι.nparams + f.val)) ∧
                              (∀ s c (_ : Fin (ι.ctors s c).nrecFields), I.level = .zero)) →
                            (∀ (Δ_params₀ : Metalean.Ctx L₀.ζ i0.d.params.val.length 0 i0.params.val)
                                (lv₀ : Level i0.d.params.val.length),
                                TeleWF L₀.E (fun _ => True) .nil Δ_params₀ →
                                LvlDenotes i0.d.params.val ul lv₀ →
                                (∀ (s : Fin inds.val.length),
                                  ∃ (Δ_idx : Metalean.Ctx L₀.ζ i0.d.params.val.length i0.params.val
                                      (i0.params.val + (inds.val[s.val]'s.isLt).indices.val))
                                    (ty' : Expr L₀.ζ i0.d.params.val.length 0),
                                    TeleWF L₀.E (fun _ => True) Δ_params₀ Δ_idx ∧
                                    ExprDenotes L₀.E .all L₀.B (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels)
                                      i0.d.params.val hnd0 .nil (fun _ => none) (inds.val[s.val]'s.isLt).d.ty ty' ∧
                                    ExprProjTeleOK L₀.E L₀.B (arenaCell ck1.en.t.scope.nodes) (inds.val[s.val]'s.isLt).d.ty ty' ∧
                                    (L₀.E[.nil] ⊢ ty' ≡ (Δ_params₀ ++ Δ_idx).pi (.sort lv₀) typ)) →
                                (∀ ν, (hnlevels ▸ I.level).eval ν = lv₀.eval ν) ∧
                                CtxEquiv L₀.E Δ_params₀ (hnlevels ▸ hnparams ▸ I.params) ∧
                                (∀ (s : Fin ι.nsorts),
                                  let s' : Fin inds.val.length := ⟨s.val, hnsorts ▸ s.isLt⟩
                                  ∀ (Δ_idx : Metalean.Ctx L₀.ζ i0.d.params.val.length i0.params.val
                                      (i0.params.val + (inds.val[s'.val]'s'.isLt).indices.val))
                                    (ty' : Expr L₀.ζ i0.d.params.val.length 0),
                                    TeleWF L₀.E (fun _ => True) Δ_params₀ Δ_idx →
                                    ExprDenotes L₀.E .all L₀.B (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels)
                                      i0.d.params.val hnd0 .nil (fun _ => none) (inds.val[s'.val]'s'.isLt).d.ty ty' →
                                    (L₀.E[.nil] ⊢ ty' ≡ (Δ_params₀ ++ Δ_idx).pi (.sort lv₀) typ) →
                                    CtxEquiv L₀.E (Δ_params₀ ++ Δ_idx)
                                      (hnlevels ▸ (by rw [hnparams, hnindices s] :
                                        ι.nparams + ι.nindices s = i0.params.val + (inds.val[s'.val]'s'.isLt).indices.val) ▸
                                        (I.params ++ I.indices s)) ∧
                                    TeleWF L₀.E (fun _ => True) I.params (I.indices s))) →
                            BlockNamesFresh (engineWorld ck1.en) (fun c => ∃ occ, L₀.B.resolve c = some occ) inds.val →
                            (∀ m occ, L₀.B.resolve m = some occ → (engineWorld ck3.en).authorized m →
                              (engineWorld ck1.en).authorized m) →
                            (∀ ct ∈ ctors.val, ∀ c, CTermNames (engineWorld ck3.en).node ct.d.ty c →
                              CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c ∨
                                c ∈ inds.val.map (·.d.name)) →
                            (∀ ct ∈ ctors.val, ∃ rc, RawTermDenotes (arenaCell ck3.en.t.scope.nodes) ct.d.ty rc ∧
                              rc.maxBound = 0 ∧ rc.freeBound = 0) →
                            CtorsOrdMatch L₀.B ck3 G3.locals Δ3 i0.d.params.val hnd0 I hnlevels i0.params.val ctors.val shapes.val (inds.val.map fun i : inductive.Ind => i.d.name) h0 levels.val (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) i0.params (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul inds.slice →
                            ∀ (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
                              (B₁ : BindingTable (L₀.E.snoc (.inductive I)) L₀.pre.step)
                              (dec : IndBlockDecor (L₀.E.snoc (.inductive I)) .here),
                            B₁.indDecor .here = some dec →
                            dec.onlyProp = b →
                            BindingTableExtends L₀.B B₁ (.step .refl) →
                            (∀ {ι' : IndSig} (η : Head L₀.ζ (.inductive ι'))
                              (dec₁ : IndBlockDecor (L₀.E.snoc (.inductive I)) (η.map (.step .refl))),
                              B₁.indDecor (η.map (.step .refl)) = some dec₁ →
                              ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl)) →
                            IndRowsOblig B₁ dec recursive inds.val hnsorts ctors.val →
                            (∀ (j : Nat) (hj : j < ctors.val.length) (occ : Occurrence),
                              CtorRowBind B₁ dec
                                (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
                                ck3 G3 Δ3 inds.slice (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul
                                (arenaCell inp1.t.scope.nodes) i0.d.params.val hnd0 hnlevels (ctors.val[j]'hj) occ) →
                            RecrRowsOblig B₁ dec ck1.en.t.scope.nodes inp1.t.scope.nodes inp1.t.u.levels recps.val Pv Mv Miv i0.params
                              (Slice.len inds.slice) (Slice.len selfRec.minors) k inds.val hnsorts ctors.val decls.val →
                            (∀ n dRaw occ, rows n = some dRaw →
                              B₁.resolve n = some occ → L₀.B.resolve n = some occ) →
                            (∀ n occ, B₁.resolve n = some occ →
                              ∃ d, (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).decl n = some d ∧ d.Safe) →
                            (∀ n d, CFootprint (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut) g₁ K₁ n →
                              (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).decl n = some d → d.Safe →
                              ∃ occ, B₁.resolve n = some occ) →
                            (∀ sp ∈ fixedSpellings,
                              match g₁.resolve sp with
                              | none => B₁.support sp = none
                              | some n =>
                                match (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).decl n with
                                | some d =>
                                  if d.unsafe_ = false ∧ d.partial_ = false then
                                    ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
                                  else B₁.support sp = none
                                | none => B₁.support sp = none) →
                            GenKnownMatch (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut) g₁ →
                            (∀ n d occ {ι'} (η : Head (L₀.ζ.snoc (.inductive ι)) (.inductive ι'))
                              (sSort : Fin ι'.nsorts) (c : Fin (ι'.nctors sSort)),
                              (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).decl n = some d →
                              B₁.resolve n = some occ → B₁.coord occ = some (.ctor η sSort c) →
                              ¬ ((staticWorld inp.t inp.env synthetic.Context.LIVE kn).decl n = some d ∧ L₀.B.resolve n = some occ) →
                              ∃ ind np nf, d.kind = .Constructor ind np nf) →
                            (∀ n d, g₁.resolve `Nat = some n →
                              (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).decl n = some d → d.Safe →
                              (g₀.resolve `Nat = some n ∧ ∃ d₀, (staticWorld inp.t inp.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                              ∃ natT : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                                litC (L₀.E.snoc (.inductive I)) B₁ `Nat List.nil = some natT ∧
                                (∀ k : Nat, ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                                  litN (L₀.E.snoc (.inductive I)) B₁ k = some t ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ t : natT))) →
                            (∀ n d, g₁.resolve `Nat.zero = some n →
                              (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).decl n = some d → d.Safe →
                              (g₀.resolve `Nat.zero = some n ∧ ∃ d₀, (staticWorld inp.t inp.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                              ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                                litC (L₀.E.snoc (.inductive I)) B₁ `Nat.zero List.nil = some t) →
                            (∀ n d, g₁.resolve `Nat.succ = some n →
                              (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).decl n = some d → d.Safe →
                              (g₀.resolve `Nat.succ = some n ∧ ∃ d₀, (staticWorld inp.t inp.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                              ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                                litC (L₀.E.snoc (.inductive I)) B₁ `Nat.succ List.nil = some t) →
                            (∀ n d, g₁.resolve `Bool = some n →
                              (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).decl n = some d → d.Safe →
                              (g₀.resolve `Bool = some n ∧ ∃ d₀, (staticWorld inp.t inp.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                              ∃ boolT bt bf : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                                litC (L₀.E.snoc (.inductive I)) B₁ `Bool List.nil = some boolT ∧
                                litC (L₀.E.snoc (.inductive I)) B₁ `Bool.true List.nil = some bt ∧
                                litC (L₀.E.snoc (.inductive I)) B₁ `Bool.false List.nil = some bf ∧
                                ((L₀.E.snoc (.inductive I))[.nil] ⊢ bt : boolT) ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ bf : boolT)) →
                            (∀ cname op x y r occ rc,
                              (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).ClassIs cname .Definition →
                              (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).natOp cname = some op →
                              (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut).authorized cname →
                              NativeResult (staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut) op x y r →
                              B₁.resolve cname = some occ → B₁.coord occ = some rc →
                              (∃ rc₀, (staticWorld inp.t inp.env synthetic.Context.LIVE kn).ClassIs cname .Definition ∧
                                (staticWorld inp.t inp.env synthetic.Context.LIVE kn).natOp cname = some op ∧
                                (staticWorld inp.t inp.env synthetic.Context.LIVE kn).authorized cname ∧
                                NativeResult (staticWorld inp.t inp.env synthetic.Context.LIVE kn) op x y r ∧
                                L₀.B.resolve cname = some occ ∧ L₀.B.coord occ = some rc₀ ∧ rc = rc₀.map (.step .refl)) ∨
                              ∃ (h' a' b' T r' : Expr (L₀.ζ.snoc (.inductive ι)) 0 0),
                                denoteCoord (L₀.E.snoc (.inductive I)) B₁ rc List.nil = some h' ∧
                                litN (L₀.E.snoc (.inductive I)) B₁ x = some a' ∧
                                litN (L₀.E.snoc (.inductive I)) B₁ y = some b' ∧
                                (∀ z, r = .nat z → litN (L₀.E.snoc (.inductive I)) B₁ z = some r') ∧
                                (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
                                  ∃ bocc brc, B₁.resolve bname = some bocc ∧ B₁.coord bocc = some brc ∧
                                    denoteCoord (L₀.E.snoc (.inductive I)) B₁ brc List.nil = some r') ∧
                                ((L₀.E.snoc (.inductive I))[.nil] ⊢ .app (.app h' a') b' ≡ r' : T)) →
                            (∀ {ι' : IndSig} (η₀ : Head L₀.ζ (.inductive ι')) (sSort : Fin ι'.nsorts)
                              (c : Fin (ι'.nctors sSort)) (hi : IsEmpty (Fin (ι'.nindices sSort)))
                              {ℓ : Nat} (ls : Fin ι'.nlevels → Level ℓ) (j : Fin (ι'.ctors sSort c).nfields),
                              GenericProjOK (L₀.E.snoc (.inductive I)) (η₀.map (.step .refl)) (Head.here.map (L₀.pre.step (entry := .inductive I)).sigs)
                                sSort c hi ls
                                (((((L₀.E.snoc (.inductive I)).get (η₀.map (.step .refl))).block.ctors sSort c).ordinary j).level{ls}) (.inl j) →
                              GenericProjOK L₀.E η₀ (Head.here.map L₀.pre.sigs) sSort c hi ls
                                ((((L₀.E.get η₀).block.ctors sSort c).ordinary j).level{ls}) (.inl j)) →
                            NewIndPropProjOblig B₁ →
                            let W₀ := staticWorld inp.t inp.env synthetic.Context.LIVE kn
                            let W₁ := staticWorld inp1.t inp1.env synthetic.Context.LIVE knOut
                            let L_ck1 : LogicalWorld :=
                              LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
                                (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false
                            (∀ g, ck1.gadgets = some g → GadgetsSound L_ck1 g.unary.val g.binary.val) ∧
                            InductiveBlockWF L₀.E I ∧
                            Entry.SetSupported L₀.E (.inductive I) ∧
                            ∃ (hE₁ : EnvWF (L₀.E.snoc (.inductive I))),
                              let L₁ : LogicalWorld := LogicalWorld.mk (L₀.ζ.snoc (.inductive ι))
                                (L₀.E.snoc (.inductive I)) hE₁ L₀.pre.step B₁
                                (arenaCell inp1.t.scope.nodes) (arenaCell inp1.t.u.levels) ps₁ hnodup₁ u₁ p₁
                              WorldAgreesC W₁ g₁ K₁ L₁ ∧
                              ∃ st : DeclStreamStep ⟨W₀, g₀, K₀, L₀⟩ ⟨W₁, g₁, K₁, L₁⟩,
                                Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre))) := by
  obtain ⟨inp1, hadd, hfp, htEq, hevEq, hO', htfOut, hctx, hgenEq, hrst, hnat, hvk, hstOut, hholdOut⟩ :=
    inductive_declare_entry_ok hNoMod hFresh h
  have hKOut1 : nbe.Known.new inp1.env synthetic.Context.LIVE = Result.ok knOut := by
    rw [← hevEq]; exact hKOut
  exact ⟨inp1, hadd, hfp, htEq, hevEq, hO', htfOut, hctx, hgenEq, hrst, hnat, hvk, hstOut, hholdOut, hKOut1,
    inductive_add_typed_metalean_sound hNP hRA hbv authorizedMono hccr vf
      hokI hlwI hinstI hEI hKI cached hclosed unpacked hNoMod localLen checks base guard hntI
      hSafeBlock hadd hKOut1 hL₀ hL₀nd hL₀src⟩

#print axioms inductive_declare_entry_ok
#print axioms inductive_declare_entry_sound

end Layered.Check
