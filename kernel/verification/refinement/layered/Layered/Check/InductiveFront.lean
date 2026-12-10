import Layered.Check.InductiveObligations
import Layered.Check.AddTypedFlat

/-!
# Generation from the block front

On the non-nested branch of `check_block_generated_ok`, `generate_inner`'s run at its four captured stages with
every certificate `generate_inner_ok` and `recursor_declarations_ok` give.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalTele ExprDenotes UnivDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell arenaLen
    publicRuleRedexCtx publicRuleRedexRet publicRuleRedexPiType publicRuleSaturatedRedex
    recrHeadSpecWithPerm termCell)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- **Generation from the block front (`check_block_generated_ok` → `generate_inner` → `recursor_declarations_ok`):**
on the flat route of `check_block_generated_ok`, the generation `generate_inner` runs four stages, each at the
store `stage_store` selects (`generate_inner_calls`), with every certificate `generate_inner_ok` and
`recursor_declarations_ok` give, and the caller's tail `Tail` of the run's output, which the caller derives
from the generation output's physical invariants and its frame (`GenFrame`). -/
theorem inductive_generate_inner_of_front
    (hauth : AuthorizedMono) (hccr : ComputationRulesFrame)
    {rows : U32 → Option env.Decl} {input recorded input3 inp2 out4 : parse.Input}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    {recnames : alloc.vec.Vec U32} {decls : alloc.vec.Vec env.Decl} {recursive reflexive : Bool}
    {res : U32} {ils : alloc.vec.Vec U32} {i0 : inductive.Ind} {checks2 checksOut : nbe.Store}
    (Tail : parse.Input → alloc.vec.Vec env.Decl → Bool → Bool → U32 → alloc.vec.Vec U32 → List env.Decl →
      check.Checker → alloc.vec.Vec U32 → Prop)
    (hnames : header.names.val = inds.val.map (·.d.name))
    (hi0 : inds.val[0]? = some i0)
    (hrecLen : recnames.val.length = header.names.val.length)
    (ht3 : input3.t = recorded.t)
    (hxNm3 : ArenaExtends input.env.names input3.env.names)
    (hE3 : EnvOK recorded.t input3.env input3.context rows)
    (cached3 : CachedContextOK input3)
    (hnames3 : NameMapTotal input3.env) (hroute3 : SpellingRouteTotal input3)
    (base3 : HolderOK input3.t input3.env input3.base_verdicts.1 input3.base_verdicts.2)
    (hnt3 : NameTablesOK input3.env) (hc3 : input3.env.compact_name_intern = none)
    (hrecR : ∀ rn ∈ recnames.val, RecGood input3.env rn)
    (hlw3 : LevelArenaWF input3.t.u.levels)
    (hxN3 : TermArenasExtend input.t.scope input3.t.scope)
    (hxL3 : ArenaExtends input.t.u.levels input3.t.u.levels)
    (hgen : inductive.generate_inner inp2 checks2 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
      (alloc.vec.Vec.deref recnames) = Result.ok (.Ok (decls, recursive, reflexive, res, ils), out4, checksOut))
    (hinp2 : inp2 = { input3 with t := inp2.t })
    (hxN2 : TermArenasExtend input3.t.scope inp2.t.scope)
    (hxL2 : ArenaExtends input3.t.u.levels inp2.t.u.levels)
    (hok2 : StoreOK inp2.t.u.levels inp2.t.scope) (hlw2 : LevelArenaWF inp2.t.u.levels) (hinst2 : InstOK inp2.t)
    (holder2 : HolderOK inp2.t input3.env checks2.verdict_known checks2.native)
    (hst2 : ∃ G', StoreInv (staticWorld inp2.t input3.env input3.context input3.context.known) G' checks2
      input3.env)
    (hfs : ∀ i ∈ inds.val, DeclFacts recorded.t input3.env i.d)
    (hcfs : ∀ c ∈ ctors.val, (DeclFacts recorded.t input3.env c.d ∧ c.fields.val ≤ 2 ^ 32) ∧ c.d.unsafe_ = false)
    (hflags : ∀ c ∈ ctors.val, ∀ i ∈ inds.val, c.d.unsafe_ = i.d.unsafe_)
    (hTail : ∀ (ds : List env.Decl) (ck5 : check.Checker) (names : alloc.vec.Vec U32),
      StoreOK out4.t.u.levels out4.t.scope → LevelArenaWF out4.t.u.levels → InstOK out4.t →
      res.val < arenaLen out4.t.u.levels →
      TermArenasExtend input.t.scope out4.t.scope → ArenaExtends input.t.u.levels out4.t.u.levels →
      TermArenasExtend ck5.en.t.scope out4.t.scope → ArenaExtends ck5.en.t.u.levels out4.t.u.levels →
      ArenaExtends input.env.names out4.env.names → NameTablesOK out4.env →
      HeadsKept input3.env input3.context out4.env out4.context →
      (∀ W', NativeOK W' ⟨checksOut, out4.env⟩ → StoreInv W' Ghost.init checksOut out4.env) →
      HolderOK out4.t out4.env checksOut.verdict_known checksOut.native →
      List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds →
      (∀ d ∈ decls.val, ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind) →
      (∀ d ∈ decls.val, RowOK out4.t out4.env d) →
      GenFrame out4 input3 →
      (∀ (j : Nat) (hj : j < decls.val.length), recnames.val[j]? = some (decls.val[j]'hj).name) →
      (∀ d ∈ decls.val, d.«partial» = false ∧ ∀ np ni nm nmin rules k ind,
        d.kind = .Recursor np ni nm nmin rules k ind → ind ∈ inds.val.map (·.d.name) ∧
          ∀ r ∈ rules.val, r.ctor ∈ ctors.val.map (·.d.name)) →
      (∀ i ∈ inds.val, DeclFacts out4.t out4.env i.d) →
      EnvOK out4.t out4.env out4.context
        (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                Function.update r c.d.name (some (ctorRow i0.params c)))
              (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))) →
      Tail out4 decls recursive reflexive res ils ds ck5 names) :
  ∃ (t : term.Terms) (levels params names recps : alloc.vec.Vec U32)
      (shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))) (elim : U32) (b k : Bool)
      (ck0 ck1 ck2 ck3 ck4 ck5 ck7 ck8 : check.Checker) (before2 before3 : parse.Input) (t7 : term.Terms)
      (e7 : env.Environment) (p1 : PackageCapture { inp2 with t } checks2) (p2 : PackageCapture before2 ck1.en.s)
      (p3 : PackageCapture before3 ck3.en.s) (p4 : PackageCapture { before3 with t := t7, env := e7 } ck5.en.s)
      (depCtx : synthetic.Context) (declared checked : parse.Input) (rulesChecks : nbe.Store)
      (without : alloc.vec.Vec env.Decl)
      (known : nbe.Known),
      names.val = inds.val.map (·.d.name) ∧
      term.Terms.param_levels inp2.t (alloc.vec.Vec.deref i0.d.params) = Result.ok (levels, t) ∧
      check.Checker.with_safety t inp2.env p1.ctx p1.selected i0.d.params i0.d.unsafe_ = Result.ok ck0 ∧
      inductive.check_formers_and_domains ck0 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) i0.params (alloc.vec.Vec.new U32) =
        Result.ok (.Ok (res, ils), ck1, params) ∧
      inductive.has_recursive_ctor ck1.en.t inp2.env (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref names) = Result.ok recursive ∧
      inductive.declare_checked_inductives { inp2 with t := ck1.en.t } (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref names) recursive res (alloc.vec.Vec.deref ils) = Result.ok (.Ok (), before2) ∧
      check.Checker.continuing before2.t before2.env p2.ctx p2.selected i0.d.params i0.d.unsafe_
        ck1.en.locals ck1.en.local_binders = Result.ok ck2 ∧
      inductive.check_ctors ck2 (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) res
        (alloc.vec.Vec.deref names) .Positive = Result.ok (.Ok (reflexive, shapes), ck3) ∧
      inductive.declare_constructors { before2 with t := ck3.en.t } (alloc.vec.Vec.deref ctors) i0.params =
        Result.ok (.Ok (), before3) ∧
      check.Checker.continuing before3.t before3.env p3.ctx p3.selected i0.d.params i0.d.unsafe_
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
      (if b then Result.ok (ck5.en.t, before3.env, i0.d.params, 0#u32) else do
            let (freshName, nextEnv) ← inductive.fresh_universe before3.env (alloc.vec.Vec.deref i0.d.params)
            let recParams ← alloc.vec.Vec.insert i0.d.params 0#usize freshName
            let (elimLevel, nextTerms) ← term.Terms.level ck5.en.t (.Param freshName)
            Result.ok (nextTerms, nextEnv, recParams, elimLevel)) = Result.ok (t7, e7, recps, elim) ∧
      check.Checker.with_safety t7 e7 p4.ctx p4.selected recps i0.d.unsafe_ = Result.ok ck7 ∧
      inductive.recursor_declarations ck7 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref shapes) (alloc.vec.Vec.deref recnames)
        (alloc.vec.Vec.deref recps) (alloc.vec.Vec.deref levels) k elim = Result.ok (.Ok decls, ck8) ∧
      parse.views.Input.context { before3 with t := ck8.en.t, env := e7 } = Result.ok depCtx ∧
      synthetic.Context.impl.known depCtx = Result.ok known ∧
      inductive.dependencies.check { before3 with t := ck8.en.t, env := e7 } known (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref decls) = Result.ok (.Ok ()) ∧
      inductive.without_rules (alloc.vec.Vec.deref decls) = Result.ok without ∧
      inductive.declare { before3 with t := ck8.en.t, env := e7 } (alloc.vec.Vec.deref without) =
        Result.ok (.Ok (), declared) ∧
      inductive.check_computation_rules declared ck8.en.s (alloc.vec.Vec.deref decls) =
        Result.ok (.Ok (), checked, rulesChecks) ∧
      inductive.install_rules checked rulesChecks (alloc.vec.Vec.deref decls) = Result.ok (out4, checksOut) ∧
  ∃ (G1 : Ghost) (Δ1 : Ctx) (ul : Lvl) (pqs : List (U32 × RawTerm)) (ds : List env.Decl)
      (G3 : Ghost) (Δ3 : Ctx) (G5 : Ghost) (Δ5 : Ctx) (G7 : Ghost) (Δ7 : Ctx),
      Inv (engineWorld ck1.en) G1 Δ1 ck1.en ∧ WorldExtends (staticWorld inp2.t inp2.env inp2.context inp2.context.known) (engineWorld ck1.en) ∧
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
          (∀ k (hk : k < xs.length) xi, termCell ck1.en.t.scope (xs[k]'hk).1.val = some (.Free xi) →
            ∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val → l.ty.Below 0 ∧ l.value = none) ∧
          ∀ k (hk : k < xs.length), BinderPolarity (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets
            (decide (s.val = 0)) i0.params.val k (xs[k]'hk)) ∧
      (∀ (s : Fin inds.val.length),
        ∀ i, ¬ CTermFrees (engineWorld ck1.en).node (inds.val[s.val]'s.isLt).d.ty i) ∧
      GadgetsInv ck1.en.t rows ck1.gadgets ∧
      OpenedRun ck1.en.t.scope ck1.en.locals params.val pqs ∧ params.val.length = i0.params.val ∧
      (recursive = false → ∀ c ∈ ctors.val, ∀ raw, RawTermDenotes (termCell ck1.en.t.scope) c.d.ty raw →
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
      TermArenasExtend ck1.en.t.scope ck3.en.t.scope ∧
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
      StoreOK out4.t.u.levels out4.t.scope ∧ LevelArenaWF out4.t.u.levels ∧ InstOK out4.t ∧
      res.val < arenaLen out4.t.u.levels ∧
      TermArenasExtend inp2.t.scope out4.t.scope ∧ ArenaExtends inp2.t.u.levels out4.t.u.levels ∧
      TermArenasExtend ck5.en.t.scope out4.t.scope ∧ ArenaExtends ck5.en.t.u.levels out4.t.u.levels ∧
      TermArenasExtend ck8.en.t.scope out4.t.scope ∧ ArenaExtends ck8.en.t.u.levels out4.t.u.levels ∧
      ArenaExtends ck7.en.t.u.levels ck8.en.t.u.levels ∧
      ArenaExtends inp2.env.names out4.env.names ∧ NameTablesOK out4.env ∧
      HeadsKept inp2.env inp2.context out4.env out4.context ∧
      (∀ W', NativeOK W' ⟨checksOut, out4.env⟩ → StoreInv W' Ghost.init checksOut out4.env) ∧
      (∀ d ∈ decls.val, RowOK out4.t out4.env d) ∧
      (∀ (n : U32) (d0 : env.Decl), rows n = some d0 → (decls.val.foldl
        (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (ctors.val.foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
            Function.update r c.d.name (some (ctorRow i0.params c)))
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            rows))) n = some d0) ∧
      EnvOK out4.t out4.env out4.context (decls.val.foldl
        (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (ctors.val.foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
            Function.update r c.d.name (some (ctorRow i0.params c)))
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            rows))) ∧
      (∀ d ∈ decls.val, ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind) ∧
      (∀ (j : Nat) (hj : j < decls.val.length), recnames.val[j]? = some (decls.val[j]'hj).name) ∧
      VerdictsFrom checksOut checks2 inp2.base_verdicts ∧
      IndexExtends inp2.env.name_keys out4.env.name_keys ∧
      out4 = { before3 with t := out4.t, env := out4.env, context := out4.context, generations := out4.generations } ∧
      (∃ (selfRec : inductive.Recursors) (Pv Mv Miv : List (U32 × RawTerm))
          (Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec))
          (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))),
        selfRec.names = recnames.slice ∧ selfRec.universes = recps.slice ∧ selfRec.k = k ∧
        RecDeclCerts rows ds ck5 ck7 ck8 selfRec out4.t.scope out4.t.u.levels Δ7 inds.val ctors.val i0
          (alloc.vec.Vec.deref levels) elim Pv Mv Miv Rs Is ∧
        List.Forall₂ (DeclOut selfRec inds.val ck8.en.t.scope Pv Mv Miv
          (Pv.map fun q => RawTerm.free q.1) (Mv.map fun q => RawTerm.free q.1)
          (Miv.map fun q => RawTerm.free q.1) Rs Is i0.params (Slice.len inds.slice) k)
          decls.val (inds.val.zipIdx 0)) ∧
      Tail out4 decls recursive reflexive res ils ds ck5 names ∧
      -- the inputs of the second stage's literal transport
      ((∀ ind ∈ inds.val, RawLit inp2.t.scope ind.d.ty) →
        (∀ n d, rows n = some d → ∀ root ∈ declRoots d, RawLit inp2.t.scope root) →
        ∀ q ∈ pqs, ¬ RawHasLit strGate q.2) ∧
      ((∀ (i : Nat) (text : Str) (o : Option U32), (knownTexts.map toStr)[i]? = some text →
          (knownOptions ck1.en.known)[i]? = some o → parse.views.Input.spelling inp2 text = Result.ok o) ∧
        (∀ (i : Nat) (text : Str) (o1 o3 : Option U32), (knownTexts.map toStr)[i]? = some text →
          (knownOptions ck1.en.known)[i]? = some o1 → (knownOptions ck3.en.known)[i]? = some o3 →
          o3 = o1 ∨ (o1 = none ∧ ∃ n ∈ ds.map (·.name), o3 = some n ∧ arenaCell inp2.env.names n.val = some text)) ∧
        ∀ (i : Nat) (text : Str) (m : U32), (knownTexts.map toStr)[i]? = some text →
          (knownOptions ck3.en.known)[i]? = some (some m) →
          nameGet ck3.en.env text = Result.ok (some m) ∧
            ((ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
              m).isSome) ∧
      NameTablesOK ck3.en.env ∧
      WorldExtends (engineWorld ck1.en) (engineWorld { ck3.en with known := ck1.en.known }) ∧
      TermArenasExtend inp2.t.scope ck1.en.t.scope ∧
      TeleScoped (fun _ => False) pqs ∧ ValueFree ck1.en.locals pqs ∧
      SpellingAgrees { inp2 with t } p1.ctx ∧ SpellingAgrees before2 p2.ctx ∧
      SpellingAgrees before3 p3.ctx ∧ SpellingAgrees { before3 with t := t7, env := e7 } p4.ctx ∧
      ContextProgress out4 before3 := by
  sorry

end Layered.Check
