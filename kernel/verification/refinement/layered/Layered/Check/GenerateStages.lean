import Layered.Check.GenerateInnerBasics
import Layered.Check.GenerateInnerCalls

/-!
# Stages of `generate_inner`

Each checker of `inductive.rs:generate_inner` runs at the context its stage captured and the store
`package_store` selected for it. Between stages the checker is taken apart and the input's environment
gains the block's rows.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl} (hF : NativeAuthorizedFrame)

include hF in
/-- The first phase of `generate_inner` (`inductive.rs:997-1020`): over the input with its universe
parameters interned, a checker at the captured context `ctx` and the selected store `s` checks the type
formers and the constructors' parameter domains, and the formers are declared. -/
theorem generate_phase1 {inp : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {ctx : synthetic.Context} {s : nbe.Store} {kn : nbe.Known} {W : World} {G : Ghost}
    (hokI : StoreOK inp.t.u.levels inp.t.scope) (hlwI : LevelArenaWF inp.t.u.levels) (hinstI : InstOK inp.t)
    (hEI : EnvOK inp.t inp.env synthetic.Context.LIVE rows)
    (envCtx : ∀ (t' : term.Terms) (rows' : U32 → Option env.Decl),
      EnvOK t' inp.env synthetic.Context.LIVE rows' → EnvOK t' inp.env ctx rows')
    (hKI : nbe.Known.new inp.env ctx = Result.ok kn) (hKO : KnownOK inp.env ctx kn) (hWI : WorldOf inp.t inp.env ctx kn W)
    (hstI : StoreInv W G s inp.env) (hNat : ∀ n, W.authorized n → NatReservedOK W)
    (htys : ∀ i ∈ inds.val, i.d.ty.val < termLen inp.t.scope)
    (hctys : ∀ c ∈ ctors.val, c.d.ty.val < termLen inp.t.scope)
    (hfs : ∀ i ∈ inds.val, DeclFacts inp.t inp.env i.d)
    {i0 : inductive.Ind} (hi0 : inds.val[0]? = some i0)
    {levels : alloc.vec.Vec U32} {t : term.Terms}
    (hpl : term.Terms.param_levels inp.t (alloc.vec.Vec.deref i0.d.params) = Result.ok (levels, t))
    {ck : check.Checker}
    (hws : check.Checker.with_safety t inp.env ctx s i0.d.params i0.d.unsafe_ = Result.ok ck)
    (native : NativeOK (engineWorld ck.en) ⟨s, inp.env⟩)
    {res : U32} {ils : alloc.vec.Vec U32} {ck1 : check.Checker} {params : alloc.vec.Vec U32}
    (hfd : inductive.check_formers_and_domains ck inds ctors i0.params (alloc.vec.Vec.new U32) =
      Result.ok (.Ok (res, ils), ck1, params))
    {names : alloc.vec.Vec U32}
    {recursive : Bool}
    (hrec : inductive.has_recursive_ctor ck1.en.t inp.env ctors
      (alloc.vec.Vec.deref names) = Result.ok recursive)
    {taken inp1 : parse.Input} (htaken : taken.env = inp.env)
    (hdci : inductive.declare_checked_inductives { taken with t := ck1.en.t, checks := ck1.en.s } inds ctors
      (alloc.vec.Vec.deref names) recursive res (alloc.vec.Vec.deref ils) = Result.ok (.Ok (), inp1)) :
    ∃ (G1 : Ghost) (Δ1 : Ctx) (ul : Lvl) (ds : List env.Decl),
      Inv (engineWorld ck1.en) G1 Δ1 ck1.en ∧ OuterOK rows ck1.en ∧ WorldExtends W (engineWorld ck1.en) ∧
      ck1.en.env = inp.env ∧ ck1.en.context = ctx ∧ ck1.en.known = kn ∧
      Δ1.params = i0.d.params.val ∧ Δ1.unsafe_ = i0.d.unsafe_ ∧ Δ1.partial_ = false ∧
      TermArenasExtend inp.t.scope ck1.en.t.scope ∧
      ArenaExtends inp.t.u.levels ck1.en.t.u.levels ∧
      LvlEval (arenaCell ck1.en.t.u.levels) res ul ∧
      List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val) ∧
      List.Forall₂ (fun l p => arenaCell ck1.en.t.u.levels l.val = some (.Param p)) levels.val i0.d.params.val ∧
      (∀ ind ∈ inds.val, FormerCert (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params i0.params.val
        ind.d.ty (i0.params.val + ind.indices.val) ul) ∧
      (∀ S, NamesFresh W S → (∀ ind ∈ inds.val, RawNamed inp.t.scope ind.d.ty S) →
        ∀ s (hs : s < inds.val.length), ∃ xs, xs.length = i0.params.val + (inds.val[s]'hs).indices.val ∧
          FormerCertClean (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params (fun c => S c = false)
            (inds.val[s]'hs).d.ty i0.params.val xs ul ∧
          (∀ k (hk : k < xs.length) xi, termCell ck1.en.t.scope (xs[k]'hk).1.val = some (.Free xi) →
            ∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val → l.ty.Below 0 ∧ l.value = none) ∧
          ∀ k (hk : k < xs.length), BinderPolarity (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets
            (decide (s = 0)) i0.params.val k (xs[k]'hk)) ∧ GadgetsInv ck1.en.t rows ck1.gadgets ∧
      (∃ pqs, OpenedRun ck1.en.t.scope ck1.en.locals params.val pqs ∧ TeleScoped (fun _ => False) pqs ∧
        ((∀ ind ∈ inds.val, RawLit inp.t.scope ind.d.ty) →
          (∀ n d, rows n = some d → ∀ root ∈ declRoots d, RawLit inp.t.scope root) →
          ∀ q ∈ pqs, ¬ RawHasLit strGate q.2) ∧ ValueFree ck1.en.locals pqs) ∧
      params.val.length = i0.params.val ∧
      (recursive = false → ∀ c ∈ ctors.val, ∀ raw, RawTermDenotes (termCell ck1.en.t.scope) c.d.ty raw →
        ∀ a ∈ piDoms raw, ¬ Occ (alloc.vec.Vec.deref names).val
          (inductive.literal_has_occ inp.env (Array.to_slice term.NAT_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = Result.ok true)
          (inductive.literal_has_occ inp.env (Array.to_slice term.STRING_LITERAL_NAMES)
            (alloc.vec.Vec.deref names) = Result.ok true) a) ∧
      inp1 = { taken with t := ck1.en.t, checks := ck1.en.s, env := inp1.env } ∧ inp1.env.names = inp.env.names ∧
      inp1.env.name_map = inp.env.name_map ∧ inp1.env.name_keys = inp.env.name_keys ∧
      inp1.env.name_intern = inp.env.name_intern ∧
      res.val < arenaLen ck1.en.t.u.levels ∧ ils.val.length = inds.val.length ∧
      (∀ i ∈ inds.val.take ils.val.length,
        i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name)) ∧
      List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds ∧
      (∀ (n : U32) (d0 : env.Decl), rows n = some d0 →
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) n = some d0) ∧
      EnvOK ck1.en.t inp1.env synthetic.Context.LIVE (ds.foldl (fun r d => Function.update r d.name (some d)) rows) ∧
      ck1.en.s.generation = s.generation ∧ ck1.en.s.native = ck.en.s.native ∧
      ck1.en.s.verdict_known = ck.en.s.verdict_known ∧ ArenaExtends t.u.levels ck1.en.t.u.levels := by
  have hEL := hEI
  replace hEI : EnvOK inp.t inp.env ctx rows := envCtx _ _ hEL
  -- the universe parameters
  obtain ⟨hsc, hokT, hlwT, hinstT, hxLT⟩ := (terms_param_levels_steps hpl).ok hokI hlwI hinstI
  have hxNT : TermArenasExtend inp.t.scope t.scope := by rw [hsc]; exact ArenaExtends.refl _
  have hET : EnvOK t inp.env ctx rows :=
    hEI.grow hxNT hlwI.mem hlwT.mem hxLT
  -- the input's world as an engine
  obtain ⟨htc, hevc, hctxc, hknc, hnc, hmc, hlc, hgn⟩ := checker_with_safety_fields hws
  have hknc' : ck.en.known = kn := Result.ok_injective (hknc.symm.trans hKI)
  have hWM : engineWorld { ck.en with t := inp.t } = W := hWI _ rfl hevc hctxc hknc'
  obtain ⟨hoM, -⟩ := fresh_engine_outer (rows := rows) (en := { ck.en with t := inp.t }) rfl hevc hctxc hknc'
    hnc hmc hokI hlwI hinstI hEI hKO hWI hNat
  have hauth0 : ∀ n, NativeMatch inp.t inp.env ctx n → NativeMatch t inp.env ctx n := fun n ha => by
    rw [hF inp.t t inp.env ctx rows n hokI hlwI hEI hxNT hxLT]; exact ha
  -- the checker's world authorizes what the input's does, so its `Nat` reservation is the input's
  have hXc : WorldExtends W (engineWorld ck.en) := by
    rw [← hWM]
    exact engineWorld_extends_grow (rows := rows) (rows' := rows) (by rw [htc]; exact hxNT) (by rw [htc]; exact hxLT)
      (by change EnvRows ck.en.env rows; rw [hevc]; exact hEI.table) (by rw [hevc]; exact hEI.table)
      (fun _ _ h => h) (by change InMemoryArenaWF ck.en.env.names; rw [hevc]; exact hEI.namesWF)
      (by rw [hevc]; exact hEI.namesWF) (ArenaExtends.refl _) rfl
      (fun n ha => by rw [htc, hevc, hctxc]; exact hauth0 n (by simpa [hctxc, hevc] using ha))
  have hNat0 : ∀ n, (engineWorld ck.en).authorized n → NatReservedOK (engineWorld ck.en) := by
    intro n ⟨hop, hm⟩
    refine NatReservedOK.mono_world hXc (hNat n ?_)
    rw [← hWM]
    refine ⟨?_, ?_⟩
    · obtain ⟨op, sn, hn, ho⟩ := hop
      exact ⟨op, sn, (view_name_env rfl).trans hn, ho⟩
    · rw [htc, hevc, hctxc] at hm
      change NativeMatch inp.t ck.en.env ck.en.context n
      rw [hevc, hctxc, ← hF inp.t t inp.env ctx rows n hokI hlwI hEI hxNT hxLT]; exact hm
  obtain ⟨G0, Δ0, hinv0, ho0, hX0, -, -, hev0, hctx0, hkn0, -, hm0, hpar0, huns0, hpart0, -⟩ :=
    checker_with_safety_extends (rows := rows) (rows' := rows) (M := { ck.en with t := inp.t })
      (by rw [hWM]; change StoreInv W G s ck.en.env; rw [hevc]; exact hstI) hoM hws hokT hlwT hinstT hET (fun _ _ h => h)
      hxNT hxLT (by change ArenaExtends ck.en.env.names inp.env.names; rw [hevc]; exact ArenaExtends.refl _)
      (by rw [hknc']; exact hKI) (by rw [hknc']; exact hKO)
      (fun n ha => hauth0 n (by simpa [hctxc, hevc] using ha)) native hNat0
  rw [hWM] at hX0
  -- the type formers and the parameter domains
  obtain ⟨G1, ul, hq1, hres, hall, ⟨pqs, hrun, hTP, hlitP, hvfP⟩, hgI1, -, hlen, hils, hallC⟩ :=
    check_formers_and_domains_ok hF hinv0 ho0 hm0
      (fun i hi => lt_of_lt_of_le (htys i hi) (by rw [htc, hsc]))
      (fun c hc => lt_of_lt_of_le (hctys c hc) (by rw [htc, hsc]))
      (fun i hi => RawScoped.of_closed (hfs i hi).1 (by rw [htc, hsc]; exact ArenaExtends.refl _))
      (by simp [alloc.vec.Vec.new]) (fun g hg => by rw [hgn] at hg; cases hg) hfd res ils rfl
  simp only at hq1 hres hall hrun hlen hils hgI1 hallC
  have hX1 := hX0.trans hq1.wx
  have hev1 : ck1.en.env = inp.env := by rw [hq1.env, hev0]
  have hctx1 : ck1.en.context = ctx := by rw [hq1.context, hctx0]
  have hkn1 : ck1.en.known = kn := by rw [hq1.known, hkn0, hknc']
  have hxN1 : TermArenasExtend inp.t.scope ck1.en.t.scope := by
    have := hq1.xN; rw [htc] at this; exact hxNT.trans this
  have hxL1 : ArenaExtends inp.t.u.levels ck1.en.t.u.levels := by
    have := hq1.xL; rw [htc] at this; exact hxLT.trans this
  have hE1 : EnvOK ck1.en.t inp.env synthetic.Context.LIVE rows := hEL.grow hxN1 hlwI.mem hq1.outer.levels.mem hxL1
  have hlv : List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val) := by
    have hx : ArenaExtends t.u.levels ck1.en.t.u.levels := by have := hq1.xL; rw [htc] at this; exact this
    have := terms_param_levels_lvl hpl hlwI
    rw [vec_deref_val] at this
    exact this.imp fun _ _ h => LvlEval.mono hx h
  have hlvC : List.Forall₂ (fun l p => arenaCell ck1.en.t.u.levels l.val = some (.Param p)) levels.val
      i0.d.params.val := by
    have hx : ArenaExtends t.u.levels ck1.en.t.u.levels := by have := hq1.xL; rw [htc] at this; exact this
    have := terms_param_levels_cells hpl hlwI
    rw [vec_deref_val] at this
    exact this.imp fun _ _ h => hx _ _ h
  -- the recursive constructors and the formers' rows
  have hnil : inds.val ≠ [] := by intro h; rw [h] at hi0; simp at hi0
  obtain ⟨hinp1, hn1, hm1, hk1, hi1, hres1, hcs, ds, hds, hsub, hE2⟩ := declare_checked_inductives_ok hdci
    (by change EnvOK ck1.en.t taken.env _ rows; rw [htaken]; exact hE1) hq1.outer.levels.mem hi0
    (fun i hi => by
      obtain ⟨⟨raw, hr, h0⟩, h2, h3⟩ := hfs i hi
      change DeclFacts ck1.en.t taken.env i.d
      rw [htaken]
      exact ⟨⟨raw, hr.mono hxN1, h0⟩, h2, h3⟩)
  simp only at hn1 hm1 hk1 hi1 hres1 hE2
  rw [htaken] at hn1 hm1 hk1 hi1
  refine ⟨G1, _, ul, ds, hq1.inv, hq1.outer, hX1, hev1, hctx1, hkn1, by rw [hq1.meta]; exact hm0, hpar0, huns0,
    hpart0, hxN1, hxL1, hres, hlv, hlvC, hall, fun S hfr hN => ?_, hgI1, ⟨pqs, hrun, hTP, fun hT hR => hlitP (by rw [htc, hsc]; exact hT) (by rw [htc, hsc]; exact hR), hvfP hnil⟩,
    hlen hnil, fun hrf => ?_, by rw [hinp1], hn1, hm1, hk1, hi1, hres1, hils,
    by simpa [alloc.vec.Vec.deref] using hcs, by simpa [alloc.vec.Vec.deref] using hds, hsub, hE2,
    hq1.generation.trans (checker_with_safety_generation hws), hq1.native, hq1.verdictKnown,
    by have := hq1.xL; rw [htc] at this; exact this⟩
  · -- the input's world, read at the checker over the instantiated universe parameters
    have hEM : EnvOK ({ ck.en with t := inp.t } : nbe.Engine).t ({ ck.en with t := inp.t } : nbe.Engine).env
        ctx rows := by
      change EnvOK inp.t ck.en.env _ rows
      rw [hevc]; exact hEI
    have hfr0 : NamesFresh (engineWorld ck.en) S :=
      (show NamesFresh (engineWorld { ck.en with t := inp.t }) S by rw [hWM]; exact hfr).engine hEM rfl rfl
        (by rw [htc]; exact hxNT)
    intro s hs
    obtain ⟨xs, hl, hc, hvf, hpol⟩ :=
      hallC S hfr0 (fun i hi => (hN i hi).mono (by rw [htc, hsc]; exact ArenaExtends.refl _)) s hs
    exact ⟨xs, hl, hc, fun k hk xi hcx lid l hgl hidx => hq1.inv.ghost_local hgl fun ty val h =>
      hvf k hk xi hcx ty val (by rw [hidx] at h; exact h), hpol⟩
  · rw [hrf] at hrec
    exact has_recursive_ctor_false hq1.outer.store.terms.nodesWF hrec

#print axioms generate_phase1

/-- Transport a store's invariant along a world extension while replacing its verdict map, given that
map's authorization in the target world. The transport passes through the cleared map, which every
world authorizes. -/
theorem _root_.Layered.Nbe.Physical.StoreInv.mono_world_with_native {W W' : World} {G : Ghost}
    (hX : WorldExtends W W') {s : nbe.Store} {ev : env.Environment}
    {vs : std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hn : NativeOK W' ⟨{ s with native := vs }, ev⟩) (h : StoreInv W G s ev) :
    StoreInv W' G { s with native := vs } ev := by
  obtain ⟨vs0, hent⟩ : ∃ vs0 : std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global,
      vs0.contents.entries = [] := by
    have hspec := KernelModel.map_clear_spec s.native
    rw [show std.collections.hash.map.HashMap.clear s.native = Result.ok _ from rfl, WP.spec_ok] at hspec
    exact ⟨_, hspec⟩
  have h0 : StoreInv W G { s with native := vs0 } ev :=
    h.transport (by cases h.clearable; constructor <;> assumption) (fun _ _ h => h) rfl rfl (fun _ _ h => h)
      h.cache.scopes h.scopesValid h.scopesBound h.lastScopeValid
      (hnat := fun _ _ hm => by simp [hent] at hm)
  have h1 : StoreInv W' G { s with native := vs0 } ev :=
    h0.mono_world_of_native hX (fun _ _ hm => by simp [hent] at hm)
  exact h1.transport (by cases h1.clearable; constructor <;> assumption) (fun _ _ h => h) rfl rfl (fun _ _ h => h)
    h1.cache.scopes h1.scopesValid h1.scopesBound h1.lastScopeValid (hnat := hn)

/-- The store `package_store` selects carries the context's generation. -/
theorem package_store_generation {inp taken : parse.Input} {ctx : synthetic.Context} {s : nbe.Store}
    (h : parse.Input.package_store inp ctx = Result.ok (s, taken)) : s.generation = some ctx.generation := by
  obtain ⟨_, selected, -, -, hfc, hst⟩ := package_store_fields h
  rw [hst]
  have := for_context_generation hfc
  exact this

/-- A store tagged with one context's generation is retained for another only at the same generation. -/
theorem retained_generation {g : Option U64} {a b : U64} (hg : g = some a) (h : g = none ∨ g = some b) : a = b := by
  subst hg
  rcases h with h | h
  · cases h
  · exact Option.some.inj h

/-- The store `package_store` selects for a stage from the previous checker's store `s`: at a retained
generation it keeps the ghost and the local context, at a new generation it starts from the initial
ghost. -/
theorem stage_store_inv {W W' : World} {G : Ghost} {s s' : nbe.Store} {ev : env.Environment}
    {ctx : synthetic.Context} {inp taken : parse.Input}
    (hX : WorldExtends W W') (hs : StoreInv W G s ev) (hck : inp.checks = s)
    (hsel : parse.Input.package_store inp ctx = Result.ok (s', taken)) (native : NativeOK W' ⟨s', ev⟩)
    (nativeOld : synthetic.Context.impl.known ctx = Result.ok s.verdict_known → NativeOK W' ⟨s, ev⟩) :
    ∃ G', StoreInv W' G' s' ev ∧ ((G' = G ∧ s'.context = s.context) ∨ (G' = Ghost.init ∧ s'.context = 0#u32)) := by
  obtain ⟨fresh, selected, -, -, hfc, hst⟩ := package_store_fields hsel
  rw [hck] at hfc
  obtain ⟨G', hs1, -, hret, hres⟩ := store_for_context_inv (W := W') (G := G) (env := ev)
    (fun _ => ⟨s'.native, hs.mono_world_with_native hX (show NativeOK W' ⟨{ s with native := s'.native }, ev⟩
      from fun n yes hm => native n yes hm)⟩) nativeOld hfc
  have hs2 : StoreInv W' G' s' ev := by
    rw [hst]
    exact hs1.mono_world_with_native (WorldExtends.refl _) (by rw [hst] at native; exact native)
  refine ⟨G', hs2, ?_⟩
  by_cases hr : s.generation = none ∨ s.generation = some ctx.generation
  · obtain ⟨hg, hc⟩ := hret hr
    exact .inl ⟨hg, by rw [hst]; exact hc⟩
  · cases hgen : s.generation with
    | none => exact absurd (.inl hgen) hr
    | some g =>
      obtain ⟨hg, hc, -⟩ := hres g hgen fun e => hr (.inr (e ▸ hgen))
      exact .inr ⟨hg, by rw [hst]; exact hc⟩

/-- A stage's continuing checker over the store `package_store` selected from the previous checker's
store: its engine satisfies `Inv` and `OuterOK` in a world extending the previous checker's, with the
previous ghost locals at a retained generation and none at a new one. -/
theorem phase_selected {rows rows' : U32 → Option env.Decl} {ck ck2 : check.Checker} {G : Ghost} {Δ : Ctx}
    {ev' : env.Environment} {ctx' : synthetic.Context} {s' : nbe.Store} {inp taken : parse.Input}
    {params : alloc.vec.Vec U32} {unsafe_ : Bool}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hE' : EnvOK ck.en.t ev' ctx' rows') (hsub : ∀ n d, rows n = some d → rows' n = some d)
    (hnames : ArenaExtends ck.en.env.names ev'.names)
    (hkn : nbe.Known.new ev' ctx' = Result.ok ck.en.known) (hKO : KnownOK ev' ctx' ck.en.known)
    (hauth : ∀ n, NativeMatch ck.en.t ck.en.env ck.en.context n → NativeMatch ck.en.t ev' ctx' n)
    (hck : inp.checks = ck.en.s) (hsel : parse.Input.package_store inp ctx' = Result.ok (s', taken))
    (native : NativeOK (engineWorld ck2.en) ⟨s', ev'⟩)
    (nativeOld : synthetic.Context.impl.known ctx' = Result.ok ck.en.s.verdict_known →
      NativeOK (engineWorld ck2.en) ⟨ck.en.s, ev'⟩)
    (hNat : ∀ n, (engineWorld ck2.en).authorized n → NatReservedOK (engineWorld ck2.en))
    (h : check.Checker.continuing ck.en.t ev' ctx' s' params unsafe_ ck.en.locals ck.en.local_binders = Result.ok ck2) :
    ∃ G' Δ', Inv (engineWorld ck2.en) G' Δ' ck2.en ∧ OuterOK rows' ck2.en ∧
      WorldExtends (engineWorld ck.en) (engineWorld ck2.en) ∧ (G'.locals = G.locals ∨ G'.locals = Ghost.init.locals) ∧
      ck2.en.locals = ck.en.locals ∧ ck2.en.local_binders = ck.en.local_binders ∧ ck2.en.t = ck.en.t ∧
      ck2.en.env = ev' ∧ ck2.en.context = ctx' ∧ ck2.gadgets = none ∧
      Δ'.params = params.val ∧ Δ'.unsafe_ = unsafe_ ∧ Δ'.partial_ = false := by
  have hX := continuing_extends ho hE' hsub hnames hkn hauth h
  obtain ⟨G', hst, hcase⟩ :=
    stage_store_inv (ev := ev') hX (StoreInv.env_grow hinv.toStoreInv ho.env hE' hsub) hck hsel native nativeOld
  have hopen : ∀ (lid : Nat) (l : LocalCode), G'.locals s'.context.val lid = some l →
      ∃ tyExpr, ck.en.locals.val[l.index]? = some (tyExpr, l.value) ∧
        Evidence (engineWorld ck2.en) G'.locals (.dependent s'.context.val) (.eval CEnv.empty tyExpr l.ty) := by
    rcases hcase with ⟨rfl, hc⟩ | ⟨rfl, -⟩
    · rw [hc]; exact hinv.openLocals_mono hX
    · intro _ _ hl; cases hl
  obtain ⟨G'', Δ', hinv2, ho2, -, hGl, rest⟩ :=
    phase_continuing ho hE' hsub hnames hkn hKO hauth hst hopen hNat h
  refine ⟨G'', Δ', hinv2, ho2, hX, ?_, rest⟩
  rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact .inl hGl
  · exact .inr hGl

/-- A stage's fresh checker over the store `package_store` selected from the previous checker's store,
at grown terms: its engine satisfies `Inv` and `OuterOK` in a world extending the previous checker's. -/
theorem phase_selected_fresh {rows rows' : U32 → Option env.Decl} {ck ck2 : check.Checker} {G : Ghost} {Δ : Ctx}
    {t' : term.Terms} {ev' : env.Environment} {ctx' : synthetic.Context} {s' : nbe.Store} {inp taken : parse.Input}
    {params : alloc.vec.Vec U32} {unsafe_ : Bool}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hok : StoreOK t'.u.levels t'.scope) (hlw : LevelArenaWF t'.u.levels) (hinst : InstOK t')
    (hE' : EnvOK t' ev' ctx' rows') (hsub : ∀ n d, rows n = some d → rows' n = some d)
    (hxN : TermArenasExtend ck.en.t.scope t'.scope) (hxL : ArenaExtends ck.en.t.u.levels t'.u.levels)
    (hnames : ArenaExtends ck.en.env.names ev'.names)
    (hkn : nbe.Known.new ev' ctx' = Result.ok ck.en.known) (hKO : KnownOK ev' ctx' ck.en.known)
    (hauth : ∀ n, NativeMatch ck.en.t ck.en.env ck.en.context n → NativeMatch t' ev' ctx' n)
    (hck : inp.checks = ck.en.s) (hsel : parse.Input.package_store inp ctx' = Result.ok (s', taken))
    (native : NativeOK (engineWorld ck2.en) ⟨s', ev'⟩)
    (nativeOld : synthetic.Context.impl.known ctx' = Result.ok ck.en.s.verdict_known →
      NativeOK (engineWorld ck2.en) ⟨ck.en.s, ev'⟩)
    (hNat : ∀ n, (engineWorld ck2.en).authorized n → NatReservedOK (engineWorld ck2.en))
    (h : check.Checker.with_safety t' ev' ctx' s' params unsafe_ = Result.ok ck2) :
    ∃ G' Δ', Inv (engineWorld ck2.en) G' Δ' ck2.en ∧ OuterOK rows' ck2.en ∧
      WorldExtends (engineWorld ck.en) (engineWorld ck2.en) ∧ StoreInv (engineWorld ck2.en) G' ck2.en.s ev' ∧
      ck2.en.t = t' ∧ ck2.en.env = ev' ∧ ck2.en.context = ctx' ∧ ck2.en.known = ck.en.known ∧
      ck2.en.locals.val = [] ∧ Δ'.params = params.val ∧ Δ'.unsafe_ = unsafe_ ∧
      Δ'.partial_ = false ∧ ck2.gadgets = none := by
  obtain ⟨ht, hev, hctx, hknew, -, -, -, -⟩ := checker_with_safety_fields h
  have hkn' : ck2.en.known = ck.en.known := Result.ok_injective (hknew.symm.trans hkn)
  have hW : WorldOf t' ev' ctx' ck.en.known (engineWorld ck2.en) := fun en ht' hev' hc' hk' =>
    engineWorld_congr (ht'.trans ht.symm) (hev'.trans hev.symm) (hc'.trans hctx.symm) (hk'.trans hkn'.symm)
  have hX : WorldExtends (engineWorld ck.en) (engineWorld ck2.en) :=
    engineWorld_extends_grow (by rw [ht]; exact hxN) (by rw [ht]; exact hxL) ho.env.table
      (by rw [hev]; exact hE'.table) hsub ho.env.namesWF (by rw [hev]; exact hE'.namesWF) (by rw [hev]; exact hnames)
      hkn' (fun n ha => by rw [ht, hev, hctx]; exact hauth n ha)
  obtain ⟨G', hst, -⟩ :=
    stage_store_inv (ev := ev') hX (StoreInv.env_grow hinv.toStoreInv ho.env hE' hsub) hck hsel native nativeOld
  obtain ⟨G'', Δ', hinv2, ho2, -, hst2, ht2, hev2, hctx2, hkn2, hl, hm, hpar, huns, hpart, hgad⟩ :=
    checker_with_safety_ok (rows := rows') h hok hlw hinst hE' hkn hKO hW hNat hst
  exact ⟨G'', Δ', hinv2, ho2, hX, hst2, ht2, hev2, hctx2, hkn2, hl, hm, hpar, huns, hpart, hgad⟩

/-- The store `package_store` selects at a context of a new generation, from a store of an older one: its
values start afresh, so it satisfies the store invariant under the initial ghost in any world that
authorizes its verdicts, with no relation to the previous store's world. -/
theorem stage_store_inv_reset {W' : World} {s s' : nbe.Store} {ev : env.Environment}
    {ctx : synthetic.Context} {inp taken : parse.Input} {g : U64}
    (hck : inp.checks = s) (hg : s.generation = some g) (hne : g ≠ ctx.generation)
    (hsel : parse.Input.package_store inp ctx = Result.ok (s', taken)) (native : NativeOK W' ⟨s', ev⟩)
    (nativeOld : synthetic.Context.impl.known ctx = Result.ok s.verdict_known → NativeOK W' ⟨s, ev⟩) :
    StoreInv W' Ghost.init s' ev ∧ s'.context = 0#u32 := by
  obtain ⟨fresh, selected, -, -, hfc, hst⟩ := package_store_fields hsel
  rw [hck] at hfc
  have hret : ¬ (s.generation = none ∨ s.generation = some ctx.generation) := by
    rintro (h | h) <;> rw [hg] at h
    · cases h
    · exact hne (Option.some.inj h)
  obtain ⟨G', hs1, -, -, hres⟩ := store_for_context_inv (W := W') (G := Ghost.init) (env := ev)
    (fun hr => absurd hr hret) nativeOld hfc
  obtain ⟨rfl, hc, -⟩ := hres g hg hne
  refine ⟨?_, by rw [hst]; exact hc⟩
  rw [hst]
  exact hs1.mono_world_with_native (WorldExtends.refl _) (by rw [hst] at native; exact native)

/-- A stage's continuing checker over the store `package_store` selected at a context of a new generation:
its engine satisfies `Inv` and `OuterOK` in its own world, at the context's known record, under the initial
ghost, with no relation to the previous checker's world. No reopened local is materialized at entry; the
stage's run materializes a local on first use by evaluating its source type in the stage's own store and
world, which is all the invariant asks of a local (`OpenLocalsOK`). -/
theorem phase_selected_reset {rows rows' : U32 → Option env.Decl} {ck ck2 : check.Checker}
    {ev' : env.Environment} {ctx' : synthetic.Context} {s' : nbe.Store} {inp taken : parse.Input}
    {params : alloc.vec.Vec U32} {unsafe_ : Bool} {kn' : nbe.Known} {g : U64}
    (ho : OuterOK rows ck.en) (hE' : EnvOK ck.en.t ev' ctx' rows')
    (hkn : nbe.Known.new ev' ctx' = Result.ok kn') (hKO : KnownOK ev' ctx' kn')
    (hck : inp.checks = ck.en.s) (hg : ck.en.s.generation = some g) (hne : g ≠ ctx'.generation)
    (hsel : parse.Input.package_store inp ctx' = Result.ok (s', taken))
    (native : NativeOK (engineWorld ck2.en) ⟨s', ev'⟩)
    (nativeOld : synthetic.Context.impl.known ctx' = Result.ok ck.en.s.verdict_known →
      NativeOK (engineWorld ck2.en) ⟨ck.en.s, ev'⟩)
    (hNat : ∀ n, (engineWorld ck2.en).authorized n → NatReservedOK (engineWorld ck2.en))
    (h : check.Checker.continuing ck.en.t ev' ctx' s' params unsafe_ ck.en.locals ck.en.local_binders = Result.ok ck2) :
    ∃ G' Δ', Inv (engineWorld ck2.en) G' Δ' ck2.en ∧ OuterOK rows' ck2.en ∧ G'.locals = Ghost.init.locals ∧
      ck2.en.locals = ck.en.locals ∧ ck2.en.local_binders = ck.en.local_binders ∧ ck2.en.t = ck.en.t ∧
      ck2.en.env = ev' ∧ ck2.en.context = ctx' ∧ ck2.en.known = kn' ∧ ck2.gadgets = none ∧
      Δ'.params = params.val ∧ Δ'.unsafe_ = unsafe_ ∧ Δ'.partial_ = false := by
  obtain ⟨ht2, hev2, hctx2, hkn2⟩ := checker_continuing_fields h
  have hkn2' : ck2.en.known = kn' := Result.ok_injective (hkn2.symm.trans hkn)
  have hW : WorldOf ck.en.t ev' ctx' kn' (engineWorld ck2.en) := fun en ht hev hc hk =>
    engineWorld_congr (ht.trans ht2.symm) (hev.trans hev2.symm) (hc.trans hctx2.symm) (hk.trans hkn2'.symm)
  obtain ⟨hst, -⟩ := stage_store_inv_reset (ev := ev') hck hg hne hsel native nativeOld
  obtain ⟨G'', Δ', hinv2, ho2, -, -, hGl, -, -, -, hloc, hlb, hte, heve, hm, hgad, hpar, huns, hpart⟩ :=
    checker_continuing_ok (rows := rows') h ho.store ho.levels ho.inst hE' hkn hKO hW hNat hst
      (fun _ _ hl => by simp [Ghost.init] at hl)
  exact ⟨G'', Δ', hinv2, ho2, hGl, hloc, hlb, hte, heve, hctx2, hkn2', hm, hgad, hpar, huns, hpart⟩

/-- A stage's fresh checker over the store `package_store` selected at a context of a new generation: its
engine satisfies `Inv` and `OuterOK` in its own world, at the context's known record, under the initial
ghost. -/
theorem phase_selected_fresh_reset {rows' : U32 → Option env.Decl} {ck ck2 : check.Checker}
    {t' : term.Terms} {ev' : env.Environment} {ctx' : synthetic.Context} {s' : nbe.Store} {inp taken : parse.Input}
    {params : alloc.vec.Vec U32} {unsafe_ : Bool} {kn' : nbe.Known} {g : U64}
    (hok : StoreOK t'.u.levels t'.scope) (hlw : LevelArenaWF t'.u.levels) (hinst : InstOK t')
    (hE' : EnvOK t' ev' ctx' rows') (hkn : nbe.Known.new ev' ctx' = Result.ok kn') (hKO : KnownOK ev' ctx' kn')
    (hck : inp.checks = ck.en.s) (hg : ck.en.s.generation = some g) (hne : g ≠ ctx'.generation)
    (hsel : parse.Input.package_store inp ctx' = Result.ok (s', taken))
    (native : NativeOK (engineWorld ck2.en) ⟨s', ev'⟩)
    (nativeOld : synthetic.Context.impl.known ctx' = Result.ok ck.en.s.verdict_known →
      NativeOK (engineWorld ck2.en) ⟨ck.en.s, ev'⟩)
    (hNat : ∀ n, (engineWorld ck2.en).authorized n → NatReservedOK (engineWorld ck2.en))
    (h : check.Checker.with_safety t' ev' ctx' s' params unsafe_ = Result.ok ck2) :
    ∃ G' Δ', Inv (engineWorld ck2.en) G' Δ' ck2.en ∧ OuterOK rows' ck2.en ∧
      StoreInv (engineWorld ck2.en) G' ck2.en.s ev' ∧
      ck2.en.t = t' ∧ ck2.en.env = ev' ∧ ck2.en.context = ctx' ∧ ck2.en.known = kn' ∧
      ck2.en.locals.val = [] ∧ Δ'.params = params.val ∧ Δ'.unsafe_ = unsafe_ ∧
      Δ'.partial_ = false ∧ ck2.gadgets = none := by
  obtain ⟨ht, hev, hctx, hknew, -, -, -, -⟩ := checker_with_safety_fields h
  have hkn' : ck2.en.known = kn' := Result.ok_injective (hknew.symm.trans hkn)
  have hW : WorldOf t' ev' ctx' kn' (engineWorld ck2.en) := fun en ht' hev' hc' hk' =>
    engineWorld_congr (ht'.trans ht.symm) (hev'.trans hev.symm) (hc'.trans hctx.symm) (hk'.trans hkn'.symm)
  obtain ⟨hst, -⟩ := stage_store_inv_reset (ev := ev') hck hg hne hsel native nativeOld
  obtain ⟨G'', Δ', hinv2, ho2, -, hst2, ht2, hev2, hctx2, hkn2, hl, hm, hpar, huns, hpart, hgad⟩ :=
    checker_with_safety_ok (rows := rows') h hok hlw hinst hE' hkn hKO hW hNat hst
  exact ⟨G'', Δ', hinv2, ho2, hst2, ht2, hev2, hctx2, hkn2, hl, hm, hpar, huns, hpart, hgad⟩

end Layered.Check
