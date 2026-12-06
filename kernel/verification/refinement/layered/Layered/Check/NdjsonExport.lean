import Layered.Check.ExportMetalean
import Layered.Check.EntryPointsSoundness

/-!
# The Admission Premise of an Export Inductive Record

`inductive_add_export_metalean_sound` (`ExportMetalean.lean`) admits a safe block with supplied recursors
once the binding obligations of its logical entry hold for the run's intermediate states. `ExportIndAdmit`
states those obligations for every run of `inductive.add` from `input` to `out`, as the typed
`declareInductive` step states them (`hIndAdmit`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean Metalean.Checker.Value CategoryTheory
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `inductive_add_export_metalean_sound` with its binding obligations given for every run
(`ExportIndAdmit`): the safe Export block is admitted as `I`, the read leaves the physical facts of its output,
and the logical world moves by a declaration-stream step to the block's world with the omitted recursors
dropped from the binding table `B₂`. -/
theorem inductive_add_export_step
    (hNP : NestedPassFrame) (hRA : RecursorNamesAuthFrame)
    (hbv : BuiltinsValidateFrame)
    (hccr : ComputationRulesFrame) (hNR : AuthorizedNatReserved)
    {rows : U32 → Option env.Decl} {input out : parse.Input} {v : json.Value} {kn knOut : nbe.Known}
    (hokI : StoreOK input.t.u.levels input.t.scope) (hlwI : LevelArenaWF input.t.u.levels)
    (hinstI : InstOK input.t) (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new input.env synthetic.Context.LIVE = Result.ok kn)
    (hstI : StoreInvAt input.t input.env kn input.checks) (hntI : NameTablesOK input.env)
    (hT : IngestTablesOK input) (hV : VisibleOK input)
    (hdcI : DepClosed input) (h : inductive.add input v = Result.ok (.Ok (), out))
    (hKOut : nbe.Known.new out.env synthetic.Context.LIVE = Result.ok knOut)
    {g₀ : GenContextC} {K₀ : U32 → Prop} {L₀ : LogicalWorld}
    (hL₀ : WorldAgreesC (staticWorld input.t input.env synthetic.Context.LIVE kn) g₀ K₀ L₀)
    (hL₀nd : L₀.nodes = arenaCell input.t.scope.nodes)
    (hL₀src : L₀.srcLevels = arenaCell input.t.u.levels)
    {ι : IndSig} (I : Inductive L₀.ζ ι) (g₁ : GenContextC) (K₁ : U32 → Prop) (ps₁ : List U32) (hnodup₁ : ps₁.Nodup)
    (u₁ p₁ : Bool) (B₁ B₂ : BindingTable (L₀.E.snoc (.inductive I)) L₀.pre.step)
    (hAdmit : ExportIndAdmit input out rows kn knOut g₀ L₀ I g₁ K₁ B₁ B₂) :
    (∃ rowsOut, EnvOK out.t out.env synthetic.Context.LIVE rowsOut) ∧
      StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧ NameTablesOK out.env ∧
      (∀ W', NativeOK W' ⟨out.checks, out.env⟩ → StoreInv W' Ghost.init out.checks out.env) ∧
      HolderOK out.t out.env out.checks.verdict_known out.checks.native ∧ DepClosed out ∧
      (MarksBelow input (arenaLen input.t.scope.nodes) → MarksBelow out (arenaLen input.t.scope.nodes)) ∧
      ArenaExtends input.t.scope.nodes out.t.scope.nodes ∧ ArenaExtends input.t.u.levels out.t.u.levels ∧
      InputOuterEq out input ∧
      (∀ n d, env.Environment.get out.env n = Result.ok (.Ok d) →
        TermClosed input.t d.ty ∧ (∀ val hints, d.kind = .Definition val hints → TermClosed input.t val) ∧
        ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
          TermClosed input.t r.rhs) ∧ ArenaExtends input.env.names out.env.names ∧ InductiveBlockWF L₀.E I ∧ Entry.SetSupported L₀.E (.inductive I) ∧
      (∀ n occ d, env.Environment.get input.env n = Result.ok (.Ok d) → B₁.resolve n = some occ →
        B₂.resolve n = some occ) ∧
      ∃ hE₁ : EnvWF (L₀.E.snoc (.inductive I)),
        WorldAgreesC (staticWorld out.t out.env synthetic.Context.LIVE knOut) g₁ K₁
          (LogicalWorld.mk (L₀.ζ.snoc (.inductive ι)) (L₀.E.snoc (.inductive I)) hE₁ L₀.pre.step B₂
            (arenaCell out.t.scope.nodes) (arenaCell out.t.u.levels) ps₁ hnodup₁ u₁ p₁) ∧
        ∃ st : DeclStreamStep ⟨staticWorld input.t input.env synthetic.Context.LIVE kn, g₀, K₀, L₀⟩
            ⟨staticWorld out.t out.env synthetic.Context.LIVE knOut, g₁, K₁,
              LogicalWorld.mk (L₀.ζ.snoc (.inductive ι)) (L₀.E.snoc (.inductive I)) hE₁ L₀.pre.step B₂
                (arenaCell out.t.scope.nodes) (arenaCell out.t.u.levels) ps₁ hnodup₁ u₁ p₁⟩,
          Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre := by
  unfold ExportIndAdmit at hAdmit
  obtain ⟨inds, ctors, header, recs, input1, input3, recnames, i0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
    a14, a15, a16, Hsafe⟩ :=
    inductive_add_export_metalean_sound hNP hRA hbv hccr hNR hokI hlwI hinstI hEI hKI hstI hntI hT hV hdcI h hKOut
      hL₀ hL₀nd hL₀src
  obtain ⟨s1, s2, s3, A1⟩ := hAdmit inds ctors header recs input1 input3 recnames i0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    a14 a15 a16
  obtain ⟨nst1, b1, H1⟩ := Hsafe s1 s2 s3
  obtain ⟨m0, A2⟩ := A1 nst1 b1
  obtain ⟨inp2, out4, decls, recursive, reflexive, nested, res, ils, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, H3⟩ := H1 m0
  have A3 := A2 inp2 out4 decls recursive reflexive nested res ils c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16
  obtain ⟨ck1, G1, Δ1, ul, params, pqs, names, levels, ds, ck3, G3, Δ3, shapes, ck5, G5, Δ5, b, t7, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35, d36, d37, d38, d39, d40, d41, H4⟩ := H3
  have A4 := A3 ck1 G1 Δ1 ul params pqs names levels ds ck3 G3 Δ3 shapes ck5 G5 Δ5 b t7 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 d32 d33 d34 d35 d36 d37 d38 d39 d40 d41
  obtain ⟨ck7, G7, Δ7, ck8, recps, kLike, elim, selfRec, Pv, Mv, Miv, Rs, Is, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, H5⟩ := H4
  have A5 := A4 ck7 G7 Δ7 ck8 recps kLike elim selfRec Pv Mv Miv Rs Is e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
  obtain ⟨dsSup, dsMeta, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, HFIN⟩ := H5
  obtain ⟨hnoOm, g_ck1, hnd0, hGkm, hFoot, hBlockFoot, hSpell, hRes, hNat, h0, hnsorts, hnparams, hnlevels, hnindices,
    o1, o2, o3, o4, o5, o6, o6k, o6a, o6b, o6c, o6d, o7, dec, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22⟩ := A5 dsSup dsMeta f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29
  have hDeclEqCk1 : ∀ n, (engineWorld ck1.en).decl n =
      (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n := fun n => by
    have hEW := engineWorld_eq_staticWorld (en := ck1.en) rfl rfl rfl rfl
    rw [hEW, staticWorld_decl_eq_rows d3, staticWorld_decl_eq_rows hEI]
  have hWACk1 : WorldAgreesC (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ)
      (LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
        (arenaCell ck1.en.t.scope.nodes) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false) := by
    let nodes₁' : Nat → Option expr_ast.Node := fun k =>
      if k < 2 ^ 32 then arenaCell ck1.en.t.scope.nodes k else arenaCell input.t.scope.nodes k
    let src₁' : Nat → Option level_ast.Univ := fun k =>
      if k < 2 ^ 32 then arenaCell ck1.en.t.u.levels k else arenaCell input.t.u.levels k
    have hN' : ∀ e : U32, arenaCell ck1.en.t.scope.nodes e.val = nodes₁' e.val := fun e => by
      have hlt : e.val < 2 ^ 32 := e.hBounds
      simp only [nodes₁', hlt, ↓reduceIte]
    have hS' : ∀ l : U32, arenaCell ck1.en.t.u.levels l.val = src₁' l.val := fun l => by
      have hlt : l.val < 2 ^ 32 := l.hBounds
      simp only [src₁', hlt, ↓reduceIte]
    have hW' := worldAgreesC_retarget hL₀ nodes₁' src₁' i0.d.params.val hnd0 false false
      (fun k nd hk => by
        rw [hL₀nd] at hk
        dsimp only [nodes₁']
        split
        · rename_i hlt
          have h2 := d2.node ⟨k, hlt⟩ nd (c6 k nd hk)
          rw [engineWorld_eq_staticWorld (en := ck1.en) rfl rfl rfl rfl] at h2; exact h2
        · exact hk)
      (fun k v hk => by
        rw [hL₀src] at hk
        dsimp only [src₁']
        split
        · rename_i hlt
          have h2 := d2.srcLevel ⟨k, hlt⟩ v (c7 k v hk)
          rw [engineWorld_eq_staticWorld (en := ck1.en) rfl rfl rfl rfl] at h2; exact h2
        · exact hk)
      (fun n _ _ hd _ => by rw [← hDeclEqCk1 n]; exact hd)
      (fun n occ hres => by rw [hDeclEqCk1 n]; exact hL₀.resolveSafe n occ hres)
      hFoot hSpell hGkm
      (fun e nd h => by rw [← hN' e]; rw [engineWorld_eq_staticWorld rfl rfl rfl rfl] at h; exact h)
      (fun e nd h => by rw [← hN' e] at h; rw [engineWorld_eq_staticWorld rfl rfl rfl rfl]; exact h)
      (fun l v h => by rw [← hS' l]; rw [engineWorld_eq_staticWorld rfl rfl rfl rfl] at h; exact h)
      (fun l v h => by
        rw [engineWorld_eq_staticWorld rfl rfl rfl rfl] at h
        exact rawUnivEval_congr_u32 (fun x => (hS' x).symm) (staticWorld_levels_eval l v h))
      hRes hNat
    exact worldAgreesC_congr_u32 hW' hN' hS'
  obtain ⟨-, hWF, hSS, hE₁, hWA₁, st, hst⟩ := HFIN (g₁ := g₁) (g_ck1 := g_ck1) (K₁ := K₁) hnd0 hGkm hWACk1 hBlockFoot I h0 hnsorts
    hnparams hnlevels hnindices o1 o2 o3 o4 o5 o6 o6k o6a o6b o6c o6d o7 ps₁ hnodup₁ u₁ p₁ B₁ dec q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22
  have hdn : (LogicalWorld.mk (L₀.ζ.snoc (.inductive ι)) (L₀.E.snoc (.inductive I)) hE₁ L₀.pre.step B₁
      (arenaCell out.t.scope.nodes) (arenaCell out.t.u.levels) ps₁ hnodup₁ u₁ p₁).drop (· ∈ omittedNames decls.val recs.val)
      (DroppedSpelling g₁ (· ∈ omittedNames decls.val recs.val)) =
      LogicalWorld.mk (L₀.ζ.snoc (.inductive ι)) (L₀.E.snoc (.inductive I)) hE₁ L₀.pre.step B₂
        (arenaCell out.t.scope.nodes) (arenaCell out.t.u.levels) ps₁ hnodup₁ u₁ p₁ := by
    rw [← hnoOm]; rfl
  rw [hdn] at hWA₁
  have hOld : ∀ n occ d, env.Environment.get input.env n = Result.ok (.Ok d) → B₁.resolve n = some occ →
      B₂.resolve n = some occ := by
    intro n occ d hg hr
    have hnot : n ∉ omittedNames decls.val recs.val := by
      intro hm
      unfold omittedNames at hm
      obtain ⟨hm, -⟩ := List.mem_filter.mp hm
      obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hm
      have := (env_get_rows hEI.table _ d).mp hg
      rw [f22 d' hd'] at this
      cases this
    rw [← hnoOm, drop_resolve hnot]
    exact hr
  refine ⟨⟨_, f12⟩, f3, f4, f5, f6, f11, f16, f17, ArenaExtends.trans f18 f7, ArenaExtends.trans f19 f8, f26, f27, f28, hWF, hSS,
    hOld, hE₁, hWA₁, ⟨st.stepPre, st.preEq, fun hW => ?_⟩, hst⟩
  have := st.preserves hW
  dsimp only at this
  rw [hdn] at this
  exact this

#print axioms inductive_add_export_step

end Layered.Check
