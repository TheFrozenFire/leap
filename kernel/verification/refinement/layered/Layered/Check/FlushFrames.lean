import Layered.Check.FlushBinds
import Layered.Check.StorePool
import Layered.Check.ParseSoundness
import Layered.Check.InputBuilders
import Layered.Check.InstallFrame
import Layered.Check.CtorFieldsWF
import Layered.Check.CtorWorld
import Layered.Check.QuotientDeclareSound
import Layered.Check.InternName
import Layered.Check.ValidateAll
import Layered.Check.EnvOKSteps
import Layered.Check.NativeAuthorization
import Layered.Check.Scoping
import Layered.Terms.Abstract
import LeapRefinement.Models.Host

/-!
# The flush pipeline of an input

Snapshots for checking, the worker dispatch loop and `submit_jobs`, the settlement of a pending batch in `finish`, and the composed `submit` and `flush`: what each keeps of the input's environment, terms, views and stores, and the dispatch facts of every spawned worker handle (its private fork of the frozen terms and the store it was given, popped from the pool or seeded with the base verdicts). The worker's own check is not described here.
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

private theorem staticWorld_decl_of_envOK_local {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows) {n : U32} {d : DeclInfo}
    (hd : (staticWorld t ev ctx kn).decl n = some d) :
    ∃ dRaw, rows n = some dRaw ∧ d = declInfo dRaw := by
  classical
  simp only [staticWorld] at hd
  split at hd
  · rename_i hex
    cases Option.some.inj hd
    obtain ⟨r, hr, hok⟩ := bind_eq_ok hex.choose_spec
    cases r with
    | Err e =>
      obtain ⟨e1, _, hok2⟩ := bind_eq_ok hok
      cases Result.ok_injective hok2
    | Ok dRaw =>
      have hdEq : dRaw = hex.choose := core.result.Result.Ok.inj (Result.ok_injective hok)
      rw [hdEq] at hr
      exact ⟨hex.choose, (env_get_rows hE.table n hex.choose).mp hr, rfl⟩
  · cases hd

private theorem cRowEdge_back_of_envOK {t₀ t₁ : term.Terms} {ev₀ ev₁ : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hE₀ : EnvOK t₀ ev₀ ctx rows)
    (hDeclEq : ∀ n, (staticWorld t₁ ev₁ ctx kn).decl n = (staticWorld t₀ ev₀ ctx kn).decl n)
    (hxN : ArenaExtends t₀.scope.nodes t₁.scope.nodes)
    {n m : U32} (he : CRowEdge (staticWorld t₁ ev₁ ctx kn) n m) :
    CRowEdge (staticWorld t₀ ev₀ ctx kn) n m := by
  have hxNode : ∀ e nd, (staticWorld t₀ ev₀ ctx kn).node e = some nd →
      (staticWorld t₁ ev₁ ctx kn).node e = some nd := fun e nd h => hxN e.val nd h
  have hRowOf : ∀ k d, (staticWorld t₀ ev₀ ctx kn).decl k = some d →
      ∃ dRaw, rows k = some dRaw ∧ d = declInfo dRaw := fun k d hd =>
    staticWorld_decl_of_envOK_local hE₀ hd
  cases he with
  | ty hd htm =>
    have hd₀ := (hDeclEq n).symm.trans hd
    obtain ⟨dRaw, hr, rfl⟩ := hRowOf n _ hd₀
    obtain ⟨raw, hraw, _⟩ := hE₀.tyClosed n dRaw hr
    exact .ty hd₀ (cTermNames_back hxNode (fun _ => rfl) htm hraw)
  | defVal hd hs hk htm =>
    have hd₀ := (hDeclEq n).symm.trans hd
    obtain ⟨dRaw, hr, rfl⟩ := hRowOf n _ hd₀
    obtain ⟨raw, hraw, _⟩ := hE₀.valueClosed n dRaw _ _ hr hk
    exact .defVal hd₀ hs hk (cTermNames_back hxNode (fun _ => rfl) htm hraw)
  | recRuleCtor hd hk hmem =>
    exact .recRuleCtor ((hDeclEq n).symm.trans hd) hk hmem
  | recRuleRhs hd hk hmem htm =>
    have hd₀ := (hDeclEq n).symm.trans hd
    obtain ⟨dRaw, hr, rfl⟩ := hRowOf n _ hd₀
    obtain ⟨raw, hraw, _⟩ := hE₀.rhsClosed n dRaw _ _ _ _ _ _ _ _ hr hk hmem
    exact .recRuleRhs hd₀ hk hmem (cTermNames_back hxNode (fun _ => rfl) htm hraw)
  | ctorInduct hd hk => exact .ctorInduct ((hDeclEq n).symm.trans hd) hk
  | recInduct hd hk => exact .recInduct ((hDeclEq n).symm.trans hd) hk
  | indCtor hd hk hmem => exact .indCtor ((hDeclEq n).symm.trans hd) hk hmem
  | indAll hd hk hmem => exact .indAll ((hDeclEq n).symm.trans hd) hk hmem

private theorem cFootprint_back_of_envOK {t₀ t₁ : term.Terms} {ev₀ ev₁ : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    {g : GenContextC} {K : U32 → Prop}
    (hE₀ : EnvOK t₀ ev₀ ctx rows)
    (hDeclEq : ∀ n, (staticWorld t₁ ev₁ ctx kn).decl n = (staticWorld t₀ ev₀ ctx kn).decl n)
    (hxN : ArenaExtends t₀.scope.nodes t₁.scope.nodes)
    {n : U32} (hfp : CFootprint (staticWorld t₁ ev₁ ctx kn) g K n) :
    CFootprint (staticWorld t₀ ev₀ ctx kn) g K n := by
  induction hfp with
  | ofKey hk => exact .ofKey hk
  | ofSpelling hs => exact .ofSpelling hs
  | step _ hedge ih => exact .step ih (cRowEdge_back_of_envOK hE₀ hDeclEq hxN hedge)

/-- Preserves `WorldAgreesC` and yields a reflexive `DeclStreamStep` across any pure
arena / name-table builder step (`str_name`, `num_name`, `level`, `node`) that leaves `decls`
and `authorized` unchanged and preserves `Known`. -/
theorem worldAgreesC_of_builder_step {t₀ t₁ : term.Terms} {ev₀ ev₁ : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    {g₀ : GenContextC} {K₀ : U32 → Prop} {L₀ : LogicalWorld}
    (hE₀ : EnvOK t₀ ev₀ ctx rows)
    (hL₀ : WorldAgreesC (staticWorld t₀ ev₀ ctx kn) g₀ K₀ L₀)
    (hL₀nd : L₀.nodes = arenaCell t₀.scope.nodes)
    (hL₀src : L₀.srcLevels = arenaCell t₀.u.levels)
    (hDeclEq : ∀ n, (staticWorld t₁ ev₁ ctx kn).decl n = (staticWorld t₀ ev₀ ctx kn).decl n)
    (hAuthEq : ∀ n, (staticWorld t₁ ev₁ ctx kn).authorized n = (staticWorld t₀ ev₀ ctx kn).authorized n)
    (hNatOpEq : ∀ n op, (staticWorld t₁ ev₁ ctx kn).decl n ≠ none →
      (staticWorld t₁ ev₁ ctx kn).natOp n = some op → (staticWorld t₀ ev₀ ctx kn).natOp n = some op)
    (hxN : ArenaExtends t₀.scope.nodes t₁.scope.nodes)
    (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    (hkm₁ : GenKnownMatch (staticWorld t₁ ev₁ ctx kn) g₀) :
    let L₁ : LogicalWorld := LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
      (arenaCell t₁.scope.nodes) (arenaCell t₁.u.levels) L₀.ps L₀.hnodup L₀.unsafe_ L₀.partial_
    WorldAgreesC (staticWorld t₁ ev₁ ctx kn) g₀ K₀ L₁ ∧
    ∃ st : DeclStreamStep ⟨staticWorld t₀ ev₀ ctx kn, g₀, K₀, L₀⟩
        ⟨staticWorld t₁ ev₁ ctx kn, g₀, K₀, L₁⟩,
      Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre := by
  let W₀ := staticWorld t₀ ev₀ ctx kn
  let W₁ := staticWorld t₁ ev₁ ctx kn
  let L₁ : LogicalWorld := LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
    (arenaCell t₁.scope.nodes) (arenaCell t₁.u.levels) L₀.ps L₀.hnodup L₀.unsafe_ L₀.partial_
  have hNodeEq : ∀ e nd, L₀.nodes e = some nd → L₁.nodes e = some nd := by
    intro e nd hnd; rw [hL₀nd] at hnd; exact hxN e nd hnd
  have hSrcEq : ∀ l v, L₀.srcLevels l = some v → L₁.srcLevels l = some v := by
    intro l v hlv; rw [hL₀src] at hlv; exact hxL l v hlv
  have hRoleRefl : ∀ {ζ : Sigs} (rc : RoleCoord (ζ := ζ)), rc.map Sigs.Prefix.refl = rc := by
    intro ζ rc; cases rc <;> rfl
  have hTeleMapRefl : ∀ {ζ : Sigs} {ℓ m n : Nat} (Δ : Metalean.Ctx ζ ℓ m n),
      Tele.map (fun _ e => Expr.map Sigs.Prefix.refl e) Δ = Δ := by
    intro ζ ℓ m n Δ
    induction Δ with
    | nil => rfl
    | snoc Δ' A ih =>
      change (Tele.map (fun _ e => Expr.map Sigs.Prefix.refl e) Δ').snoc (Expr.map Sigs.Prefix.refl A) = _
      have hA : Expr.map Sigs.Prefix.refl A = A := (Expr.functor ℓ _).map_id_apply ζ A
      rw [ih, hA]
  have hDecorRefl : ∀ {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (Sig.inductive ι)}
      (d : IndBlockDecor E η), d.map Env.Prefix.refl = d := by
    intro ζ E ι η d
    cases d with
    | mk perm sf op =>
      dsimp only [IndBlockDecor.map]
      congr 1
      funext s c
      exact hTeleMapRefl _
  have hBExtRefl : BindingTableExtends L₀.B L₁.B Env.Prefix.refl :=
    { pre_sigs := rfl
      resolve_mono := fun _ _ h => h
      coord_mono := fun _ rc h => by
        change L₁.B.coord _ = some (rc.map Sigs.Prefix.refl)
        rw [hRoleRefl]; exact h
      support_mono := fun _ _ h => h
      indDecor_mono := fun _ d h => by rw [hDecorRefl]; exact h }
  have hL₁ : WorldAgreesC W₁ g₀ K₀ L₁ :=
    { declSound := fun n d occ hd hres =>
        rowReadsAsC_lift_step (L₀ := L₀) (L₁ := L₁) Env.Prefix.refl hBExtRefl hNodeEq hSrcEq
          (fun _ dec₁ h => ⟨dec₁, h, (hDecorRefl dec₁).symm⟩)
          (hL₀.declSound n d occ (by rw [← hDeclEq n]; exact hd) hres)
      resolveSafe := fun n occ hres => by
        obtain ⟨d, hd, hs⟩ := hL₀.resolveSafe n occ hres
        exact ⟨d, by rw [hDeclEq n]; exact hd, hs⟩
      resolvesSafeFoot := fun n d hfp hd hs =>
        hL₀.resolvesSafeFoot n d (cFootprint_back_of_envOK hE₀ hDeclEq hxN hfp)
          (by rw [← hDeclEq n]; exact hd) hs
      spellingsAgree := fun sp hsp => by
        have hs0 := hL₀.spellingsAgree sp hsp
        cases hgr : g₀.resolve sp with
        | none => simpa [hgr] using hs0
        | some n =>
          simp only [hgr] at hs0 ⊢
          dsimp only [W₁]
          rw [hDeclEq n]
          exact hs0
      knownMatch := hkm₁
      nodesAgree := fun _ _ h => h
      nodesAgreeInv := fun _ _ h => h
      ctorCoordKind := fun n d occ {_} η sSort c hd hres hco =>
        hL₀.ctorCoordKind n d occ η sSort c (by rw [← hDeclEq n]; exact hd) hres hco
      srcLevelsAgree := fun _ _ h => h
      levelsAgree := fun l u hl => by
        classical
        simp only [W₁, staticWorld] at hl
        split at hl
        · rename_i hex; cases Option.some.inj hl
          exact rawUnivEval_of_lvlEval hex.choose_spec
        · cases hl
      reservedBuiltins :=
        ⟨fun n d hgr hd hs => hL₀.reservedBuiltins.1 n d hgr (by rw [← hDeclEq n]; exact hd) hs,
         fun n d hgr hd hs => hL₀.reservedBuiltins.2.1 n d hgr (by rw [← hDeclEq n]; exact hd) hs,
         fun n d hgr hd hs => hL₀.reservedBuiltins.2.2.1 n d hgr (by rw [← hDeclEq n]; exact hd) hs,
         fun n d hgr hd hs => hL₀.reservedBuiltins.2.2.2 n d hgr (by rw [← hDeclEq n]; exact hd) hs⟩
      nativeSound := fun cname op x y r occ rc hcls hnop hauth hnr hres hco => by
        have hcls0 : W₀.ClassIs cname .Definition := by
          unfold World.ClassIs World.cls at hcls ⊢; rw [← hDeclEq cname]; exact hcls
        have hdeclNe : W₁.decl cname ≠ none := by
          intro hnone
          unfold World.ClassIs World.cls at hcls
          rw [hnone] at hcls
          simp [classOf] at hcls
        have hnop0 : W₀.natOp cname = some op := hNatOpEq cname op hdeclNe hnop
        have hauth0 : W₀.authorized cname := by rw [← hAuthEq cname]; exact hauth
        have hnr0 : NativeResult W₀ op x y r := nativeResult_congr hDeclEq rfl hnr
        exact hL₀.nativeSound cname op x y r occ rc hcls0 hnop0 hauth0 hnr0 hres hco
      propProjMotiveOK := hL₀.propProjMotiveOK }
  exact ⟨hL₁, ⟨.refl, rfl, fun _ => hL₁⟩, .refl⟩

private theorem classify_decl_meta_ok {d : env.Decl} {cls flags : U8} {hgt : U32}
    (h : env.classify_decl_meta d.kind = Result.ok (cls, flags, hgt)) :
    codeClass cls = classOf (some (declInfo d)) ∧
    (((flags &&& 1#u8) != 0#u8) = true) ∧
    ((((flags &&& 2#u8) != 0#u8) = true) ↔ NonrecRow (some d)) := by
  unfold env.classify_decl_meta at h
  cases hk : d.kind with
  | Axiom =>
    rw [hk] at h; dsimp only at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
    constructor
    · intro hbad; simp at hbad
    · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
  | Opaque =>
    rw [hk] at h; dsimp only at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
    constructor
    · intro hbad; simp at hbad
    · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
  | Definition val hints =>
    rw [hk] at h; dsimp only at h
    cases hints with
    | Opaque =>
      dsimp only at h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
      constructor
      · intro hbad; simp at hbad
      · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
    | Abbrev =>
      dsimp only at h
      obtain ⟨i, hi, h⟩ := bind_eq_ok h
      simp only [lift, bind_ok] at h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hiEq : i = 8#u8 := (Result.ok_injective hi).symm
      subst hiEq
      refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
      constructor
      · intro hbad; simp at hbad
      · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
    | Regular rh =>
      dsimp only at h
      obtain ⟨i, hi, h⟩ := bind_eq_ok h
      simp only [lift, bind_ok] at h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hiEq : i = 4#u8 := (Result.ok_injective hi).symm
      subst hiEq
      refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
      constructor
      · intro hbad; simp at hbad
      · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
  | Constructor _ _ _ =>
    rw [hk] at h; dsimp only at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
    constructor
    · intro hbad; simp at hbad
    · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
  | Recursor _ _ _ _ _ _ _ =>
    rw [hk] at h; dsimp only at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
    constructor
    · intro hbad; simp at hbad
    · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
  | Inductive np ni ctors rec refl nst all res idx =>
    rw [hk] at h; dsimp only at h
    by_cases hni : ni = 0#usize
    · subst hni
      simp only [↓reduceIte] at h
      cases rec with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
        constructor
        · intro hbad; simp at hbad
        · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlen : alloc.vec.Vec.len ctors = 1#usize
        · simp only [hlen, ↓reduceIte, lift, bind_ok] at h
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          have hclen : ctors.val.length = 1 := by
            have := congrArg UScalar.val hlen; simpa [alloc.vec.Vec.len] using this
          refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
          exact ⟨fun _ => ⟨np, ctors, refl, nst, all, res, idx, hk, hclen⟩, fun _ => by decide⟩
        · simp only [hlen, ↓reduceIte] at h
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
          constructor
          · intro hbad; simp at hbad
          · rintro ⟨_, _, _, _, _, _, _, hbad, hclen⟩
            rw [hk] at hbad; cases hbad
            exact (hlen (UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using hclen))).elim
    · simp only [hni, ↓reduceIte] at h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine ⟨by simp only [codeClass, classOf, declInfo, hk]; rfl, by decide, ?_⟩
      constructor
      · intro hbad; simp at hbad
      · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad; exact (hni rfl).elim
  | Quot q =>
    rw [hk] at h; dsimp only at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hsEq : ∀ (t : String), t.toByteArray.size ≤ U32.max →
        Str.Insts.CoreCmpPartialEqStr.eq s (toStr t) = Result.ok (decide (q = t)) := by
      intro t ht
      change Str.Insts.CoreCmpEq.partialEqInst.eq s (toStr t) = Result.ok (decide (q = t))
      rw [lawfulEq_str]
      congr 1; simp only [strOfString_eq_toStr hs ht]
    have h4 : ("lift").toByteArray.size ≤ U32.max := by
      have : ("lift").toByteArray.size = 4 := by decide
      rw [this]; scalar_tac
    have h3s : ("ind").toByteArray.size ≤ U32.max := by
      have : ("ind").toByteArray.size = 3 := by decide
      rw [this]; scalar_tac
    have h4c : ("ctor").toByteArray.size ≤ U32.max := by
      have : ("ctor").toByteArray.size = 4 := by decide
      rw [this]; scalar_tac
    rw [hsEq "lift" h4, bind_ok] at h
    by_cases h1 : q = "lift"
    · simp only [h1, decide_true, ↓reduceIte] at h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine ⟨by simp only [codeClass, classOf, declInfo, hk, h1]; rfl, by decide, ?_⟩
      constructor
      · intro hbad; simp at hbad
      · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      rw [hsEq "ind" h3s, bind_ok] at h
      by_cases h2 : q = "ind"
      · simp only [h2, decide_true, ↓reduceIte] at h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        refine ⟨by simp only [codeClass, classOf, declInfo, hk, h2]; rfl, by decide, ?_⟩
        constructor
        · intro hbad; simp at hbad
        · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte] at h
        rw [hsEq "ctor" h4c, bind_ok] at h
        by_cases h3 : q = "ctor"
        · simp only [h3, decide_true, ↓reduceIte] at h
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          refine ⟨by simp only [codeClass, classOf, declInfo, hk, h3]; rfl, by decide, ?_⟩
          constructor
          · intro hbad; simp at hbad
          · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad
        · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          refine ⟨by simp only [codeClass, classOf, declInfo, hk, h1, h2, h3, ↓reduceIte]; rfl, by decide, ?_⟩
          constructor
          · intro hbad; simp at hbad
          · rintro ⟨_, _, _, _, _, _, _, hbad, _⟩; rw [hk] at hbad; cases hbad

private theorem checking_tables_loop_ok (e : env.Environment) (n_names : Usize)
    (m : storage.Map U32 (alloc.sync.Arc env.Decl)) :
    ∀ (iter : std.collections.hash.map.Iter U32 (alloc.sync.Arc env.Decl))
      (dense dense' : alloc.vec.Vec (Option (alloc.sync.Arc env.Decl)))
      («meta» meta' : alloc.vec.Vec env.DeclMeta),
      (iter.remaining.map Prod.fst).Nodup →
      dense.val.length = n_names.val →
      «meta».val.length = n_names.val →
      (∀ (n : U32), n.val < n_names.val →
        (∀ d, (n, d) ∈ iter.remaining → dense.val[n.val]? = some none)) →
      (∀ (n : U32) (d : env.Decl), dense.val[n.val]? = some (some d) →
        ∃ dm, «meta».val[n.val]? = some dm ∧
          codeClass dm.«class» = classOf (some (declInfo d)) ∧
          (((dm.flags &&& 1#u8) != 0#u8) = true) ∧
          ((((dm.flags &&& 2#u8) != 0#u8) = true) ↔ NonrecRow (some d))) →
      (∀ (n : U32), dense.val[n.val]? = some none →
        ∃ dm, «meta».val[n.val]? = some dm ∧
          codeClass dm.«class» = .Opaque ∧
          (((dm.flags &&& 1#u8) != 0#u8) = false) ∧
          (((dm.flags &&& 2#u8) != 0#u8) = false)) →
      env.Environment.checking_tables_loop iter e n_names dense «meta» m =
        Result.ok (dense', meta') →
      dense'.val.length = n_names.val ∧
      meta'.val.length = n_names.val ∧
      (∀ (n : U32), n.val < n_names.val →
        (∀ d, (n, d) ∈ iter.remaining → dense'.val[n.val]? = some (some d)) ∧
        ((∀ d, (n, d) ∉ iter.remaining) → dense'.val[n.val]? = dense.val[n.val]?)) ∧
      (∀ (n : U32) (d : env.Decl), dense'.val[n.val]? = some (some d) →
        ∃ dm, meta'.val[n.val]? = some dm ∧
          codeClass dm.«class» = classOf (some (declInfo d)) ∧
          (((dm.flags &&& 1#u8) != 0#u8) = true) ∧
          ((((dm.flags &&& 2#u8) != 0#u8) = true) ↔ NonrecRow (some d))) ∧
      (∀ (n : U32), dense'.val[n.val]? = some none →
        ∃ dm, meta'.val[n.val]? = some dm ∧
          codeClass dm.«class» = .Opaque ∧
          (((dm.flags &&& 1#u8) != 0#u8) = false) ∧
          (((dm.flags &&& 2#u8) != 0#u8) = false)) := by
  partial_induct env.Environment.checking_tables_loop
  intro loop ih iter dense dense' «meta» meta' hnd hdlen hmlen hfresh hsome hnone h
  beta_reduce at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next at hnext
  cases hEnt : iter.remaining with
  | nil =>
    rw [hEnt] at hnext
    have hinj := Prod.mk.inj (Result.ok_injective hnext)
    cases hinj.1
    have hout := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl, rfl⟩ := hout
    exact ⟨hdlen, hmlen, fun n _ => ⟨(fun _ hmem => by cases hmem), fun _ => rfl⟩, hsome, hnone⟩
  | cons hd tl =>
    rw [hEnt] at hnext hnd hfresh
    have hinj := Prod.mk.inj (Result.ok_injective hnext)
    obtain ⟨rfl, rfl⟩ := hinj
    rcases hd with ⟨nm, decl⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hNotInTl : ∀ d, (nm, d) ∉ tl := fun d hmem =>
      hnd.1 (List.mem_map.mpr ⟨(nm, d), hmem, rfl⟩)
    simp only [lift, bind_ok] at h
    obtain ⟨⟨dense1, meta1⟩, hstep, h⟩ := bind_eq_ok h
    have hStepSpec :
        dense1.val.length = n_names.val ∧ meta1.val.length = n_names.val ∧
        (∀ (n : U32), n.val < n_names.val →
          if n = nm then dense1.val[n.val]? = some (some decl)
          else dense1.val[n.val]? = dense.val[n.val]?) ∧
        (∀ (n : U32) (d : env.Decl), dense1.val[n.val]? = some (some d) →
          ∃ dm, meta1.val[n.val]? = some dm ∧
            codeClass dm.«class» = classOf (some (declInfo d)) ∧
            (((dm.flags &&& 1#u8) != 0#u8) = true) ∧
            ((((dm.flags &&& 2#u8) != 0#u8) = true) ↔ NonrecRow (some d))) ∧
        (∀ (n : U32), dense1.val[n.val]? = some none →
          ∃ dm, meta1.val[n.val]? = some dm ∧
            codeClass dm.«class» = .Opaque ∧
            (((dm.flags &&& 1#u8) != 0#u8) = false) ∧
            (((dm.flags &&& 2#u8) != 0#u8) = false)) := by
      split at hstep
      · rename_i hlt
        have hltVal : nm.val < n_names.val := by
          have : (UScalar.cast .Usize nm).val < n_names.val := hlt
          simpa [cast_usize_val] using this
        simp only [alloc.sync.Arc.deref, alloc.sync.Arc.clone] at hstep
        obtain ⟨⟨cls, flags, hgt⟩, hcls, hstep⟩ := bind_eq_ok hstep
        obtain ⟨⟨_, backM⟩, hmMut, hstep⟩ := bind_eq_ok hstep
        obtain ⟨⟨_, backD⟩, hdMut, hstep⟩ := bind_eq_ok hstep
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hstep)
        have hmEq : (backM { «class» := cls, flags, height := hgt }).val =
            «meta».val.set nm.val { «class» := cls, flags, height := hgt } := by
          rw [alloc.vec.Vec.index_mut_slice_index] at hmMut
          unfold alloc.vec.Vec.index_mut_usize at hmMut
          obtain ⟨_, _, hmMut⟩ := bind_eq_ok hmMut
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hmMut)
          simp only [alloc.vec.Vec.set_val_eq, cast_usize_val]
        have hdEq : (backD (some decl)).val = dense.val.set nm.val (some decl) := by
          rw [alloc.vec.Vec.index_mut_slice_index] at hdMut
          unfold alloc.vec.Vec.index_mut_usize at hdMut
          obtain ⟨_, _, hdMut⟩ := bind_eq_ok hdMut
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hdMut)
          simp only [alloc.vec.Vec.set_val_eq, cast_usize_val]
        obtain ⟨hcc, hpr, hnr⟩ := classify_decl_meta_ok hcls
        refine ⟨by rw [hdEq, List.length_set, hdlen], by rw [hmEq, List.length_set, hmlen], ?_, ?_, ?_⟩
        · intro n hn
          by_cases hne : n = nm
          · subst hne
            simp only [↓reduceIte, hdEq, List.getElem?_set_self (by rw [hdlen]; exact hn)]
          · have hnv : nm.val ≠ n.val := fun h0 => hne (UScalar.eq_of_val_eq h0.symm)
            simp only [hne, ↓reduceIte, hdEq, List.getElem?_set_ne hnv]
        · intro n d hdAt
          by_cases hne : n = nm
          · subst hne
            rw [hdEq, List.getElem?_set_self (by rw [hdlen]; exact hltVal)] at hdAt
            cases Option.some.inj (Option.some.inj hdAt)
            exact ⟨{ «class» := cls, flags, height := hgt },
              by rw [hmEq, List.getElem?_set_self (by rw [hmlen]; exact hltVal)], hcc, hpr, hnr⟩
          · have hnv : nm.val ≠ n.val := fun h0 => hne (UScalar.eq_of_val_eq h0.symm)
            rw [hdEq, List.getElem?_set_ne hnv] at hdAt
            obtain ⟨dm, hdm, h1, h2, h3⟩ := hsome n d hdAt
            exact ⟨dm, by rw [hmEq, List.getElem?_set_ne hnv]; exact hdm, h1, h2, h3⟩
        · intro n hdAt
          by_cases hne : n = nm
          · subst hne
            rw [hdEq, List.getElem?_set_self (by omega)] at hdAt
            cases hdAt
          · have hnv : nm.val ≠ n.val := fun h0 => hne (UScalar.eq_of_val_eq h0.symm)
            rw [hdEq, List.getElem?_set_ne hnv] at hdAt
            obtain ⟨dm, hdm, h1, h2, h3⟩ := hnone n hdAt
            exact ⟨dm, by rw [hmEq, List.getElem?_set_ne hnv]; exact hdm, h1, h2, h3⟩
      · rename_i hge
        have hgeVal : ¬ nm.val < n_names.val := by
          intro hlt; exact hge (by simpa [cast_usize_val] using hlt)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hstep)
        refine ⟨hdlen, hmlen, ?_, hsome, hnone⟩
        intro n hn
        have hne : n ≠ nm := fun h0 => hgeVal (h0 ▸ hn)
        simp [hne]
    obtain ⟨hd1len, hm1len, h1at, h1some, h1none⟩ := hStepSpec
    have hfresh1 : ∀ (n : U32), n.val < n_names.val →
        ∀ d, (n, d) ∈ tl → dense1.val[n.val]? = some none := by
      intro n hn d hmem
      have hne : n ≠ nm := fun h0 => hNotInTl d (h0 ▸ hmem)
      have h0 := h1at n hn
      simp only [hne, ↓reduceIte] at h0
      rw [h0]
      exact hfresh n hn d (List.mem_cons_of_mem _ hmem)
    obtain ⟨hd'len, hm'len, h'at, h'some, h'none⟩ :=
      ih ⟨tl⟩ dense1 dense' meta1 meta' hnd.2 hd1len hm1len hfresh1 h1some h1none h
    refine ⟨hd'len, hm'len, fun n hn => ⟨?_, ?_⟩, h'some, h'none⟩
    · intro d hmem
      rcases List.mem_cons.mp hmem with heq | hmemTl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have h2 := (h'at n hn).2 hNotInTl
        have h1 := h1at n hn
        simp only [↓reduceIte] at h1
        exact h2.trans h1
      · exact (h'at n hn).1 d hmemTl
    · intro hnot
      have hne : n ≠ nm := fun h0 => hnot decl (by subst h0; exact List.mem_cons_self)
      have hnotTl : ∀ d, (n, d) ∉ tl := fun d hmem => hnot d (List.mem_cons_of_mem _ hmem)
      have h2 := (h'at n hn).2 hnotTl
      have h1 := h1at n hn
      simp only [hne, ↓reduceIte] at h1
      exact h2.trans h1

/-- `env.Environment.checking_tables` produces a `CheckingCache` satisfying all `EnvRows` table
invariants (`dense`, `metaAbsent`, `metaClass`, `metaNonrec`, `metaPresent`). -/
private theorem checking_tables_envRows {ev : env.Environment} {rows : U32 → Option env.Decl}
    {cc : alloc.sync.Arc env.CheckingCache}
    (hE : EnvRows ev rows) (hNamed : ∀ n d, rows n = some d → n.val < arenaLen ev.names)
    (hNWF : InMemoryArenaWF ev.names)
    (h : env.Environment.checking_tables ev = Result.ok cc) :
    (∀ ds, (alloc.sync.Arc.deref cc).dense_decls = some ds →
      ∀ n : U32, (ds.val[n.val]?).join = rows n) ∧
    (∀ ms, (alloc.sync.Arc.deref cc).decl_meta = some ms →
      ∀ n : U32, ms.val[n.val]? = none → rows n = none) ∧
    (∀ ms, (alloc.sync.Arc.deref cc).decl_meta = some ms →
      ∀ (n : U32) m, ms.val[n.val]? = some m → codeClass m.«class» = classOf ((rows n).map declInfo)) ∧
    (∀ ms, (alloc.sync.Arc.deref cc).decl_meta = some ms →
      ∀ (n : U32) m, ms.val[n.val]? = some m → (((m.flags &&& 2#u8) != 0#u8) = true ↔ NonrecRow (rows n))) ∧
    (∀ ms, (alloc.sync.Arc.deref cc).decl_meta = some ms →
      ∀ (n : U32) m, ms.val[n.val]? = some m → (((m.flags &&& 1#u8) != 0#u8) = true ↔ (rows n).isSome)) := by
  unfold env.Environment.checking_tables at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  unfold storage.Map.is_local_only at hb
  have hbEq : b = core.option.Option.is_none (alloc.sync.Arc.deref ev.decls).flat :=
    (Result.ok_injective hb).symm
  obtain ⟨⟨dd, dm⟩, hpair, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hpair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpair)
    exact ⟨(fun _ h0 => by cases h0), (fun _ h0 => by cases h0), (fun _ h0 => by cases h0),
      (fun _ h0 => by cases h0), (fun _ h0 => by cases h0)⟩
  | true =>
    simp only [↓reduceIte] at hpair
    have hFlatNone : (alloc.sync.Arc.deref ev.decls).flat = none := by
      cases hf : (alloc.sync.Arc.deref ev.decls).flat with
      | none => rfl
      | some _ => rw [hf] at hbEq; cases hbEq
    obtain ⟨n_names, hn_names, hpair⟩ := bind_eq_ok hpair
    have hnLen : n_names.val = arenaLen ev.names := arena_len_spec hNWF hn_names
    obtain ⟨dense0, hdense0, hpair⟩ := bind_eq_ok hpair
    obtain ⟨dm0, hdm0, hpair⟩ := bind_eq_ok hpair
    obtain ⟨meta0, hmeta0, hpair⟩ := bind_eq_ok hpair
    obtain ⟨iter, hiter, hpair⟩ := bind_eq_ok hpair
    obtain ⟨⟨dense1, meta1⟩, hloop, hpair⟩ := bind_eq_ok hpair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpair)
    have hd0Val : dense0.val = List.replicate n_names.val none := by
      have hsp := alloc.vec.from_elem_spec
        (core.option.Option.Insts.CoreCloneClone (core.clone.CloneArc env.Decl)) none n_names rfl
      rw [hdense0, WP.spec_ok] at hsp; exact hsp.1
    have hm0Val : meta0.val = List.replicate n_names.val dm0 := by
      have hsp := alloc.vec.from_elem_spec env.DeclMeta.Insts.CoreCloneClone dm0 n_names rfl
      rw [hmeta0, WP.spec_ok] at hsp; exact hsp.1
    have hdm0Eq : dm0 = { «class» := 0#u8, flags := 0#u8, height := 0#u32 } := by
      unfold env.DeclMeta.Insts.CoreDefaultDefault.default at hdm0
      exact (Result.ok_injective hdm0).symm
    have hIterSpec : iter.remaining.Perm (alloc.sync.Arc.deref ev.decls).«local».contents.entries ∧
        (iter.remaining.map Prod.fst).Nodup := by
      unfold storage.Map.local_entries at hiter
      simp only [alloc.sync.Arc.deref] at hFlatNone ⊢
      rw [hFlatNone] at hiter
      simp only [core.option.Option.is_none, Option.isNone, massert, ↓reduceIte, bind_ok] at hiter
      unfold std.collections.hash.map.HashMap.iter at hiter
      cases Result.ok_injective hiter
      have hp := KernelModel.mapOrder_perm (alloc.sync.Arc.deref ev.decls).«local»
      exact ⟨hp, (hp.map Prod.fst).nodup_iff.mpr (alloc.sync.Arc.deref ev.decls).«local».contents.unique⟩
    have hRowsMem : ∀ (n : U32) (d : env.Decl), (n, d) ∈ iter.remaining ↔ rows n = some d := by
      intro n d
      have hmap := hE.map n
      unfold Leap.EndStatement.lookupDeclInMap storage.Map.get at hmap
      simp only [alloc.sync.Arc.deref] at hFlatNone hmap
      rw [hFlatNone] at hmap
      unfold std.collections.hash.map.HashMap.get at hmap
      rw [KernelModel.search_spec _ _ id ⟨fun _ => rfl, Leap.Refinement.Models.eqSpec_u32⟩] at hmap
      have hlu : Option.map Prod.snd (List.find? (fun x => decide (x.1 = n)) ev.decls.«local».contents.entries) = rows n := by
        simp only [id, bind_ok] at hmap
        split at hmap
        · rename_i heq
          simp only [core.option.Option.is_none] at hmap
          convert heq.trans (Result.ok_injective hmap) using 3
          exact congrArg (@decide _) (Subsingleton.elim _ _)
        · convert Result.ok_injective hmap using 3
          exact congrArg (@decide _) (Subsingleton.elim _ _)
      rw [← hlu, hIterSpec.1.mem_iff]
      have huniq := (alloc.sync.Arc.deref ev.decls).«local».contents.unique
      simp only [alloc.sync.Arc.deref] at huniq ⊢
      constructor
      · intro hmem
        have hfind : ∃ p, ev.decls.«local».contents.entries.find? (fun p => decide (p.1 = n)) = some p := by
          cases hf : ev.decls.«local».contents.entries.find? (fun p => decide (p.1 = n)) with
          | none =>
            have hfa := List.find?_eq_none.mp hf (n, d) hmem
            simp at hfa
          | some p => exact ⟨p, rfl⟩
        obtain ⟨p, hp⟩ := hfind
        have hpMem : p ∈ ev.decls.«local».contents.entries := List.mem_of_find?_eq_some hp
        have hpFst : p.1 = n := of_decide_eq_true (by simpa using List.find?_some hp)
        have hpeq : p = (n, d) := by
          obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hpMem
          obtain ⟨j, hj, hdj⟩ := List.getElem_of_mem hmem
          have hij : i = j := by
            have hInj := (List.Nodup.getElem_inj_iff huniq (i := i) (j := j) (hi := by simpa using hi) (hj := by simpa using hj)).mp
            apply hInj
            simp only [List.getElem_map, hpi, hdj, hpFst]
          subst hij; rw [← hpi, hdj]
        rw [hp, hpeq]; rfl
      · intro hl
        cases hf : ev.decls.«local».contents.entries.find? (fun p => decide (p.1 = n)) with
        | none => rw [hf] at hl; cases hl
        | some p =>
          rw [hf] at hl
          have hps : p.2 = d := Option.some.inj hl
          have hpf : p.1 = n := of_decide_eq_true (by simpa using List.find?_some hf)
          have hpeq : p = (n, d) := Prod.ext hpf hps
          rw [← hpeq]; exact List.mem_of_find?_eq_some hf
    obtain ⟨hd1len, hm1len, hd1at, h1some, h1none⟩ :=
      checking_tables_loop_ok ev n_names (alloc.sync.Arc.deref ev.decls) iter dense0 dense1 meta0 meta1
        hIterSpec.2 (by rw [hd0Val, List.length_replicate]) (by rw [hm0Val, List.length_replicate])
        (fun n hn _ _ => by rw [hd0Val, List.getElem?_replicate]; simp [hn])
        (fun n d h0 => by rw [hd0Val, List.getElem?_replicate] at h0; split at h0 <;> cases h0)
        (fun n h0 => by
          have hn : n.val < n_names.val := by
            rw [hd0Val, List.getElem?_replicate] at h0
            split at h0
            · assumption
            · cases h0
          refine ⟨dm0, by rw [hm0Val, List.getElem?_replicate]; simp [hn], ?_, ?_, ?_⟩
          · rw [hdm0Eq]; rfl
          · rw [hdm0Eq]; decide
          · rw [hdm0Eq]; decide)
        hloop
    have hdJoin : ∀ n : U32, (dense1.val[n.val]?).join = rows n := by
      intro n
      cases hr : rows n with
      | none =>
        by_cases hn : n.val < n_names.val
        · have hnot : ∀ d, (n, d) ∉ iter.remaining := fun d hm => by
            rw [hRowsMem n d, hr] at hm; cases hm
          rw [(hd1at n hn).2 hnot, hd0Val, List.getElem?_replicate]
          simp [hn]
        · rw [List.getElem?_eq_none (by omega)]; rfl
      | some d =>
        have hn : n.val < n_names.val := by rw [hnLen]; exact hNamed n d hr
        rw [(hd1at n hn).1 d ((hRowsMem n d).mpr hr)]; rfl
    refine ⟨fun ds hds n => by cases Option.some.inj hds; exact hdJoin n,
      fun ms hms n hnone => by
        cases Option.some.inj hms
        have hge : n_names.val ≤ n.val := by
          by_contra hlt; rw [List.getElem?_eq_getElem (by omega)] at hnone; cases hnone
        cases hr : rows n with
        | none => rfl
        | some d =>
          have := hNamed n d hr; omega,
      fun ms hms n m hm => by
        cases Option.some.inj hms
        have hn : n.val < n_names.val := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hm; cases hm
        cases hr : rows n with
        | none =>
          have hdNone : dense1.val[n.val]? = some none := by
            have hnot : ∀ d, (n, d) ∉ iter.remaining := fun d hmem => by
              rw [hRowsMem n d, hr] at hmem; cases hmem
            rw [(hd1at n hn).2 hnot, hd0Val, List.getElem?_replicate]; simp [hn]
          obtain ⟨dm', hdm', hcc, _, _⟩ := h1none n hdNone
          rw [hm] at hdm'; cases Option.some.inj hdm'; exact hcc
        | some d =>
          have hdSome : dense1.val[n.val]? = some (some d) :=
            (hd1at n hn).1 d ((hRowsMem n d).mpr hr)
          obtain ⟨dm', hdm', hcc, _, _⟩ := h1some n d hdSome
          rw [hm] at hdm'; cases Option.some.inj hdm'; exact hcc,
      fun ms hms n m hm => by
        cases Option.some.inj hms
        have hn : n.val < n_names.val := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hm; cases hm
        cases hr : rows n with
        | none =>
          have hdNone : dense1.val[n.val]? = some none := by
            have hnot : ∀ d, (n, d) ∉ iter.remaining := fun d hmem => by
              rw [hRowsMem n d, hr] at hmem; cases hmem
            rw [(hd1at n hn).2 hnot, hd0Val, List.getElem?_replicate]; simp [hn]
          obtain ⟨dm', hdm', _, _, hnr⟩ := h1none n hdNone
          rw [hm] at hdm'; cases Option.some.inj hdm'
          simp [hnr, NonrecRow]
        | some d =>
          have hdSome : dense1.val[n.val]? = some (some d) :=
            (hd1at n hn).1 d ((hRowsMem n d).mpr hr)
          obtain ⟨dm', hdm', _, _, hnr⟩ := h1some n d hdSome
          rw [hm] at hdm'; cases Option.some.inj hdm'; exact hnr,
      fun ms hms n m hm => by
        cases Option.some.inj hms
        have hn : n.val < n_names.val := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hm; cases hm
        cases hr : rows n with
        | none =>
          have hdNone : dense1.val[n.val]? = some none := by
            have hnot : ∀ d, (n, d) ∉ iter.remaining := fun d hmem => by
              rw [hRowsMem n d, hr] at hmem; cases hmem
            rw [(hd1at n hn).2 hnot, hd0Val, List.getElem?_replicate]; simp [hn]
          obtain ⟨dm', hdm', _, hpr, _⟩ := h1none n hdNone
          rw [hm] at hdm'; cases Option.some.inj hdm'
          simp [hpr]
        | some d =>
          have hdSome : dense1.val[n.val]? = some (some d) :=
            (hd1at n hn).1 d ((hRowsMem n d).mpr hr)
          obtain ⟨dm', hdm', _, hpr, _⟩ := h1some n d hdSome
          rw [hm] at hdm'; cases Option.some.inj hdm'
          simp [hpr]⟩

/-- **Rust-faithful `snapshot_for_checking` framing (reconciles `O1` directly from `Kernel.Funs`):**
`env.Environment.snapshot_for_checking` preserves `decls`, `name_map`, `arenaLen`, `names` cells,
and `name_keys` cells on BOTH the snapshot `env1` and the updated parent `ev'`, leaves
`ev'.checking_cache = ev.checking_cache` and `ev'.name_intern = ev.name_intern`, and proves
`EnvOK` on `env1` (including its `some checking_tables` cache!) for every `EnvOK` on `ev`. -/
theorem snapshot_for_checking_framing {ev ev' : env.Environment}
    {env1 : alloc.sync.Arc env.Environment} {snap : env.SnapshotLease}
    (hNWF : InMemoryArenaWF ev.names) (hKWF : InMemoryArenaWF ev.name_keys)
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (h : env.Environment.snapshot_for_checking ev = Result.ok ((env1, snap), ev')) :
    ev'.decls = ev.decls ∧
    ev'.name_map = ev.name_map ∧
    ev'.name_intern = ev.name_intern ∧
    ev'.checking_cache = ev.checking_cache ∧
    InMemoryArenaWF ev'.names ∧ InMemoryArenaWF ev'.name_keys ∧
    arenaLen ev'.names = arenaLen ev.names ∧
    arenaLen ev'.name_keys = arenaLen ev.name_keys ∧
    (∀ k, arenaCell ev'.names k = arenaCell ev.names k) ∧
    (∀ k, arenaCell ev'.name_keys k = arenaCell ev.name_keys k) ∧
    (alloc.sync.Arc.deref env1).decls = ev.decls ∧
    (alloc.sync.Arc.deref env1).name_map = ev.name_map ∧
    InMemoryArenaWF (alloc.sync.Arc.deref env1).names ∧
    InMemoryArenaWF (alloc.sync.Arc.deref env1).name_keys ∧
    arenaLen (alloc.sync.Arc.deref env1).names = arenaLen ev.names ∧
    arenaLen (alloc.sync.Arc.deref env1).name_keys = arenaLen ev.name_keys ∧
    (∀ k, arenaCell (alloc.sync.Arc.deref env1).names k = arenaCell ev.names k) ∧
    (∀ k, arenaCell (alloc.sync.Arc.deref env1).name_keys k = arenaCell ev.name_keys k) ∧
    (∀ (t : term.Terms) (ctx : synthetic.Context) (rows : U32 → Option env.Decl),
      EnvOK t ev ctx rows → EnvOK t (alloc.sync.Arc.deref env1) ctx rows) := by
  unfold env.Environment.snapshot_for_checking at h
  obtain ⟨⟨b0, a0⟩, ha0, h⟩ := bind_eq_ok h
  obtain ⟨uMb0, hmb0, h⟩ := bind_eq_ok h
  cases uMb0
  have hb0 : b0 = true := massert_ok hmb0
  rw [hb0] at ha0
  obtain ⟨⟨b1, a1⟩, ha1, h⟩ := bind_eq_ok h
  obtain ⟨uMb1, hmb1, h⟩ := bind_eq_ok h
  cases uMb1
  have hb1 : b1 = true := massert_ok hmb1
  rw [hb1] at ha1
  obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h
  obtain ⟨⟨⟨nc, _⟩, np⟩, hnf, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨kc, _⟩, kp⟩, hkf, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  simp only [alloc.sync.Arc.new] at h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨⟨rfl, _⟩, rfl⟩ := hinj
  obtain ⟨hwn0, hln0, hcn0, _⟩ := arena_freeze_ok hNWF hArcGetMut ha0
  obtain ⟨hwk0, hlk0, hck0, _⟩ := arena_freeze_ok hKWF hArcGetMut ha1
  obtain ⟨hwnc, hwnp, hlnc, hlnp, hcnc, hcnp, _, _, _, _, _⟩ := arena_fork_leased_ok hwn0 hnf
  obtain ⟨hwkc, hwkp, hlkc, hlkp, hckc, hckp, _, _, _, _, _⟩ := arena_fork_leased_ok hwk0 hkf
  refine ⟨rfl, rfl, rfl, rfl, hwnp, hwkp, hlnp.trans hln0, hlkp.trans hlk0,
    fun k => (hcnp k).trans (hcn0 k), fun k => (hckp k).trans (hck0 k),
    rfl, rfl, hwnc, hwkc, hlnc.trans hln0, hlkc.trans hlk0,
    fun k => (hcnc k).trans (hcn0 k), fun k => (hckc k).trans (hck0 k), ?_⟩
  intro t ctx rows hE
  have hE0 : EnvRows { ev with names := a0, name_keys := a1 } rows :=
    { map := hE.table.map, names := hE.table.names, dense := hE.table.dense,
      metaAbsent := hE.table.metaAbsent, metaClass := hE.table.metaClass,
      metaNonrec := hE.table.metaNonrec, metaPresent := hE.table.metaPresent }
  obtain ⟨hdense, hma, hmc, hmn, hmp⟩ := checking_tables_envRows hE0
    (fun n d hd => by rw [hln0]; exact hE.rowsNamed n d hd) hwn0 ha2
  exact
    { table :=
        { map := hE.table.map
          names := hE.table.names
          dense := fun c ds hc hds => by cases Option.some.inj hc; exact hdense ds hds
          metaAbsent := fun c ms hc hms => by cases Option.some.inj hc; exact hma ms hms
          metaClass := fun c ms hc hms => by cases Option.some.inj hc; exact hmc ms hms
          metaNonrec := fun c ms hc hms => by cases Option.some.inj hc; exact hmn ms hms
          metaPresent := fun c ms hc hms => by cases Option.some.inj hc; exact hmp ms hms }
      tyClosed := hE.tyClosed
      valueClosed := hE.valueClosed
      rhsClosed := hE.rhsClosed
      resLevel := hE.resLevel
      ctorFields := hE.ctorFields
      reservedSafe := fun n d text hd hc ht =>
        hE.reservedSafe n d text hd (by rw [← (hcnc n.val).trans (hcn0 n.val)]; exact hc) ht
      reservedNamed := fun text n ht hr => by
        simp only [alloc.sync.Arc.deref] at hr ⊢
        rw [hcnc n.val, hcn0 n.val]
        exact hE.reservedNamed text n ht hr
      rowsNamed := fun n d hd => by
        simp only [alloc.sync.Arc.deref]
        rw [hlnc, hln0]
        exact hE.rowsNamed n d hd
      namesWF := hwnc
      quotKind := hE.quotKind }

/-- `env.Environment.retire_snapshot` preserves `decls`, `name_map`, `name_intern`,
`checking_cache`, `InMemoryArenaWF`, `arenaLen`, `arenaCell names`, `arenaCell name_keys`,
and `FlushNameTablesOK`. -/
theorem retire_snapshot_framing {ev ev' : env.Environment} {lease : env.SnapshotLease}
    (h : env.Environment.retire_snapshot ev lease = Result.ok ev') :
    ev'.decls = ev.decls ∧
    ev'.name_map = ev.name_map ∧
    ev'.name_intern = ev.name_intern ∧
    ev'.checking_cache = ev.checking_cache ∧
    ev'.names.base = ev.names.base ∧
    ev'.name_keys.base = ev.name_keys.base ∧
    arenaLen ev'.names = arenaLen ev.names ∧
    arenaLen ev'.name_keys = arenaLen ev.name_keys ∧
    (∀ k, arenaCell ev'.names k = arenaCell ev.names k) ∧
    (∀ k, arenaCell ev'.name_keys k = arenaCell ev.name_keys k) := by
  unfold env.Environment.retire_snapshot at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hnb, _, hln, hcn⟩ := arena_retire_ok ha
  obtain ⟨hkb, _, hlk, hck⟩ := arena_retire_ok ha1
  exact ⟨rfl, rfl, rfl, rfl, hnb, hkb, hln, hlk, hcn, hck⟩

private theorem settle_batch_loop_terms_stores (batch : Option parse.PendingBatch) :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (t : term.Terms)
      (b : Bool) (v : alloc.vec.Vec nbe.Store)
      (seen : alloc.vec.Vec Bool)
      (earliest panic1 : Option (Usize × (error_ast.Error error.Diagnostic)))
      (t' : term.Terms) (b' : Bool) (v' : alloc.vec.Vec nbe.Store)
      (seen' : alloc.vec.Vec Bool),
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
      parse.Input.settle_batch_loop iter t b v batch seen earliest panic1 =
        Result.ok (t', b', v', seen', none, none) →
      earliest = none ∧ panic1 = none ∧
      StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      arenaLen t'.scope.nodes = arenaLen t.scope.nodes ∧
      arenaLen t'.u.levels = arenaLen t.u.levels ∧
      (∀ k, arenaCell t'.scope.nodes k = arenaCell t.scope.nodes k) ∧
      (∀ k, arenaCell t'.scope.«meta» k = arenaCell t.scope.«meta» k) ∧
      (∀ k, arenaCell t'.u.levels k = arenaCell t.u.levels k) ∧
      (∀ s ∈ v'.val, s ∈ v.val ∨
        ∃ d ∈ iter.val, ∃ lr pan cov,
          parse.checkers.Handle.wait d.handle = Result.ok (.Ok (.Ok (), s, lr, pan, cov))) := by
  partial_induct parse.Input.settle_batch_loop
  intro loop ih iter t b v seen earliest panic1 t' b' v' seen' hok hlw hinst h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases intoIter_next_cases hnext with ⟨rfl, hemp⟩ | ⟨d, rfl, hcons⟩
  · simp only at h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨rfl, -, rfl, -, rfl, rfl⟩ := hinj
    exact ⟨rfl, rfl, hok, hlw, hinst, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ hs => .inl hs⟩
  · simp only at h
    obtain ⟨rwait, hwait, h⟩ := bind_eq_ok h
    obtain ⟨received, hrec, h⟩ := bind_eq_ok h
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    obtain ⟨⟨failure, maybe_store, lr, lost, covered⟩, hsettle, h⟩ := bind_eq_ok h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
    obtain ⟨⟨earliest1, panic2⟩, hfail, h⟩ := bind_eq_ok h
    obtain ⟨o1, _, h⟩ := bind_eq_ok h
    obtain ⟨pb, _, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.deref, alloc.vec.Vec.deref_mut,
      Aeneas.Std.uncurry_apply_pair, bind_ok] at h
    obtain ⟨⟨b1, s3⟩, _, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases b1 with
    | false => simp [massert] at h
    | true =>
      simp only [massert, ↓reduceIte, bind_ok] at h
      obtain ⟨hok1, hlw1, hinst1, hln1, hll1, hcn1, hcm1, hcl1⟩ := terms_retire_ok hok hlw hinst ht1
      obtain ⟨he1, hp2, hok', hlw', hinst', hln', hll', hcn', hcm', hcl', hst'⟩ :=
        ih iter1 t1 _ v1 { slice := s3 } earliest1 panic2 t' b' v' seen' hok1 hlw1 hinst1 h
      have hfailNone : failure = none ∧ earliest = none ∧ panic1 = none := by
        cases failure with
        | none =>
          have hinj := Prod.mk.inj (Result.ok_injective hfail)
          exact ⟨rfl, hinj.1.trans he1, hinj.2.trans hp2⟩
        | some f1 =>
          obtain ⟨⟨p3, back⟩, hif, hfail1⟩ := bind_eq_ok hfail
          simp only [Aeneas.Std.uncurry_apply_pair] at hfail1
          obtain ⟨p4, hke, hfail2⟩ := bind_eq_ok hfail1
          obtain ⟨best, rfl, -, -⟩ := keep_earliest_spec hke
          cases lost with
          | true =>
            simp only [↓reduceIte] at hif; cases Result.ok_injective hif
            cases Result.ok_injective hfail2; cases hp2
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hif; cases Result.ok_injective hif
            cases Result.ok_injective hfail2; cases he1
      obtain ⟨rfl, rfl, rfl⟩ := hfailNone
      obtain ⟨store, hrec_eq, hms⟩ := settle_worker_outcome_ok hsettle
      have hwaitOk : parse.checkers.Handle.wait d.handle =
          Result.ok (.Ok (.Ok (), store, lr, lost, covered)) := by
        unfold core.result.Result.ok at hrec
        cases rwait with
        | Ok res => cases Result.ok_injective hrec; cases hrec_eq; exact hwait
        | Err _ => cases Result.ok_injective hrec; cases hrec_eq
      refine ⟨rfl, rfl, hok', hlw', hinst', hln'.trans hln1, hll'.trans hll1,
        fun k => (hcn' k).trans (hcn1 k), fun k => (hcm' k).trans (hcm1 k),
        fun k => (hcl' k).trans (hcl1 k), fun s hs => ?_⟩
      rcases hst' s hs with hsv1 | ⟨d', hd', lr', pan', cov', hw'⟩
      · rw [hms] at hv1
        have hpushMem : s ∈ v.val ∨ s = store := by
          unfold alloc.vec.Vec.push at hv1
          dsimp only at hv1
          split at hv1
          · cases Result.ok_injective hv1; simpa using hsv1
          · simp at hv1
        rcases hpushMem with hsv | rfl
        · exact .inl hsv
        · exact .inr ⟨d, by rw [hcons]; exact .head _, lr, lost, covered, hwaitOk⟩
      · exact .inr ⟨d', by rw [hcons]; exact .tail _ hd', lr', pan', cov', hw'⟩

/-- **Full physical framing of `parse.Input.finish` (both `pending_batch = none` and `some pb`):**
frames `t` (`StoreOK`, `LevelArenaWF`, `InstOK`, `arenaLen`, all `arenaCell`s via `terms_retire_ok`),
`env` (`decls`, `name_map`, `name_intern`, `checking_cache`, `FlushNameTablesOK`, `EnvOK` via
`retire_snapshot_framing`), `context`, `checks`, `views`, `transaction`, `transaction_failed`, and
tracks every store returned to `inp'.stores`. -/
theorem finish_framing
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {inp inp' : parse.Input} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hnt : FlushNameTablesOK inp.env) (hE : EnvOK inp.t inp.env ctx rows)
    (h : parse.Input.finish inp = Result.ok (.Ok (), inp')) :
    inp'.pending.val = [] ∧
    inp'.pending_batch = none ∧
    inp'.jobs = inp.jobs ∧
    inp'.views = inp.views ∧
    inp'.transaction = inp.transaction ∧
    inp'.transaction_failed = inp.transaction_failed ∧
    inp'.context = inp.context ∧
    inp'.generations = inp.generations ∧
    inp'.checks = inp.checks ∧
    StoreOK inp'.t.u.levels inp'.t.scope ∧
    LevelArenaWF inp'.t.u.levels ∧
    InstOK inp'.t ∧
    arenaLen inp'.t.scope.nodes = arenaLen inp.t.scope.nodes ∧
    arenaLen inp'.t.u.levels = arenaLen inp.t.u.levels ∧
    (∀ k, arenaCell inp'.t.scope.nodes k = arenaCell inp.t.scope.nodes k) ∧
    (∀ k, arenaCell inp'.t.scope.«meta» k = arenaCell inp.t.scope.«meta» k) ∧
    (∀ k, arenaCell inp'.t.u.levels k = arenaCell inp.t.u.levels k) ∧
    inp'.env.decls = inp.env.decls ∧
    inp'.env.name_map = inp.env.name_map ∧
    inp'.env.name_intern = inp.env.name_intern ∧
    inp'.env.checking_cache = inp.env.checking_cache ∧
    (∀ k, arenaCell inp'.env.names k = arenaCell inp.env.names k) ∧
    (∀ k, arenaCell inp'.env.name_keys k = arenaCell inp.env.name_keys k) ∧
    FlushNameTablesOK inp'.env ∧
    EnvOK inp'.t inp'.env ctx rows ∧
    (∀ s ∈ inp'.stores.val, s ∈ inp.stores.val ∨
      ∃ d ∈ inp.pending.val, ∃ lr pan cov,
        parse.checkers.Handle.wait d.handle = Result.ok (.Ok (.Ok (), s, lr, pan, cov))) := by
  unfold parse.Input.finish at h
  simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨r, self1⟩, hset, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨rfl, rfl⟩ := hinj
  unfold parse.Input.settle_batch at hset
  simp only [core.option.Option.take, Aeneas.Std.uncurry_apply_pair] at hset
  obtain ⟨o1, _, hset⟩ := bind_eq_ok hset
  obtain ⟨iLen, _, hset⟩ := bind_eq_ok hset
  obtain ⟨seen0, _, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨v, v1⟩, htake, hset⟩ := bind_eq_ok hset
  obtain ⟨iter, hiter, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨t1, b1, v2, seen1, earliest, panic1⟩, hloop, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨self2, batch1, verdict⟩, hmatch, hset⟩ := bind_eq_ok hset
  have hv1_iter : v1.val = [] ∧ iter.val = inp.pending.val := by
    unfold core.mem.take at htake
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at htake
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htake)
    unfold alloc.vec.IntoIteratorVec.into_iter at hiter
    cases Result.ok_injective hiter
    exact ⟨rfl, rfl⟩
  have hver : verdict = .Ok () := by
    cases batch1 with
    | none =>
      obtain ⟨⟨r0, c0⟩, hme, hset⟩ := bind_eq_ok hset
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hset)
      exact (hMapErrOk verdict _ _ hme).1
    | some batch2 =>
      obtain ⟨self3, _, hset⟩ := bind_eq_ok hset
      obtain ⟨⟨r0, c0⟩, hme, hset⟩ := bind_eq_ok hset
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hset)
      exact (hMapErrOk verdict _ _ hme).1
  subst hver
  have hnp : panic1 = none ∧ earliest = none := by
    cases panic1 with
    | some _ => cases Result.ok_injective hmatch
    | none =>
      cases earliest with
      | some _ =>
        cases inp.pending_batch with
        | none =>
          obtain ⟨⟨_, _, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
          cases Result.ok_injective hmatch
        | some _ =>
          obtain ⟨⟨_, _, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
          cases Result.ok_injective hmatch
      | none => exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hnp
  simp only at hmatch
  obtain ⟨it1, hit1, hmatch⟩ := bind_eq_ok hmatch
  obtain ⟨⟨ball, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
  cases ball with
  | false => simp [massert] at hmatch
  | true =>
    simp only [Aeneas.Std.uncurry_apply_pair, massert, ↓reduceIte, bind_ok] at hmatch
    have hmInj := Result.ok_injective hmatch
    simp only [Prod.mk.injEq] at hmInj
    obtain ⟨rfl, rfl, -⟩ := hmInj
    obtain ⟨-, -, hok1, hlw1, hinst1, hln1, hll1, hcn1, hcm1, hcl1, hst1⟩ :=
      settle_batch_loop_terms_stores inp.pending_batch iter inp.t inp.large_checking_release
        inp.stores seen0 none none t1 b1 v2 seen1 hok hlw hinst hloop
    rw [hv1_iter.2] at hst1
    cases hpb : inp.pending_batch with
    | none =>
      rw [hpb] at hset
      obtain ⟨⟨r0, c0⟩, hme, hset⟩ := bind_eq_ok hset
      have h0 := Prod.mk.inj (Result.ok_injective hset)
      obtain ⟨rfl, rfl⟩ := h0
      have hc0 : c0 = t1 := (hMapErrOk _ _ _ hme).2
      subst hc0
      have hE' := envOK_of_cells_eq hE rfl rfl rfl hE.namesWF rfl (fun _ => rfl) hcn1 hll1
      exact ⟨hv1_iter.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hok1, hlw1, hinst1, hln1, hll1,
        hcn1, hcm1, hcl1, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, hnt, hE', hst1⟩
    | some pb =>
      rw [hpb] at hset
      obtain ⟨self3, hrel, hset⟩ := bind_eq_ok hset
      obtain ⟨⟨r0, c0⟩, hme, hset⟩ := bind_eq_ok hset
      have h0 := Prod.mk.inj (Result.ok_injective hset)
      obtain ⟨rfl, rfl⟩ := h0
      have hc0 : c0 = self3.t := (hMapErrOk _ _ _ hme).2
      subst hc0
      unfold parse.Input.release_batch at hrel
      simp only [core.mem.drop, bind_ok] at hrel
      obtain ⟨eRet, hret, hrel⟩ := bind_eq_ok hrel
      cases Result.ok_injective hrel
      obtain ⟨hdecls, hnm, hni, hcc, hnb, hkb, hlnE, hlkE, hcnE, hckE⟩ := retire_snapshot_framing hret
      have hwn' : InMemoryArenaWF eRet.names :=
        ⟨by rw [hnb]; exact hnt.1.unpacked, by rw [hnb]; exact hnt.1.baseLen, by rw [hlnE]; exact hnt.1.bounded⟩
      have hwk' : InMemoryArenaWF eRet.name_keys :=
        ⟨by rw [hkb]; exact hnt.2.1.unpacked, by rw [hkb]; exact hnt.2.1.baseLen, by rw [hlkE]; exact hnt.2.1.bounded⟩
      have hnt' := flushNameTablesOK_of_cells_eq hnt hnm hwn' hwk' hlnE hlkE hcnE hckE
      have hE' := envOK_of_cells_eq hE hdecls hnm hcc hwn' hlnE hcnE hcn1 hll1
      exact ⟨hv1_iter.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hok1, hlw1, hinst1, hln1, hll1,
        hcn1, hcm1, hcl1, hdecls, hnm, hni, hcc, hcnE, hckE, hnt', hE', hst1⟩

/-- `pooled_store` pops the pool's last store, or seeds a fresh store with a copy of the base verdicts when
the pool is empty; it changes nothing else. -/
theorem pooled_store_frame {inp rest : parse.Input} {s : nbe.Store} (h : inp.pooled_store = Result.ok (s, rest)) :
    rest = { inp with stores := rest.stores } ∧ rest.stores.val = inp.stores.val.dropLast ∧
      (s ∈ inp.stores.val ∨ ∃ hm, std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone core.clone.CloneU32
        core.clone.CloneBool rustc_hash.FxBuildHasher.Insts.CoreCloneClone core.clone.CloneGlobal
        inp.base_verdicts.2 = Result.ok hm ∧ nbe.Store.with_verdicts inp.base_verdicts.1 hm = Result.ok s) := by
  unfold parse.Input.pooled_store at h
  obtain ⟨⟨o, v⟩, hpop, h⟩ := bind_eq_ok h
  obtain ⟨hv, ho⟩ := vec_pop_last hpop
  cases o with
  | none =>
    obtain ⟨hm, hclone, h⟩ := bind_eq_ok h
    obtain ⟨st, hst, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨rfl, hv, .inr ⟨hm, hclone, hst⟩⟩
  | some st =>
    cases Result.ok_injective h
    exact ⟨rfl, hv, .inl (List.mem_of_getLast? ho.symm)⟩

/-- Direct induction on `parse.Input.dispatch_loop` (using no extra per-call contracts beyond
`Kernel.Funs`, its generated `FunsExternal` model, and Lean's standard axioms):
every dispatched handle `d ∈ dispatchedOut.val` is either already in `dispatched.val` or was
spawned by `parse.checkers.run` on `work.call_mut (wid, terms, st)` where `terms` came from
`term.Terms.fork_leased` and `st` came from `self.stores.pop().unwrap_or_default()`. -/
theorem dispatch_loop_workers_ok {W T1 : Type}
    (instOnce : core.ops.function.FnOnce W Unit
      (((core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)) ×
        nbe.Store × Bool × Bool × alloc.vec.Vec (Usize × Usize)) × Bool))
    (instMut : core.ops.function.FnMut T1 (Usize × term.Terms × nbe.Store) W)
    (Pwork : T1 → Prop) (hWorkKeep : ∀ w args w' cl, Pwork w → instMut.call_mut w args = Result.ok (cl, w') → Pwork w')
    (Pstore : nbe.Store → Prop)
    (bv : nbe.Known × std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global)
    (hSeed : ∀ hm s, std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone core.clone.CloneU32
      core.clone.CloneBool rustc_hash.FxBuildHasher.Insts.CoreCloneClone core.clone.CloneGlobal bv.2 = Result.ok hm →
      nbe.Store.with_verdicts bv.1 hm = Result.ok s → Pstore s)
    (tBase : term.Terms) :
    ∀ (iter : core.ops.range.Range Usize) (inp inp' : parse.Input) (work : T1)
      (disp disp' : alloc.vec.Vec parse.Dispatched),
      Pwork work →
      inp.base_verdicts = bv →
      (∀ s ∈ inp.stores.val, Pstore s) →
      StoreOK inp.t.u.levels inp.t.scope →
      LevelArenaWF inp.t.u.levels →
      InstOK inp.t →
      inp.t.scope.nodes.base = tBase.scope.nodes.base →
      inp.t.scope.«meta».base = tBase.scope.«meta».base →
      inp.t.u.levels.base = tBase.u.levels.base →
      (∀ k, arenaCell inp.t.scope.nodes k = arenaCell tBase.scope.nodes k) →
      (∀ k, arenaCell inp.t.scope.«meta» k = arenaCell tBase.scope.«meta» k) →
      (∀ k, arenaCell inp.t.u.levels k = arenaCell tBase.u.levels k) →
      parse.Input.dispatch_loop instOnce instMut iter inp work disp = Result.ok (.Ok disp', inp') →
      inp'.env = inp.env ∧ inp'.jobs = inp.jobs ∧ inp'.pending = inp.pending ∧
      inp'.pending_batch = inp.pending_batch ∧ inp'.views = inp.views ∧
      inp'.transaction = inp.transaction ∧ inp'.transaction_failed = inp.transaction_failed ∧
      inp'.context = inp.context ∧ inp'.generations = inp.generations ∧ inp'.checks = inp.checks ∧
      StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
      (∀ k, arenaCell inp'.t.scope.nodes k = arenaCell tBase.scope.nodes k) ∧
      (∀ k, arenaCell inp'.t.scope.«meta» k = arenaCell tBase.scope.«meta» k) ∧
      (∀ k, arenaCell inp'.t.u.levels k = arenaCell tBase.u.levels k) ∧
      (∀ s ∈ inp'.stores.val, Pstore s) ∧
      (∀ d ∈ disp'.val, d ∈ disp.val ∨
        ∃ (w0 : T1) (wid : Usize) (terms : term.Terms) (st : nbe.Store) (cl : W) (w1 : T1),
          Pwork w0 ∧ Pstore st ∧
          StoreOK terms.u.levels terms.scope ∧ LevelArenaWF terms.u.levels ∧ InstOK terms ∧
          terms.scope.nodes.private = true ∧ terms.scope.«meta».private = true ∧ terms.u.levels.private = true ∧
          terms.scope.nodes.tail.val = [] ∧ terms.scope.«meta».tail.val = [] ∧ terms.u.levels.tail.val = [] ∧
          terms.scope.nodes.base = tBase.scope.nodes.base ∧
          terms.scope.«meta».base = tBase.scope.«meta».base ∧
          terms.u.levels.base = tBase.u.levels.base ∧
          (∀ k, arenaCell terms.scope.nodes k = arenaCell tBase.scope.nodes k) ∧
          (∀ k, arenaCell terms.scope.«meta» k = arenaCell tBase.scope.«meta» k) ∧
          (∀ k, arenaCell terms.u.levels k = arenaCell tBase.u.levels k) ∧
          instMut.call_mut w0 (wid, terms, st) = Result.ok (cl, w1) ∧
          parse.checkers.run instOnce cl = Result.ok (.Ok d.handle)) := by
  partial_induct parse.Input.dispatch_loop
  intro loop ih iter inp inp' work disp disp' hPw hbv hPs hok hlw hinst hbn hbm hbl hcn hcm hcl h
  beta_reduce at h
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨hOk, rfl⟩ := hinj
    cases core.result.Result.Ok.inj hOk
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hok, hlw, hinst, hcn, hcm, hcl, hPs, fun d hd => Or.inl hd⟩
  | some wid =>
    obtain ⟨⟨⟨terms, lease⟩, t'⟩, hfk, h⟩ := bind_eq_ok h
    obtain ⟨⟨st, self1⟩, hps, h⟩ := bind_eq_ok h
    obtain ⟨hself1, hv, hsrc⟩ := pooled_store_frame hps
    obtain ⟨⟨cl, work1⟩, hcmut, h⟩ := bind_eq_ok h
    obtain ⟨rRun, hrRun, h⟩ := bind_eq_ok h
    cases rRun with
    | Err _ =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok hdl =>
      obtain ⟨disp1, hpush, h⟩ := bind_eq_ok h
      obtain ⟨hokC, hlwC, hinstC, hokP, hlwP, hinstP, hcnC, hcmC, hclC, hcnP, hcmP, hclP,
        hpnc, hpmc, hplc, htnc, htmc, htlc, _, _, hbnc, hbmc, hblc, hbnp, hbmp, hblp⟩ :=
        terms_fork_leased_ok hok hlw hinst hfk
      have hPopSpec : (∀ s ∈ self1.stores.val, Pstore s) ∧ Pstore st := by
        refine ⟨fun s hs => hPs s (by rw [hv] at hs; exact List.dropLast_subset _ hs), ?_⟩
        rcases hsrc with hmem | ⟨hm, hclone, hst⟩
        · exact hPs st hmem
        · rw [hbv] at hclone hst
          exact hSeed hm st hclone hst
      have hPw1 := hWorkKeep work (wid, terms, st) work1 cl hPw hcmut
      rw [hself1] at h
      obtain ⟨hev, hjb, hpd, hpb, hvw, htr, htf, hctx, hgen, hchk, hok', hlw', hinst', hcn', hcm', hcl', hPs', hDisp'⟩ :=
        ih iter1 { inp with t := t', stores := self1.stores } inp' work1 disp1 disp'
          hPw1 hbv hPopSpec.1 hokP hlwP hinstP (hbnp.trans hbn) (hbmp.trans hbm) (hblp.trans hbl)
          (fun k => (hcnP k).trans (hcn k)) (fun k => (hcmP k).trans (hcm k)) (fun k => (hclP k).trans (hcl k)) h
      refine ⟨hev, hjb, hpd, hpb, hvw, htr, htf, hctx, hgen, hchk, hok', hlw', hinst', hcn', hcm', hcl', hPs', fun d hd => ?_⟩
      rcases hDisp' d hd with hd1 | hnew
      · have hpushMem : d ∈ disp.val ∨ d = { handle := hdl, lease } := by
          unfold alloc.vec.Vec.push at hpush
          dsimp only at hpush
          split at hpush
          · cases Result.ok_injective hpush
            simpa using hd1
          · simp at hpush
        rcases hpushMem with hd0 | rfl
        · exact Or.inl hd0
        · exact Or.inr ⟨work, wid, terms, st, cl, work1, hPw, hPopSpec.2, hokC, hlwC, hinstC,
            hpnc, hpmc, hplc, htnc, htmc, htlc, hbnc.trans hbn, hbmc.trans hbm, hblc.trans hbl,
            fun k => (hcnC k).trans (hcn k), fun k => (hcmC k).trans (hcm k), fun k => (hclC k).trans (hcl k),
            hcmut, hrRun⟩
      · exact Or.inr hnew

/-- **Direct `parse.Input.submit_jobs` soundness (zero `submitBatchLaws` — uses ONLY `poolRunAndWaitLaw`):**
when `submit_jobs` returns `.Ok ()`, it clears `jobs`, installs `pending_batch = some pb` with
`pb.jobs.val = inp.jobs.val`, exports the frozen `tBase` (`tail = []`), preserves `decls`/`name_map`/
`checking_cache`/`FlushNameTablesOK`/`EnvOK`/`arenaCell` on BOTH `pb.env` and `inp'`, and attributes
EVERY dispatched worker handle `d ∈ inp'.pending.val` directly to `parse.worker_entry` on a
private-forked `terms` sharing `tBase`'s `.base` arenas and a valid `st` from the store pool. -/
theorem submit_jobs_ok
    (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    {inp inp' : parse.Input} {store_budget : Usize}
    (Pstore : nbe.Store → Prop)
    (hSeed : ∀ hm s, std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone core.clone.CloneU32
      core.clone.CloneBool rustc_hash.FxBuildHasher.Insts.CoreCloneClone core.clone.CloneGlobal
      inp.base_verdicts.2 = Result.ok hm → nbe.Store.with_verdicts inp.base_verdicts.1 hm = Result.ok s → Pstore s)
    (hPs : ∀ s ∈ inp.stores.val, Pstore s)
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hnt : FlushNameTablesOK inp.env)
    (h : parse.Input.submit_jobs inp store_budget = Result.ok (.Ok (), inp')) :
    ∃ (pb : parse.PendingBatch) (tBase : term.Terms),
      inp'.pending_batch = some pb ∧
      inp'.jobs.val = [] ∧
      pb.jobs.val = inp.jobs.val ∧
      pb.env.decls = inp.env.decls ∧
      pb.env.name_map = inp.env.name_map ∧
      (∀ k, arenaCell pb.env.names k = arenaCell inp.env.names k) ∧
      (∀ k, arenaCell pb.env.name_keys k = arenaCell inp.env.name_keys k) ∧
      (∀ (t : term.Terms) (ctx : synthetic.Context) (rows : U32 → Option env.Decl),
        EnvOK t inp.env ctx rows → EnvOK t pb.env ctx rows) ∧
      inp'.env.decls = inp.env.decls ∧
      inp'.env.name_map = inp.env.name_map ∧
      inp'.env.name_intern = inp.env.name_intern ∧
      inp'.env.checking_cache = inp.env.checking_cache ∧
      (∀ k, arenaCell inp'.env.names k = arenaCell inp.env.names k) ∧
      (∀ k, arenaCell inp'.env.name_keys k = arenaCell inp.env.name_keys k) ∧
      FlushNameTablesOK inp'.env ∧
      (∀ (ctx : synthetic.Context) (rows : U32 → Option env.Decl),
        EnvOK inp.t inp.env ctx rows → EnvOK inp'.t inp'.env ctx rows) ∧
      inp'.views = inp.views ∧
      inp'.transaction = inp.transaction ∧
      inp'.transaction_failed = inp.transaction_failed ∧
      inp'.context = inp.context ∧
      inp'.generations = inp.generations ∧
      inp'.checks = inp.checks ∧
      StoreOK tBase.u.levels tBase.scope ∧ LevelArenaWF tBase.u.levels ∧ InstOK tBase ∧
      tBase.scope.nodes.tail.val = [] ∧ tBase.scope.«meta».tail.val = [] ∧ tBase.u.levels.tail.val = [] ∧
      (∀ k, arenaCell tBase.scope.nodes k = arenaCell inp.t.scope.nodes k) ∧
      (∀ k, arenaCell tBase.scope.«meta» k = arenaCell inp.t.scope.«meta» k) ∧
      (∀ k, arenaCell tBase.u.levels k = arenaCell inp.t.u.levels k) ∧
      arenaLen tBase.u.levels = arenaLen inp.t.u.levels ∧
      StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
      (∀ k, arenaCell inp'.t.scope.nodes k = arenaCell inp.t.scope.nodes k) ∧
      (∀ k, arenaCell inp'.t.scope.«meta» k = arenaCell inp.t.scope.«meta» k) ∧
      (∀ k, arenaCell inp'.t.u.levels k = arenaCell inp.t.u.levels k) ∧
      (∀ s ∈ inp'.stores.val, Pstore s) ∧
      (∀ d ∈ inp'.pending.val, ∀ res,
        parse.checkers.Handle.wait d.handle = Result.ok (.Ok res) →
        ∃ (T0 : Type) (RangesInst : parse.Ranges T0) (terms : term.Terms) (st : nbe.Store)
          (ranges : T0) (okFlag : Bool),
          Pstore st ∧
          StoreOK terms.u.levels terms.scope ∧ LevelArenaWF terms.u.levels ∧ InstOK terms ∧
          terms.scope.nodes.private = true ∧ terms.scope.«meta».private = true ∧ terms.u.levels.private = true ∧
          terms.scope.nodes.tail.val = [] ∧ terms.scope.«meta».tail.val = [] ∧ terms.u.levels.tail.val = [] ∧
          terms.scope.nodes.base = tBase.scope.nodes.base ∧
          terms.scope.«meta».base = tBase.scope.«meta».base ∧
          terms.u.levels.base = tBase.u.levels.base ∧
          (∀ k, arenaCell terms.scope.nodes k = arenaCell tBase.scope.nodes k) ∧
          (∀ k, arenaCell terms.scope.«meta» k = arenaCell tBase.scope.«meta» k) ∧
          (∀ k, arenaCell terms.u.levels k = arenaCell tBase.u.levels k) ∧
          parse.worker_entry RangesInst terms pb.env st pb.jobs.slice pb.order.slice ranges
            pb.store_budget = Result.ok (res, okFlag)) := by
  unfold parse.Input.submit_jobs at h
  obtain ⟨tFrz, htFrz, h⟩ := bind_eq_ok h
  obtain ⟨⟨vJobs, vEmpty⟩, htakeJ, h⟩ := bind_eq_ok h
  have hvJobsEq : vJobs = inp.jobs ∧ vEmpty.val = [] := by
    unfold core.mem.take at htakeJ
    dsimp only [alloc.vec.Vec.Insts.CoreDefaultDefault] at htakeJ
    unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at htakeJ
    obtain ⟨v0, hv0, htakeJ⟩ := bind_eq_ok htakeJ
    cases Result.ok_injective hv0
    have hinj := Result.ok_injective htakeJ
    simp only [Prod.mk.injEq] at hinj
    exact ⟨hinj.1.symm, by rw [← hinj.2]; rfl⟩
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, alloc.sync.Arc.clone, bind_ok] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨v3, dg1, order⟩, hOrd, h⟩ := bind_eq_ok h
  have hv3Eq : v3 = vEmpty := by
    split at hOrd
    · obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
      obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
      exact (Prod.mk.inj (Result.ok_injective hOrd)).1.symm
    · obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
      obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
      exact (Prod.mk.inj (Result.ok_injective hOrd)).1.symm
  obtain ⟨⟨⟨env1, snap⟩, eSnap⟩, hSnap, h⟩ := bind_eq_ok h
  obtain ⟨i1, _, h⟩ := bind_eq_ok h
  obtain ⟨workers, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨self1, dispRes⟩, hDisp, h⟩ := bind_eq_ok h
  cases dispRes with
  | Err e1 =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok disp1 =>
    have hinjOut := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinjOut
    obtain ⟨_, rfl⟩ := hinjOut
    obtain ⟨hokF, hlwF, hinstF, hcnF, hcmF, hclF, hlnF, hllF, htnF, htmF, htlF⟩ :=
      terms_freeze_ok hok hlw hinst hArcGetMut htFrz
    obtain ⟨heD, heNM, heNI, heCC, heNWF, heKWF, heLenN, heLenK, heNames, heKeys,
      h1D, h1NM, _, _, _, _, h1Names, h1Keys, h1EnvOK⟩ :=
      snapshot_for_checking_framing hnt.1 hnt.2.1 hArcGetMut hSnap
    have hntSnap : FlushNameTablesOK eSnap :=
      flushNameTablesOK_of_cells_eq hnt heNM heNWF heKWF heLenN heLenK heNames heKeys
    let pb : parse.PendingBatch :=
      { snapshot := snap, jobs := vJobs, env := env1, order := order,
        reordered := decide (alloc.vec.Vec.len vJobs ≥ parse.REORDER_MIN_JOBS),
        store_budget }
    -- Split on `workers = 1#usize` vs `workers ≠ 1#usize` in `hDisp`:
    have hBranch :
        self1.env = eSnap ∧ self1.jobs = v3 ∧ self1.views = inp.views ∧
        self1.transaction = inp.transaction ∧ self1.transaction_failed = inp.transaction_failed ∧
        self1.context = inp.context ∧ self1.generations = inp.generations ∧ self1.checks = inp.checks ∧
        StoreOK self1.t.u.levels self1.t.scope ∧ LevelArenaWF self1.t.u.levels ∧ InstOK self1.t ∧
        (∀ k, arenaCell self1.t.scope.nodes k = arenaCell tFrz.scope.nodes k) ∧
        (∀ k, arenaCell self1.t.scope.«meta» k = arenaCell tFrz.scope.«meta» k) ∧
        (∀ k, arenaCell self1.t.u.levels k = arenaCell tFrz.u.levels k) ∧
        (∀ s ∈ self1.stores.val, Pstore s) ∧
        (∀ d ∈ disp1.val, ∀ res,
          parse.checkers.Handle.wait d.handle = Result.ok (.Ok res) →
          ∃ (T0 : Type) (RangesInst : parse.Ranges T0) (terms : term.Terms) (st : nbe.Store)
            (ranges : T0) (okFlag : Bool),
            Pstore st ∧
            StoreOK terms.u.levels terms.scope ∧ LevelArenaWF terms.u.levels ∧ InstOK terms ∧
            terms.scope.nodes.private = true ∧ terms.scope.«meta».private = true ∧ terms.u.levels.private = true ∧
            terms.scope.nodes.tail.val = [] ∧ terms.scope.«meta».tail.val = [] ∧ terms.u.levels.tail.val = [] ∧
            terms.scope.nodes.base = tFrz.scope.nodes.base ∧
            terms.scope.«meta».base = tFrz.scope.«meta».base ∧
            terms.u.levels.base = tFrz.u.levels.base ∧
            (∀ k, arenaCell terms.scope.nodes k = arenaCell tFrz.scope.nodes k) ∧
            (∀ k, arenaCell terms.scope.«meta» k = arenaCell tFrz.scope.«meta» k) ∧
            (∀ k, arenaCell terms.u.levels k = arenaCell tFrz.u.levels k) ∧
            parse.worker_entry RangesInst terms pb.env st pb.jobs.slice pb.order.slice ranges
              pb.store_budget = Result.ok (res, okFlag)) := by
      split at hDisp
      · obtain ⟨⟨disp1', self2⟩, hD1, hD2⟩ := bind_eq_ok hDisp
        have hinjD := Result.ok_injective hD2
        simp only [Prod.mk.injEq] at hinjD
        obtain ⟨rfl, rfl⟩ := hinjD
        unfold parse.Input.dispatch at hD1
        obtain ⟨hev, hjb, _, _, hvw, htr, htf, hctx, hgen, hchk, hok', hlw', hinst', hcn', hcm', hcl', hPs', hWrk⟩ :=
          dispatch_loop_workers_ok
            parse.Input.submit_jobs.closure_1.closure.Insts.CoreOpsFunctionFnOnceTuplePairTupleResultTuplePairUsizeErrorDiagnosticStoreBoolBoolVecPairUsizeUsizeBool
            parse.Input.submit_jobs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_1closure
            (fun w => w.1 = env1 ∧ w.2.1 = vJobs ∧ w.2.2.1 = order ∧ w.2.2.2.2 = store_budget)
            (fun w args w' cl hPw hcm => by
              dsimp only [parse.Input.submit_jobs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_1closure] at hcm
              unfold parse.Input.submit_jobs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_1closure.call_mut at hcm
              simp only [lift, alloc.sync.Arc.clone, bind_ok] at hcm
              have hweq : w = w' := (Prod.mk.inj (Result.ok_injective hcm)).2
              rw [← hweq]; exact hPw)
            Pstore inp.base_verdicts hSeed tFrz _ { inp with t := tFrz, env := eSnap, jobs := v3, dep_graph := dg1 } _ _ _ _
            ⟨rfl, rfl, rfl, rfl⟩ rfl hPs hokF hlwF hinstF rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hD1
        refine ⟨hev, hjb, hvw, htr, htf, hctx, hgen, hchk, hok', hlw', hinst', hcn', hcm', hcl', hPs', fun d hd res hwait => ?_⟩
        rcases hWrk d hd with hd0 | ⟨w0, wid, terms, st, cl, w1, hPw0, hPst, hokC, hlwC, hinstC,
            hpnc, hpmc, hplc, htnc, htmc, htlc, hbnc, hbmc, hblc, hcnC, hcmC, hclC, hcmut, hrun⟩
        · cases hd0
        · obtain ⟨okFlag, hcall⟩ := hPool _ cl d.handle res hrun hwait
          dsimp only [parse.Input.submit_jobs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_1closure] at hcmut
          unfold parse.Input.submit_jobs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_1closure.call_mut at hcmut
          simp only [lift, alloc.sync.Arc.clone, bind_ok] at hcmut
          have hclEq := (Prod.mk.inj (Result.ok_injective hcmut)).1
          rw [← hclEq] at hcall
          dsimp only [parse.Input.submit_jobs.closure_1.closure.Insts.CoreOpsFunctionFnOnceTuplePairTupleResultTuplePairUsizeErrorDiagnosticStoreBoolBoolVecPairUsizeUsizeBool] at hcall
          unfold parse.Input.submit_jobs.closure_1.closure.Insts.CoreOpsFunctionFnOnceTuplePairTupleResultTuplePairUsizeErrorDiagnosticStoreBoolBoolVecPairUsizeUsizeBool.call_once at hcall
          simp only [lift, alloc.sync.Arc.deref, bind_ok, hPw0.1, hPw0.2.1, hPw0.2.2.1, hPw0.2.2.2] at hcall
          exact ⟨parse.Cursor, parse.Cursor.Insts.Leap_kernelParseRanges, terms, st,
            { next := 0#usize, «end» := w0.2.2.2.1 }, okFlag, hPst, hokC, hlwC, hinstC,
            hpnc, hpmc, hplc, htnc, htmc, htlc, hbnc, hbmc, hblc, hcnC, hcmC, hclC,
            by
              have hS : ∀ {α : Type} (v : alloc.vec.Vec α), alloc.vec.Vec.deref v = v.slice :=
                fun v => Slice.ext _ _ (Slice.from_val v.val v.property)
              simpa [pb, hS] using hcall⟩
      · obtain ⟨m0, _, hDisp⟩ := bind_eq_ok hDisp
        obtain ⟨v6, _, hDisp⟩ := bind_eq_ok hDisp
        obtain ⟨⟨disp1', self2⟩, hD1, hD2⟩ := bind_eq_ok hDisp
        have hinjD := Result.ok_injective hD2
        simp only [Prod.mk.injEq] at hinjD
        obtain ⟨rfl, rfl⟩ := hinjD
        unfold parse.Input.dispatch at hD1
        obtain ⟨hev, hjb, _, _, hvw, htr, htf, hctx, hgen, hchk, hok', hlw', hinst', hcn', hcm', hcl', hPs', hWrk⟩ :=
          dispatch_loop_workers_ok
            parse.Input.submit_jobs.closure_3.closure.Insts.CoreOpsFunctionFnOnceTuplePairTupleResultTuplePairUsizeErrorDiagnosticStoreBoolBoolVecPairUsizeUsizeBool
            parse.Input.submit_jobs.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_3closure
            (fun w => w.1 = env1 ∧ w.2.1 = vJobs ∧ w.2.2.1 = order ∧ w.2.2.2.2 = store_budget)
            (fun w args w' cl hPw hcm => by
              dsimp only [parse.Input.submit_jobs.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_3closure] at hcm
              unfold parse.Input.submit_jobs.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_3closure.call_mut at hcm
              simp only [lift, alloc.sync.Arc.clone, bind_ok] at hcm
              have hweq : w = w' := (Prod.mk.inj (Result.ok_injective hcm)).2
              rw [← hweq]; exact hPw)
            Pstore inp.base_verdicts hSeed tFrz _ { inp with t := tFrz, env := eSnap, jobs := v3, dep_graph := dg1 } _ _ _ _
            ⟨rfl, rfl, rfl, rfl⟩ rfl hPs hokF hlwF hinstF rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hD1
        refine ⟨hev, hjb, hvw, htr, htf, hctx, hgen, hchk, hok', hlw', hinst', hcn', hcm', hcl', hPs', fun d hd res hwait => ?_⟩
        rcases hWrk d hd with hd0 | ⟨w0, wid, terms, st, cl, w1, hPw0, hPst, hokC, hlwC, hinstC,
            hpnc, hpmc, hplc, htnc, htmc, htlc, hbnc, hbmc, hblc, hcnC, hcmC, hclC, hcmut, hrun⟩
        · cases hd0
        · obtain ⟨okFlag, hcall⟩ := hPool _ cl d.handle res hrun hwait
          dsimp only [parse.Input.submit_jobs.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_3closure] at hcmut
          unfold parse.Input.submit_jobs.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_3closure.call_mut at hcmut
          simp only [lift, alloc.sync.Arc.clone, bind_ok] at hcmut
          have hclEq := (Prod.mk.inj (Result.ok_injective hcmut)).1
          rw [← hclEq] at hcall
          dsimp only [parse.Input.submit_jobs.closure_3.closure.Insts.CoreOpsFunctionFnOnceTuplePairTupleResultTuplePairUsizeErrorDiagnosticStoreBoolBoolVecPairUsizeUsizeBool] at hcall
          unfold parse.Input.submit_jobs.closure_3.closure.Insts.CoreOpsFunctionFnOnceTuplePairTupleResultTuplePairUsizeErrorDiagnosticStoreBoolBoolVecPairUsizeUsizeBool.call_once at hcall
          simp only [lift, alloc.sync.Arc.deref, bind_ok, hPw0.1, hPw0.2.1, hPw0.2.2.1, hPw0.2.2.2] at hcall
          exact ⟨parse.Shared, parse.Shared.Insts.Leap_kernelParseRanges, terms, st,
            { queues := alloc.vec.Vec.deref w0.2.2.2.1, worker_id := wid }, okFlag, hPst, hokC, hlwC, hinstC,
            hpnc, hpmc, hplc, htnc, htmc, htlc, hbnc, hbmc, hblc, hcnC, hcmC, hclC,
            by
              have hS : ∀ {α : Type} (v : alloc.vec.Vec α), alloc.vec.Vec.deref v = v.slice :=
                fun v => Slice.ext _ _ (Slice.from_val v.val v.property)
              simpa [pb, hS] using hcall⟩
    obtain ⟨hevS, hjbS, hvwS, htrS, htfS, hctxS, hgenS, hchkS, hokS, hlwS, hinstS, hcnS, hcmS, hclS, hPsS, hWrkS⟩ := hBranch
    have hllS : arenaLen self1.t.u.levels = arenaLen inp.t.u.levels := by
      have h1 : arenaLen self1.t.u.levels = arenaLen tFrz.u.levels := by
        have hce : ∀ k, arenaCell self1.t.u.levels k = arenaCell tFrz.u.levels k := hclS
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨x, hx⟩ := arenaCell_of_lt hlwF.mem hlt
          rw [← hce] at hx
          have := arenaCell_some_lt hlwS.mem hx; omega
        · obtain ⟨x, hx⟩ := arenaCell_of_lt hlwS.mem hgt
          rw [hce] at hx
          have := arenaCell_some_lt hlwF.mem hx; omega
      exact h1.trans hllF
    refine ⟨pb, tFrz, rfl, by rw [hjbS, hv3Eq]; exact hvJobsEq.2, by dsimp [pb]; rw [hvJobsEq.1],
      h1D, h1NM, h1Names, h1Keys, h1EnvOK,
      by rw [hevS]; exact heD, by rw [hevS]; exact heNM, by rw [hevS]; exact heNI, by rw [hevS]; exact heCC,
      fun k => by rw [hevS]; exact heNames k, fun k => by rw [hevS]; exact heKeys k, by rw [hevS]; exact hntSnap,
      fun ctx rows hE => envOK_of_cells_eq hE (by rw [hevS]; exact heD) (by rw [hevS]; exact heNM)
        (by rw [hevS]; exact heCC) (by rw [hevS]; exact heNWF) (by rw [hevS]; exact heLenN)
        (fun k => by rw [hevS]; exact heNames k) (fun k => (hcnS k).trans (hcnF k)) hllS,
      hvwS, htrS, htfS, hctxS, hgenS, hchkS, hokF, hlwF, hinstF, htnF, htmF, htlF, hcnF, hcmF, hclF, hllF,
      hokS, hlwS, hinstS, fun k => (hcnS k).trans (hcnF k), fun k => (hcmS k).trans (hcmF k),
      fun k => (hclS k).trans (hclF k), hPsS, hWrkS⟩

/-- **Direct `parse.Input.submit` soundness (zero `submitBatchLaws`):**
first drains any prior pending batch via `finish`, then if `jobs` is non-empty calls `submit_jobs`. -/
theorem submit_ok
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {store_budget : Usize}
    (h : parse.Input.submit inp store_budget = Result.ok (.Ok (), inp')) :
    ∃ inp1 : parse.Input,
      parse.Input.finish inp = Result.ok (.Ok (), inp1) ∧
      inp'.views = inp.views ∧
      inp'.transaction = inp.transaction ∧
      inp'.transaction_failed = inp.transaction_failed ∧
      ((inp1.jobs.val = [] ∧ inp' = inp1) ∨
       (inp1.jobs.val ≠ [] ∧
        parse.Input.submit_jobs { inp1 with transaction_failed := true } store_budget =
          Result.ok (.Ok (), { inp' with transaction_failed := true }) ∧
        inp'.jobs.val = [] ∧
        inp'.env.decls = inp1.env.decls ∧
        inp'.env.name_map = inp1.env.name_map ∧
        inp'.env.checking_cache = inp1.env.checking_cache)) := by
  unfold parse.Input.submit at h
  obtain ⟨⟨r0, inp1⟩, hfin, h⟩ := bind_eq_ok h
  cases r0 with
  | Err e =>
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    cases hinj.1
  | Ok u =>
    cases u
    obtain ⟨bEmp, hbEmp, h⟩ := bind_eq_ok h
    unfold alloc.vec.Vec.is_empty at hbEmp
    cases Result.ok_injective hbEmp
    have hFinBasic : inp1.views = inp.views ∧ inp1.transaction = inp.transaction ∧
        inp1.transaction_failed = inp.transaction_failed := by
      cases hpb : inp.pending_batch with
      | none =>
        obtain ⟨_, _, _, htf, _, hvw, htr⟩ := finish_none_ok hMapErrOk hpb hfin
        exact ⟨hvw, htr, htf⟩
      | some pb =>
        obtain ⟨_, _, _, _, _, htf, hvw, htr, _⟩ := finish_ok hMapErrOk hpb hfin
        exact ⟨hvw, htr, htf⟩
    split at h
    · rename_i hemp
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨_, rfl⟩ := hinj
      exact ⟨inp1, hfin, hFinBasic.1, hFinBasic.2.1, hFinBasic.2.2,
        Or.inl ⟨List.eq_nil_of_length_eq_zero (by simpa using hemp), rfl⟩⟩
    · rename_i hne
      simp only [core.mem.replace] at h
      obtain ⟨⟨r1, inp2⟩, hsub, h⟩ := bind_eq_ok h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨rfl, rfl⟩ := hinj
      have hneList : inp1.jobs.val ≠ [] := fun hnil => hne (by simp [hnil])
      -- Extract `jobs = []`, `views`, `transaction`, and `env` framing directly from `submit_jobs`:
      have hSubFrame : inp2.jobs.val = [] ∧ inp2.env.decls = inp1.env.decls ∧
          inp2.env.name_map = inp1.env.name_map ∧ inp2.env.checking_cache = inp1.env.checking_cache ∧
          inp2.transaction_failed = true ∧ inp2.views = inp1.views ∧ inp2.transaction = inp1.transaction := by
        unfold parse.Input.submit_jobs at hsub
        obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
        obtain ⟨⟨_, vE⟩, htk, hsub⟩ := bind_eq_ok hsub
        have hvE : vE.val = [] := by
          unfold core.mem.take at htk
          dsimp only [alloc.vec.Vec.Insts.CoreDefaultDefault] at htk
          unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at htk
          obtain ⟨v0, hv0, htk⟩ := bind_eq_ok htk
          cases Result.ok_injective hv0
          rw [← (Prod.mk.inj (Result.ok_injective htk)).2]; rfl
        simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, alloc.sync.Arc.clone, bind_ok] at hsub
        obtain ⟨⟨_, _⟩, _, hsub⟩ := bind_eq_ok hsub
        obtain ⟨⟨v3, _, _⟩, hOrd, hsub⟩ := bind_eq_ok hsub
        have hv3 : v3 = vE := by
          split at hOrd
          · obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
            obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
            exact (Prod.mk.inj (Result.ok_injective hOrd)).1.symm
          · obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
            obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
            exact (Prod.mk.inj (Result.ok_injective hOrd)).1.symm
        obtain ⟨⟨⟨_, _⟩, eSnap⟩, hSnap, hsub⟩ := bind_eq_ok hsub
        have heSnapEq : eSnap.decls = inp1.env.decls ∧ eSnap.name_map = inp1.env.name_map ∧
            eSnap.checking_cache = inp1.env.checking_cache := by
          unfold env.Environment.snapshot_for_checking at hSnap
          obtain ⟨⟨_, _⟩, _, hSnap⟩ := bind_eq_ok hSnap
          obtain ⟨_, _, hSnap⟩ := bind_eq_ok hSnap
          obtain ⟨⟨_, _⟩, _, hSnap⟩ := bind_eq_ok hSnap
          obtain ⟨_, _, hSnap⟩ := bind_eq_ok hSnap
          obtain ⟨_, _, hSnap⟩ := bind_eq_ok hSnap
          simp only [lift, alloc.sync.Arc.clone, alloc.sync.Arc.new, bind_ok] at hSnap
          obtain ⟨⟨⟨_, _⟩, _⟩, _, hSnap⟩ := bind_eq_ok hSnap
          obtain ⟨⟨⟨_, _⟩, _⟩, _, hSnap⟩ := bind_eq_ok hSnap
          obtain ⟨_, _, hSnap⟩ := bind_eq_ok hSnap
          obtain ⟨⟨_, _⟩, _, hSnap⟩ := bind_eq_ok hSnap
          obtain ⟨⟨_, _⟩, _, hSnap⟩ := bind_eq_ok hSnap
          cases (Prod.mk.inj (Result.ok_injective hSnap)).2
          exact ⟨rfl, rfl, rfl⟩
        obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
        obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
        obtain ⟨⟨self1, dispRes⟩, hD, hsub⟩ := bind_eq_ok hsub
        cases dispRes with
        | Err _ =>
          obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
          obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
          cases (Prod.mk.inj (Result.ok_injective hsub)).1
        | Ok _ =>
          have hinj2 := Result.ok_injective hsub
          simp only [Prod.mk.injEq] at hinj2
          obtain ⟨_, rfl⟩ := hinj2
          have hDispFrame : ∀ {W T1 : Type} (iO : core.ops.function.FnOnce W Unit _)
              (iM : core.ops.function.FnMut T1 _ W) (it : core.ops.range.Range Usize)
              (s s' : parse.Input) (wk : T1) (d d' : alloc.vec.Vec parse.Dispatched),
              parse.Input.dispatch_loop iO iM it s wk d = Result.ok (.Ok d', s') →
              s'.env = s.env ∧ s'.jobs = s.jobs ∧ s'.transaction_failed = s.transaction_failed ∧
              s'.views = s.views ∧ s'.transaction = s.transaction := by
            intro W T1 iO iM
            partial_induct parse.Input.dispatch_loop
            intro loop ih it s s' wk d d' hd
            beta_reduce at hd
            obtain ⟨⟨o, it1⟩, _, hd⟩ := bind_eq_ok hd
            cases o with
            | none =>
              have := (Prod.mk.inj (Result.ok_injective hd)).2; subst this
              exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            | some _ =>
              obtain ⟨⟨⟨_, _⟩, t'⟩, _, hd⟩ := bind_eq_ok hd
              obtain ⟨⟨_, self1⟩, hps, hd⟩ := bind_eq_ok hd
              rw [(pooled_store_frame hps).1] at hd
              obtain ⟨⟨_, wk1⟩, _, hd⟩ := bind_eq_ok hd
              obtain ⟨rR, _, hd⟩ := bind_eq_ok hd
              cases rR with
              | Err _ =>
                obtain ⟨_, _, hd⟩ := bind_eq_ok hd
                obtain ⟨_, _, hd⟩ := bind_eq_ok hd
                obtain ⟨_, _, hd⟩ := bind_eq_ok hd
                cases (Prod.mk.inj (Result.ok_injective hd)).1
              | Ok _ =>
                obtain ⟨d1, _, hd⟩ := bind_eq_ok hd
                have hrec := ih it1 _ s' wk1 d1 d' hd
                exact hrec
          have hS1 : self1.env = eSnap ∧ self1.jobs = v3 ∧ self1.transaction_failed = true ∧
              self1.views = inp1.views ∧ self1.transaction = inp1.transaction := by
            split at hD
            · obtain ⟨⟨_, self2⟩, hD1, hD2⟩ := bind_eq_ok hD
              have hinjD := Prod.mk.inj (Result.ok_injective hD2)
              obtain ⟨rfl, rfl⟩ := hinjD
              unfold parse.Input.dispatch at hD1
              exact hDispFrame _ _ _ _ _ _ _ _ hD1
            · obtain ⟨_, _, hD⟩ := bind_eq_ok hD
              obtain ⟨_, _, hD⟩ := bind_eq_ok hD
              obtain ⟨⟨_, self2⟩, hD1, hD2⟩ := bind_eq_ok hD
              have hinjD := Prod.mk.inj (Result.ok_injective hD2)
              obtain ⟨rfl, rfl⟩ := hinjD
              unfold parse.Input.dispatch at hD1
              exact hDispFrame _ _ _ _ _ _ _ _ hD1
          exact ⟨by rw [hS1.2.1, hv3]; exact hvE, by rw [hS1.1]; exact heSnapEq.1,
            by rw [hS1.1]; exact heSnapEq.2.1, by rw [hS1.1]; exact heSnapEq.2.2,
            hS1.2.2.1, hS1.2.2.2.1, hS1.2.2.2.2⟩
      refine ⟨inp1, hfin, hSubFrame.2.2.2.2.2.1.trans hFinBasic.1, hSubFrame.2.2.2.2.2.2.trans hFinBasic.2.1,
        hFinBasic.2.2, Or.inr ⟨hneList, ?_, hSubFrame.1, hSubFrame.2.1, hSubFrame.2.2.1, hSubFrame.2.2.2.1⟩⟩
      have hEq2 : { ({ inp2 with transaction_failed := inp1.transaction_failed }) with transaction_failed := true } = inp2 := by
        cases inp2; dsimp only; congr 1; exact hSubFrame.2.2.2.2.1.symm
      rw [hEq2]; exact hsub

/-- On the `.Ok d` path, `env.Environment.get` reads only `checking_cache` and `decls`. -/
theorem env_get_ok_of_decls_cache {ev ev' : env.Environment}
    (hc : ev'.checking_cache = ev.checking_cache) (hd : ev'.decls = ev.decls)
    {n : U32} {d : env.Decl} (h : env.Environment.get ev n = Result.ok (.Ok d)) :
    env.Environment.get ev' n = Result.ok (.Ok d) := by
  unfold env.Environment.get env.Environment.impl.checking_cache at h ⊢
  rw [hc, hd]
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  rw [ho, bind_ok]
  obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
  rw [ho1, bind_ok]
  cases o1 with
  | none =>
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h ⊢
    obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
    rw [ho2, bind_ok]
    obtain ⟨o3, ho3, h⟩ := bind_eq_ok h
    rw [ho3, bind_ok]
    cases o3 with
    | none =>
      unfold core.option.Option.ok_or_else at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
    | some _ => exact h
  | some dense =>
    dsimp only at h ⊢
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    rw [hi, bind_ok]
    obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
    rw [ho2, bind_ok]
    obtain ⟨o3, ho3, h⟩ := bind_eq_ok h
    rw [ho3, bind_ok]
    cases o3 with
    | none =>
      unfold core.option.Option.ok_or_else at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
    | some _ => exact h

/-- On the `.Ok d` path, `parse.views.Input.get_dependency` depends only on `views`, `env.decls`,
and `env.checking_cache`. -/
theorem get_dependency_ok_of_views_decls_cache {inp inp' : parse.Input}
    (hv : inp'.views = inp.views) (hc : inp'.env.checking_cache = inp.env.checking_cache)
    (hd : inp'.env.decls = inp.env.decls) {n : U32} {d : env.Decl}
    (h : parse.views.Input.get_dependency inp n = Result.ok (.Ok d)) :
    parse.views.Input.get_dependency inp' n = Result.ok (.Ok d) := by
  unfold parse.views.Input.get_dependency at h ⊢
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases Result.ok_injective h
  | Ok _ =>
    unfold parse.views.Input.check_dependency_visibility at hr ⊢
    obtain ⟨b, hb, hr⟩ := bind_eq_ok hr
    cases b with
    | false =>
      obtain ⟨_, _, hr⟩ := bind_eq_ok hr
      cases Result.ok_injective hr
    | true =>
      rw [hv, hb, bind_ok]; simp only [↓reduceIte, bind_ok]
      exact env_get_ok_of_decls_cache hc hd h

/-- The ingest index maps and the open mutual block of two inputs agree. -/
def MapFields (a b : parse.Input) : Prop :=
  a.names = b.names ∧ a.levels = b.levels ∧ a.exprs = b.exprs ∧ a.clique = b.clique

/-- **Ok-path frame for `parse.Input.finish`:** settling the pending batch keeps the dependency tables, the
ingest index maps and the open mutual block, every node/level/name/name-key arena cell, `StoreOK`/`LevelArenaWF`/
`InstOK`/`FlushNameTablesOK`, and `env.decls`/`name_map`/`name_intern`/`checking_cache`. -/
theorem finish_dep_frame
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {a b : parse.Input}
    (hokA : StoreOK a.t.u.levels a.t.scope) (hlwA : LevelArenaWF a.t.u.levels) (hinstA : InstOK a.t)
    (hntA : FlushNameTablesOK a.env) (hfin : parse.Input.finish a = Result.ok (.Ok (), b)) :
    DepFields b a ∧ MapFields b a ∧
      StoreOK b.t.u.levels b.t.scope ∧ LevelArenaWF b.t.u.levels ∧ InstOK b.t ∧
      (∀ k, arenaCell b.t.scope.nodes k = arenaCell a.t.scope.nodes k) ∧
      (∀ k, arenaCell b.t.u.levels k = arenaCell a.t.u.levels k) ∧
      b.env.decls = a.env.decls ∧ b.env.name_map = a.env.name_map ∧
      b.env.name_intern = a.env.name_intern ∧ b.env.checking_cache = a.env.checking_cache ∧
      (∀ k, arenaCell b.env.names k = arenaCell a.env.names k) ∧
      (∀ k, arenaCell b.env.name_keys k = arenaCell a.env.name_keys k) ∧
      FlushNameTablesOK b.env := by
  unfold parse.Input.finish at hfin
  simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at hfin
  obtain ⟨⟨r, self1⟩, hset, hfin⟩ := bind_eq_ok hfin
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
  unfold parse.Input.settle_batch at hset
  simp only [core.option.Option.take, Aeneas.Std.uncurry_apply_pair] at hset
  obtain ⟨o1, _, hset⟩ := bind_eq_ok hset
  obtain ⟨iLen, _, hset⟩ := bind_eq_ok hset
  obtain ⟨seen0, _, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨v, v1⟩, htake, hset⟩ := bind_eq_ok hset
  obtain ⟨iter, hiter, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨t1, b1, v2, seen1, earliest, panic1⟩, hloop, hset⟩ := bind_eq_ok hset
  obtain ⟨⟨self2, batch1, verdict⟩, hmatch, hset⟩ := bind_eq_ok hset
  have hver : verdict = .Ok () := by
    cases batch1 with
    | none =>
      obtain ⟨⟨r0, c0⟩, hme, hset⟩ := bind_eq_ok hset
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hset)
      exact (hMapErrOk verdict _ _ hme).1
    | some _ =>
      obtain ⟨self3, _, hset⟩ := bind_eq_ok hset
      obtain ⟨⟨r0, c0⟩, hme, hset⟩ := bind_eq_ok hset
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hset)
      exact (hMapErrOk verdict _ _ hme).1
  subst hver
  have hnp : panic1 = none ∧ earliest = none := by
    cases panic1 with
    | some _ => cases Result.ok_injective hmatch
    | none =>
      cases earliest with
      | some _ =>
        cases a.pending_batch with
        | none => obtain ⟨⟨_, _, _⟩, _, hmatch⟩ := bind_eq_ok hmatch; cases Result.ok_injective hmatch
        | some _ => obtain ⟨⟨_, _, _⟩, _, hmatch⟩ := bind_eq_ok hmatch; cases Result.ok_injective hmatch
      | none => exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hnp
  simp only at hmatch
  obtain ⟨it1, _, hmatch⟩ := bind_eq_ok hmatch
  obtain ⟨⟨ball, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
  cases ball with
  | false => simp [massert] at hmatch
  | true =>
    simp only [Aeneas.Std.uncurry_apply_pair, massert, ↓reduceIte, bind_ok] at hmatch
    obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj (Result.ok_injective hmatch)
    obtain ⟨-, -, hok1, hlw1, hinst1, _, _, hcn1, _, hcl1, _⟩ :=
      settle_batch_loop_terms_stores a.pending_batch iter a.t a.large_checking_release
        a.stores seen0 none none t1 b1 v2 seen1 hokA hlwA hinstA hloop
    cases hpb : a.pending_batch with
    | none =>
      rw [hpb] at hset
      obtain ⟨⟨r0, c0⟩, hme, hset⟩ := bind_eq_ok hset
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hset)
      have hc0 : c0 = t1 := (hMapErrOk _ _ _ hme).2
      subst hc0
      exact ⟨DepFields.refl _, ⟨rfl, rfl, rfl, rfl⟩, hok1, hlw1, hinst1, hcn1, hcl1,
        rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, hntA⟩
    | some pb =>
      rw [hpb] at hset
      obtain ⟨self3, hrel, hset⟩ := bind_eq_ok hset
      obtain ⟨⟨r0, c0⟩, hme, hset⟩ := bind_eq_ok hset
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hset)
      have hc0 : c0 = self3.t := (hMapErrOk _ _ _ hme).2
      subst hc0
      unfold parse.Input.release_batch at hrel
      simp only [core.mem.drop, bind_ok] at hrel
      obtain ⟨eRet, hret, hrel⟩ := bind_eq_ok hrel
      cases Result.ok_injective hrel
      obtain ⟨hdecls, hnm, hni, hcc, hnb, hkb, hlnE, hlkE, hcnE, hckE⟩ := retire_snapshot_framing hret
      have hwn' : InMemoryArenaWF eRet.names :=
        ⟨by rw [hnb]; exact hntA.1.unpacked, by rw [hnb]; exact hntA.1.baseLen, by rw [hlnE]; exact hntA.1.bounded⟩
      have hwk' : InMemoryArenaWF eRet.name_keys :=
        ⟨by rw [hkb]; exact hntA.2.1.unpacked, by rw [hkb]; exact hntA.2.1.baseLen, by rw [hlkE]; exact hntA.2.1.bounded⟩
      have hnt' := flushNameTablesOK_of_cells_eq hntA hnm hwn' hwk' hlnE hlkE hcnE hckE
      exact ⟨DepFields.refl _, ⟨rfl, rfl, rfl, rfl⟩, hok1, hlw1, hinst1, hcn1, hcl1,
        hdecls, hnm, hni, hcc, hcnE, hckE, hnt'⟩

#print axioms finish_dep_frame

/-- **Ok-path dependency-table & arena frame for `parse.Input.submit`:**
on `.Ok ()`, `parse.Input.submit` preserves `views`, `recording_deps`, `dependencies`, keeps
`dep_graph.owner` either unchanged (when `jobs` was empty) or reset to `[]` (when `submit_jobs`
took `dep_graph`), preserves every node/level/name/name-key arena cell, `StoreOK`/`LevelArenaWF`/
`InstOK`/`FlushNameTablesOK`, `env.decls`/`name_map`/`name_intern`/`checking_cache`, and every declared
dependency visible via `parse.views.Input.get_dependency`. -/
theorem submit_dep_frame
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    {inp inp' : parse.Input} {store_budget : Usize}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hnt : FlushNameTablesOK inp.env)
    (h : parse.Input.submit inp store_budget = Result.ok (.Ok (), inp')) :
    MapFields inp' inp ∧ inp'.views = inp.views ∧ inp'.recording_deps = inp.recording_deps ∧
    inp'.dependencies = inp.dependencies ∧
    (inp'.dep_graph.owner = inp.dep_graph.owner ∨ inp'.dep_graph.owner.val = []) ∧
    StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
    (∀ k, arenaCell inp'.t.scope.nodes k = arenaCell inp.t.scope.nodes k) ∧
    (∀ k, arenaCell inp'.t.u.levels k = arenaCell inp.t.u.levels k) ∧
    inp'.env.decls = inp.env.decls ∧ inp'.env.name_map = inp.env.name_map ∧
    inp'.env.name_intern = inp.env.name_intern ∧ inp'.env.checking_cache = inp.env.checking_cache ∧
    (∀ k, arenaCell inp'.env.names k = arenaCell inp.env.names k) ∧
    (∀ k, arenaCell inp'.env.name_keys k = arenaCell inp.env.name_keys k) ∧
    FlushNameTablesOK inp'.env ∧
    (∀ n d, parse.views.Input.get_dependency inp n = Result.ok (.Ok d) →
      parse.views.Input.get_dependency inp' n = Result.ok (.Ok d)) := by
  obtain ⟨inp1, hfin, _, _, _, hbr⟩ := submit_ok (fun r t t' hm => (hMapErrOk r t t' hm).1) h
  obtain ⟨hDF1, hMF1, hok1, hlw1, hinst1, hcn1, hcl1, hd1, hnm1, hni1, hcc1, hcnE1, hckE1, hnt1⟩ :=
    finish_dep_frame hMapErrOk hok hlw hinst hnt hfin
  rcases hbr with ⟨_, rfl⟩ | ⟨_, hsub, _, _, _, _⟩
  · exact ⟨hMF1, hDF1.1, hDF1.2.1, hDF1.2.2.1, .inl hDF1.2.2.2,
      hok1, hlw1, hinst1, hcn1, hcl1, hd1, hnm1, hni1, hcc1, hcnE1, hckE1, hnt1,
      fun n d hg => get_dependency_ok_of_views_decls_cache hDF1.1 hcc1 hd1 hg⟩
  · unfold parse.Input.submit_jobs at hsub
    obtain ⟨tFrz, htFrz, hsub⟩ := bind_eq_ok hsub
    obtain ⟨hokF, hlwF, hinstF, hcnF, _, hclF, _, _, _, _, _⟩ :=
      terms_freeze_ok hok1 hlw1 hinst1 hArcGetMut htFrz
    obtain ⟨⟨_, _⟩, _, hsub⟩ := bind_eq_ok hsub
    simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, alloc.sync.Arc.clone, bind_ok] at hsub
    obtain ⟨⟨_, dg⟩, hTakeDg, hsub⟩ := bind_eq_ok hsub
    have hdgOwner : dg.owner.val = [] := by
      unfold core.mem.take at hTakeDg
      obtain ⟨rep, hrep, hTakeDg⟩ := bind_eq_ok hTakeDg
      cases (Prod.mk.inj (Result.ok_injective hTakeDg)).2
      change parse.DepGraph.Insts.CoreDefaultDefault.default = Result.ok dg at hrep
      unfold parse.DepGraph.Insts.CoreDefaultDefault.default at hrep
      simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at hrep
      cases Result.ok_injective hrep
      rfl
    obtain ⟨⟨_, dg1, _⟩, hOrd, hsub⟩ := bind_eq_ok hsub
    have hdg1Eq : dg1 = dg := by
      split at hOrd
      · obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
        obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
        cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hOrd)).2).1; rfl
      · simp only [core.mem.drop, bind_ok] at hOrd
        obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
        cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hOrd)).2).1; rfl
    obtain ⟨⟨⟨_, _⟩, eSnap⟩, hSnap, hsub⟩ := bind_eq_ok hsub
    obtain ⟨hdS, hnmS, hniS, hccS, hwnS, hwkS, hlnS, hlkS, hcnES, hckES, _⟩ :=
      snapshot_for_checking_framing hnt1.1 hnt1.2.1 hArcGetMut hSnap
    have hntS := flushNameTablesOK_of_cells_eq hnt1 hnmS hwnS hwkS hlnS hlkS hcnES hckES
    obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
    obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
    obtain ⟨⟨self1, dispRes⟩, hD, hsub⟩ := bind_eq_ok hsub
    cases dispRes with
    | Err _ =>
      obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
      obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
      cases (Prod.mk.inj (Result.ok_injective hsub)).1
    | Ok _ =>
      have hEqFin := (Prod.mk.inj (Result.ok_injective hsub)).2
      have hDisp : ∀ {W T1 : Type} (iO : core.ops.function.FnOnce W Unit _)
          (iM : core.ops.function.FnMut T1 _ W) (it : core.ops.range.Range Usize)
          (s s' : parse.Input) (wk : T1) (d d' : alloc.vec.Vec parse.Dispatched),
          StoreOK s.t.u.levels s.t.scope → LevelArenaWF s.t.u.levels → InstOK s.t →
          parse.Input.dispatch_loop iO iM it s wk d = Result.ok (.Ok d', s') →
          DepFields s' s ∧ MapFields s' s ∧ s'.env = s.env ∧
          StoreOK s'.t.u.levels s'.t.scope ∧ LevelArenaWF s'.t.u.levels ∧ InstOK s'.t ∧
          (∀ k, arenaCell s'.t.scope.nodes k = arenaCell s.t.scope.nodes k) ∧
          (∀ k, arenaCell s'.t.u.levels k = arenaCell s.t.u.levels k) := by
        intro W T1 iO iM
        partial_induct parse.Input.dispatch_loop
        intro loop ih it s s' wk d d' hokS hlwS hinstS hd
        beta_reduce at hd
        obtain ⟨⟨o, it1⟩, _, hd⟩ := bind_eq_ok hd
        cases o with
        | none =>
          cases (Prod.mk.inj (Result.ok_injective hd)).2
          exact ⟨DepFields.refl _, ⟨rfl, rfl, rfl, rfl⟩, rfl, hokS, hlwS, hinstS, fun _ => rfl, fun _ => rfl⟩
        | some _ =>
          obtain ⟨⟨⟨_, _⟩, t'⟩, hfork, hd⟩ := bind_eq_ok hd
          obtain ⟨_, _, _, hokP, hlwP, hinstP, _, _, _, hcnP, _, hclP, _⟩ :=
            terms_fork_leased_ok hokS hlwS hinstS hfork
          obtain ⟨⟨_, self1⟩, hps, hd⟩ := bind_eq_ok hd
          rw [(pooled_store_frame hps).1] at hd
          obtain ⟨⟨_, wk1⟩, _, hd⟩ := bind_eq_ok hd
          obtain ⟨rR, _, hd⟩ := bind_eq_ok hd
          cases rR with
          | Err _ =>
            obtain ⟨_, _, hd⟩ := bind_eq_ok hd
            obtain ⟨_, _, hd⟩ := bind_eq_ok hd
            obtain ⟨_, _, hd⟩ := bind_eq_ok hd
            cases (Prod.mk.inj (Result.ok_injective hd)).1
          | Ok _ =>
            obtain ⟨d1, _, hd⟩ := bind_eq_ok hd
            obtain ⟨hDF', hMF', hev', hok', hlw', hinst', hcn', hcl'⟩ :=
              ih it1 _ s' wk1 d1 d' hokP hlwP hinstP hd
            exact ⟨hDF', hMF', hev', hok', hlw', hinst',
              fun k => (hcn' k).trans (hcnP k), fun k => (hcl' k).trans (hclP k)⟩
      have hS1 : MapFields self1 inp1 ∧ self1.views = inp1.views ∧ self1.recording_deps = inp1.recording_deps ∧
          self1.dependencies = inp1.dependencies ∧ self1.dep_graph.owner = dg1.owner ∧
          self1.env = eSnap ∧
          StoreOK self1.t.u.levels self1.t.scope ∧ LevelArenaWF self1.t.u.levels ∧ InstOK self1.t ∧
          (∀ k, arenaCell self1.t.scope.nodes k = arenaCell tFrz.scope.nodes k) ∧
          (∀ k, arenaCell self1.t.u.levels k = arenaCell tFrz.u.levels k) := by
        split at hD
        · obtain ⟨⟨_, self2⟩, hD1, hD2⟩ := bind_eq_ok hD
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hD2)
          unfold parse.Input.dispatch at hD1
          obtain ⟨⟨h1, h2, h3, h4⟩, hMF, hev, hok', hlw', hinst', hcn', hcl'⟩ :=
            hDisp _ _ _ _ _ _ _ _ hokF hlwF hinstF hD1
          exact ⟨hMF, h1, h2, h3, h4, hev, hok', hlw', hinst', hcn', hcl'⟩
        · obtain ⟨_, _, hD⟩ := bind_eq_ok hD
          obtain ⟨_, _, hD⟩ := bind_eq_ok hD
          obtain ⟨⟨_, self2⟩, hD1, hD2⟩ := bind_eq_ok hD
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hD2)
          unfold parse.Input.dispatch at hD1
          obtain ⟨⟨h1, h2, h3, h4⟩, hMF, hev, hok', hlw', hinst', hcn', hcl'⟩ :=
            hDisp _ _ _ _ _ _ _ _ hokF hlwF hinstF hD1
          exact ⟨hMF, h1, h2, h3, h4, hev, hok', hlw', hinst', hcn', hcl'⟩
      obtain ⟨hMF2, hv2, hrd2, hdep2, hown2, hev2, hok2, hlw2, hinst2, hcn2, hcl2⟩ := hS1
      have htEq : inp'.t = self1.t := (congrArg parse.Input.t hEqFin).symm
      have heEq : inp'.env = self1.env := (congrArg parse.Input.env hEqFin).symm
      have hvF : inp'.views = inp.views := ((congrArg parse.Input.views hEqFin).symm.trans hv2).trans hDF1.1
      have hrdF : inp'.recording_deps = inp.recording_deps :=
        ((congrArg parse.Input.recording_deps hEqFin).symm.trans hrd2).trans hDF1.2.1
      have hdepF : inp'.dependencies = inp.dependencies :=
        ((congrArg parse.Input.dependencies hEqFin).symm.trans hdep2).trans hDF1.2.2.1
      have hownF : inp'.dep_graph.owner.val = [] := by
        have h1 : inp'.dep_graph.owner = self1.dep_graph.owner :=
          congrArg parse.DepGraph.owner (congrArg parse.Input.dep_graph hEqFin).symm
        rw [h1, hown2, hdg1Eq, hdgOwner]
      have hdF : inp'.env.decls = inp.env.decls := by rw [heEq, hev2, hdS, hd1]
      have hnmF : inp'.env.name_map = inp.env.name_map := by rw [heEq, hev2, hnmS, hnm1]
      have hniF : inp'.env.name_intern = inp.env.name_intern := by rw [heEq, hev2, hniS, hni1]
      have hccF : inp'.env.checking_cache = inp.env.checking_cache := by rw [heEq, hev2, hccS, hcc1]
      have hMFF : MapFields inp' inp :=
        ⟨((congrArg parse.Input.names hEqFin).symm.trans hMF2.1).trans hMF1.1,
          ((congrArg parse.Input.levels hEqFin).symm.trans hMF2.2.1).trans hMF1.2.1,
          ((congrArg parse.Input.exprs hEqFin).symm.trans hMF2.2.2.1).trans hMF1.2.2.1,
          ((congrArg parse.Input.clique hEqFin).symm.trans hMF2.2.2.2).trans hMF1.2.2.2⟩
      exact ⟨hMFF, hvF, hrdF, hdepF, .inr hownF, by rw [htEq]; exact hok2, by rw [htEq]; exact hlw2, by rw [htEq]; exact hinst2,
        fun k => by rw [htEq, hcn2, hcnF, hcn1],
        fun k => by rw [htEq, hcl2, hclF, hcl1],
        hdF, hnmF, hniF, hccF,
        fun k => by rw [heEq, hev2, hcnES, hcnE1],
        fun k => by rw [heEq, hev2, hckES, hckE1],
        by rw [heEq, hev2]; exact hntS,
        fun n d hg => get_dependency_ok_of_views_decls_cache hvF hccF hdF hg⟩

/-- **Direct `parse.Input.flush` soundness (zero `finishBatchLaws`/`submitBatchLaws`):**
when `parse.Input.flush inp = Result.ok (.Ok (), inp')`, it checks `transaction_failed = false`,
runs `submit` (draining any prior pending batch and dispatching `inp.jobs`), runs `finish`
(draining the newly dispatched batch), checks `clique_complete`, and leaves `inp'` completely
drained (`jobs = []`, `pending = []`, `pending_batch = none`, `transaction_failed = false`) with
`decls`, `name_map`, and `checking_cache` preserved. -/
theorem flush_ok
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input}
    (h : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
    inp.transaction_failed = false ∧
    inp'.transaction_failed = false ∧
    inp'.jobs.val = [] ∧
    inp'.pending.val = [] ∧
    inp'.pending_batch = none ∧
    inp'.env.decls = inp.env.decls ∧
    inp'.env.name_map = inp.env.name_map ∧
    inp'.env.checking_cache = inp.env.checking_cache ∧
    ∃ (inp1 inp2 : parse.Input),
      parse.Input.finish inp = Result.ok (.Ok (), inp1) ∧
      ((inp1.jobs.val = [] ∧ inp2 = inp1) ∨
       (inp1.jobs.val ≠ [] ∧
        ∃ sb : Usize, parse.STORE_BYTES = Result.ok sb ∧
          parse.Input.submit_jobs { inp1 with transaction_failed := true } sb =
            Result.ok (.Ok (), { inp2 with transaction_failed := true }))) ∧
      parse.Input.finish inp2 = Result.ok (.Ok (), inp') := by
  obtain ⟨htfFalse, sb, hsb, self1, hsub, hfin2⟩ := flush_success_binds h
  obtain ⟨inp1, hfin1, _, _, htf1, hSubDisj⟩ := submit_ok hMapErrOk hsub
  have hFin1Env : inp1.env.decls = inp.env.decls ∧ inp1.env.name_map = inp.env.name_map ∧
      inp1.env.checking_cache = inp.env.checking_cache := by
    cases hpb : inp.pending_batch with
    | none =>
      have hEq := (finish_none_ok hMapErrOk hpb hfin1).2.2.2.2.1
      rw [hEq]; exact ⟨rfl, rfl, rfl⟩
    | some pb =>
      obtain ⟨_, _, _, _, _, _, _, _, _, h1, h2, h3⟩ := finish_ok hMapErrOk hpb hfin1
      exact ⟨h1, h2, h3⟩
  have hFin2Post : inp'.pending.val = [] ∧ inp'.pending_batch = none ∧
      inp'.jobs = self1.jobs ∧ inp'.transaction_failed = self1.transaction_failed ∧
      inp'.env.decls = self1.env.decls ∧ inp'.env.name_map = self1.env.name_map ∧
      inp'.env.checking_cache = self1.env.checking_cache := by
    cases hpb : self1.pending_batch with
    | none =>
      obtain ⟨a, b, c, d, e, _, _⟩ := finish_none_ok hMapErrOk hpb hfin2
      exact ⟨a, b, c, d, by rw [e], by rw [e], by rw [e]⟩
    | some pb =>
      obtain ⟨_, _, a, b, c, d, _, _, _, h1, h2, h3⟩ := finish_ok hMapErrOk hpb hfin2
      exact ⟨a, b, c, d, h1, h2, h3⟩
  have hSelf1Jobs : self1.jobs.val = [] ∧ self1.env.decls = inp1.env.decls ∧
      self1.env.name_map = inp1.env.name_map ∧ self1.env.checking_cache = inp1.env.checking_cache := by
    rcases hSubDisj with ⟨hJ, rfl⟩ | ⟨_, _, hJ, h1, h2, h3⟩
    · exact ⟨hJ, rfl, rfl, rfl⟩
    · exact ⟨hJ, h1, h2, h3⟩
  refine ⟨htfFalse, hFin2Post.2.2.2.1.trans (htf1.trans htfFalse),
    by rw [hFin2Post.2.2.1]; exact hSelf1Jobs.1,
    hFin2Post.1, hFin2Post.2.1,
    hFin2Post.2.2.2.2.1.trans (hSelf1Jobs.2.1.trans hFin1Env.1),
    hFin2Post.2.2.2.2.2.1.trans (hSelf1Jobs.2.2.1.trans hFin1Env.2.1),
    hFin2Post.2.2.2.2.2.2.trans (hSelf1Jobs.2.2.2.trans hFin1Env.2.2),
    inp1, self1, hfin1, ?_, hfin2⟩
  rcases hSubDisj with ⟨hJ, rfl⟩ | ⟨hne, hsubJ, _, _, _, _⟩
  · exact Or.inl ⟨hJ, rfl⟩
  · exact Or.inr ⟨hne, sb, hsb, hsubJ⟩

/-- Cell-level environment framing for `native.authorized`: two well-formed `(t, ev)` pairs with
the same `rows`, `nodes`, `levels`, `names`, and `name_keys` cells (e.g. a frozen checking snapshot
`pb.env` with a dense `checking_cache` versus the live `inp.env`) agree on `native.authorized` for
any dead context `ctx`. -/
def NativeAuthorizedEnvFrame : Prop :=
  ∀ (t0 t1 : term.Terms) (ev0 ev1 : env.Environment) (ctx : synthetic.Context)
    (rows : U32 → Option env.Decl) (n : U32),
    ctx.live = false → EnvOK t0 ev0 ctx rows → EnvOK t1 ev1 ctx rows →
    (∀ k, arenaCell t1.scope.nodes k = arenaCell t0.scope.nodes k) →
    (∀ k, arenaCell t1.u.levels k = arenaCell t0.u.levels k) →
    (∀ k, arenaCell ev1.names k = arenaCell ev0.names k) →
    (∀ k, arenaCell ev1.name_keys k = arenaCell ev0.name_keys k) →
    (NativeMatch t1 ev1 ctx n ↔ NativeMatch t0 ev0 ctx n)

theorem nativeAuthorizedEnvFrame : NativeAuthorizedEnvFrame := by
  intro t0 t1 ev0 ev1 ctx rows n hlive hE0 hE1 hcn hcl hcnE hckE
  have hdecl : ∀ m, Leap.EndStatement.lookupDeclInMap ev1.decls m = Leap.EndStatement.lookupDeclInMap ev0.decls m := fun m =>
    (hE1.table.map m).trans (hE0.table.map m).symm
  constructor
  · exact NativeMatch.mono (arenaExtends_of_cells fun k => (hcn k).symm)
      (arenaExtends_of_cells fun k => (hcl k).symm)
      (IndexExtends.of_extends (arenaExtends_of_cells fun k => (hckE k).symm))
      (IndexExtends.of_extends (arenaExtends_of_cells fun k => (hcnE k).symm))
      (fun text m h => (resolve_dead ev1 ev0 ctx text hlive).trans h) (fun m d h => (hdecl m).symm.trans h)
  · exact NativeMatch.mono (arenaExtends_of_cells hcn) (arenaExtends_of_cells hcl)
      (IndexExtends.of_extends (arenaExtends_of_cells hckE)) (IndexExtends.of_extends (arenaExtends_of_cells hcnE))
      (fun text m h => (resolve_dead ev0 ev1 ctx text hlive).trans h) (fun m d h => (hdecl m).trans h)

#print axioms nativeAuthorizedEnvFrame

theorem staticWorld_congr_env_cells
    {t0 t1 : term.Terms} {ev0 ev1 : env.Environment} {ctx : synthetic.Context}
    {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hlive : ctx.live = false)
    (hE0 : EnvOK t0 ev0 ctx rows) (hE1 : EnvOK t1 ev1 ctx rows)
    (hcn : ∀ k, arenaCell t1.scope.nodes k = arenaCell t0.scope.nodes k)
    (hcl : ∀ k, arenaCell t1.u.levels k = arenaCell t0.u.levels k)
    (hcnE : ∀ k, arenaCell ev1.names k = arenaCell ev0.names k)
    (hckE : ∀ k, arenaCell ev1.name_keys k = arenaCell ev0.name_keys k) :
    staticWorld t1 ev1 ctx kn = staticWorld t0 ev0 ctx kn := by
  have hfnL : arenaCell t1.u.levels = arenaCell t0.u.levels := funext hcl
  have hIdxN : ∀ i : Usize,
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev1.names i =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev0.names i := by
    intro i
    unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
    have h1 : verified_arena.Arena.try_get ev1.names i = Result.ok (arenaCell ev1.names i.val) := by
      rw [arena_try_get_eq_append i hE1.namesWF, arenaCell_eq_append hE1.namesWF]
    have h2 : verified_arena.Arena.try_get ev0.names i = Result.ok (arenaCell ev0.names i.val) := by
      rw [arena_try_get_eq_append i hE0.namesWF, arenaCell_eq_append hE0.namesWF]
    unfold verified_arena.Arena.try_get at h1 h2
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h1 h2 ⊢
    rw [h1, h2, hcnE]
  have hGetEq : ∀ n d,
      (do
        let r ← env.Environment.get ev1 n
        match r with
        | core.result.Result.Ok val => Result.ok (core.result.Result.Ok (E := nbe.Failure) val)
        | core.result.Result.Err e => do
          let e1 ← nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.«from» e
          Result.ok (core.result.Result.Err (T := env.Decl) e1)) = Result.ok (.Ok d) ↔
      (do
        let r ← env.Environment.get ev0 n
        match r with
        | core.result.Result.Ok val => Result.ok (core.result.Result.Ok (E := nbe.Failure) val)
        | core.result.Result.Err e => do
          let e1 ← nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.«from» e
          Result.ok (core.result.Result.Err (T := env.Decl) e1)) = Result.ok (.Ok d) := by
    intro n d
    have hSide : ∀ (ev : env.Environment), EnvRows ev rows →
        ((do
          let r ← env.Environment.get ev n
          match r with
          | core.result.Result.Ok val => Result.ok (core.result.Result.Ok (E := nbe.Failure) val)
          | core.result.Result.Err e => do
            let e1 ← nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.«from» e
            Result.ok (core.result.Result.Err (T := env.Decl) e1)) = Result.ok (.Ok d) ↔
         rows n = some d) := by
      intro ev hr
      constructor
      · intro h
        obtain ⟨r, hget, h⟩ := bind_eq_ok h
        cases r with
        | Ok v =>
          have hv := core.result.Result.Ok.inj (Result.ok_injective h)
          subst hv
          exact (env_get_rows hr n v).mp hget
        | Err e =>
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
      · intro hrn
        have hget := (env_get_rows hr n d).mpr hrn
        rw [hget, bind_ok]
    exact (hSide ev1 hE1.table).trans (hSide ev0 hE0.table).symm
  unfold staticWorld
  congr 1
  · funext e; exact hcn e.val
  · funext l; exact hcl l.val
  · funext l; rw [hfnL]
  · funext n
    split
    · rename_i h1
      split
      · rename_i h0
        have heq0 := (hGetEq n h1.choose).mp h1.choose_spec
        have hch : h1.choose = h0.choose := by
          have h1r := (env_get_rows hE0.table n h1.choose).mp (by
            obtain ⟨r, hg, he⟩ := bind_eq_ok heq0
            cases r with
            | Ok v => rw [← core.result.Result.Ok.inj (Result.ok_injective he)]; exact hg
            | Err _ => obtain ⟨_, _, he⟩ := bind_eq_ok he; cases Result.ok_injective he)
          have h0r := (env_get_rows hE0.table n h0.choose).mp (by
            obtain ⟨r, hg, he⟩ := bind_eq_ok h0.choose_spec
            cases r with
            | Ok v => rw [← core.result.Result.Ok.inj (Result.ok_injective he)]; exact hg
            | Err _ => obtain ⟨_, _, he⟩ := bind_eq_ok he; cases Result.ok_injective he)
          rw [h1r] at h0r; exact Option.some.inj h0r
        rw [hch]
      · rename_i h0
        exact (h0 ⟨h1.choose, (hGetEq n h1.choose).mp h1.choose_spec⟩).elim
    · rename_i h1
      split
      · rename_i h0
        exact (h1 ⟨h0.choose, (hGetEq n h0.choose).mpr h0.choose_spec⟩).elim
      · rfl
  · funext n
    have hCond :
        (∃ op s, (do
          let a ← env.Environment.impl.names ev1
          let i ← lift (UScalar.cast .Usize n)
          let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
          Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ∧ native.Op.of s = Result.ok (some op)) ↔
        (∃ op s, (do
          let a ← env.Environment.impl.names ev0
          let i ← lift (UScalar.cast .Usize n)
          let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
          Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ∧ native.Op.of s = Result.ok (some op)) := by
      constructor <;> rintro ⟨op, s, hs, hnat⟩ <;> refine ⟨op, s, ?_, hnat⟩ <;>
        (obtain ⟨a, ha, hs⟩ := bind_eq_ok hs; cases Result.ok_injective ha;
         obtain ⟨i, hi, hs⟩ := bind_eq_ok hs; cases Result.ok_injective hi;
         obtain ⟨a1, ha1, hs⟩ := bind_eq_ok hs)
      · rw [hIdxN] at ha1; rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs
      · rw [← hIdxN] at ha1; rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs
    split
    · rename_i h1
      split
      · rename_i h0
        obtain ⟨s1, hs1, hnat1⟩ := h1.choose_spec
        obtain ⟨s0, hs0, hnat0⟩ := h0.choose_spec
        obtain ⟨a, ha, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective ha
        obtain ⟨i, hi, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective hi
        obtain ⟨a1, ha1, hs1⟩ := bind_eq_ok hs1
        obtain ⟨a', ha', hs0⟩ := bind_eq_ok hs0; cases Result.ok_injective ha'
        obtain ⟨i', hi', hs0⟩ := bind_eq_ok hs0; cases Result.ok_injective hi'
        obtain ⟨a1', ha1', hs0⟩ := bind_eq_ok hs0
        rw [hIdxN] at ha1; rw [ha1] at ha1'; cases Result.ok_injective ha1'
        rw [hs1] at hs0; cases Result.ok_injective hs0
        rw [hnat1] at hnat0; rw [Option.some.inj (Result.ok_injective hnat0)]
      · rename_i h0
        exact (h0 (hCond.mp h1)).elim
    · rename_i h1
      split
      · rename_i h0
        exact (h1 (hCond.mpr h0)).elim
      · rfl
  · funext n
    rw [nativeAuthorizedEnvFrame t0 t1 ev0 ev1 ctx rows n hlive hE0 hE1 hcn hcl hcnE hckE]
    apply propext
    constructor <;> rintro ⟨⟨op, s, hs, hnat⟩, hauth⟩ <;> refine ⟨⟨op, s, ?_, hnat⟩, hauth⟩ <;>
      (obtain ⟨a, ha, hs⟩ := bind_eq_ok hs; cases Result.ok_injective ha;
       obtain ⟨i, hi, hs⟩ := bind_eq_ok hs; cases Result.ok_injective hi;
       obtain ⟨a1, ha1, hs⟩ := bind_eq_ok hs)
    · rw [hIdxN] at ha1; rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs
    · rw [← hIdxN] at ha1; rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs

private theorem storeInv_of_rows_extend {W : World} {G : Ghost} {s : nbe.Store}
    {t t' : term.Terms} {ev ev' : env.Environment} {ctx ctx' : synthetic.Context}
    {rows rows' : U32 → Option env.Decl}
    (h : StoreInv W G s ev) (hE : EnvOK t ev ctx rows) (hE' : EnvOK t' ev' ctx' rows')
    (hSub : ∀ n d, rows n = some d → rows' n = some d) :
    StoreInv W G s ev' := by
  refine h.transport h.clearable (fun _ _ h0 => h0) rfl rfl (fun _ _ h0 => h0)
    h.cache.scopes h.scopesValid h.scopesBound h.lastScopeValid (hnat := h.native) (hheadsEnv := fun hh => ?_)
  intro k v n ls hpack hhas
  obtain ⟨c, hslot, hcls, hcont⟩ := hh k v n ls hpack hhas
  have ⟨d, hd⟩ : ∃ d, rows n = some d := by
    have h1 := (contains_decl_rows hE.table hcont).mp rfl
    cases hr : rows n with
    | none => simp [hr] at h1
    | some d => exact ⟨d, rfl⟩
  have hd' : rows' n = some d := hSub n d hd
  refine ⟨c, hslot, ?_, ?_⟩
  · intro vw hvw
    have hcl0 := hcls { vw with env := ev } rfl
    have hcl1 := view_class_rows_env hE.table (vw := { vw with env := ev }) rfl hcl0
    obtain ⟨c', hc'⟩ := view_class_total hE' hvw n
    have hc'Eq := view_class_rows_env hE'.table hvw hc'
    rw [hd] at hcl1
    rw [hd'] at hc'Eq
    rw [← hcl1] at hc'Eq
    rwa [hc'Eq] at hc'
  · obtain ⟨b, hb⟩ := contains_decl_total hE'.table n
    have h2 := (contains_decl_rows hE'.table hb).mpr (by simp [hd'])
    rwa [h2] at hb

private theorem worker_entry_store_ok {T0 : Type} (RangesInst : parse.Ranges T0)
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    {terms : term.Terms} {env1 : env.Environment} {store store' : nbe.Store}
    {jobs : Slice parse.Job} {order : Slice Usize} {ranges : T0} {store_budget : Usize}
    {lr pan okFlag : Bool} {covered : alloc.vec.Vec (Usize × Usize)}
    (I : term.Terms → nbe.Store → Prop)
    (hI : I terms store)
    (hStep : ∀ (base : Usize × Usize), term.Terms.checkpoint terms = Result.ok base →
      ∀ (t0 t1 : term.Terms) (st0 st1 : nbe.Store) (job : parse.Job)
        (bud0 bud1 : parse.CheckingBudget),
        I t0 st0 → job ∈ jobs.val →
        parse.check_one t0 env1 st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) →
        I t1 st1)
    (h : parse.worker_entry RangesInst terms env1 store jobs order ranges store_budget =
      Result.ok ((.Ok (), store', lr, pan, covered), okFlag)) :
    ∃ terms', I terms' store' := by
  unfold parse.worker_entry at h
  obtain ⟨base, hbase, h⟩ := bind_eq_ok h
  obtain ⟨⟨rc, prog⟩, hcw, h⟩ := bind_eq_ok h
  cases rc with
  | Err _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    cases hinj.1.1
  | Ok tup =>
    rcases tup with ⟨r1, st1, cov1⟩
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ := hinj
    have hrun := hCatch
      (parse.worker_run.Insts.CoreOpsFunctionFnOncePairWorkerStateMut1ProgressTupleResultTuplePairUsizeErrorDiagnosticStoreVecPairUsizeUsize
        RangesInst)
      { terms, store, ranges, env := env1, jobs, order, base }
      { «at» := 0#usize, budget := { bytes := store_budget, large_release := false } }
      prog () (.Ok (), st1, cov1) hcw
    unfold
      parse.worker_run.Insts.CoreOpsFunctionFnOncePairWorkerStateMut1ProgressTupleResultTuplePairUsizeErrorDiagnosticStoreVecPairUsizeUsize
      parse.worker_run.Insts.CoreOpsFunctionFnOncePairWorkerStateMut1ProgressTupleResultTuplePairUsizeErrorDiagnosticStoreVecPairUsizeUsize.call_once
      at hrun
    simp only [Aeneas.Std.uncurry_apply_pair] at hrun
    exact (worker_run_ok RangesInst I (hStep base hbase) hI hrun).1 rfl

end Layered.Check
