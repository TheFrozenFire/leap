import Layered.Check.AddTyped
import Layered.Check.CtorRecFields
import Layered.Check.CtorWorld
import Layered.Check.InductiveBridge
import Layered.Check.ParseSoundness
import Layered.Check.ValidateAllDeps
import Layered.Check.RecursorRowBind
import Layered.Check.ShapeRead
import Layered.Check.GenerateInnerOk
import Layered.Check.MetaStore
import Layered.Check.DeclareFrames
import Layered.Check.VerifyRecsOk
import Layered.Check.NdjsonInductive
import Layered.Check.NdjsonDeps
import Layered.Check.InstallFrame
import Layered.Check.DropRecs

/-!
# Inductive Admission Obligations

The recursor certificates a block's recursor rows are read from (`RecDeclCerts`), the omitted generated recursors
of a block with supplied recursors (`omittedNames`), and the admission premise of an Export inductive record
(`ExportIndAdmit`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalTele ExprDenotes UnivDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell arenaLen
    publicRuleRedexCtx publicRuleRedexRet publicRuleRedexPiType publicRuleSaturatedRedex
    recrHeadSpecWithPerm)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- Single-rule primary ι-reduction obligation (without `B.RecAllowed`, which
`recAllowed_of_generate_phase3` discharges separately) for `publicRule_iota_sound_primary`. -/
def PrimaryRuleIotaOblig {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as}
    (B₁ : BindingTable (E₀.snoc (.inductive I)) pre₁)
    (nodes₁ : Nat → Option expr_ast.Node) (srcLevels₁ : Nat → Option level_ast.Univ)
    (ps : List U32) (hnd : ps.Nodup) (s : Fin ι.nsorts)
    (dec : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (hpsLen : ps.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1))
    (r : env.Rule) : Prop :=
  let E₁ := E₀.snoc (.inductive I)
  let B := (E₁.get .here).block
  let ls : Fin ι.nlevels → Level ps.length := fun j =>
    if hop : dec.onlyProp then .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
    else .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩
  let l : Level ps.length :=
    if hop : dec.onlyProp then .zero else .param ⟨0, by simp [hop] at hpsLen; omega⟩
  ∃ (c : Fin (ι.nctors s)) (occC : Occurrence)
    (rhs₀ : Expr (ζ₀.snoc (.inductive ι)) ps.length 0),
    let Γ := Leap.EndStatement.publicRuleRedexCtx E₁ .here ls l dec (.inl s) c
    let arity := ι.allCtorArity (.inl s) c
    let p := dec.ctorPerm (.inl s) c
    let ps' : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ps.length (ι.casesEnd + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let ms' : ι.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ps.length (ι.casesEnd + arity) := fun
      | .inl s₀ => .var ⟨ι.nparams + s₀.val, by have := s₀.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
      | .inr a => .var ⟨ι.nparams + ι.nsorts + a.val, by have := a.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let fds : Fin (ι.ctors s c).nfields → Expr (ζ₀.snoc (.inductive ι)) ps.length (ι.casesEnd + arity) := fun f =>
      .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields]; omega⟩).val,
        by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields]; omega⟩).isLt; omega⟩
    let recFds : Fin (ι.ctors s c).nrecFields → Expr (ζ₀.snoc (.inductive ι)) ps.length (ι.casesEnd + arity) := fun rf =>
      .var ⟨ι.casesEnd + (p.toLean ⟨(ι.ctors s c).nfields + rf.val, by dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩).val,
        by have := (p.toLean ⟨(ι.ctors s c).nfields + rf.val, by dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩).isLt; omega⟩
    let is := fun i => E₁.allTargetIndex .here ls ps' (.inl s) c fds i
    let ctorApp : Expr (ζ₀.snoc (.inductive ι)) ps.length (ι.casesEnd + arity) := .ctor .here s c ls ps' fds recFds
    let prefixVars : Fin ι.casesEnd → Expr (ζ₀.snoc (.inductive ι)) ps.length (ι.casesEnd + arity) :=
      fun v => .var ⟨v.val, by omega⟩
    let args : Fin (ι.recrEnd (.inl s)) → Expr (ζ₀.snoc (.inductive ι)) ps.length (ι.casesEnd + arity) :=
      Fin.snoc (Fin.append prefixVars is) ctorApp
    let adaptMins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr (ζ₀.snoc (.inductive ι)) ps.length (ι.casesEnd + arity) :=
      fun t c₁ =>
        let nIhs := ι.allCtorNIhs t c₁
        let caseTele := E₁.allCaseTele .here ls
          (fun q => .var (IndSig.RecrBinder.param (s := .inl s) q).resolve)
          (fun t' => .var (IndSig.RecrBinder.motive (s := .inl s) t').resolve) t c₁
        let minorVar : Expr (ζ₀.snoc (.inductive ι)) ps.length
            (ι.recrEnd (.inl s) + ι.allCtorNfields t c₁ + ι.allCtorNrecFields t c₁ + nIhs) :=
          .var ⟨(IndSig.RecrBinder.case (s := .inl s) t c₁).resolve.val,
            by have h := (IndSig.RecrBinder.case (s := .inl s) t c₁).resolve.isLt; omega⟩
        let pubFieldArgs : Fin (ι.allCtorArity t c₁) → Expr (ζ₀.snoc (.inductive ι)) ps.length
            (ι.recrEnd (.inl s) + ι.allCtorNfields t c₁ + ι.allCtorNrecFields t c₁ + nIhs) := fun j =>
          let pos := (dec.ctorPerm t c₁).toMeta j
          .var ⟨ι.recrEnd (.inl s) + pos.val, by have := pos.isLt; dsimp [IndSig.allCtorArity] at *; omega⟩
        let pubIhArgs : Fin nIhs → Expr (ζ₀.snoc (.inductive ι)) ps.length
            (ι.recrEnd (.inl s) + ι.allCtorNfields t c₁ + ι.allCtorNrecFields t c₁ + nIhs) := fun k =>
          let coreIdx := Leap.EndStatement.publicIhCoreIdx dec t c₁ k
          .var ⟨ι.recrEnd (.inl s) + ι.allCtorNfields t c₁ + ι.allCtorNrecFields t c₁ + coreIdx.val,
            by have := coreIdx.isLt; omega⟩
        (caseTele.lam ((minorVar.apps pubFieldArgs).apps pubIhArgs)).subst args
    r.nfields.val = ι.allCtorArity (.inl s) c ∧
    B₁.resolve r.ctor = some occC ∧
    B₁.coord occC = some (.ctor .here s c) ∧
    ExprDenotes E₁ .all B₁ nodes₁ srcLevels₁ ps hnd .nil (fun _ => none) r.rhs rhs₀ ∧
    ExprProjTeleOK E₁ B₁ nodes₁ r.rhs rhs₀ ∧
    (E₁[.nil] ⊢ rhs₀ : Leap.EndStatement.publicRuleRedexPiType E₁ .here ls l dec (.inl s) c) ∧
    (E₁[Γ] ⊢ ok) ∧
    (E₁[Γ] ⊢ Leap.EndStatement.publicRuleSaturatedRedex E₁ .here ls l dec (.inl s) c :
      Leap.EndStatement.publicRuleRedexRet E₁ .here ls dec (.inl s) c) ∧
    (∀ q, E₁[Γ] ⊢ ps' q : B.paramType ls ps' q) ∧
    (∀ t, E₁[Γ] ⊢ ms' t : E₁.allMotiveType .here ls ps' l t) ∧
    (∀ t c₁, E₁[Γ] ⊢ adaptMins t c₁ : E₁.allCaseFnType .here ls ps' ms' t c₁) ∧
    (∀ f, E₁[Γ] ⊢ fds f :
      ((B.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps' fun prev : Fin f.val => fds (prev.castLE f.isLt.le))) ∧
    (∀ f, E₁[Γ] ⊢ recFds f :
      ((B.ctors s c).recursive f).instantiatedType B .here ls ps' (Fin.append ps' fds)) ∧
    (E₁[Γ] ⊢ Fin.append ps' fds ⊣ (B.params ++ (B.ctors s c).ordinaryTele){ls}) ∧
    (E₁[Γ] ⊢ B.iotaType .here ls ps' ms' s c fds recFds : .sort l) ∧
    (E₁[Γ] ⊢ rhs₀.wkClosed.apps (fun v => .var v) ≡
      B.iotaRhs .here ls l ps' ms' adaptMins s c fds recFds :
      Leap.EndStatement.publicRuleRedexRet E₁ .here ls dec (.inl s) c)


/-- Single-sort inductive row binding obligation (for `rowReadsAsC_new_inductive`). -/
def IndRowBind {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as}
    (B₁ : BindingTable (E₀.snoc (.inductive I)) pre₁)
    (dec : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (recursive : Bool) (s : Fin ι.nsorts) (ind : inductive.Ind) (occ : Occurrence) : Prop :=
  let E₁ := E₀.snoc (.inductive I)
  let B := (E₁.get .here).block
  B₁.resolve ind.d.name = some occ →
  B₁.coord occ = some (.ind .here s) ∧
  (∀ c : Fin (ι.nctors s),
    (dec.ctorPerm (.inl s) c).TeleMatch
      (((B.ctors s c).fieldTele B .here Level.param .var).castEnd (Nat.add_assoc ..))
      (dec.srcFields (.inl s) c)) ∧
  (∃ hct : ind.ctors.val.length = ι.nctors s,
    ∀ (j : Nat) (hj : j < ind.ctors.val.length),
      ∃ occC, B₁.resolve (ind.ctors.val[j]'hj) = some occC ∧
        B₁.coord occC = some (.ctor .here s ⟨j, hct ▸ hj⟩)) ∧
  (recursive = false → ∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')), (ι.ctors s' c).nrecFields = 0) ∧
  (B.level ≠ .zero →
    (∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) (f : Fin (ι.ctors s' c).nfields),
      ((B.ctors s' c).ordinary f).level ≤ B.level) ∧
    (∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) (r : Fin (ι.ctors s' c).nrecFields),
      ∃ u_r : Level ι.nlevels,
        (E₁[B.params ++ (B.ctors s' c).ordinaryTele] ⊢
          Metalean.Checker.Value.recFieldBaseType E₁ .here s' c r : .sort u_r) ∧
        u_r ≤ B.level))

/-- The literal-former coverage restriction of the recursor rows: every family former's type, read in the arena
`N`, is a literal Π chain over the `np` parameters and the family's indices. -/
def FormersLiteral (N : verified_arena.Arena expr_ast.Node) (inds : List inductive.Ind) (np : Nat) : Prop :=
  ∀ i ∈ inds, ∃ R, RawTermDenotes (arenaCell N) i.d.ty R ∧
    ∀ j < np + i.indices.val, ∃ a b, rawPiPeel R j = some (.pi a b)

/-- The constructor-dependent obligations of a block's recursor rows, over the recursor's universe parameters `ps`:
the minor premise group reads as the public cases, and each recursor rule satisfies the primary ι-rule obligation. -/
def RecrCtorOblig {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι} {pre₀ : punitEnv.as ⟶ E₀.as}
    (B₁ : BindingTable (E₀.snoc (.inductive I)) pre₀.step)
    (dec : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (nodesOut : verified_arena.Arena expr_ast.Node) (levelsOut : verified_arena.Arena level_ast.Univ)
    (ps : List U32) (Pv Mv Miv : List (U32 × RawTerm)) (np nm nmin : Usize) (kLike : Bool)
    (inds : List inductive.Ind) (hnsorts : ι.nsorts = inds.length) (decls : List env.Decl) : Prop :=
  let E₁ := E₀.snoc (.inductive I)
  ∀ (hnd : ps.Nodup) (hpsLen : ps.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1)),
    (∀ hE₁ : EnvWF E₁,
      MinorsOblig (recWorld hE₁ B₁ (arenaCell nodesOut) (arenaCell levelsOut) ps hnd) .here dec hpsLen Pv Mv Miv) ∧
    ∀ (s : Fin ι.nsorts) (hsD : s.val < decls.length) (rules : alloc.vec.Vec env.Rule),
      (decls[s.val]'hsD).kind = .Recursor np (inds[s.val]'(hnsorts ▸ s.isLt)).indices nm nmin rules kLike
        (inds[s.val]'(hnsorts ▸ s.isLt)).d.name →
      ∀ r ∈ rules.val, PrimaryRuleIotaOblig B₁ (arenaCell nodesOut) (arenaCell levelsOut) ps hnd s dec hpsLen r

/-- The typing of a block's constructors that `ordinary_block_admit_and_setSupported` consumes: its ordinary
fields and their levels, its recursive fields' telescopes and indices, and its target indices. -/
def BlockDirectWF {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι : IndSig} (I : Inductive ζ₀ ι) (h0 : ι.nnested = 0) : Prop :=
  (∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields),
    FieldWF E₀ (I.params ++ (I.ctors s c).ordinaryTeleAux f.val (by omega)) ((I.ctors s c).ordinary f)) ∧
  (∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields),
    I.LevelOK ((I.ctors s c).ordinary f).level) ∧
  (∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields),
    TeleWF E₀ I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele) ((I.ctors s c).recursive f).tele) ∧
  (∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields),
    ∃ idx₀ : Fin (ι.nindices (ι.primarySort h0 ((ι.ctors s c).recursiveTarget f))) →
        Expr ζ₀ ι.nlevels (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity f),
      (∀ i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget f)),
        ((I.ctors s c).recursive f).indices i =
          (idx₀ (i.cast (ι.allNindices_eq_nindices h0 _))).map (.step .refl)) ∧
      I.IdxWF E₀ ((I.params ++ (I.ctors s c).ordinaryTele) ++ ((I.ctors s c).recursive f).tele)
        (ι.primarySort h0 ((ι.ctors s c).recursiveTarget f)) Level.param
        (fun p => .var ⟨p.val, by omega⟩) idx₀) ∧
  (∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
    I.IdxWF E₀ (I.params ++ (I.ctors s c).ordinaryTele) s Level.param
      (fun p => .var ⟨p.val, by omega⟩) (I.ctors s c).targetIndices)

/-- The correspondence binding a logical constructor `(s, c)`'s ordinary fields to the physical constructor
`ct` with field shapes `sh`, read in the logical world `(E₀, B₀)` at the phase-2 arenas `nodes`/`levels`:
`sh` has one ordinary entry per logical ordinary field, and at the binder `p` holding the `k`-th ordinary
field, the logical field's type denotes the binder's domain instantiated at the locals `qs` the walk opened
before it (a prefix of `qsAll`), in any frame equivalent to the logical constructor context so far, under any
free map sending the parameter and ordinary-field locals to their frame variables, and its level is the sort
that the field's certificate infers. -/
def CtorOrdMatch {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre : punitEnv.as ⟶ E₀.as} (B₀ : BindingTable E₀ pre)
    (nodes : Nat → Option expr_ast.Node) (levels : Nat → Option level_ast.Univ) (ps : List U32)
    (hnd : ps.Nodup) (W : World) (T : LocalTable) (Δ : Ctx) {ι : IndSig} (I : Inductive ζ₀ ι)
    (hnl : ι.nlevels = ps.length) (np : Nat) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ct : inductive.Ctor)
    (sh : List (Option (U32 × Usize))) (qsAll : List (U32 × RawTerm)) : Prop :=
  sh.countP (·.isNone) = (ι.ctors s c).nfields ∧
  ∀ (rc : RawTerm), RawTermDenotes nodes ct.d.ty rc →
  ∀ (p : Nat) (ra rb : RawTerm) (k : Fin (ι.ctors s c).nfields),
    rawPiPeel rc p = some (.pi ra rb) → np ≤ p → sh[p - np]? = some none →
    (sh.take (p - np)).countP (·.isNone) = k.val →
    ∀ (qs t : List (U32 × RawTerm)), qsAll = qs ++ t → qs.length = p → (qs.map (·.1)).Nodup →
    ∀ (f : Nat) (hkf : ι.nparams + k.val = f) (Γ : Metalean.Ctx ζ₀ ps.length 0 f) (φ : U32 → Option (Var f)),
      CtxEquiv E₀ Γ (ctxRecast hnl hkf (I.params ++ (I.ctors s c).ordinaryTeleAux k.val k.isLt.le)) →
      CtorFreeSpec np sh qs φ →
    ∀ d, RawTermDenotes nodes d (ra.substBlock (qs.map fun q => RawTerm.free q.1) 0) →
      ExprDenotes E₀ .all B₀ nodes levels ps hnd (varTele Γ) φ d
        (exprRecast hnl hkf ((I.ctors s c).ordinary k).type) ∧
      ∀ τ u, Replays W T Δ (.infer .full CEnv.empty d τ) → Replays W T Δ (.whnf τ (.sort u)) →
        LvlDenotes ps u (levelRecast hnl ((I.ctors s c).ordinary k).level)

/-- The rows a block with generated recursors writes over `rows`: its types, constructors, recursors and
metadata rows. -/
def blockRows (rows : U32 → Option env.Decl) (ds : List env.Decl) (np : Usize) (ctors : List inductive.Ctor)
    (decls dsMeta : List env.Decl) : U32 → Option env.Decl :=
  dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
    (decls.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
      (ctors.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
          Function.update r c.d.name (some (ctorRow np c)))
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)))

/-- Prop-projection motive obligation for the newly admitted inductive block `.here`
(for `worldAgrees_extend_step_lifted`'s `hPropSplit`). -/
def NewIndPropProjOblig {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as}
    {ι : IndSig} (I : Inductive ζ₀ ι) : Prop :=
  let E₁ := E₀.snoc (.inductive I)
  let B := (E₁.get .here).block
  ∀ (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort))
    (hi : IsEmpty (Fin (ι.nindices sSort))) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (fieldIdx : Fin (ι.ctors sSort c).nfields ⊕ Fin (ι.ctors sSort c).nrecFields),
    B.level = .zero →
    (∀ c' : Fin (ι.nctors sSort), c' = c) →
    match fieldIdx with
    | .inl f =>
      (∀ (j : Fin (ι.ctors sSort c).nfields) (_ : j.val < f.val),
        (((B.ctors sSort c).ordinary f).type.mentions ⟨ι.nparams + j.val, by omega⟩ = true) →
        GenericProjOK E₁ .here (Head.here.map (pre₀.step (entry := .inductive I)).sigs)
          sSort c hi ls (((B.ctors sSort c).ordinary j).level{ls}) (.inl j)) →
      E₁[B.params{ls}.snoc (.ind .here sSort ls Subst.id hi.elim)] ⊢
        canonicalProjMotive E₁ .here (Head.here.map (pre₀.step (entry := .inductive I)).sigs)
          sSort c hi ls Subst.id (.inl f) :
        .sort (((B.ctors sSort c).ordinary f).level{ls})
    | .inr r =>
      (∀ (j : Fin (ι.ctors sSort c).nfields),
        ((recFieldBaseType E₁ .here sSort c r).mentions ⟨ι.nparams + j.val, by omega⟩ = true) →
        GenericProjOK E₁ .here (Head.here.map (pre₀.step (entry := .inductive I)).sigs)
          sSort c hi ls (((B.ctors sSort c).ordinary j).level{ls}) (.inl j)) →
      ∃ u_r : Level ℓ,
        E₁[B.params{ls}.snoc (.ind .here sSort ls Subst.id hi.elim)] ⊢
          canonicalProjMotive E₁ .here (Head.here.map (pre₀.step (entry := .inductive I)).sigs)
            sSort c hi ls Subst.id (.inr r) : .sort u_r

/-- The recursor declarations' certificates a block's recursor rows are read from: the parameter walk of the first
former, each family's motive certificate and its `InfoIn` locals, the order of all the opened locals, the minor premise
locals among them, the number of minor premises, the gadgets' invariant over the block's rows, the output arenas
`NOut`/`LOut` the checkers' arenas embed into, and the cells of the levels and of `Zero` there. -/
def RecDeclCerts (rows : U32 → Option env.Decl) (ds : List env.Decl) (ck5 ck7 ck8 : check.Checker)
    (selfRec : inductive.Recursors)
    (NOut : verified_arena.Arena expr_ast.Node) (LOut : verified_arena.Arena level_ast.Univ) (Δ : Ctx)
    (inds : List inductive.Ind) (ctors : List inductive.Ctor) (i0 : inductive.Ind) (levels : Slice U32) (elim : U32)
    (Pv Mv Miv : List (U32 × RawTerm)) (Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec))
    (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))) : Prop :=
  ∃ (T : LocalTable) (infos : List inductive.Info) (e0 : U32) (params : List U32)
    (opens : List (List (U32 × RawTerm))),
    PiPeel (engineWorld ck8.en) T Δ (arenaCell ck8.en.t.scope.nodes) ck8.gadgets i0.d.ty Pv e0 ∧
    Pv.length = i0.params.val ∧
    List.Forall₂ (VarOK ck8.en.t.scope.nodes ck8.en.locals) params Pv ∧
    List.Forall₂ (fun i info => ∃ n, MotiveCert (engineWorld ck8.en) T Δ ck8.en ck8.gadgets n Pv levels elim i info)
      inds infos ∧
    List.Forall₂ (InfoIn ck8.en.t.scope.nodes ck8.en.locals) infos Is ∧
    Mv = Is.map (·.2.2) ∧
    (Pv ++ Is.flatMap (fun iq => iq.1 ++ [iq.2.1, iq.2.2]) ++ opens.flatten).Pairwise
      (fun a b => a.1.val < b.1.val) ∧
    Miv.Sublist opens.flatten ∧ List.Forall₂ (VarOK ck8.en.t.scope.nodes ck8.en.locals) selfRec.minors.val Miv ∧
    Miv.length = ctors.length ∧ Rs.length = ctors.length ∧ selfRec.minors.val.length = ctors.length ∧
    GadgetsInv ck8.en.t (ctors.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
        Function.update r c.d.name (some (ctorRow i0.params c)))
      (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))
      ck8.gadgets ∧
    ArenaExtends ck5.en.t.scope.nodes NOut ∧ ArenaExtends ck5.en.t.u.levels LOut ∧
    ArenaExtends ck8.en.t.scope.nodes NOut ∧ ArenaExtends ck8.en.t.u.levels LOut ∧
    ArenaExtends ck7.en.t.u.levels LOut ∧ arenaCell LOut 0 = some .Zero ∧
    List.Forall₂ (fun l p => arenaCell LOut l.val = some (.Param p)) levels.val i0.d.params.val


/-- The generated recursors no supplied recursor names (`inductive.rs:1881-1885`). -/
def omittedNames (generated : List env.Decl) (recs : List inductive.Rec) : List U32 :=
  (generated.map (·.name)).filter (fun n => recs.all (·.d.name != n))

/-- Single-constructor row binding obligation (genuinely consumes the constructor telescope,
`CtorStep` chain, and `PosWalk` decomposition derived by `ctorCert_to_ctorTele_and_pos`
from Phase 2's `CtorCert`, mirroring `hFormerMatch`, before supplying `rowReadsAsC_new_constructor`). -/
def CtorRowBind {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as}
    (B₁ : BindingTable (E₀.snoc (.inductive I)) pre₁)
    (dec : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (rowsC : U32 → Option env.Decl) (ck3 : check.Checker) (G3 : Ghost) (Δ3 : Ctx)
    (inds : Slice inductive.Ind) (params levels : Slice U32) (ul : Lvl)
    (nodesOut : Nat → Option expr_ast.Node)
    (ps : List U32) (hnd0 : ps.Nodup) (hnlevels : ι.nlevels = ps.length)
    (ct : inductive.Ctor) (occ : Occurrence) : Prop :=
  let E₁ := E₀.snoc (.inductive I)
  let B := (E₁.get .here).block
  let nodesCk3 := arenaCell ck3.en.t.scope.nodes
  let levelsCk3 := arenaCell ck3.en.t.u.levels
  B₁.resolve ct.d.name = some occ →
  ∃ (ty₀ : Expr (ζ₀.snoc (.inductive ι)) ps.length 0)
    (u : Level ps.length),
    ExprDenotes E₁ .all B₁ nodesCk3 levelsCk3 ps hnd0 .nil (fun _ => none) ct.d.ty ty₀ ∧
    ExprProjTeleOK E₁ B₁ nodesCk3 ct.d.ty ty₀ ∧
    (E₁[.nil] ⊢ ty₀ : .sort u) ∧
    ∀ (i0 : inductive.Ind) (xs : List U32) (bodyF : U32)
      (doms : List U32) (_ : doms.length = xs.length)
      (states : List (List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))))
      (_ : states.length = xs.length + 1)
      (Δ_ctor : Metalean.Ctx (ζ₀.snoc (.inductive ι)) ps.length 0 xs.length)
      (ef' : Expr (ζ₀.snoc (.inductive ι)) ps.length xs.length) (uf : Level ps.length),
      inds.val[0]? = some i0 →
      i0.params.val ≤ xs.length →
      xs.length - i0.params.val = ct.fields.val →
      TeleWF E₁ (fun _ => True) .nil Δ_ctor →
      (∀ (k : Nat) (hk : k < xs.length),
        let Δ_pre : Metalean.Ctx (ζ₀.snoc (.inductive ι)) ps.length 0 k :=
          (splitTele0 (p := k) (q := xs.length - k) (Δ_ctor.castEnd (by omega))).1
        CtorStep rowsC (engineWorld ck3.en) G3.locals Δ3 ck3 i0.params params ul .Positive inds levels
          (states[k]'(by omega)) (doms[k]'(by omega)) (xs[k]'hk) (states[k + 1]'(by omega)) ∧
        ExprDenotes E₁ .all B₁ nodesCk3 levelsCk3 ps hnd0 (varTele Δ_pre)
          (fun _ => none) (doms[k]'(by omega))
          (Metalean.Ctx.entry Δ_ctor (Nat.zero_le k) hk) ∧
        ExprProjTeleOK E₁ B₁ nodesCk3 (doms[k]'(by omega))
          (Metalean.Ctx.entry Δ_ctor (Nat.zero_le k) hk) ∧
        (i0.params.val ≤ k →
          ∃ (qsP : List (U32 × RawTerm)) (efP : U32) (raw' : RawTerm)
            (Δ_rec : Metalean.Ctx (ζ₀.snoc (.inductive ι)) ps.length k (k + qsP.length))
            (φF : U32 → Option (Var (k + qsP.length)))
            (efR' : Expr (ζ₀.snoc (.inductive ι)) ps.length (k + qsP.length)) (ufR : Level ps.length),
            TeleWF E₁ (fun _ => True) Δ_pre Δ_rec ∧
            RawTermDenotes nodesCk3 efP raw' ∧
            ExprDenotes E₁ .all B₁ nodesCk3 levelsCk3 ps hnd0 (varTele (Δ_pre ++ Δ_rec)) φF efP efR' ∧
            ExprProjTeleOK E₁ B₁ nodesCk3 efP efR' ∧
            (E₁[Δ_pre ++ Δ_rec] ⊢ efR' : .sort ufR) ∧
            (E₁[Δ_pre] ⊢ Metalean.Ctx.entry Δ_ctor (Nat.zero_le k) hk ≡ Δ_rec.pi efR' typ))) →
      ExprDenotes E₁ .all B₁ nodesCk3 levelsCk3 ps hnd0 (varTele Δ_ctor)
        (fun _ => none) bodyF ef' →
      ExprProjTeleOK E₁ B₁ nodesCk3 bodyF ef' →
      (E₁[Δ_ctor] ⊢ ef' : .sort uf) →
      (E₁[.nil] ⊢ ty₀ ≡ Δ_ctor.pi ef' typ) →
      ∃ (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort)) (occInd : Occurrence),
        B₁.coord occ = some (.ctor .here sSort c) ∧
        B₁.resolve ct.induct = some occInd ∧
        B₁.coord occInd = some (.ind .here sSort) ∧
        ct.fields.val = ι.allCtorArity (.inl sSort) c ∧
        (∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = ps.length),
          let lsFun : Param ps.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
          let lsI : Fin ι.nlevels → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
          (E₁[B.params{lsI} ++ (dec.srcFields (.inl sSort) c){lsI}] ⊢ ok) ∧
          (dec.ctorPerm (.inl sSort) c).TeleMatch
            (((B.ctors sSort c).fieldTele B .here lsI .var).castEnd (Nat.add_assoc ..))
            ((dec.srcFields (.inl sSort) c){lsI}) ∧
          (E₁[.nil] ⊢
            (ctorHeadSpec E₁ .here sSort c lsI
              (dec.ctorPerm (.inl sSort) c) ((dec.srcFields (.inl sSort) c){lsI})).type ≡
            ty₀{lsFun} typ)) ∧
        (B.level = .zero →
          (∀ c' : Fin (ι.nctors sSort), c' = c) →
          (hi : IsEmpty (Fin (ι.nindices sSort))) →
          ∀ dec', B₁.indDecor .here = some dec' →
            let ret : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + ι.allCtorArity (.inl sSort) c) :=
              .ind .here sSort Level.param (fun p => .var ⟨p.val, by omega⟩) hi.elim
            ty₀ = hnlevels ▸ (B.params ++ dec'.srcFields (.inl sSort) c).pi ret ∧
            ∀ (f : Nat) (_ : f < ι.allCtorArity (.inl sSort) c) (bNode : U32),
              PiBodyAt nodesOut ct.d.ty (ι.nparams + f) bNode →
              SrcFieldUsed dec' sSort c f →
              ¬ NodesAvoids nodesOut bNode 0)

/-- The family rows' binding obligations: each family name resolves to its family's coordinate, and a block with
constructors satisfies `IndRowBind`. -/
def IndRowsOblig {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as}
    (B₁ : BindingTable (E₀.snoc (.inductive I)) pre₁) (dec : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (recursive : Bool) (inds : List inductive.Ind) (hnsorts : ι.nsorts = inds.length) (ctors : List inductive.Ctor) :
    Prop :=
  (∀ (s : Fin ι.nsorts) (occ : Occurrence),
    B₁.resolve (inds[s.val]'(hnsorts ▸ s.isLt)).d.name = some occ → B₁.coord occ = some (.ind .here s)) ∧
  (ctors ≠ [] → ∀ (s : Fin ι.nsorts) (occ : Occurrence),
    IndRowBind B₁ dec recursive s (inds[s.val]'(hnsorts ▸ s.isLt)) occ)

/-- The recursor rows' binding obligations: each recursor name resolves to its recursor's coordinate, each family name
resolves, the family formers are literal (`FormersLiteral` over the arena `N1`), and a block with constructors
satisfies `RecrCtorOblig`. -/
def RecrRowsOblig {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι} {pre₀ : punitEnv.as ⟶ E₀.as}
    (B₁ : BindingTable (E₀.snoc (.inductive I)) pre₀.step)
    (dec : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (N1 nodesOut : verified_arena.Arena expr_ast.Node) (levelsOut : verified_arena.Arena level_ast.Univ)
    (ps : List U32) (Pv Mv Miv : List (U32 × RawTerm)) (np nm nmin : Usize) (kLike : Bool)
    (inds : List inductive.Ind) (hnsorts : ι.nsorts = inds.length) (ctors : List inductive.Ctor)
    (decls : List env.Decl) : Prop :=
  (∀ (s : Fin ι.nsorts) (hsD : s.val < decls.length) (occ : Occurrence),
    B₁.resolve (decls[s.val]'hsD).name = some occ → B₁.coord occ = some (.recr .here (.inl s))) ∧
  (∀ s : Fin ι.nsorts, ∃ occ, B₁.resolve (inds[s.val]'(hnsorts ▸ s.isLt)).d.name = some occ) ∧
  FormersLiteral N1 inds np.val ∧
  (ctors ≠ [] → RecrCtorOblig B₁ dec nodesOut levelsOut ps Pv Mv Miv np nm nmin kLike inds hnsorts decls)

/-- Every logical constructor `(s, c)` corresponds to some physical constructor of phase 2 and its field
shapes: its ordinary fields (`CtorOrdMatch`), its parameter binders, ordinary-field binders and target under
the rigid reading of its type (`CtorRigidMatch`), and its family, the `s`-th of the block's `names`. The
physical constructor's later binders and target do not mention its recursive fields (`CtorRecUnused`), and its
recursive fields correspond to the logical ones (`CtorRecMatch`). -/
def CtorsOrdMatch {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre : punitEnv.as ⟶ E₀.as} (B₀ : BindingTable E₀ pre)
    (ck3 : check.Checker) (T : LocalTable) (Δ : Ctx) (ps : List U32) (hnd : ps.Nodup) {ι : IndSig}
    (I : Inductive ζ₀ ι) (hnl : ι.nlevels = ps.length) (np : Nat) (ctors : List inductive.Ctor)
    (shapes : List (alloc.vec.Vec (Option (U32 × Usize)))) (names : List U32) (h0 : ι.nnested = 0)
    (lvls : List U32) (rowsF : U32 → Option env.Decl) (npU : Usize) (paramsS lvlsS : Slice U32) (ul : Lvl)
    (indsS : Slice inductive.Ind) : Prop :=
  ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
    ∃ (j : Nat) (hj : j < ctors.length) (hjs : j < shapes.length),
      (∀ (xs : List U32) (sF : CtorWalkState) (ef : U32),
        CtorTele (arenaCell ck3.en.t.scope.nodes)
          (CtorStep rowsF (engineWorld ck3.en) T Δ ck3 npU paramsS ul .Positive indsS lvlsS)
          ([], alloc.vec.Vec.new U32, alloc.vec.Vec.new (Option (U32 × Usize))) (ctors[j]'hj).d.ty xs sF ef →
        OpenedRun ck3.en.t.scope.nodes ck3.en.locals xs sF.1 →
        CtorOrdMatch B₀ (arenaCell ck3.en.t.scope.nodes) (arenaCell ck3.en.t.u.levels) ps hnd (engineWorld ck3.en)
          T Δ I hnl np s c (ctors[j]'hj) (shapes[j]'hjs).val sF.1) ∧
      (∀ hnp : ι.nparams = np, CtorRigidMatch B₀ (arenaCell ck3.en.t.scope.nodes) (arenaCell ck3.en.t.u.levels) ps hnd
        I hnl np hnp s c (ctors[j]'hj) (shapes[j]'hjs).val) ∧
      names[s.val]? = some (ctors[j]'hj).induct ∧
      CtorRecUnused (arenaCell ck3.en.t.scope.nodes) np (ctors[j]'hj) (shapes[j]'hjs).val ∧
      CtorRecMatch B₀ (arenaCell ck3.en.t.scope.nodes) (arenaCell ck3.en.t.u.levels) ps hnd I h0 hnl np s c
        (ctors[j]'hj) (shapes[j]'hjs).val names lvls

/-- `c` fills one of the `Known` slots whose names the strengthening keeps in every masked world
(`KnownClean`, `StringKnownClean`). -/
def KnownSlot (W : World) (c : U32) : Prop :=
  W.known.nat = some c ∨ W.known.nat_zero = some c ∨ W.known.nat_succ = some c ∨
    W.known.bool_true = some c ∨ W.known.bool_false = some c ∨ W.known.string = some c ∨
    W.known.string_of_list = some c ∨ W.known.char_ = some c ∨ W.known.char_of_nat = some c ∨
    W.known.list = some c ∨ W.known.list_nil = some c ∨ W.known.list_cons = some c

/-- The block's family names are new in the world `W` of its phase-1 check: none is settled (`resolved`), no
declared row mentions one, and no family's type mentions one. -/
def BlockNamesFresh (W : World) (resolved : U32 → Prop) (inds : List inductive.Ind) : Prop :=
  ∀ m ∈ inds.map (·.d.name), ¬ resolved m ∧ (∀ n d, W.decl n = some d → ¬ CRowEdge W n m) ∧
    ∀ ind ∈ inds, ¬ CTermNames W.node ind.d.ty m

/-- How a block's constructor typing is obtained: from its phase-2 certificates when no family name fills a
`Known` slot, and otherwise (the blocks `Nat`, `String`, `Char`, `List`, whose families the strengthening cannot
mask) from its direct typing `BlockDirectWF`. -/
def KnownSlotPath (W : World) {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι : IndSig} (I : Inductive ζ₀ ι) (h0 : ι.nnested = 0)
    (inds : List inductive.Ind) : Prop :=
  (∀ m ∈ inds.map (·.d.name), ¬ KnownSlot W m) ∨ BlockDirectWF E₀ I h0

/-- The world `W` with the declaration rows `R`. -/
noncomputable def withRows (W : Layered.Nbe.World) (R : U32 → Option env.Decl) : Layered.Nbe.World :=
  { W with decl := fun n => (R n).map declInfo }

/-- The binding obligations of a safe Export inductive record, for every run of `inductive.add` from `input`
to `out` (`inductive.rs:474-482`): the block is safe and not nested, and its logical entry `I`, binding table
`B₁` and target generation context `g₁` satisfy the obligations of `inductive_add_export_metalean_sound`. -/
def ExportIndAdmit (input out : parse.Input) (rows : U32 → Option env.Decl) (kn knOut : nbe.Known)
    (g₀ : GenContextC) (L₀ : LogicalWorld) {ι : IndSig} (I : Inductive L₀.ζ ι)
    (g₁ : GenContextC) (K₁ : U32 → Prop) (B₁ B₂ : BindingTable (L₀.E.snoc (.inductive I)) L₀.pre.step) :
    Prop :=
    ∀ (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
      (header : inductive.BlockHeader) (recs : alloc.vec.Vec inductive.Rec) (input1 recorded input3 : parse.Input)
      (recnames : alloc.vec.Vec U32) (i0 : inductive.Ind),
      inductive.check_block input1 inds ctors header (.Export recs) = Result.ok (.Ok (), out) →
      header.names.val = inds.val.map (·.d.name) → input1 = { input with t := input1.t } →
      inds.val[0]? = some i0 → (∀ r ∈ recs.val, r.d.«partial» = false ∧ r.d.params.val.Nodup) →
      (blockNames inds.val ctors.val recs.val).Nodup →
      (∀ i ∈ inds.val, TermClosed input.t i.d.ty) → (∀ c ∈ ctors.val, TermClosed input.t c.d.ty) →
      (∀ rc ∈ recs.val, TermClosed input.t rc.d.ty ∧ ∀ np ni nm nmin rules k ind,
        rc.d.kind = .Recursor np ni nm nmin rules k ind → ∀ rule ∈ rules.val, TermClosed input.t rule.rhs) →
      recnames.val.Nodup → (∀ rn ∈ recnames.val, rn ∉ header.names.val ∧ ∀ c ∈ ctors.val, c.d.name ≠ rn) →
      (∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = header.np ∧ i.d.params.val = header.ps.val ∧
        i.all.val = header.names.val) →
      (∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = header.ps.val ∧ c.params = header.np) →
      parse.Input.record_package_verdicts input1 = Result.ok recorded → recorded.env = input1.env →
      arenaCell recorded.t.scope.nodes = arenaCell input1.t.scope.nodes →
      arenaCell recorded.t.u.levels = arenaCell input1.t.u.levels →
      input3.t = recorded.t → input3.checks = recorded.checks →
      (∃ input1' : parse.Input, input1'.t = recorded.t ∧ input1'.env = input1.env ∧ input1'.checks = recorded.checks ∧
        inductive.reserved_recursor_names input1' (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3)) →
      ((∀ i ∈ inds.val, i.d.unsafe_ = false) ∧ (∀ c ∈ ctors.val, c.d.unsafe_ = false) ∧
      (∀ r ∈ recs.val, r.d.unsafe_ = false) ∧
        ∀ nst1 : inductive.Nested,
          (∃ (nst : inductive.Nested) (inp1' inp2_0 : parse.Input),
            inductive.Nested.new input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) =
              Result.ok (.Ok nst, inp1') ∧
            inductive.Nested.replace_ctors nst inp1' = Result.ok (.Ok (), nst1, inp2_0)) →
          -- Non-nested branch (`nst1.mapping.val = []`):
          (nst1.mapping.val = [] ∧
            ∀ (inp2 out4 : parse.Input) (decls : alloc.vec.Vec env.Decl)
              (recursive reflexive : Bool) (nested : Usize) (res : U32) (ils : alloc.vec.Vec U32),
            nested = 0#usize →
            inductive.generate_nested input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
              (alloc.vec.Vec.deref recnames) .Generated =
              Result.ok (.Ok (decls, recursive, reflexive, nested, res, ils), out4) →
            (∃ (nst : inductive.Nested) (inp1' : parse.Input),
              inductive.Nested.new input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) =
                Result.ok (.Ok nst, inp1') ∧
              inductive.Nested.replace_ctors nst inp1' = Result.ok (.Ok (), nst1, inp2)) →
            inductive.generate_inner inp2 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
              (alloc.vec.Vec.deref recnames) = Result.ok (.Ok (decls, recursive, reflexive, res, ils), out4) →
            inp2.env = input3.env →
            ArenaExtends input.t.scope.nodes inp2.t.scope.nodes →
            ArenaExtends input.t.u.levels inp2.t.u.levels →
            ArenaExtends input.env.names inp2.env.names →
            StoreOK inp2.t.u.levels inp2.t.scope → LevelArenaWF inp2.t.u.levels → InstOK inp2.t →
            EnvOK inp2.t inp2.env synthetic.Context.LIVE rows →
            nbe.Known.new inp2.env synthetic.Context.LIVE = Result.ok kn →
            (∃ G', StoreInv (staticWorld inp2.t inp2.env inp2.context inp2.context.known) G' inp2.checks inp2.env) →
            CachedContextOK inp2 → inp2.context_reset = false →
            inp2.context_source = (inp2.env.synthetic_installs, inp2.views.current, inp2.views.generation) →
            NameTablesOK inp2.env →
            (∀ rn ∈ recnames.val, rn.val < arenaLen inp2.env.names ∧
              ∀ text, arenaCell inp2.env.names rn.val = some text → text ∉ reservedTexts) →
            -- Phase 1–3 certificates:
            (∀ (ck1 : check.Checker) (G1 : Ghost) (Δ1 : Ctx) (ul : Lvl) (params : alloc.vec.Vec U32)
                (pqs : List (U32 × RawTerm)) (names levels : alloc.vec.Vec U32) (ds : List env.Decl)
                (ck3 : check.Checker) (G3 : Ghost) (Δ3 : Ctx)
                (shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
                (ck5 : check.Checker) (G5 : Ghost) (Δ5 : Ctx) (b : Bool) (t7 : term.Terms)
                (ctx1 ctx2 ctx3 : synthetic.Context) (cap1 cap2 cap3 tak1 tak2 tak3 : parse.Input)
                (sel1 sel2 sel3 : nbe.Store),
                Inv (engineWorld ck1.en) G1 Δ1 ck1.en →
                WorldExtends (staticWorld inp2.t inp2.env inp2.context inp2.context.known) (engineWorld ck1.en) →
                EnvOK ck1.en.t ck1.en.env ck1.en.context rows →
                (ck1.en.env = inp2.env ∧ ck3.en.env.name_map = inp2.env.name_map) →
                Δ1.params = i0.d.params.val → Δ1.unsafe_ = i0.d.unsafe_ → Δ1.partial_ = false →
                LvlEval (arenaCell ck1.en.t.u.levels) res ul →
                List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val) →
                (∀ ind ∈ inds.val, FormerCert (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params
                  i0.params.val ind.d.ty (i0.params.val + ind.indices.val) ul) →
                (∀ S, NamesFresh (engineWorld ck1.en) S →
                  (∀ ind ∈ inds.val, ∀ c, CTermNames (engineWorld ck1.en).node ind.d.ty c → S c = false) →
                  ∀ (s : Fin inds.val.length),
                  ∃ xs, xs.length = i0.params.val + (inds.val[s.val]'s.isLt).indices.val ∧
                    FormerCertClean (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params (fun c => S c = false)
                      (inds.val[s.val]'s.isLt).d.ty i0.params.val xs ul ∧
                    (∀ k (hk : k < xs.length) xi, arenaCell ck1.en.t.scope.nodes (xs[k]'hk).1.val = some (.Free xi) →
                      ∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val → l.ty.Below 0 ∧ l.value = none) ∧
                    ∀ k (hk : k < xs.length), BinderPolarity (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets
                      (decide (s.val = 0)) i0.params.val k (xs[k]'hk)) →
                (∀ (s : Fin inds.val.length),
                  ∀ i, ¬ CTermFrees (engineWorld ck1.en).node (inds.val[s.val]'s.isLt).d.ty i) →
                GadgetsInv ck1.en.t rows ck1.gadgets →
                OpenedRun ck1.en.t.scope.nodes ck1.en.locals params.val pqs →
                params.val.length = i0.params.val →
                (∀ i ∈ inds.val.take ils.val.length,
                  i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name)) →
                List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds →
                ils.val.length = inds.val.length →
                (Inv (engineWorld ck3.en) G3 Δ3 ck3.en ∧ OuterOK (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) ck3.en ∧ ck3.en.context = ctx2 ∧ ck3.en.known = ctx2.known ∧ ck3.en.env.names = ck1.en.env.names ∧ (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added)) →
                (ctx2 = ctx1 → WorldExtends (engineWorld ck1.en) (engineWorld ck3.en)) →
                LevelArenaWF ck3.en.t.u.levels →
                ArenaExtends ck1.en.t.scope.nodes ck3.en.t.scope.nodes →
                ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels →
                Δ3.params = i0.d.params.val → Δ3.unsafe_ = i0.d.unsafe_ → Δ3.partial_ = false →
                List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = ck3.en.env ∧
                  ck0.en.context = ctx2 ∧
                  CtorCert (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
                    (engineWorld ck3.en) G3.locals Δ3 ck0 ck3 x inds.slice
                    (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul .Positive sh) ctors.val shapes.val →
                Inv (engineWorld ck5.en) G5 Δ5 ck5.en →
                (ctx3 = ctx2 → WorldExtends (engineWorld ck3.en) (engineWorld ck5.en)) →
                LevelArenaWF ck5.en.t.u.levels →
                ArenaExtends ck3.en.t.scope.nodes ck5.en.t.scope.nodes →
                ArenaExtends ck3.en.t.u.levels ck5.en.t.u.levels →
                Δ5.params = i0.d.params.val → Δ5.unsafe_ = i0.d.unsafe_ → Δ5.partial_ = false →
                (b = false → term.Terms.positive ck3.en.t res = Result.ok true ∨ (inds.val.length = 1 ∧ ctors.val = []) ∨
                  (inds.val.length = 1 ∧ ∃ c0 rc, ctors.val = [c0] ∧
                    RawTermDenotes (arenaCell ck3.en.t.scope.nodes) c0.d.ty rc ∧
                    FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs)) →
                t7.scope = ck5.en.t.scope → t7.instance_params = ck5.en.t.instance_params →
                ArenaExtends ck5.en.t.u.levels t7.u.levels →
                names.val = inds.val.map (·.d.name) →
                (∃ (t0 : term.Terms) (ck0 : check.Checker) (input1' : parse.Input) (ck2 : check.Checker)
                    (input2' : parse.Input) (ck4 : check.Checker),
                  term.Terms.param_levels inp2.t (alloc.vec.Vec.deref i0.d.params) = Result.ok (levels, t0) ∧
                  parse.views.Input.context { inp2 with t := t0 } = Result.ok (ctx1, cap1) ∧
                  parse.Input.package_store cap1 ctx1 = Result.ok (sel1, tak1) ∧
                  check.Checker.with_safety tak1.t tak1.env ctx1 sel1 i0.d.params i0.d.unsafe_ = Result.ok ck0 ∧
                  inductive.check_formers_and_domains ck0 inds.slice ctors.slice i0.params (alloc.vec.Vec.new U32) =
                    Result.ok (.Ok (res, ils), ck1, params) ∧
                  inductive.has_recursive_ctor ck1.en.t tak1.env ctors.slice
                    (alloc.vec.Vec.deref names) = Result.ok recursive ∧
                  inductive.declare_checked_inductives { tak1 with t := ck1.en.t, checks := ck1.en.s } inds.slice
                    ctors.slice (alloc.vec.Vec.deref names) recursive res (alloc.vec.Vec.deref ils) =
                    Result.ok (.Ok (), input1') ∧
                  parse.views.Input.context input1' = Result.ok (ctx2, cap2) ∧
                  parse.Input.package_store cap2 ctx2 = Result.ok (sel2, tak2) ∧
                  check.Checker.continuing tak2.t tak2.env ctx2 sel2 i0.d.params
                    i0.d.unsafe_ ck1.en.locals ck1.en.local_binders = Result.ok ck2 ∧
                  inductive.check_ctors ck2 ctors.slice inds.slice (alloc.vec.Vec.deref params)
                    (alloc.vec.Vec.deref levels) res (alloc.vec.Vec.deref names) .Positive =
                    Result.ok (.Ok (reflexive, shapes), ck3) ∧
                  inductive.declare_constructors { tak2 with t := ck3.en.t, checks := ck3.en.s } ctors.slice
                    i0.params = Result.ok (.Ok (), input2') ∧
                  parse.views.Input.context input2' = Result.ok (ctx3, cap3) ∧
                  parse.Input.package_store cap3 ctx3 = Result.ok (sel3, tak3) ∧
                  check.Checker.continuing tak3.t tak3.env ctx3 sel3 i0.d.params
                    i0.d.unsafe_ ck3.en.locals ck3.en.local_binders = Result.ok ck4 ∧
                  inductive.eliminates_only_into_prop ck4 inds.slice ctors.slice (alloc.vec.Vec.deref params) res =
                    Result.ok (.Ok b, ck5)) →
                -- Phase 4–5 recursors & metadata:
                (∀ (ck7 : check.Checker) (G7 : Ghost) (Δ7 : Ctx) (ck8 : check.Checker) (recps : alloc.vec.Vec U32)
                    (kLike : Bool) (elim : U32) (selfRec : inductive.Recursors)
                    (Pv Mv Miv : List (U32 × RawTerm))
                    (Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec))
                    (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)))
                    (ctx4 : synthetic.Context) (cap4 tak4 : parse.Input) (sel4 : nbe.Store),
                    Inv (engineWorld ck7.en) G7 Δ7 ck7.en →
                    WorldExtends (engineWorld ck5.en) (engineWorld ck7.en) →
                    ck7.en.t = t7 →
                    (∃ e7, ck7.en.env = e7 ∧
                      parse.views.Input.context { tak3 with t := t7, env := e7, checks := ck5.en.s } =
                        Result.ok (ctx4, cap4) ∧
                      parse.Input.package_store cap4 ctx4 = Result.ok (sel4, tak4) ∧
                      check.Checker.with_safety tak4.t tak4.env ctx4 sel4 recps i0.d.unsafe_ = Result.ok ck7 ∧
                      (b = true → e7 = ck5.en.env ∧ t7 = ck5.en.t) ∧
                      (b = false → ∃ n, inductive.fresh_universe ck5.en.env (alloc.vec.Vec.deref i0.d.params) =
                        Result.ok (n, e7) ∧ term.Terms.level ck5.en.t (level_ast.Univ.Param n) = Result.ok (elim, t7))) →
                    inductive.recursor_declarations ck7 inds.slice ctors.slice
                      (alloc.vec.Vec.deref shapes) recnames.slice
                      (alloc.vec.Vec.deref recps) (alloc.vec.Vec.deref levels) kLike elim = Result.ok (.Ok decls, ck8) →
                    selfRec.names = recnames.slice →
                    selfRec.universes = recps.slice →
                    selfRec.k = kLike →
                    RecDeclCerts rows ds ck5 ck7 ck8 selfRec out4.t.scope.nodes out4.t.u.levels Δ7 inds.val ctors.val i0
                      (alloc.vec.Vec.deref levels) elim Pv Mv Miv Rs Is →
                    List.Forall₂ (DeclOut selfRec inds.val ck8.en.t.scope.nodes Pv Mv Miv
                      (Pv.map fun q => RawTerm.free q.1) (Mv.map fun q => RawTerm.free q.1)
                      (Miv.map fun q => RawTerm.free q.1) Rs Is i0.params (Slice.len inds.slice) kLike)
                      decls.val (inds.val.zipIdx 0) →
                    (kLike = true ↔ inds.val.length = 1 ∧ universe.Terms.level_eq ck5.en.t res 0#u32 = Result.ok true ∧
                      ∃ c, ctors.val = [c] ∧ c.fields = 0#usize) →
                    (b = true → elim = 0#u32 ∧ recps = i0.d.params) →
                    (b = false → ∃ n, arenaCell ck7.en.t.u.levels elim.val = some (level_ast.Univ.Param n) ∧
                      recps.val = n :: i0.d.params.val ∧ n ∉ i0.d.params.val) →
                    (∀ (dsSup dsMeta : List env.Decl),
                      List.Forall₂ (SuppliedRow decls.val) recs.val dsSup →
                      List.Forall₂ (MetaRow recursive reflexive 0#usize res) (inds.val.zip ils.val) dsMeta →
                      StoreOK out.t.u.levels out.t.scope → LevelArenaWF out.t.u.levels → InstOK out.t →
                      NameTablesOK out.env →
                      ArenaExtends out4.t.scope.nodes out.t.scope.nodes → ArenaExtends out4.t.u.levels out.t.u.levels →
                      out.env.names = out4.env.names → out.checks = out4.checks →
                      (∀ W', NativeOK W' ⟨out.checks, out.env⟩ → StoreInv W' Ghost.init out.checks out.env) →
                      HolderOK out.t out.env out.checks.verdict_known out.checks.native →
                      EnvOK out.t out.env synthetic.Context.LIVE
                        (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                          (fun n => if n ∈ omittedNames decls.val recs.val then none else
                            dsSup.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                              (decls.val.foldl
                                (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                                (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                                    Function.update r c.d.name (some (ctorRow i0.params c)))
                                  (ds.foldl
                                    (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                                    rows))) n)) →
                      (∀ actual ∈ recs.val, SuppliedRecCert (arenaCell out4.t.scope.nodes) out.t decls.val actual) →
                      (∀ actual ∈ recs.val, ∀ np ni nm nmin rules k ind,
                        actual.d.kind = .Recursor np ni nm nmin rules k ind →
                        ∀ r ∈ rules.val, ∀ raw, RawTermDenotes (arenaCell out4.t.scope.nodes) r.rhs raw →
                          ∀ c, ConstIn c raw → c ∉ omittedNames decls.val recs.val) →
                  (∀ n ∈ blockNames inds.val ctors.val recs.val, ∀ d,
                    env.Environment.get out.env n = Result.ok (.Ok d) →
                    (∀ raw, RawTermDenotes (arenaCell out.t.scope.nodes) d.ty raw → ∀ c, ConstIn c raw →
                      c ∉ omittedNames decls.val recs.val) ∧
                    ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
                      ∀ raw, RawTermDenotes (arenaCell out.t.scope.nodes) r.rhs raw → ∀ c, ConstIn c raw →
                        c ∉ omittedNames decls.val recs.val) →
                  DepClosed out →
                  (MarksBelow input (arenaLen input.t.scope.nodes) → MarksBelow out (arenaLen input.t.scope.nodes)) →
                  ArenaExtends input.t.scope.nodes out4.t.scope.nodes → ArenaExtends input.t.u.levels out4.t.u.levels →
                  ArenaExtends ck5.en.t.scope.nodes out4.t.scope.nodes → ArenaExtends ck5.en.t.u.levels out4.t.u.levels →
                  (∀ d ∈ decls.val, rows d.name = none) →
                  (∀ d ∈ decls.val, ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind) →
                  (∀ (j : Nat) (hj : j < decls.val.length), recnames.val[j]? = some (decls.val[j]'hj).name) →
                  (∀ d ∈ decls.val, d.«partial» = false ∧ ∀ np ni nm nmin rules k ind,
                    d.kind = .Recursor np ni nm nmin rules k ind → ind ∈ inds.val.map (·.d.name) ∧
                      ∀ r ∈ rules.val, r.ctor ∈ ctors.val.map (·.d.name)) →
                  InputOuterEq out input →
                  (∀ n d, env.Environment.get out.env n = Result.ok (.Ok d) →
                    TermClosed input.t d.ty ∧ (∀ val hints, d.kind = .Definition val hints → TermClosed input.t val) ∧
                    ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
                      TermClosed input.t r.rhs) →
                  ArenaExtends input.env.names out.env.names →
                  nbe.Known.new out.env synthetic.Context.LIVE = Result.ok knOut →
                    
                    B₁.drop (· ∈ omittedNames decls.val recs.val)
                      (DroppedSpelling g₁ (· ∈ omittedNames decls.val recs.val)) = B₂ ∧
                    ∃ (g_ck1 : GenContextC) (hnd0 : i0.d.params.val.Nodup),
                      GenKnownMatch (engineWorld ck1.en) g_ck1 ∧
                      (∀ n d, CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) n →
                        (engineWorld ck1.en).decl n = some d → d.Safe → ∃ occ, L₀.B.resolve n = some occ) ∧
                      (∀ ind ∈ inds.val, ∀ c, CTermNames (engineWorld ck1.en).node ind.d.ty c →
                        CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c) ∧
                      (∀ sp ∈ fixedSpellings,
                        match g_ck1.resolve sp with
                        | none => L₀.B.support sp = none
                        | some n =>
                          match (engineWorld ck1.en).decl n with
                          | some d =>
                            if d.unsafe_ = false ∧ d.partial_ = false then
                              ∃ occ, L₀.B.resolve n = some occ ∧ L₀.B.support sp = some occ
                            else L₀.B.support sp = none
                          | none => L₀.B.support sp = none) ∧
                      ((∀ n d, g_ck1.resolve `Nat = some n → (engineWorld ck1.en).decl n = some d → d.Safe →
                          g₀.resolve `Nat = some n ∧ (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d) ∧
                       (∀ n d, g_ck1.resolve `Nat.zero = some n → (engineWorld ck1.en).decl n = some d → d.Safe →
                          g₀.resolve `Nat.zero = some n ∧ (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d) ∧
                       (∀ n d, g_ck1.resolve `Nat.succ = some n → (engineWorld ck1.en).decl n = some d → d.Safe →
                          g₀.resolve `Nat.succ = some n ∧ (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d) ∧
                       (∀ n d, g_ck1.resolve `Bool = some n → (engineWorld ck1.en).decl n = some d → d.Safe →
                          g₀.resolve `Bool = some n ∧ (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d)) ∧
                      (∀ cname op x y r occ rc,
                        (engineWorld ck1.en).ClassIs cname .Definition → (engineWorld ck1.en).natOp cname = some op →
                        (engineWorld ck1.en).authorized cname → NativeResult (engineWorld ck1.en) op x y r →
                        L₀.B.resolve cname = some occ → L₀.B.coord occ = some rc →
                        (staticWorld input.t input.env synthetic.Context.LIVE kn).natOp cname = some op ∧
                        (staticWorld input.t input.env synthetic.Context.LIVE kn).authorized cname ∧
                        NativeResult (staticWorld input.t input.env synthetic.Context.LIVE kn) op x y r) ∧
                      ∃ (h0 : ι.nnested = 0)
                        (hnsorts : ι.nsorts = inds.val.length)
                        (hnparams : ι.nparams = i0.params.val)
                        (hnlevels : ι.nlevels = i0.d.params.val.length)
                        (hnindices : ∀ s : Fin ι.nsorts, ι.nindices s = (inds.val[s.val]'(hnsorts ▸ s.isLt)).indices.val),
                      Fin.sum ι.nctors = ctors.val.length ∧
                      (inds.val.length = 1 → ctors.val = [] → ∀ s : Fin ι.nsorts, ι.nctors s = 0) ∧
                      (∀ (h0' : 0 < ι.nsorts) (c : inductive.Ctor),
                        inds.val.length = 1 → ctors.val = [c] →
                        ι.nctors ⟨0, h0'⟩ = 1 ∧
                          ∀ hc0 : 0 < ι.nctors ⟨0, h0'⟩, ι.allCtorArity (.inl ⟨0, h0'⟩) ⟨0, hc0⟩ = c.fields.val) ∧
                      (∀ c0 rc, b = false → inds.val.length = 1 → ctors.val = [c0] →
                        RawTermDenotes (arenaCell ck3.en.t.scope.nodes) c0.d.ty rc →
                        FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs →
                        (∀ s : Fin ι.nsorts, ι.nctors s ≤ 1) ∧
                        (∀ s c (f : Fin (ι.ctors s c).nfields),
                          ((I.ctors s c).ordinary f).level = .zero ∨
                            ∃ i, ((I.ctors s c).targetIndices i).isVar = some (ι.nparams + f.val)) ∧
                        (∀ s c (_ : Fin (ι.ctors s c).nrecFields), I.level = .zero)) ∧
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
                              TeleWF L₀.E (fun _ => True) I.params (I.indices s))) ∧
                      BlockNamesFresh (engineWorld ck1.en) (fun c => ∃ occ, L₀.B.resolve c = some occ) inds.val ∧
                      KnownSlotPath (engineWorld ck1.en) L₀.E I h0 inds.val ∧
                      (∀ m occ, L₀.B.resolve m = some occ → (engineWorld ck3.en).authorized m →
                        (engineWorld ck1.en).authorized m) ∧
                      (∀ ct ∈ ctors.val, ∀ c, CTermNames (engineWorld ck3.en).node ct.d.ty c →
                        CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c ∨
                          c ∈ inds.val.map (·.d.name)) ∧
                      (∀ ct ∈ ctors.val, ∃ rc, RawTermDenotes (arenaCell ck3.en.t.scope.nodes) ct.d.ty rc ∧
                        rc.maxBound = 0 ∧ rc.freeBound = 0) ∧
                      ((∀ m ∈ inds.val.map (·.d.name), ¬ KnownSlot (engineWorld ck1.en) m) → ∀ nm : alloc.vec.Vec U32, nm.val = inds.val.map (·.d.name) →
                        inductive.literal_has_occ ck3.en.env (Array.to_slice term.NAT_LITERAL_NAMES)
                            (alloc.vec.Vec.deref nm) ≠ Result.ok true ∧
                          inductive.literal_has_occ ck3.en.env (Array.to_slice term.STRING_LITERAL_NAMES)
                            (alloc.vec.Vec.deref nm) ≠ Result.ok true) ∧
                      CtorsOrdMatch L₀.B ck3 G3.locals Δ3 i0.d.params.val hnd0 I hnlevels i0.params.val ctors.val shapes.val (inds.val.map fun i : inductive.Ind => i.d.name) h0 levels.val (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) i0.params (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul inds.slice ∧
                      ∃ (dec : IndBlockDecor (L₀.E.snoc (.inductive I)) .here),
                      B₁.indDecor .here = some dec ∧
                      dec.onlyProp = b ∧
                      BindingTableExtends L₀.B B₁ (.step .refl) ∧
                      (∀ {ι' : IndSig} (η : Head L₀.ζ (.inductive ι'))
                        (dec₁ : IndBlockDecor (L₀.E.snoc (.inductive I)) (η.map (.step .refl))),
                        B₁.indDecor (η.map (.step .refl)) = some dec₁ →
                        ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl)) ∧
                      IndRowsOblig B₁ dec recursive inds.val hnsorts ctors.val ∧
                      (∀ (j : Nat) (hj : j < ctors.val.length) (occ : Occurrence),
                        CtorRowBind B₁ dec
                          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
                          ck3 G3 Δ3 inds.slice (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul
                          (arenaCell out.t.scope.nodes) i0.d.params.val hnd0 hnlevels (ctors.val[j]'hj) occ) ∧
                      RecrRowsOblig B₁ dec ck1.en.t.scope.nodes out.t.scope.nodes out.t.u.levels recps.val Pv Mv Miv i0.params
                        (Slice.len inds.slice) (Slice.len selfRec.minors) kLike inds.val hnsorts ctors.val decls.val ∧
                      (∀ n dRaw occ, rows n = some dRaw →
                        B₁.resolve n = some occ → L₀.B.resolve n = some occ) ∧
                      (∀ sp ∈ builtinSpellings, ¬ DroppedSpelling g₁ (· ∈ omittedNames decls.val recs.val) sp) ∧
                      (∀ n occ, B₁.resolve n = some occ →
                        ∃ d, (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d ∧ d.Safe) ∧
                      (∀ n d, CFootprint (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)) g₁ K₁ n →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d → d.Safe →
                        ∃ occ, B₁.resolve n = some occ) ∧
                      (∀ sp ∈ fixedSpellings,
                        match g₁.resolve sp with
                        | none => B₁.support sp = none
                        | some n =>
                          match (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n with
                          | some d =>
                            if d.unsafe_ = false ∧ d.partial_ = false then
                              ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
                            else B₁.support sp = none
                          | none => B₁.support sp = none) ∧
                      GenKnownMatch (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)) g₁ ∧
                      (∀ n d occ {ι'} (η : Head (L₀.ζ.snoc (.inductive ι)) (.inductive ι'))
                        (sSort : Fin ι'.nsorts) (c : Fin (ι'.nctors sSort)),
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d →
                        B₁.resolve n = some occ → B₁.coord occ = some (.ctor η sSort c) →
                        ¬ ((staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d ∧ L₀.B.resolve n = some occ) →
                        ∃ ind np nf, d.kind = .Constructor ind np nf) ∧
                      (∀ n d, g₁.resolve `Nat = some n →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d → d.Safe →
                        (g₀.resolve `Nat = some n ∧ ∃ d₀, (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                        ∃ natT : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                          litC (L₀.E.snoc (.inductive I)) B₁ `Nat List.nil = some natT ∧
                          (∀ k : Nat, ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                            litN (L₀.E.snoc (.inductive I)) B₁ k = some t ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ t : natT))) ∧
                      (∀ n d, g₁.resolve `Nat.zero = some n →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d → d.Safe →
                        (g₀.resolve `Nat.zero = some n ∧ ∃ d₀, (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                        ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                          litC (L₀.E.snoc (.inductive I)) B₁ `Nat.zero List.nil = some t) ∧
                      (∀ n d, g₁.resolve `Nat.succ = some n →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d → d.Safe →
                        (g₀.resolve `Nat.succ = some n ∧ ∃ d₀, (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                        ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                          litC (L₀.E.snoc (.inductive I)) B₁ `Nat.succ List.nil = some t) ∧
                      (∀ n d, g₁.resolve `Bool = some n →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).decl n = some d → d.Safe →
                        (g₀.resolve `Bool = some n ∧ ∃ d₀, (staticWorld input.t input.env synthetic.Context.LIVE kn).decl n = some d₀ ∧ d₀.Safe) ∨
                        ∃ boolT bt bf : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                          litC (L₀.E.snoc (.inductive I)) B₁ `Bool List.nil = some boolT ∧
                          litC (L₀.E.snoc (.inductive I)) B₁ `Bool.true List.nil = some bt ∧
                          litC (L₀.E.snoc (.inductive I)) B₁ `Bool.false List.nil = some bf ∧
                          ((L₀.E.snoc (.inductive I))[.nil] ⊢ bt : boolT) ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ bf : boolT)) ∧
                      (∀ ofL : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                        litC (L₀.E.snoc (.inductive I)) B₁ `String.ofList List.nil = some ofL →
                        (∃ ofL₀ : Expr L₀.ζ 0 0, litC L₀.E L₀.B `String.ofList List.nil = some ofL₀ ∧
                          ofL = ofL₀.map (.step .refl)) ∨
                        ∃ strT A : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
                          litC (L₀.E.snoc (.inductive I)) B₁ `String List.nil = some strT ∧
                          ((L₀.E.snoc (.inductive I))[.nil] ⊢ ofL : .forallE A strT.wk)) ∧
                      (∀ cname op x y r occ rc,
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).ClassIs cname .Definition →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).natOp cname = some op →
                        (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)).authorized cname →
                        NativeResult (withRows (staticWorld out.t out.env synthetic.Context.LIVE knOut) (blockRows rows ds i0.params ctors.val decls.val dsMeta)) op x y r →
                        B₁.resolve cname = some occ → B₁.coord occ = some rc →
                        (∃ rc₀, (staticWorld input.t input.env synthetic.Context.LIVE kn).ClassIs cname .Definition ∧
                          (staticWorld input.t input.env synthetic.Context.LIVE kn).natOp cname = some op ∧
                          (staticWorld input.t input.env synthetic.Context.LIVE kn).authorized cname ∧
                          NativeResult (staticWorld input.t input.env synthetic.Context.LIVE kn) op x y r ∧
                          L₀.B.resolve cname = some occ ∧ L₀.B.coord occ = some rc₀ ∧ rc = rc₀.map (.step .refl)) ∨
                        ∃ (h' a' b' T r' : Expr (L₀.ζ.snoc (.inductive ι)) 0 0),
                          denoteCoord (L₀.E.snoc (.inductive I)) B₁ rc List.nil = some h' ∧
                          litN (L₀.E.snoc (.inductive I)) B₁ x = some a' ∧
                          litN (L₀.E.snoc (.inductive I)) B₁ y = some b' ∧
                          (∀ z, r = .nat z → litN (L₀.E.snoc (.inductive I)) B₁ z = some r') ∧
                          (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
                            ∃ bocc brc, B₁.resolve bname = some bocc ∧ B₁.coord bocc = some brc ∧
                              denoteCoord (L₀.E.snoc (.inductive I)) B₁ brc List.nil = some r') ∧
                          ((L₀.E.snoc (.inductive I))[.nil] ⊢ .app (.app h' a') b' ≡ r' : T)) ∧
                      (∀ {ι' : IndSig} (η₀ : Head L₀.ζ (.inductive ι')) (sSort : Fin ι'.nsorts)
                        (c : Fin (ι'.nctors sSort)) (hi : IsEmpty (Fin (ι'.nindices sSort)))
                        {ℓ : Nat} (ls : Fin ι'.nlevels → Level ℓ) (j : Fin (ι'.ctors sSort c).nfields),
                        GenericProjOK (L₀.E.snoc (.inductive I)) (η₀.map (.step .refl)) (Head.here.map (L₀.pre.step (entry := .inductive I)).sigs)
                          sSort c hi ls
                          (((((L₀.E.snoc (.inductive I)).get (η₀.map (.step .refl))).block.ctors sSort c).ordinary j).level{ls}) (.inl j) →
                        GenericProjOK L₀.E η₀ (Head.here.map L₀.pre.sigs) sSort c hi ls
                          ((((L₀.E.get η₀).block.ctors sSort c).ordinary j).level{ls}) (.inl j)) ∧
                      NewIndPropProjOblig (pre₀ := L₀.pre) I)))))

end Layered.Check
