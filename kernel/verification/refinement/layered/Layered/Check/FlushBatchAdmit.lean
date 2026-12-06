import Layered.Check.DeclareFrames
import Layered.Check.InductiveObligations
import Layered.Check.M1Coupling
import Layered.Check.RowNodesCongr
import Layered.Check.FlushIdle
import Layered.Check.FlushOwner

/-!
# Batch admission of a flushed batch

`FlushBatchAdmit` folds a flushed batch of safe declarations into a Metalean `M1Target`, and
`FlushBatchAdmit.run` derives every `EnvWF.snoc` from `flush_metalean_sound`'s certificates.
`staticWorld_levels_eval` reads a static world's level as a raw universe evaluation.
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

def declStreamStep_comp {S₀ S₁ S₂ : CheckedWorld}
    (s₁ : DeclStreamStep S₀ S₁) (s₂ : DeclStreamStep S₁ S₂) :
    DeclStreamStep S₀ S₂ where
  stepPre := s₁.stepPre ≫ s₂.stepPre
  preEq := by rw [← Category.assoc, s₁.preEq, s₂.preEq]
  preserves := fun h0 => s₂.preserves (s₁.preserves h0)

theorem forallEnv_comp_local {p : ∀ {ζ sig}, Env ζ → Entry ζ sig → Prop}
    {ζ₀ ζ₁ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {p₁ : E₀.as ⟶ E₁.as} {p₂ : E₁.as ⟶ E₂.as}
    (h₁ : Env.Prefix.ForallEnv p p₁) (h₂ : Env.Prefix.ForallEnv p p₂) :
    Env.Prefix.ForallEnv p (p₁ ≫ p₂) := by
  induction h₂ with
  | refl => exact h₁
  | step _ hp ih => exact .step (ih h₁) hp

theorem staticWorld_levels_eval {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} (l : U32) (v : Lvl)
    (h : (staticWorld t ev ctx kn).level l = some v) :
    RawUnivEval (arenaCell t.u.levels) l v := by
  dsimp only [staticWorld] at h
  split at h
  · rename_i hex
    cases Option.some.inj h
    exact rawUnivEval_of_lvlEval hex.choose_spec
  · cases h

/-- **Genuine batch-admission derivation (`FlushBatchAdmit`)** folding a flushed batch of safe
declarations (`Axiom`, `Opaque`/`Theorem`, `Definition`) into a Metalean `M1Target` with ZERO
caller-supplied `EnvWF`, ZERO `HasType`, ZERO `DeclStreamStep`, ZERO `WorldAgreesC`, and ZERO
`M1InputCoupled`. Every `EnvWF.snoc` proof is derived by `FlushBatchAdmit.run` directly from
`flush_metalean_sound`'s `DeclMetaleanSound` certificates. -/
inductive FlushBatchAdmit (inp' : parse.Input) (gOf : synthetic.Context → GenContextC) :
    List parse.Job → M1Target → M1Target → Type 1 where
  | nil (T : M1Target) : FlushBatchAdmit inp' gOf List.nil T T
  | snocAxiom {jobs : List parse.Job} {job : parse.Job} {T₀ Tₘ : M1Target}
      (prev : FlushBatchAdmit inp' gOf jobs T₀ Tₘ)
      (hndNew : job.decl.params.val.Nodup)
      (occNew : Occurrence)
      (ty₀ : Expr Tₘ.ζ job.decl.params.val.length 0)
      (hKind : job.decl.kind = .Axiom)
      (htyD : ExprDenotes Tₘ.E .all Tₘ.B (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
        job.decl.params.val hndNew .nil (fun _ => none) job.decl.ty ty₀)
      (htyP : ExprProjTeleOK Tₘ.E Tₘ.B (arenaCell inp'.t.scope.nodes) job.decl.ty ty₀)
      (hAxOK : Metalean.ClassicalAxiomOK Tₘ.E ty₀)
      (g₁ : GenContextC) (K₁ : U32 → Prop)
      (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
      (B₁ : BindingTable (Tₘ.E.snoc (.axiom ty₀)) Tₘ.pre.step)
      (hext : BindingTableExtends Tₘ.B B₁ (.step .refl))
      (hdecInj : ∀ {ι : IndSig} (η : Head Tₘ.ζ (.inductive ι))
        (dec₁ : IndBlockDecor (Tₘ.E.snoc (.axiom ty₀)) (η.map (.step .refl))),
        B₁.indDecor (η.map (.step .refl)) = some dec₁ →
        ∃ dec₀ : IndBlockDecor Tₘ.E η, Tₘ.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
      (hcoNew : B₁.coord occNew = some (.const .axiom job.decl.params.val.length .here))
      (hBResNew : B₁.resolve job.decl.name = some occNew)
      (hDeclNew : ∀ n d occ, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d →
        B₁.resolve n = some occ →
        Tₘ.B.resolve n = some occ ∨ (n = job.decl.name ∧ d = declInfo job.decl ∧ occ = occNew))
      (hResolveSafe : ∀ n occ, B₁.resolve n = some occ →
        ∃ d, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d ∧ d.Safe)
      (hResolvesFootJob : ∀ n d,
        CFootprint (staticWorld inp'.t inp'.env job.context job.context.known) (gOf job.context)
          (DeclInputNames (staticWorld inp'.t inp'.env job.context job.context.known) job.decl job.value) n →
        (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
        ∃ occ, Tₘ.B.resolve n = some occ)
      (hSpellingsJob : ∀ sp ∈ fixedSpellings,
        match (gOf job.context).resolve sp with
        | none => Tₘ.B.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env job.context job.context.known).decl n with
          | some d =>
            if d.unsafe_ = false ∧ d.partial_ = false then
              ∃ occ, Tₘ.B.resolve n = some occ ∧ Tₘ.B.support sp = some occ
            else Tₘ.B.support sp = none
          | none => Tₘ.B.support sp = none)
      (hReservedJob :
        (∀ n d, (gOf job.context).resolve `Nat = some n →
          (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, (gOf job.context).resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat.zero = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, (gOf job.context).resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat.succ = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, (gOf job.context).resolve `Bool = some n →
          (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Bool = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d))
      (hNatJob : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env job.context job.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env job.context job.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env job.context job.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env job.context job.context.known) op x y r →
        Tₘ.B.resolve cname = some occ → Tₘ.B.coord occ = some rc →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op ∧
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname ∧
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r)
      (hResolvesFoot : ∀ n d,
        CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ K₁ n →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
        ∃ occ, B₁.resolve n = some occ)
      (hSpellings : ∀ sp ∈ fixedSpellings,
        match g₁.resolve sp with
        | none => B₁.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
          | some d =>
            if d.unsafe_ = false ∧ d.partial_ = false then
              ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
            else B₁.support sp = none
          | none => B₁.support sp = none)
      (hKnown : GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁)
      (hReservedStep :
        (∀ n d, g₁.resolve `Nat = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat.zero = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat.succ = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Bool = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Bool = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ ofL : Expr (Tₘ.ζ.snoc (.const .axiom job.decl.params.val.length)) 0 0,
          litC (Tₘ.E.snoc (.axiom ty₀)) B₁ `String.ofList List.nil = some ofL →
          (∃ ofL₀ : Expr Tₘ.ζ 0 0, litC Tₘ.E Tₘ.B `String.ofList List.nil = some ofL₀ ∧
            ofL = ofL₀.map (.step .refl)) ∨
          (∃ strT A : Expr (Tₘ.ζ.snoc (.const .axiom job.decl.params.val.length)) 0 0,
            litC (Tₘ.E.snoc (.axiom ty₀)) B₁ `String List.nil = some strT ∧
            ((Tₘ.E.snoc (.axiom ty₀))[.nil] ⊢ ofL : .forallE A strT.wk))))
      (hNatStep : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
        B₁.resolve cname = some occ → B₁.coord occ = some rc →
        ∃ rc₀, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition ∧
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op ∧
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname ∧
          NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r ∧
          Tₘ.B.resolve cname = some occ ∧ Tₘ.B.coord occ = some rc₀ ∧ rc = rc₀.map (.step .refl))
      (hPropProj : ∀ hE₁ : EnvWF (Tₘ.E.snoc (.axiom ty₀)),
        PropProjMotiveOK (LogicalWorld.mk _ (Tₘ.E.snoc (.axiom ty₀)) hE₁ Tₘ.pre.step B₁
          (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels) ps₁ hnodup₁ u₁ p₁)) :
      FlushBatchAdmit inp' gOf (jobs ++ [job]) T₀
        ⟨g₁, K₁, _, Tₘ.E.snoc (.axiom ty₀), Tₘ.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩
  | snocOpaque {jobs : List parse.Job} {job : parse.Job} {T₀ Tₘ : M1Target}
      (prev : FlushBatchAdmit inp' gOf jobs T₀ Tₘ)
      (hndNew : job.decl.params.val.Nodup)
      (occNew : Occurrence)
      (val : U32) (hVal : job.value = some val)
      (ty₀ : Expr Tₘ.ζ job.decl.params.val.length 0)
      (hKind : job.decl.kind = .Opaque)
      (htyD : ExprDenotes Tₘ.E .all Tₘ.B (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
        job.decl.params.val hndNew .nil (fun _ => none) job.decl.ty ty₀)
      (htyP : ExprProjTeleOK Tₘ.E Tₘ.B (arenaCell inp'.t.scope.nodes) job.decl.ty ty₀)
      (g₁ : GenContextC) (K₁ : U32 → Prop)
      (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
      (B₁ : BindingTable (Tₘ.E.snoc (.opaque ty₀)) Tₘ.pre.step)
      (hext : BindingTableExtends Tₘ.B B₁ (.step .refl))
      (hdecInj : ∀ {ι : IndSig} (η : Head Tₘ.ζ (.inductive ι))
        (dec₁ : IndBlockDecor (Tₘ.E.snoc (.opaque ty₀)) (η.map (.step .refl))),
        B₁.indDecor (η.map (.step .refl)) = some dec₁ →
        ∃ dec₀ : IndBlockDecor Tₘ.E η, Tₘ.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
      (hcoNew : B₁.coord occNew = some (.const .opaque job.decl.params.val.length .here))
      (hBResNew : B₁.resolve job.decl.name = some occNew)
      (hDeclNew : ∀ n d occ, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d →
        B₁.resolve n = some occ →
        Tₘ.B.resolve n = some occ ∨ (n = job.decl.name ∧ d = declInfo job.decl ∧ occ = occNew))
      (hResolveSafe : ∀ n occ, B₁.resolve n = some occ →
        ∃ d, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d ∧ d.Safe)
      (hResolvesFootJob : ∀ n d,
        CFootprint (staticWorld inp'.t inp'.env job.context job.context.known) (gOf job.context)
          (DeclInputNames (staticWorld inp'.t inp'.env job.context job.context.known) job.decl job.value) n →
        (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
        ∃ occ, Tₘ.B.resolve n = some occ)
      (hSpellingsJob : ∀ sp ∈ fixedSpellings,
        match (gOf job.context).resolve sp with
        | none => Tₘ.B.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env job.context job.context.known).decl n with
          | some d =>
            if d.unsafe_ = false ∧ d.partial_ = false then
              ∃ occ, Tₘ.B.resolve n = some occ ∧ Tₘ.B.support sp = some occ
            else Tₘ.B.support sp = none
          | none => Tₘ.B.support sp = none)
      (hReservedJob :
        (∀ n d, (gOf job.context).resolve `Nat = some n →
          (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, (gOf job.context).resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat.zero = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, (gOf job.context).resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat.succ = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, (gOf job.context).resolve `Bool = some n →
          (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Bool = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d))
      (hNatJob : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env job.context job.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env job.context job.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env job.context job.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env job.context job.context.known) op x y r →
        Tₘ.B.resolve cname = some occ → Tₘ.B.coord occ = some rc →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op ∧
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname ∧
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r)
      (hResolvesFoot : ∀ n d,
        CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ K₁ n →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
        ∃ occ, B₁.resolve n = some occ)
      (hSpellings : ∀ sp ∈ fixedSpellings,
        match g₁.resolve sp with
        | none => B₁.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
          | some d =>
            if d.unsafe_ = false ∧ d.partial_ = false then
              ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
            else B₁.support sp = none
          | none => B₁.support sp = none)
      (hKnown : GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁)
      (hReservedStep :
        (∀ n d, g₁.resolve `Nat = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat.zero = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat.succ = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Bool = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Bool = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ ofL : Expr (Tₘ.ζ.snoc (.const .opaque job.decl.params.val.length)) 0 0,
          litC (Tₘ.E.snoc (.opaque ty₀)) B₁ `String.ofList List.nil = some ofL →
          (∃ ofL₀ : Expr Tₘ.ζ 0 0, litC Tₘ.E Tₘ.B `String.ofList List.nil = some ofL₀ ∧
            ofL = ofL₀.map (.step .refl)) ∨
          (∃ strT A : Expr (Tₘ.ζ.snoc (.const .opaque job.decl.params.val.length)) 0 0,
            litC (Tₘ.E.snoc (.opaque ty₀)) B₁ `String List.nil = some strT ∧
            ((Tₘ.E.snoc (.opaque ty₀))[.nil] ⊢ ofL : .forallE A strT.wk))))
      (hNatStep : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
        B₁.resolve cname = some occ → B₁.coord occ = some rc →
        ∃ rc₀, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition ∧
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op ∧
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname ∧
          NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r ∧
          Tₘ.B.resolve cname = some occ ∧ Tₘ.B.coord occ = some rc₀ ∧ rc = rc₀.map (.step .refl))
      (hPropProj : ∀ hE₁ : EnvWF (Tₘ.E.snoc (.opaque ty₀)),
        PropProjMotiveOK (LogicalWorld.mk _ (Tₘ.E.snoc (.opaque ty₀)) hE₁ Tₘ.pre.step B₁
          (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels) ps₁ hnodup₁ u₁ p₁)) :
      FlushBatchAdmit inp' gOf (jobs ++ [job]) T₀
        ⟨g₁, K₁, _, Tₘ.E.snoc (.opaque ty₀), Tₘ.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩
  | snocDef {jobs : List parse.Job} {job : parse.Job} {T₀ Tₘ : M1Target}
      (prev : FlushBatchAdmit inp' gOf jobs T₀ Tₘ)
      (hndNew : job.decl.params.val.Nodup)
      (occNew : Occurrence)
      (val : U32) (hints : env.Hints) (hVal : job.value = some val)
      (ty₀ v₀ : Expr Tₘ.ζ job.decl.params.val.length 0)
      (hKind : job.decl.kind = .Definition val hints)
      (htyD : ExprDenotes Tₘ.E .all Tₘ.B (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
        job.decl.params.val hndNew .nil (fun _ => none) job.decl.ty ty₀)
      (htyP : ExprProjTeleOK Tₘ.E Tₘ.B (arenaCell inp'.t.scope.nodes) job.decl.ty ty₀)
      (hvD : ExprDenotes Tₘ.E .all Tₘ.B (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
        job.decl.params.val hndNew .nil (fun _ => none) val v₀)
      (hvP : ExprProjTeleOK Tₘ.E Tₘ.B (arenaCell inp'.t.scope.nodes) val v₀)
      (g₁ : GenContextC) (K₁ : U32 → Prop)
      (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
      (B₁ : BindingTable (Tₘ.E.snoc (.def ty₀ v₀)) Tₘ.pre.step)
      (hext : BindingTableExtends Tₘ.B B₁ (.step .refl))
      (hdecInj : ∀ {ι : IndSig} (η : Head Tₘ.ζ (.inductive ι))
        (dec₁ : IndBlockDecor (Tₘ.E.snoc (.def ty₀ v₀)) (η.map (.step .refl))),
        B₁.indDecor (η.map (.step .refl)) = some dec₁ →
        ∃ dec₀ : IndBlockDecor Tₘ.E η, Tₘ.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
      (hcoNew : B₁.coord occNew = some (.const .def job.decl.params.val.length .here))
      (hBResNew : B₁.resolve job.decl.name = some occNew)
      (hDeclNew : ∀ n d occ, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d →
        B₁.resolve n = some occ →
        Tₘ.B.resolve n = some occ ∨ (n = job.decl.name ∧ d = declInfo job.decl ∧ occ = occNew))
      (hResolveSafe : ∀ n occ, B₁.resolve n = some occ →
        ∃ d, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d ∧ d.Safe)
      (hResolvesFootJob : ∀ n d,
        CFootprint (staticWorld inp'.t inp'.env job.context job.context.known) (gOf job.context)
          (DeclInputNames (staticWorld inp'.t inp'.env job.context job.context.known) job.decl job.value) n →
        (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
        ∃ occ, Tₘ.B.resolve n = some occ)
      (hSpellingsJob : ∀ sp ∈ fixedSpellings,
        match (gOf job.context).resolve sp with
        | none => Tₘ.B.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env job.context job.context.known).decl n with
          | some d =>
            if d.unsafe_ = false ∧ d.partial_ = false then
              ∃ occ, Tₘ.B.resolve n = some occ ∧ Tₘ.B.support sp = some occ
            else Tₘ.B.support sp = none
          | none => Tₘ.B.support sp = none)
      (hReservedJob :
        (∀ n d, (gOf job.context).resolve `Nat = some n →
          (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, (gOf job.context).resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat.zero = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, (gOf job.context).resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat.succ = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, (gOf job.context).resolve `Bool = some n →
          (staticWorld inp'.t inp'.env job.context job.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Bool = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d))
      (hNatJob : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env job.context job.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env job.context job.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env job.context job.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env job.context job.context.known) op x y r →
        Tₘ.B.resolve cname = some occ → Tₘ.B.coord occ = some rc →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op ∧
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname ∧
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r)
      (hResolvesFoot : ∀ n d,
        CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ K₁ n →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
        ∃ occ, B₁.resolve n = some occ)
      (hSpellings : ∀ sp ∈ fixedSpellings,
        match g₁.resolve sp with
        | none => B₁.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
          | some d =>
            if d.unsafe_ = false ∧ d.partial_ = false then
              ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
            else B₁.support sp = none
          | none => B₁.support sp = none)
      (hKnown : GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁)
      (hReservedStep :
        (∀ n d, g₁.resolve `Nat = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat.zero = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Nat.succ = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Bool = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          Tₘ.g.resolve `Bool = some n ∧ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d) ∧
        (∀ ofL : Expr (Tₘ.ζ.snoc (.const .def job.decl.params.val.length)) 0 0,
          litC (Tₘ.E.snoc (.def ty₀ v₀)) B₁ `String.ofList List.nil = some ofL →
          (∃ ofL₀ : Expr Tₘ.ζ 0 0, litC Tₘ.E Tₘ.B `String.ofList List.nil = some ofL₀ ∧
            ofL = ofL₀.map (.step .refl)) ∨
          (∃ strT A : Expr (Tₘ.ζ.snoc (.const .def job.decl.params.val.length)) 0 0,
            litC (Tₘ.E.snoc (.def ty₀ v₀)) B₁ `String List.nil = some strT ∧
            ((Tₘ.E.snoc (.def ty₀ v₀))[.nil] ⊢ ofL : .forallE A strT.wk))))
      (hNatStep : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
        B₁.resolve cname = some occ → B₁.coord occ = some rc →
        (∃ rc₀, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition ∧
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op ∧
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname ∧
          NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r ∧
          Tₘ.B.resolve cname = some occ ∧ Tₘ.B.coord occ = some rc₀ ∧ rc = rc₀.map (.step .refl)) ∨
        (∃ (h' a' b' T r' : Expr (Tₘ.ζ.snoc (.const .def job.decl.params.val.length)) 0 0),
          denoteCoord (Tₘ.E.snoc (.def ty₀ v₀)) B₁ rc List.nil = some h' ∧
          litN (Tₘ.E.snoc (.def ty₀ v₀)) B₁ x = some a' ∧
          litN (Tₘ.E.snoc (.def ty₀ v₀)) B₁ y = some b' ∧
          (∀ z, r = .nat z → litN (Tₘ.E.snoc (.def ty₀ v₀)) B₁ z = some r') ∧
          (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
            ∃ bocc brc, B₁.resolve bname = some bocc ∧ B₁.coord bocc = some brc ∧
              denoteCoord (Tₘ.E.snoc (.def ty₀ v₀)) B₁ brc List.nil = some r') ∧
          ((Tₘ.E.snoc (.def ty₀ v₀))[.nil] ⊢ .app (.app h' a') b' ≡ r' : T)))
      (hPropProj : ∀ hE₁ : EnvWF (Tₘ.E.snoc (.def ty₀ v₀)),
        PropProjMotiveOK (LogicalWorld.mk _ (Tₘ.E.snoc (.def ty₀ v₀)) hE₁ Tₘ.pre.step B₁
          (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels) ps₁ hnodup₁ u₁ p₁)) :
      FlushBatchAdmit inp' gOf (jobs ++ [job]) T₀
        ⟨g₁, K₁, _, Tₘ.E.snoc (.def ty₀ v₀), Tₘ.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩

/-- Executes a `FlushBatchAdmit` plan against the `DeclMetaleanSound` certificates proved by
`flush_metalean_sound`, deriving `EnvWF T₁.E`, a coherent `DeclStreamStep`,
`ForallEnv (StepOK Entry.SetSupported)`, monotonicity of resolved names, and settled coverage of
every admitted job. -/
noncomputable def FlushBatchAdmit.run {inp' : parse.Input} {gOf : synthetic.Context → GenContextC}
    {jobs : List parse.Job} {T₀ T₁ : M1Target}
    (admit : FlushBatchAdmit inp' gOf jobs T₀ T₁)
    (hE₀ : EnvWF T₀.E)
    (hWA₀ : WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
      T₀.g T₀.K (T₀.toLogicalWorld inp' hE₀))
    (hJobsGkm : ∀ job ∈ jobs,
      GenKnownMatch (staticWorld inp'.t inp'.env job.context job.context.known) (gOf job.context))
    (hJobsSound : ∀ job ∈ jobs,
      DeclMetaleanSound (staticWorld inp'.t inp'.env job.context job.context.known)
        (gOf job.context) job.decl job.value job.«theorem») :
    Σ' (hE₁ : EnvWF T₁.E)
       (st : DeclStreamStep (T₀.toCheckedWorld inp' hE₀) (T₁.toCheckedWorld inp' hE₁)),
      Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre ∧
      (∀ n occ, T₀.B.resolve n = some occ → T₁.B.resolve n = some occ) ∧
      (∀ job ∈ jobs, ∃ occ, T₁.B.resolve job.decl.name = some occ) := by
  induction admit with
  | nil T =>
    exact ⟨hE₀, ⟨.refl, Category.comp_id _, id⟩, .refl, fun _ _ h => h, fun _ h => by cases h⟩
  | @snocAxiom jobs job T₀ Tₘ prev hndNew occNew ty₀ hKind htyD htyP hAxOK
      g₁ K₁ ps₁ hnodup₁ u₁ p₁ B₁ hext hdecInj hcoNew hBResNew hDeclNew hResolveSafe
      hResolvesFootJob hSpellingsJob hReservedJob hNatJob
      hResolvesFoot hSpellings hKnown hReservedStep hNatStep hPropProj ih =>
    have hMemJob : job ∈ jobs ++ [job] := by simp
    have hPrev := ih hE₀ hWA₀
      (fun j hj => hJobsGkm j (List.mem_append_left _ hj))
      (fun j hj => hJobsSound j (List.mem_append_left _ hj))
    rcases hPrev with ⟨hEm, stM, hSuppM, hResMonoM, hCovM⟩
    have hWAm := stM.preserves hWA₀
    let Wjob := staticWorld inp'.t inp'.env job.context job.context.known
    have hWAJob : WorldAgreesC Wjob (gOf job.context) (DeclInputNames Wjob job.decl job.value)
        (LogicalWorld.mk Tₘ.ζ Tₘ.E hEm Tₘ.pre Tₘ.B
          (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
          job.decl.params.val hndNew false false) :=
      worldAgreesC_retarget hWAm
        (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
        job.decl.params.val hndNew false false
        (fun _ _ h => h) (fun _ _ h => h)
        (fun _ _ _ hd _ => hd)
        (fun n occ hres => hWAm.resolveSafe n occ hres)
        hResolvesFootJob hSpellingsJob (hJobsGkm job hMemJob)
        (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
        hReservedJob hNatJob
    have hTyEx : ∃ lv, Tₘ.E[.nil] ⊢ ty₀ : .sort lv := by
      obtain ⟨lv, ty', _, _, _, _, _, hTyUniq, _⟩ := hJobsSound job hMemJob _ hWAJob rfl rfl
      exact ⟨lv, (hTyUniq ty₀ htyD).right⟩
    have hE₁ : EnvWF (Tₘ.E.snoc (.axiom ty₀)) := .snoc hEm (.axiom hTyEx)
    have hKindInfo : (declInfo job.decl).kind = .Axiom := by
      unfold declInfo; rw [hKind]
    let hStep : DeclStreamStep (Tₘ.toCheckedWorld inp' hEm)
        (M1Target.toCheckedWorld ⟨g₁, K₁, _, Tₘ.E.snoc (.axiom ty₀), Tₘ.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩ inp' hE₁) :=
      { stepPre := .step .refl
        preEq := rfl
        preserves := fun hW => by
          obtain ⟨lv, hTy₀⟩ := hTyEx
          exact const_decl_step_axiom_sound (nNew := job.decl.name) (dNew := declInfo job.decl)
            (hndNew := hndNew) (occNew := occNew) hW hKindInfo htyD htyP hTy₀
            (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels) ps₁ hnodup₁ u₁ p₁
            B₁ hext (fun _ _ h => h) (fun _ _ h => h) hdecInj hcoNew
            (fun n d occ hd hres => by
              rcases hDeclNew n d occ hd hres with hOld | hNew
              · exact .inl ⟨hd, hOld⟩
              · exact .inr hNew)
            hResolveSafe hResolvesFoot hSpellings hKnown
            (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
            ⟨hReservedStep.1, hReservedStep.2.1, hReservedStep.2.2.1, hReservedStep.2.2.2.1⟩ hNatStep (hPropProj hE₁) }
    refine ⟨hE₁, declStreamStep_comp stM hStep,
      forallEnv_comp_local hSuppM (.step .refl hAxOK),
      fun n occ h => hext.resolve_mono n occ (hResMonoM n occ h),
      fun j hj => ?_⟩
    rcases List.mem_append.mp hj with hj0 | hj1
    · obtain ⟨occ, hocc⟩ := hCovM j hj0
      exact ⟨occ, hext.resolve_mono _ _ hocc⟩
    · simp only [List.mem_singleton] at hj1
      subst hj1
      exact ⟨occNew, hBResNew⟩
  | @snocOpaque jobs job T₀ Tₘ prev hndNew occNew val hVal ty₀ hKind htyD htyP
      g₁ K₁ ps₁ hnodup₁ u₁ p₁ B₁ hext hdecInj hcoNew hBResNew hDeclNew hResolveSafe
      hResolvesFootJob hSpellingsJob hReservedJob hNatJob
      hResolvesFoot hSpellings hKnown hReservedStep hNatStep hPropProj ih =>
    have hMemJob : job ∈ jobs ++ [job] := by simp
    have hPrev := ih hE₀ hWA₀
      (fun j hj => hJobsGkm j (List.mem_append_left _ hj))
      (fun j hj => hJobsSound j (List.mem_append_left _ hj))
    rcases hPrev with ⟨hEm, stM, hSuppM, hResMonoM, hCovM⟩
    have hWAm := stM.preserves hWA₀
    let Wjob := staticWorld inp'.t inp'.env job.context job.context.known
    have hWAJob : WorldAgreesC Wjob (gOf job.context) (DeclInputNames Wjob job.decl job.value)
        (LogicalWorld.mk Tₘ.ζ Tₘ.E hEm Tₘ.pre Tₘ.B
          (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
          job.decl.params.val hndNew false false) :=
      worldAgreesC_retarget hWAm
        (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
        job.decl.params.val hndNew false false
        (fun _ _ h => h) (fun _ _ h => h)
        (fun _ _ _ hd _ => hd)
        (fun n occ hres => hWAm.resolveSafe n occ hres)
        hResolvesFootJob hSpellingsJob (hJobsGkm job hMemJob)
        (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
        hReservedJob hNatJob
    have hOpEx : ∃ lv v', (Tₘ.E[.nil] ⊢ ty₀ : .sort lv) ∧ (Tₘ.E[.nil] ⊢ v' : ty₀) := by
      obtain ⟨lv, ty', _, _, _, _, _, hTyUniq, hValPost⟩ := hJobsSound job hMemJob _ hWAJob rfl rfl
      have hTyEq : Tₘ.E[.nil] ⊢ ty' ≡ ty₀ : .sort lv := hTyUniq ty₀ htyD
      obtain ⟨v', _, _, hv', _, _, _⟩ := hValPost val hVal
      exact ⟨lv, v', hTyEq.right, hTyEq.defeqDF hv'⟩
    have hE₁ : EnvWF (Tₘ.E.snoc (.opaque ty₀)) := by
      obtain ⟨lv, v', hTy₀, hv₀⟩ := hOpEx
      exact .snoc hEm (.opaque hv₀ ⟨lv, hTy₀⟩)
    have hKindInfo : (declInfo job.decl).kind = .Opaque := by
      unfold declInfo; rw [hKind]
    let hStep : DeclStreamStep (Tₘ.toCheckedWorld inp' hEm)
        (M1Target.toCheckedWorld ⟨g₁, K₁, _, Tₘ.E.snoc (.opaque ty₀), Tₘ.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩ inp' hE₁) :=
      { stepPre := .step .refl
        preEq := rfl
        preserves := fun hW => by
          obtain ⟨lv, v', hTy₀, hv₀⟩ := hOpEx
          exact const_decl_step_opaque_sound (nNew := job.decl.name) (dNew := declInfo job.decl)
            (hndNew := hndNew) (occNew := occNew) hW hKindInfo htyD htyP hTy₀ hv₀
            (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels) ps₁ hnodup₁ u₁ p₁
            B₁ hext (fun _ _ h => h) (fun _ _ h => h) hdecInj hcoNew
            (fun n d occ hd hres => by
              rcases hDeclNew n d occ hd hres with hOld | hNew
              · exact .inl ⟨hd, hOld⟩
              · exact .inr hNew)
            hResolveSafe hResolvesFoot hSpellings hKnown
            (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
            ⟨hReservedStep.1, hReservedStep.2.1, hReservedStep.2.2.1, hReservedStep.2.2.2.1⟩ hNatStep (hPropProj hE₁) }
    refine ⟨hE₁, declStreamStep_comp stM hStep,
      forallEnv_comp_local hSuppM (.step .refl trivial),
      fun n occ h => hext.resolve_mono n occ (hResMonoM n occ h),
      fun j hj => ?_⟩
    rcases List.mem_append.mp hj with hj0 | hj1
    · obtain ⟨occ, hocc⟩ := hCovM j hj0
      exact ⟨occ, hext.resolve_mono _ _ hocc⟩
    · simp only [List.mem_singleton] at hj1
      subst hj1
      exact ⟨occNew, hBResNew⟩
  | @snocDef jobs job T₀ Tₘ prev hndNew occNew val hints hVal ty₀ v₀ hKind htyD htyP hvD hvP
      g₁ K₁ ps₁ hnodup₁ u₁ p₁ B₁ hext hdecInj hcoNew hBResNew hDeclNew hResolveSafe
      hResolvesFootJob hSpellingsJob hReservedJob hNatJob
      hResolvesFoot hSpellings hKnown hReservedStep hNatStep hPropProj ih =>
    have hMemJob : job ∈ jobs ++ [job] := by simp
    have hPrev := ih hE₀ hWA₀
      (fun j hj => hJobsGkm j (List.mem_append_left _ hj))
      (fun j hj => hJobsSound j (List.mem_append_left _ hj))
    rcases hPrev with ⟨hEm, stM, hSuppM, hResMonoM, hCovM⟩
    have hWAm := stM.preserves hWA₀
    let Wjob := staticWorld inp'.t inp'.env job.context job.context.known
    have hWAJob : WorldAgreesC Wjob (gOf job.context) (DeclInputNames Wjob job.decl job.value)
        (LogicalWorld.mk Tₘ.ζ Tₘ.E hEm Tₘ.pre Tₘ.B
          (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
          job.decl.params.val hndNew false false) :=
      worldAgreesC_retarget hWAm
        (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels)
        job.decl.params.val hndNew false false
        (fun _ _ h => h) (fun _ _ h => h)
        (fun _ _ _ hd _ => hd)
        (fun n occ hres => hWAm.resolveSafe n occ hres)
        hResolvesFootJob hSpellingsJob (hJobsGkm job hMemJob)
        (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
        hReservedJob hNatJob
    have hDefEx : ∃ lv, (Tₘ.E[.nil] ⊢ ty₀ : .sort lv) ∧ (Tₘ.E[.nil] ⊢ v₀ : ty₀) := by
      obtain ⟨lv, ty', _, _, _, _, _, hTyUniq, hValPost⟩ := hJobsSound job hMemJob _ hWAJob rfl rfl
      have hTyEq : Tₘ.E[.nil] ⊢ ty' ≡ ty₀ : .sort lv := hTyUniq ty₀ htyD
      obtain ⟨v', _, _, _, _, _, hValUniq⟩ := hValPost val hVal
      exact ⟨lv, hTyEq.right, hTyEq.defeqDF (hValUniq v₀ hvD).right⟩
    have hE₁ : EnvWF (Tₘ.E.snoc (.def ty₀ v₀)) := by
      obtain ⟨lv, hTy₀, hv₀⟩ := hDefEx
      exact .snoc hEm (.def ⟨lv, hTy₀⟩ hv₀)
    have hKindInfo : (declInfo job.decl).kind = .Definition val hints := by
      unfold declInfo; rw [hKind]
    let hStep : DeclStreamStep (Tₘ.toCheckedWorld inp' hEm)
        (M1Target.toCheckedWorld ⟨g₁, K₁, _, Tₘ.E.snoc (.def ty₀ v₀), Tₘ.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩ inp' hE₁) :=
      { stepPre := .step .refl
        preEq := rfl
        preserves := fun hW => by
          obtain ⟨lv, hTy₀, hv₀⟩ := hDefEx
          exact const_decl_step_def_sound (nNew := job.decl.name) (dNew := declInfo job.decl)
            (hndNew := hndNew) (occNew := occNew) hW hKindInfo htyD htyP hTy₀ hvD hvP hv₀
            (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels) ps₁ hnodup₁ u₁ p₁
            B₁ hext (fun _ _ h => h) (fun _ _ h => h) hdecInj hcoNew
            (fun n d occ hd hres => by
              rcases hDeclNew n d occ hd hres with hOld | hNew
              · exact .inl ⟨hd, hOld⟩
              · exact .inr hNew)
            hResolveSafe hResolvesFoot hSpellings hKnown
            (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
            ⟨hReservedStep.1, hReservedStep.2.1, hReservedStep.2.2.1, hReservedStep.2.2.2.1⟩ hNatStep (hPropProj hE₁) }
    refine ⟨hE₁, declStreamStep_comp stM hStep,
      forallEnv_comp_local hSuppM (.step .refl trivial),
      fun n occ h => hext.resolve_mono n occ (hResMonoM n occ h),
      fun j hj => ?_⟩
    rcases List.mem_append.mp hj with hj0 | hj1
    · obtain ⟨occ, hocc⟩ := hCovM j hj0
      exact ⟨occ, hext.resolve_mono _ _ hocc⟩
    · simp only [List.mem_singleton] at hj1
      subst hj1
      exact ⟨occNew, hBResNew⟩

end Layered.Check
