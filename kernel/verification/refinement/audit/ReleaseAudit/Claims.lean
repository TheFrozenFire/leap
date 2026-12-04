import Layered.Check.EntryPointsSoundness
import Layered.Check.Transaction
import Layered.Check.QueryRead
import Layered.Check.Query
import Layered.Check.M4Artifacts
import Layered.Check.NdjsonEntry
import Layered.Check.FootprintConsistent
import Layered.Check.ParseSoundness
import Layered.Check.FootprintRustBridge
import Layered.Check.NdjsonReadAndCheck
import LeapRefinement
import KernelModel
import ReleaseAudit.Check

/-! Exact contracts of the named refinement results used in the release description. -/

-- Preserve the published binder names in these contracts and in the premise report.
set_option linter.unusedVariables false

namespace Layered.Check

section

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes)
open Metalean.Checker.Value (GenericProjOK HeadSpec quotHeadSpec KQuotKind)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check Layered.Builtins

#audit_export m1_entry_stream_sound :
    ∀ {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ inp₁ : parse.Input} {K₀ : U32 → Prop} {T₁ : M1Target}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (tr : M1EntryTrace (inp₀, M1Target.init K₀) (inp₁, T₁)),
    ∃ hE₁ : EnvWF T₁.E,
      M1InputCoupled inp₁ T₁ ∧
      WorldAgreesC (staticWorld inp₁.t inp₁.env inp₁.context inp₁.context.known)
        T₁.g T₁.K (T₁.toLogicalWorld inp₁ hE₁) ∧
      Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) T₁.pre

#audit_export m1_entry_stream_classical_model_exists :
    ∀ {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ inp₁ : parse.Input} {K₀ : U32 → Prop} {T₁ : M1Target}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (tr : M1EntryTrace (inp₀, M1Target.init K₀) (inp₁, T₁)),
    ∃ hE₁ : EnvWF T₁.E,
      M1InputCoupled inp₁ T₁ ∧
      WorldAgreesC (staticWorld inp₁.t inp₁.env inp₁.context inp₁.context.known)
        T₁.g T₁.K (T₁.toLogicalWorld inp₁ hE₁) ∧
      Nonempty (Σ m : Env.Model.{0} T₁.E,
        Metalean.ModeledPrefix (@Entry.SetSupported) (@Extend.setSupported) punitModel T₁.pre m)

#audit_export m1_entry_stream_consistent :
    ∀ {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ inp₁ : parse.Input} {K₀ : U32 → Prop} {T₁ : M1Target}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (tr : M1EntryTrace (inp₀, M1Target.init K₀) (inp₁, T₁)),
    ∃ hE₁ : EnvWF T₁.E,
      M1InputCoupled inp₁ T₁ ∧
      WorldAgreesC (staticWorld inp₁.t inp₁.env inp₁.context inp₁.context.known)
        T₁.g T₁.K (T₁.toLogicalWorld inp₁ hE₁) ∧
      T₁.E.Con ∧ ¬ ∃ e : Expr T₁.ζ 0 0, T₁.E[.nil] ⊢ e : Expr.falseTy

end

section

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

#audit_export nested_transaction_trace :
    ∀ (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {i0 i1 i2 i3 i4 i5 i6 i7 : parse.Input} {cp cq : parse.transaction.Checkpoint} {kn0 kn : nbe.Known}
    (hnew : parse.Input.new threads = Result.ok i0) (hkn0 : nbe.Known.new i0.env i0.context = Result.ok kn0)
    (hc1 : parse.transaction.Input.checkpoint i0 = Result.ok (.Ok cp, i1)) (hb1 : BuilderRun i1 i2)
    (hc2 : parse.transaction.Input.checkpoint i2 = Result.ok (.Ok cq, i3)) (hb2 : BuilderRun i3 i4)
    (hcm : parse.transaction.Input.commit_checkpoint i4 cq = Result.ok (.Ok (), i5)) (hb3 : BuilderRun i5 i6)
    (hrb : parse.transaction.Input.rollback i6 cp = Result.ok (.Ok (), i7))
    (hkn : nbe.Known.new i1.env synthetic.Context.LIVE = Result.ok kn),
    staticWorld i7.t i7.env synthetic.Context.LIVE kn = staticWorld i1.t i1.env synthetic.Context.LIVE kn ∧
      nbe.Known.new i7.env synthetic.Context.LIVE = Result.ok kn ∧
      EnvOK i7.t i7.env synthetic.Context.LIVE (fun _ => none) ∧ NameTablesOK i7.env ∧
      StoreOK i7.t.u.levels i7.t.scope ∧ LevelArenaWF i7.t.u.levels ∧ InstOK i7.t ∧
      EnvJournaled i7.env List.nil ∧ i7.transaction = none ∧ i7.transaction_failed = false ∧
      i7.pending.val = [] ∧ i7.pending_batch = none ∧ i7.jobs.val = []

end

section

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms
open Metalean Metalean.Checker.Value Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Leap.Refinement.Levels

#audit_export whnf_under_sound :
    ∀ (hF : NativeAuthorizedFrame) {g : GenContextC} {rows : U32 → Option env.Decl}
    {kn : nbe.Known} {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32} {n : Usize}
    (hn : 0 < n.val) (h : parse.query.Input.whnf_under inp params e n = Result.ok (.Ok w, inp')),
    ∃ (inp1 : parse.Input) (s : nbe.Store) (ck ck1 ck2 ck' : check.Checker) (ls bs : alloc.vec.Vec U32) (r w0 : U32),
      parse.Input.flush inp = Result.ok (.Ok (), inp1) ∧
      nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s ∧
      check.Checker.new inp1.t inp1.env synthetic.Context.LIVE s params = Result.ok ck ∧
      OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (e :: List.nil) 0#usize ck1 ls bs ∧
      bs.val = [r] ∧ check.Checker.reduce ck1 r = Result.ok (.Ok w0, ck2) ∧
      check.Checker.bind ck2 (alloc.vec.Vec.deref ls) w0 true = Result.ok (w, ck') ∧
      inp' = { inp1 with t := ck'.en.t } ∧
      (StoreOK inp1.t.u.levels inp1.t.scope → LevelArenaWF inp1.t.u.levels → InstOK inp1.t →
        EnvOK inp1.t inp1.env synthetic.Context.LIVE rows →
        nbe.Known.new inp1.env synthetic.Context.LIVE = Result.ok kn →
        (∀ m, (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn).authorized m →
          NatReservedOK (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn)) →
        e.val < arenaLen inp1.t.scope.nodes →
        ck'.en.env = inp1.env ∧ ck'.en.context = synthetic.Context.LIVE ∧ ck'.en.known = kn ∧
        ArenaExtends inp1.t.scope.nodes ck'.en.t.scope.nodes ∧ ArenaExtends inp1.t.u.levels ck'.en.t.u.levels ∧
        inp'.t = ck'.en.t ∧ StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
        ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
          WorldAgreesC (engineWorld ck'.en) g (fun c => (CTermNames (engineWorld ck'.en).node r c ∨
            CCtxNames (engineWorld ck'.en).node Δfin c) ∨
            ∃ z ∈ ck'.en.locals.val, CTermNames (engineWorld ck'.en).node z.1 c) L →
          L.ps = params.val → L.unsafe_ = false →
          ∀ (bs₁ : List (U32 ⊕ (U32 × U32))) (body₁ : U32),
            peelWrittenBinders L.nodes n.val e = some (bs₁, body₁) →
          ∀ (m : Nat) (Ξ : LocalTele L.ζ L.ps.length n.val m), PeelTeleReads L bs₁ Ξ → LocalTeleWF L.E Ξ →
          ∀ (e₁ : Expr L.ζ L.ps.length n.val) (T : Expr L.ζ L.ps.length m),
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) body₁ e₁ →
            ExprProjTeleOK L.E L.B L.nodes body₁ e₁ → (L.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst : T) →
            ∃ (lamDoms : List U32) (resBody : U32) (w' : Expr L.ζ L.ps.length n.val),
              peelWrittenLams L.nodes n.val w = some (lamDoms, resBody) ∧
              (∀ A : CapturedArenas, A.nodes = L.nodes → A.levels = L.srcLevels →
                ReturnedDomainsMatch L.E L.B A L.ps L.hnodup Ξ lamDoms) ∧
              TypedRead L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) resBody w' T ∧
              ExprProjTeleOK L.E L.B L.nodes resBody w' ∧
              (L.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst ≡ w'.subst Ξ.letSubst : T))

#audit_export infer_under_sound :
    ∀ (hF : NativeAuthorizedFrame) {g : GenContextC} {rows : U32 → Option env.Decl}
    {kn : nbe.Known} {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32} {n : Usize}
    (hn : 0 < n.val) (h : parse.query.Input.infer_under inp params e n = Result.ok (.Ok w, inp')),
    ∃ (inp1 : parse.Input) (s : nbe.Store) (ck ck1 ck2 ck' : check.Checker) (ls bs : alloc.vec.Vec U32) (r w0 : U32),
      parse.Input.flush inp = Result.ok (.Ok (), inp1) ∧
      nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s ∧
      check.Checker.new inp1.t inp1.env synthetic.Context.LIVE s params = Result.ok ck ∧
      OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (e :: List.nil) 0#usize ck1 ls bs ∧
      bs.val = [r] ∧ check.Checker.infer ck1 r true = Result.ok (.Ok w0, ck2) ∧
      check.Checker.bind ck2 (alloc.vec.Vec.deref ls) w0 false = Result.ok (w, ck') ∧
      inp' = { inp1 with t := ck'.en.t } ∧
      (StoreOK inp1.t.u.levels inp1.t.scope → LevelArenaWF inp1.t.u.levels → InstOK inp1.t →
        EnvOK inp1.t inp1.env synthetic.Context.LIVE rows →
        nbe.Known.new inp1.env synthetic.Context.LIVE = Result.ok kn →
        (∀ m, (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn).authorized m →
          NatReservedOK (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn)) →
        e.val < arenaLen inp1.t.scope.nodes →
        ck'.en.env = inp1.env ∧ ck'.en.context = synthetic.Context.LIVE ∧ ck'.en.known = kn ∧
        ArenaExtends inp1.t.scope.nodes ck'.en.t.scope.nodes ∧ ArenaExtends inp1.t.u.levels ck'.en.t.u.levels ∧
        inp'.t = ck'.en.t ∧ StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
        ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
          WorldAgreesC (engineWorld ck'.en) g (fun c => (CTermNames (engineWorld ck'.en).node r c ∨
            CCtxNames (engineWorld ck'.en).node Δfin c) ∨
            ∃ z ∈ ck'.en.locals.val, CTermNames (engineWorld ck'.en).node z.1 c) L →
          L.ps = params.val → L.unsafe_ = false →
          ∀ {pre' : punitEnv.as ⟶ L.E.as} (B' : BindingTable L.E pre') (A : CapturedArenas),
            A.nodes = L.nodes → SafeScopedExpr B' A L.ps 0 e →
          ∀ (bs₁ : List (U32 ⊕ (U32 × U32))) (body₁ : U32),
            peelWrittenBinders L.nodes n.val e = some (bs₁, body₁) →
          ∀ (m : Nat) (Ξ : LocalTele L.ζ L.ps.length n.val m), PeelTeleReads L bs₁ Ξ → LocalTeleWF L.E Ξ →
            ∃ (piDoms : List U32) (resBody : U32) (e₀ T : Expr L.ζ L.ps.length n.val) (uT : Level L.ps.length),
              peelWrittenPis L.nodes n.val w = some (piDoms, resBody) ∧
              (∀ A' : CapturedArenas, A'.nodes = L.nodes → A'.levels = L.srcLevels →
                ReturnedDomainsMatch L.E L.B A' L.ps L.hnodup Ξ piDoms) ∧
              TypedRead L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) resBody T (.sort uT) ∧
              ExprProjTeleOK L.E L.B L.nodes resBody T ∧
              TypedRead L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) body₁ e₀
                (T.subst Ξ.letSubst) ∧
              ExprProjTeleOK L.E L.B L.nodes body₁ e₀ ∧
              (L.E[Ξ.toCtx] ⊢ T.subst Ξ.letSubst : .sort uT) ∧
              (L.E[Ξ.toCtx] ⊢ e₀.subst Ξ.letSubst : T.subst Ξ.letSubst))

end

section

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms
open Metalean Metalean.Checker.Value Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Leap.Refinement.Levels

#audit_export is_def_eq_under_sound :
    ∀ (hF : NativeAuthorizedFrame) {g : GenContextC} {rows : U32 → Option env.Decl}
    {kn : nbe.Known} {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {a b : U32} {n : Usize}
    (h : parse.query.Input.is_def_eq_under inp params a b n = Result.ok (.Ok true, inp')),
    ∃ (inp1 : parse.Input) (s : nbe.Store) (ck ck1 ck' : check.Checker) (ls bs : alloc.vec.Vec U32) (ra rb : U32),
      parse.Input.flush inp = Result.ok (.Ok (), inp1) ∧
      nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s ∧
      check.Checker.new inp1.t inp1.env synthetic.Context.LIVE s params = Result.ok ck ∧
      OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (a :: b :: List.nil) 0#usize ck1 ls bs ∧
      bs.val = [ra, rb] ∧ check.Checker.defeq ck1 ra rb = Result.ok (.Ok true, ck') ∧
      inp' = { inp1 with t := ck'.en.t } ∧
      (StoreOK inp1.t.u.levels inp1.t.scope → LevelArenaWF inp1.t.u.levels → InstOK inp1.t →
        EnvOK inp1.t inp1.env synthetic.Context.LIVE rows →
        nbe.Known.new inp1.env synthetic.Context.LIVE = Result.ok kn →
        (∀ m, (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn).authorized m →
          NatReservedOK (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn)) →
        a.val < arenaLen inp1.t.scope.nodes → b.val < arenaLen inp1.t.scope.nodes →
        ck1.en.env = inp1.env ∧ ck1.en.context = synthetic.Context.LIVE ∧ ck1.en.known = kn ∧
        ArenaExtends inp1.t.scope.nodes ck1.en.t.scope.nodes ∧ ArenaExtends inp1.t.u.levels ck1.en.t.u.levels ∧
        inp'.t = ck1.en.t ∧ StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
        ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
          WorldAgreesC (engineWorld ck1.en) g (fun c => OpenPairNames (engineWorld ck1.en) Δfin ra rb c ∨
            ∃ z ∈ ck1.en.locals.val, CTermNames (engineWorld ck1.en).node z.1 c) L →
          ∀ (bs₁ : List (U32 ⊕ (U32 × U32))) (body₁ : U32),
            peelWrittenBinders L.nodes n.val a = some (bs₁, body₁) →
          ∀ (m : Nat) (Ξ : LocalTele L.ζ L.ps.length n.val m), PeelTeleReads L bs₁ Ξ → LocalTeleWF L.E Ξ →
          ∀ (bs₂ : List (U32 ⊕ (U32 × U32))) (body₂ : U32),
            peelWrittenBinders L.nodes n.val b = some (bs₂, body₂) →
          ∀ (e₁ e₂ : Expr L.ζ L.ps.length n.val) (T : Expr L.ζ L.ps.length m),
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) body₁ e₁ →
            ExprProjTeleOK L.E L.B L.nodes body₁ e₁ →
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) body₂ e₂ →
            ExprProjTeleOK L.E L.B L.nodes body₂ e₂ →
            (L.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst : T) → (L.E[Ξ.toCtx] ⊢ e₂.subst Ξ.letSubst : T) →
            L.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst ≡ e₂.subst Ξ.letSubst : T)

end

section

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check Layered.Builtins

#audit_export m4_nonempty_in_view_declare_flush_commit_chain :
    ∀ (hPool : ∀ {α F : Type} (inst : core.ops.function.FnOnce F Unit (α × Bool))
      (f : F) (h : parse.checkers.Handle α) (res : α),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {H : Type} (inst : parse.artifact.SectionHasher H)
    {inp0 inp1 inp2 inp3 inp4 : parse.Input}
    {module : parse.artifact.Module} {cp : parse.artifact.ModuleCheckpoint}
    {decl : declaration.Declaration} {prov : parse.artifact.manifest.Provenance}
    {hasher : H} {sec : parse.artifact.Section}
    {T : M4Target} {T₁_base : M1Target} {hE₀ : EnvWF T.base.E}
    {gOf : synthetic.Context → GenContextC}
    {snaps : List env.Environment} {vsnaps : List parse.views.ModuleViews}
    (hj0 : inp0.jobs.val = []) (hp0 : inp0.pending.val = []) (hpb0 : inp0.pending_batch = none)
    (hC0 : M4InputCoupled inp0 T)
    (hJ0 : EnvJournaled inp0.env snaps)
    (hVJ0 : ViewsJournaled inp0.views vsnaps)
    (hBegin : parse.artifact.Input.begin_module_artifact inp0 module = Result.ok (.Ok cp, inp1))
    (hSafeDecl :
      (∃ sig, decl = .Axiom sig false) ∨
      (∃ sig val hints, decl = .Definition sig val hints .Safe) ∨
      (∃ sig val, decl = .Theorem sig val) ∨
      (∃ sig val, decl = .Opaque sig val false))
    (hFreshId1 : ∀ nm, (∀ d0, env.Environment.get inp1.env nm ≠ Result.ok (.Ok d0)) →
      parse.views.Input.declaration_identity inp1 nm = Result.ok none)
    (hDecl : declaration.Input.declare inp1 decl = Result.ok (.Ok (), inp2))
    (hNoPb2 : inp2.pending_batch = none) (hNoReset2 : inp2.context_reset = false)
    (hWA2 : WorldAgreesC (staticWorld inp2.t inp2.env inp2.context inp2.context.known) T.base.g T.base.K
      (T.toLogicalWorld inp2 hE₀))
    (hJobsKindOrName : ∀ job ∈ inp2.jobs.val,
      (∃ v h, job.decl.kind = .Definition v h) ∨ job.decl.kind = .Opaque ∨
      (job.decl.kind = .Axiom ∧ ∀ s, arenaCell inp2.env.names job.decl.name.val = some s →
        s ≠ toStr "propext" ∧ s ≠ toStr "Classical.choice" ∧
        s ≠ toStr "Quot.sound" ∧ s ≠ toStr "Lean.trustCompiler"))
    (hJobsWorld : ∀ job ∈ inp2.jobs.val,
      (∀ n, (staticWorld inp2.t inp2.env job.context job.context.known).authorized n →
        (∀ z, (staticWorld inp2.t inp2.env job.context job.context.known).known.nat_zero = some z →
          (staticWorld inp2.t inp2.env job.context job.context.known).ReservedSafe
            (staticWorld inp2.t inp2.env job.context job.context.known).known.nat_zero z) ∧
        (∀ s, (staticWorld inp2.t inp2.env job.context job.context.known).known.nat_succ = some s →
          (staticWorld inp2.t inp2.env job.context job.context.known).ReservedSafe
            (staticWorld inp2.t inp2.env job.context job.context.known).known.nat_succ s)) ∧
      GenKnownMatch (staticWorld inp2.t inp2.env job.context job.context.known) (gOf job.context))
    (hAdmit : FlushBatchAdmit inp3 gOf inp2.jobs.val T.base T₁_base)
    (hFlush : parse.Input.flush inp2 = Result.ok (.Ok (), inp3))
    (hCommit : parse.artifact.Input.commit_hashed_artifact inst inp3 cp module prov hasher =
      Result.ok (.Ok sec, inp4)),
    let T₁ : M4Target := ⟨T₁_base, T.isRoot⟩
    ∃ (hE₁ : EnvWF T₁.base.E) (imports : parse.artifact.ResolvedImports)
      (rows : parse.artifact.arena.Rows) (addresses : alloc.vec.Vec ((Array U8 32#usize) × U32))
      (nameArc : alloc.sync.Arc Str),
      inp1.views.current.isSome = true ∧
      inp2.views.current = inp1.views.current ∧
      inp3.views.current = inp1.views.current ∧
      M4InputCoupled inp4 T₁ ∧
      WorldAgreesC (staticWorld inp4.t inp4.env inp4.context inp4.context.known) T₁.base.g T₁.base.K
        (T₁.toLogicalWorld inp4 hE₁) ∧
      inp4.views.current = none ∧
      inp4.views.partial_definitions.val = [] ∧
      inp4.transaction = inp0.transaction ∧
      inp4.transaction_failed = false ∧
      EnvJournaled inp4.env snaps ∧
      ViewsJournaled inp4.views vsnaps ∧
      let installed : parse.artifact.Installed := {
        «name» := nameArc, hash := sec.hash, toolchain := module.toolchain,
        provenance := prov, direct := imports.direct,
        rows := parse.artifact.InstalledRows.Owned rows addresses }
      mapGetInstalled inp4.views.artifacts module.index = Result.ok (some installed)

#audit_export m4_nonempty_flush_err_poisoned_and_rollback_recovery :
    ∀ (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw) (hMapErrExt : MapErrTermsExtendsLaw)
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    {inp0 inp1 inp2 inp3 inp4 : parse.Input}
    {cp : parse.transaction.Checkpoint} {decl : declaration.Declaration}
    {e : error_ast.Error error.Diagnostic}
    {T : M4Target} {hE₀ : EnvWF T.base.E}
    {snaps : List env.Environment} {vsnaps : List parse.views.ModuleViews}
    (hj0 : inp0.jobs.val = []) (hp0 : inp0.pending.val = []) (hpb0 : inp0.pending_batch = none)
    (hcc0 : inp0.env.checking_cache = none) (hcr0 : inp0.context_reset = false)
    (hCur0 : inp0.views.current = none)
    (hSync0 : ContextSynced inp0)
    (hC0 : M4InputCoupled inp0 T)
    (hWA0 : WorldAgreesC (staticWorld inp0.t inp0.env inp0.context inp0.context.known) T.base.g T.base.K
      (T.toLogicalWorld inp0 hE₀))
    (hJ0 : EnvJournaled inp0.env snaps)
    (hVJ0 : ViewsJournaled inp0.views vsnaps)
    (hCp : parse.transaction.Input.checkpoint inp0 = Result.ok (.Ok cp, inp1))
    (hSafeDecl :
      (∃ sig, decl = .Axiom sig false) ∨
      (∃ sig val hints, decl = .Definition sig val hints .Safe) ∨
      (∃ sig val, decl = .Theorem sig val) ∨
      (∃ sig val, decl = .Opaque sig val false))
    (hDecl : declaration.Input.declare inp1 decl = Result.ok (.Ok (), inp2))
    (hRetained2 : ∀ n occ, T.base.B.resolve n = some occ →
      ∃ d, env.Environment.get inp2.env n = Result.ok (.Ok d) ∧ d.unsafe_ = false ∧ d.«partial» = false)
    (hFlushErr : parse.Input.flush inp2 = Result.ok (.Err e, inp3))
    (hRb : parse.transaction.Input.rollback inp3 cp = Result.ok (.Ok (), inp4)),
    inp3.transaction_failed = true ∧
    M4InputCoupled inp3 T ∧
    M4InputCoupled inp4 T ∧
    inp4.transaction_failed = false ∧
    inp4.transaction = inp0.transaction ∧
    inp4.pending.val = [] ∧ inp4.pending_batch = none ∧ inp4.jobs.val = [] ∧
    inp4.views.current = none ∧ inp4.views.partial_definitions.val = [] ∧
    EnvJournaled inp4.env snaps ∧ EnvAgrees inp4.env inp0.env ∧
    ViewsJournaled inp4.views vsnaps ∧ ViewsAgrees inp4.views inp0.views ∧
    (∃ ctx4, EffectiveCtx inp4 ctx4 ∧
      WorldAgreesC (staticWorld inp4.t inp4.env ctx4 ctx4.known) T.base.g T.base.K
        (T.toLogicalWorld inp4 hE₀))

#audit_export commit_hashed_artifact_writer_slice_sound :
    ∀ (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hArc : ArcGetMutLaw)
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {H : Type} (inst : parse.artifact.SectionHasher H)
    {inp inp' : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {module : parse.artifact.Module} {prov : parse.artifact.manifest.Provenance} {hasher : H}
    {sec : parse.artifact.Section}
    (hCommit : parse.artifact.Input.commit_hashed_artifact inst inp cp module prov hasher =
      Result.ok (.Ok sec, inp'))
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ : parse.Input} {S₁ : RustRawState}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (tr : RustRawTrace (RustRawState.ofNew inp₀) S₁)
    (Keep : Occurrence → Bool)
    (hClosed : PreErasureClosed
      (rustRawTrace_to_rawOpTrace hPool hCatch (fun x o back hg => hArc x o back hg) hMapErrOk
        (input_new_rustRawStateInv hnew) tr).1 Keep)
    (hSupp' :
      let rawTr := (rustRawTrace_to_rawOpTrace hPool hCatch (fun x o back hg => hArc x o back hg) hMapErrOk
        (input_new_rustRawStateInv hnew) tr).1
      let R := footprint_structural_restriction rawTr Keep (input_new_restrictedSeed hnew Keep) hClosed
      PreModeledOn R.pre')
    (hTie : ∀ v self1,
      parse.artifact.Input.commit_artifact_checkpoint
        { inp with views := { inp.views with installed_blocks := v } } cp.module = Result.ok (.Ok (), self1) →
      ∀ n d, env.Environment.get self1.env n = Result.ok (.Ok d) →
        env.Environment.get S₁.inp.env n = Result.ok (.Ok d)),
    let rawTr := (rustRawTrace_to_rawOpTrace hPool hCatch (fun x o back hg => hArc x o back hg) hMapErrOk
      (input_new_rustRawStateInv hnew) tr).1
    let R := footprint_structural_restriction rawTr Keep (input_new_restrictedSeed hnew Keep) hClosed
    inst.hash hasher (alloc.vec.Vec.deref sec.bytes) = Result.ok sec.hash ∧
    (∃ (_m' : Env.Model.{0} R.E'),
      R.E'.Con ∧ ¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.falseTy) ∧
    ∃ (imports : parse.artifact.ResolvedImports)
      (blocks : alloc.vec.Vec (alloc.vec.Vec U32)) (self1 : parse.Input)
      (rows : parse.artifact.arena.Rows) (addresses : alloc.vec.Vec ((Array U8 32#usize) × U32))
      (nameArc : alloc.sync.Arc Str),
      rows.declarations.val = (blocks.val.map (·.val)).flatten ∧
      addresses.val.length = rows.declarations.val.length ∧
      let installed : parse.artifact.Installed := {
        «name» := nameArc, hash := sec.hash, toolchain := module.toolchain,
        provenance := prov, direct := imports.direct,
        rows := parse.artifact.InstalledRows.Owned rows addresses }
      mapGetInstalled inp'.views.artifacts module.index = Result.ok (some installed) ∧
      EnvSub R.E' R.E R.ι ∧
      EnvMap R.E' R.E R.ι.toHeadRen ∧
      ∀ th ∈ rows.declarations.val,
        ∃ d : env.Decl,
          env.Environment.get self1.env th = Result.ok (.Ok d) ∧
          S₁.toRawState.W.decl th = some (declInfo d) ∧
          (d.unsafe_ = false → d.«partial» = false → ∀ occ, S₁.resOcc th = some occ → Keep occ = true →
            ∃ (rc' : RoleCoord (ζ := R.ζ')) (rc : RoleCoord (ζ := R.ζ))
              (hnd : (declInfo d).params.Nodup) (u : Level (declInfo d).params.length)
              (T' e_th' : Expr R.ζ' (declInfo d).params.length 0),
              R.B'.resolve th = some occ ∧
              R.B'.coord occ = some rc' ∧ R.B.coord occ = some rc ∧
              roleCoordMapHead R.ι.toHeadRen rc' = rc ∧
              ExprDenotes R.E' .all R.B' S₁.toRawState.nodes S₁.toRawState.srcLevels
                (declInfo d).params hnd .nil (fun _ => none) (declInfo d).ty T' ∧
              (R.E'[.nil] ⊢ T' : .sort u) ∧
              denoteCoord R.E' R.B' rc' (List.ofFn Level.param) = some e_th' ∧
              (R.E'[.nil] ⊢ e_th' : T'))

#audit_export import_hashed_artifact_coupled :
    ∀ (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {H : Type} (inst : parse.artifact.SectionHasher H)
    {inp inp' : parse.Input} {module : parse.artifact.Module}
    {bytes : Slice U8} {expected_hash : Array U8 32#usize} {hasher : H}
    {T : M4Target}
    {r : core.result.Result parse.artifact.manifest.Provenance (error_ast.Error error.Diagnostic)}
    (hj : inp.jobs.val = []) (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (hC : M4InputCoupled inp T)
    (h : parse.artifact.Input.import_hashed_artifact inst inp module bytes expected_hash hasher =
      Result.ok (r, inp')),
    (∀ actual_hash, inst.hash hasher bytes = Result.ok actual_hash →
      actual_hash ≠ expected_hash → (∃ e, r = .Err e) ∧ inp' = inp ∧ M4InputCoupled inp' T) ∧
    (∀ prov, r = .Ok prov →
      ∃ actual_hash imports reader1 cp self1 self2 rows addresses nameArc,
        inst.hash hasher bytes = Result.ok actual_hash ∧
        actual_hash = expected_hash ∧
        parse.artifact.Input.open_module_artifact inp module imports = Result.ok (.Ok cp, self1) ∧
        M4InputCoupled self1 T ∧
        parse.artifact.replay self1 reader1 module prov = Result.ok (.Ok (rows, addresses), self2) ∧
        (∃ refs rdr1 imported rows0 i1 rdr2 rws1 i2 rdr3 rws2 dir i3 rdr4 needs literals rdr5,
          parse.artifact.manifest.read_references reader1 self1 module = Result.ok (.Ok refs, rdr1) ∧
          imported.val = refs.val.map (·.rows) ∧
          parse.artifact.decls.read_blocks i3 rdr4 (alloc.vec.Vec.deref imported) rows dir
            (alloc.vec.Vec.deref needs) = Result.ok (.Ok (), self2, rdr5) ∧
          rdr5.remaining.val = [] ∧
          addresses = dir.addresses ∧
          (literals.string = true →
            ∃ s7, lift (Array.to_slice term.STRING_LITERAL_NAMES) = Result.ok s7 ∧
              parse.Input.literal_dependencies self2 s7 = Result.ok (.Ok ())) ∧
          (literals.string = false → literals.nat = true →
            ∃ s7, lift (Array.to_slice term.NAT_LITERAL_NAMES) = Result.ok s7 ∧
              parse.Input.literal_dependencies self2 s7 = Result.ok (.Ok ())) ∧
          parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default = Result.ok rows0 ∧
          parse.artifact.arena.read_tables self1 rdr1 (alloc.vec.Vec.deref imported) rows0 =
            Result.ok (.Ok (), i1, rdr2, rws1) ∧
          parse.artifact.decls.read_directory i1 rdr2 (alloc.vec.Vec.deref imported) rws1 prov =
            Result.ok (.Ok dir, i2, rdr3, rws2) ∧
          parse.artifact.arena.read_terms i2 rdr3 (alloc.vec.Vec.deref imported) rws2
            (alloc.vec.Vec.deref dir.blocks) (alloc.vec.Vec.deref dir.arities) =
            Result.ok (.Ok (needs, literals), i3, rdr4, rows)) ∧
        let installed : parse.artifact.Installed :=
          { «name» := nameArc, hash := expected_hash, toolchain := module.toolchain,
            provenance := prov, direct := imports.direct,
            rows := parse.artifact.InstalledRows.Owned rows addresses }
        mapGetInstalled inp'.views.artifacts module.index = Result.ok (some installed) ∧
        inp'.transaction = cp.publication.parent ∧
        inp'.transaction_failed = false ∧
        inp'.views.current = none ∧
        (∀ {ζ_dep ζ_src : Sigs} {E_dep : Env ζ_dep} {ρ : HeadRen ζ_dep T.base.ζ},
          EnvWF T.base.E → EnvMap E_dep T.base.E ρ → ∀ (hInj : ρ.Injective)
          (δ : DeltaEntries ζ_dep ζ_src), DeltaWF E_dep δ →
          ∀ {pre_src : Metalean.Checker.Value.punitEnv.as ⟶ (δ.apply E_dep).as}
          (B_src : BindingTable (δ.apply E_dep) pre_src)
          (φ : U32 → U32) (FreshOcc : Occurrence → Prop)
          (hFreshDisj : ∀ occ, FreshOcc occ → T.base.B.coord occ = none)
          (hFreshHead : ∀ occ rc, FreshOcc occ → B_src.coord occ = some rc →
            ∀ rc_r : RoleCoord (ζ := T.base.ζ),
              roleCoordMapHead (δ.transport ρ).2.2 rc ≠
                rc_r.map ((δ.transport ρ).2.1.prefixEnv T.base.E).sigs),
          ArtifactReplayCodecPremise T δ B_src φ FreshOcc self1 self2 →
          let T_after := replayTarget T δ B_src φ hInj FreshOcc hFreshDisj hFreshHead
          let pre_out := (δ.transport ρ).2.1.prefixEnv T.base.E
          let ρ' := (δ.transport ρ).2.2
          EnvWF T_after.base.E ∧
          EnvMap (δ.apply E_dep) T_after.base.E ρ' ∧
          ρ'.Injective ∧
          BindingTableExtends T.base.B T_after.base.B pre_out ∧
          (∀ K_recv K_src,
            MapsToHeadRen K_recv pre_out.sigs.toHeadRen (replayRuleSet (E_recv := T.base.E) δ K_recv K_src) ∧
            MapsToHeadRen K_src ρ' (replayRuleSet (E_recv := T.base.E) δ K_recv K_src)) ∧
          M4InputCoupled self2 T_after ∧
          M4InputCoupled inp' T_after ∧
          (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) ∧
          (∀ vsnaps, ViewsJournaled inp.views vsnaps → ViewsJournaled inp'.views vsnaps)))

end

section

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms
open Metalean Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

#audit_export entry_stream_sound :
    ∀ (hbv : BuiltinsValidateFrame) (hArc : ArcGetMutLaw)
    {streamLines : ∀ {T0 : Type}, alloc.io.read.Read T0 → T0 → List (Slice U8)} (hLaw : IngestLinesLaw streamLines)
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ inp₁ : parse.Input} {K₀ : U32 → Prop} {T₁ : M1Target}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (tr : EntryTrace streamLines (inp₀, M1Target.init K₀) (inp₁, T₁)),
    ∃ hE₁ : EnvWF T₁.E,
      M1InputCoupled inp₁ T₁ ∧
      WorldAgreesC (staticWorld inp₁.t inp₁.env inp₁.context inp₁.context.known)
        T₁.g T₁.K (T₁.toLogicalWorld inp₁ hE₁) ∧
      Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) T₁.pre ∧ EntryPhys inp₁

#audit_export entry_stream_classical_model_exists :
    ∀ (hbv : BuiltinsValidateFrame) (hArc : ArcGetMutLaw)
    {streamLines : ∀ {T0 : Type}, alloc.io.read.Read T0 → T0 → List (Slice U8)} (hLaw : IngestLinesLaw streamLines)
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ inp₁ : parse.Input} {K₀ : U32 → Prop} {T₁ : M1Target}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (tr : EntryTrace streamLines (inp₀, M1Target.init K₀) (inp₁, T₁)),
    ∃ hE₁ : EnvWF T₁.E,
      M1InputCoupled inp₁ T₁ ∧
      WorldAgreesC (staticWorld inp₁.t inp₁.env inp₁.context inp₁.context.known)
        T₁.g T₁.K (T₁.toLogicalWorld inp₁ hE₁) ∧
      Nonempty (Σ m : Env.Model.{0} T₁.E,
        Metalean.ModeledPrefix (@Entry.SetSupported) (@Extend.setSupported) punitModel T₁.pre m)

#audit_export entry_stream_consistent :
    ∀ (hbv : BuiltinsValidateFrame) (hArc : ArcGetMutLaw)
    {streamLines : ∀ {T0 : Type}, alloc.io.read.Read T0 → T0 → List (Slice U8)} (hLaw : IngestLinesLaw streamLines)
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ inp₁ : parse.Input} {K₀ : U32 → Prop} {T₁ : M1Target}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (tr : EntryTrace streamLines (inp₀, M1Target.init K₀) (inp₁, T₁)),
    ∃ hE₁ : EnvWF T₁.E,
      M1InputCoupled inp₁ T₁ ∧
      WorldAgreesC (staticWorld inp₁.t inp₁.env inp₁.context inp₁.context.known)
        T₁.g T₁.K (T₁.toLogicalWorld inp₁ hE₁) ∧
      T₁.E.Con ∧ ¬ ∃ e : Expr T₁.ζ 0 0, T₁.E[.nil] ⊢ e : Expr.falseTy

end

section

open CategoryTheory
open Aeneas Aeneas.Std Kernel
open Metalean Metalean.Checker.Value
open Leap.EndStatement hiding World
open Layered.Nbe

#audit_export footprint_relative_soundness_and_consistency :
    ∀ {S₀ S₁ : RawState} {seed : SeedData S₀}
    (tr : RawOpTrace S₀ S₁)
    (Keep : Occurrence → Bool)
    (seed' : RestrictedSeed seed Keep)
    (hClosed : PreErasureClosed tr Keep)
    (m₀ : Env.Model.{0} seed'.E₀')
    (hSupp : PreModeledOn (footprint_structural_restriction tr Keep seed' hClosed).pre'),
    let R := footprint_structural_restriction tr Keep seed' hClosed
    ∃ m' : Env.Model.{0} R.E',
      R.E'.Con ∧
      (¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.falseTy) ∧
      (∀ ηF : Head R.ζ' (.inductive False.sig),
        ¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.false ηF) ∧
      (∀ {ℓ : Nat} {e' T' : Expr R.ζ' ℓ 0}, R.E'[.nil] ⊢ e' : T' →
        ∀ ls : Fin ℓ → Level 0, m'.atoms[![]]⟦e'{ls}⟧ ∈ m'.atoms[![]]⟦T'{ls}⟧) ∧
      (∀ (H : ArithHeads R.ζ'), H.Valid R.E' →
        ∀ (φ : ArithFormula H 0), (∀ m : Env.Model.{0} R.E', φ.Sound m.atoms) →
        (∃ e' : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e' : φ.toExpr) → φ.holds ![])

end

section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes UniverseArgs.toList)
open Metalean.Checker.Value (GenericProjOK HeadSpec quotHeadSpec KQuotKind punitSigs punitEnv punitEnv_wf)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Builtins

#audit_export rust_input_footprint_sound_and_consistent :
    ∀ (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ : parse.Input} {S₁ : RustRawState}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (tr : RustRawTrace (RustRawState.ofNew inp₀) S₁)
    (Keep : Occurrence → Bool)
    (hClosed : PreErasureClosed
      (rustRawTrace_to_rawOpTrace hPool hCatch hArcGetMut hMapErrOk
        (input_new_rustRawStateInv hnew) tr).1 Keep)
    (hSupp' :
      let rawTr := (rustRawTrace_to_rawOpTrace hPool hCatch hArcGetMut hMapErrOk
        (input_new_rustRawStateInv hnew) tr).1
      let R := footprint_structural_restriction rawTr Keep (input_new_restrictedSeed hnew Keep) hClosed
      PreModeledOn R.pre'),
    let rawTr := (rustRawTrace_to_rawOpTrace hPool hCatch hArcGetMut hMapErrOk
      (input_new_rustRawStateInv hnew) tr).1
    let R := footprint_structural_restriction rawTr Keep (input_new_restrictedSeed hnew Keep) hClosed
    (∃ (_m' : Env.Model.{0} R.E'),
      R.E'.Con ∧ ¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.falseTy) ∧
    (∀ n occ, R.B'.resolve n = some occ ↔ R.B.resolve n = some occ ∧ Keep occ = true) ∧
    (∀ {n : U32} {occ : Occurrence} {d : DeclInfo},
      S₁.toRawState.W.decl n = some d → S₁.resOcc n = some occ → d.Safe → Keep occ = true →
      ∃ rc' : RoleCoord (ζ := R.ζ'),
        R.B'.resolve n = some occ ∧
        R.B'.coord occ = some rc' ∧
        R.B.resolve n = some occ ∧
        R.B.coord occ = some (roleCoordMapHead R.ι.toHeadRen rc'))

end

section

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms
open Metalean Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

#audit_export read_and_check_sound :
    ∀ (hbv : BuiltinsValidateFrame) (hArc : ArcGetMutLaw)
    (streamLines : ∀ {T0 : Type}, alloc.io.read.Read T0 → T0 → List (Slice U8)) (hLaw : IngestLinesLaw streamLines)
    {T0 : Type} {inst : alloc.io.read.Read T0} {inp : parse.Input} {input : T0} {size : Option U64}
    {count : Usize} {T₀ : M1Target} (hE₀ : EnvWF T₀.E)
    (hRun : parse.Input.read_and_check inst inp input size = Result.ok (.Ok (), count))
    (hC : M1InputCoupled inp T₀)
    (hWA : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T₀.g T₀.K (T₀.toLogicalWorld inp hE₀))
    (hP : EntryPhys inp)
    (hTr : ∀ (inp₁ : parse.Input) (b : Bool) (doc : json.Document), readReserve inp size = Result.ok inp₁ →
      json.Document.Insts.CoreDefaultDefault.default = Result.ok doc → readRecording inp₁ = Result.ok b →
      ∃ (s : ReadState) (T₁ : M1Target),
        ReadTrace inst 0 (0#u64, { inp₁ with defer_submit := true, recording_deps := b }, doc) T₀
          (streamLines inst input) s T₁ ∧
        ∀ inpR out : parse.Input, parse.Input.release_ingest_tables (flushInput s.2.1) = Result.ok inpR →
          parse.Input.flush inpR = Result.ok (.Ok (), out) → ∃ T₂ : M1Target, Nonempty (M1FlushStep (inpR, T₁) (out, T₂))),
    ∃ (out : parse.Input) (T₂ : M1Target) (hE₂ : EnvWF T₂.E),
      parse.Input.read_inner inst inp input size true = Result.ok (.Ok (), out) ∧ out.count = count ∧
      Nonempty (Σ' tr : DeclStream (T₀.toCheckedWorld inp hE₀) (T₂.toCheckedWorld out hE₂),
        DeclStream.AllStepOK (Metalean.StepOK Entry.SetSupported) tr) ∧
      M1InputCoupledF out T₂ ∧
      WorldAgreesC (staticWorld out.t out.env out.context out.context.known) T₂.g T₂.K (T₂.toLogicalWorld out hE₂)

end

end Layered.Check

namespace Leap.EndStatement

open Metalean CategoryTheory

#audit_conditional kernel_sound_of_obligations :
  ∀ {b : BuildIdentity} {A : Call → Prop} (obl : OpenObligations true b A), KernelSound b A

#audit_conditional positional_sound_of_obligations :
  ∀ {b : BuildIdentity} {A : Call → Prop} (obl : OpenObligations false b A), PositionalInductiveOnlySound b A

#audit_export Layered.Check.kernel_consistent :
  ∀ {p : RustPrefix} {J : Selection p} {D : WorldFamily p J}
    (_hD : FamilyOK D)
    (h : HistoryCut) (hh : requiredCompletedCuts J h)
    (S : Support) (ext : Extend S)
    (m₀ : Env.Model.{0} (D.diagram.world h (D.coversReq h hh)).seedEnv)
    (_hm : Nonempty (Σ m, ModeledPrefix (@S) (@ext) m₀ (D.diagram.world h (D.coversReq h hh)).aboveSeed m)),
    (D.diagram.world h (D.coversReq h hh)).E.Con ∧
    ¬ ∃ e : Expr (D.diagram.world h (D.coversReq h hh)).ζ 0 0,
      (D.diagram.world h (D.coversReq h hh)).E[.nil] ⊢ e : Expr.falseTy

end Leap.EndStatement

#audit_contracts "audit/contracts/expected.tsv"
