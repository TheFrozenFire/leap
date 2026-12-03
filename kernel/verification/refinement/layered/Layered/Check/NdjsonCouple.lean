import Layered.Check.NdjsonRead
import Layered.Check.EntryPointsSoundness

/-!
# The M1 Coupling Across the Lines of a Read

The lines of an NDJSON stream move the input as the typed entry points do: builder lines intern names,
universes and expressions; declaration lines install rows. The M1 coupling (`M1InputCoupled`, `WorldAgreesC`)
of the typed entry points is kept by each line under the premises the corresponding typed step carries.
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check Layered.Builtins

namespace Layered.Check

/-- The native operation of a declared constant reads its name, which a grown name arena keeps. -/
theorem staticWorld_natOp_back {t t' : term.Terms} {ev ev' : env.Environment} {ctx ctx' : synthetic.Context}
    {kn kn' : nbe.Known} {rows : U32 → Option env.Decl} (hE : EnvOK t ev ctx rows) (hE' : EnvOK t' ev' ctx' rows)
    (hxNm : ArenaExtends ev.names ev'.names) (m : U32) (op : nbe.NatOp)
    (hdne : (staticWorld t' ev' ctx' kn').decl m ≠ none)
    (hnop : (staticWorld t' ev' ctx' kn').natOp m = some op) :
    (staticWorld t ev ctx kn).natOp m = some op := by
  rw [staticWorld_decl_eq_rows hE'] at hdne
  cases hr : rows m with
  | none => rw [hr] at hdne; exact (hdne rfl).elim
  | some d =>
    have hmLt : m.val < arenaLen ev.names := hE.rowsNamed m d hr
    obtain ⟨s0, hs0⟩ := arenaCell_of_lt hE.namesWF hmLt
    have hIdxEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev'.names (UScalar.cast .Usize m) =
        verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev.names (UScalar.cast .Usize m) := by
      unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
      have hg0 : verified_arena.Arena.try_get ev.names (UScalar.cast .Usize m) =
          Result.ok (arenaCell ev.names (UScalar.cast .Usize m).val) := by
        rw [arena_try_get_eq_append _ hE.namesWF, arenaCell_eq_append hE.namesWF]
      have hg1 : verified_arena.Arena.try_get ev'.names (UScalar.cast .Usize m) =
          Result.ok (arenaCell ev'.names (UScalar.cast .Usize m).val) := by
        rw [arena_try_get_eq_append _ hE'.namesWF, arenaCell_eq_append hE'.namesWF]
      unfold verified_arena.Arena.try_get at hg0 hg1
      simp only [lift, alloc.sync.Arc.deref, bind_ok] at hg0 hg1 ⊢
      rw [hg0, hg1]
      have hc0 : arenaCell ev.names (UScalar.cast .Usize m).val = some s0 := by simpa using hs0
      rw [hc0, hxNm _ _ hc0]
    dsimp only [staticWorld] at hnop ⊢
    split at hnop
    · rename_i h1
      have hEqOp : h1.choose = op := Option.some.inj hnop
      obtain ⟨s1, hs1, hnat1⟩ := h1.choose_spec
      obtain ⟨a, ha, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective ha
      obtain ⟨i, hi, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective hi
      obtain ⟨a1, ha1, hs1⟩ := bind_eq_ok hs1
      rw [hIdxEq] at ha1
      have hs1' : (do
        let a ← env.Environment.impl.names ev
        let i ← lift (UScalar.cast .Usize m)
        let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
        Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s1 := by
        rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs1
      split
      · rename_i h0
        obtain ⟨s0', hs0', hnat0⟩ := h0.choose_spec
        rw [hs1'] at hs0'
        cases Result.ok_injective hs0'
        rw [hnat1] at hnat0
        rw [← Option.some.inj (Result.ok_injective hnat0), hEqOp]
      · rename_i h0
        exact (h0 ⟨h1.choose, s1, hs1', hnat1⟩).elim
    · cases hnop

/-- The fields of an input that the M1 coupling does not read beyond the terms and the environment stay. -/
def CoupleFrame (inp inp' : parse.Input) : Prop :=
  inp'.context = inp.context ∧ inp'.generations = inp.generations ∧ inp'.views.current = inp.views.current ∧
    inp'.views.«local» = inp.views.«local» ∧ inp'.transaction_failed = inp.transaction_failed ∧
    inp'.pending_batch = inp.pending_batch ∧ inp'.stores = inp.stores ∧ inp'.checks = inp.checks ∧
    inp'.jobs = inp.jobs

/-- A builder step keeps the M1 coupling: the terms grow, the environment keeps its rows and grows its names,
and the remaining coupled fields stay; native authorization is unchanged, also for the contexts of the pooled
stores (`hAuthEq`, `hStoreAuth`, the premises of the typed name steps). -/
theorem coupled_builder {inp inp' : parse.Input} {T : M1Target} {hE₀ : EnvWF T.E}
    (hC : M1InputCoupled inp T)
    (hWA : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.g T.K
      (T.toLogicalWorld inp hE₀))
    (hfr : CoupleFrame inp inp')
    (hok' : StoreOK inp'.t.u.levels inp'.t.scope) (hlw' : LevelArenaWF inp'.t.u.levels) (hinst' : InstOK inp'.t)
    (hnt' : NameTablesOK inp'.env)
    (hE' : ∀ rows, EnvOK inp.t inp.env inp.context rows → EnvOK inp'.t inp'.env inp.context rows)
    (hxN : ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes) (hxL : ArenaExtends inp.t.u.levels inp'.t.u.levels)
    (hxNm : ArenaExtends inp.env.names inp'.env.names)
    (hAuthEq : ∀ m, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized m =
      (staticWorld inp.t inp.env inp.context inp.context.known).authorized m)
    (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
      ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
      ∀ m, NativeMatch inp.t inp.env ctx m → NativeMatch inp'.t inp'.env ctx m) :
    M1InputCoupled inp' T ∧
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.g T.K
        (T.toLogicalWorld inp' hE₀) := by
  obtain ⟨hctx, hgen, hcur, hloc, htf, hpb, hst, hchk, hjb⟩ := hfr
  obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
    htf0, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC
  have hE1 := hE' rows hE
  have hE1c : EnvOK inp'.t inp'.env inp'.context rows := by rw [hctx]; exact hE1
  have hDeclEq : ∀ m, (staticWorld inp'.t inp'.env inp.context inp.context.known).decl m =
      (staticWorld inp.t inp.env inp.context inp.context.known).decl m := fun m => by
    rw [staticWorld_decl_eq_rows hE1, staticWorld_decl_eq_rows hE]
  have hkm₁ : GenKnownMatch (staticWorld inp'.t inp'.env inp.context inp.context.known) T.g := by
    cases hWA.knownMatch; constructor <;> assumption
  have hWBuild := worldAgreesC_of_builder_step (t₁ := inp'.t) (ev₁ := inp'.env) hE hWA rfl rfl hDeclEq
    (by simpa [hctx] using hAuthEq) (staticWorld_natOp_back hE hE1 hxNm) hxN hxL hkm₁
  have hknOK' : KnownOK inp'.env inp'.context inp'.context.known := by
    intro slot text hsm
    rw [hctx] at hsm ⊢
    rw [resolve_dead inp.env inp'.env inp.context text hlive]
    exact hknOK slot text hsm
  have hStores' := storePool_extend_rows hE1c hxN hxL hxNm (fun _ _ h => h) hst (by rw [hgen])
    (Or.inl hctx) (fun j hj => Or.inl (by rw [hjb] at hj; exact hj)) hStoreAuth hStores
  refine ⟨⟨rows, hok', hlw', hinst', hnt', hE1c, by rw [hctx]; exact hlive, by rw [hctx, hgen]; exact hgenLe,
    hknOK', by rw [hcur]; exact hvwCur, by rw [hloc]; exact hvwLoc, by rw [htf]; exact htf0,
    by rw [hpb]; exact hNoPb, hStores', by rw [hchk]; exact hChkInv, fun job hj => ?_,
    by rw [hjb]; exact hJobsGenUniq, by rw [hjb]; exact hCov⟩,
    by simpa [M1Target.toLogicalWorld, hctx] using hWBuild.1⟩
  rw [hjb] at hj
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj
  refine ⟨h1, h2, h3, h4, by rw [hgen]; exact h5, by rw [hctx]; exact h6, fun slot text hsm => ?_,
    { hE1 with reservedNamed := fun text n hrt hres => ?_ }⟩
  · rw [resolve_dead inp.env inp'.env job.context text h4]
    exact h7 slot text hsm
  · rw [resolve_dead inp.env inp'.env job.context text h4] at hres
    exact hxNm n.val text (h8.reservedNamed text n hrt hres)

#print axioms coupled_builder

end Layered.Check
