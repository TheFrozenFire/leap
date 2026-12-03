import Layered.Check.NdjsonReadSound

/-!
# The Physical Tables Between Entry Points

Between entry points the input keeps its ingest index maps live, records no job ownership, keeps the plain
dependency table closed and has no open mutual block (`EntryPhys`). A read relies on these tables; every entry
point leaves them so.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms
open Metalean Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- The tables an entry point keeps whatever the open mutual block: live ingest index maps, dependency recording
off with an empty owner table, and a closed plain dependency table. -/
def PhysCore (inp : parse.Input) : Prop :=
  IngestTablesOK inp ∧ inp.recording_deps = false ∧ inp.dep_graph.owner.val = [] ∧ DepClosed inp

/-- The tables between entry points: `PhysCore` with no open mutual block. -/
def EntryPhys (inp : parse.Input) : Prop :=
  PhysCore inp ∧ inp.clique = none

/-- `flush` (`parse.rs:2079-2083`) succeeds by a successful `submit`, a successful `finish`, and no open mutual
block. -/
theorem flush_steps {inp inp' : parse.Input} (h : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
    ∃ (sb : Usize) (i1 : parse.Input), parse.Input.submit inp sb = Result.ok (.Ok (), i1) ∧
      parse.Input.finish i1 = Result.ok (.Ok (), inp') ∧ inp'.clique = none := by
  unfold parse.Input.flush at h
  obtain ⟨rdy, hrdy, h⟩ := bind_eq_ok h
  unfold parse.transaction.Input.transaction_ready at hrdy
  split at hrdy
  · obtain ⟨_, _, hrdy⟩ := bind_eq_ok hrdy
    cases Result.ok_injective hrdy
    cases (Prod.mk.inj (Result.ok_injective h)).1
  · cases Result.ok_injective hrdy
    obtain ⟨sb, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, self1⟩, hsub, h⟩ := bind_eq_ok h
    obtain ⟨⟨r2, self2⟩, hand1, h⟩ := bind_eq_ok h
    obtain ⟨res, hand2, h⟩ := bind_eq_ok h
    unfold parse.transaction.Input.transaction_result at h
    obtain ⟨be, hbe, h⟩ := bind_eq_ok h
    cases res with
    | Err e =>
      unfold core.result.Result.is_err at hbe
      cases Result.ok_injective hbe
      simp only [↓reduceIte] at h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok u =>
      cases u
      unfold core.result.Result.is_err at hbe
      cases Result.ok_injective hbe
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases (Prod.mk.inj (Result.ok_injective h)).2
      cases r2 with
      | Err _ =>
        unfold core.result.Result.and_then at hand2
        simp at hand2
      | Ok u2 =>
        cases u2
        unfold core.result.Result.and_then at hand2
        obtain ⟨⟨rr, bb⟩, hcc0, hand2⟩ := bind_eq_ok hand2
        obtain ⟨r1', hcc, hcc0⟩ := bind_eq_ok hcc0
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcc0)
        cases Result.ok_injective hand2
        change parse.Input.clique_complete inp' = Result.ok (.Ok ()) at hcc
        have hcl : inp'.clique = none := by
          unfold parse.Input.clique_complete at hcc
          cases hq : inp'.clique with
          | none => rfl
          | some q =>
            rw [hq] at hcc
            simp only at hcc
            iterate 9 obtain ⟨_, -, hcc⟩ := bind_eq_ok hcc
            cases Result.ok_injective hcc
        unfold core.result.Result.and_thenTupleErrorDiagnosticTupleflushclosure at hand1
        cases r1 with
        | Err _ => simp [bind_ok] at hand1
        | Ok u1 =>
          cases u1
          obtain ⟨⟨r3, b3, i3⟩, hcall, hand1⟩ := bind_eq_ok hand1
          obtain ⟨⟨r4, i4⟩, hcal2, hcall⟩ := bind_eq_ok hcall
          have hinjC := Result.ok_injective hcall
          simp only [Prod.mk.injEq] at hinjC
          obtain ⟨rfl, rfl, rfl⟩ := hinjC
          unfold parse.Input.flush.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once
            at hcal2
          obtain ⟨⟨r5, i5⟩, hfin5, hcal2⟩ := bind_eq_ok hcal2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcal2)
          simp at hand1
          rw [hand1.1, hand1.2] at hfin5
          exact ⟨sb, self1, hsub, hfin5, hcl⟩

#print axioms flush_steps

/-- A successful `flush` keeps the tables of an entry point and closes the mutual block. -/
theorem flush_physCore
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    {inp inp' : parse.Input}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hnt : NameTablesOK inp.env) (hP : PhysCore inp)
    (h : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
    PhysCore inp' ∧ inp'.clique = none := by
  obtain ⟨sb, i1, hsub, hfin, hcl⟩ := flush_steps h
  obtain ⟨hT, hrec, hown, hdc⟩ := hP
  obtain ⟨hMF1, -, hrd1, -, hown1, hok1, hlw1, hinst1, hcn1, hcl1, -, -, -, -, -, hck1, hnt1, -⟩ :=
    submit_dep_frame hMapErrOk hArcGetMut hok hlw hinst hnt hsub
  have hdc1 := (submit_depClosed hMapErrOk hArcGetMut hok hlw hinst hnt hdc hsub).1
  obtain ⟨hDF2, hMF2, -, -, -, hcn2, hcl2, hd2, -, -, hcc2, -, hck2, -⟩ :=
    finish_dep_frame hMapErrOk hok1 hlw1 hinst1 hnt1 hfin
  refine ⟨⟨IngestTablesOK.transfer hT ⟨hMF2.1.trans hMF1.1, hMF2.2.1.trans hMF1.2.1, hMF2.2.2.1.trans hMF1.2.2.1⟩
      (arenaExtends_of_cells fun k => (hck2 k).trans (hck1 k)) (arenaExtends_of_cells fun k => (hcn2 k).trans (hcn1 k))
      (arenaExtends_of_cells fun k => (hcl2 k).trans (hcl1 k)),
    hDF2.2.1.trans (hrd1.trans hrec), ?_, DepClosed.grow hdc1 hok1 (arenaExtends_of_cells hcn2)
      (fun n ⟨d, hd⟩ => ⟨d, get_dependency_ok_of_views_decls_cache hDF2.1 hcc2 hd2 hd⟩) hDF2.2.1 hDF2.2.2.2
      hDF2.2.2.1⟩, hcl⟩
  rw [hDF2.2.2.2]
  rcases hown1 with h1 | h1
  · rw [h1]; exact hown
  · exact h1

#print axioms flush_physCore

/-- The dependency table a read starts with is closed (`parse.rs:582-583`): the plain table when it does not
record, and in recording mode, which needs an empty plain table, the empty owner table. -/
theorem PhysCore.readDep {inp : parse.Input} {b : Bool} (h : PhysCore inp) (hb : readRecording inp = Result.ok b) :
    DepClosed { inp with defer_submit := true, recording_deps := b } := by
  obtain ⟨-, hrec, hown, hdc⟩ := h
  cases b with
  | false => exact DepClosed.tables (b := inp) ⟨rfl, rfl, rfl, hrec.symm, rfl, rfl⟩ hdc
  | true =>
    have hdeps : inp.dependencies.val = [] := by
      unfold readRecording at hb
      split at hb
      · obtain ⟨b2, hb2, hb⟩ := bind_eq_ok hb
        cases b2
        · cases Result.ok_injective hb
        · simp only [↓reduceIte, alloc.vec.Vec.is_empty] at hb
          simpa using Result.ok_injective hb
      · cases Result.ok_injective hb
    unfold DepClosed
    simp only [↓reduceIte]
    refine ⟨⟨fun u x hm => ?_, fun u hm => ?_⟩, hdeps⟩ <;>
    · obtain ⟨o, ho, -⟩ := hm
      simp [hown] at ho

#print axioms PhysCore.readDep

/-- The input a read flushes (`parse.rs:646-655`) has the tables of an entry point when the read kept its index
maps live and its dependency table closed. -/
theorem physCore_flushInput {s : parse.Input} (hT : IngestTablesOK s) (hdc : DepClosed s) :
    PhysCore (flushInput s) := by
  refine ⟨hT, rfl, rfl, ?_⟩
  unfold DepClosed at hdc ⊢
  simp only [flushInput, Bool.false_eq_true, ↓reduceIte]
  split at hdc
  · exact ⟨fun u x hm => by simp [MarkedB, hdc.2] at hm, fun u hm => by simp [MarkedB, hdc.2] at hm⟩
  · exact hdc.congr fun n => declared_congr rfl rfl

#print axioms physCore_flushInput

theorem IngestTablesOK.transferNames {a b : parse.Input} (hT : IngestTablesOK a)
    (hm : b.names = a.names ∧ b.levels = a.levels ∧ b.exprs = a.exprs)
    (hnta : NameTablesOK a.env) (hntb : NameTablesOK b.env) (hxNm : ArenaExtends a.env.names b.env.names)
    (hxN : ArenaExtends a.t.scope.nodes b.t.scope.nodes) (hxL : ArenaExtends a.t.u.levels b.t.u.levels) :
    IngestTablesOK b := by
  obtain ⟨hn, hl, hx⟩ := hm
  refine ⟨?_, ?_, ?_⟩
  · rw [hn]; exact hT.1.mono fun _ h => nameOK_of_names_extend hnta hntb hxNm h
  · rw [hl]; exact hT.2.1.mono fun _ ⟨u, hc⟩ => ⟨u, hxL _ _ hc⟩
  · rw [hx]; exact hT.2.2.mono fun _ ⟨raw, hraw, h0⟩ => ⟨raw, hraw.mono hxN, h0⟩

/-- The tables of an entry point carry over to an input whose arenas extend, with the same index maps and a closed
dependency table in the same mode and with the same owner table. -/
theorem PhysCore.frame' {a b : parse.Input} (h : PhysCore a) (hnta : NameTablesOK a.env) (hntb : NameTablesOK b.env)
    (hxN : ArenaExtends a.t.scope.nodes b.t.scope.nodes) (hxL : ArenaExtends a.t.u.levels b.t.u.levels)
    (hxNm : ArenaExtends a.env.names b.env.names) (hmaps : b.names = a.names ∧ b.levels = a.levels ∧ b.exprs = a.exprs)
    (hdc : DepClosed b) (hrec : b.recording_deps = a.recording_deps) (hown : b.dep_graph.owner = a.dep_graph.owner) :
    PhysCore b :=
  ⟨h.1.transferNames hmaps hnta hntb hxNm hxN hxL, hrec.trans h.2.1, by rw [hown]; exact h.2.2.1, hdc⟩

/-- The tables of an entry point carry over to an input whose arenas extend and whose declared constants stay,
with the same index maps and dependency tables. -/
theorem PhysCore.frame {a b : parse.Input} (h : PhysCore a) (hok : StoreOK a.t.u.levels a.t.scope)
    (hca : a.views.current = none) (hcb : b.views.current = none)
    (hnta : NameTablesOK a.env) (hntb : NameTablesOK b.env)
    (hxN : ArenaExtends a.t.scope.nodes b.t.scope.nodes) (hxL : ArenaExtends a.t.u.levels b.t.u.levels)
    (hxNm : ArenaExtends a.env.names b.env.names)
    (hget : ∀ n d, env.Environment.get a.env n = Result.ok (.Ok d) → env.Environment.get b.env n = Result.ok (.Ok d))
    (hmaps : b.names = a.names ∧ b.levels = a.levels ∧ b.exprs = a.exprs) (hdk : DepKeep b a) : PhysCore b :=
  h.frame' hnta hntb hxN hxL hxNm hmaps
    (DepClosed.grow h.2.2.2 hok hxN (fun n hn => (declared_iff_get hcb n).mpr
      (let ⟨d, hd⟩ := (declared_iff_get hca n).mp hn; ⟨d, hget n d hd⟩)) hdk.1 hdk.2.2 hdk.2.1) hdk.1 hdk.2.2

theorem get_update_mono {ev ev' : env.Environment} {rows : U32 → Option env.Decl} {m : U32} {x : env.Decl}
    (hE : EnvRows ev rows) (hE' : EnvRows ev' (Function.update rows m (some x))) (hm : rows m = none)
    (n : U32) (d : env.Decl) (h : env.Environment.get ev n = Result.ok (.Ok d)) :
    env.Environment.get ev' n = Result.ok (.Ok d) := by
  have hr := (env_get_rows hE n d).mp h
  have hne : n ≠ m := fun he => by rw [he, hm] at hr; cases hr
  exact (env_get_rows hE' n d).mpr (by rw [Function.update_of_ne hne]; exact hr)

theorem finish_package_tables {inp inp' : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.finish_package inp r = Result.ok (.Ok (), inp')) : InputOuterEq inp' inp ∧ DepKeep inp' inp := by
  unfold parse.Input.finish_package at h
  obtain ⟨s, -, h⟩ := bind_eq_ok h
  cases r with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u =>
    obtain ⟨i, -, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨InputOuterEq.refl _, DepKeep.refl _⟩

end Layered.Check
