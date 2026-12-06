import Layered.Check.JobsReady
import Layered.Check.NdjsonFastLine

/-!
# The Entry Facts across the Lines of a Read

The builder lines of an NDJSON read (`fast_line`, the name, level and expression records) intern names and grow
the store; they add no row and queue no job. So they keep the closed declarations, the literal support, the
unpacked name map, the empty base verdict map and the queued jobs' readiness. The cached context and the dependency
marks are read off the read invariant's own steps.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A step that interns names and grows the store, keeping the dependency tables and the string flag, keeps the
closed declarations and the literal support. -/
theorem builder_facts {a b : parse.Input} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hnt : NameTablesOK a.env) (hok : StoreOK a.t.u.levels a.t.scope) (henv : EnvOK a.t a.env ctx rows)
    (hdc : DeclsClosed a.t a.env) (hdep : DepClosed a) (hlit : LiteralAdmission a)
    (hs : NameStep a.env b.env) (hx : ArenaExtends a.t.scope.nodes b.t.scope.nodes)
    (hr : b.recording_deps = a.recording_deps) (ho : b.dep_graph.owner = a.dep_graph.owner)
    (hd : b.dependencies = a.dependencies) (hf : b.string_package = a.string_package) :
    DeclsClosed b.t b.env ∧ LiteralAdmission b := by
  refine ⟨(hdc.grow henv hx).intern hnt hs.2.2.1 hs.1.1 hs.2.2.2.1 hs.2.2.2.2 hs.2.1, ?_⟩
  refine LiteralAdmission.grow_cells hok hdep hlit hx (fun u hu => ?_) hf (fun nm hnm sp => hs.spelled hnt hnm sp)
  unfold DepMarked at hu ⊢
  rw [hr, ho, hd] at hu
  exact hu

/-- A builder step keeps the entry facts, given the cached context and the dependency marks at its output. -/
theorem builder_m1Facts {a b : parse.Input} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hnt : NameTablesOK a.env) (hok : StoreOK a.t.u.levels a.t.scope) (henv : EnvOK a.t a.env ctx rows)
    (hdead : ∀ j ∈ a.jobs.val, j.context.live = false) (hF : M1InputFacts a)
    (hcache : CachedContextOK b) (hdepOut : DepClosed b)
    (hs : NameStep a.env b.env) (hx : ArenaExtends a.t.scope.nodes b.t.scope.nodes)
    (hflat : b.env.name_map.flat = a.env.name_map.flat) (hbase : b.base_verdicts = a.base_verdicts)
    (hjobs : b.jobs = a.jobs)
    (hr : b.recording_deps = a.recording_deps) (ho : b.dep_graph.owner = a.dep_graph.owner)
    (hd : b.dependencies = a.dependencies) (hf : b.string_package = a.string_package) :
    M1InputFacts b := by
  obtain ⟨-, hdc, hfl, hb, hdep, hlit, hj⟩ := hF
  obtain ⟨hdcB, hlitB⟩ := builder_facts hnt hok henv hdc hdep hlit hs hx hr ho hd hf
  exact ⟨hcache, hdcB, hflat.trans hfl, by rw [hbase]; exact hb, hdepOut, hlitB, hj.transport hjobs hx hdead⟩

/-- `fast_line` (`parse.rs:649-744`) keeps the entry facts. -/
theorem fast_line_m1Facts {inp out : parse.Input} {line : Slice U8} {o : Option Usize} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hnt : NameTablesOK inp.env) (hE : EnvOK inp.t inp.env ctx rows) (hT : IngestTablesOK inp)
    (hdead : ∀ j ∈ inp.jobs.val, j.context.live = false) (hF : M1InputFacts inp)
    (hcache : CachedContextOK out) (hdepOut : DepClosed out)
    (h : parse.Input.fast_line inp line = Result.ok (o, out)) : M1InputFacts out := by
  obtain ⟨⟨tt, ev, nm, xm, b, -, heq⟩, -, -, -, hnt', -, -, hxN, -, hk, hkeep, hg, hxk, hfl⟩ :=
    fast_line_sound hok hlw hinst hnt hE hT h
  exact builder_m1Facts hnt hok hE hdead hF hcache hdepOut ⟨hk, hg, hnt', (hkeep hnt.1).2, hxk⟩ hxN hfl
    (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])

/-- `name_record` keeps the name map's flat table: it interns into the map's local table. -/
theorem name_record_flat {inp inp' : parse.Input} {id pre : ingest.Index} {part : ingest.NamePart}
    (hnt : NameTablesOK inp.env) (h : parse.Input.name_record inp id pre part = Result.ok (.Ok (), inp')) :
    inp'.env.name_map.flat = inp.env.name_map.flat := by
  unfold parse.Input.name_record at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  · obtain ⟨r, -, h⟩ := bind_eq_ok h
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val =>
      cases part with
      | Str part1 =>
        obtain ⟨self1, hs1, h⟩ := bind_eq_ok h
        have he1 : self1.env = inp.env := by
          unfold parse.views.Input.read_name_part at hs1
          obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · obtain ⟨c, -, hs1⟩ := bind_eq_ok hs1
            split at hs1
            · cases Result.ok_injective hs1; rfl
            · cases Result.ok_injective hs1; rfl
          · cases Result.ok_injective hs1; rfl
        obtain ⟨⟨n, e⟩, hs, h⟩ := bind_eq_ok h
        obtain ⟨im, -, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).2
        rw [he1] at hs
        unfold env.Environment.str_name at hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        exact (intern_name_shape hnt hs).2.2
      | Num i =>
        obtain ⟨⟨n, e⟩, hs, h⟩ := bind_eq_ok h
        obtain ⟨im, -, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).2
        unfold env.Environment.num_name at hs
        exact (intern_name_shape hnt hs).2.2

/-- `name_record` (`parse.rs:928-942`) keeps the entry facts. -/
theorem name_record_m1Facts {inp out : parse.Input} {id pre : ingest.Index} {part : ingest.NamePart}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hnt : NameTablesOK inp.env) (hE : EnvOK inp.t inp.env ctx rows)
    (hT : IngestTablesOK inp)
    (hdead : ∀ j ∈ inp.jobs.val, j.context.live = false) (hF : M1InputFacts inp)
    (hcache : CachedContextOK out) (hdepOut : DepClosed out)
    (h : parse.Input.name_record inp id pre part = Result.ok (.Ok (), out)) : M1InputFacts out := by
  obtain ⟨⟨b, e, nm, heq⟩, hk, hg, hkeep, -, hnt', -, hxk, -⟩ := name_record_sound hnt hE hT.1 h
  have ht : out.t = inp.t := by rw [heq]
  exact builder_m1Facts hnt hok hE hdead hF hcache hdepOut ⟨hk, hg, hnt', (hkeep hnt.1).2, hxk⟩
    (by rw [ht]; exact ArenaExtends.refl _) (name_record_flat hnt h)
    (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])

/-- `level_record` (`parse.rs:943-969`) keeps the entry facts. -/
theorem level_record_m1Facts {inp out : parse.Input} {id : ingest.Index} {lv : ingest.LevelRecord}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hnt : NameTablesOK inp.env) (hE : EnvOK inp.t inp.env ctx rows) (hT : IngestTablesOK inp)
    (hdead : ∀ j ∈ inp.jobs.val, j.context.live = false) (hF : M1InputFacts inp)
    (hcache : CachedContextOK out) (hdepOut : DepClosed out)
    (h : parse.Input.level_record inp id lv = Result.ok (.Ok (), out)) : M1InputFacts out := by
  obtain ⟨⟨t', im, heq⟩, ht', -⟩ := level_record_sound hok hlw hinst hE hT h
  have hsc : out.t.scope = inp.t.scope := by rw [ht']
  have he : out.env = inp.env := by rw [heq]
  exact builder_m1Facts hnt hok hE hdead hF hcache hdepOut (by rw [he]; exact NameStep.refl hnt)
    (by rw [hsc]; exact ArenaExtends.refl _) (by rw [he])
    (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])

/-- `expr_record` (`parse.rs:970-990`) keeps the entry facts. -/
theorem expr_record_m1Facts {inp out : parse.Input} {id : ingest.Index} {ex : ingest.ExprRecord}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hnt : NameTablesOK inp.env) (hE : EnvOK inp.t inp.env ctx rows) (hT : IngestTablesOK inp)
    (hdead : ∀ j ∈ inp.jobs.val, j.context.live = false) (hF : M1InputFacts inp)
    (hcache : CachedContextOK out) (hdepOut : DepClosed out)
    (h : parse.Input.expr_record inp id ex = Result.ok (.Ok (), out)) : M1InputFacts out := by
  obtain ⟨⟨t', im, heq⟩, -, -, hxN, -⟩ := expr_record_sound hok hlw hinst hE hT h
  have he : out.env = inp.env := by rw [heq]
  exact builder_m1Facts hnt hok hE hdead hF hcache hdepOut (by rw [he]; exact NameStep.refl hnt) hxN (by rw [he])
    (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])

/-- `parse.Input.declaration` (`parse.rs:1113-1115`), an `install` without a fingerprint, keeps the entry facts, given
the cached context at its output: the row's walks keep the declarations closed (`install_declsClosed`), the queue
stays ready (`install_any_jobsReady`), and the name map and the base verdicts are untouched. -/
theorem declaration_m1Facts (hArc : ArcBaseGetMutLaw) {inp out : parse.Input} {d : env.Decl} {value : Option U32}
    {thm : Bool} {rows : U32 → Option env.Decl}
    (hnt : NameTablesOK inp.env) (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hE : EnvOK inp.t inp.env inp.context rows)
    (hknOK : KnownOK inp.env inp.context inp.context.known)
    (hNoLoc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize)
    (hKind : d.kind = .Axiom ∨ (∃ v hints, d.kind = .Definition v hints ∧ value = some v) ∨ d.kind = .Opaque)
    (hdead : ∀ j ∈ inp.jobs.val, j.context.live = false) (hF : M1InputFacts inp) (hcache : CachedContextOK out)
    (h : parse.Input.declaration inp d value thm = Result.ok (.Ok (), out)) : M1InputFacts out := by
  unfold parse.Input.declaration at h
  obtain ⟨hc, hdc, hfl, hb, hdep, hlit, hj⟩ := hF
  obtain ⟨hdcO, hdepO, hlitO⟩ := install_declsClosed hArc hnt hok hlw hinst hE hdc hdep hlit hKind h
  obtain ⟨hjO, -⟩ := install_any_jobsReady hok hnt hE hc.2.1 hknOK hc.1 hNoLoc hKind hj hdead h
  exact ⟨hcache, hdcO, by rw [install_nameMap h]; exact hfl, by rw [install_base h]; exact hb, hdepO, hlitO, hjO⟩

end Layered.Check
