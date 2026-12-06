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

/-- With submission deferred, an accepted `install` leaves the term store: the checks it runs read the store, and the
row's checking waits in the queue. -/
theorem install_deferred_terms {inp out : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    {rows : U32 → Option env.Decl} (hok : StoreOK inp.t.u.levels inp.t.scope) (hnt : NameTablesOK inp.env)
    (hE : EnvOK inp.t inp.env inp.context rows) (hlive : inp.context.live = false)
    (hknOK : KnownOK inp.env inp.context inp.context.known)
    (hNoLoc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize)
    (hKind : d.kind = .Axiom ∨ (∃ v hints, d.kind = .Definition v hints ∧ value = some v) ∨ d.kind = .Opaque)
    (hdefer : inp.defer_submit = true)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), out)) : out.t = inp.t := by
  have flagged : d.unsafe_ = true ∨ d.«partial» = true → out.t = inp.t := fun hu => by
    obtain ⟨self2, self3, ctx, d', t1, e, c, hout, hcore, hctx, -, -, -, -, -, -, hdu, hdp, hval, -⟩ :=
      install_uninterpreted_eq hu h
    have ht1 : t1 = self3.t := validate_flagged_terms (by rw [hdu, hdp]; exact hu) hval
    rw [hout]
    exact ht1.trans ((views_context_frame hctx).1.trans hcore.1)
  cases hu : d.unsafe_
  · cases hp : d.«partial»
    · obtain ⟨-, -, -, d1, inpMid, lim, -, -, -, -, -, -, htM, -, -, -, -, -, -, -, hdM, -, -, -, -, -, -, -, -, -, -, -, -,
        hout⟩ := input_install_safe_ok hok hnt hE hlive hknOK hNoLoc ⟨hu, hp⟩ hKind (install_named hnt h rfl) h
      rcases hout with hout | ⟨hdf, -⟩
      · rw [hout]
        exact htM
      · rw [hdM, hdefer] at hdf
        cases hdf
    · exact flagged (.inr hp)
  · exact flagged (.inl hu)

/-- A constant record line (`commit_inner` of a constant, `parse.rs:681-693`) keeps the entry facts, given the cached
context at its output: with the write log open, `record` installs the constant without touching the term store
(submission is deferred), and the rewind restores the checkpoint's cells, which are the input's, and closes the
log. -/
theorem const_record_m1Facts (hArcB : ArcBaseGetMutLaw) (hArc : ArcGetMutLaw) {pre post mid : parse.Input}
    {v : json.Value} {e : env.Environment} {d : env.Decl} {value : Option U32} {thm : Bool}
    {rows : U32 → Option env.Decl}
    (hnt : NameTablesOK pre.env) (hok : StoreOK pre.t.u.levels pre.t.scope) (hlw : LevelArenaWF pre.t.u.levels)
    (hinst : InstOK pre.t) (hE : EnvOK pre.t pre.env pre.context rows)
    (hknOK : KnownOK pre.env pre.context pre.context.known)
    (hNoLoc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash pre.views.«local» = Result.ok 0#usize)
    (hdefer : pre.defer_submit = true)
    (hKind : d.kind = .Axiom ∨ (∃ x hints, d.kind = .Definition x hints ∧ value = some x) ∨ d.kind = .Opaque)
    (hdead : ∀ j ∈ pre.jobs.val, j.context.live = false) (hF : M1InputFacts pre) (hcache : CachedContextOK post)
    (hc : parse.Input.commit_inner pre (.Other v) = Result.ok (.Ok (), post))
    (hlog : env.Environment.log_writes pre.env = Result.ok e)
    (hrec : parse.Input.record { pre with env := e } v = Result.ok (.Ok (), mid))
    (hdecl : parse.Input.declaration { pre with env := e } d value thm = Result.ok (.Ok (), mid)) :
    M1InputFacts post := by
  obtain ⟨wl, rfl⟩ := log_writes_env hlog
  rcases commit_inner_frame hc with hct | ⟨v', self1, nodes, lv, e', self2, written, e1, t, hct, hck, hlw', hrec', htw,
    hrw, -, rfl⟩
  · unfold parse.Input.commit_term at hct; cases (Prod.mk.inj (Result.ok_injective hct)).1
  unfold parse.Input.commit_term at hct
  obtain ⟨hv, rfl⟩ := Prod.mk.inj (Result.ok_injective hct)
  cases hv
  rw [hlw'] at hlog
  cases Result.ok_injective hlog
  rw [hrec] at hrec'
  cases (Prod.mk.inj (Result.ok_injective hrec')).2
  have he1 := take_writes_env htw
  subst he1
  obtain ⟨hc0, hdc, hfl, hb, hdep, hlit, hj⟩ := hF
  -- the input with the write log open
  have hntA : NameTablesOK { pre.env with written := wl } := hnt.congr_get rfl rfl rfl (fun _ => rfl)
  have hEA : EnvOK pre.t { pre.env with written := wl } pre.context rows := hE.env_congr rfl rfl rfl rfl
  have hknA : KnownOK { pre.env with written := wl } pre.context pre.context.known := fun slot text hs => by
    rw [resolve_dead pre.env _ pre.context text hc0.2.1]
    exact hknOK slot text hs
  have hdcA : DeclsClosed pre.t { pre.env with written := wl } :=
    hdc.intern hnt hntA rfl (ArenaExtends.refl _) (ArenaExtends.refl _) ⟨le_rfl, fun _ _ => .inl rfl⟩
  have hlitA : LiteralAdmission ({ pre with env := { pre.env with written := wl } } : parse.Input) :=
    ⟨fun hf nm m => hlit.cached hf nm m, fun root nm hm hl => hlit.memo root nm hm hl⟩
  have hjA : JobsReady ({ pre with env := { pre.env with written := wl } } : parse.Input) :=
    hj.transport rfl (ArenaExtends.refl _) hdead
  unfold parse.Input.declaration at hdecl
  obtain ⟨hdcM, hdepM, hlitM⟩ := install_declsClosed (inp := { pre with env := { pre.env with written := wl } })
    hArcB hntA hok hlw hinst hEA hdcA hdep hlitA hKind hdecl
  obtain ⟨hjM, hdeadM⟩ := install_any_jobsReady (inp := { pre with env := { pre.env with written := wl } })
    hok hntA hEA hc0.2.1 hknA (hc0.1.dead hc0.2.1) hNoLoc hKind hjA hdead hdecl
  have hmidT : mid.t = pre.t := install_deferred_terms (inp := { pre with env := { pre.env with written := wl } })
    hok hntA hEA hc0.2.1 hknA hNoLoc hKind hdefer hdecl
  -- the rewind restores the input's cells
  have hn := checkpoint_nodes hok.terms.nodesWF hck
  obtain ⟨-, -, -, hcells⟩ := terms_rewind_nodes_ok hArc hok (by rw [hmidT]; exact hok)
    (by rw [hmidT]; exact ArenaExtends.refl _) hn hrw
  have hcM : ∀ k, arenaCell t.scope.nodes k = arenaCell mid.t.scope.nodes k := fun k => by rw [hcells, hmidT]
  have hxP : ArenaExtends mid.t.scope.nodes t.scope.nodes := fun i x h => by rw [hcM]; exact h
  have hokM : StoreOK mid.t.u.levels mid.t.scope := by rw [hmidT]; exact hok
  refine ⟨hcache, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : DeclsClosed t mid.env := hdcM.of_cells (funext hcM)
    exact ⟨h1.partialShape, h1.consts, h1.blockMeta, h1.nat, h1.str⟩
  · change mid.env.name_map.flat = none
    rw [install_nameMap hdecl]
    exact hfl
  · change mid.base_verdicts.2.contents.entries = []
    rw [install_base hdecl]
    exact hb
  · exact DepClosed.grow hdepM hokM hxP (fun n h => h) rfl rfl rfl
  · exact LiteralAdmission.grow_cells hokM hdepM hlitM hxP (fun u h => h) rfl (fun nm _ sp => sp)
  · exact hjM.transport rfl hxP hdeadM

theorem NodeBelow.mono {a b : verified_arena.Arena expr_ast.Node} (hx : ArenaExtends a b) {root e : U32}
    (h : NodeBelow (arenaCell a) root e) : NodeBelow (arenaCell b) root e := by
  induction h with
  | root => exact .root
  | child _ hxa hc ih => exact .child ih (hx _ _ hxa) hc

/-- The declarations stay closed over fewer cells: every walk through the smaller arena is a walk through the
larger one. -/
theorem DeclsClosed.shrink {t t' : term.Terms} {ev : env.Environment} (h : DeclsClosed t' ev)
    (hx : ArenaExtends t.scope.nodes t'.scope.nodes) : DeclsClosed t ev where
  partialShape := h.partialShape
  consts m d hd root mem n hr := h.consts m d hd root mem n (hr.mono hx)
  blockMeta := h.blockMeta
  nat m d hd root mem e k hb hc := h.nat m d hd root mem e k (hb.mono hx) (hx _ _ hc)
  str m d hd root mem e x hb hc := h.str m d hd root mem e x (hb.mono hx) (hx _ _ hc)

/-- The literal support stays admitted over fewer cells and fewer marks. -/
theorem LiteralAdmission.shrink {a b : parse.Input} (h : LiteralAdmission a)
    (hx : ArenaExtends b.t.scope.nodes a.t.scope.nodes) (hmark : ∀ u, DepMarked b u → DepMarked a u)
    (hflag : b.string_package = a.string_package) (hsp : ∀ nm, Spelled a.env nm → Spelled b.env nm) :
    LiteralAdmission b := by
  refine ⟨fun hf nm mem => hsp nm (h.cached (hflag.symm.trans hf) nm mem), fun root nm hm hl => ?_⟩
  obtain ⟨e, hb, hlit⟩ := hl
  refine hsp nm (h.memo root nm (hmark root hm) ⟨e, hb.mono hx, ?_⟩)
  rcases hlit with ⟨⟨k, hk⟩, hn⟩ | ⟨⟨x, hxs⟩, hn⟩
  · exact .inl ⟨⟨k, hx _ _ hk⟩, hn⟩
  · exact .inr ⟨⟨x, hxs |> hx _ _⟩, hn⟩

/-- A quotient record line (`commit_inner` of a quotient primitive) keeps the entry facts, given the cached context
and the dependency marks at its output: with the write log open, `record` declares the primitive
(`quotient_declsClosed`) and finishes its package, and the rewind restores the input's cells, over which the
declarations and the literal support stay closed. -/
theorem quot_record_m1Facts (hArc : ArcGetMutLaw) {pre post m1 mid : parse.Input}
    {v : json.Value} {e : env.Environment} {d : env.Decl} {kind : Str} {k : String}
    {rows : U32 → Option env.Decl}
    (hnt : NameTablesOK pre.env) (hok : StoreOK pre.t.u.levels pre.t.scope) (hlw : LevelArenaWF pre.t.u.levels)
    (hinst : InstOK pre.t) (hE : EnvOK pre.t pre.env pre.context rows) (hroot : pre.root = false)
    (hk : d.kind = .Quot k) (hks : ∃ x, StdModel.strOfString k = Result.ok x)
    (hdead : ∀ j ∈ pre.jobs.val, j.context.live = false) (hF : M1InputFacts pre)
    (hcache : CachedContextOK post) (hdepOut : DepClosed post)
    (hc : parse.Input.commit_inner pre (.Other v) = Result.ok (.Ok (), post))
    (hlog : env.Environment.log_writes pre.env = Result.ok e)
    (hrec : parse.Input.record { pre with env := e } v = Result.ok (.Ok (), mid))
    (hqd : quotient.declare { pre with env := e } d kind = Result.ok (.Ok (), m1))
    (hfp : parse.Input.finish_package m1 (.Ok ()) = Result.ok (.Ok (), mid)) :
    M1InputFacts post := by
  obtain ⟨wl, rfl⟩ := log_writes_env hlog
  rcases commit_inner_frame hc with hct | ⟨v', self1, nodes, lv, e', self2, written, e1, t, hct, hck, hlw', hrec', htw,
    hrw, -, rfl⟩
  · unfold parse.Input.commit_term at hct; cases (Prod.mk.inj (Result.ok_injective hct)).1
  unfold parse.Input.commit_term at hct
  obtain ⟨hv, rfl⟩ := Prod.mk.inj (Result.ok_injective hct)
  cases hv
  rw [hlw'] at hlog
  cases Result.ok_injective hlog
  rw [hrec] at hrec'
  cases (Prod.mk.inj (Result.ok_injective hrec')).2
  have he1 := take_writes_env htw
  subst he1
  obtain ⟨-, hdc, hfl, hb, hdep, hlit, hj⟩ := hF
  -- the input with the write log open
  have hntA : NameTablesOK { pre.env with written := wl } := hnt.congr_get rfl rfl rfl (fun _ => rfl)
  have hEA : EnvOK pre.t { pre.env with written := wl } pre.context rows := hE.env_congr rfl rfl rfl rfl
  have hdcA : DeclsClosed pre.t { pre.env with written := wl } :=
    hdc.intern hnt hntA rfl (ArenaExtends.refl _) (ArenaExtends.refl _) ⟨le_rfl, fun _ _ => .inl rfl⟩
  have hlitA : LiteralAdmission ({ pre with env := { pre.env with written := wl } } : parse.Input) :=
    ⟨fun hf nm m => hlit.cached hf nm m, fun root nm hm hl => hlit.memo root nm hm hl⟩
  -- the primitive and its package
  obtain ⟨hdcQ, hdepQ, hlitQ⟩ := quotient_declsClosed (inp := { pre with env := { pre.env with written := wl } })
    hntA hok hlw hinst hEA hdcA hdep hlitA hroot hk hks hqd
  obtain ⟨hxQ, hokQ, hjobsQ⟩ := quotient_grows (inp := { pre with env := { pre.env with written := wl } })
    hntA hok hlw hinst hEA hroot hk hks hqd
  have hflQ := quotient_nameMapFlat (inp := { pre with env := { pre.env with written := wl } }) hntA hroot hqd
  obtain ⟨hdcM, -, hlitM⟩ := finish_package_facts hfp hdcQ hdepQ hlitQ
  obtain ⟨-, htF, heF, hjF, -⟩ := finish_package_ok hfp
  -- the rewind restores the input's cells
  have hn := checkpoint_nodes hok.terms.nodesWF hck
  obtain ⟨-, -, -, hcells⟩ := terms_rewind_nodes_ok hArc hok (by rw [htF]; exact hokQ) (by rw [htF]; exact hxQ) hn hrw
  have hxS : ArenaExtends t.scope.nodes mid.t.scope.nodes := fun i x h => by
    rw [hcells] at h
    rw [htF]
    exact hxQ i x h
  have hxP : ArenaExtends pre.t.scope.nodes t.scope.nodes := fun i x h => by rw [hcells]; exact h
  refine ⟨hcache, ?_, ?_, ?_, hdepOut, ?_, ?_⟩
  · have h1 : DeclsClosed t mid.env := hdcM.shrink hxS
    exact ⟨h1.partialShape, h1.consts, h1.blockMeta, h1.nat, h1.str⟩
  · change mid.env.name_map.flat = none
    rw [heF, hflQ]
    exact hfl
  · change mid.base_verdicts.2.contents.entries = []
    rw [finish_package_base hfp, (quotient_declare_outer_tables hqd).1.1.base]
    exact hb
  · exact LiteralAdmission.shrink (a := mid) hlitM hxS (fun u h => h) rfl (fun nm sp => sp)
  · refine hj.transport ?_ hxP hdead
    change mid.jobs = pre.jobs
    rw [hjF, hjobsQ]

end Layered.Check
