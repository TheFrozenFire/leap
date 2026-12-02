import Layered.Check.NdjsonBuilders

/-!
# NDJSON Fast Lines (`parse.rs:649-744`)

`fast_line` commits the common layouts of application, binder, constant and name lines directly. It
looks the children up densely, checks that the line's index is the next dense one, builds the node with
`import_compound` or `import_node` (or interns the name) and pushes the handle onto the dense part of
the map. Every other line is left alone. So a fast line keeps the invariants a builder record keeps.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

/-- What a fast line keeps: the input changes only in its terms, environment, name and expression maps
and the copy-component flag of its views, and the invariants hold. -/
abbrev FastLinePost (inp inp' : parse.Input) (ctx : synthetic.Context) (rows : U32 → Option env.Decl) : Prop :=
  (∃ (tt : term.Terms) (ev : env.Environment) (nm xm : parse.IndexMap) (b : Bool),
    inp' = { inp with t := tt, env := ev, exprs := xm, names := nm, views := { inp.views with read_copy_component := b } }) ∧
  StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
  NameTablesOK inp'.env ∧ EnvOK inp'.t inp'.env ctx rows ∧ IngestTablesOK inp' ∧
  ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
  DeclsKept inp.env inp'.env ∧ NamesKeep inp.env inp'.env

section
variable {inp : parse.Input} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
  (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
  (hnt : NameTablesOK inp.env) (hE : EnvOK inp.t inp.env ctx rows) (hT : IngestTablesOK inp)
include hok hlw hinst hnt hE hT

theorem fastLinePost_refl : FastLinePost inp inp ctx rows :=
  ⟨⟨inp.t, inp.env, inp.names, inp.exprs, inp.views.read_copy_component, rfl⟩, hok, hlw, hinst, hnt, hE, hT,
    ArenaExtends.refl _, ArenaExtends.refl _, DeclsKept.refl _, NamesKeep.refl _⟩

/-- A node imported over handles of the expression map, pushed onto its dense part. -/
theorem fast_node_leaf {n : expr_ast.Node} {r : RawTerm} {e : U32} {t' : term.Terms} {d : alloc.vec.Vec U32}
    (hr : RawOfNode (arenaCell inp.t.scope.nodes) n r) (hf : r.freeBound = 0)
    (himp : term.Terms.import_node inp.t n = ok (e, t') ∨ term.Terms.import_compound inp.t n = ok (e, t'))
    (hp : alloc.vec.Vec.push inp.exprs.dense e = ok d) :
    FastLinePost inp { inp with t := t', exprs := { inp.exprs with dense := d } } ctx rows := by
  obtain ⟨hsc, hok', hxN, hxM, hden⟩ : t' = { inp.t with scope := t'.scope } ∧ StoreOK t'.u.levels t'.scope ∧
      ArenaExtends inp.t.scope.nodes t'.scope.nodes ∧ ArenaExtends inp.t.scope.«meta» t'.scope.«meta» ∧
      RawTermDenotes (arenaCell t'.scope.nodes) e r := by
    rcases himp with himp | himp
    · exact terms_import_node_store_ok hok hr himp
    · exact terms_import_compound_store_ok hok hr hf himp
  have hu : t'.u = inp.t.u := by rw [hsc]
  have hinst' : InstOK t' := by
    obtain ⟨vals, hv, hc⟩ := hinst
    refine ⟨vals, ?_, ?_⟩
    · rw [hsc]; exact hv
    · rw [hsc]; exact hc.mono hxN (ArenaExtends.refl _)
  refine ⟨⟨t', inp.env, inp.names, _, inp.views.read_copy_component, rfl⟩, hok', by rw [hu]; exact hlw, hinst', hnt,
    hE.grow hxN hlw.mem (by rw [hu]; exact hlw.mem) (by rw [hu]; exact ArenaExtends.refl _),
    ⟨hT.1, hT.2.1.mono fun _ ⟨u, hc⟩ => ⟨u, by rw [hu]; exact hc⟩,
      indexMap_push_ok (hT.2.2.mono fun _ ⟨raw, hraw, h0⟩ => ⟨raw, hraw.mono hxN, h0⟩) ⟨r, hden, hf⟩ hp⟩,
    hxN, by rw [hu]; exact ArenaExtends.refl _, DeclsKept.refl _, NamesKeep.refl _⟩

/-- A string name interned under a prefix, pushed onto the dense part of the name map. -/
theorem fast_str_name_leaf {self1 : parse.Input} {pre n : U32} {part : Str} {e : env.Environment}
    {d : alloc.vec.Vec U32}
    (hs1 : parse.views.Input.read_name_part inp part = ok self1)
    (hs : env.Environment.str_name self1.env pre part = ok (n, e))
    (hp : alloc.vec.Vec.push self1.names.dense n = ok d) :
    FastLinePost inp { self1 with env := e, names := { self1.names with dense := d } } ctx rows := by
  have hself1 : ∃ b, self1 = { inp with views := { inp.views with read_copy_component := b } } := by
    unfold parse.views.Input.read_name_part at hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    split at hs1
    · obtain ⟨c, -, hs1⟩ := bind_eq_ok hs1
      split at hs1
      · cases Result.ok_injective hs1; exact ⟨true, rfl⟩
      · cases Result.ok_injective hs1; exact ⟨inp.views.read_copy_component, rfl⟩
    · cases Result.ok_injective hs1; exact ⟨inp.views.read_copy_component, rfl⟩
  obtain ⟨bv, rfl⟩ := hself1
  obtain ⟨hnt', _, hcell, hxk⟩ := str_name_tables hnt hs
  obtain ⟨hk, hg, hkeep, hc⟩ := str_name_interns hs
  exact ⟨⟨inp.t, e, _, inp.exprs, bv, rfl⟩, hok, hlw, hinst, hnt', hE.intern hk hg hkeep hc,
    ⟨indexMap_push_ok (hT.1.mono fun _ hv => hv.mono hxk) ⟨_, hcell⟩ hp, hT.2.1, hT.2.2⟩,
    ArenaExtends.refl _, ArenaExtends.refl _, hk, hkeep⟩

/-- A numeric name interned under a prefix, pushed onto the dense part of the name map. -/
theorem fast_num_name_leaf {pre n : U32} {i : num_bigint.biguint.BigUint} {e : env.Environment}
    {d : alloc.vec.Vec U32}
    (hs : env.Environment.num_name inp.env pre i = ok (n, e))
    (hp : alloc.vec.Vec.push inp.names.dense n = ok d) :
    FastLinePost inp { inp with env := e, names := { inp.names with dense := d } } ctx rows := by
  unfold env.Environment.num_name at hs
  obtain ⟨hnt', _, hcell, hxk⟩ := intern_name_tables hnt hs
  have hk := intern_name_kept hs
  have hg := intern_name_grow hs
  have hkeep := intern_name_keep hs
  have hc := intern_name_cells hs
  exact ⟨⟨inp.t, e, _, inp.exprs, inp.views.read_copy_component, rfl⟩, hok, hlw, hinst, hnt',
    hE.intern hk hg hkeep hc,
    ⟨indexMap_push_ok (hT.1.mono fun _ hv => hv.mono hxk) ⟨_, hcell⟩ hp, hT.2.1, hT.2.2⟩,
    ArenaExtends.refl _, ArenaExtends.refl _, hk, hkeep⟩

end

#print axioms fast_node_leaf
#print axioms fast_str_name_leaf
#print axioms fast_num_name_leaf

end Layered.Check
