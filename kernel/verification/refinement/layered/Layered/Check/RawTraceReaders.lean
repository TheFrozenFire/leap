import Layered.Check.PoolGrowth
import Layered.Check.RawDecls
import Layered.Check.RawInstall
import Layered.Check.WorkerRetry
import Layered.Check.FlushOwner
import Layered.Check.FlushFields

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical
namespace Layered.Check

/-- The state read by the verifier and the dependency walk on the raw trace starting at Input.new. -/
structure RawTraceReaders (a : parse.Input) : Prop where
  plain : a.recording_deps = false
  base : HolderOK a.t a.env a.base_verdicts.1 a.base_verdicts.2
  resolved : KnownResolutions a.env a.context a.context.known
  closed : DeclsClosed a.t a.env
  literals : LiteralAdmission a
  dependencies : DepClosed a

theorem RawTraceReaders.of_new {threads inp} (call : parse.Input.new threads = Result.ok inp) : RawTraceReaders inp := by
  obtain ⟨_, plain, base, resolved, closed, literals, dependencies⟩ := raw_new_readers call
  exact ⟨plain, base, resolved, closed, literals, dependencies⟩

private theorem DepClosed.plain_grow {a b : parse.Input} (state : RawTraceReaders a)
    (nodes : ArenaExtends a.t.scope.nodes b.t.scope.nodes)
    (decl : ∀ n, Declared a n → Declared b n) (plain : b.recording_deps = false)
    (deps : b.dependencies = a.dependencies) : DepClosed b := by
  have old := state.dependencies
  simp only [DepClosed, state.plain, Bool.false_eq_true, ↓reduceIte] at old
  simp only [DepClosed, plain, Bool.false_eq_true, ↓reduceIte, deps]
  refine ⟨?_, ?_, old.tail⟩
  · intro u x mark cell
    obtain ⟨y, hit⟩ := (old.present u mark).resolve_left List.not_mem_nil
    cases Option.some.inj ((nodes _ _ hit).symm.trans cell)
    obtain ⟨consts, children⟩ := (old.closed u _ mark hit).resolve_left List.not_mem_nil
    exact .inr ⟨fun n mem => decl n (consts n mem), children⟩
  · intro u mark
    obtain ⟨y, hit⟩ := (old.present u mark).resolve_left List.not_mem_nil
    exact .inr ⟨y, nodes _ _ hit⟩

theorem RawTraceReaders.builder {a b : parse.Input} {ctx rows}
    (state : RawTraceReaders a) (env : EnvOK a.t a.env ctx rows) (out : EnvRows b.env rows)
    (views : b.views = a.views)
    (base : b.base_verdicts = a.base_verdicts) (plain : b.recording_deps = a.recording_deps)
    (flag : b.string_package = a.string_package) (deps : b.dependencies = a.dependencies)
    (context : b.context = a.context) (dead : a.context.live = false)
    (tables : NameTablesOK a.env) (tables' : NameTablesOK b.env) (rowsEq : b.env.decls = a.env.decls)
    (names : ArenaExtends a.env.names b.env.names) (keys : ArenaExtends a.env.name_keys b.env.name_keys)
    (grow : NamesGrow a.env b.env) (nodes : ArenaExtends a.t.scope.nodes b.t.scope.nodes)
    (levels : ArenaExtends a.t.u.levels b.t.u.levels) : RawTraceReaders b := by
  have plain' := plain.trans state.plain
  have deps' := DepClosed.plain_grow state nodes
    (fun _ hit => declared_of_rows out views hit (declared_rows env.table hit)) plain' deps
  refine ⟨plain', ?_, ?_, (state.closed.grow env nodes).intern tables tables' rowsEq names keys grow, ?_, deps'⟩
  · rw [base]
    exact state.base.grow nodes levels (.of_extends keys) (.of_extends names)
      (fun _ d hit => ⟨d, rowsEq ▸ hit, RowKept.refl d⟩)
  · rw [context]
    exact fun i text v ht hv => (resolve_dead _ _ _ _ dead).trans (state.resolved i text v ht hv)
  · exact raw_literals_grow state.plain plain' state.dependencies deps' state.literals nodes deps flag
      (fun nm mem => Spelled.intern tables tables' rowsEq names keys grow (strLit_fixed nm mem))

theorem RawTraceReaders.flush {a b : parse.Input} {ctx rows}
    (state : RawTraceReaders a) (env : EnvOK a.t a.env ctx rows)
    (tables : NameTablesOK a.env) (dead : a.context.live = false) (f : FlushOwnerFrame a b rows ctx)
    (base : b.base_verdicts = a.base_verdicts) (plain : b.recording_deps = a.recording_deps)
    (deps : b.dependencies = a.dependencies) (flag : b.string_package = a.string_package) : RawTraceReaders b := by
  have names := arenaExtends_of_cells f.names
  exact state.builder env f.envOK.table f.views base plain flag deps f.context dead tables
    (NameTablesOK.of_flush f.tables tables f.nameIntern f.keys) f.decls names (arenaExtends_of_cells f.keys)
    ⟨arenaLen_le_of_extends tables.1 f.envOK.namesWF names, fun _ q => .inl (by simp only [nameGet, f.nameMap])⟩
    (arenaExtends_of_cells f.nodes) (arenaExtends_of_cells f.levels)

theorem RawTraceReaders.install {a b : parse.Input} {d row : env.Decl} {value : Option U32} {th fp rows}
    (state : RawTraceReaders a) (store : StoreOK a.t.u.levels a.t.scope) (tables : NameTablesOK a.env)
    (env : EnvRows a.env rows) (safe : d.unsafe_ = false) (part : d.«partial» = false)
    (room : a.jobs.val.length + 1 < parse.BATCH.val)
    (call : parse.Input.install a d value th fp = Result.ok (.Ok (), b))
    (fresh : rows d.name = none) (out : EnvRows b.env (Function.update rows d.name (some row)))
    (ty : row.ty = d.ty) (rowKind : row.kind = d.kind) (rowPart : row.«partial» = false)
    (kind : d.kind = .Axiom ∨ (∃ v h, d.kind = .Definition v h ∧ value = some v) ∨ d.kind = .Opaque)
    (terms : b.t = a.t) (names : b.env.names = a.env.names) (keys : b.env.name_keys = a.env.name_keys)
    (map : b.env.name_map = a.env.name_map) (resolved : KnownResolutions b.env b.context b.context.known) :
    RawTraceReaders b := by
  obtain ⟨plain', base, deps', lit', literal⟩ := raw_install_readers safe part state.plain store tables env state.dependencies state.literals room call
  obtain ⟨typeDeps, valueDeps⟩ := install_footprint safe part store.terms.nodesWF state.dependencies call
  have roots : ∀ root ∈ declRoots row, root = d.ty ∨ value = some root := by
    intro root mem
    rcases kind with ax | ⟨v, h, defn, val⟩ | opaque_
    · exact .inl (by simpa [declRoots, ty, rowKind, ax] using mem)
    · have cases_ : root = d.ty ∨ root = v := by simpa [declRoots, ty, rowKind, defn] using mem
      exact cases_.imp_right (fun eq => val.trans (congrArg some eq.symm))
    · exact .inl (by simpa [declRoots, ty, rowKind, opaque_] using mem)
  have oldRows : RowsKept a.env b.env := by
    intro n old hit
    have oldAt := Result.ok_injective ((env.map n).symm.trans hit)
    have ne : n ≠ d.name := by rintro rfl; rw [fresh] at oldAt; cases oldAt
    exact ⟨old, by rw [out.map, Function.update_of_ne ne, oldAt], RowKept.refl old⟩
  refine ⟨plain', ?_, resolved, ?_, lit', deps'⟩
  · rw [terms, base]
    exact state.base.grow (.refl _) (.refl _) (keys ▸ IndexExtends.refl _) (names ▸ IndexExtends.refl _) oldRows
  · rw [terms]
    apply state.closed.install_plain env out fresh map keys rowPart
    · rw [rowKind]; rcases kind with ax | ⟨_, _, defn, _⟩ | opaque_ <;> simp [plainKind, *]
    · intro root mem n dep
      apply declared_rows env
      rcases roots root mem with rfl | hv
      · exact typeDeps n dep
      · exact valueDeps root hv n dep
    · intro root mem nm
      apply literal root _ nm
      rcases roots root mem with rfl | hv
      · exact List.mem_cons_self
      · simp [hv]

end Layered.Check
