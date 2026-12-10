import Layered.Check.RawReaders
import Layered.Check.NdjsonFootprint
import Layered.Check.DeclInsertDeps

/-! Literal checks for the type and body of a safe declaration installed on a raw input. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical
namespace Layered.Check

private theorem universe_reader_fields {a b root params nm}
    (call : parse.Input.check_universe_scope a root params nm = Result.ok (.Ok (), b)) :
    b.string_package = a.string_package ∧ b.base_verdicts = a.base_verdicts := by
  have within {i j : parse.Input} {root params flag} (h : parse.Input.params_within_fast i root params = Result.ok (flag, j)) :
      j.string_package = i.string_package ∧ j.base_verdicts = i.base_verdicts := by
    change (restoreUniverseScopeCaches i j).string_package = _ ∧ (restoreUniverseScopeCaches i j).base_verdicts = _
    rw [params_within_fast_frame h]
    exact ⟨rfl, rfl⟩
  unfold parse.Input.check_universe_scope at call
  unwind call using [within]
  all_goals first
    | (simp at call; done)
    | (cases (Prod.mk.inj (Result.ok_injective call)).1; done)
    | (cases Result.ok_injective call; clear_steps; simp_all only [and_self])

private theorem literal_tables {a b} (plain : a.recording_deps = false) (eq : DepTablesEq b a)
    (flag : b.string_package = a.string_package) (lit : LiteralAdmission a) : LiteralAdmission b := by
  obtain ⟨ht, he, _, hr, _, hd⟩ := eq
  refine ⟨fun h => he ▸ lit.cached (flag ▸ h), fun root nm marked literal => ?_⟩
  apply he ▸ lit.memo root nm _ (ht ▸ literal)
  simpa only [DepMarked, hr, plain, Bool.false_eq_true, ↓reduceIte, hd] using marked

private def RawCore (a b : parse.Input) : Prop := a.t = b.t ∧ a.env = b.env ∧ a.jobs = b.jobs

private theorem RawCore.ofInstall {a b} (core : InputInstallCoreEq a b) : RawCore a b := by
  sorry

private theorem RawCore.trans {a b c} (ab : RawCore a b) (bc : RawCore b c) : RawCore a c :=
  ⟨ab.1.trans bc.1, ab.2.1.trans bc.2.1, ab.2.2.trans bc.2.2⟩

/-- After each dependency check, the expression arena, name table and base are still those of the original input. -/
private structure RawChecked (a b : parse.Input) : Prop where
  core : RawCore b a
  plain : b.recording_deps = false
  base : b.base_verdicts = a.base_verdicts
  closed : DepClosed b
  literals : LiteralAdmission b

private theorem RawChecked.dep {a b c root} (start : RawChecked a b) (tables : NameTablesOK a.env)
    (wf : TermStoreWF a.t.scope) (call : parse.Input.check_dependencies b root = Result.ok (.Ok (), c)) :
    RawChecked a c ∧ ∀ nm, LiteralAt (termCell a.t.scope) root nm → Spelled a.env nm := by
  have wf' := start.core.1 ▸ wf
  obtain ⟨_, _, _, mode, closed, _⟩ := dep_ok wf' start.closed call
  obtain ⟨base, lit, roots⟩ := plain_dependencies_literals start.plain (start.core.2.1 ▸ tables) wf' start.closed start.literals call
  exact ⟨⟨(RawCore.ofInstall (check_dependencies_install_core call)).trans start.core, mode.trans start.plain,
    base.trans start.base, closed, lit⟩, fun nm h => start.core.2.1 ▸ roots nm (start.core.1 ▸ h)⟩

private theorem RawChecked.scope {a b c root params nm} (start : RawChecked a b)
    (call : parse.Input.check_universe_scope b root params nm = Result.ok (.Ok (), c)) : RawChecked a c := by
  have eq := universe_scope_tables call
  obtain ⟨flag, base⟩ := universe_reader_fields call
  exact ⟨(RawCore.ofInstall (check_universe_scope_install_core call)).trans start.core, eq.2.2.2.1.trans start.plain,
    base.trans start.base, start.closed.tables eq, literal_tables start.plain eq flag start.literals⟩


private theorem RawChecked.tables {a b c} (start : RawChecked a b) (core : RawCore c b)
    (tables : DepTablesEq c b) (flag : c.string_package = b.string_package)
    (base : c.base_verdicts = b.base_verdicts) : RawChecked a c :=
  ⟨core.trans start.core, tables.2.2.2.1.trans start.plain, base.trans start.base,
    start.closed.tables tables, literal_tables start.plain tables flag start.literals⟩

private theorem RawChecked.fingerprint {a b c e r} (start : RawChecked a b)
    (call : declaration.identical.fingerprint_of b e = Result.ok (r, c)) : RawChecked a c := by
  unfold declaration.identical.fingerprint_of at call
  unwind call
  all_goals cases Result.ok_injective call; exact start.tables ⟨rfl, rfl, rfl⟩ (DepTablesEq.refl _) rfl rfl

private theorem Spelled.insert {a b rows d nm} (env : EnvRows a rows)
    (call : Kernel.env.Environment.insert a d = Result.ok (.Ok (), b)) (sp : Spelled a nm) : Spelled b nm := by
  obtain ⟨n, x, lookup, denotes, row⟩ := sp
  obtain ⟨fresh, env', _, names, keys, _⟩ := env_insert_rows env call
  have found := Result.ok_injective ((env.map n).symm.trans row)
  have different : n ≠ d.name := by rintro rfl; rw [fresh] at found; cases found
  exact ⟨n, x, by simpa only [nameGet, names] using lookup, keys ▸ denotes, by
    rw [env'.map, Function.update_of_ne different, found]⟩

/-- A safe raw install checks any literal underneath its type and its value, preserves the cached literal receipts and carries the base verdicts to its result. -/
theorem raw_install_readers {a b : parse.Input} {d : env.Decl} {value : Option U32} {th fp rows}
    (safe : d.unsafe_ = false) (part : d.«partial» = false) (plain : a.recording_deps = false)
    (store : StoreOK a.t.u.levels a.t.scope) (tables : NameTablesOK a.env) (env : EnvRows a.env rows)
    (closed : DepClosed a) (lit : LiteralAdmission a)
    (call : parse.Input.install a d value th fp = Result.ok (.Ok (), b)) :
    b.recording_deps = false ∧ b.base_verdicts = a.base_verdicts ∧ DepClosed b ∧ LiteralAdmission b ∧
    ∀ root ∈ d.ty :: value.toList, ∀ nm, LiteralAt (termCell a.t.scope) root nm → Spelled a.env nm := by
  sorry

end Layered.Check
