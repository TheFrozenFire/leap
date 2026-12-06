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

private theorem RawCore.ofInstall {a b} (core : InputInstallCoreEq a b) : RawCore a b :=
  ⟨core.1, core.2.1, core.2.2.2.2.2.2.2.1⟩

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
    (wf : InMemoryArenaWF a.t.scope.nodes) (call : parse.Input.check_dependencies b root = Result.ok (.Ok (), c)) :
    RawChecked a c ∧ ∀ nm, LiteralAt (arenaCell a.t.scope.nodes) root nm → Spelled a.env nm := by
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

/-- A safe raw install with room in the queue checks any literal underneath its type and its value, preserves the cached literal receipts and carries the base verdicts to its result. -/
theorem raw_install_readers {a b : parse.Input} {d : env.Decl} {value : Option U32} {th fp rows}
    (safe : d.unsafe_ = false) (part : d.«partial» = false) (plain : a.recording_deps = false)
    (store : StoreOK a.t.u.levels a.t.scope) (tables : NameTablesOK a.env) (env : EnvRows a.env rows)
    (closed : DepClosed a) (lit : LiteralAdmission a) (room : a.jobs.val.length + 1 < parse.BATCH.val)
    (call : parse.Input.install a d value th fp = Result.ok (.Ok (), b)) :
    b.recording_deps = false ∧ b.base_verdicts = a.base_verdicts ∧ DepClosed b ∧ LiteralAdmission b ∧
    ∀ root ∈ d.ty :: value.toList, ∀ nm, LiteralAt (arenaCell a.t.scope.nodes) root nm → Spelled a.env nm := by
  let roots := fun (e : U32) => ∀ nm, LiteralAt (arenaCell a.t.scope.nodes) e nm → Spelled a.env nm
  have init : RawChecked a a := ⟨⟨rfl, rfl, rfl⟩, plain, rfl, closed, lit⟩
  unfold parse.Input.install at call
  obtain ⟨r0, _, call⟩ := bind_eq_ok call
  cases r0
  case Err => cases (Prod.mk.inj (Result.ok_injective call)).1
  obtain ⟨b0, _, call⟩ := bind_eq_ok call
  cases b0
  case true =>
    simp only [↓reduceIte] at call
    iterate 8 obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases (Prod.mk.inj (Result.ok_injective call)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at call
  obtain ⟨b1, _, call⟩ := bind_eq_ok call
  cases b1
  case true =>
    simp only [↓reduceIte] at call
    iterate 8 obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases (Prod.mk.inj (Result.ok_injective call)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at call
  obtain ⟨r1, _, call⟩ := bind_eq_ok call
  cases r1
  case Err => cases (Prod.mk.inj (Result.ok_injective call)).1
  obtain ⟨sVal, hsVal, call⟩ := bind_eq_ok call
  cases sVal
  case inr p =>
    have hp1 := (Prod.mk.inj (Result.ok_injective call)).1
    have hErr : ∃ e, p.1 = .Err e := by
      cases value with
      | none => cases Result.ok_injective hsVal
      | some v =>
        obtain ⟨r2, _, hsVal⟩ := bind_eq_ok hsVal
        cases r2 with
        | Ok _ => cases Result.ok_injective hsVal
        | Err e => cases Sum.inr.inj (Result.ok_injective hsVal); exact ⟨e, rfl⟩
    obtain ⟨_, he⟩ := hErr
    rw [he] at hp1
    cases hp1
  rename_i value1
  have hv1 : value1 = value := by
    cases value with
    | none => exact (Sum.inl.inj (Result.ok_injective hsVal)).symm
    | some v =>
      obtain ⟨r2, _, hsVal⟩ := bind_eq_ok hsVal
      cases r2 with
      | Ok _ => exact (Sum.inl.inj (Result.ok_injective hsVal)).symm
      | Err _ => cases Result.ok_injective hsVal
  obtain ⟨unint, hun, call⟩ := bind_eq_ok call
  have hun' : unint = false := by
    rw [safe, part] at hun
    simp only [Bool.false_eq_true, ↓reduceIte] at hun
    exact (Result.ok_injective hun).symm
  subst hun'
  obtain ⟨s1, hs1, call⟩ := bind_eq_ok call
  simp only [Bool.false_eq_true, ↓reduceIte] at hs1
  cases s1
  case inr p =>
    exfalso
    have hp1 := (Prod.mk.inj (Result.ok_injective call)).1
    unwind hs1
    all_goals first
      | (simp at hs1; done)
      | (cases Result.ok_injective hs1; done)
      | (have h0 := Sum.inr.inj (Result.ok_injective hs1); rw [← h0] at hp1; cases hp1)
  rename_i tup
  obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
  have hs2e : s2 = .inl tup := by cases s2 <;> exact Result.ok_injective hs1
  subst hs2e
  simp only [plain, Bool.false_eq_true, ↓reduceIte] at hs2
  obtain ⟨mid, kind, v⟩ := tup
  have checked : RawChecked a mid ∧ ∀ root ∈ d.ty :: value.toList, roots root := by
    obtain ⟨⟨r, first⟩, dep, hs2⟩ := bind_eq_ok hs2
    cases r
    case Err => cases Result.ok_injective hs2
    obtain ⟨c1, ty⟩ := init.dep tables store.terms.nodesWF dep
    obtain ⟨⟨r, second⟩, scope, hs2⟩ := bind_eq_ok hs2
    cases r
    case Err => cases Result.ok_injective hs2
    have c2 := c1.scope scope
    subst value1
    cases value with
    | none => cases Result.ok_injective hs2; exact ⟨c2, fun e he => by cases List.mem_singleton.mp he; exact ty⟩
    | some val =>
      obtain ⟨⟨r, third⟩, dep, hs2⟩ := bind_eq_ok hs2
      cases r
      case Err => cases Result.ok_injective hs2
      obtain ⟨c3, body⟩ := c2.dep tables store.terms.nodesWF dep
      have allRoots : ∀ root ∈ d.ty :: (some val).toList, roots root := by
        intro root mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ty
        · cases List.mem_singleton.mp mem; exact body
      obtain ⟨⟨k, scopeBody⟩, _, hs2⟩ := bind_eq_ok hs2
      cases scopeBody with
      | true =>
        obtain ⟨⟨r, fourth⟩, scope, hs2⟩ := bind_eq_ok hs2
        cases r
        case Err => cases Result.ok_injective hs2
        cases Result.ok_injective hs2
        exact ⟨c3.scope scope, allRoots⟩
      | false => cases Result.ok_injective hs2; exact ⟨c3, allRoots⟩
  obtain ⟨read, support⟩ := checked
  dsimp only at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨ret, fingerprint, call⟩ := bind_eq_ok call
  cases ret with
  | inr err =>
    exfalso
    have acceptance := (Prod.mk.inj (Result.ok_injective call)).1
    unwind fingerprint
    all_goals first
      | (simp at fingerprint; done)
      | (cases Result.ok_injective fingerprint; done)
      | (have e := Sum.inr.inj (Result.ok_injective fingerprint); rw [← e] at acceptance; cases acceptance)
  | inl pair =>
  obtain ⟨fingerprinted, identity⟩ := pair
  have reads : RawChecked a fingerprinted := by
    unwind fingerprint
    all_goals first
      | (simp at fingerprint; done)
      | (cases Result.ok_injective fingerprint; first | exact read | exact read.fingerprint ‹_›)
  dsimp only at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨deps, dg, call⟩ := bind_eq_ok call
  simp only [reads.plain, Bool.false_eq_true, ↓reduceIte] at dg
  cases Result.ok_injective dg
  obtain ⟨decl, hd, call⟩ := bind_eq_ok call
  obtain ⟨⟨ctx, captured⟩, capture, call⟩ := bind_eq_ok call
  obtain ⟨shape, _⟩ := input_context_progress capture
  have rc : RawChecked a captured := by
    apply reads.tables
    · rw [shape]; exact ⟨rfl,rfl,rfl⟩
    · rw [shape]; exact DepTablesEq.refl _
    · rw [shape]
    · rw [shape]
  obtain ⟨arc, clone, call⟩ := bind_eq_ok call
  obtain ⟨⟨r, installed⟩, ins, call⟩ := bind_eq_ok call
  cases r
  case Err => cases (Prod.mk.inj (Result.ok_injective call)).1
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨jobs, push, call⟩ := bind_eq_ok call
  have out : ∃ n, b = { captured with env := installed, count := n, jobs := jobs } := by
    cases defer : captured.defer_submit <;> simp only [defer, Bool.false_eq_true, ↓reduceIte] at call
    · split at call
      · have size := Layered.Nbe.vec_push push
        have n : jobs.val.length = a.jobs.val.length + 1 := by rw [size, List.length_append, rc.core.2.2]; rfl
        rename_i ge
        have limit : parse.BATCH.val ≤ jobs.val.length := by simpa [alloc.vec.Vec.len] using ge
        omega
      · obtain ⟨n, _, call⟩ := bind_eq_ok call
        exact ⟨n, (Prod.mk.inj (Result.ok_injective call)).2.symm⟩
    · obtain ⟨n, _, call⟩ := bind_eq_ok call
      exact ⟨n, (Prod.mk.inj (Result.ok_injective call)).2.symm⟩
  obtain ⟨n, rfl⟩ := out
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.clone] at hd clone
  cases Result.ok_injective hd
  cases Result.ok_injective clone
  have insert := insert_arc_new ins
  have er : EnvRows captured.env rows := rc.core.2.1 ▸ env
  let out := { captured with env := installed, count := n, jobs := jobs }
  have closed' : DepClosed out := rc.closed.grow (rc.core.1 ▸ store) (.refl _)
    (declared_insert er rfl insert) rfl rfl rfl
  exact ⟨rc.plain, rc.base, closed', raw_literals_grow rc.plain rc.plain rc.closed closed' rc.literals
    (.refl _) rfl rfl (fun _ _ sp => Spelled.insert er insert sp), support⟩

end Layered.Check
