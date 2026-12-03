import Layered.Check.NdjsonFastLine
import Layered.Check.NdjsonInstall

/-!
# Reading an NDJSON Stream (`parse.rs:488-603`)

`read_inner` runs `ingest::lines` over the stream with a closure whose state is the number of the last
line, the input and the JSON scratch document. `ingest::lines` is external; on success it fed the closure
the lines `1, …, k` in order, each accepted, and handed back the last state (`IngestLinesLaw`). So every
invariant the closure's step keeps holds of the input `read_inner` continues with.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

/-- The state of the closure of `read_inner`: the number of the last line, the input and the JSON scratch
document (`Types.lean:3592`). -/
abbrev ReadState := U64 × parse.Input × json.Document

/-- One accepted line of the closure of `read_inner` (`parse.rs:584-604`). -/
def ReadLineStep {T0 : Type} (inst : alloc.io.read.Read T0) (s s' : ReadState)
    (n : U64) : Prop :=
  ∃ (line : Slice U8) (len : Usize)
    (b0 b1 b2 : ReadState → ReadState),
    parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
      inst s (n, line) = Result.ok (.Ok len, s', b0, b1, b2)

/-- The closure of `read_inner` accepted the lines `1, …, k` from `s₀` to `s`. -/
inductive LinesRun {T0 : Type} (inst : alloc.io.read.Read T0) (s₀ : ReadState) :
    Nat → ReadState → Prop
  | nil : LinesRun inst s₀ 0 s₀
  | step {k : Nat} {s s' : ReadState} {n : U64} :
      LinesRun inst s₀ k s → n.val = k + 1 → ReadLineStep inst s s' n → LinesRun inst s₀ (k + 1) s'

/-- `ingest::lines` (`ingest.rs:363-397`) on success fed the closure the lines `1, …, k` in order, each
accepted, and hands back the last state: its line number, input and document. -/
def IngestLinesLaw : Prop :=
  ∀ {T0 : Type} (inst : alloc.io.read.Read T0) (input : T0) (s₀ c c₁ c₂ : ReadState),
    ingest.linesT0read_innerclosure inst inst input s₀ = Result.ok (.Ok (), c, c₁, c₂) →
    ∃ k s, LinesRun inst s₀ k s ∧ c.1 = s.1 ∧ c₁.2.1 = s.2.1 ∧ c₂.2.2 = s.2.2

/-- An invariant of the states that every accepted line keeps holds after the run. -/
theorem LinesRun.inv {T0 : Type} {inst : alloc.io.read.Read T0} {s₀ s : ReadState}
    {k : Nat} {P : Nat → ReadState → Prop}
    (hstep : ∀ k s s' n, n.val = k + 1 → P k s → ReadLineStep inst s s' n → P (k + 1) s')
    (h : LinesRun inst s₀ k s) (h₀ : P 0 s₀) : P k s := by
  induction h with
  | nil => exact h₀
  | step _ hn hs ih => exact hstep _ _ _ _ hn ih hs

/-- The state after an accepted line carries its number. -/
theorem ReadLineStep.line_no {T0 : Type} {inst : alloc.io.read.Read T0} {s s' : ReadState}
    {n : U64} (h : ReadLineStep inst s s' n) : s'.1 = n := by
  obtain ⟨line, len, b0, b1, b2, h⟩ := h
  unfold parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
    at h
  obtain ⟨i, i1, d⟩ := s
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  split at h
  · obtain ⟨⟨o, i2⟩, -, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases o with
    | some len' =>
      cases Result.ok_injective h
      rfl
    | none =>
      simp only at h
      split at h
      · obtain ⟨o1, -, h⟩ := bind_eq_ok h
        cases o1 with
        | none =>
          simp only at h
          iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
          iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
          cases (Prod.mk.inj (Result.ok_injective h)).2
          rfl
        | some t =>
          obtain ⟨d1, value, thm, len'⟩ := t
          simp only at h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
          cases (Prod.mk.inj (Result.ok_injective h)).2
          rfl
      · iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
        iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).2
        rfl
  · iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
    iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).2
    rfl

#print axioms ReadLineStep.line_no

theorem result_map_ok {T E U F : Type} {inst : core.ops.function.FnOnce F T U} {r : core.result.Result T E} {f : F}
    {y : U} (h : core.result.Result.map inst r f = Result.ok (.Ok y)) : ∃ x, r = .Ok x := by
  cases r with
  | Err e => cases Result.ok_injective h
  | Ok x => exact ⟨x, rfl⟩

theorem result_map_err_ok {T E F O : Type} {inst : core.ops.function.FnOnce O E F} {r : core.result.Result T E}
    {f : O} {y : T} (h : core.result.Result.map_err inst r f = Result.ok (.Ok y)) : r = .Ok y := by
  cases r with
  | Ok v => cases Result.ok_injective h; rfl
  | Err e =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h

set_option hygiene false in
/-- The tail of a line the closure hands to `general_line` or `declaration`: the result was accepted. -/
local macro "accepted_tail" : tactic => `(tactic| (
  obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
  obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
  obtain ⟨hr2e, hs'⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨rfl, -⟩ := Prod.mk.inj hs'
  subst hr2e
  have hr1e := result_map_err_ok hr2
  subst hr1e
  obtain ⟨x, rfl⟩ := result_map_ok hr1))

/-- An accepted line (`parse.rs:584-604`): past the first line, a fast line, a fast declaration
installed by `declaration`, or a general line; the first line is a general line. -/
theorem readLineStep_cases {T0 : Type} {inst : alloc.io.read.Read T0} {s s' : ReadState} {n : U64}
    (h : ReadLineStep inst s s' n) :
    ∃ line : Slice U8,
      (n > 1#u64 ∧ ∃ (len : Usize), parse.Input.fast_line s.2.1 line = Result.ok (some len, s'.2.1) ∧ s'.2.2 = s.2.2) ∨
      (n > 1#u64 ∧ ∃ (i2 : parse.Input) (d : env.Decl) (value : U32) (thm : Bool) (len : Usize),
        parse.Input.fast_line s.2.1 line = Result.ok (none, i2) ∧ i2.clique = none ∧
        parse.Input.fast_declaration i2 line = Result.ok (some (d, value, thm, len)) ∧
        parse.Input.declaration i2 d (some value) thm = Result.ok (.Ok (), s'.2.1) ∧ s'.2.2 = s.2.2) ∨
      (n > 1#u64 ∧ ∃ (i2 : parse.Input) (line' : Slice U8),
        parse.Input.fast_line s.2.1 line = Result.ok (none, i2) ∧
        parse.Input.general_line i2 s.2.2 false line' = Result.ok (.Ok (), s'.2.1, s'.2.2)) ∨
      (¬ n > 1#u64 ∧ ∃ line' : Slice U8,
        parse.Input.general_line s.2.1 s.2.2 (decide (n = 1#u64)) line' = Result.ok (.Ok (), s'.2.1, s'.2.2)) := by
  obtain ⟨line, len, b0, b1, b2, h⟩ := h
  refine ⟨line, ?_⟩
  unfold parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
    at h
  obtain ⟨i, i1, d⟩ := s
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  split at h
  · rename_i hgt
    obtain ⟨⟨o, i2⟩, hfl, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases o with
    | some len' =>
      simp only at h
      obtain ⟨hl, hs'⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨rfl, -⟩ := Prod.mk.inj hs'
      cases hl
      exact .inl ⟨hgt, len, hfl, rfl⟩
    | none =>
      simp only at h
      split at h
      · rename_i hcl
        obtain ⟨o1, hfd, h⟩ := bind_eq_ok h
        cases o1 with
        | none =>
          simp only at h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨line', -, h⟩ := bind_eq_ok h
          obtain ⟨⟨r, i4, d1⟩, hgl, h⟩ := bind_eq_ok h
          accepted_tail
          have hfirst : decide (n = 1#u64) = false := by
            simp only [decide_eq_false_iff_not]
            intro he
            subst he
            exact absurd hgt (by decide)
          rw [hfirst] at hgl
          exact .inr (.inr (.inl ⟨hgt, i2, line', hfl, hgl⟩))
        | some t =>
          obtain ⟨d1, value, thm, len'⟩ := t
          simp only at h
          obtain ⟨⟨r, i3⟩, hdecl, h⟩ := bind_eq_ok h
          accepted_tail
          have hcl' : i2.clique = none := by
            simpa [core.option.Option.is_none] using hcl
          exact .inr (.inl ⟨hgt, i2, d1, value, thm, len', hfl, hcl', hfd, hdecl, rfl⟩)
      · obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨line', -, h⟩ := bind_eq_ok h
        obtain ⟨⟨r, i4, d1⟩, hgl, h⟩ := bind_eq_ok h
        accepted_tail
        have hfirst : decide (n = 1#u64) = false := by
          simp only [decide_eq_false_iff_not]
          intro he
          subst he
          exact absurd hgt (by decide)
        rw [hfirst] at hgl
        exact .inr (.inr (.inl ⟨hgt, i2, line', hfl, hgl⟩))
  · rename_i hle
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨line', -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, i3, d1⟩, hgl, h⟩ := bind_eq_ok h
    accepted_tail
    exact .inr (.inr (.inr ⟨hle, line', hgl⟩))

#print axioms readLineStep_cases

/-- An accepted `commit` (`parse.rs:620-624`) found the transaction ready and committed the record with
`commit_inner`. -/
theorem commit_accepted {self out : parse.Input} {record : ingest.Record}
    (h : parse.Input.commit self record = Result.ok (.Ok (), out)) :
    self.transaction_failed = false ∧ parse.Input.commit_inner self record = Result.ok (.Ok (), out) := by
  unfold parse.Input.commit at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  unfold parse.transaction.Input.transaction_ready at hr
  cases r with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u =>
    have hf : self.transaction_failed = false := by
      cases hfl : self.transaction_failed
      · rfl
      · simp only [hfl, ↓reduceIte] at hr
        obtain ⟨_, -, hr⟩ := bind_eq_ok hr
        cases Result.ok_injective hr
    refine ⟨hf, ?_⟩
    simp only at h
    obtain ⟨⟨res, self1⟩, hci, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    unfold parse.transaction.Input.transaction_result at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases res with
    | Err e =>
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases (Prod.mk.inj (Result.ok_injective h)).1
      · simp only [↓reduceIte] at h
        cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok v =>
      cases v
      have hb' : b = false := by
        simpa [core.result.Result.is_err] using (Result.ok_injective hb).symm
      subst hb'
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact hci

/-- An accepted general line (`parse.rs:662-675`): the first line is metadata, which leaves the input
alone; every later line is a record the input commits. -/
theorem general_line_accepted {inp inp' : parse.Input} {doc doc' : json.Document} {first : Bool} {line : Slice U8}
    (h : parse.Input.general_line inp doc first line = Result.ok (.Ok (), inp', doc')) :
    (first = true ∧ inp' = inp) ∨
      (first = false ∧ ∃ record, parse.Input.commit inp record = Result.ok (.Ok (), inp')) := by
  unfold parse.Input.general_line at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  obtain ⟨r1, -, h⟩ := bind_eq_ok h
  cases r1 with
  | Err e =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val =>
    obtain ⟨⟨r2, doc1⟩, -, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r2 with
    | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val1 =>
      simp only at h
      cases first with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨-, hrest⟩ := Prod.mk.inj (Result.ok_injective h)
        exact .inl ⟨rfl, (Prod.mk.inj hrest).1.symm⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨⟨r3, self1⟩, hc, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        obtain ⟨hr3, hrest⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨rfl, -⟩ := Prod.mk.inj hrest
        subst hr3
        exact .inr ⟨rfl, val1, hc⟩

#print axioms commit_accepted
#print axioms general_line_accepted

/-- An accepted `commit_term` (`parse.rs:681-694`): a name, universe or expression record is built in place;
any other record is handed on unchanged. -/
theorem commit_term_accepted {self self1 : parse.Input} {record : ingest.Record} {o : Option json.Value}
    (h : parse.Input.commit_term self record = Result.ok (.Ok o, self1)) :
    (∃ id pre part, record = .Name id pre part ∧ o = none ∧
      parse.Input.name_record self id pre part = Result.ok (.Ok (), self1)) ∨
    (∃ id lv, record = .Level id lv ∧ o = none ∧ parse.Input.level_record self id lv = Result.ok (.Ok (), self1)) ∨
    (∃ id ex, record = .Expr id ex ∧ o = none ∧ parse.Input.expr_record self id ex = Result.ok (.Ok (), self1)) ∨
    (∃ v, record = .Other v ∧ o = some v ∧ self1 = self) := by
  unfold parse.Input.commit_term at h
  cases record with
  | Name id pre part =>
    obtain ⟨⟨r, s1⟩, h1, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok u =>
      obtain ⟨ho, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases ho
      exact .inl ⟨id, pre, part, rfl, rfl, h1⟩
  | Level id lv =>
    obtain ⟨⟨r, s1⟩, h1, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok u =>
      obtain ⟨ho, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases ho
      exact .inr (.inl ⟨id, lv, rfl, rfl, h1⟩)
  | Expr id ex =>
    obtain ⟨⟨r, s1⟩, h1, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok u =>
      obtain ⟨ho, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases ho
      exact .inr (.inr (.inl ⟨id, ex, rfl, rfl, h1⟩))
  | Other v =>
    obtain ⟨ho, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases ho
    exact .inr (.inr (.inr ⟨v, rfl, rfl, rfl⟩))

#print axioms commit_term_accepted

/-- The physical invariant of the input while a stream is read: the term store, the universe arena, the
name tables, the environment over the input's context with rows `rows`, and the ingest index maps. -/
def ReadPhys (inp : parse.Input) (rows : U32 → Option env.Decl) : Prop :=
  StoreOK inp.t.u.levels inp.t.scope ∧ LevelArenaWF inp.t.u.levels ∧ InstOK inp.t ∧ NameTablesOK inp.env ∧
    EnvOK inp.t inp.env inp.context rows ∧ IngestTablesOK inp

theorem ReadPhys.fast_line {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {line : Slice U8}
    {o : Option Usize} (hp : ReadPhys inp rows) (h : parse.Input.fast_line inp line = Result.ok (o, inp')) :
    ReadPhys inp' rows := by
  obtain ⟨hok, hlw, hinst, hnt, hE, hT⟩ := hp
  obtain ⟨⟨tt, ev, nm, xm, b, -, heq⟩, hok', hlw', hinst', hnt', hE', hT', -⟩ :=
    fast_line_sound hok hlw hinst hnt hE hT h
  have hctx : inp'.context = inp.context := by rw [heq]
  exact ⟨hok', hlw', hinst', hnt', by rw [hctx]; exact hE', hT'⟩

theorem ReadPhys.name_record {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {id pre : ingest.Index}
    {part : ingest.NamePart} (hp : ReadPhys inp rows)
    (h : parse.Input.name_record inp id pre part = Result.ok (.Ok (), inp')) : ReadPhys inp' rows := by
  obtain ⟨hok, hlw, hinst, hnt, hE, hT⟩ := hp
  obtain ⟨⟨b, e, nm, rfl⟩, -, -, -, -, hnt', hE', -, hnames'⟩ := name_record_sound hnt hE hT.1 h
  exact ⟨hok, hlw, hinst, hnt', hE', hnames', hT.2.1, hT.2.2⟩

theorem ReadPhys.level_record {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {id : ingest.Index}
    {lv : ingest.LevelRecord} (hp : ReadPhys inp rows)
    (h : parse.Input.level_record inp id lv = Result.ok (.Ok (), inp')) : ReadPhys inp' rows := by
  obtain ⟨hok, hlw, hinst, hnt, hE, hT⟩ := hp
  obtain ⟨⟨t', im, rfl⟩, -, hok', hlw', hinst', -, hE', hT'⟩ := level_record_sound hok hlw hinst hE hT h
  exact ⟨hok', hlw', hinst', hnt, hE', hT'⟩

theorem ReadPhys.expr_record {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {id : ingest.Index}
    {ex : ingest.ExprRecord} (hp : ReadPhys inp rows)
    (h : parse.Input.expr_record inp id ex = Result.ok (.Ok (), inp')) : ReadPhys inp' rows := by
  obtain ⟨hok, hlw, hinst, hnt, hE, hT⟩ := hp
  obtain ⟨⟨t', im, rfl⟩, ht', hok', -, -, hinst', hE', hT'⟩ := expr_record_sound hok hlw hinst hE hT h
  refine ⟨hok', ?_, hinst', hnt, hE', hT'⟩
  have hu : t'.u = inp.t.u := by
    have := congrArg term.Terms.u ht'
    simpa using this
  rw [hu]
  exact hlw

#print axioms ReadPhys.fast_line
#print axioms ReadPhys.name_record
#print axioms ReadPhys.level_record
#print axioms ReadPhys.expr_record

end Layered.Check
