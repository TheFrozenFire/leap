module

public import Proof.Spec.History

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Reader

open Spec

noncomputable section

/-- Existing source indices retain their record-order meanings. -/
structure TablesExtend (before after : RecordTables) : Prop where
  names : ∀ index n, before.names index = some n → after.names index = some n
  levels : ∀ index u, before.levels index = some u → after.levels index = some u
  exprs : ∀ index e, before.exprs index = some e → after.exprs index = some e

/-- Every declarative record step preserves all previously resolved entries. -/
theorem recordStep_extends {before j after event} (h : RecordStep before j after event) :
    TablesExtend before after := by
  cases h <;> constructor <;> intro index value hv <;> simp_all
  all_goals intro hi; subst index; simp_all

/-- A declaration record leaves the source index tables unchanged. -/
theorem declaration_tables {before j after event}
    (h : RecordStep before j after (some event)) : after = before := by
  cases h
  rfl

/-- Universe normalization identifies a repeated maximum with its argument under every valuation. -/
theorem max_self_agrees (u : ConLeche.Level) : LevelsAgree (.max u u) u := by
  intro φ
  simp [ConLeche.Level.eval]

/-- A zero right argument makes an impredicative maximum zero under every valuation. -/
theorem imax_zero_agrees (u : ConLeche.Level) : LevelsAgree (.imax u .zero) .zero := by
  intro φ
  simp [ConLeche.Level.eval]

/-- The declaration fast path's interface supplies the job's resolved original signature, body, kind and theorem flag in the parsing snapshot. Installation and checking consume this contract before submission can discard the queue. -/
def FastDeclarationBridge : Prop :=
  ∀ before tables rest decl value theoremFlag len,
    RecordTablesRead before tables →
    parse.Input.fast_declaration before rest = ok (some (decl, value, theoremFlag, len)) →
    ∃ j source, RecordLine (Shell.firstLine rest.val) j ∧
      RecordStep tables j tables (some (.constant source)) ∧
      JobReads before.t before.env ⟨decl, some value, theoremFlag⟩ source

/-- A captured job's name and level parameters are exactly the original source signature. -/
theorem job_signature {t e job source} (h : JobReads t e job source) :
    CNameReads e job.decl.name source.name ∧
      List.Forall₂ (CNameReads e) job.decl.params.val source.params ∧
      ∃ ty, ExprReads t e noLocals job.decl.ty ty ∧ SyntaxAgrees source.type ty :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- A source value and a queued value are associated in the same captured snapshot. -/
theorem job_value {t e job source value} (h : JobReads t e job source)
    (hv : source.value = some value) :
    ∃ id v, job.value = some id ∧ ExprReads t e noLocals id v ∧ SyntaxAgrees value v := by
  have hb := h.2.2.2.1
  rw [hv] at hb
  cases he : job.value with
  | none => simp [he] at hb
  | some id =>
    obtain ⟨v, hv⟩ := (show ∃ v, ExprReads t e noLocals id v ∧ SyntaxAgrees value v from by simpa [he] using hb)
    exact ⟨id, v, rfl, hv⟩

end

end Kernel.Proof.Reader
