import Proof.Inductive.Declare

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Successful declaration insertion preserves structural-name storage exactly. -/
theorem Insertions.nameKeys {before after ds} (h : Insertions before after ds) :
    after.name_keys = before.name_keys := by
  induction h with
  | nil => rfl
  | cons hi _ ih => exact ih.trans (environment_insert_spec hi).2.2.1

/-- A declaration insertion sequence is a committed environment extension at fixed term storage. -/
theorem Insertions.extension {before after ds} (h : Insertions before after ds) (t : term.Terms) :
    EnvironmentExtends t t before after where
  nodes := .refl _
  levels := .refl _
  names := by rw [h.nameKeys]; exact .refl _
  decls := h.retains

/-- Original recursor-rule syntax and metadata survive an arena extension. -/
theorem sourceRuleReads_mono {t t' e e' rule source}
    (h : SourceRuleReads t e rule source) (growth : ReadingExtends t t' e e') :
    SourceRuleReads t' e' rule source := by
  obtain ⟨hn, hf, expr, hr, ha⟩ := h
  exact ⟨hn.mono growth, hf, expr, hr.mono growth, ha⟩

/-- Complete source-kind readings, including recursor parents and rules, survive arena growth. -/
theorem sourceKindReads_mono {t t' e e' kind source}
    (h : SourceKindReads t e kind source) (growth : ReadingExtends t t' e e') :
    SourceKindReads t' e' kind source := by
  cases h with
  | axiomK => exact .axiomK
  | opaqueK => exact .opaqueK
  | theoremK => exact .theoremK
  | definition => exact .definition
  | inductiveK hn hc =>
    exact .inductiveK (hn.imp fun _ _ h => h.mono growth) (hc.imp fun _ _ h => h.mono growth)
  | constructorK hn => exact .constructorK (hn.mono growth)
  | recursorK hn hr =>
    exact .recursorK (hn.mono growth) (hr.imp fun _ _ h => sourceRuleReads_mono h growth)
  | quotient => exact .quotient

/-- A complete history declaration reading survives arena extension, including its normalized signature, body and package metadata. -/
theorem declarationMatches_mono {t t' e e' d installed}
    (h : DeclarationMatches t e d installed) (growth : ReadingExtends t t' e e') :
    DeclarationMatches t' e' d installed := by
  obtain ⟨hr, hn, hname, hparams, htype, hkind, hvalue, haxiom, hall, hunsafe, hpartial⟩ := h
  refine ⟨hr.mono growth, hn.mono growth, hname, hparams, htype,
    sourceKindReads_mono hkind growth, ?_, haxiom, ?_, hunsafe, hpartial⟩
  · cases hk : d.kind <;> simp only [hk] at hvalue ⊢ <;> try trivial
    obtain ⟨value, expr, hv, he, ha⟩ := hvalue
    exact ⟨value, expr, hv, he.mono growth, ha⟩
  · cases hk : d.kind <;> simp only [hk] at hall ⊢ <;> try assumption
    exact hall.imp fun _ _ h => h.mono growth

/-- A generated declaration insertion sequence extends the exact ghost history by its mathematical declarations. The premise supplies source readings of the new declarations, rather than assuming a post-installation history snapshot. -/
theorem Insertions.historySnapshot {history before after ds t entry}
    (trace : Insertions before after ds) (snapshot : HistorySnapshot history t before)
    (new : List.Forall₂ (DeclarationMatches t before) ds entry.installed) :
    HistorySnapshot (history ++ [entry]) t after := by
  have growth := (trace.extension t).toReadingExtends
  have installed : (history ++ [entry]).installed = history.installed ++ entry.installed := by
    simp [DeclHistory.installed]
  constructor
  · intro declaration hm
    rw [installed] at hm
    rcases List.mem_append.mp hm with hold | hnew
    · obtain ⟨id, d, hd, hname, hr⟩ := snapshot.1 declaration hold
      exact ⟨id, d, trace.retains _ _ hd, hname, declarationMatches_mono hr growth⟩
    · obtain ⟨d, hd, hr⟩ := forall₂_mem_right new hnew
      exact ⟨d.name, d, trace.present d hd, rfl, declarationMatches_mono hr growth⟩
  · intro id d hd
    rcases trace.coverage id d hd with hold | ⟨hnew, hn⟩
    · obtain ⟨hname, declaration, hm, hr⟩ := snapshot.2 id d hold
      exact ⟨hname, declaration, by rw [installed]; exact List.mem_append_left _ hm,
        declarationMatches_mono hr growth⟩
    · obtain ⟨declaration, hm, hr⟩ := forall₂_mem_left new hnew
      exact ⟨hn, declaration, by rw [installed]; exact List.mem_append_right _ hm,
        declarationMatches_mono hr growth⟩

/-- Successful execution of the actual generated `declare` helper appends exactly the supplied ghost-history entry. -/
theorem declare_history_snapshot {history before after decls entry}
    (snapshot : HistorySnapshot history before.t before.env)
    (new : List.Forall₂ (DeclarationMatches before.t before.env) decls.val entry.installed)
    (accepted : inductive.declare before decls = ok (.Ok (), after)) :
    HistorySnapshot (history ++ [entry]) after.t after.env := by
  obtain ⟨environment, rfl, trace⟩ := declare_spec accepted
  exact trace.historySnapshot snapshot new

/-- Successful insertion preserves the display-name arena. -/
theorem Insertions.displayNames {before after ds} (trace : Insertions before after ds) :
    after.names = before.names := by
  induction trace with
  | nil => rfl
  | cons call _ ih => exact ih.trans (environment_insert_spec call).2.2.2

end Kernel.Proof.Inductive
