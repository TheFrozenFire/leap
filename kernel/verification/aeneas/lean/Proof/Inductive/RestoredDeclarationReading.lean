import Proof.Inductive.RestorationClosure
import Proof.Terms.LevelEquiv
import Proof.Inductive.DeclarationReadingGrowth

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint
namespace Kernel.Proof.Inductive

private theorem forall2_right {α β : Type} {R : α → β → Prop} {P : β → Prop} {left right}
    (paired : List.Forall₂ R left right) (property : ∀ a b, R a b → P b) : ∀ b ∈ right, P b := by
  induction paired with
  | nil => simp
  | cons head tail ih =>
    intro b member
    rcases List.mem_cons.mp member with rfl | member
    · exact property _ _ head
    · exact ih b member

private theorem forall2_refine {α β : Type} {R S : α → β → Prop} {left right}
    (paired : List.Forall₂ R left right)
    (property : ∀ a b, a ∈ left → b ∈ right → R a b → S a b) : List.Forall₂ S left right := by
  induction paired with
  | nil => exact .nil
  | cons head tail ih =>
    exact .cons (property _ _ (by simp) (by simp) head)
      (ih (fun a b am bm relation => property a b (List.mem_cons_of_mem _ am) (List.mem_cons_of_mem _ bm) relation))

/-- A reading with no reachable free node is independent of the saved ambient local assignment. -/
theorem exprReads_noLocals_of_closed {terms environment locals handle expr}
    (reading : ExprReads terms environment locals handle expr) (closed : expr.hasFvar = false) :
    ExprReads terms environment noLocals handle expr := by
  induction reading with
  | bound h => exact .bound h
  | free _ _ => simp [ConLeche.Expr.hasFvar] at closed
  | sort h level => exact .sort h level
  | const h nm levels => exact .const h nm levels
  | app h _ _ ih ih' =>
    have parts := Bool.or_eq_false_iff.mp closed
    exact .app h (ih parts.1) (ih' parts.2)
  | lam h _ _ ih ih' =>
    have parts := Bool.or_eq_false_iff.mp closed
    exact .lam h (ih parts.1) (ih' parts.2)
  | pi h _ _ ih ih' =>
    have parts := Bool.or_eq_false_iff.mp closed
    exact .pi h (ih parts.1) (ih' parts.2)
  | letE h _ _ _ ih ih' ih'' =>
    have parts := Bool.or_eq_false_iff.mp closed
    have inner := Bool.or_eq_false_iff.mp parts.1
    exact .letE h (ih inner.1) (ih' inner.2) (ih'' parts.2)
  | proj h nm _ ih => exact .proj h nm (ih closed)
  | nat h value => exact .nat h value
  | str h => exact .str h

/-- Mathematical recursor restoration preserves closure of the declaration type and every computation-rule body. -/
theorem RestoredRecursor.closed {model generated restored}
    (restoration : RestoredRecursor model generated restored)
    (telescope : TelescopeSupport [] model.parameters)
    (templates : ∀ nm template, model.template nm = some template → FreeSupport [] template)
    (typeClosed : generated.signature.type.hasFvar = false)
    (rulesClosed : ∀ rule ∈ generated.rules, rule.rhs.hasFvar = false) :
    restored.signature.type.hasFvar = false ∧ ∀ rule ∈ restored.rules, rule.rhs.hasFvar = false := by
  obtain ⟨_, _, type, _, _, _, _, _, _, rules⟩ := restoration
  refine ⟨type.closed typeClosed telescope templates, ?_⟩
  exact forall2_right (forall2_refine rules (fun source target member _ relation =>
    relation.2.2.closed (rulesClosed source member) telescope templates)) (fun _ _ closure => closure)

/-- Closed rule readings discharge the installation reading's empty-local requirement. -/
theorem RestorationRuleReading.closed {terms environment locals raw rule}
    (reading : RestorationRuleReading terms environment locals raw rule)
    (closed : rule.rhs.hasFvar = false) : RuleReading terms environment raw rule :=
  ⟨reading.ctor, reading.fields, exprReads_noLocals_of_closed reading.rhs closed⟩

/-- A closed restored recursor with the generated safety flags has the complete installation and source-history reading. -/
theorem RestorationRecursorReading.closed {terms environment locals raw recursor}
    (reading : RestorationRecursorReading terms environment locals raw recursor)
    (typeClosed : recursor.signature.type.hasFvar = false)
    (rulesClosed : ∀ rule ∈ recursor.rules, rule.rhs.hasFvar = false)
    (safe : raw.unsafe_ = false) (total : raw.partial = false) :
    DeclarationReading terms environment raw (.recursor recursor) := by
  obtain ⟨np, ni, nm, minors, rules, parent, kind, parentRead, hnp, hni, hnm, hminors, ruleReads⟩ := reading.kind
  refine .recursor ⟨reading.nm, reading.params, exprReads_noLocals_of_closed reading.type typeClosed⟩
    kind parentRead hnp hni hnm hminors ?_ safe total
  exact forall2_refine ruleReads (fun _ rule _ member r => r.closed (rulesClosed rule member))

/-- A local-free source recursor supplies closure of its type and all rules directly from its declaration reading. -/
theorem DeclarationReading.recursor_closed {terms environment raw recursor}
    (reading : DeclarationReading terms environment raw (.recursor recursor)) :
    recursor.signature.type.hasFvar = false ∧ ∀ rule ∈ recursor.rules, rule.rhs.hasFvar = false := by
  cases reading with
  | recursor signature kind parent np ni nm minors rules safe total =>
    refine ⟨Terms.ExprReads.noLocals_hasFvar signature.type, ?_⟩
    exact forall2_right rules (fun _ _ reading => Terms.ExprReads.noLocals_hasFvar reading.rhs)

/-- Successful restoration of a closed source recursor returns its exact mathematical restoration and complete closed declaration reading. The saved telescope and family-instance support are source certificates, not assumptions about the returned declaration. -/
theorem restore_recursor_declaration_reading {locals nested recmap model before after raw out recursor}
    (modelRead : RestorationReading before.t before.env locals nested recmap model)
    (invariant : Terms.StoreInvariant before.t before.env locals)
    (input : DeclarationReading before.t before.env raw (.recursor recursor))
    (telescope : TelescopeSupport [] model.parameters)
    (families : ∀ family ∈ model.families, FreeSupport (model.parameters.map Local.id) family.body)
    (h : inductive.Nested.restore_recursor nested before raw recmap = ok (.Ok out, after)) :
    after = {before with t := after.t, checks := after.checks} ∧
    Terms.StoreInvariant after.t before.env locals ∧
    ReadingExtends before.t after.t before.env before.env ∧
    ∃ restored, RestoredRecursor model recursor restored ∧
      DeclarationReading after.t before.env out (.recursor restored) := by
  obtain ⟨frame, inv, growth, safe, total, restored, reading, relation⟩ :=
    restore_recursor_refines modelRead invariant (declaration_reading_restoration input) h
  have inputClosed := input.recursor_closed
  have closed := relation.closed telescope (fun _ _ found => model.templates_closed telescope families found)
    inputClosed.1 inputClosed.2
  exact ⟨frame, inv, growth, restored, relation, reading.closed closed.1 closed.2 safe total⟩

/-- The recursive restoration loop returns closed installation readings for its retained prefix and every restored declaration, in source order. -/
theorem restore_recursors_loop_declaration_readings (locals : U32 → Option ConLeche.Expr)
    (nested : inductive.Nested) (recmap : Slice (U32 × U32)) (m : Restoration)
    (telescope : TelescopeSupport [] m.parameters)
    (families : ∀ family ∈ m.families, FreeSupport (m.parameters.map Local.id) family.body) :
    ∀ iter before acc out after recursors accumulated,
      RestorationReading before.t before.env locals nested recmap m →
      Terms.StoreInvariant before.t before.env locals →
      List.Forall₂ (fun raw recursor => DeclarationReading before.t before.env raw (.recursor recursor)) iter.val recursors →
      List.Forall₂ (fun raw recursor => DeclarationReading before.t before.env raw (.recursor recursor)) acc.val accumulated →
      inductive.Nested.restore_recursors_loop recmap iter nested before acc = ok (.Ok out, after) →
      after = {before with t := after.t, checks := after.checks} ∧
      Terms.StoreInvariant after.t before.env locals ∧
      ReadingExtends before.t after.t before.env before.env ∧
      ∃ restored, List.Forall₂ (RestoredRecursor m) recursors restored ∧
        List.Forall₂ (fun raw recursor => DeclarationReading after.t before.env raw (.recursor recursor)) out.val (accumulated ++ restored) := by
  partial_induct inductive.Nested.restore_recursors_loop
  intro rec ih iter before acc out after recursors accumulated model hw inputs prefixRead h
  dsimp only at h
  unfold alloc.vec.into_iter.IteratorIntoIter.next at h
  split at h
  · next empty =>
    simp only [bind_ok] at h
    cases Result.ok_injective h
    rw [empty] at inputs
    cases inputs
    exact ⟨rfl, hw, Terms.readingExtends_refl _ _, [], .nil, by simpa using prefixRead⟩
  · next raw remaining entries =>
    rw [entries] at inputs
    cases inputs with
    | cons first rest =>
      rename_i original tail
      simp only [bind_ok] at h
      obtain ⟨⟨verdict, middle⟩, restoreCall, h⟩ := bind_eq_ok h
      cases verdict with
      | Err error => simp at h
      | Ok restoredRaw =>
        obtain ⟨frame, invariant, growth, restoredRecursor, restored, restoredRead⟩ :=
          restore_recursor_declaration_reading model hw first telescope families restoreCall
        have middleEnv : middle.env = before.env := by rw [frame]
        obtain ⟨pushed, push, h⟩ := bind_eq_ok h
        have appended : List.Forall₂ (fun raw recursor => DeclarationReading middle.t middle.env raw (.recursor recursor))
            pushed.val (accumulated ++ [restoredRecursor]) := by
          rw [Levels.vec_push_val push]
          simpa only [middleEnv] using List.rel_append
            (prefixRead.imp (fun _ _ r => r.mono growth)) (.cons restoredRead .nil)
        obtain ⟨finalFrame, finalInvariant, finalGrowth, restoredTail, relations, readings⟩ :=
          ih _ middle pushed out after tail (accumulated ++ [restoredRecursor])
            (by simpa only [middleEnv] using model.mono growth)
            (by simpa only [middleEnv] using invariant)
            (by simpa only [middleEnv, alloc.vec.Vec.from_val] using rest.imp (fun _ _ r => r.mono growth)) appended h
        refine ⟨?_, ?_, ?_, restoredRecursor :: restoredTail, .cons restored relations, ?_⟩
        · rw [finalFrame, frame]
        · simpa only [middleEnv] using finalInvariant
        · exact Terms.readingExtends_trans growth (by simpa only [middleEnv] using finalGrowth)
        · simpa only [middleEnv, List.append_assoc, List.singleton_append] using readings

/-- Public nested recursor restoration returns exactly the mathematical restored declaration list with complete empty-local installation readings. Every signature, rule body and source kind is ready for the history and installer bridges. -/
theorem restore_recursors_declaration_readings {locals nested recmap m before after generated out recursors}
    (model : RestorationReading before.t before.env locals nested recmap m)
    (hw : Terms.StoreInvariant before.t before.env locals)
    (telescope : TelescopeSupport [] m.parameters)
    (families : ∀ family ∈ m.families, FreeSupport (m.parameters.map Local.id) family.body)
    (inputs : List.Forall₂ (fun raw recursor => DeclarationReading before.t before.env raw (.recursor recursor)) generated.val recursors)
    (h : inductive.Nested.restore_recursors nested before generated recmap = ok (.Ok out, after)) :
    after = {before with t := after.t, checks := after.checks} ∧
    Terms.StoreInvariant after.t before.env locals ∧
    ReadingExtends before.t after.t before.env before.env ∧
    out.val.length = generated.val.length ∧
    ∃ restored, List.Forall₂ (RestoredRecursor m) recursors restored ∧
      List.Forall₂ (fun raw recursor => DeclarationReading after.t before.env raw (.recursor recursor)) out.val restored := by
  unfold inductive.Nested.restore_recursors at h
  obtain ⟨iter, iteration, h⟩ := bind_eq_ok h
  have same : iter = generated := Result.ok_injective
    (by simpa only [alloc.vec.IntoIteratorVec.into_iter] using iteration.symm)
  subst iter
  obtain ⟨frame, invariant, growth, restored, relations, readings⟩ :=
    restore_recursors_loop_declaration_readings locals nested recmap m telescope families generated before _ out after recursors []
      model hw inputs (by simp [alloc.vec.Vec.new]) h
  refine ⟨frame, invariant, growth, ?_, restored, relations, ?_⟩
  · calc
      out.val.length = restored.length := by simpa only [List.nil_append] using readings.length_eq
      _ = recursors.length := relations.length_eq.symm
      _ = generated.val.length := inputs.length_eq.symm
  · simpa only [List.nil_append] using readings


end Kernel.Proof.Inductive
