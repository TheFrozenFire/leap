import JS.Types.Safety.Loop

/-!
# Statement safety for the first-order fragment

Statements of the first-order fragment are safe, by induction on fuel: expression statements,
`let` and `const` declarations of names in blocks, blocks, `if`, `while`, labels, `break`,
`continue`, `return` and `throw`, over first-order expressions.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

theorem StmtOutcome.of_out {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    {st : Stmt} {Φ' : Fl} {J : Jumps} {o : Except Abort Completion × State}
    (ht : Typed W s env Γ σ Φ) (h : Out W s env st.summary [] (StmtR env Γ σ Φ' J) o) :
    StmtOutcome W env Γ σ Φ' J (Φ.weaken Γ st.summary) o := by
  rcases o with ⟨r, s'⟩
  rcases r with ex | c
  · cases ex with
    | throw v =>
      obtain ⟨W', hst⟩ := h
      refine ⟨W', hst.ext, hst.ok, ?_⟩
      have := ht.flow.frame ht.store hst.ext hst.ok hst.preserves hst.assigns hst.newEnvs
      rwa [Flow.forget_nil] at this
    | outOfFuel => trivial
    | unsupported => exact h
  · obtain ⟨W', hst, hR⟩ := h
    cases c with
    | normal => exact ⟨W', hst.ext, hst.ok, hR⟩
    | brk l => obtain ⟨Ψ, hm, hf⟩ := hR; exact ⟨W', Ψ, hst.ext, hst.ok, hm, hf⟩
    | cont l => obtain ⟨Ψ, hm, hf⟩ := hR; exact ⟨W', Ψ, hst.ext, hst.ok, hm, hf⟩
    | ret v => exact ⟨W', hst.ext, hst.ok, hR.2⟩

/-- Statements of the fragment are safe with every fuel. -/
theorem fragment_stmt_safe : ∀ k, StmtSafe FragmentStmt k := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  cases k with
  | zero => exact stmt_zero _
  | succ j =>
  have ihs : ∀ i ≤ j, StmtSafe FragmentStmt i := fun i hi => ih i (by omega)
  have ihe : ∀ i ≤ j, ExprSafe FragmentExpr i := fun i _ => fragment_safe i
  intro Γ σ Φ L st Φ' J W s env hfo hd hc ht
  simp only [FragmentStmt] at hfo
  cases hd with
  | expr hde => exact safe_exprStmt (fragment_safe j) (by simpa [FragmentExpr, Stmt.inFragment] using hfo) hde hc ht
  | funDecl => simp [Stmt.inFragment] at hfo
  | empty => exact safe_empty ht
  | block hsc =>
    simp only [Stmt.summary] at hc ⊢
    exact safe_block ihe ihs (by simpa [Stmt.inFragment] using hfo) hsc hc ht
  | ite hdc hd₁ hd₂ =>
    simp only [Stmt.inFragment, Stmt.optInFragment, Bool.and_eq_true] at hfo
    cases j with
    | zero => simp only [evalLabeled, evalExpr, run_bind, run_throw]; trivial
    | succ i =>
      exact safe_ite (fragment_safe (i + 1)) (ihs i (by omega)) hfo.1.1 hfo.1.2 hfo.2 hdc hd₁
        hd₂ hc ht
  | ifThen hdc hd₁ =>
    simp only [Stmt.inFragment, Stmt.optInFragment, Bool.and_eq_true] at hfo
    cases j with
    | zero => simp only [evalLabeled, evalExpr, run_bind, run_throw]; trivial
    | succ i =>
      exact safe_ifThen (fragment_safe (i + 1)) (ihs i (by omega)) hfo.1.1 hfo.1.2 hdc hd₁ hc ht
  | whileLoop hle hdc hdb hle₁ hle₂ =>
    simp only [Stmt.inFragment, Bool.and_eq_true] at hfo
    exact safe_whileStmt ihe ihs hfo.1 hfo.2 hle hdc hdb hle₁ hle₂ hc ht
  | ret hde hsub _ =>
    exact safe_ret (fragment_safe j) (by simpa [FragmentExpr, Stmt.inFragment] using hfo) hde hsub hc ht
  | retUndefined hu _ => exact safe_retUndefined hu ht
  | brk _ _ => exact safe_brk ht
  | cont _ _ => exact safe_cont ht
  | throw hde _ => exact safe_throw (fragment_safe j) (by simpa [FragmentExpr, Stmt.inFragment] using hfo) hde hc ht
  | labeled hdl =>
    exact safe_labeled (ihs j (Nat.le_refl j)) (by simpa [FragmentStmt, Stmt.inFragment] using hfo) hdl hc ht
  | _ => simp [Stmt.inFragment] at hfo

/-- `StatementSafety` for statements of the first-order fragment. -/
theorem fragment_statementSafety :
    ∀ Γ σ Φ L st Φ' J W s env, st.inFragment = true → HasStmt Γ (some Φ) L st Φ' J →
      Γ.WF → σ.map (·.1) = Γ.tvars → Closed σ → Γ.Covers st.summary → StoreOK W s → LibraryOK W s →
      EnvMatches W s env Γ σ (some Φ) → FragmentClosures s →
      ∀ k, StmtOutcome W env Γ σ Φ' J (Φ.weaken Γ st.summary) ((evalLabeled k env L st).run s) := by
  intro Γ σ Φ L st Φ' J W s env hfo hd hwf hσ hcl hc hs hl he hfc k
  have ht : Typed W s env Γ σ Φ := ⟨hσ, hs, hl, he, hcl, hfc, hwf⟩
  exact StmtOutcome.of_out ht (fragment_stmt_safe k hfo hd hc ht)

end JS.Types
