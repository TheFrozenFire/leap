import JS.Types.Safety.Block

/-!
# Statement lists and blocks

A statement list completes normally after all its statements, or with the first completion
that is not normal; its declarations initialize its scope's bindings. A block runs its list in a
new record.
-/

namespace JS

mutual

/-- A statement of the first-order fragment: first-order expressions, `let` and `const`
declarations of names, blocks, `if`, `while`, labels and the jumps. -/
def Stmt.inFragment : Stmt → Bool
  | .expr e | .throw e => e.inFragment
  | .decl .let ds | .decl .const ds => ds.all fun d => (d.1 matches .ident _) && d.2.all Expr.inFragment
  | .empty | .break _ | .continue _ | .return none => true
  | .return (some e) => e.inFragment
  | .block body => Stmt.listInFragment body
  | .if c a b => c.inFragment && a.inFragment && Stmt.optInFragment b
  | .while c b => c.inFragment && b.inFragment
  | .labeled _ b => b.inFragment
  | _ => false

def Stmt.listInFragment : List Stmt → Bool
  | [] => true
  | s :: ss => s.inFragment && Stmt.listInFragment ss

def Stmt.optInFragment : Option Stmt → Bool
  | none => true
  | some s => s.inFragment

end

end JS

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

/-- The names a statement list declares in its scope's record. -/
def lexNames (ss : List Stmt) : List String := (lexicalNames ss).map (·.1)

/-- Typed statement lists of the first-order fragment are safe with fuel `k`. -/
def StmtsSafe (k : Nat) : Prop :=
  ∀ {Γ σ Φ ss Φ' J W s env}, Stmt.listInFragment ss = true → HasStmts Γ (some Φ) ss Φ' J →
    Γ.Covers (Stmt.summaries ss) → DeclaredIn s env (lexNames ss) → Typed W s env Γ σ Φ →
    Out W s env (Stmt.summaries ss) (lexNames ss) (StmtR env Γ σ Φ' J) (run (evalStmts k env ss) s)

/-- First-order statements. -/
def FragmentStmt (st : Stmt) : Prop := st.inFragment = true

theorem lexicalNames_cons (st : Stmt) (ss : List Stmt) :
    lexicalNames (st :: ss) = lexicalNames [st] ++ lexicalNames ss := by
  simp [lexicalNames]

theorem lexicalNames_single_nil {st : Stmt} (h : st.inFragment = true) (hd : ∀ k ds, st ≠ .decl k ds) :
    lexicalNames [st] = [] := by
  cases st <;> simp_all [lexicalNames, Stmt.inFragment]

theorem names_ident {ds : List (Pattern × Option Expr)}
    (h : ds.all (fun d => (d.1 matches .ident _) && d.2.all Expr.inFragment) = true) :
    ds.flatMap (·.1.boundNames) = declNames ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rcases d with ⟨p, e⟩
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨⟨hp, _⟩, hrest⟩ := h
    cases p <;> simp at hp
    simp [declNames, Pattern.listNames, Pattern.boundNames, Pattern.names, ih hrest] at *

theorem lexNames_cons_decl {kind : DeclKind} {ds : List (Pattern × Option Expr)} {ss : List Stmt}
    (hk : kind = .let ∨ kind = .const)
    (h : ds.all (fun d => (d.1 matches .ident _) && d.2.all Expr.inFragment) = true) :
    lexNames (.decl kind ds :: ss) = declNames ds ++ lexNames ss := by
  rcases hk with rfl | rfl <;>
    simp [lexNames, lexicalNames, names_ident h, List.map_append, List.flatMap_cons, Function.comp_def]

theorem lexNames_cons_other {st : Stmt} {ss : List Stmt} (h : st.inFragment = true)
    (hd : ∀ k ds, st ≠ .decl k ds) : lexNames (st :: ss) = lexNames ss := by
  simp only [lexNames, lexicalNames_cons st ss, lexicalNames_single_nil h hd, List.nil_append]

theorem summaries_cons (st : Stmt) (ss : List Stmt) :
    Stmt.summaries (st :: ss) = st.summary ++ Stmt.summaries ss := by
  simp only [Stmt.summaries]

theorem evalStmts_cons {n : Nat} {env : EnvLoc} {st : Stmt} {ss : List Stmt} :
    evalStmts (n + 1) env (st :: ss) =
      (do match ← evalStmt n env st with
        | .normal => evalStmts n env ss
        | c => pure c) := by
  simp only [evalStmts]
  rfl

/-- What a statement list does after a statement's completion. -/
def stmtsNext (n : Nat) (env : EnvLoc) (ss : List Stmt) (c : Completion) : M Completion :=
  match c with
  | .normal => evalStmts n env ss
  | c => pure c

/-- After a statement's completion, the rest of a list. -/
theorem stmts_after {W W₁ : StoreTy} {s s₁ : State} {env : EnvLoc} {Γ : Ctx} {σ}
    {Φ₁ Φ' : Fl} {J₁ J₂ : Jumps} {sm : Summary} {inits : List String} {c : Completion} {n : Nat}
    {ss : List Stmt} (hR : StmtR env Γ σ Φ₁ J₁ W₁ c s₁) (hst : Step W s W₁ s₁ env sm inits)
    (hrest : ∀ Φ₂, Φ₁ = some Φ₂ → FlowOK W₁ s₁ env Γ σ Φ₂ →
      Out W₁ s₁ env (Stmt.summaries ss) inits (StmtR env Γ σ Φ' J₂) (run (evalStmts n env ss) s₁)) :
    Out W₁ s₁ env (Stmt.summaries ss) inits (StmtR env Γ σ Φ' (J₁ ++ J₂))
      (run (stmtsNext n env ss c) s₁) := by
  unfold stmtsNext
  cases c with
  | normal =>
    obtain ⟨Φ₂, heq, hf⟩ := (show EnvMatches W₁ s₁ env Γ σ Φ₁ from hR).some_of
    exact (hrest Φ₂ heq hf).mono (fun _ h => h) (fun h => h) (fun _ h => h)
      (fun _ c' _ _ hR' => hR'.mono (fun h => h)
        (fun j Ψ hm hf => ⟨Ψ, List.mem_append_right _ hm, hf⟩) rfl)
  | brk l =>
    obtain ⟨Ψ, hm, hf⟩ := hR
    exact Out.pure hst.ok ⟨Ψ, List.mem_append_left _ hm, hf⟩
  | cont l =>
    obtain ⟨Ψ, hm, hf⟩ := hR
    exact Out.pure hst.ok ⟨Ψ, List.mem_append_left _ hm, hf⟩
  | ret v => exact Out.pure hst.ok hR

theorem evalLabeled_decl {n : Nat} {env : EnvLoc} {L : List String} {kind : DeclKind}
    {ds : List (Pattern × Option Expr)} :
    evalLabeled (n + 1) env L (.decl kind ds) = (do evalDecls n env kind ds; pure .normal) := by
  simp only [evalLabeled]

/-- Statement lists of the fragment, with their declarations, are safe with each fuel up to
`k + 1`. -/
theorem safe_stmts {k : Nat} {Γ : Ctx} {σ : List (String × Ty)} {env : EnvLoc}
    (ihe : ∀ j ≤ k, ExprSafe FragmentExpr j) (ihs : ∀ j ≤ k, StmtSafe FragmentStmt j) :
    ∀ {ss : List Stmt} {n : Nat} {Φ : Flow} {Φ' : Fl} {J : Jumps} {W : StoreTy} {s : State},
    n ≤ k + 1 → Stmt.listInFragment ss = true → HasStmts Γ (some Φ) ss Φ' J →
    Γ.Covers (Stmt.summaries ss) → DeclaredIn s env (lexNames ss) → Typed W s env Γ σ Φ →
    Out W s env (Stmt.summaries ss) (lexNames ss) (StmtR env Γ σ Φ' J) (run (evalStmts n env ss) s)
  | [], n, Φ, Φ', J, W, s, _, _, hd, _, _, ht => by
    cases hd
    cases n with
    | zero => simp only [evalStmts, run_throw]; trivial
    | succ n =>
      simp only [evalStmts]
      exact Out.pure ht.store (show EnvMatches W s env Γ σ (some Φ) from ht.flow)
  | st :: ss, n, Φ, Φ', J, W, s, hn, hfo, hd, hc, hdecl, ht => by
    simp only [Stmt.listInFragment, Bool.and_eq_true] at hfo
    rw [summaries_cons] at hc ⊢
    cases n with
    | zero => simp only [evalStmts, run_throw]; trivial
    | succ n =>
      rw [evalStmts_cons]
      cases hd with
      | cons hd₁ hrest =>
        rename_i Φ₁ J₁ J₂
        have hnd : ∀ k ds, st ≠ .decl k ds := by
          rintro k ds rfl; cases hd₁
        rw [lexNames_cons_other hfo.1 hnd] at hdecl ⊢
        have ho : Out W s env st.summary (lexNames ss) (StmtR env Γ σ Φ₁ J₁)
            (run (evalStmt n env st) s) := by
          cases n with
          | zero => simp only [evalStmt, run_throw]; trivial
          | succ n =>
            rw [evalStmt_succ]
            exact (ihs n (by omega) hfo.1 hd₁ hc.left ht).mono (fun _ h => h) (fun h => h)
              (fun _ h => by simp at h) (fun _ _ _ _ h => h)
        refine Out.bind ht.store ht.env ho fun W₁ c s₁ hst hR => ?_
        exact stmts_after (n := n) hR hst fun Φ₂ heq hf => by
          rw [heq] at hrest
          exact safe_stmts (n := n) ihe ihs (by omega) hfo.2 hrest hc.right
            (hdecl.preserve hst.preserves) (ht.next hst hf)
      | decl hk hds hrest =>
        rename_i kind ds Φ₁
        have hfod : ds.all (fun d => (d.1 matches .ident _) && d.2.all Expr.inFragment) = true := by
          rcases hk with rfl | rfl <;> simpa [Stmt.inFragment] using hfo.1
        rw [lexNames_cons_decl hk hfod] at hdecl ⊢
        have hkv : kind ≠ .var := by rcases hk with rfl | rfl <;> simp
        have ho : Out W s env (Stmt.decl kind ds).summary (declNames ds ++ lexNames ss)
            (StmtR env Γ σ Φ₁ []) (run (evalStmt n env (.decl kind ds)) s) := by
          cases n with
          | zero => simp only [evalStmt, run_throw]; trivial
          | succ n =>
            rw [evalStmt_succ]
            cases n with
            | zero => simp only [evalLabeled, run_throw]; trivial
            | succ n =>
              rw [evalLabeled_decl]
              have hdfo : ∀ d ∈ ds, DeclFO d := by
                intro d hd'
                have := List.all_eq_true.mp hfod d hd'
                simp only [Bool.and_eq_true] at this
                obtain ⟨hp, he⟩ := this
                rcases d with ⟨p, e⟩
                cases p <;> simp at hp
                exact ⟨_, rfl, fun e' he' => by simp_all⟩
              simp only [Stmt.summary] at hc ⊢
              refine (Out.bind (sm₂ := {}) ht.store ht.env
                ((safe_decls ihe hkv (by omega) hdfo hds hc.left (hdecl.sub fun _ h => List.mem_append_left _ h)
                  ht).mono (fun _ h => h) (fun h => h) (fun _ h => List.mem_append_left _ h)
                  (fun _ _ _ _ h => h))
                fun W₁ _ s₁ hst hf => Out.pure hst.ok (show StmtR env Γ σ Φ₁ [] W₁ .normal s₁ from hf)).mono
                (by simp) (by simp) (fun _ h => h) (fun _ _ _ _ h => h)
        refine Out.bind ht.store ht.env ho fun W₁ c s₁ hst hR => ?_
        have := stmts_after (n := n) (J₂ := J) hR hst fun Φ₂ heq hf => by
          rw [heq] at hrest
          exact (safe_stmts (n := n) ihe ihs (by omega) hfo.2 hrest hc.right
            ((hdecl.preserve hst.preserves).sub fun _ h => List.mem_append_right _ h)
            (ht.next hst hf)).mono (fun _ h => h) (fun h => h) (fun _ h => List.mem_append_right _ h)
            (fun _ _ _ _ h => h)
        rw [List.nil_append] at this
        exact this

end JS.Types
