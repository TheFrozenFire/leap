import JS.Types.Safety.Block
import JS.Types.Safety.Stmts

/-!
# Block statements

A block of the first-order fragment declares its `let` and `const` names in a new record and
runs its statements there; its outcome, seen from the enclosing environment, drops the names.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

theorem map_pair_eq {α β γ : Type} (f : α → β) (g : α → γ) :
    ∀ (a : List α) (b : List (β × γ)), a.map f = b.map (·.1) → a.map g = b.map (·.2) →
      a.map (fun x => (f x, g x)) = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, (y, z) :: b, h₁, h₂ => by
    simp only [List.map_cons, List.cons.injEq] at h₁ h₂ ⊢
    exact ⟨by rw [h₁.1, h₂.1], map_pair_eq f g a b h₁.2 h₂.2⟩

theorem lookup_isSome_of_mem {β : Type} : ∀ {l : List (String × β)} {x : String},
    x ∈ l.map (·.1) → (l.lookup x).isSome = true
  | [], _, h => by simp at h
  | (y, b) :: l, x, h => by
    simp only [List.lookup_cons]
    split
    · rfl
    · rename_i hne
      simp only [List.map_cons, List.mem_cons] at h
      rcases h with rfl | h
      · simp at hne
      · exact lookup_isSome_of_mem h

theorem lexicalNames_scopeNames : ∀ {body : List Stmt}, Stmt.listInFragment body = true →
    lexicalNames body = scopeNames body
  | [], _ => rfl
  | st :: body, h => by
    simp only [Stmt.listInFragment, Bool.and_eq_true] at h
    have ih := lexicalNames_scopeNames h.2
    have hcons : scopeNames (st :: body) = scopeNames [st] ++ scopeNames body := by
      simp [scopeNames]
    rw [lexicalNames_cons, hcons, ih]
    congr 1
    have h₁ := h.1
    cases st with
    | decl kind ds =>
      cases kind
      all_goals first
        | (simp only [Stmt.inFragment] at h₁; simp [lexicalNames, scopeNames, names_ident h₁]; done)
        | simp [Stmt.inFragment] at h₁
    | _ => simp_all [lexicalNames, scopeNames, Stmt.inFragment]

theorem functionDecls_nil : ∀ {body : List Stmt}, Stmt.listInFragment body = true →
    functionDecls body = []
  | [], _ => rfl
  | st :: body, h => by
    simp only [Stmt.listInFragment, Bool.and_eq_true] at h
    have ih := functionDecls_nil h.2
    cases st <;> simp_all [functionDecls, Stmt.inFragment]

theorem push_set_size {α : Type} (a : Array α) (x y : α) : (a.push x).set! a.size y = a.push y := by
  rw [Array.set!_eq_setIfInBounds]
  apply Array.ext
  · simp
  · intro j h₁ _
    by_cases hj : j = a.size
    · subst hj; simp
    · rw [Array.getElem_setIfInBounds_ne (by simpa using h₁) (Ne.symm hj)]
      have : j < a.size := by simp at h₁; omega
      simp [Array.getElem_push, this]

/-- A block of the fragment runs its statements in the record of its declarations. -/
theorem run_block {n : Nat} {env : EnvLoc} {L : List String} {body : List Stmt} {s : State}
    {decls : List (String × VarTy)} (hfo : Stmt.listInFragment body = true)
    (hnames : decls.map (fun d => (d.1, d.2.mutable)) = scopeNames body)
    (hnd : (decls.map (·.1)).Nodup) :
    run (evalLabeled (n + 1) env L (.block body)) s =
      run (evalStmts n s.envs.size body) (s.pushEnv (blockRec env decls)) := by
  simp only [evalLabeled]
  rw [run_bind, Logic.run_allocEnv]
  simp only [instantiateLexical]
  rw [run_bind, run_bind]
  have hr : ({ s with envs := s.envs.push { outer := some env } } : State).env? s.envs.size =
      some { outer := some env } := by simp
  have hlex : lexicalNames body = decls.map (fun d => (d.1, d.2.mutable)) := by
    rw [lexicalNames_scopeNames hfo, hnames]
  rw [hlex, run_declare_loop _ _ _ hr (by simp) (by simpa [Function.comp_def] using hnd)]
  simp only [functionDecls_nil hfo, List.forIn_nil, push_set_size]
  rfl

section scope

variable {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow}

/-- Entering a block: the store typing gains the record of its declarations. -/
theorem Step.enter {decls : List (String × VarTy)} (hs : StoreOK W s) (henv : ∃ e, s.env? env = some e)
    (hfresh : Γ.fresh (decls.map (·.1)) = true) :
    Step W s (W.withEnv s.envs.size (blockTy σ decls) (blockShared Γ decls))
      (s.pushEnv (blockRec env decls)) env {} [] where
  ext := hs.withEnv_ext _ _
  ok := by
    refine hs.pushEnv (by rw [blockTy_names]; exact fresh_nodup hfresh) (fun x t hm => ?_) ?_
    · have hx : x ∈ decls.map (·.1) := by
        rw [← blockTy_names σ]; exact List.mem_map_of_mem (f := (·.1)) hm
      obtain ⟨vt, hvt⟩ := Option.isSome_iff_exists.mp (lookup_isSome_of_mem hx)
      exact ⟨{ value := none, mutable := vt.mutable }, by simp only [blockRec, lookup_declared, hvt, Option.map_some],
        fun v h => by cases h⟩
    · obtain ⟨e, he⟩ := henv
      refine ⟨fun o ho => ?_, fun xb hxb v hv => ?_, fun b hb => ?_⟩
      · cases ho; simpa using Logic.lt_of_env? he
      · simp only [blockRec, declared, List.mem_map] at hxb
        obtain ⟨_, _, rfl⟩ := hxb
        cases hv
      · cases hb
  preserves := Preserves.pushEnv
  assigns := Assigns.pushEnv env {} []
  newObjs := fun l d h h' => by simp only [StoreTy.withEnv] at h; rw [h] at h'; cases h'
  newEnvs := fun l bs h h' => by
    simp only [StoreTy.withEnv] at h
    split at h
    · rename_i hl; exact Nat.le_of_eq hl.symm
    · rw [h] at h'; cases h'
  closures := id

/-- A block's result, seen from the enclosing environment. -/
theorem StmtR.exit {decls : List (String × VarTy)} {Ψ : Fl} {J : Jumps} {W₃ : StoreTy} {s₃ : State}
    {bs : List (String × Ty)} {sh : List String} {sm : Summary} {inits : List String} {c : Completion}
    (hfresh : Γ.fresh (decls.map (·.1)) = true) (hs : StoreOK W s) (h0 : FlowOK W s env Γ σ Φ)
    (hst₀ : Step (W.withEnv s.envs.size bs sh) (s.pushEnv (blockRec env decls)) W₃ s₃ s.envs.size sm inits)
    (hst : Step W s W₃ s₃ env sm [])
    (hR : StmtR s.envs.size (Γ.extend decls) σ Ψ J W₃ c s₃) :
    StmtR env Γ σ (Ψ.map (·.drop (decls.map (·.1)))) (J.mapFlows (·.drop (decls.map (·.1)))) W₃ c s₃ := by
  obtain ⟨e', he', ho, hthis, _, hmut, _⟩ := hst₀.preserves.envs _ _ pushEnv_env?_new
  have hnames : ∀ x, decls.lookup x = none → e'.vars.lookup x = none := by
    intro x hx
    have := hmut x
    simp only [blockRec, lookup_declared, hx, Option.map_none] at this
    cases h : e'.vars.lookup x with
    | none => rfl
    | some _ => rw [h] at this; cases this
  have hexit : ∀ Ψ', FlowOK W₃ s₃ s.envs.size (Γ.extend decls) σ Ψ' →
      FlowOK W₃ s₃ env Γ σ (Ψ'.drop (decls.map (·.1))) := fun Ψ' h =>
    FlowOK.exit he' (by rw [ho]; rfl) (by rw [hthis]; rfl) hnames hfresh h h0 hs hst.preserves hst.ext
      hst.newEnvs
  cases c with
  | normal =>
    cases Ψ with
    | none => exact hR.elim
    | some Ψ => exact hexit Ψ hR
  | brk l =>
    obtain ⟨Ψ', hm, hf⟩ := hR
    exact ⟨_, List.mem_map.mpr ⟨_, hm, rfl⟩, hexit Ψ' hf⟩
  | cont l =>
    obtain ⟨Ψ', hm, hf⟩ := hR
    exact ⟨_, List.mem_map.mpr ⟨_, hm, rfl⟩, hexit Ψ' hf⟩
  | ret v => exact hR

end scope

/-- Blocks of the fragment are safe with fuel `k + 1`. -/
theorem safe_block {k : Nat} (ihe : ∀ j ≤ k, ExprSafe FragmentExpr j) (ihs : ∀ j ≤ k, StmtSafe FragmentStmt j)
    {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {L : List String} {body : List Stmt} {Φ' : Fl}
    {J : Jumps} {W : StoreTy} {s : State} {env : EnvLoc}
    (hfo : Stmt.listInFragment body = true) (hsc : HasScope Γ (some Φ) body Φ' J)
    (hc : Γ.Covers (Stmt.summaries body)) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Stmt.summaries body) [] (StmtR env Γ σ Φ' J)
      (run (evalLabeled (k + 1) env L (.block body)) s) := by
  cases hsc with
  | @mk _ Φend _ _ _ decls hn hm hfresh hdw _ hbody =>
  have hnd := fresh_nodup hfresh
  have hpairs := map_pair_eq _ _ decls _ hn hm
  rw [run_block hfo hpairs hnd]
  have hen := Step.enter (σ := σ) ht.store ht.env hfresh
  have hd : DeclaredIn (s.pushEnv (blockRec env decls)) s.envs.size (lexNames body) := by
    refine ⟨_, pushEnv_env?_new, fun x hx => ?_⟩
    have hx' : x ∈ decls.map (·.1) := by
      rw [hn]; simpa [lexNames, lexicalNames_scopeNames hfo] using hx
    obtain ⟨vt, hvt⟩ := Option.isSome_iff_exists.mp (lookup_isSome_of_mem hx')
    simp [blockRec, lookup_declared, hvt]
  have ho := safe_stmts (n := k) ihe ihs (Nat.le_succ k) hfo hbody hc hd
    ⟨ht.tvars, hen.ok, ht.library.step hen, FlowOK.enter ht.store hfresh ht.flow rfl rfl, ht.closed,
      hen.closures ht.closures, ht.wf.extend hdw (fresh_arguments hfresh)⟩
  generalize run (evalStmts k s.envs.size body) (s.pushEnv (blockRec env decls)) = r at ho ⊢
  rcases r with ⟨res, s₃⟩
  cases res with
  | ok c =>
    obtain ⟨W₃, hst, hR⟩ := ho
    have hb := Step.block ht.store ht.env rfl hst
    exact ⟨W₃, hb, StmtR.exit hfresh ht.store ht.flow hst hb hR⟩
  | error a =>
    cases a with
    | throw v =>
      obtain ⟨W₃, hst⟩ := ho
      exact ⟨W₃, Step.block ht.store ht.env rfl hst⟩
    | outOfFuel => trivial
    | unsupported _ => exact ho

end JS.Types
