import JS.Logic.Assign

namespace JS.Logic

section
variable {s : State} {env : EnvLoc} {Q : StmtPost}

theorem evalLabeled_break {labels : List String} {label : Option String} (h : Q.brk label s) :
    Total (evalLabeled · env labels (.break label)) Q.post s :=
  Total.of_succ (Total.of_forall (fun _ => rfl) h)

theorem evalLabeled_continue {labels : List String} {label : Option String} (h : Q.cont label s) :
    Total (evalLabeled · env labels (.continue label)) Q.post s :=
  Total.of_succ (Total.of_forall (fun _ => rfl) h)

/-- A counter loop with bindings in its enclosing scope. Both normal completion and continue
execute the update before the next test; break exits without an update. -/
theorem forBody_rule {labels : List String} {test update : Expr} {body : Stmt}
    (I : Nat → State → Prop)
    (hstep : ∀ n s, I n s → Total (evalExpr · env test) ⟨fun v s1 => if toBoolean v
        then Total (evalStmt · env body) (Q.loopBody labels (fun s2 =>
          Total (evalExpr · env update) ⟨fun _ s3 => ∃ m < n, I m s3, Q.throw⟩ s2)).post s1
        else Q.normal s1, Q.throw⟩ s) :
    ∀ n s, I n s → Total (forBody · env labels [] (some test) (some update) body) Q.post s := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro s hI
    apply Total.of_succ
    change Total (fun k => evalExpr k env test >>= fun v =>
      if !toBoolean v then pure .normal else do
        let c ← evalStmt k env body
        if !loopContinues c labels then return exitBreakable c
        let _ ← evalExpr k env update
        forBody k env labels [] (some test) (some update) body) Q.post s
    apply Total.bind
    refine Total.mono (hstep n s hI) (fun v s1 hv => ?_) (fun _ _ h => h)
    show Total (fun k => if !toBoolean v then pure .normal else do
      let c ← evalStmt k env body
      if !loopContinues c labels then return exitBreakable c
      let _ ← evalExpr k env update
      forBody k env labels [] (some test) (some update) body) Q.post s1
    by_cases hb : toBoolean v
    · simp only [hb, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hv ⊢
      apply Total.bind
      refine Total.mono hv (fun c s2 hc => ?_) (fun _ _ h => h)
      show Total (fun k => if !loopContinues c labels then pure (exitBreakable c) else do
        let _ ← evalExpr k env update
        forBody k env labels [] (some test) (some update) body) Q.post s2
      have next (h : Total (evalExpr · env update)
          ⟨fun _ s3 => ∃ m < n, I m s3, Q.throw⟩ s2) :
          Total (fun k => evalExpr k env update >>= fun _ =>
            forBody k env labels [] (some test) (some update) body) Q.post s2 := by
        apply Total.bind
        exact Total.mono h (fun _ s3 ⟨m, hm, hi⟩ => ih m hm s3 hi) (fun _ _ h => h)
      cases c with
      | normal => simpa [loopContinues, perIterationEnv] using next hc
      | ret v => exact Total.pure hc
      | brk l => cases l <;> exact Total.pure hc
      | cont l =>
        simp only [StmtPost.loopBody, StmtPost.post] at hc
        split at hc
        · rename_i hcont
          simpa [hcont, perIterationEnv] using next hc
        · rename_i hcont
          simp only [hcont, Bool.not_false, ↓reduceIte]
          exact Total.pure (by cases l <;> exact hc)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hv ⊢
      exact Total.pure hv

/-- Entry to a counter loop with no loop-local declarations. -/
theorem evalLabeled_for {labels : List String} {test update : Expr} {body : Stmt}
    (h : Total (forBody · env labels [] (some test) (some update) body) Q.post s) :
    Total (evalLabeled · env labels (.for none (some test) (some update) body)) Q.post s := by
  apply Total.of_succ
  change Total (evalFor · env labels [] (some test) (some update) body) Q.post s
  apply Total.of_succ
  exact h.congr fun _ => by simp [evalFor, perIterationEnv]

end
end JS.Logic

namespace JS.Logic

/-- Closing on abrupt completion preserves a computation whose postcondition excludes throws. -/
theorem Total.closeIfAbrupt {α : Type} {s : State} {Q : Post α} {r : IteratorRecord}
    {c : Nat → M α} (h : Total c Q s) (ht : ∀ v s', ¬ Q.throw v s') :
    Total (fun k => closeIfAbrupt (callFunction k) r (c k)) Q s := by
  obtain ⟨k₀, ⟨o, s'⟩, hc, hq⟩ := h.converges
  cases o with
  | error e => cases e <;> first | cases hq | exact (ht _ _ hq).elim
  | ok v =>
    exact ⟨(.ok v, s'), ⟨k₀, fun k hk => by simp [JS.closeIfAbrupt, run_tryCatch, hc k hk]⟩, hq⟩

/-- A dense-array iteration with an invariant indexed by the next element. Break closes
the iterator; normal completion and continue preserve the protocol invariant. -/
theorem evalForOf_rule {s₀ : State} {env : EnvLoc} {r : IteratorRecord} {l : Loc}
    {vals : List Value} {target : Pattern} {body : Stmt} {Q : StmtPost}
    (I : Nat → State → Prop)
    (hit : ∀ i s, I i s → Iterating s₀ s r l vals i)
    (hbody : ∀ i s, I i s → ∀ (hlt : i < vals.length) (s' : State),
      Iterating s₀ s' r l vals (i + 1) → s'.envs = s.envs →
      Total (bindPattern · env .assign target (vals[i]'hlt))
        ⟨fun _ s2 => Total (evalStmt · env body)
          (⟨I (i + 1), fun _ _ => False,
            fun label s3 => label = none ∧ Iterating s₀ s3 r l vals (i + 1) ∧ Q.normal s3,
            fun label s3 => label = none ∧ I (i + 1) s3, fun _ _ => False⟩ : StmtPost).post s2, fun _ _ => False⟩ s')
    (hdone : ∀ s s', I vals.length s → CellsWF s' → Kept s₀ s' → s'.envs = s.envs → Q.normal s') :
    ∀ i s, I i s → Total (evalForOf · env [] none target r body) Q.post s := by
  suffices ∀ d i s, vals.length - i = d → I i s →
      Total (evalForOf · env [] none target r body) Q.post s from
    fun i s h => this _ i s rfl h
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro i s hd hI
    have hi := hit i s hI
    apply Total.of_succ
    apply Total.of_succ
    conv => enter [1, k]; rw [evalForOf]
    by_cases hlt : i < vals.length
    · obtain ⟨s', _, hs, hit', he⟩ := hi.step hlt
      refine Total.bind_step hs ?_
      have hb := hbody i s hI hlt s' hit' he
      have ht : Total (fun k => do
          let ienv ← closeIfAbrupt (callFunction k) r do
            bindPattern k env .assign target vals[i]
            pure env
          closeIfAbrupt (callFunction k) r (evalStmt k ienv body))
          (⟨I (i + 1), fun _ _ => False,
            fun label s3 => label = none ∧ Iterating s₀ s3 r l vals (i + 1) ∧ Q.normal s3,
            fun label s3 => label = none ∧ I (i + 1) s3, fun _ _ => False⟩ : StmtPost).post s' := by
        apply Total.bind
        apply Total.closeIfAbrupt _ (by intros; exact id)
        apply Total.bind
        exact Total.mono hb (fun _ s2 h => Total.pure (h.closeIfAbrupt (by intros; exact id)))
          (fun _ _ h => h.elim)
      conv => enter [1, k]; dsimp only; rw [← bind_assoc]
      apply Total.bind
      refine Total.mono ht.succ (fun c s2 hc => ?_) (fun _ _ h => h.elim)
      cases c with
      | normal => exact (ih (vals.length - (i + 1)) (by omega) (i + 1) s2 rfl hc).succ
      | ret v => cases hc
      | brk label =>
        rcases hc with ⟨rfl, hit, hq⟩
        apply Total.of_forall (o := (.ok .normal, s2))
        · intro k
          simp [loopContinues, run_map, hit.close (k + 1), exitBreakable]
        · exact hq
      | cont label =>
        rcases hc with ⟨rfl, hc⟩
        exact (ih (vals.length - (i + 1)) (by omega) (i + 1) s2 rfl hc).succ
    · have hie : i = vals.length := by have := hi.le; omega
      subst i
      obtain ⟨s', _, hs, hw, hk, he, -⟩ := hi.finish
      exact Total.bind_step hs (Total.pure (hdone s s' hI hw hk he))

/-- A frame survives an iterator step that keeps the caller and leaves environments unchanged. -/
theorem Frame.of_iterator {c : Ctx} {Γ : List (String × Binding)} {env : EnvLoc} {s s' : State}
    (hF : Frame c Γ env s) (hw : World s') (hk : Kept c.s₀ s') (he : s'.envs = s.envs) :
    Frame c Γ env s' := by
  refine ⟨hF.base, hw, ?_, hF.fresh, hF.menv, ?_, ?_⟩
  · exact ⟨hk.objs_size, by rw [he]; exact hF.ext.envs_size, hk.obj,
      fun e he' => by simpa [State.env?, he] using hF.ext.env e he', hk.intrinsics, hk.globalEnv⟩
  · simpa [State.env?, he] using hF.record
  · exact hF.chain.mono fun _ _ _ => by simp [State.env?, he]

/-- A mutable identifier target in the enclosing function frame. -/
theorem Frame.bindAssign {c : Ctx} {Γ : List (String × Binding)} {env : EnvLoc} {s : State}
    {x : String} {old v : Value} {Q : Post Unit}
    (hF : Frame c Γ env s) (hx : Γ.lookup x = some ⟨some old, true⟩) (hv : v.Valid s)
    (hk : ∀ s', Frame c (updateVars Γ x ⟨some v, true⟩) env s' → Kept s s' → Q.ok ⟨⟩ s') :
    Total (bindPattern · env .assign (.ident x) v) Q s := by
  apply Total.of_succ
  refine Total.of_forall (fun _ => run_setBinding (hF.lookupBinding_local hx) hF.record
    (by simp) rfl) ?_
  exact hk _ (hF.write (fun w h => by cases h; exact hv))
    ((Kept.refl s).write hF.fenv_ne_global _ _ _)

/-- An iterator invariant is preserved by computations that keep all existing objects. -/
theorem Iterating.extend {s₀ s s' : State} {r : IteratorRecord} {l : Loc} {vals : List Value} {i : Nat}
    (h : Iterating s₀ s r l vals i) (hw : World s') (hk : Kept s s') :
    Iterating s₀ s' r l vals i := by
  obtain ⟨nf, fo, hn, ho, hf⟩ := h.next
  exact ⟨h.base, h.kept.trans hk, hw.cells, h.fresh,
    (hk.obj _ (lt_of_obj? h.iter)).trans h.iter, h.array.kept hk,
    ⟨nf, fo, hn, (hk.obj _ (lt_of_obj? ho)).trans ho, hf⟩, h.le⟩

end JS.Logic

namespace JS.Logic

/-- A for-of head assigning an enclosing binding gets its iterator through the protocol. -/
theorem evalLabeled_forOf_assign {s : State} {env : EnvLoc} {Q : StmtPost}
    {target : Pattern} {iterable : Expr} {body : Stmt}
    (h : Total (evalExpr · env iterable) ⟨fun v s1 =>
      Total (fun k => getIterator (callFunction k) v) ⟨fun r s2 =>
        Total (evalForOf · env [] none target r body) Q.post s2, Q.throw⟩ s1, Q.throw⟩ s) :
    Total (evalLabeled · env [] (.forOf none target iterable body)) Q.post s := by
  apply Total.of_succ
  change Total (fun k => evalExpr k env iterable >>= fun v =>
    getIterator (callFunction k) v >>= fun r => evalForOf k env [] none target r body) Q.post s
  apply Total.bind
  exact Total.mono h (fun _ _ h => Total.bind h) (fun _ _ h => h)

end JS.Logic
