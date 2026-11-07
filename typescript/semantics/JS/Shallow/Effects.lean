import JS.Shallow.Swap

/-!
# Expressions with effects and calls

`SimE Δ scs e m`: the deep expression `e`, which may call functions, evaluates to the encoding of
the value of the shallow computation `m`, in a state that the scopes represent with `m`'s final
shallow state. Pure expressions are such expressions (`simE_pure`); a call of a function bound
in the module (`simE_call`) is one when the callee's call, from the represented state, returns
that value and changes only the arrays passed to it (`RepL.afterCall`); a binary operator with a
pure left operand and a conditional with a pure test compose them.

The statement lemmas `effE_assign`, `simE_decl`, `simE_return` and `sim_exprE` use them where
`eff_assign`, `sim_decl`, `sim_return` and `sim_expr` use pure expressions.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

section effects

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

/-- An expression with effects simulates a shallow computation of a value and a state. -/
def SimE {α : Type} [Enc α] (Δ : Fn ν) (scs : List (Scope ν)) (e : Expr) (m : σ → Option (α × σ)) : Prop :=
  ∀ L E es s st a s', RepL Δ L (E :: es) scs s st → m s = some (a, s') →
    Total (evalExpr · E e) ⟨fun v st' => v = Enc.enc a ∧ Enc.ok a ∧ RepL Δ L (E :: es) scs s' st',
      fun _ _ => False⟩ st

theorem simE_pure {α : Type} [Enc α] {e : Expr} {f : σ → Option α} (h : SimPure Δ scs e f) :
    SimE Δ scs e (fun s => (f s).map fun a => (a, s)) := by
  intro L E es s st a s' hr hm
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hm
  obtain ⟨a', ha, rfl, rfl⟩ := hm
  obtain ⟨ev, ok⟩ := h L E es s st a' hr ha
  exact Total.of_converges (evalP_converges e ev) ⟨rfl, ok, hr⟩

/-- `l op r` with `l` without effects. -/
theorem simE_binary {α β γ : Type} [Enc α] [Enc β] [Enc γ] {op : BinaryOp} {l r : Expr}
    {fl : σ → Option α} {mr : σ → Option (β × σ)} (hop : op ≠ .instanceof ∧ op ≠ .in)
    (hl : SimPure Δ scs l fl) (hr : SimE Δ scs r mr) (g : α → β → Option γ)
    (hg : ∀ a b c, Enc.ok a → Enc.ok b → g a b = some c →
      binaryP op (Enc.enc a) (Enc.enc b) = some (Enc.enc c) ∧ Enc.ok c) :
    SimE Δ scs (.binary op l r)
      (fun s => (fl s).bind fun a => (mr s).bind fun bs => (g a bs.1).map fun c => (c, bs.2)) := by
  intro L E es s st c s' hrep hm
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hm
  obtain ⟨a, ha, ⟨b, s₁⟩, hb, c', hc, rfl, rfl⟩ := hm
  obtain ⟨el, oa⟩ := hl L E es s st a hrep ha
  refine evalExpr_binary hop (Total.of_converges (evalP_converges l el) ?_)
  refine Total.mono (hr L E es s st b s₁ hrep hb) (fun v st' ⟨hv, ob, hrep'⟩ => ?_) (fun _ _ h => h.elim)
  subst hv
  obtain ⟨h1, h2⟩ := hg a b c' oa ob hc
  exact ⟨_, h1, rfl, h2, hrep'⟩

theorem binaryP_iadd (a b c : Int) (ha : a.natAbs ≤ 2^53) (hb : b.natAbs ≤ 2^53) (hc : iadd a b = some c) :
    binaryP .add (Enc.enc a) (Enc.enc b) = some (Enc.enc c) ∧ Enc.ok c := by
  simp only [iadd, safe] at hc; split at hc <;> cases hc
  rename_i hs
  exact ⟨by simp [binaryP, Enc.enc, Number.add_ofInt a b ha hb hs], hs⟩

/-- `c ? t : e` with `c` without effects. -/
theorem simE_cond {α : Type} [Enc α] {c t e : Expr} {fc : σ → Option Bool} {mt me : σ → Option (α × σ)}
    (hc : SimPure Δ scs c fc) (ht : SimE Δ scs t mt) (he : SimE Δ scs e me) :
    SimE Δ scs (.cond c t e) (fun s => (fc s).bind fun b => if b then mt s else me s) := by
  intro L E es s st a s' hrep hm
  simp only [Option.bind_eq_some_iff] at hm
  obtain ⟨b, hb, hm⟩ := hm
  have ec := (hc L E es s st b hrep hb).1
  refine evalExpr_cond (Total.of_converges (evalP_converges c ec) ?_)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hm
    simp only [Enc.enc, toBoolean, Bool.false_eq_true, ↓reduceIte]
    exact he L E es s st a s' hrep hm
  · simp only [↓reduceIte] at hm
    simp only [Enc.enc, toBoolean, ↓reduceIte]
    exact ht L E es s st a s' hrep hm

/-! ## Arguments and calls -/

/-- The values of arguments that are expressions without effects. -/
def evalPArgs (st : State) (E : EnvLoc) : List ArrayElem → Option (List Value)
  | [] => some []
  | .expr e :: es => (evalP st E e).bind fun v => (evalPArgs st E es).map (v :: ·)
  | _ :: _ => none

theorem evalPArgs_nil {st : State} {E : EnvLoc} : evalPArgs st E [] = some [] := rfl

theorem evalPArgs_cons {st : State} {E : EnvLoc} {e : Expr} {es : List ArrayElem} {v : Value} {vs : List Value}
    (h : evalP st E e = some v) (hs : evalPArgs st E es = some vs) : evalPArgs st E (.expr e :: es) = some (v :: vs) := by
  simp [evalPArgs, h, hs]

theorem total_evalArgsP {st : State} {E : EnvLoc} {Q : Post (List Value)} :
    ∀ {args : List ArrayElem} {vs : List Value}, evalPArgs st E args = some vs → Q.ok vs st →
      Total (evalArgs · E args) Q st := by
  intro args vs h hq
  refine evalArgs_total ?_
  induction args generalizing vs Q with
  | nil => simp only [evalPArgs, Option.some.injEq] at h; subst h; exact evalElems_nil hq
  | cons a es ih =>
    cases a with
    | spread _ => simp [evalPArgs] at h
    | hole => simp [evalPArgs] at h
    | expr e =>
      simp only [evalPArgs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨v, hv, vs', hvs, rfl⟩ := h
      refine evalElems_expr (Total.of_converges (evalP_converges e hv) ?_)
      exact ih (Q := ⟨fun ws s => Q.ok (v :: ws) s, Q.throw⟩) hvs hq

/-- A closure is callable. -/
theorem ClosureAt.callable {st : State} {l : Loc} {f : Function} {env : EnvLoc} (h : ClosureAt st l f env) :
    Callable st (.object l) := by
  obtain ⟨o, c, ho, hk, -⟩ := h
  exact ⟨l, o, rfl, ho, .inl ⟨c, hk⟩⟩

/-- An array variable as a value: its location. -/
theorem evalP_arrVar {L : ν → Loc} {E : EnvLoc} {es : List EnvLoc} {s : σ} {st : State}
    (hr : RepL Δ L (E :: es) scs s st) {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    {a : Array Number} (ha : Vars.val s sl.var = .arr a) :
    evalP st E (.ident (VarNames.name sl.var)) = some (.object (L sl.var)) := by
  have := hr.read hsl hinit
  rw [ha] at this
  simpa [evalP, SVal.enc] using this

/-- A name the scopes do not bind resolves from the closure's environment, as in the caller's
state. -/
theorem RepL.lookup_outer {L : ν → Loc} {E : EnvLoc} {es : List EnvLoc} {s : σ} {st : State}
    (hr : RepL Δ L (E :: es) scs s st) {x : String} (hx : x ∉ names scs) (ha : x ≠ "arguments") :
    lookupVar st E x = lookupVar Δ.s₀ Δ.menv x := by
  unfold lookupVar
  rw [hr.chain.lookupBinding_outer hr.menv_lt_fenv hx ha, lookupBinding_envs_eq hr.keeps.env hr.menv]

/-- A name of the closure's environment resolves in a represented state as in the caller's state. -/
theorem RepL.lookup_menv {L : ν → Loc} {Es : List EnvLoc} {s : σ} {st : State} (hr : RepL Δ L Es scs s st)
    (x : String) : lookupVar st Δ.menv x = lookupVar Δ.s₀ Δ.menv x := by
  unfold lookupVar; rw [lookupBinding_envs_eq hr.keeps.env hr.menv]

/-- `MathEnv` of the caller's state holds in a represented state. -/
theorem RepL.mathEnv {L : ν → Loc} {Es : List EnvLoc} {s : σ} {st : State} (hr : RepL Δ L Es scs s st)
    {mo : Loc} (h : MathEnv Δ.s₀ Δ.menv Δ.realm mo) : MathEnv st Δ.menv Δ.realm mo :=
  ⟨(hr.lookup_menv "Math").trans h.1, h.2⟩

/-- A closure of the caller's state other than its passed arrays is kept. -/
theorem RepL.closureAt {L : ν → Loc} {Es : List EnvLoc} {s : σ} {st : State}
    (hr : RepL Δ L Es scs s st) {l : Loc} {f : Function} {menv : EnvLoc} (hc : ClosureAt Δ.s₀ l f menv)
    (hown : ∀ l' ∈ Δ.owned, ∀ o, Δ.s₀.obj? l' = some o → ∀ c, o.kind ≠ .closure c) : ClosureAt st l f menv := by
  obtain ⟨o, c, ho, hk, hcode, henv, hkind⟩ := hc
  have hl : l ∉ Δ.owned := fun h => hown l h o ho c hk
  exact ⟨o, c, (hr.keeps.obj l (lt_of_obj? ho) hl).trans ho, hk, hcode, henv, hkind⟩

/-- After a call that kept every cell of the caller's state except the arrays of the live,
distinct variables `eff`, which hold their new contents. -/
theorem RepL.afterCall {L : ν → Loc} {Es : List EnvLoc} {s : σ} {st : State}
    (h : RepL Δ L Es scs s st) (eff : List (ν × Array Number))
    (hlive : ∀ p ∈ eff, Live scs p.1 ∧ ∃ a, Vars.val s p.1 = .arr a) (hwr : ∀ p ∈ eff, p.1 ∈ Δ.writable)
    {s' : σ} (hval : ∀ p ∈ eff, Vars.val s' p.1 = .arr p.2)
    (hother : ∀ y, y ∉ eff.map Prod.fst → Vars.val s' y = Vars.val s y)
    {st' : State} (hw : World st') (hrx : Extends Δ.realm st')
    (hk : KeepsBut st st' (eff.map fun p => L p.1)) (hd : ∀ p ∈ eff, DenseNumbers st' (L p.1) p.2) :
    RepL Δ L Es scs s' st' := by
  have hkind : ∀ y, ∀ a, Vars.val s y = .arr a → ∃ b, Vars.val s' y = .arr b := by
    intro y a ha
    by_cases hy : y ∈ eff.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy; exact ⟨_, hval p hp⟩
    · exact ⟨a, (hother y hy).trans ha⟩
  have hkind' : ∀ y, ∀ b, Vars.val s' y = .arr b → ∃ a, Vars.val s y = .arr a := by
    intro y b hb
    by_cases hy : y ∈ eff.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy; exact (hlive p hp).2
    · exact ⟨b, (hother y hy).symm.trans hb⟩
  have hbind : ∀ sl ∈ scs.flatten, bindingOf L s' sl = bindingOf L s sl := by
    intro sl hsl
    by_cases hy : sl.var ∈ eff.map Prod.fst
    · obtain ⟨p, hp, hpv⟩ := List.mem_map.1 hy
      obtain ⟨a, ha⟩ := (hlive p hp).2
      simp [bindingOf, ← hpv, ha, hval p hp, SVal.enc]
    · simp [bindingOf, hother _ hy]
  have hne : ∀ y a, Live scs y → Vars.val s y = .arr a → y ∉ eff.map Prod.fst → L y ∉ eff.map fun p => L p.1 := by
    intro y a hy ha hy' hm
    obtain ⟨p, hp, hpl⟩ := List.mem_map.1 hm
    obtain ⟨b, hb⟩ := (hlive p hp).2
    exact h.distinct p.1 y (hlive p hp).1 hy b a hb ha (fun e => hy' (e ▸ List.mem_map_of_mem hp)) hpl
  refine ⟨h.realmWorld, hw, hrx, ?_, h.realm_s₀, h.fresh, h.menv,
    (h.chain.congr_bindings hbind).extend hk.env, h.nodup, ?_, ?_, ?_, h.pins⟩
  · refine ⟨Nat.le_trans h.keeps.objs_size hk.objs_size, Nat.le_trans h.keeps.envs_size hk.envs_size,
      fun l hl ho => ?_, fun e he => (hk.env e (Nat.lt_of_lt_of_le he h.keeps.envs_size)).trans (h.keeps.env e he),
      hk.intrinsics.trans h.keeps.intrinsics, hk.globalEnv.trans h.keeps.globalEnv⟩
    have hnot : l ∉ eff.map fun p => L p.1 := by
      intro hm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
      obtain ⟨a, ha⟩ := (hlive p hp).2
      obtain ⟨-, -, hown⟩ := h.arrays p.1 (hlive p hp).1 a ha
      rcases hown (hwr p hp) with h' | h'
      · lomega
      · exact ho h'
    rw [hk.obj l (Nat.lt_of_lt_of_le hl h.keeps.objs_size) hnot]
    exact h.keeps.obj l hl ho
  · intro y hy k hk'
    obtain ⟨a, ha⟩ : ∃ a, Vars.val s y = .int k := by
      by_cases hy' : y ∈ eff.map Prod.fst
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy'; rw [hval p hp] at hk'; cases hk'
      · exact ⟨k, (hother y hy').symm.trans hk'⟩
    exact h.ints y hy k ha
  · intro y hy b hb
    by_cases hy' : y ∈ eff.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy'
      rw [hval p hp] at hb; cases hb
      obtain ⟨a, ha⟩ := (hlive p hp).2
      obtain ⟨-, h3, h4⟩ := h.arrays p.1 (hlive p hp).1 a ha
      exact ⟨hd p hp, h3, h4⟩
    · have hb' := (hother y hy').symm.trans hb
      obtain ⟨hdy, h3, h4⟩ := h.arrays y hy b hb'
      refine ⟨?_, h3, h4⟩
      simp only [DenseNumbers, DenseArray] at hdy ⊢
      rw [hk.obj _ (lt_of_obj? hdy) (hne y b hy hb' hy'), hk.intrinsics]; exact hdy
  · intro y z hy hz b c hb hc hyz
    obtain ⟨b', hb'⟩ := hkind' y b hb
    obtain ⟨c', hc'⟩ := hkind' z c hc
    exact h.distinct y z hy hz b' c' hb' hc' hyz

/-- A call whose postcondition is the callee's `CallPost` with the arrays of the variables `eff`
keeps the representation with the shallow state `s'`, where those variables hold the new
contents. -/
theorem RepL.ofCall {L : ν → Loc} {Es : List EnvLoc} {s : σ} {st : State}
    (h : RepL Δ L Es scs s st) (eff : List (ν × Array Number))
    (hlive : ∀ p ∈ eff, Live scs p.1 ∧ ∃ a, Vars.val s p.1 = .arr a) (hwr : ∀ p ∈ eff, p.1 ∈ Δ.writable)
    {s' : σ} (hval : ∀ p ∈ eff, Vars.val s' p.1 = .arr p.2)
    (hother : ∀ y, y ∉ eff.map Prod.fst → Vars.val s' y = Vars.val s y)
    {fv : Value} {vs : List Value} {ret Q : Value → State → Prop}
    (hq : ∀ v st', ret v st' → RepL Δ L Es scs s' st' → Q v st')
    (ht : Total (callFunction · fv .undefined vs) (CallPost st Δ.realm (eff.map fun p => (L p.1, p.2)) ret) st) :
    Total (callFunction · fv .undefined vs) ⟨Q, fun _ _ => False⟩ st := by
  refine Total.mono ht (fun v st' ⟨hret, hw, hx, hk, hd⟩ => hq v st' hret ?_) (fun _ _ h => h)
  refine h.afterCall eff hlive hwr hval hother hw hx (by simpa [List.map_map, Function.comp_def] using hk) ?_
  intro p hp
  exact hd _ (List.mem_map_of_mem hp)

/-- A call of a function bound to `g`, with arguments without effects: the callee's call behaves
as the shallow computation `m`. -/
theorem simE_call {α : Type} [Enc α] {g : String} {args : List ArrayElem} {m : σ → Option (α × σ)}
    (h : ∀ L E es s st a s', RepL Δ L (E :: es) scs s st → m s = some (a, s') →
      ∃ fv vs, lookupVar st E g = some fv ∧ evalPArgs st E args = some vs ∧ Callable st fv ∧
        Total (callFunction · fv .undefined vs)
          ⟨fun v st' => v = Enc.enc a ∧ Enc.ok a ∧ RepL Δ L (E :: es) scs s' st', fun _ _ => False⟩ st) :
    SimE Δ scs (.call (.ident g) args) m := by
  intro L E es s st a s' hr hm
  obtain ⟨fv, vs, hl, hv, hc, ht⟩ := h L E es s st a s' hr hm
  exact evalExpr_call_ident hl (total_evalArgsP hv ⟨hc, ht⟩)

end effects

/-! ## Statements -/

section stmts

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν] [RetEnc ρ ν] {Δ : Fn ν} {scs : List (Scope ν)}

/-- An expression statement whose expression has effects. -/
theorem sim_exprE {α : Type} [Enc α] {e : Expr} {m : σ → Option (α × σ)} (h : SimE Δ scs e m)
    (A : List (Scope ν) → Prop) :
    Sim (ρ := ρ) Δ scs (.expr e) (SM.step fun s => (m s).map Prod.snd) scs A := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.map_eq_some_iff] at hs'
  obtain ⟨⟨a, s₁⟩, hm, rfl⟩ := hs'
  have hstep : (SM.step (ρ := ρ) fun s => (m s).map Prod.snd) s = .ok () s₁ := by simp [SM.step, hm]
  rw [hstep]
  exact evalStmt_labeled (evalLabeled_expr (Total.mono (h L E es s st a s₁ hr hm)
    (fun _ st' ⟨_, _, hr'⟩ => ⟨L, hr'⟩) (fun _ _ h => h.elim)))

/-- `x = e` for a scalar variable `x`, with `e` an expression with effects. -/
theorem effE_assign {α : Type} [Slotted α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (hmut : sl.mutable = true) {e : Expr} {m : σ → Option (α × σ)} (he : SimE Δ scs e m)
    (upd : σ → α → σ) (hval : ∀ s a, Vars.val (upd s a) sl.var = Slotted.toS a)
    (hother : ∀ s a y, y ≠ sl.var → Vars.val (upd s a) y = Vars.val s y)
    (hf : ∀ fn, e ≠ .function fn) (hc : ∀ n c, e ≠ .class n c) (A : List (Scope ν) → Prop) :
    Sim (ρ := ρ) Δ scs (.expr (.assign none (.ident (VarNames.name sl.var)) e))
      (SM.step fun s => (m s).map fun p => upd p.2 p.1) scs A := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.map_eq_some_iff] at hs'
  obtain ⟨⟨a, s₁⟩, hm, rfl⟩ := hs'
  have hstep : (SM.step (ρ := ρ) fun s => (m s).map fun p => upd p.2 p.1) s = .ok () (upd s₁ a) := by
    simp [SM.step, hm]
  rw [hstep]
  refine evalStmt_labeled (evalLabeled_expr ?_)
  apply Total.of_succ
  apply Total.of_succ
  change Total (fun k => evalNamed (k + 1) E e (JSString.ofString (VarNames.name sl.var)) >>= fun w =>
    putRef (k + 1) E (.binding (VarNames.name sl.var)) w >>= fun _ => pure w) _ st
  apply Total.bind
  refine Total.mono ((evalNamed_expr hf hc (he L E es s st a s₁ hr hm)).succ) (fun v st₁ ⟨hv, ok, hr₁⟩ => ?_)
    (fun _ _ h => h.elim)
  subst hv
  obtain ⟨st', hrun, hr', -⟩ := hr₁.assign hsl hinit hmut (hother s₁ a)
    (by rw [hval]; exact Slotted.scalar a) (fun k hk => Slotted.ok_toS a ok k ((hval s₁ a).symm.trans hk))
  rw [hval, Slotted.enc_toS] at hrun
  change Total (fun _ => setBinding E (VarNames.name sl.var) (Enc.enc a) >>= fun _ => pure (Enc.enc a)) _ st₁
  exact Total.of_run (o := (.ok _, _)) (by rw [run_bind_ok hrun]; rfl) ⟨L, hr'⟩

/-- `let x = e;` or `const x = e;` for a scalar variable of the innermost scope, with `e` an
expression with effects. -/
theorem simE_decl {α : Type} [DecidableEq ν] [Slotted α] {kind : DeclKind} (hk : kind ≠ .var) {sc : Scope ν} {sl : Slot ν}
    (hsl : sl ∈ sc) (hun : sl.init = false) {e : Expr} {m : σ → Option (α × σ)} (he : SimE Δ (sc :: scs) e m)
    (upd : σ → α → σ) (hval : ∀ s a, Vars.val (upd s a) sl.var = Slotted.toS a)
    (hother : ∀ s a y, y ≠ sl.var → Vars.val (upd s a) y = Vars.val s y)
    (hf : ∀ fn, e ≠ .function fn) (hc : ∀ n c, e ≠ .class n c) (A : List (Scope ν) → Prop) :
    Sim (ρ := ρ) Δ (sc :: scs) (.decl kind [(.ident (VarNames.name sl.var), some e)])
      (SM.step fun s => (m s).map fun p => upd p.2 p.1) (sc.initSlot sl.var :: scs) A := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.map_eq_some_iff] at hs'
  obtain ⟨⟨a, s₁⟩, hm, rfl⟩ := hs'
  have hstep : (SM.step (ρ := ρ) fun s => (m s).map fun p => upd p.2 p.1) s = .ok () (upd s₁ a) := by
    simp [SM.step, hm]
  rw [hstep]
  refine evalStmt_labeled (evalLabeled_decl (evalDecls_cons hk ?_))
  refine Total.mono (evalNamed_expr hf hc (he L E es s st a s₁ hr hm)) (fun v st₁ ⟨hv, ok, hr₁⟩ => ?_)
    (fun _ _ h => h.elim)
  subst hv
  obtain ⟨r, hrE, hlk, hr'⟩ := hr₁.declare hsl hun (hother s₁ a) (by rw [hval]; exact Slotted.scalar a)
    (fun k hk => Slotted.ok_toS a ok k ((hval s₁ a).symm.trans hk))
  rw [hval, Slotted.enc_toS] at hr'
  exact bindPattern_ident hrE hlk (evalDecls_nil ⟨L, hr'⟩)

/-- `return e` with `e` an expression with effects. -/
theorem simE_return [Enc ρ] {e : Expr} {m : σ → Option (ρ × σ)} (he : SimE Δ scs e m)
    (hg : ∀ (L : ν → Loc) (a : ρ), RetEnc.renc L a = Enc.enc a) (hok : ∀ a : ρ, Enc.ok a → RetEnc.rok (ν := ν) a) :
    Sim Δ scs (.return (some e)) (SM.retWith m) scs (· = scs) := by
  intro E es s st ⟨L, hr⟩ hns
  unfold SM.retWith at hns ⊢
  cases hm : m s with
  | none => simp [hm] at hns
  | some p =>
    obtain ⟨a, s₁⟩ := p
    simp only
    exact evalStmt_labeled (evalLabeled_return (Total.mono (he L E es s st a s₁ hr hm)
      (fun v st' ⟨hv, ok, hr'⟩ => ⟨L, scs, rfl, hr', by rw [hv, hg], hok a ok⟩) (fun _ _ h => h.elim)))

/-- A call statement `g(args);` of a function bound to `g`, with arguments without effects: the
callee's call keeps the representation with the shallow state `m` gives; its value is discarded. -/
theorem sim_call_stmt {g : String} {args : List ArrayElem} {m : σ → Option σ}
    (h : ∀ L E es s st s', RepL Δ L (E :: es) scs s st → m s = some s' →
      ∃ fv vs, lookupVar st E g = some fv ∧ evalPArgs st E args = some vs ∧ Callable st fv ∧
        Total (callFunction · fv .undefined vs) ⟨fun _ st' => RepL Δ L (E :: es) scs s' st', fun _ _ => False⟩ st)
    (A : List (Scope ν) → Prop) :
    Sim (ρ := ρ) Δ scs (.expr (.call (.ident g) args)) (SM.step m) scs A := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  have hstep : (SM.step (ρ := ρ) m) s = .ok () s' := by simp [SM.step, hs']
  rw [hstep]
  obtain ⟨fv, vs, hl, hv, hc, ht⟩ := h L E es s st s' hr hs'
  exact evalStmt_labeled (evalLabeled_expr (evalExpr_call_ident hl (total_evalArgsP hv
    ⟨hc, Total.mono ht (fun _ st' h => ⟨L, h⟩) (fun _ _ h => h.elim)⟩)))

/-- A dense array is not a closure. -/
theorem DenseNumbers.not_closure {st : State} {l : Loc} {a : Array Number} (h : DenseNumbers st l a)
    {o : Obj} (ho : st.obj? l = some o) (c : Closure) : o.kind ≠ .closure c := by
  rw [h] at ho; cases ho; simp [denseArray, arrayPrefix]

/-- `return;` from a function returning `undefined`. -/
theorem sim_return_unit :
    Sim Δ scs (.return none) (SM.ret (σ := σ) (ρ := Unit) fun _ => some ()) scs (· = scs) := by
  intro E es s st ⟨L, hr⟩ _
  exact evalStmt_labeled (Total.of_succ (Total.of_forall (o := (.ok (.ret .undefined), st)) (fun _ => rfl)
    ⟨L, scs, rfl, hr, rfl, trivial⟩))

end stmts

end JS.Shallow
