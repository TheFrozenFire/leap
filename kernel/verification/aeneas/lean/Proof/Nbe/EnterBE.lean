import Proof.Nbe.Evaluation

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A list of value readings persists as the store grows. -/
theorem readsVals_mono {R R' vs xs} (h : List.Forall₂ (ReadsVal R) vs xs)
    (hx : StoreExtends R R') : List.Forall₂ (ReadsVal R') vs xs := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (hr.mono hx) ih

/-- Looking up a represented argument supplies its code. -/
theorem readsVals_index {R vs xs} (h : List.Forall₂ (ReadsVal R) vs xs) :
    ∀ (i : Nat) (v : nbe.V), vs[i]? = some v → ∃ a, xs[i]? = some a ∧ ReadsVal R v a := by
  induction h with
  | nil => simp
  | cons hr ht ih =>
    intro i v hv
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hv; subst v; exact ⟨_, rfl, hr⟩
    | succ i => obtain ⟨a, ha, hv⟩ := ih i v hv; exact ⟨a, ha, hv⟩

/-- A represented argument has a code reading in the store. -/
theorem readsVals_mem {R vs xs} (h : List.Forall₂ (ReadsVal R) vs xs) :
    ∀ v ∈ vs, ∃ a, ReadsVal R v a := by
  induction h with
  | nil => simp
  | cons hr ht ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨_, hr⟩
    · exact ih v hv

/-- Origins of represented arguments persist when the ghost state grows. -/
theorem readsVals_origins {G G' R vs xs o} (hg : GhostExtends G G' R)
    (h : List.Forall₂ (ReadsVal R) vs xs) (hu : ∀ v ∈ vs, (G.handles.val v).Refines o) :
    ∀ v ∈ vs, (G'.handles.val v).Refines o := by
  intro v hv
  obtain ⟨a, ha⟩ := readsVals_mem h v hv
  rw [hg.valOrigin ha]
  exact hu v hv

/-- A present list element is the first element of the suffix at its index. -/
theorem drop_of_getElem? {α : Type} {xs : List α} {i a} (h : xs[i]? = some a) :
    xs.drop i = a :: xs.drop (i + 1) := by
  obtain ⟨hi, ha⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hi, ha]

/-- Consecutive lambda bodies consume represented value arguments from left to right. -/
inductive EnterArgs (W : World) (xs : List CVal) :
    CEnv → U32 → Nat → CEnv → U32 → Nat → Prop where
  | done {τ body i} : EnterArgs W xs τ body i τ body i
  | next {τ body i d b a τ' body' next} : W.node body = some (.Lam d b) → xs[i]? = some a →
      EnterArgs W xs (τ.push a) b (i + 1) τ' body' next →
      EnterArgs W xs τ body i τ' body' next

/-- A returned lambda body mentions only locals of its initial body. -/
theorem EnterArgs.free_body {W xs τ body i τ' body' next}
    (h : EnterArgs W xs τ body i τ' body' next) : HasFree W body' → HasFree W body := by
  induction h with
  | done => exact id
  | next hn _ _ ih => exact fun hf => .sub hn (by simp [nodeChildren]) (ih hf)

/-- Lambda entry preserves its original body's local declaration bound. -/
theorem EnterArgs.scoped {W xs τ body i τ' body' next count}
    (h : EnterArgs W xs τ body i τ' body' next) (hs : TermScoped W count body) :
    TermScoped W count body' := by
  induction h with
  | done => exact hs
  | next hn _ _ ih => exact ih (hs.sub hn (by simp [nodeChildren]))

/-- Evaluating a consumed lambda body reconstructs ordinary value applications. -/
theorem EnterArgs.resume {W xs τ body i τ' body' next}
    (h : EnterArgs W xs τ body i τ' body' next) {Δ v r}
    (he : EvalD W Δ τ' body' v)
    (hr : Derives W Δ (.applyElims v (appElims (xs.drop next)) r)) :
    ∃ f, EvalD W Δ τ body f ∧ Derives W Δ (.applyElims f (appElims (xs.drop i)) r) := by
  induction h with
  | done => exact ⟨v, he, hr⟩
  | next hn hi _ ih =>
    obtain ⟨f, hf, hrest⟩ := ih he hr
    refine ⟨_, .lam hn (Agree.refl _ _ _), ?_⟩
    rw [drop_of_getElem? hi]
    exact .elimsApp (.beta hf) hrest

/-- The lambda-entry loop preserves the engine invariant and records the exact captured environment. -/
theorem enter_lams_loop_spec (W : World) (names : verified_arena.Arena env.NameKey)
    (args : Slice nbe.V) (env1 : nbe.EnvId) (v : nbe.V) :
    ∀ (self : nbe.Engine) body i env2 out,
    nbe.Engine.enter_lams_loop args self env1 body i env2 v = ok out →
    ∀ G Δ τ xs o, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env2 τ →
      List.Forall₂ (ReadsVal (Rd.ofEngine names self)) args.val xs →
      o.Allows Δ → (G.handles.env env2).Refines o →
      (∀ v ∈ args.val, (G.handles.val v).Refines o) → (HasFree W body → o ≠ .independent) →
      ∃ G', GhostExtends G G' (Rd.ofEngine names self) ∧ Inv W G' Δ names out.1 ∧
        EngineExtends G G' (Rd.ofEngine names self) (Rd.ofEngine names out.1) ∧
        ∃ τ', EnvRep (Rd.ofEngine names out.1) out.2.2.2 τ' ∧
          (∀ k, τ.Below k → (∀ a ∈ xs, a.Below k) → τ'.Below k) ∧
          (G'.handles.env out.2.2.2).Refines o ∧
          EnterArgs W xs τ body i.val τ' out.2.1 out.2.2.1.val := by
  partial_induct nbe.Engine.enter_lams_loop
  intro loop ih self body i env2 out h G Δ τ xs o hinv hτ has huo huτ huas hfree
  have hdone : ∀ hret : out = (self, body, i, env2),
      ∃ G', GhostExtends G G' (Rd.ofEngine names self) ∧ Inv W G' Δ names out.1 ∧
        EngineExtends G G' (Rd.ofEngine names self) (Rd.ofEngine names out.1) ∧
        ∃ τ', EnvRep (Rd.ofEngine names out.1) out.2.2.2 τ' ∧
          (∀ k, τ.Below k → (∀ a ∈ xs, a.Below k) → τ'.Below k) ∧
          (G'.handles.env out.2.2.2).Refines o ∧
          EnterArgs W xs τ body i.val τ' out.2.1 out.2.2.1.val := by
    rintro rfl
    exact ⟨G, .refl _ _, hinv, .refl _, τ, hτ, fun _ ht _ => ht, huτ, .done⟩
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  split at hs
  · obtain ⟨view, hv, hs⟩ := bind_eq_ok hs
    obtain ⟨node, hn, hs⟩ := bind_eq_ok hs
    have hw := hinv.world.terms view body node hv hn
    cases node with
    | Lam d b =>
      obtain ⟨arg, ha, hs⟩ := bind_eq_ok hs
      have ha' : args.val[i.val]? = some arg := by
        simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at ha
        split at ha
        · simp at ha
        · rename_i x hx
          cases Result.ok_injective ha
          exact hx
      obtain ⟨a, hai, hra⟩ := readsVals_index has i.val arg ha'
      have hma := List.mem_of_getElem? hai
      obtain ⟨⟨env3, self1⟩, hext, hs⟩ := bind_eq_ok hs
      obtain ⟨hx, hok, hr, -, -, envs, ext, rfl, hold, hnew, hext2, hret⟩ :=
        extend_spec names self env2 arg env3 self1 τ a hinv.store.extended hext hτ hra
      obtain ⟨G1, hinv1, hg1, scopes1, locals1, vals1, huenv1, href1⟩ :=
        hinv.extend hx hok ((extend_clearable hinv.clearable hext).extended) hold hnew hext2 hret hτ.isSome hra.isSome
          (huτ _ huo) (huas arg (List.mem_of_getElem? ha') _ huo)
      have hx := hx.issued (EvaluatorIssuance.of_eq rfl rfl scopes1 locals1 rfl vals1 rfl)
      have henv : (G1.handles.env env3).Refines o :=
        href1.trans (LocalOrigin.Refines.join huτ (huas arg (List.mem_of_getElem? ha')))
      obtain ⟨i1, hi1, hs⟩ := bind_eq_ok hs
      have hi1' : i1.val = i.val + 1 := by
        have ht := UScalar.add_equiv i 1#usize
        rw [hi1] at ht
        exact ht.2.1
      cases Result.ok_injective hs
      obtain ⟨G2, hg2, hinv2, hx2, τ', hτ', hsc, huτ', hpath⟩ :=
        ih _ b i1 env3 out h G1 Δ (τ.push a) xs o hinv1 hr (readsVals_mono has hx)
          huo henv (readsVals_origins hg1 has huas)
          (fun hf => hfree (.sub hw (by simp [nodeChildren]) hf))
      exact ⟨G2, hg1.trans hg2 hx, hinv2, hx.trans hx2, τ', hτ',
        fun k ht has => hsc k (ht.push (has a hma)) has, huτ',
        .next hw hai (hi1' ▸ hpath)⟩
    | _ =>
      cases Result.ok_injective hs
      exact hdone (Result.ok_injective h).symm
  · cases Result.ok_injective hs
    exact hdone (Result.ok_injective h).symm

/-- Lambda entry consumes the first value argument and every following lambda binder. -/
theorem enter_lams_spec {W : World} {names : verified_arena.Arena env.NameKey}
    {args : Slice nbe.V} {self : nbe.Engine} {env body i out G Δ τ xs o}
    (h : nbe.Engine.enter_lams self env body args i = ok out)
    (hinv : Inv W G Δ names self) (hτ : EnvRep (Rd.ofEngine names self) env τ)
    (has : List.Forall₂ (ReadsVal (Rd.ofEngine names self)) args.val xs)
    (huo : o.Allows Δ) (huτ : (G.handles.env env).Refines o)
    (huas : ∀ v ∈ args.val, (G.handles.val v).Refines o)
    (hfree : HasFree W body → o ≠ .independent) :
    ∃ G', GhostExtends G G' (Rd.ofEngine names self) ∧ Inv W G' Δ names out.2 ∧
      EngineExtends G G' (Rd.ofEngine names self) (Rd.ofEngine names out.2) ∧
      ∃ τ', EnvRep (Rd.ofEngine names out.2) out.1.1 τ' ∧
        (∀ k, τ.Below k → (∀ a ∈ xs, a.Below k) → τ'.Below k) ∧
        (G'.handles.env out.1.1).Refines o ∧
        ∃ a, xs[i.val]? = some a ∧
          EnterArgs W xs (τ.push a) body (i.val + 1) τ' out.1.2.1 out.1.2.2.val := by
  unfold nbe.Engine.enter_lams at h
  obtain ⟨arg, ha, h⟩ := bind_eq_ok h
  have ha' : args.val[i.val]? = some arg := by
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at ha
    split at ha
    · simp at ha
    · rename_i x hx
      cases Result.ok_injective ha
      exact hx
  obtain ⟨a, hai, hra⟩ := readsVals_index has i.val arg ha'
  obtain ⟨⟨env1, self1⟩, hext, h⟩ := bind_eq_ok h
  obtain ⟨hx, hok, hr, -, -, envs, ext, rfl, hold, hnew, hext2, hret⟩ :=
    extend_spec names self env arg env1 self1 τ a hinv.store.extended hext hτ hra
  obtain ⟨G1, hinv1, hg1, scopes1, locals1, vals1, huenv1, href1⟩ :=
    hinv.extend hx hok ((extend_clearable hinv.clearable hext).extended) hold hnew hext2 hret hτ.isSome hra.isSome
      (huτ _ huo) (huas arg (List.mem_of_getElem? ha') _ huo)
  have hx := hx.issued (EvaluatorIssuance.of_eq rfl rfl scopes1 locals1 rfl vals1 rfl)
  have henv : (G1.handles.env env1).Refines o :=
    href1.trans (LocalOrigin.Refines.join huτ (huas arg (List.mem_of_getElem? ha')))
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  have hi1' : i1.val = i.val + 1 := by
    have ht := UScalar.add_equiv i 1#usize
    rw [hi1] at ht
    exact ht.2.1
  obtain ⟨⟨self2, body2, i2, env2⟩, hloop, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨G2, hg2, hinv2, hx2, τ', hτ', hsc, huτ', hpath⟩ :=
    enter_lams_loop_spec W names args env arg _ body i1 env1 _ hloop
      G1 Δ (τ.push a) xs o hinv1 hr (readsVals_mono has hx) huo henv
      (readsVals_origins hg1 has huas) hfree
  exact ⟨G2, hg1.trans hg2 hx, hinv2, hx.trans hx2, τ', hτ',
    fun k ht has => hsc k (ht.push (has a (List.mem_of_getElem? hai))) has,
    huτ', a, hai, hi1' ▸ hpath⟩

/-- A prefix of value applications ending at a later argument index. -/
inductive ValuesPrefix (W : World) (Δ : Ctx) (xs : List CVal) :
    Nat → CVal → Nat → CVal → Prop where
  | done {i f} : ValuesPrefix W Δ xs i f i f
  | next {i a f f' j r} : xs[i]? = some a → Derives W Δ (.apply f a f') →
      ValuesPrefix W Δ xs (i + 1) f' j r → ValuesPrefix W Δ xs i f j r

/-- A prefix composes with the remaining value applications. -/
theorem ValuesPrefix.finish {W Δ xs i f j g r} (h : ValuesPrefix W Δ xs i f j g)
    (hr : Derives W Δ (.applyElims g (appElims (xs.drop j)) r)) :
    Derives W Δ (.applyElims f (appElims (xs.drop i)) r) := by
  induction h with
  | done => exact hr
  | next hi ha _ ih =>
    rw [drop_of_getElem? hi]
    exact .elimsApp ha (ih hr)

/-- Value application prefixes persist as local declarations grow. -/
theorem ValuesPrefix.locals_mono {W Δ xs i f j g} (h : ValuesPrefix W Δ xs i f j g)
    {Δ'} (hx : FrameExtends Δ Δ') : ValuesPrefix W Δ' xs i f j g := by
  induction h with
  | done => exact .done
  | next hi ha _ ih => exact .next hi (ha.locals_mono hx) ih

/-- Value application prefixes replay after local-table growth. -/
theorem ValuesPrefix.atOrigin_grow {W G G' o Δ xs i f j g}
    (hT : LocalTable.Grows G.locals G'.locals)
    (h : AtOrigin G o Δ fun Δ'' => ValuesPrefix W Δ'' xs i f j g) :
    AtOrigin G' o Δ fun Δ'' => ValuesPrefix W Δ'' xs i f j g := by
  intro Δ'' hc ho hp hs
  have hd := h (Δ''.restrictTo G.locals) rfl (by cases o <;> exact ho) hp hs
  refine hd.locals_mono ⟨rfl, fun k l hl => ?_⟩
  rw [hc]
  exact hT _ _ _ hl

/-- A consumed lambda path reconstructs a value application prefix. -/
theorem EnterArgs.prefix {W xs τ body i τ' body' next}
    (h : EnterArgs W xs τ body i τ' body' next) {Δ v}
    (he : EvalD W Δ τ' body' v) :
    ∃ f, EvalD W Δ τ body f ∧ ValuesPrefix W Δ xs i f next v := by
  induction h with
  | done => exact ⟨v, he, .done⟩
  | next hn hi _ ih =>
    obtain ⟨f, hf, hrest⟩ := ih he
    exact ⟨_, .lam hn (Agree.refl _ _ _), .next hi (.beta hf) hrest⟩

end Kernel.Proof.Nbe
