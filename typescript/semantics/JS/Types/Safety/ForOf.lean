import JS.Types.Safety.ForDecl

/-!
# `for`-`of` loops

`for (let p of e) body` and `for (const p of e) body` over an array, a tuple or a string: the
iterable is evaluated with the loop's names in their temporal dead zone, then each iteration binds
the pattern to the next element in a record of its own and runs the body there; an iteration that
leaves the loop closes the iterator, which for the built-in iterators does nothing. The iterator is
an object the store typing does not type, so evaluation between its steps leaves it as it is; its
steps are typed steps only from before its allocation, so outcomes are stated from there.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

/-! ## Steps within a later record -/

/-- A step within a record allocated after `s`, whose outer record is `env`, is a step of `env`
from `s`. -/
theorem Step.within {W W₁ W₃ : StoreTy} {s s₁ s₃ : State} {env n : EnvLoc} {r : EnvRec}
    {sm₀ sm : Summary} {inits : List String} (hs : StoreOK W s) (henv : ∃ e, s.env? env = some e)
    (hpre : Step W s W₁ s₁ env sm₀ []) (hle : s.envs.size ≤ n) (hn₁ : s₁.env? n = some r)
    (hr : r.outer = some env) (hst : Step W₁ s₁ W₃ s₃ n sm inits) :
    Step W s W₃ s₃ env (sm₀ ++ sm) [] where
  ext := hpre.ext.trans hst.ext
  ok := hst.ok
  preserves := hpre.preserves.trans hpre.ext (fun l d h h' => (hpre.newObjs l d h h').1) hst.preserves
  assigns := by
    intro l bs x t e e₃ hwl hm he he₃
    have hlt := Logic.lt_of_env? he
    obtain ⟨e₁, he₁, _⟩ := hpre.preserves.envs l e he
    have hwl₁ := (hpre.ext.2 l bs hwl).1
    have hln : l ≠ n := fun h => by subst h; exact absurd hle (Nat.not_le.mpr hlt)
    have hres : ∀ {y}, Resolves s₁ n y l → Resolves s env y l := by
      intro y hres
      cases hres with
      | here _ _ => exact absurd rfl hln
      | outer he' _ _ ho hres' =>
        rw [hn₁] at he'; cases he'
        rw [hr] at ho; cases ho
        exact hpre.preserves.resolves_back hs hres' henv
    have step₂ : e₃.vars.lookup x = e₁.vars.lookup x ∨ (x ∈ sm.assigned ∧ Resolves s env x l) ∨
        (sm.calls = true ∧ x ∈ W.shared l) := by
      rcases hst.assigns l bs x t e₁ e₃ hwl₁ hm he₁ he₃ with h | ⟨ha, hr'⟩ | ⟨hc, hsh⟩ | ⟨_, hl⟩
      · exact .inl h
      · exact .inr (.inl ⟨ha, hres hr'⟩)
      · exact .inr (.inr ⟨hc, by rw [← (hpre.ext.2 l bs hwl).2]; exact hsh⟩)
      · exact absurd hl hln
    rcases hpre.assigns l bs x t e e₁ hwl hm he he₁ with h₁ | ⟨ha, hr₁⟩ | ⟨hc, hsh⟩ | ⟨hi, _⟩
    · rcases step₂ with h | ⟨ha, hr'⟩ | ⟨hc, hsh⟩
      · exact .inl (h.trans h₁)
      · exact .inr (.inl ⟨by simp [ha], hr'⟩)
      · exact .inr (.inr (.inl ⟨by simp [hc], hsh⟩))
    · exact .inr (.inl ⟨by simp [ha], hr₁⟩)
    · exact .inr (.inr (.inl ⟨by simp [hc], hsh⟩))
    · cases hi
  newObjs := by
    intro l d h h'
    cases h₁ : W₁.objs l with
    | none =>
      obtain ⟨hge, hk⟩ := hst.newObjs l d h h₁
      exact ⟨Nat.le_trans hpre.preserves.objs_size hge, hk⟩
    | some d₁ =>
      have hd := hst.ext.1 l d₁ h₁
      rw [h] at hd
      exact Option.some.inj hd ▸ hpre.newObjs l d₁ h₁ h'
  newEnvs := by
    intro l bs h h'
    cases h₁ : W₁.envs l with
    | none => exact Nat.le_trans hpre.preserves.envs_size (hst.newEnvs l bs h h₁)
    | some bs₁ => exact hpre.newEnvs l bs₁ h₁ h'
  closures := hst.closures ∘ hpre.closures

/-- An outcome within a record allocated after `s`, seen from its outer record; its results keep
the steps within the record. -/
theorem Out.within {α : Type} {W W₁ W₂ : StoreTy} {s s₁ s₂ : State} {env n : EnvLoc} {r : EnvRec}
    {sm₀ sm₁ sm₂ : Summary} {inits : List String} {R : StoreTy → α → State → Prop}
    {o : Except Abort α × State} (hs : StoreOK W s) (henv : ∃ e, s.env? env = some e)
    (hpre : Step W s W₁ s₁ env sm₀ []) (hle : s.envs.size ≤ n) (hn₁ : s₁.env? n = some r)
    (hr : r.outer = some env) (hin : Step W₁ s₁ W₂ s₂ n sm₁ inits) (h : Out W₂ s₂ n sm₂ inits R o) :
    Out W s env (sm₀ ++ (sm₁ ++ sm₂)) []
      (fun W' a s' => Step W₁ s₁ W' s' n (sm₁ ++ sm₂) inits ∧ Step W₂ s₂ W' s' n sm₂ inits ∧ R W' a s') o := by
  have hfull : ∀ W' s', Step W₂ s₂ W' s' n sm₂ inits → Step W₁ s₁ W' s' n (sm₁ ++ sm₂) inits :=
    fun W' s' hst => Step.trans hpre.ok ⟨r, hn₁⟩ hin hst
  rcases o with ⟨res, s'⟩
  rcases res with e | a
  · cases e with
    | throw v =>
      obtain ⟨W', hst, hv⟩ := h
      exact ⟨W', Step.within hs henv hpre hle hn₁ hr (hfull W' s' hst), hv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h
  · obtain ⟨W', hst, hRa⟩ := h
    exact ⟨W', Step.within hs henv hpre hle hn₁ hr (hfull W' s' hst), hfull W' s' hst, hst, hRa⟩

/-- Outcomes from an earlier state compose along `bind` after a step from it. -/
theorem Out.bindVia {α β : Type} {W W₁ : StoreTy} {s s₁ : State} {env : EnvLoc} {sm₀ sm₁ sm : Summary}
    {R₁ : StoreTy → α → State → Prop} {R : StoreTy → β → State → Prop} {c : M α} {d : α → M β}
    (hs : StoreOK W s) (henv : ∃ e, s.env? env = some e) (hpre : Step W s W₁ s₁ env sm₀ [])
    (h₁ : Out W₁ s₁ env sm₁ [] R₁ (run c s₁))
    (h₂ : ∀ W₂ a s₂, Step W₁ s₁ W₂ s₂ env sm₁ [] → R₁ W₂ a s₂ → Out W s env sm [] R (run (d a) s₂))
    (ha : ∀ x ∈ (sm₀ ++ sm₁).assigned, x ∈ sm.assigned) (hc : (sm₀ ++ sm₁).calls = true → sm.calls = true) :
    Out W s env sm [] R (run (c >>= d) s₁) := by
  rw [run_bind]
  generalize run c s₁ = o at h₁ ⊢
  rcases o with ⟨res, s₂⟩
  rcases res with e | a
  · cases e with
    | throw v =>
      obtain ⟨W', hst, hv⟩ := h₁
      exact ⟨W', (Step.trans hs henv hpre hst).mono ha hc (fun _ h => h), hv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h₁
  · obtain ⟨W', hst, hR⟩ := h₁; exact h₂ W' a s₂ hst hR

/-! ## The iterator -/

/-- The iterator `it`, with the `next` method `nf`, of a `for`-`of` loop over the value `v` of type
`src` under `σ`, which the store typing does not type: an array iterator over the array or tuple
`v`, or a string iterator over the string `v`. -/
def OfIter (W : StoreTy) (s : State) (it nf : Loc) (σ : List (String × Ty)) (src : Ty) (v : Value) : Prop :=
  s.intrinsics.objectPrototype < s.objs.size ∧ Logic.CellsWF s ∧ ValueHasType W v (src.subst σ) ∧
  W.objs it = none ∧ (∀ d, W.objs nf = some d → d.storage = false) ∧
  ((∃ l i fo, v = .object l ∧ l ≠ it ∧
      s.obj? it = some (Logic.arrayIterator s.intrinsics.arrayIteratorPrototype l i) ∧
      s.intrinsics.arrayIteratorPrototype < it ∧ s.obj? nf = some fo ∧
      fo.kind = .builtin "%ArrayIteratorPrototype%.next" ∧
      ((∃ t ro, src = .array t ro) ∨ (∃ ts ro, src = .tuple ts ro))) ∨
   (∃ str pos fo, v = .string str ∧ (src = .string ∨ ∃ x, src = .lit (.str x)) ∧
      s.obj? it = some (stringIterator s.intrinsics.stringIteratorPrototype str pos) ∧
      s.intrinsics.stringIteratorPrototype < it ∧ s.obj? nf = some fo ∧
      fo.kind = .builtin "%StringIteratorPrototype%.next"))

/-- A step of the iterator `it`: it changes, and a result object is added. -/
def IterStepped (s s' : State) (it : Loc) : Prop :=
  ∃ o₀ o res, s.obj? it = some o₀ ∧ KindGrows o₀.kind o.kind ∧ s' = Logic.stepped s it o res ∧
    Logic.ObjWF s it o ∧ Logic.ObjWF s' s.objs.size res ∧ ∀ c, res.kind ≠ .closure c

section iter

variable {W : StoreTy} {s : State} {it nf : Loc} {σ : List (String × Ty)} {src : Ty} {v : Value}

theorem OfIter.it_lt (h : OfIter W s it nf σ src v) : it < s.objs.size := by
  obtain ⟨_, _, _, _, _, ⟨_, _, _, _, _, hit, _⟩ | ⟨_, _, _, _, _, hit, _⟩⟩ := h <;> exact Logic.lt_of_obj? hit

/-- The iteration as the destructuring of an array pattern sees it. -/
theorem OfIter.srcAt (hs : StoreOK W s) (h : OfIter W s it nf σ src v) : ∃ i, SrcAt W s it nf σ src 0 i := by
  obtain ⟨hop, hc, hv, _, _, ⟨l, i, fo, rfl, hne, hit, haip, hfo, hfk, hsrc⟩ |
    ⟨str, pos, fo, rfl, hstr, hit, hsip, hfo, hfk⟩⟩ := h
  · rcases hsrc with ⟨t, ro, rfl⟩ | ⟨ts, ro, rfl⟩
    · obtain ⟨l', he, hview⟩ := hv.arrayView hs
      cases he
      obtain ⟨o, len, w, ho, hk, _⟩ := hview.obj
      exact ⟨i, hop, hc, .inl ⟨l, o, len, w, fo, ho, hk, hne, hit, haip, hfo, hfk,
        .inl ⟨t, ro, rfl, hview, Nat.zero_le _⟩⟩⟩
    · obtain ⟨l', he, hview⟩ := hv.tupleView hs
      cases he
      obtain ⟨l'', o, w, he', ho, hk, hpos⟩ := hv.tupleObj hs
      cases he'
      exact ⟨i, hop, hc, .inl ⟨l, o, ts.length, w, fo, ho, hk, hne, hit, haip, hfo, hfk,
        .inr ⟨ts, ro, rfl, hview, rfl, hpos⟩⟩⟩
  · exact ⟨pos, hop, hc, .inr ⟨str, pos, fo, hstr, hit, hsip, hfo, hfk⟩⟩

/-- Closing the iterator does nothing. -/
theorem OfIter.close (hs : StoreOK W s) (hl : LibraryOK W s) (h : OfIter W s it nf σ src v) (k : Nat) :
    run (iteratorClose (callFunction k) ⟨it, .object nf⟩) s = (.ok ⟨⟩, s) := by
  obtain ⟨i, hsrc⟩ := h.srcAt hs
  exact hsrc.close hl k

/-- Evaluation between steps of the iterator keeps it. -/
theorem OfIter.transfer {W' : StoreTy} {s' : State} {env : EnvLoc} {sm : Summary} {inits : List String}
    (h : OfIter W s it nf σ src v) (hst : Step W s W' s' env sm inits) : OfIter W' s' it nf σ src v := by
  have hp := hst.preserves
  have hitl := h.it_lt
  obtain ⟨hop, _, hv, hW, hnf, hcase⟩ := h
  have keep : ∀ l o, s.obj? l = some o → (∀ d, W.objs l = some d → d.storage = false) → s'.obj? l = some o :=
    fun l o ho hd => (hp.objs l o ho).resolve_left fun ⟨d, hd', hs⟩ => by simp [hd d hd'] at hs
  have hkeepit : ∀ o, s.obj? it = some o → s'.obj? it = some o :=
    fun o ho => keep it o ho fun d h => by rw [hW] at h; cases h
  have hW' : W'.objs it = none := by
    cases h' : W'.objs it with
    | none => rfl
    | some d => exact absurd (hst.newObjs it d h' hW).1 (Nat.not_le.mpr hitl)
  have hnf' : ∀ fo, s.obj? nf = some fo → (∀ d, W'.objs nf = some d → d.storage = false) := by
    intro fo hfo d hd
    cases h0 : W.objs nf with
    | some d₀ =>
      have := hst.ext.1 nf d₀ h0
      rw [hd] at this; cases this
      exact hnf _ h0
    | none => exact absurd (hst.newObjs nf d hd h0).1 (Nat.not_le.mpr (Logic.lt_of_obj? hfo))
  refine ⟨by rw [hp.intrinsics]; exact Nat.lt_of_lt_of_le hop hp.objs_size, hst.ok.cells,
    ValueHasType.mono hst.ext _ hv, hW', ?_, ?_⟩
  · rcases hcase with ⟨_, _, fo, _, _, _, _, hfo, _⟩ | ⟨_, _, fo, _, _, _, _, hfo, _⟩ <;> exact hnf' fo hfo
  · rcases hcase with ⟨l, i, fo, hvl, hne, hit, haip, hfo, hfk, hsrc⟩ | ⟨str, pos, fo, hvs, hstr, hit, hsip, hfo, hfk⟩
    · exact .inl ⟨l, i, fo, hvl, hne, by rw [hp.intrinsics]; exact hkeepit _ hit, by rw [hp.intrinsics]; exact haip,
        keep nf fo hfo hnf, hfk, hsrc⟩
    · exact .inr ⟨str, pos, fo, hvs, hstr, by rw [hp.intrinsics]; exact hkeepit _ hit,
        by rw [hp.intrinsics]; exact hsip, keep nf fo hfo hnf, hfk⟩

theorem StoreOK.objs_size_none (hs : StoreOK W s) : W.objs s.objs.size = none := by
  cases h : W.objs s.objs.size with
  | none => rfl
  | some d =>
    obtain ⟨o, ho, _⟩ := hs.objs _ d h
    exact absurd (Logic.lt_of_obj? ho) (Nat.lt_irrefl _)

/-- GetIterator of a value of an iterable type: a new iterator of the loop. -/
theorem OfIter.start (hs : StoreOK W s) (hl : LibraryOK W s) (hv : ValueHasType W v (src.subst σ)) {u : Ty}
    (hu : src.iterElem = some u) (k : Nat) :
    ∃ nf o, run (getIterator (callFunction (k + 1)) v) s =
        (.ok ⟨s.objs.size, .object nf⟩, { s with objs := s.objs.push o }) ∧ (∀ c, o.kind ≠ .closure c) ∧
      Logic.ObjWF s s.objs.size o ∧ OfIter W { s with objs := s.objs.push o } s.objs.size nf σ src v := by
  obtain ⟨oo, hoo, _⟩ := hl.objectProto
  have hop := Logic.lt_of_obj? hoo
  have hW0 := hs.objs_size_none
  have hobj : ∀ (o : Obj) l, l < s.objs.size → ({ s with objs := s.objs.push o } : State).obj? l = s.obj? l := by
    intro o l hl; simp [State.obj?, Array.getElem?_push, Nat.ne_of_lt hl]
  have arr : ∀ {l : Loc} {t : Ty}, v = .object l → ArrayView W s l t →
      ((∃ t ro, src = .array t ro) ∨ (∃ ts ro, src = .tuple ts ro)) →
      ∃ nf o, run (getIterator (callFunction (k + 1)) v) s =
          (.ok ⟨s.objs.size, .object nf⟩, { s with objs := s.objs.push o }) ∧ (∀ c, o.kind ≠ .closure c) ∧
        Logic.ObjWF s s.objs.size o ∧ OfIter W { s with objs := s.objs.push o } s.objs.size nf σ src v := by
    intro l t hvl hview hsrc
    obtain ⟨nf, hrun, ao, w, e, c, fo, hao, hnp, hfo, hfk⟩ := run_getIterator_array hs hl hview k
    obtain ⟨ao', w', e', c', f, fo', hao', hnp', _, _, _, hfs⟩ := hl.arrayNext
    rw [hao] at hao'; cases hao'
    rw [hnp] at hnp'; cases hnp'
    obtain ⟨ol, len, wl, hol, _, _⟩ := hview.obj
    have hll := Logic.lt_of_obj? hol
    have haip := Logic.lt_of_obj? hao
    have hnfl := Logic.lt_of_obj? hfo
    have hwf : Logic.ObjWF s s.objs.size (Logic.arrayIterator s.intrinsics.arrayIteratorPrototype l 0) :=
      ⟨fun p hp => by simp [Logic.arrayIterator] at hp; rw [← hp]; exact haip,
        fun _ h => by simp [Logic.arrayIterator] at h, trivial⟩
    subst hvl
    exact ⟨nf, _, hrun, fun _ h => by simp [Logic.arrayIterator] at h, hwf, Nat.lt_of_lt_of_le hop (by simp),
      hs.cells.pushObj ⟨fun p hp => by simp [Logic.arrayIterator] at hp; rw [← hp]; exact haip,
        fun _ h => by simp [Logic.arrayIterator] at h, trivial⟩, hv, hW0, hfs, .inl ⟨l, 0, fo, rfl, Nat.ne_of_lt hll, by simp, by simpa using haip,
        by rw [hobj _ _ hnfl]; exact hfo, hfk, hsrc⟩⟩
  have strs : ∀ {str : JSString}, v = .string str → (src = .string ∨ ∃ x, src = .lit (.str x)) →
      ∃ nf o, run (getIterator (callFunction (k + 1)) v) s =
          (.ok ⟨s.objs.size, .object nf⟩, { s with objs := s.objs.push o }) ∧ (∀ c, o.kind ≠ .closure c) ∧
        Logic.ObjWF s s.objs.size o ∧ OfIter W { s with objs := s.objs.push o } s.objs.size nf σ src v := by
    intro str hvs hstr
    subst hvs
    obtain ⟨nf, hrun, so, w, e, c, fo, hso, hnp, hfo, hfk⟩ := run_getIterator_string hs hl str k
    obtain ⟨so', w', e', c', f, fo', hso', hnp', _, _, _, hfs⟩ := hl.stringNext
    rw [hso] at hso'; cases hso'
    rw [hnp] at hnp'; cases hnp'
    have hsip := Logic.lt_of_obj? hso
    have hnfl := Logic.lt_of_obj? hfo
    have hwf : Logic.ObjWF s s.objs.size (stringIterator s.intrinsics.stringIteratorPrototype str 0) :=
      ⟨fun p hp => by simp [stringIterator] at hp; rw [← hp]; exact hsip, fun _ h => by simp [stringIterator] at h,
        trivial⟩
    exact ⟨nf, _, hrun, fun _ h => by simp [stringIterator] at h, hwf, Nat.lt_of_lt_of_le hop (by simp),
      hs.cells.pushObj ⟨fun p hp => by simp [stringIterator] at hp; rw [← hp]; exact hsip,
        fun _ h => by simp [stringIterator] at h, trivial⟩, hv, hW0, hfs, .inr ⟨str, 0, fo, rfl, hstr, by simp, by simpa using hsip,
        by rw [hobj _ _ hnfl]; exact hfo, hfk⟩⟩
  cases src with
  | array t ro =>
    obtain ⟨l, rfl, hview⟩ := hv.arrayView hs
    exact arr rfl hview (.inl ⟨t, ro, rfl⟩)
  | tuple ts ro =>
    obtain ⟨l, rfl, hview⟩ := hv.tupleView hs
    exact arr rfl hview (.inr ⟨ts, ro, rfl⟩)
  | string =>
    obtain ⟨x, hx⟩ : ∃ x, v = .string x := by simpa [ValueHasType] using hv
    exact strs hx (.inl rfl)
  | lit l =>
    cases l with
    | str y => exact strs (by simpa [ValueHasType] using hv) (.inr ⟨y, rfl⟩)
    | _ => simp [Ty.iterElem] at hu
  | _ => simp [Ty.iterElem] at hu

/-- A step of the iterator: the next element, of the element type, with the iterator kept; or
none, when it is done. -/
theorem OfIter.step (hs : StoreOK W s) (h : OfIter W s it nf σ src v) {u : Ty} (hu : src.iterElem = some u)
    (k : Nat) :
    (∃ x s', run (iteratorStepValue (callFunction (k + 1)) ⟨it, .object nf⟩) s = (.ok (some x), s') ∧
      ValueHasType W x (u.subst σ) ∧ x.Valid s' ∧ OfIter W s' it nf σ src v ∧ IterStepped s s' it) ∨
    (∃ s', run (iteratorStepValue (callFunction (k + 1)) ⟨it, .object nf⟩) s = (.ok none, s') ∧
      IterStepped s s' it) := by
  obtain ⟨hop, hc, hv, hW, hnf, hcase⟩ := h
  have hresWF : ∀ (o' : Obj) (v : Value) (done : Bool), v.Valid s →
      Logic.ObjWF (Logic.stepped s it o' (Logic.iterResult s.intrinsics.objectPrototype v done)) s.objs.size
        (Logic.iterResult s.intrinsics.objectPrototype v done) := by
    intro o' v done hvv
    refine ⟨fun p hp => by cases hp; exact hop, fun kp hkp => ?_, trivial⟩
    simp only [Logic.iterResult, List.mem_cons, List.not_mem_nil, or_false] at hkp
    rcases hkp with rfl | rfl
    · exact Value.Valid.mono (by simp [Logic.stepped]) hvv
    · trivial
  have hresk : ∀ (v : Value) (done : Bool) c, (Logic.iterResult s.intrinsics.objectPrototype v done).kind ≠ .closure c :=
    fun _ _ _ h => by simp [Logic.iterResult] at h
  rcases hcase with ⟨l, i, fo, rfl, hne, hit, haip, hfo, hfk, hsrc⟩ | ⟨str, pos, fo, rfl, hstr, hit, hsip, hfo, hfk⟩
  · have hitl := Logic.lt_of_obj? hit
    have hview : ArrayView W s l (u.subst σ) := by
      rcases hsrc with ⟨t, ro, rfl⟩ | ⟨ts, ro, rfl⟩
      · simp only [Ty.iterElem, Option.some.injEq] at hu
        subst hu
        obtain ⟨l', he, hview⟩ := hv.arrayView hs
        cases he
        exact hview
      · simp only [Ty.iterElem, Option.some.injEq] at hu
        subst hu
        obtain ⟨l', he, hview⟩ := hv.tupleView hs
        cases he
        exact hview
    obtain ⟨o, len, w, ho, hk, _⟩ := hview.obj
    have hiterWF : ∀ g, Logic.ObjWF s it
        { kind := .generator .arrayIterator g, proto := some s.intrinsics.arrayIteratorPrototype } :=
      fun g => ⟨fun p hp => by cases hp; exact haip, fun kp hkp => by simp at hkp, trivial⟩
    rcases run_iterStep_array hc hit hview ho hk hne hfo hfk k with ⟨x, _, hrun, hxv, hxt, _⟩ | ⟨_, hrun⟩
    · have hr := IterOnly.stepped (o := Logic.arrayIterator s.intrinsics.arrayIteratorPrototype l (i + 1))
        (res := Logic.iterResult s.intrinsics.objectPrototype x false) hitl
        (fun _ h => by simp [Logic.arrayIterator] at h) (hresk x false)
      have hnfl := Logic.lt_of_obj? hfo
      have hnfit : nf ≠ it := by intro h; rw [h, hit] at hfo; cases hfo; simp [Logic.arrayIterator] at hfk
      refine .inl ⟨x, _, hrun, hxt, Value.Valid.mono (by simp [Logic.stepped]) hxv,
        ⟨Nat.lt_of_lt_of_le hop (by simp [Logic.stepped]), cells_stepped hc (hiterWF _) (hresWF _ x false hxv), hv,
          hW, hnf, .inl ⟨l, i + 1, fo, rfl, hne, by rw [Logic.Iterating.obj?_stepped hitl]; simp [Nat.ne_of_lt hitl],
            haip, by rw [hr.objs nf hnfl hnfit]; exact hfo, hfk, hsrc⟩⟩,
        _, _, _, hit, .inr (.inr ⟨_, _, _, rfl, rfl⟩), rfl, hiterWF _, hresWF _ x false hxv, hresk x false⟩
    · exact .inr ⟨_, hrun, _, _, _, hit, .inr (.inr ⟨_, _, _, rfl, rfl⟩), rfl, hiterWF _,
        hresWF _ .undefined true trivial, hresk .undefined true⟩
  · have hitl := Logic.lt_of_obj? hit
    have hiterWF : ∀ g, Logic.ObjWF s it
        { kind := .generator .stringIterator g, proto := some s.intrinsics.stringIteratorPrototype } :=
      fun g => ⟨fun p hp => by cases hp; exact hsip, fun kp hkp => by simp at hkp, trivial⟩
    have hu' : u = .string := by rcases hstr with rfl | ⟨x, rfl⟩ <;> simpa [Ty.iterElem, eq_comm] using hu
    subst hu'
    rcases run_iterStep_string hit hfo hfk k with ⟨_, hrun⟩ | ⟨_, hrun⟩
    · have hnfl := Logic.lt_of_obj? hfo
      have hnfit : nf ≠ it := by intro h; rw [h, hit] at hfo; cases hfo; simp [stringIterator] at hfk
      have hr := IterOnly.stepped (o := stringIterator s.intrinsics.stringIteratorPrototype str
        (pos + Builtins.Iterator.codeUnitCount str pos))
        (res := Logic.iterResult s.intrinsics.objectPrototype
          (.string (str.substring pos (pos + Builtins.Iterator.codeUnitCount str pos))) false) hitl
        (fun _ h => by simp [stringIterator] at h) (hresk _ false)
      refine .inl ⟨_, _, hrun, by simp [ValueHasType], trivial,
        ⟨Nat.lt_of_lt_of_le hop (by simp [Logic.stepped]), cells_stepped hc (hiterWF _) (hresWF _ _ false trivial),
          hv, hW, hnf, .inr ⟨str, _, fo, rfl, hstr, by rw [Logic.Iterating.obj?_stepped hitl]; simp [Nat.ne_of_lt hitl]; rfl,
            hsip, by rw [hr.objs nf hnfl hnfit]; exact hfo, hfk⟩⟩,
        _, _, _, hit, .inr (.inr ⟨_, _, _, rfl, rfl⟩), rfl, hiterWF _, hresWF _ _ false trivial, hresk _ false⟩
    · exact .inr ⟨_, hrun, _, _, _, hit, .inr (.inr ⟨_, _, _, rfl, rfl⟩), rfl, hiterWF _,
        hresWF _ .undefined true trivial, hresk .undefined true⟩

/-- With no fuel for the call of `next`, the step runs out of fuel. -/
theorem OfIter.step_zero (h : OfIter W s it nf σ src v) :
    run (iteratorStepValue (callFunction 0) ⟨it, .object nf⟩) s = (.error .outOfFuel, s) := by
  obtain ⟨_, _, _, _, _, ⟨_, _, fo, _, _, _, _, hfo, hfk, _⟩ | ⟨_, _, fo, _, _, _, _, hfo, hfk⟩⟩ := h <;>
    simp [iteratorStepValue, iteratorStep, run_bind, callValue, Logic.run_isCallable_builtin hfo hfk,
      callFunction, run_throw]

/-- An operation whose outcomes, from a state where the iterator is the loop's, are typed: closing
the iterator when it throws keeps them. -/
theorem Out.closeAbrupt {α : Type} {env : EnvLoc} {sm : Summary} {R : StoreTy → α → State → Prop}
    {x : M α} {s₁ : State} {k : Nat} (h : OfIter W s it nf σ src v) (hl : LibraryOK W s)
    (ho : Out W s env sm [] R (run x s₁)) :
    Out W s env sm [] R (run (closeIfAbrupt (callFunction k) ⟨it, .object nf⟩ x) s₁) := by
  unfold JS.closeIfAbrupt
  rw [Logic.run_tryCatch]
  generalize run x s₁ = o at ho ⊢
  rcases o with ⟨res, s'⟩
  rcases res with e | a
  · cases e with
    | throw v' =>
      obtain ⟨W', hst, hvv⟩ := ho
      obtain ⟨i, hsrc⟩ := (h.transfer hst).srcAt hst.ok
      dsimp only
      rw [hsrc.closeThrow (hl.step hst) k v']
      exact ⟨W', hst, hvv⟩
    | outOfFuel => dsimp only; rw [run_throw]; trivial
    | limit _ => dsimp only; rw [run_throw]; trivial
    | unsupported _ => dsimp only; rw [run_throw]; exact ho
  · exact ho

end iter

/-- Binding a pattern of names to a value initializes its names. -/
theorem safe_bindNames {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)}
    {Ψ : Flow} {p : Pattern} {τ : Ty} {Φ' : Fl} {v : Value} (ht : Typed W s env Γ σ Ψ) (hp : p.isNames = true)
    (hb : BindsPattern Γ (some Ψ) p τ 0 Φ') (hv : ValueHasType W v (τ.subst σ)) (hvv : v.Valid s)
    (hdecl : DeclaredIn s env p.names) (k : Nat) :
    Out W s env {} p.names (fun W' _ s' => EnvMatches W' s' env Γ σ Φ' ∧ InitIn s' env p.names)
      (run (bindPattern (k + 1) env .init p v) s) := by
  cases hb with
  | ident hx hsub _ =>
    rw [bindPattern_ident]
    exact initializeBinding_out ht hx hdecl hv hsub hvv
  | array hr hbe =>
    rename_i elems rest
    simp only [Pattern.isNames, Bool.and_eq_true, List.all_eq_true] at hp
    exact safe_bindArray ht (fun el hel => by
        have := hp.1 el hel
        rcases el with _ | q
        · simp at this
        · cases q with
          | ident y => exact ⟨y, rfl⟩
          | _ => simp at this)
      (fun q hq => by
        subst hq
        have := hp.2
        cases q with
        | ident y => exact ⟨y, rfl⟩
        | _ => simp at this)
      hbe hr hv (fun _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _) hdecl k
  | default => simp [Pattern.isNames] at hp
  | object => simp [Pattern.isNames] at hp

theorem evalForOf_succ {n : Nat} {env : EnvLoc} {L : List String} {kind : Option DeclKind} {target : Pattern}
    {r : IteratorRecord} {body : Stmt} (hk : kind = some .let ∨ kind = some .const) :
    evalForOf (n + 1) env L kind target r body = (do
      match ← iteratorStepValue (callFunction n) r with
      | some v =>
        let c ← (do
          let ienv ← closeIfAbrupt (callFunction n) r (do
            let ienv ← allocEnv { outer := some env }
            for x in target.boundNames do declare ienv x (kind = some .let) none
            bindPattern n ienv .init target v
            pure ienv)
          closeIfAbrupt (callFunction n) r (evalStmt n ienv body))
        if (!loopContinues c L) = true then do
          iteratorClose (callFunction n) r
          pure (exitBreakable c)
        else evalForOf n env L kind target r body
      | _ => pure .normal) := by
  rcases hk with rfl | rfl <;> simp only [evalForOf, bind_assoc] <;> congr 1 <;> funext o <;> cases o <;> rfl


/-! ## The loop -/

/-- The iterations of a `for`-`of` loop, from before the allocation of its iterator: each binds
the pattern to the next element in a record of its own and runs the body there. -/
theorem safe_forOfBody {k : Nat} (ihs : ∀ j ≤ k, StmtSafe FragmentStmt j) {Γ : Ctx}
    {σ : List (String × Ty)} {env : EnvLoc} {L : List String} {kd : DeclKind} {target : Pattern}
    {iter : Expr} {body : Stmt} {decls : List (String × VarTy)} {u : Ty} {Φh : Flow} {Φb Φe : Fl}
    {J : Jumps} {W₀ : StoreTy} {s₀ : State} {it nf : Loc} {src : Ty} {v₀ : Value}
    (hk : kd = .let ∨ kd = .const) (hp : target.isNames = true) (hn : decls.map (·.1) = target.names)
    (hmut : decls.all (fun d => d.2.mutable == (kd == .let)) = true)
    (hfresh : Γ.fresh (decls.map (·.1)) = true) (hwfd : decls.all (Γ.wf ·.2.ty) = true)
    (hbp : BindsPattern (Γ.extend decls) (some (Φh.declare target.names)) target u 0 Φb)
    (hQ : FragmentStmt body) (hdb : HasStmt ((Γ.extend decls).pushJump (.loop L)) Φb [] body Φe J)
    (hle₁ : Fl.le Γ (Φe.map (·.drop target.names)) (some Φh) = true)
    (hle₂ : Fl.le Γ ((J.flow (isContinue L)).map (·.drop target.names)) (some Φh) = true)
    (hc : Γ.Covers (Stmt.forOf (some kd) target iter body).summary) (hu : src.iterElem = some u)
    (hs₀ : StoreOK W₀ s₀) (henv₀ : ∃ e, s₀.env? env = some e) (hl₀ : LibraryOK W₀ s₀)
    (hfc₀ : FragmentClosures s₀) (hit₀ : s₀.objs.size ≤ it) :
    ∀ n ≤ k, ∀ {W : StoreTy} {s : State},
      Step W₀ s₀ W s env (Stmt.forOf (some kd) target iter body).summary [] →
      OfIter W s it nf σ src v₀ → Typed W s env Γ σ Φh →
      Out W₀ s₀ env (Stmt.forOf (some kd) target iter body).summary []
        (StmtR env Γ σ (Fl.join (some Φh) ((J.flow isBreak).map (·.drop target.names)))
          ((J.rest (isLoopJump L)).mapFlows (·.drop target.names)))
        (run (evalForOf n env L (some kd) target ⟨it, .object nf⟩ body) s) := by
  generalize hS : (Stmt.forOf (some kd) target iter body).summary = S at hc ⊢
  have hS' : S = target.summary ++ iter.summary ++ body.summary := by rw [← hS]; simp only [Stmt.summary]
  have hbodyS : (∀ x ∈ body.summary.assigned, x ∈ S.assigned) ∧ (body.summary.calls = true → S.calls = true) :=
    ⟨fun x hx => by rw [hS']; simp [hx], fun h => by rw [hS']; simp [h]⟩
  have hcovb : (Γ.extend decls).Covers body.summary := fun y hy => hc y (by rw [hS']; simp [hy])
  have sub2 : ∀ {a b : Summary}, (∀ x ∈ a.assigned, x ∈ S.assigned) → (a.calls = true → S.calls = true) →
      (∀ x ∈ b.assigned, x ∈ S.assigned) → (b.calls = true → S.calls = true) →
      (∀ x ∈ (a ++ b).assigned, x ∈ S.assigned) ∧ ((a ++ b).calls = true → S.calls = true) :=
    fun ha hca hb hcb => ⟨fun x hx => by
      rw [Summary.append_assigned, List.mem_append] at hx; rcases hx with h | h
      · exact ha x h
      · exact hb x h, fun h => by
      rw [Summary.append_calls, Bool.or_eq_true] at h; rcases h with h | h
      · exact hca h
      · exact hcb h⟩
  have hSelf := sub2 (a := S) (b := S) (fun _ h => h) (fun h => h) (fun _ h => h) (fun h => h)
  have hbn : target.boundNames = decls.map (·.1) := by rw [boundNames_isNames hp, hn]
  have hop₀ : s₀.intrinsics.objectPrototype < s₀.objs.size := by
    obtain ⟨o, ho, _⟩ := hl₀.objectProto; exact Logic.lt_of_obj? ho
  intro n
  induction n with
  | zero => intros; simp only [evalForOf, run_throw]; trivial
  | succ n ih =>
  intro hn' W s hpre hit ht
  rw [evalForOf_succ (by rcases hk with rfl | rfl <;> simp)]
  cases n with
  | zero => rw [run_bind, hit.step_zero]; trivial
  | succ m =>
  have hitl := hit.it_lt
  have hW : W.objs it = none := hit.2.2.2.1
  have hgen : ∀ len w, (s.obj? it).map (·.kind) ≠ some (.array len w) := by
    obtain ⟨_, _, _, _, _, ⟨_, _, _, _, _, hiter, _⟩ | ⟨_, _, _, _, _, hiter, _⟩⟩ := hit <;>
      simp [hiter, Logic.arrayIterator, stringIterator]
  have hne : s.intrinsics.objectPrototype ≠ it := by
    rw [hpre.preserves.intrinsics]; exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hop₀ hit₀)
  have stepped : ∀ {s'}, IterStepped s s' it → Step W₀ s₀ W s' env S [] ∧ Typed W s' env Γ σ Φh := by
    intro s' hstp
    obtain ⟨o₀, o, res, ho₀, hkg, hs', hwf, hres, hresk⟩ := hstp
    subst hs'
    have hst := Step.stepped hs₀ henv₀ hpre hit₀ ho₀ hW hkg (hl₀.step hpre) hne hwf hres hresk
    exact ⟨hst, ht.tvars, hst.ok, hl₀.step hst, FlowOK.stepped ht.flow hitl hgen, ht.closed, hst.closures hfc₀,
      ht.wf⟩
  rcases hit.step ht.store hu m with ⟨x, s', hrun, hxt, hxv, hit', hstp⟩ | ⟨s', hrun, hstp⟩
  · obtain ⟨hst', ht'⟩ := stepped hstp
    rw [run_bind, hrun]
    dsimp only
    obtain ⟨W₁, hrunE, hen, hir, hWe, hdecl, ht₁⟩ := loop_entry (Φ := Φh) (ds := [(target, none)])
      (xs := target.boundNames) (m := decide (some kd = some .let))
      (rest := fun e => bindPattern (m + 1) e .init target x >>= fun _ => pure e)
      hk (by simp) (by simp) hbn hmut hfresh hwfd ht'
    rw [hn] at hdecl ht₁
    have hbp' := hbp
    have hx₁ : ValueHasType W₁ x (u.subst σ) := ValueHasType.mono hen.ext _ hxt
    have hxv₁ : x.Valid (scopeState s' { outer := some env } [Stmt.decl kd [(target, none)]]) :=
      Value.Valid.of_step hen hxv
    -- the iteration's record and the binding of the pattern
    have hX : Out W s' env S []
        (fun W₂ e s₂ => e = s'.envs.size ∧ Step W₁ (scopeState s' { outer := some env } [Stmt.decl kd [(target, none)]])
          W₂ s₂ s'.envs.size {} target.names ∧ EnvMatches W₂ s₂ s'.envs.size (Γ.extend decls) σ Φb ∧
          InitIn s₂ s'.envs.size target.names)
        (run (do
          let ienv ← allocEnv { outer := some env }
          for x in target.boundNames do declare ienv x (decide (some kd = some .let)) none
          bindPattern (m + 1) ienv .init target x
          pure ienv) s') := by
      rw [hrunE]
      have hb := Out.bind (sm₂ := {}) ht₁.store ht₁.env (safe_bindNames ht₁ hp hbp' hx₁ hxv₁ hdecl m)
        (fun W₂ _ s₂ hst₂ hR => Out.pure (R := fun W₂ e s₂ => e = s'.envs.size ∧
          EnvMatches W₂ s₂ s'.envs.size (Γ.extend decls) σ Φb ∧ InitIn s₂ s'.envs.size target.names)
          (a := s'.envs.size) hst₂.ok ⟨rfl, hR⟩)
      exact (Out.scope ht'.store ht'.env hen scopeState_env?_new rfl (Step.refl hen.ok _ {} target.names) hb).mono
        (fun _ h => by simp at h) (fun h => by simp at h) (fun _ h => h)
        (fun _ _ _ _ ⟨hin, _, he, hf, hi⟩ => ⟨he, hin.mono (fun _ h => by simp at h) (fun h => by simp at h)
          (fun _ h => h), hf, hi⟩)
    -- the binding, then the body, both closing the iterator when they throw
    have h₁ : Out W s' env S []
        (fun W₃ c s₃ => (∃ S₃, Step W₁ (scopeState s' { outer := some env } [Stmt.decl kd [(target, none)]])
          W₃ s₃ s'.envs.size S₃ target.names) ∧
          StmtR s'.envs.size ((Γ.extend decls).pushJump (.loop L)) σ Φe J W₃ c s₃)
        (run (do
          let ienv ← closeIfAbrupt (callFunction (m + 1)) ⟨it, .object nf⟩ (do
            let ienv ← allocEnv { outer := some env }
            for x in target.boundNames do declare ienv x (decide (some kd = some .let)) none
            bindPattern (m + 1) ienv .init target x
            pure ienv)
          closeIfAbrupt (callFunction (m + 1)) ⟨it, .object nf⟩ (evalStmt (m + 1) ienv body)) s') := by
      refine Out.bindFrom (Out.closeAbrupt hit' ht'.library hX)
        (fun W₂ e s₂ _ ⟨he, hin₂, hf₂, _⟩ => ?_) (fun _ h => h) (fun h => h)
      subst he
      obtain ⟨Φb', hΦb, hfb⟩ := hf₂.some_of
      rw [hΦb] at hdb
      have htb := ht₁.next hin₂ hfb
      rw [evalStmt_succ]
      refine Out.closeAbrupt hit' ht'.library ?_
      exact (Out.scope ht'.store ht'.env hen scopeState_env?_new rfl hin₂
        ((ihs m (by omega) hQ hdb hcovb htb.pushJump).mono (fun _ h => h) (fun h => h) (fun _ h => by cases h)
          (fun _ _ _ _ h => h))).mono (sub2 (fun _ h => by simp at h) (fun h => by simp at h)
            (fun x hx => hbodyS.1 x (by simpa using hx)) (fun h => hbodyS.2 (by simpa using h))).1
          (sub2 (fun _ h => by simp at h) (fun h => by simp at h)
            (fun x hx => hbodyS.1 x (by simpa using hx)) (fun h => hbodyS.2 (by simpa using h))).2
          (fun _ h => h) (fun _ _ _ _ ⟨hin, _, hR⟩ => ⟨⟨_, hin⟩, hR⟩)
    refine Out.bindVia hs₀ henv₀ hst' h₁ (fun W₃ c s₃ hst₃ ⟨⟨S₃, hin₃⟩, hR⟩ => ?_) hSelf.1 hSelf.2
    have hs₃ := hst₃.ok
    have hpre₃ : Step W₀ s₀ W₃ s₃ env S [] := (Step.trans hs₀ henv₀ hst' hst₃).mono hSelf.1 hSelf.2 (fun _ h => h)
    have hit₃ := hit'.transfer hst₃
    have hir₃ := hir.preserve hin₃.preserves
    have leave : ∀ {c' : Completion} {Ψ : Fl} {J' : Jumps},
        StmtR s'.envs.size (Γ.extend decls) σ Ψ J' W₃ c' s₃ →
        StmtR env Γ σ (Ψ.map (·.drop target.names)) (J'.mapFlows (·.drop target.names)) W₃ c' s₃ := by
      intro c' Ψ J' h
      have := StmtR.leave hfresh ht'.store ht'.flow hst₃ hir₃ h
      rwa [hn] at this
    have pop : ∀ j Ψ, (j, Ψ) ∈ J → isLoopJump L j = false →
        FlowOK W₃ s₃ s'.envs.size ((Γ.extend decls).pushJump (.loop L)) σ Ψ →
        StmtR env Γ σ (Fl.join (some Φh) ((J.flow isBreak).map (·.drop target.names)))
          ((J.rest (isLoopJump L)).mapFlows (·.drop target.names)) W₃
          (match j with | (true, l) => .brk l | (false, l) => .cont l) s₃ := by
      intro j Ψ hm hj hf
      rcases j with ⟨_ | _, l⟩
      · exact leave (c' := .cont l) (Ψ := none) (J' := J.rest (isLoopJump L))
          ⟨Ψ, List.mem_filter.mpr ⟨hm, by simp [hj]⟩, hf.popJump⟩
      · exact leave (c' := .brk l) (Ψ := none) (J' := J.rest (isLoopJump L))
          ⟨Ψ, List.mem_filter.mpr ⟨hm, by simp [hj]⟩, hf.popJump⟩
    cases hlc : loopContinues c L
    · simp only [Bool.not_false, ↓reduceIte]
      rw [run_bind, hit₃.close hs₃ (hl₀.step hpre₃)]
      dsimp only
      rw [run_pure]
      refine ⟨W₃, hpre₃, ?_⟩
      cases c with
      | normal => simp [loopContinues] at hlc
      | brk l =>
        obtain ⟨Ψ, hm, hf⟩ := hR
        cases l with
        | none =>
          exact EnvMatches.join_right _ (leave (c' := .normal) (Ψ := J.flow isBreak) (J' := [])
            (Jumps.flow_mem (p := isBreak) hs₃ hm rfl hf.popJump)) hs₃
        | some l => exact pop _ Ψ hm (by simp [isLoopJump, isBreak, isContinue]) hf
      | cont l =>
        obtain ⟨Ψ, hm, hf⟩ := hR
        cases l with
        | none => simp [loopContinues] at hlc
        | some l =>
          simp only [loopContinues] at hlc
          have hl : l ∉ L := by simpa using hlc
          exact pop _ Ψ hm (by simp [isLoopJump, isBreak, isContinue, hl]) hf
      | ret v => exact leave (c' := .ret v) (Ψ := none) (J' := []) hR
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hmid : FlowOK W₃ s₃ env Γ σ Φh := by
        cases c with
        | normal => exact EnvMatches.le (leave (c' := .normal) (J' := []) (EnvMatches.popJump hR)) hs₃ hle₁
        | brk l => simp [loopContinues] at hlc
        | cont l =>
          obtain ⟨Ψ, hm, hf⟩ := hR
          have hp' : isContinue L (false, l) = true := by
            cases l with
            | none => rfl
            | some l => simpa [isContinue, loopContinues] using hlc
          exact EnvMatches.le (leave (c' := .normal) (J' := []) (Jumps.flow_mem hs₃ hm hp' hf.popJump)) hs₃ hle₂
        | ret v => simp [loopContinues] at hlc
      exact ih (by omega) hpre₃ hit₃ ⟨ht.tvars, hs₃, hl₀.step hpre₃, hmid, ht.closed, hpre₃.closures hfc₀, ht.wf⟩
  · obtain ⟨hst', ht'⟩ := stepped hstp
    rw [run_bind, hrun]
    dsimp only
    rw [run_pure]
    exact ⟨W, hst', (show EnvMatches W s' env Γ σ (some Φh) from ht'.flow).join_left _ hst'.ok⟩

/-! ## The statement -/

theorem evalLabeled_forOf {k : Nat} {env : EnvLoc} {L : List String} {kd : DeclKind} {target : Pattern}
    {iter : Expr} {body : Stmt} (hk : kd = .let ∨ kd = .const) :
    evalLabeled (k + 1) env L (.forOf (some kd) target iter body) = (do
      let tdz ← allocEnv { outer := some env }
      for x in target.boundNames do declare tdz x true none
      let v ← evalExpr k tdz iter
      let r ← getIterator (callFunction k) v
      evalForOf k env L (some kd) target r body) := by
  rcases hk with rfl | rfl <;> simp only [evalLabeled] <;> rfl

theorem Ty.restElem_of_iterElem {t u : Ty} (h : t.iterElem = some u) : t.restElem 0 ≠ none := by
  cases t with
  | lit l => cases l <;> simp_all [Ty.iterElem, Ty.restElem]
  | _ => simp_all [Ty.iterElem, Ty.restElem]

/-- `for`-`of` loops with `let` or `const` targets of names of the fragment are safe with fuel
`k + 1`. -/
theorem safe_forOfStmt {k : Nat} (ihe : ∀ j ≤ k, ExprSafe FragmentExpr j)
    (ihs : ∀ j ≤ k, StmtSafe FragmentStmt j) {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow}
    {L : List String} {kd : DeclKind} {target : Pattern} {iter : Expr} {body : Stmt} {Φ' : Fl} {J : Jumps}
    {W : StoreTy} {s : State} {env : EnvLoc} (hp : target.isNames = true) (hPi : FragmentExpr iter)
    (hQ : FragmentStmt body) (hd : HasStmt Γ (some Φ) L (.forOf (some kd) target iter body) Φ' J)
    (hc : Γ.Covers (Stmt.forOf (some kd) target iter body).summary) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Stmt.forOf (some kd) target iter body).summary [] (StmtR env Γ σ Φ' J)
      (run (evalLabeled (k + 1) env L (.forOf (some kd) target iter body)) s) := by
  cases hd with
  | forOf hk hn hmut hfresh hwfd hde hu hle₀ hbp hdb hle₁ hle₂ =>
  rename_i src t f u Φh decls Φb Φe J₀
  have hS' : (Stmt.forOf (some kd) target iter body).summary = target.summary ++ iter.summary ++ body.summary := by
    simp only [Stmt.summary]
  have hiS : (∀ x ∈ iter.summary.assigned, x ∈ (Stmt.forOf (some kd) target iter body).summary.assigned) ∧
      (iter.summary.calls = true → (Stmt.forOf (some kd) target iter body).summary.calls = true) :=
    ⟨fun x hx => by rw [hS']; simp [hx], fun h => by rw [hS']; simp [h]⟩
  have hci : Γ.Covers iter.summary := fun y hy => hc y (by rw [hS']; simp [hy])
  have hbn : target.boundNames = decls.map (·.1) := by rw [boundNames_isNames hp, hn]
  have hnd := fresh_nodup hfresh
  -- the head's record, with the loop's names in their temporal dead zone
  let rt : EnvRec := { outer := some env, vars := declared (target.boundNames.map (·, true)) }
  obtain ⟨e₀, he₀⟩ := ht.env
  have hwft : Logic.EnvWF s s.envs.size rt := by
    refine ⟨fun o ho => by cases ho; exact Logic.lt_of_env? he₀, fun xb hxb v hv => ?_, fun _ h => by cases h⟩
    simp only [rt, declared, List.map_map, List.mem_map] at hxb
    obtain ⟨y, _, rfl⟩ := hxb
    simp at hv
  have hok : StoreOK (W.withEnv s.envs.size [] []) (s.pushEnv rt) :=
    ht.store.pushEnv (by simp) (fun _ _ h => by cases h) hwft
  have hen : Step W s (W.withEnv s.envs.size [] []) (s.pushEnv rt) env {} [] :=
    Step.call_entry ht.store (Grows.refl s) (fun l o c ho hk => ⟨o, ho, hk⟩) hok
  have hrt : ∀ x, (Γ.lookup x).isSome = true → rt.vars.lookup x = none := by
    intro x hx
    apply Logic.lookup_none_of_not_mem
    have hxd := fresh_lookup hfresh hx
    intro hm
    have hm' : x ∈ decls.map (·.1) := by
      rw [← hbn]; simpa [rt, declared, List.map_map, Function.comp_def] using hm
    obtain ⟨⟨y', vt⟩, hm2, rfl⟩ := List.mem_map.mp hm'
    have := List.lookup_eq_none_iff.mp hxd _ hm2
    simp at this
  have hthis : ∃ v, ThisIs (s.pushEnv rt) s.envs.size v ∧
      ValueHasType (W.withEnv s.envs.size [] []) v (Γ.this.subst σ) := by
    obtain ⟨v, hv, hvt⟩ := ht.flow.this
    exact ⟨v, .outer pushEnv_env?_new rfl rfl ((Preserves.pushEnv (W := W)).this hv),
      ValueHasType.mono (ht.store.withEnv_ext [] []) _ hvt⟩
  have hflowT : FlowOK (W.withEnv s.envs.size [] []) (s.pushEnv rt) s.envs.size Γ σ Φ := by
    have h₂ := FlowOK.pushEnv (r := rt) (bs := []) (sh := []) ht.store ht.flow
    have := FlowOK.enter_rec (env := env) (Φ := Φ) (Ψ := Φ) (decls := []) (by simp [Ctx.fresh]) h₂.vars h₂.scope
      h₂.types h₂.bounds pushEnv_env?_new rfl rfl (fun x _ hx => hrt x hx) (fun x vt h => by cases h)
      (by simp [StoreTy.withEnv, blockTy]) (by simp [StoreTy.withEnv, blockShared]) rfl rfl hthis
    rwa [Ctx.extend_nil] at this
  have htT : Typed (W.withEnv s.envs.size [] []) (s.pushEnv rt) s.envs.size Γ σ Φ :=
    ⟨ht.tvars, hok, ht.library.step hen, hflowT, ht.closed, hen.closures ht.closures, ht.wf⟩
  let r₀ : EnvRec := { outer := some env }
  let rd : EnvRec := { r₀ with vars := r₀.vars ++ declared (target.boundNames.map (·, true)) }
  have hstate : ({ s.pushEnv r₀ with envs := (s.pushEnv r₀).envs.set! s.envs.size rd } : State) = s.pushEnv rt := by
    simp [rd, rt, r₀, Logic.push_setIfInBounds]
  rw [evalLabeled_forOf hk, run_bind, Logic.run_allocEnv]
  dsimp only
  rw [run_bind, run_declare_names (m := true) _ _ r₀ pushEnv_env?_new (fun x _ => rfl) (hbn ▸ hnd), hstate]
  dsimp only
  have hSS : ∀ (S : Summary), (∀ x ∈ (S ++ S).assigned, x ∈ S.assigned) ∧ ((S ++ S).calls = true → S.calls = true) :=
    fun S => ⟨fun x hx => by rw [Summary.append_assigned, List.mem_append] at hx; rcases hx with h | h <;> exact h,
      fun h => by rw [Summary.append_calls, Bool.or_eq_true] at h; rcases h with h | h <;> exact h⟩
  -- the iterable, in the head's record
  refine Out.bindFrom ((Out.scope ht.store ht.env hen pushEnv_env?_new rfl (Step.refl hok _ {} [])
      (ihe k (Nat.le_refl k) hPi hde hci htT)).mono (fun x hx => hiS.1 x (by simpa using hx))
      (fun h => hiS.2 (by simpa using h)) (fun _ h => h) (fun _ _ _ _ h => h))
    (fun W₂ v s₂ hstb ⟨hin₂, hst₂, _, hvt, hfv⟩ => ?_) (fun _ h => h) (fun h => h)
  have hs₂ := hstb.ok
  -- leaving the head's record
  have hflow₂ : FlowOK W₂ s₂ env Γ σ Φh := by
    obtain ⟨rn, hrn, ho, hthis', _, hmut', _⟩ := hin₂.preserves.envs _ rt pushEnv_env?_new
    have hnames : ∀ x, (Γ.lookup x).isSome = true → rn.vars.lookup x = none := by
      intro x hx
      have := hmut' x
      rw [hrt x hx, Option.map_none] at this
      cases h : rn.vars.lookup x with
      | none => rfl
      | some _ => rw [h] at this; cases this
    obtain ⟨Ψ, hΨ, hfΨ⟩ := (hfv.val hst₂.ok).some_of
    have hx := FlowOK.exit (decls := []) hrn ho hthis' hnames (by simp [Ctx.fresh])
      (by rw [Ctx.extend_nil]; exact hfΨ) ht.flow ht.store hstb.preserves hstb.ext hstb.newEnvs
    have hx' : FlowOK W₂ s₂ env Γ σ Ψ := hx.congr
      (by simp [Flow.drop, Flow.forget]; exact (List.filter_eq_self.mpr fun _ _ => rfl).symm)
      (by simp [Flow.drop, Flow.forget]; exact (List.filter_eq_self.mpr fun _ _ => rfl).symm)
    rw [hΨ] at hle₀
    exact EnvMatches.le (show EnvMatches W₂ s₂ env Γ σ (some Ψ) from hx') hs₂ hle₀
  have hl₂ : LibraryOK W₂ s₂ := ht.library.step hstb
  have henv₂ : ∃ e, s₂.env? env = some e := by
    obtain ⟨e', he', _⟩ := hstb.preserves.envs env e₀ he₀
    exact ⟨e', he'⟩
  -- the iterator, and the loop from before it
  cases k with
  | zero =>
    rw [run_bind, run_getIterator_zero hs₂ hl₂ hvt (Ty.restElem_of_iterElem hu)]
    trivial
  | succ k =>
  obtain ⟨nf, o, hrunI, hko, hwfo, hit⟩ := OfIter.start hs₂ hl₂ hvt hu k
  rw [run_bind, hrunI]
  dsimp only
  have hsI : Step W₂ s₂ W₂ { s₂ with objs := s₂.objs.push o } env {} [] :=
    (Grows.push s₂ o).step hs₂ hit.2.1 (ClosuresFrom.push s₂ o hko) env {} []
  have htI : Typed W₂ { s₂ with objs := s₂.objs.push o } env Γ σ Φh :=
    ⟨ht.tvars, hsI.ok, hl₂.step hsI, (Grows.push s₂ o).flowOK hflow₂, ht.closed,
      hsI.closures (hstb.closures ht.closures), ht.wf⟩
  exact (Out.of_step ht.store ht.env hstb (safe_forOfBody ihs hk hp hn hmut hfresh hwfd hbp hQ hdb hle₁ hle₂ hc hu
    hs₂ henv₂ hl₂ (hstb.closures ht.closures) (Nat.le_refl _) (k + 1) (Nat.le_refl _)
    (hsI.mono (fun _ h => by simp at h) (fun h => by simp at h) (fun _ h => h)) hit htI)).mono
    (hSS _).1 (hSS _).2 (fun _ h => h) (fun _ _ _ _ h => h)

end JS.Types
