import JS.Types.Safety.Put
import JS.Types.Safety.Assign
import JS.Logic.Record

/-!
# Object literals

An object literal allocates an ordinary object inheriting from `Object.prototype` and defines its
properties in order. While its values are evaluated the object is not yet typed: writes to it
are invisible to typing, since nothing else refers to it. At the end it is typed with the
literal's (instantiated) object type, which `storageOK` makes it agree with.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

theorem List.length_eraseDups_le {α : Type} [BEq α] (l : List α) : l.eraseDups.length ≤ l.length := by
  match l with
  | [] => simp [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]
  | a :: as =>
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have := List.length_eraseDups_le (as.filter fun b => !b == a)
    have := List.length_filter_le (fun b => !b == a) as
    omega
termination_by l.length
decreasing_by simp only [List.length_cons]; have := List.length_filter_le (fun b => !b == a) as; omega

theorem List.nodup_of_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α)
    (h : l.eraseDups.length = l.length) : l.Nodup := by
  match l with
  | [] => exact List.nodup_nil
  | a :: as =>
    rw [List.eraseDups_cons, List.length_cons, List.length_cons] at h
    have h₁ := List.length_eraseDups_le (as.filter fun b => !b == a)
    have h₂ := List.length_filter_le (fun b => !b == a) as
    have hf : as.filter (fun b => !b == a) = as :=
      List.filter_sublist.eq_of_length (by omega)
    have hall := List.filter_eq_self.mp hf
    have hnd := List.nodup_of_eraseDups (as.filter fun b => !b == a) (by omega)
    rw [hf] at hnd
    refine List.nodup_cons.mpr ⟨fun ha => ?_, hnd⟩
    have := hall a ha
    simp at this
termination_by l.length
decreasing_by simp only [List.length_cons]; have := List.length_filter_le (fun b => !b == a) as; omega

/-- An outcome after a step from `s`: the step composes with the outcomes of what follows. -/
theorem Out.after {α β : Type} {W W₁ : StoreTy} {s s₁ : State} {env : EnvLoc} {sm sm₁ : Summary}
    {R₁ : StoreTy → α → State → Prop} {R : StoreTy → β → State → Prop} {c : M α} {d : α → M β}
    (hs : StoreOK W s) (henv : ∃ e, s.env? env = some e) (hst : Step W s W₁ s₁ env sm [])
    (h₁ : Out W₁ s₁ env sm₁ [] R₁ (run c s₁)) (ha : ∀ x ∈ sm₁.assigned, x ∈ sm.assigned)
    (hc : sm₁.calls = true → sm.calls = true)
    (h₂ : ∀ W₂ a s₂, Step W s W₂ s₂ env sm [] → Step W₁ s₁ W₂ s₂ env sm₁ [] → R₁ W₂ a s₂ →
      Out W s env sm [] R (run (d a) s₂)) :
    Out W s env sm [] R (run (c >>= d) s₁) := by
  have trans : ∀ {W₂ s₂}, Step W₁ s₁ W₂ s₂ env sm₁ [] → Step W s W₂ s₂ env sm [] := fun h =>
    (Step.trans hs henv hst h).mono
      (fun x hx => by
        simp only [Summary.append_assigned, List.mem_append] at hx
        rcases hx with hx | hx
        · exact hx
        · exact ha x hx)
      (fun h' => by
        simp only [Summary.append_calls, Bool.or_eq_true] at h'
        rcases h' with h' | h'
        · exact h'
        · exact hc h')
      (fun _ h => h)
  rw [run_bind]
  rcases hc' : run c s₁ with ⟨r, s₂⟩
  rw [hc'] at h₁
  rcases r with e | a
  · cases e with
    | throw v => obtain ⟨W₂, h⟩ := h₁; exact ⟨W₂, trans h⟩
    | outOfFuel => trivial
    | unsupported => exact h₁
  · obtain ⟨W₂, h, hr⟩ := h₁
    exact h₂ W₂ a s₂ (trans h) h hr

/-- Outcomes from a fixed start compose along `bind`. -/
theorem Out.bind_from {α β : Type} {W : StoreTy} {s s₁ : State} {env : EnvLoc} {sm : Summary}
    {R₁ : StoreTy → α → State → Prop} {R : StoreTy → β → State → Prop} {c : M α} {d : α → M β}
    (h₁ : Out W s env sm [] R₁ (run c s₁))
    (h₂ : ∀ W₂ a s₂, Step W s W₂ s₂ env sm [] → R₁ W₂ a s₂ → Out W s env sm [] R (run (d a) s₂)) :
    Out W s env sm [] R (run (c >>= d) s₁) := by
  rw [run_bind]
  rcases hc' : run c s₁ with ⟨r, s₂⟩
  rw [hc'] at h₁
  rcases r with e | a
  · cases e with
    | throw v => exact h₁
    | outOfFuel => trivial
    | unsupported => exact h₁
  · obtain ⟨W₂, h, hr⟩ := h₁
    exact h₂ W₂ a s₂ h hr

/-- Typing an object allocated after `s` keeps a step from `s`. -/
theorem Step.withObj {W W' : StoreTy} {s s' : State} {env : EnvLoc} {sm : Summary}
    {inits : List String} {l : Loc} {o : Obj} {d : ObjTy} (hst : Step W s W' s' env sm inits)
    (hl : s.objs.size ≤ l) (hw : W'.objs l = none) (ho : s'.obj? l = some o)
    (hd : ∀ name F, d ≠ .builtin name F) (hok : ObjOK (W'.withObj l d) s' o d) :
    Step W s (W'.withObj l d) s' env sm inits where
  ext := hst.ext.trans (StoreTy.withObj_ext hw)
  ok := by
    refine ⟨fun l' d' hd' => ?_, fun l' bs hb => ?_, hst.ok.cells⟩
    rotate_left
    · obtain ⟨hnd, e, he, hv⟩ := hst.ok.envs l' bs hb
      exact ⟨hnd, e, he, fun x t hx => (hv x t hx).imp fun b ⟨hb, hb'⟩ =>
        ⟨hb, fun v h => ValueHasType.mono (StoreTy.withObj_ext hw) _ (hb' v h)⟩⟩
    simp only [StoreTy.withObj] at hd'
    split at hd'
    · rename_i he; subst he; cases hd'
      exact ⟨o, ho, hok⟩
    · obtain ⟨o', ho', hok'⟩ := hst.ok.objs l' d' hd'
      exact ⟨o', ho', hok'.withObj hw⟩
  preserves := hst.preserves
  assigns := hst.assigns
  newObjs := by
    intro l' d' h h'
    simp only [StoreTy.withObj] at h
    split at h
    · rename_i he; subst he; cases h
      exact ⟨hl, hd⟩
    · exact hst.newObjs l' d' h h'
  newEnvs := hst.newEnvs
  closures := hst.closures

/-- The object an object literal has filled in so far, from the names of its properties with
their static types and values. -/
def litObj (op : Loc) (dl : List (String × Ty × Value)) : Obj :=
  { kind := .ordinary, proto := some op, props := dl.map fun x => (.ofString x.1, .data x.2.2) }

theorem litProps_lookup {dl : List (String × Ty × Value)} {n : String} :
    (dl.map fun x => (PropertyKey.ofString x.1, Property.data x.2.2)).lookup (.ofString n) =
      ((dl.map fun x => (x.1, x.2)).lookup n).map fun tv => .data tv.2 := by
  induction dl with
  | nil => rfl
  | cons x dl ih =>
    by_cases h : n = x.1
    · subst h; simp
    · simp only [List.map_cons, List.lookup, beq_false_of_ne' (ofString_ne h),
        show (n == x.1) = false by simpa using h, ih]

theorem lookup_map_val {α β : Type} {Z : List (String × α)} {f : α → β} {a : String} :
    (Z.map fun p => (p.1, f p.2)).lookup a = (Z.lookup a).map f := by
  induction Z with
  | nil => rfl
  | cons p Z ih =>
    by_cases h : a = p.1
    · subst h; simp [List.lookup]
    · simp [List.lookup, show (a == p.1) = false by simpa using h, ih]

/-- The values of an object literal's properties so far have their static types and are valid. -/
def LitOK (W : StoreTy) (s : State) (σ : List (String × Ty)) (dl : List (String × Ty × Value)) : Prop :=
  ∀ x ∈ dl, ValueHasType W x.2.2 (x.2.1.subst σ) ∧ x.2.2.Valid s

theorem keyName_eq {k : JSString} {n : String} (h : keyName k = some n) : k = JSString.ofString n := by
  unfold keyName at h
  split at h
  · cases h; rename_i h; exact h.symm
  · cases h

section parts

variable {Γ : Ctx} {σ : List (String × Ty)} {W : StoreTy} {st : State} {env : EnvLoc}

theorem parts_out {j : Nat} {P : Expr → Prop} (ih : ∀ j', j' < j → ExprSafe P j') {l : Loc}
    {sm : Summary} {Φ₀ : Flow} {Φ' : Fl} (ht₀ : Typed W st env Γ σ Φ₀) (hl : st.objs.size ≤ l) :
    ∀ (parts : List (JSString × Expr)) (present : List (String × Ty))
      (dl : List (String × Ty × Value)) (Φ₁ : Flow) (W₁ : StoreTy) (s₁ : State),
    (∀ ke ∈ parts, P ke.2 ∧ ke.2.unnamed = true) →
    HasProps Γ (some Φ₁) (parts.map fun ke => .init (.lit ke.1) ke.2) present Φ' →
    (dl.map (·.1) ++ present.map (·.1)).Nodup →
    Γ.Covers (PropDef.summaries (parts.map fun ke => .init (.lit ke.1) ke.2)) →
    (∀ x ∈ (PropDef.summaries (parts.map fun ke => .init (.lit ke.1) ke.2)).assigned, x ∈ sm.assigned) →
    ((PropDef.summaries (parts.map fun ke => .init (.lit ke.1) ke.2)).calls = true → sm.calls = true) →
    Step W st W₁ s₁ env sm [] → Typed W₁ s₁ env Γ σ Φ₁ → W₁.objs l = none →
    s₁.obj? l = some (litObj st.intrinsics.objectPrototype dl) → LitOK W₁ s₁ σ dl →
    Out W st env sm [] (fun W' _ s' => ∃ dl', dl'.map (fun x => (x.1, x.2.1)) =
        dl.map (fun x => (x.1, x.2.1)) ++ present ∧ W'.objs l = none ∧
        s'.obj? l = some (litObj st.intrinsics.objectPrototype dl') ∧ LitOK W' s' σ dl' ∧
        EnvMatches W' s' env Γ σ Φ')
      (run (Logic.recordParts j env l parts) s₁)
  | [], present, dl, Φ₁, W₁, s₁, _, hd, _, _, _, _, hst, ht, hw, ho, hok => by
    cases hd
    simp only [Logic.recordParts, run_pure]
    exact ⟨W₁, hst, dl, by simp, hw, ho, hok, ht.flow⟩
  | (key, e) :: rest, present, dl, Φ₁, W₁, s₁, hP, hd, hnd, hc, ha, hca, hst, ht, hw, ho, hok => by
    obtain ⟨hPe, hun⟩ := hP (key, e) (by simp)
    simp only [List.map_cons] at hd hc ha hca
    cases hd with
    | init hkn hne hde hrest =>
      simp only [Logic.recordParts, hne, ↓reduceIte]
      cases j with
      | zero =>
        simp only [evalPropName]
        rw [run_bind, run_throw]; trivial
      | succ j =>
        simp only [evalPropName, pure_bind, functionName, evalNamed_unnamed hun]
        simp only [PropDef.summaries, PropName.summary] at hc ha hca
        rename_i n s t f present'
        have hkey : (PropertyKey.string key) = .ofString n := by
          rw [keyName_eq hkn]; rfl
        rw [hkey]
        refine Out.after ht₀.store ht₀.env hst (ih j (by omega) hPe hde hc.left.right ht)
          (fun x hx => ha x (by simp [hx])) (fun h => hca (by simp [h]))
          (fun W₂ v s₂ hstW hst₂ ⟨hvv, hvt, hvf⟩ => ?_)
        obtain ⟨Φ₂, heq, hf₂⟩ := (hvf.val hst₂.ok).some_of
        rw [heq] at hrest
        have ho₂ : s₂.obj? l = some (litObj st.intrinsics.objectPrototype dl) := by
          rcases hst₂.preserves.objs l _ ho with ⟨d, hd, _⟩ | ho₂
          · rw [hw] at hd; cases hd
          · exact ho₂
        have hw₂ : W₂.objs l = none := by
          cases h : W₂.objs l with
          | none => rfl
          | some d =>
            have := (hst₂.newObjs l d h hw).1
            have := obj?_lt ho
            lomega
        have hnd' := List.nodup_append.mp hnd
        have hnotin : n ∉ dl.map (·.1) := fun h => hnd'.2.2 n h n (by simp) rfl
        have hlook : (litObj st.intrinsics.objectPrototype dl).props.lookup (.ofString n) = none := by
          simp only [litObj, litProps_lookup, Option.map_eq_none_iff]
          apply List.lookup_eq_none_iff.mpr
          intro p hp
          simp only [bne_iff_ne, ne_eq]
          intro hpn
          apply hnotin
          simp only [List.mem_map] at hp ⊢
          obtain ⟨x, hx, rfl⟩ := hp
          exact ⟨x, hx, hpn.symm⟩
        rw [run_bind, Logic.run_createDataProperty_ordinary ho₂ rfl rfl rfl hlook]
        dsimp only
        have hobj : ({ litObj st.intrinsics.objectPrototype dl with
            props := (litObj st.intrinsics.objectPrototype dl).props ++ [(PropertyKey.ofString n, Property.data v)] } : Obj) =
            litObj st.intrinsics.objectPrototype (dl ++ [(n, s, v)]) := by
          simp [litObj]
        rw [hobj]
        obtain ⟨op, hop, _⟩ := ht₀.library.2.2.2.2.2.2.1
        have hopl : st.intrinsics.objectPrototype < st.objs.size := obj?_lt hop
        have hne' : s₂.intrinsics.objectPrototype ≠ l := by
          rw [hstW.preserves.intrinsics]; intro h; rw [h] at hopl; lomega
        have hsz₁₂ : s₁.objs.size ≤ s₂.objs.size := hst₂.preserves.objs_size
        have hwf : Logic.ObjWF s₂ l (litObj st.intrinsics.objectPrototype (dl ++ [(n, s, v)])) := by
          refine ⟨fun p hp => ?_, fun kp hkp => ?_, trivial⟩
          · simp only [litObj, Option.some.injEq] at hp
            subst hp
            lomega
          · simp only [litObj, List.map_append, List.map_cons, List.map_nil, List.mem_append,
              List.mem_map, List.mem_singleton] at hkp
            rcases hkp with ⟨x, hx, rfl⟩ | rfl
            · exact Value.Valid.mono hsz₁₂ (hok x hx).2
            · exact hvv
        let o₃ := litObj st.intrinsics.objectPrototype (dl ++ [(n, s, v)])
        have step₃ := Step.setObj_fresh (o' := o₃) hstW hl ho₂ hw₂ (.inl rfl) (ht₀.library.step hstW) hne' hwf
        have ht₃ := ht₀.next step₃ (setObj_flowOK (o' := o₃) ho₂ (.inl rfl) hf₂)
        have hok₃ : LitOK W₂ ({ s₂ with objs := s₂.objs.set! l o₃ } : State) σ (dl ++ [(n, s, v)]) := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact ⟨ValueHasType.mono hst₂.ext _ (hok x hx).1,
              Value.Valid.mono (by simpa using hsz₁₂) (hok x hx).2⟩
          · simp only [List.mem_singleton] at hx
            subst hx
            exact ⟨hvt, Value.Valid.mono (by simp) hvv⟩
        have hnd₃ : ((dl ++ [(n, s, v)]).map (·.1) ++ present'.map (·.1)).Nodup := by
          simpa using hnd
        refine (parts_out ih ht₀ hl rest present' (dl ++ [(n, s, v)]) Φ₂ W₂ _
          (fun ke hke => hP ke (by simp [hke])) hrest hnd₃ hc.right
          (fun x hx => ha x (by simp [hx])) (fun h => hca (by simp [h])) step₃ ht₃ hw₂
          (setObj_obj?_eq ho₂) hok₃).mono (fun _ h => h) (fun h => h) (fun _ h => h) ?_
        rintro W' _ s' _ ⟨dl', hdl', hrest'⟩
        exact ⟨dl', by rw [hdl']; simp, hrest'⟩

/-- An object literal of initialized properties evaluates to a new record of its object type. -/
theorem safe_object_lit {j : Nat} {P : Expr → Prop} (ih : ∀ j', j' < j → ExprSafe P j') {Φ : Flow}
    {parts : List (JSString × Expr)} (hP : ∀ ke ∈ parts, P ke.2 ∧ ke.2.unnamed = true)
    {present : List (String × Ty)} {fs : List Field} {Φ' : Fl}
    (hd : HasProps Γ (some Φ) (parts.map fun ke => .init (.lit ke.1) ke.2) present Φ')
    (hso : storageOK present fs = true)
    (hc : Γ.Covers (Expr.object (parts.map fun ke => .init (.lit ke.1) ke.2)).summary)
    (ht : Typed W st env Γ σ Φ) :
    Out W st env (Expr.object (parts.map fun ke => .init (.lit ke.1) ke.2)).summary []
      (ExprR env Γ σ (.object fs) Φ' Φ')
      (run (evalExpr (j + 1) env (.object (parts.map fun ke => .init (.lit ke.1) ke.2))) st) := by
  simp only [Expr.summary] at hc ⊢
  simp only [evalExpr, List.forIn_map]
  show Out _ _ _ _ _ _ (run (do
    let l ← allocOrdinary
    (forIn parts () fun (key, e) _ => do
      if key = JSString.ofString "__proto__" then unsupported "__proto__ in an object literal"
      let k ← evalPropName j env (.lit key)
      let v ← evalNamed j env e (← functionName k)
      createDataPropertyOrThrow (callFunction j) l k v
      pure (.yield ()))
    pure (Value.object l)) st)
  simp only [Logic.recordParts_forIn]
  let op := st.intrinsics.objectPrototype
  have halloc : run allocOrdinary st =
      (.ok st.objs.size, { st with objs := st.objs.push (litObj op []) }) := by
    simp [allocOrdinary, JS.intrinsics, run_bind, ordinaryObjectCreate, Logic.run_allocObj, litObj, op]
  rw [run_bind, halloc]
  dsimp only
  have hopl := ht.library.objectPrototype_lt
  have hcells : Logic.CellsWF { st with objs := st.objs.push (litObj op []) } :=
    ht.store.cells.pushObj ⟨fun p hp => by simp only [litObj, Option.some.injEq] at hp; subst hp; exact hopl,
      fun kp hkp => by simp [litObj] at hkp, trivial⟩
  have step₀ : Step W st W { st with objs := st.objs.push (litObj op []) } env
      (PropDef.summaries (parts.map fun ke => .init (.lit ke.1) ke.2)) [] :=
    (Grows.push st _).step ht.store hcells (ClosuresFrom.push st _ (fun _ h => by simp [litObj] at h)) env _ []
  have ht₀ := ht.next step₀ ((Grows.push st _).flowOK ht.flow)
  simp only [storageOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hso
  obtain ⟨⟨⟨_, hpnd⟩, hpres⟩, hfs⟩ := hso
  have hloop := parts_out ih ht (Nat.le_refl _) parts present [] Φ W _ hP hd
    (by simpa using List.nodup_of_eraseDups _ (by simpa using hpnd)) hc (fun _ h => h) (fun h => h) step₀ ht₀
    ht.store.objs_none (by simp [op]) (fun x hx => by cases hx)
  refine Out.bind_from hloop fun W' _ s' hstep ⟨dl', hdl, hw', ho', hok', hflow⟩ => ?_
  rw [run_pure]
  have hi : s'.intrinsics = st.intrinsics := hstep.preserves.intrinsics
  have hlib' := ht.library.step hstep
  let fsσ : List Field := fs.map fun f => (f.1, f.2.1, f.2.2.subst σ)
  have hext := StoreTy.withObj_ext (d := .record fsσ) hw'
  have hpresent : present = dl'.map fun x => (x.1, x.2.1) := by simpa using hdl.symm
  have hrec : ObjOK (W'.withObj st.objs.size (.record fsσ)) s' (litObj op dl') (.record fsσ) := by
    refine ⟨rfl, rfl, by simp [litObj, op, hi], fun n m t hl => ?_⟩
    have hl' : (fs.lookup n).map (fun ku => (ku.1, ku.2.subst σ)) = some (m, t) := by
      rw [← lookup_map_field]; exact hl
    obtain ⟨⟨m', ft⟩, hft, he⟩ := Option.map_eq_some_iff.mp hl'
    cases he
    have hmem := lookup_mem hft
    have hlook : (litObj op dl').props.lookup (.ofString n) =
        ((dl'.map fun x => (x.1, x.2)).lookup n).map fun tv => .data tv.2 := litProps_lookup
    have hpl : present.lookup n = ((dl'.map fun x => (x.1, x.2)).lookup n).map (·.1) := by
      rw [hpresent, show (dl'.map fun x => (x.1, x.2.1)) =
        (dl'.map fun x => (x.1, x.2)).map (fun p => (p.1, p.2.1)) by simp, lookup_map_val]
    rw [hlook]
    cases hdlk : (dl'.map fun x => (x.1, x.2)).lookup n with
    | some tv =>
      obtain ⟨t', v'⟩ := tv
      rw [hdlk] at hpl
      have hsub : sub t' ft = true := by
        have := hpres (n, t') (lookup_mem hpl)
        simp only [hft] at this
        exact this
      obtain ⟨x, hx, hxe⟩ := List.mem_map.mp (lookup_mem hdlk)
      have hxt := (hok' x hx).1
      simp only [Prod.mk.injEq] at hxe
      obtain ⟨_, hxe⟩ := hxe
      rw [hxe] at hxt
      exact ⟨ValueHasType.mono hext _ (hxt.of_subtype (sub_subst σ _ _ hsub)), fun _ => ⟨rfl, by simp [litObj]⟩⟩
    | none =>
      rw [hdlk] at hpl
      have := hfs (n, m', ft) hmem
      simp only [hpl, Option.map_none, Option.isSome_none, Bool.false_or, Bool.and_eq_true,
        Bool.not_eq_true'] at this
      obtain ⟨hopt, hres⟩ := this
      simp only [Option.map_none]
      refine ⟨hopt, by simp [litObj], ?_⟩
      obtain ⟨o, hop, hown⟩ := hlib'.2.2.2.2.2.2.2.2.2.2.2
      obtain ⟨o₁, hop₁, hopp, _⟩ := hlib'.2.2.2.2.2.2.1
      rw [hop] at hop₁
      cases hop₁
      have hnr : n ∉ reservedNames := by simpa using hres
      simp only [litObj, op, ← hi]
      exact .step hop (hown n hnr).1 (hown n hnr).2 (by rw [hopp]; exact .root)
  refine ⟨_, Step.withObj hstep (Nat.le_refl _) hw' ho' (fun _ _ h => by cases h) hrec, ?_, ?_, ?_⟩
  · simp only [Value.Valid]; exact Logic.lt_of_obj? ho'
  · rw [Ty.subst_object]
    exact ⟨_, .record fsσ, rfl, by simp [StoreTy.withObj], by simp [ObjTy.view, fsσ, sub_refl]⟩
  · simp only [ite_self]
    cases Φ' with
    | none => exact hflow.elim
    | some Φ' => exact FlowOK.withObj hw' hflow

end parts

end JS.Types
