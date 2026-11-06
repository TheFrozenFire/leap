import JS.Types.Safety.Decls

/-!
# Blocks

A block's statements run in a new environment record whose bindings are the block's `let` and
`const` names, uninitialized: the store typing gains the record with the declared types, the
facts of the enclosing scope hold in it for the extended context, and the facts after the
block, without its names, hold in the enclosing environment.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

/-- The bindings `instantiateLexical` declares for names. -/
def declared (names : List (String × Bool)) : List (String × Binding) :=
  names.map fun xm => (xm.1, { value := none, mutable := xm.2 })

theorem setIfInBounds_self {α : Type} (a : Array α) (i : Nat) (h : i < a.size) :
    a.setIfInBounds i a[i] = a := by
  apply Array.ext
  · simp
  · intro j h₁ h₂
    rw [Array.getElem_setIfInBounds h₂]
    split
    · rename_i he; subst he; rfl
    · rfl

theorem run_declare_loop {l : EnvLoc} :
    ∀ (names : List (String × Bool)) (s : State) (r : EnvRec), s.env? l = some r →
    (∀ p ∈ names, r.vars.lookup p.1 = none) → (names.map (·.1)).Nodup →
    run (forIn names PUnit.unit fun x _ => do
        declare l x.1 x.2 none
        pure (ForInStep.yield PUnit.unit)) s =
      (.ok PUnit.unit, { s with envs := s.envs.set! l { r with vars := r.vars ++ declared names } })
  | [], s, r, hr, _, _ => by
    simp only [List.forIn_nil, run_pure, declared, List.map_nil, List.append_nil]
    have hlt := Logic.lt_of_env? hr
    have hr' : s.envs[l] = r := by
      simp only [State.env?, Array.getElem?_eq_getElem hlt] at hr
      exact Option.some.inj hr
    have : ({ r with } : EnvRec) = s.envs[l] := by rw [hr']
    rw [this, Array.set!_eq_setIfInBounds, setIfInBounds_self _ _ hlt]
  | (x, m) :: names, s, r, hr, hnew, hnd => by
    rw [List.forIn_cons, run_bind, run_bind, Logic.run_declare hr (hnew (x, m) (by simp))]
    simp only [run_pure]
    have hlt := Logic.lt_of_env? hr
    have hr₁ : ({ s with envs := s.envs.set! l { r with vars := r.vars ++ [(x, { value := none, mutable := m })] } } : State).env? l =
        some { r with vars := r.vars ++ [(x, { value := none, mutable := m })] } := by
      simp [hlt]
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [run_declare_loop names _ _ hr₁ ?_ hnd.2]
    · simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds, declared, List.map_cons,
        List.append_assoc, List.singleton_append]
    · intro p hp
      simp only [List.lookup_append, List.lookup_cons, List.lookup_nil]
      rw [hnew p (by simp [hp])]
      have : (p.1 == x) = false := by
        simp only [beq_eq_false_iff_ne]
        rintro he
        exact hnd.1 (List.mem_map.mpr ⟨p, hp, he⟩)
      simp [this]

/-- The store typing with a record typed. -/
def StoreTy.withEnv (W : StoreTy) (l : EnvLoc) (bs : List (String × Ty)) (sh : List String) : StoreTy :=
  { W with envs := fun l' => if l' = l then some bs else W.envs l',
           shared := fun l' => if l' = l then sh else W.shared l' }

section push

variable {W : StoreTy} {s : State} {r : EnvRec}

/-- The state with a new environment record. -/
abbrev _root_.JS.State.pushEnv (s : State) (r : EnvRec) : State := { s with envs := s.envs.push r }

theorem StoreOK.envs_none (hs : StoreOK W s) : W.envs s.envs.size = none := by
  cases h : W.envs s.envs.size with
  | none => rfl
  | some bs =>
    obtain ⟨_, e, he, _⟩ := hs.envs _ bs h
    exact absurd (Logic.lt_of_env? he) (Nat.lt_irrefl _)

theorem StoreOK.withEnv_ext (hs : StoreOK W s) (bs : List (String × Ty)) (sh : List String) :
    W ≼ W.withEnv s.envs.size bs sh := by
  refine ⟨fun l d h => h, fun l bs' h => ?_⟩
  have hne : l ≠ s.envs.size := by rintro rfl; rw [hs.envs_none] at h; cases h
  simp [StoreTy.withEnv, hne, h]

theorem pushEnv_env?_old {l : EnvLoc} (hl : l < s.envs.size) : (s.pushEnv r).env? l = s.env? l := by
  simp [State.pushEnv, Logic.env?_pushEnv, Nat.ne_of_lt hl]

theorem pushEnv_env?_new : (s.pushEnv r).env? s.envs.size = some r := by
  simp [State.pushEnv, Logic.env?_pushEnv]

theorem Preserves.pushEnv : Preserves W s (s.pushEnv r) where
  objs_size := Nat.le_refl _
  envs_size := by simp
  envs := fun l e he => ⟨e, by rw [pushEnv_env?_old (Logic.lt_of_env? he)]; exact he, rfl, rfl, rfl,
    fun _ => rfl, fun _ b hb hi => ⟨b, hb, hi⟩⟩
  objs := fun _ _ h => .inr h
  lengths := fun _ len w h => ⟨len, w, h, Nat.le_refl _⟩
  intrinsics := rfl
  globalEnv := rfl

theorem Assigns.pushEnv (env : EnvLoc) (sm : Summary) (inits : List String) :
    Assigns W s (s.pushEnv r) env sm inits := by
  intro l bs x t e e' _ _ he he'
  rw [pushEnv_env?_old (Logic.lt_of_env? he), he] at he'
  cases he'
  exact .inl rfl

/-- Flow facts depend only on the current types and the bounds. -/
theorem FlowOK.congr {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ Ψ : Flow}
    (h : FlowOK W s env Γ σ Φ) (ht : Ψ.types = Φ.types) (hb : Ψ.bounds = Φ.bounds) :
    FlowOK W s env Γ σ Ψ := by
  have hty : ∀ x, Ψ.typeOf Γ x = Φ.typeOf Γ x := fun x => by simp [Flow.typeOf, ht]
  refine ⟨fun x vt hx => ?_, h.scope, fun x t hx => h.types x t (ht ▸ hx),
    fun i a hi => h.bounds i a (hb ▸ hi), h.this⟩
  obtain ⟨l, b, bs, hb', hw, hm, hmut, hval, hst, hsh⟩ := h.vars x vt hx
  exact ⟨l, b, bs, hb', hw, hm, hmut, fun v hv t ht' => hval v hv t (hty x ▸ ht'), hst, hsh⟩

theorem Flow.weaken_empty_types (Γ : Ctx) (Φ : Flow) : ((Φ.weaken Γ {}).forget []).types = Φ.types := by
  simp only [Flow.forget, Flow.weaken, Flow.capture, List.contains_nil, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte]
  simp

theorem Flow.weaken_empty_bounds (Γ : Ctx) (Φ : Flow) : ((Φ.weaken Γ {}).forget []).bounds = Φ.bounds := by
  simp only [Flow.forget, Flow.weaken, Flow.capture, List.contains_nil, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, List.any_nil, Bool.and_self]
  simp

theorem BindingAt.pushEnv {env l : EnvLoc} {x : String} {b : Binding} (h : BindingAt s env x l b) :
    BindingAt (s.pushEnv r) env x l b := by
  obtain ⟨hr, e, he, hb⟩ := h
  exact ⟨(Preserves.pushEnv (W := ⟨fun _ => none, fun _ => none, fun _ => []⟩)).resolves hr, e, by
    rw [pushEnv_env?_old (Logic.lt_of_env? he)]; exact he, hb⟩

theorem withEnv_old {l : EnvLoc} {bs : List (String × Ty)} {sh : List String} (hl : l < s.envs.size) :
    (W.withEnv s.envs.size bs sh).envs l = W.envs l ∧ (W.withEnv s.envs.size bs sh).shared l = W.shared l := by
  simp [StoreTy.withEnv, Nat.ne_of_lt hl]

theorem FlowOK.pushEnv {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow} {bs : List (String × Ty)}
    {sh : List String} (hs : StoreOK W s) (h : FlowOK W s env Γ σ Φ) :
    FlowOK (W.withEnv s.envs.size bs sh) (s.pushEnv r) env Γ σ Φ := by
  have hw := hs.withEnv_ext (s := s) bs sh
  refine ⟨fun x vt hx => ?_, fun y l bs' t hr hwl hm => ?_, h.types, fun i a hi => ?_, ?_⟩
  · obtain ⟨l, b, bs, hb, hwl, hm, hmut, hval, hst, hsh⟩ := h.vars x vt hx
    obtain ⟨hwl', hsh'⟩ := hw.2 l bs hwl
    exact ⟨l, b, bs, hb.pushEnv, hwl', hm, hmut, fun v hv t ht => ValueHasType.mono hw _ (hval v hv t ht),
      fun hs => hsh' ▸ hst hs, fun hm hc => hsh' ▸ hsh hm hc⟩
  · have hr0 := (Preserves.pushEnv (W := W) (r := r)).resolves_back hs hr (h.this.elim fun _ hv => hv.1.exists_env)
    obtain ⟨e, he⟩ := hr0.exists_target
    rw [(withEnv_old (Logic.lt_of_env? he)).1] at hwl
    exact h.scope y l bs' t hr0 hwl hm
  · obtain ⟨ha, hgi, la, ba, loc, len, w, n, hba, hbv, ho, hidx, hn⟩ := h.bounds i a hi
    refine ⟨ha, hgi, la, ba, loc, len, w, n, hba.pushEnv, hbv, ho, ?_, hn⟩
    cases i with
    | lit _ => exact hidx
    | var y =>
      obtain ⟨li, bi, ni, hbi, hvi, hni⟩ := hidx
      exact ⟨li, bi, ni, hbi.pushEnv, hvi, hni⟩
  · obtain ⟨v, hv, hty⟩ := h.this
    exact ⟨v, (Preserves.pushEnv (W := W)).this hv, ValueHasType.mono hw _ hty⟩

theorem ObjOK.pushEnv {o : Obj} {d : ObjTy} {bs : List (String × Ty)} {sh : List String}
    (hs : StoreOK W s) (h : ObjOK W s o d) :
    ObjOK (W.withEnv s.envs.size bs sh) (s.pushEnv r) o d := by
  have hw := hs.withEnv_ext (s := s) bs sh
  have hg : ∀ {name p}, PrototypeLacks s name p → PrototypeLacks (s.pushEnv r) name p := by
    intro name p h
    induction h with
    | root => exact .root
    | step ho hown hu _ ih => exact .step ho hown hu ih
  cases d with
  | record fs =>
    refine ⟨h.1, h.2.1, fun n m t hm => ?_⟩
    have := h.2.2 n m t hm
    revert this
    split
    · exact fun h => ⟨ValueHasType.mono hw _ h.1, h.2⟩
    · exact id
    · exact fun h => ⟨h.1, h.2.1, hg h.2.2⟩
  | array t =>
    obtain ⟨⟨len, hk, hlen, hel⟩, hp, hext, hunm, hprops⟩ := h
    refine ⟨⟨len, hk, hlen, fun i hi => ?_⟩, hp, hext, hunm, fun k p hkp => ?_⟩
    · obtain ⟨v, hv, hty⟩ := hel i hi
      exact ⟨v, hv, ValueHasType.mono hw _ hty⟩
    · obtain ⟨hk', v, w, e, c, rfl, hty⟩ := hprops k p hkp
      exact ⟨hk', v, w, e, c, rfl, ValueHasType.mono hw _ hty⟩
  | tuple ts =>
    obtain ⟨⟨hk, hlen, hel⟩, hp, hext, hunm, hprops⟩ := h
    refine ⟨⟨hk, hlen, fun i hi => ?_⟩, hp, hext, hunm, fun k p hkp => ?_⟩
    · obtain ⟨v, hv, hty⟩ := hel i hi
      exact ⟨v, hv, ValueHasType.mono hw _ hty⟩
    · obtain ⟨hk', v, w, e, c, rfl, hty⟩ := hprops k p hkp
      exact ⟨hk', v, w, e, c, rfl, ValueHasType.mono hw _ hty⟩
  | function F =>
    refine ⟨h.1, ?_⟩
    have := h.2
    revert this
    split
    · intro ⟨f, Γc, F₀, σ, hc, hk, hf, hwf, hwF, hF, hσ, hcl, henv, hsh⟩
      have henv' : FlowOK W s _ Γc σ (entryFlow []) := henv
      refine ⟨f, Γc, F₀, σ, hc, hk, hf, hwf, hwF, hF, hσ, hcl, henv'.pushEnv hs, fun y hy l bs' t hr hwl hm => ?_⟩
      have hr0 := (Preserves.pushEnv (W := W) (r := r)).resolves_back hs hr
        (henv'.this.elim fun _ hv => hv.1.exists_env)
      obtain ⟨e, he⟩ := hr0.exists_target
      have := withEnv_old (W := W) (bs := bs) (sh := sh) (Logic.lt_of_env? he)
      rw [this.1] at hwl
      rw [this.2]
      exact hsh y hy l bs' t hr0 hwl hm
    · exact id
  | builtin => exact h

theorem StoreOK.pushEnv {bs : List (String × Ty)} {sh : List String} (hs : StoreOK W s)
    (hnd : (bs.map (·.1)).Nodup)
    (hb : ∀ x t, (x, t) ∈ bs → ∃ b, r.vars.lookup x = some b ∧ ∀ v, b.value = some v → ValueHasType W v t)
    (hwf : Logic.EnvWF s s.envs.size r) :
    StoreOK (W.withEnv s.envs.size bs sh) (s.pushEnv r) := by
  have hw := hs.withEnv_ext (s := s) bs sh
  refine ⟨fun l d hd => ?_, fun l bs' hw' => ?_, hs.cells.pushEnv hwf⟩
  · obtain ⟨o, ho, hok⟩ := hs.objs l d hd
    exact ⟨o, ho, hok.pushEnv hs⟩
  · simp only [StoreTy.withEnv] at hw'
    split at hw'
    · rename_i hl
      subst hl
      cases hw'
      refine ⟨hnd, r, pushEnv_env?_new, fun x t hm => ?_⟩
      obtain ⟨b, hbx, hv⟩ := hb x t hm
      exact ⟨b, hbx, fun v h => ValueHasType.mono hw _ (hv v h)⟩
    · obtain ⟨hnd', e, he, hvars⟩ := hs.envs l bs' hw'
      refine ⟨hnd', e, by rw [pushEnv_env?_old (Logic.lt_of_env? he)]; exact he, fun x t hm => ?_⟩
      obtain ⟨b, hbx, hv⟩ := hvars x t hm
      exact ⟨b, hbx, fun v h => ValueHasType.mono hw _ (hv v h)⟩

end push

end JS.Types

namespace JS.Types

section enter

variable {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow}

/-- The record of a block with declarations. -/
def blockRec (env : EnvLoc) (decls : List (String × VarTy)) : EnvRec :=
  { outer := some env, vars := declared (decls.map fun d => (d.1, d.2.mutable)) }

/-- The store typing of a block's record. -/
def blockTy (σ : List (String × Ty)) (decls : List (String × VarTy)) : List (String × Ty) :=
  decls.map fun d => (d.1, d.2.ty.subst σ)

/-- The bindings of a block's record that closures created in its scope assign. -/
def blockShared (Γ : Ctx) (decls : List (String × VarTy)) : List String :=
  (decls.filter fun d => d.2.mutable && Γ.closureWritten.contains d.1).map (·.1)

theorem lookup_declared (decls : List (String × VarTy)) (x : String) :
    (declared (decls.map fun d => (d.1, d.2.mutable))).lookup x =
      (decls.lookup x).map fun vt => { value := none, mutable := vt.mutable } := by
  induction decls with
  | nil => rfl
  | cons d ds ih =>
    rcases d with ⟨y, vt⟩
    simp only [declared, List.map_cons, List.lookup_cons] at ih ⊢
    split <;> simp_all

theorem BindingAt.outer_rec {s : State} {env n l : EnvLoc} {x : String} {b : Binding} {r : EnvRec}
    (h : BindingAt s env x l b) (hn : s.env? n = some r) (hx : r.vars.lookup x = none)
    (hu : r.unmodelled = []) (ho : r.outer = some env) : BindingAt s n x l b :=
  ⟨.outer hn (by simp [hx]) (by simp [hu]) ho h.1, h.2⟩

theorem fresh_arguments {Γ : Ctx} {decls : List (String × VarTy)}
    (h : Γ.fresh (decls.map (·.1)) = true) : decls.lookup "arguments" = none := by
  unfold Ctx.fresh at h
  have h2 := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).2
  apply List.lookup_eq_none_iff.mpr
  intro p hp
  have := ((Bool.and_eq_true _ _).mp (h2 p.1 (List.mem_map_of_mem hp))).2
  rw [bne_iff_ne] at this ⊢
  exact fun he => this he.symm

theorem Ctx.WF.extend {Γ : Ctx} {decls : List (String × VarTy)} (h : Γ.WF)
    (hd : decls.all (Γ.wf ·.2.ty) = true) (hfa : decls.lookup "arguments" = none) :
    (Γ.extend decls).WF := by
  refine ⟨fun x vt hx => ?_, h.2.1, ?_⟩
  rotate_left
  · simp only [Ctx.extend, Ctx.lookup, List.lookup_append]
    rw [hfa, Option.none_or]; exact h.2.2
  simp only [Ctx.extend, Ctx.lookup, List.lookup_append] at hx
  cases hl : decls.lookup x with
  | none => rw [hl, Option.none_or] at hx; exact h.1 x vt hx
  | some vt' =>
    rw [hl, Option.some_or] at hx
    cases hx
    exact List.all_eq_true.mp hd _ (lookup_mem hl)

theorem Ctx.extend_lookup (Γ : Ctx) (decls : List (String × VarTy)) (x : String) :
    (Γ.extend decls).lookup x = (decls.lookup x).or (Γ.lookup x) := by
  simp only [Ctx.extend, Ctx.lookup, List.lookup_append]

theorem fresh_lookup {Γ : Ctx} {decls : List (String × VarTy)} (h : Γ.fresh (decls.map (·.1)) = true)
    {x : String} (hx : (Γ.lookup x).isSome = true) : decls.lookup x = none := by
  simp only [Ctx.fresh, Bool.and_eq_true, List.all_eq_true, List.mem_map] at h
  cases hl : decls.lookup x with
  | none => rfl
  | some vt =>
    have := h.2 x ⟨(x, vt), lookup_mem hl, rfl⟩
    simp only [Option.isNone_iff_eq_none] at this
    rw [this.1] at hx
    cases hx

theorem eraseDups_length_le : ∀ (n : Nat) (l : List String), l.length ≤ n → l.eraseDups.length ≤ l.length
  | _, [], _ => by simp
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons]
    have h₁ := eraseDups_length_le n (as.filter fun b => !b == a)
      (Nat.le_trans (List.length_filter_le _ _) (by simp at h; omega))
    have h₂ := List.length_filter_le (fun b => !b == a) as
    simp only [List.length_cons]
    omega
  | 0, _ :: _, h => by simp at h

theorem nodup_of_eraseDups_length : ∀ (n : Nat) (l : List String), l.length ≤ n →
    l.eraseDups.length = l.length → l.Nodup
  | _, [], _, _ => List.nodup_nil
  | n + 1, a :: as, hn, h => by
    rw [List.eraseDups_cons] at h
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have hle := eraseDups_length_le as.length (as.filter fun b => !b == a)
      (List.length_filter_le _ _)
    have hf := List.length_filter_le (fun b => !b == a) as
    have hall : (as.filter fun b => !b == a).length = as.length := by omega
    have heq : as.filter (fun b => !b == a) = as := List.filter_eq_self.mpr (by
      intro b hb
      exact List.length_filter_eq_length_iff.mp hall b hb)
    rw [heq] at h
    refine List.nodup_cons.mpr ⟨fun ha => ?_, nodup_of_eraseDups_length n as (by simp at hn; omega) h⟩
    have := List.length_filter_eq_length_iff.mp hall a ha
    simp at this
  | 0, _ :: _, hn, _ => by simp at hn

theorem fresh_nodup {Γ : Ctx} {decls : List (String × VarTy)} (h : Γ.fresh (decls.map (·.1)) = true) :
    (decls.map (·.1)).Nodup := by
  simp only [Ctx.fresh, Bool.and_eq_true, beq_iff_eq] at h
  exact nodup_of_eraseDups_length _ _ (Nat.le_refl _) h.1

theorem nodup_mem_eq_vt {ds : List (String × VarTy)} (hnd : (ds.map (·.1)).Nodup) {x : String}
    {t t' : VarTy} (h : (x, t) ∈ ds) (h' : (x, t') ∈ ds) : t = t' := by
  induction ds with
  | nil => simp at h
  | cons p ds ih =>
    rcases p with ⟨y, u⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.mem_cons, Prod.mk.injEq] at h h'
    rcases h with ⟨rfl, rfl⟩ | h <;> rcases h' with ⟨hy, rfl⟩ | h'
    · rfl
    · exact absurd ⟨_, h', rfl⟩ hnd.1
    · subst hy; exact absurd ⟨_, h, rfl⟩ hnd.1
    · exact ih hnd.2 h h'

theorem blockTy_mem {decls : List (String × VarTy)} {x : String} {vt : VarTy}
    (h : decls.lookup x = some vt) : (x, vt.ty.subst σ) ∈ blockTy σ decls :=
  List.mem_map.mpr ⟨(x, vt), lookup_mem h, rfl⟩

theorem blockTy_names (σ : List (String × Ty)) (decls : List (String × VarTy)) :
    (blockTy σ decls).map (·.1) = decls.map (·.1) := by
  simp [blockTy]

theorem blockShared_iff {Γ : Ctx} {decls : List (String × VarTy)} (hnd : (decls.map (·.1)).Nodup)
    {x : String} {vt : VarTy} (h : decls.lookup x = some vt) :
    x ∈ blockShared Γ decls ↔ vt.mutable = true ∧ x ∈ Γ.closureWritten := by
  simp only [blockShared, List.mem_map, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨y, vt'⟩, ⟨hm, hmut, hcw⟩, rfl⟩
    have := nodup_mem_eq_vt hnd (lookup_mem h) hm
    subst this
    exact ⟨hmut, hcw⟩
  · rintro ⟨hmut, hcw⟩
    exact ⟨(x, vt), ⟨lookup_mem h, hmut, hcw⟩, rfl⟩

/-- The facts of the enclosing scope hold in a block's new record, for the context extended with
its declarations. -/
theorem FlowOK.enter {decls : List (String × VarTy)} (hs : StoreOK W s)
    (hfresh : Γ.fresh (decls.map (·.1)) = true) (h : FlowOK W s env Γ σ Φ) {Ψ : Flow}
    (hty : Ψ.types = Φ.types) (hbd : Ψ.bounds = Φ.bounds) :
    FlowOK (W.withEnv s.envs.size (blockTy σ decls) (blockShared Γ decls))
      (s.pushEnv (blockRec env decls)) s.envs.size (Γ.extend decls) σ Ψ := by
  have h₂ := FlowOK.pushEnv (r := blockRec env decls) (bs := blockTy σ decls)
    (sh := blockShared Γ decls) hs h
  have hnd := fresh_nodup hfresh
  have hn : (s.pushEnv (blockRec env decls)).env? s.envs.size = some (blockRec env decls) :=
    pushEnv_env?_new
  have outer {x l b} (hb : BindingAt (s.pushEnv (blockRec env decls)) env x l b)
      (hx : decls.lookup x = none) : BindingAt (s.pushEnv (blockRec env decls)) s.envs.size x l b :=
    hb.outer_rec hn (by simp [blockRec, lookup_declared, hx]) rfl rfl
  have hstable : ∀ x, decls.lookup x = none → (Γ.extend decls).stable x = Γ.stable x := by
    intro x hx
    have hnot : x ∉ decls.map (·.1) := by
      intro hm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      have := List.lookup_eq_none_iff.mp hx p hp
      simp at this
    unfold Ctx.stable
    rw [Ctx.extend_lookup, hx, Option.none_or]
    simp [Ctx.extend, hnot]
  refine FlowOK.congr ?_ hty hbd
  refine ⟨fun x vt hx => ?_, fun y l bs' t hr hwl hm => ?_, fun x t hx => ?_, fun i a hi => ?_, ?_⟩
  · rw [Ctx.extend_lookup] at hx
    cases hd : decls.lookup x with
    | some vt' =>
      rw [hd] at hx
      cases hx
      refine ⟨s.envs.size, { value := none, mutable := vt.mutable }, blockTy σ decls,
        ⟨.here hn (by simp [blockRec, lookup_declared, hd]), _, hn,
          (by simp [blockRec, lookup_declared, hd])⟩,
        (by simp [StoreTy.withEnv]), blockTy_mem hd, fun h => h, fun v hv => (by simp at hv), ?_, ?_⟩
      · intro hst hsh
        simp only [StoreTy.withEnv, ↓reduceIte] at hsh
        rw [blockShared_iff hnd hd] at hsh
        unfold Ctx.stable at hst
        rw [Ctx.extend_lookup, hd, Option.some_or] at hst
        simp [Ctx.extend, hsh.1, hsh.2] at hst
      · intro hm hcw
        simp only [StoreTy.withEnv, ↓reduceIte]
        exact (blockShared_iff hnd hd).mpr ⟨hm, hcw⟩
    | none =>
      rw [hd] at hx
      simp only [Option.none_or] at hx
      obtain ⟨l, b, bs, hb, hwl, hm, hmut, hval, hst, hsh⟩ := h₂.vars x vt hx
      refine ⟨l, b, bs, outer hb hd, hwl, hm, hmut, fun v hv t ht => hval v hv t ?_,
        fun h => hst (hstable x hd ▸ h), fun hm hcw => hsh hm hcw⟩
      simpa [Flow.typeOf, Ctx.extend_lookup, hd] using ht
  · cases hr with
    | here he hx' =>
      cases Option.some.inj (he.symm.trans hn)
      simp only [blockRec, lookup_declared, Option.isSome_map] at hx'
      rw [Ctx.extend_lookup]
      cases hd : decls.lookup y <;> simp_all
    | outer he hx' hu ho hr' =>
      cases Option.some.inj (he.symm.trans hn)
      cases ho
      have hdx : decls.lookup y = none := by
        simpa [blockRec, lookup_declared] using hx'
      rw [Ctx.extend_lookup, hdx]
      simpa using h₂.scope y l bs' t hr' hwl hm
  · have := h₂.types x t hx
    rw [Ctx.extend_lookup]
    cases hd : decls.lookup x <;> simp [this]
  · obtain ⟨ha, hgi, la, ba, loc, len, w, n, hba, hbv, ho, hidx, hn'⟩ := h₂.bounds i a hi
    refine ⟨by rw [Ctx.extend_lookup]; cases decls.lookup a <;> simp [ha],
      fun y hy => by rw [Ctx.extend_lookup]; cases decls.lookup y <;> simp [hgi y hy],
      la, ba, loc, len, w, n, outer hba (fresh_lookup hfresh ha), hbv, ho, ?_, hn'⟩
    cases i with
    | lit _ => exact hidx
    | var y =>
      obtain ⟨li, bi, ni, hbi, hvi, hni⟩ := hidx
      exact ⟨li, bi, ni, outer hbi (fresh_lookup hfresh (hgi y rfl)), hvi, hni⟩
  · obtain ⟨v, hv, hty'⟩ := h₂.this
    exact ⟨v, .outer hn rfl rfl hv, hty'⟩

end enter

end JS.Types

namespace JS.Types

section exit

variable {W W' : StoreTy} {s s' : State} {env n : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)}

theorem Ctx.extend_stable {decls : List (String × VarTy)} {x : String} (hx : decls.lookup x = none) :
    (Γ.extend decls).stable x = Γ.stable x := by
  have hnot : x ∉ decls.map (·.1) := by
    intro hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    have := List.lookup_eq_none_iff.mp hx p hp
    simp at this
  unfold Ctx.stable
  rw [Ctx.extend_lookup, hx, Option.none_or]
  simp [Ctx.extend, hnot]

/-- A name the record `n` lacks resolves from `n` as from its outer record. -/
theorem Resolves.of_outer {rn : EnvRec} {x : String} {l : EnvLoc} (hn : s'.env? n = some rn)
    (hx : rn.vars.lookup x = none) (ho : rn.outer = some env) (h : Resolves s' n x l) :
    Resolves s' env x l := by
  cases h with
  | here he hx' => cases Option.some.inj (he.symm.trans hn); simp [hx] at hx'
  | outer he _ _ ho' hr =>
    cases Option.some.inj (he.symm.trans hn)
    rw [ho] at ho'
    cases ho'
    exact hr

theorem ThisIs.of_outer {rn : EnvRec} {v : Value} (hn : s'.env? n = some rn)
    (ht : rn.thisBinding = none) (ho : rn.outer = some env) (h : ThisIs s' n v) : ThisIs s' env v := by
  cases h with
  | here he ht' => cases Option.some.inj (he.symm.trans hn); rw [ht] at ht'; cases ht'
  | outer he _ ho' hr =>
    cases Option.some.inj (he.symm.trans hn)
    rw [ho] at ho'
    cases ho'
    exact hr

theorem Flow.drop_typeOf (Γ : Ctx) (Ψ : Flow) (xs : List String) (x : String) (hx : x ∉ xs) :
    (Ψ.drop xs).typeOf Γ x = Ψ.typeOf Γ x := by
  have : (Ψ.drop xs).typeOf Γ x = (Ψ.forget xs).typeOf Γ x := rfl
  rw [this, Flow.forget_typeOf]
  simp [hx]

/-- The facts after a block, without its names, hold in the enclosing environment. -/
theorem FlowOK.exit {decls : List (String × VarTy)} {rn : EnvRec} {Ψ : Flow} {Φ : Flow}
    (hn : s'.env? n = some rn) (ho : rn.outer = some env) (hthis : rn.thisBinding = none)
    (hnames : ∀ x, decls.lookup x = none → rn.vars.lookup x = none)
    (hfresh : Γ.fresh (decls.map (·.1)) = true) (h : FlowOK W' s' n (Γ.extend decls) σ Ψ)
    (h0 : FlowOK W s env Γ σ Φ) (hs : StoreOK W s) (hp : Preserves W s s') (hw : W ≼ W')
    (hnew : ∀ l bs, W'.envs l = some bs → W.envs l = none → s.envs.size ≤ l) :
    FlowOK W' s' env Γ σ (Ψ.drop (decls.map (·.1))) := by
  have hnot : ∀ x, (Γ.lookup x).isSome = true → x ∉ decls.map (·.1) := by
    intro x hx hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    have := List.lookup_eq_none_iff.mp (fresh_lookup hfresh hx) p hp
    simp at this
  have back {x l b} (hx : (Γ.lookup x).isSome = true) (hb : BindingAt s' n x l b) :
      BindingAt s' env x l b :=
    ⟨hb.1.of_outer hn (hnames x (fresh_lookup hfresh hx)) ho, hb.2⟩
  have hext : ∀ x, (Γ.lookup x).isSome = true → (Γ.extend decls).lookup x = Γ.lookup x := by
    intro x hx; rw [Ctx.extend_lookup, fresh_lookup hfresh hx, Option.none_or]
  refine ⟨fun x vt hx => ?_, fun y l bs t hr hwl hm => ?_, fun x t hx => ?_, fun i a hi => ?_, ?_⟩
  · have hxs : (Γ.lookup x).isSome = true := by simp [hx]
    obtain ⟨l, b, bs, hb, hwl, hm, hmut, hval, hst, hsh⟩ := h.vars x vt (by rw [hext x hxs]; exact hx)
    refine ⟨l, b, bs, back hxs hb, hwl, hm, hmut, fun v hv t ht => hval v hv t ?_,
      fun hs => hst (by rw [Ctx.extend_stable (fresh_lookup hfresh hxs)]; exact hs), hsh⟩
    rw [Flow.drop_typeOf Γ Ψ _ x (hnot x hxs)] at ht
    simpa [Flow.typeOf, hext x hxs] using ht
  · have hr0 := hp.resolves_back hs hr (h0.this.elim fun _ hv => hv.1.exists_env)
    cases hwl0 : W.envs l with
    | some bs0 =>
      have := (hw.2 l bs0 hwl0).1
      rw [hwl] at this
      exact h0.scope y l bs0 t hr0 hwl0 (Option.some.inj this ▸ hm)
    | none =>
      obtain ⟨e, he⟩ := hr0.exists_target
      exact absurd (Logic.lt_of_env? he) (Nat.not_lt.mpr (hnew l bs hwl hwl0))
  · have hx' : (x, t) ∈ Ψ.types := (List.mem_filter.mp hx).1
    have hxn : x ∉ decls.map (·.1) := by simpa using (List.mem_filter.mp hx).2
    have := h.types x t hx'
    rw [Ctx.extend_lookup] at this
    cases hd : decls.lookup x with
    | none => rw [hd, Option.none_or] at this; exact this
    | some vt =>
      exact absurd (List.mem_map.mpr ⟨(x, vt), lookup_mem hd, rfl⟩) hxn
  · have hi' : (i, a) ∈ (Ψ.forget (decls.map (·.1))).bounds := hi
    obtain ⟨hin, hpi⟩ := List.mem_filter.mp hi'
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at hpi
    obtain ⟨hga, hgi, la, ba, loc, len, w, m, hba, hbv, hko, hidx, hlt⟩ := h.bounds i a hin
    have hlookup : ∀ y, ((Γ.extend decls).lookup y).isSome = true → y ∉ decls.map (·.1) →
        (Γ.lookup y).isSome = true := by
      intro y hy hny
      rw [Ctx.extend_lookup] at hy
      cases hd : decls.lookup y with
      | none => rw [hd, Option.none_or] at hy; exact hy
      | some vt => exact absurd (List.mem_map.mpr ⟨(y, vt), lookup_mem hd, rfl⟩) hny
    have ha : (Γ.lookup a).isSome = true := hlookup a hga (by simpa using hpi.1)
    have hiv : ∀ y, i = .var y → (Γ.lookup y).isSome = true := fun y hy => by
      subst hy; exact hlookup y (hgi y rfl) (by simpa [Idx.mentions] using hpi.2 y)
    refine ⟨ha, hiv, la, ba, loc, len, w, m, back ha hba, hbv, hko, ?_, hlt⟩
    cases i with
    | lit _ => exact hidx
    | var y =>
      obtain ⟨li, bi, ni, hbi, hvi, hni⟩ := hidx
      exact ⟨li, bi, ni, back (hiv y rfl) hbi, hvi, hni⟩
  · obtain ⟨v, hv, hty⟩ := h.this
    exact ⟨v, hv.of_outer hn hthis ho, hty⟩

end exit

end JS.Types

namespace JS.Types

/-- A block's step, from the enclosing environment: entering the new record, then the body's
step there. -/
theorem Step.block {W W₃ : StoreTy} {s s₃ : State} {env : EnvLoc} {r : EnvRec}
    {bs : List (String × Ty)} {sh : List String} {sm : Summary} {inits : List String}
    (hs : StoreOK W s) (henv : ∃ e, s.env? env = some e) (hr : r.outer = some env)
    (hst : Step (W.withEnv s.envs.size bs sh) (s.pushEnv r) W₃ s₃ s.envs.size sm inits) :
    Step W s W₃ s₃ env sm [] where
  ext := (hs.withEnv_ext bs sh).trans hst.ext
  ok := hst.ok
  preserves := Preserves.pushEnv.trans (hs.withEnv_ext bs sh)
    (fun l d h h' => by simp [StoreTy.withEnv] at h; rw [h] at h'; cases h') hst.preserves
  assigns := by
    intro l bs' x t e e₃ hwl hm he he₃
    have hlt := Logic.lt_of_env? he
    have he₂ : (s.pushEnv r).env? l = some e := by rw [pushEnv_env?_old hlt]; exact he
    have hwl₂ : (W.withEnv s.envs.size bs sh).envs l = some bs' := by
      rw [(withEnv_old hlt).1]; exact hwl
    rcases hst.assigns l bs' x t e e₃ hwl₂ hm he₂ he₃ with h | ⟨ha, hres⟩ | ⟨hc, hsh⟩ | ⟨_, hl⟩
    · exact .inl h
    · refine .inr (.inl ⟨ha, ?_⟩)
      cases hres with
      | here he' _ => exact absurd (Logic.lt_of_env? he) (by
          rw [pushEnv_env?_new] at he'; cases he'; simp)
      | outer he' _ _ ho hres' =>
        rw [pushEnv_env?_new] at he'
        cases he'
        rw [hr] at ho
        cases ho
        exact Preserves.pushEnv.resolves_back hs hres' henv
    · exact .inr (.inr (.inl ⟨hc, by rw [← (withEnv_old hlt).2]; exact hsh⟩))
    · exact absurd hlt (by rw [hl]; exact Nat.lt_irrefl _)
  newObjs := by
    intro l d h h'
    obtain ⟨hge, hk⟩ := hst.newObjs l d h h'
    exact ⟨by simpa using hge, hk⟩
  newEnvs := by
    intro l bs' h h'
    cases h₂ : (W.withEnv s.envs.size bs sh).envs l with
    | none => exact Nat.le_trans (by simp) (hst.newEnvs l bs' h h₂)
    | some _ =>
      simp only [StoreTy.withEnv] at h₂
      split at h₂
      · rename_i he; subst he; exact Nat.le_refl _
      · rw [h₂] at h'; cases h'
  closures := hst.closures

end JS.Types
