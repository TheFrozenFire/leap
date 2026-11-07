import JS.Types.Safety.Step

/-!
# New objects

A state that only gains objects, keeping its environment records and existing objects, keeps
the store typing and every flow fact: allocation, such as of the error object a TypeError
throws, is invisible to typing.
-/

namespace JS.Types

/-- `s'` has the environment records, intrinsics and global environment of `s` and keeps its
objects. -/
structure Grows (s s' : State) : Prop where
  envs : ∀ l, s'.env? l = s.env? l
  objs : ∀ l o, s.obj? l = some o → s'.obj? l = some o
  objs_size : s.objs.size ≤ s'.objs.size
  envs_size : s'.envs.size = s.envs.size
  intrinsics : s'.intrinsics = s.intrinsics
  globalEnv : s'.globalEnv = s.globalEnv

theorem Grows.refl (s : State) : Grows s s :=
  ⟨fun _ => rfl, fun _ _ h => h, Nat.le_refl _, rfl, rfl, rfl⟩

theorem Grows.trans {s₁ s₂ s₃ : State} (h₁ : Grows s₁ s₂) (h₂ : Grows s₂ s₃) : Grows s₁ s₃ :=
  ⟨fun l => (h₂.envs l).trans (h₁.envs l), fun l o h => h₂.objs l o (h₁.objs l o h),
    Nat.le_trans h₁.objs_size h₂.objs_size, h₂.envs_size.trans h₁.envs_size,
    h₂.intrinsics.trans h₁.intrinsics, h₂.globalEnv.trans h₁.globalEnv⟩

theorem Grows.push (s : State) (o : Obj) : Grows s { s with objs := s.objs.push o } :=
  ⟨fun _ => rfl, fun l o' h => by
    simp only [Logic.obj?_pushObj, Nat.ne_of_lt (obj?_lt h), ↓reduceIte]; exact h,
    by simp, rfl, rfl, rfl⟩

/-- Pushing an object that is not a closure keeps the closures. -/
theorem ClosuresFrom.push (s : State) (o : Obj) (hk : ∀ c, o.kind ≠ .closure c) :
    ClosuresFrom s { s with objs := s.objs.push o } := by
  intro l o' c h hc
  simp only [Logic.obj?_pushObj] at h
  split at h
  · cases h; exact absurd hc (hk c)
  · exact ⟨o', h, hc⟩

section grows

variable {s s' : State} (hg : Grows s s')
include hg

theorem Grows.resolves {env l : EnvLoc} {x : String} (h : Resolves s env x l) : Resolves s' env x l := by
  induction h with
  | here he hx => exact .here (by rw [hg.envs]; exact he) hx
  | outer he hx hu ho _ ih => exact .outer (by rw [hg.envs]; exact he) hx hu ho ih

theorem Grows.resolves_back {env l : EnvLoc} {x : String} (h : Resolves s' env x l) :
    Resolves s env x l := by
  induction h with
  | here he hx => exact .here (by rw [← hg.envs]; exact he) hx
  | outer he hx hu ho _ ih => exact .outer (by rw [← hg.envs]; exact he) hx hu ho ih

theorem Grows.binding {env l : EnvLoc} {x : String} {b : Binding} (h : BindingAt s env x l b) :
    BindingAt s' env x l b := by
  obtain ⟨hr, e, he, hb⟩ := h
  exact ⟨hg.resolves hr, e, by rw [hg.envs]; exact he, hb⟩

theorem Grows.this {env : EnvLoc} {v : Value} (h : ThisIs s env v) : ThisIs s' env v := by
  induction h with
  | here he ht hv => exact .here (by rw [hg.envs]; exact he) ht hv
  | outer he ht ho _ ih => exact .outer (by rw [hg.envs]; exact he) ht ho ih

theorem Grows.prototypeLacks {name : PropertyKey} {p : Option Loc} (h : PrototypeLacks s name p) :
    PrototypeLacks s' name p := by
  induction h with
  | root => exact .root
  | step ho hown hu _ ih => exact .step (hg.objs _ _ ho) hown hu ih

theorem Grows.flowOK {W : StoreTy} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    (h : FlowOK W s env Γ σ Φ) : FlowOK W s' env Γ σ Φ := by
  refine ⟨fun x vt hx => ?_, fun y l bs t hr => h.scope y l bs t (hg.resolves_back hr), h.types,
    fun i a hi => ?_, ?_⟩
  · obtain ⟨l, b, bs, hb, rest⟩ := h.vars x vt hx
    exact ⟨l, b, bs, hg.binding hb, rest⟩
  · obtain ⟨ha, hi', la, ba, loc, len, w, n, hba, hbv, ho, hidx, hn⟩ := h.bounds i a hi
    refine ⟨ha, hi', la, ba, loc, len, w, n, hg.binding hba, hbv, ?_, ?_, hn⟩
    · cases hl : s.obj? loc with
      | none => rw [hl] at ho; cases ho
      | some o => rw [hl] at ho; rw [hg.objs loc o hl]; exact ho
    · cases i with
      | lit _ => exact hidx
      | var y =>
        obtain ⟨li, bi, ni, hbi, hvi, hni⟩ := hidx
        exact ⟨li, bi, ni, hg.binding hbi, hvi, hni⟩
  · obtain ⟨v, hv, hty⟩ := h.this
    exact ⟨v, hg.this hv, hty⟩

theorem Grows.envMatches {W : StoreTy} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Fl}
    (h : EnvMatches W s env Γ σ Φ) : EnvMatches W s' env Γ σ Φ := by
  cases Φ with
  | none => exact h
  | some Φ => exact hg.flowOK h

theorem Grows.closureHasType {W : StoreTy} {c : Closure} {F : Ty} (h : ClosureHasType W s c F) :
    ClosureHasType W s' c F := by
  obtain ⟨f, Γc, F₀, σ, hc, hk, hf, hwf, hwF, hF, hσ, hcl, he, hsh⟩ := h
  exact ⟨f, Γc, F₀, σ, hc, hk, hf, hwf, hwF, hF, hσ, hcl, hg.envMatches he,
    fun y hy l bs t hr => hsh y hy l bs t (hg.resolves_back hr)⟩

theorem Grows.objOK {W : StoreTy} {o : Obj} {d : ObjTy} (h : ObjOK W s o d) : ObjOK W s' o d := by
  cases d with
  | record fs =>
    refine ⟨h.1, h.2.1, (by rw [hg.intrinsics]; exact h.2.2.1), fun n m t hm => ?_⟩
    have := h.2.2.2 n m t hm
    revert this
    split
    · exact id
    · exact id
    · exact fun h => ⟨h.1, h.2.1, hg.prototypeLacks h.2.2⟩
  | array t =>
    obtain ⟨hk, hp, rest⟩ := h
    exact ⟨hk, by rw [hg.intrinsics]; exact hp, rest⟩
  | tuple ts =>
    obtain ⟨hk, hp, rest⟩ := h
    exact ⟨hk, by rw [hg.intrinsics]; exact hp, rest⟩
  | function F =>
    refine ⟨h.1, ?_⟩
    have := h.2
    revert this
    split
    · exact hg.closureHasType
    · exact id
  | builtin name F => exact h

/-- New objects keep a state typed, when its cells stay well-formed. -/
theorem Grows.storeOK {W : StoreTy} (h : StoreOK W s) (hc : Logic.CellsWF s') : StoreOK W s' := by
  refine ⟨fun l d hd => ?_, fun l bs hb => ?_, hc, fun l bs hb => ?_⟩
  · obtain ⟨o, ho, hok⟩ := h.objs l d hd
    exact ⟨o, hg.objs l o ho, hg.objOK hok⟩
  · obtain ⟨hnd, e, he, hv⟩ := h.envs l bs hb
    exact ⟨hnd, e, by rw [hg.envs]; exact he, hv⟩
  · obtain ⟨e, he, hi⟩ := h.direct l bs hb
    exact ⟨e, by rw [hg.envs]; exact he, hi⟩

theorem Grows.preserves (W : StoreTy) (hm : s'.modules = s.modules := by rfl) : Preserves W s s' where
  objs_size := hg.objs_size
  envs_size := hg.envs_size ▸ Nat.le_refl _
  envs := fun l e he => ⟨e, by rw [hg.envs]; exact he, rfl, rfl, rfl, fun _ => rfl,
    fun _ b hb hi => ⟨b, hb, hi⟩⟩
  objs := fun l o ho => .inr (hg.objs l o ho)
  lengths := fun l len w h => by
    cases hl : s.obj? l with
    | none => rw [hl] at h; cases h
    | some o => rw [hl] at h; exact ⟨len, w, by rw [hg.objs l o hl]; exact h, Nat.le_refl _⟩
  intrinsics := hg.intrinsics
  globalEnv := hg.globalEnv
  indirect := fun l _ _ h h' => by rw [hg.envs, h] at h'; cases h'; rfl
  modules := hm

theorem Grows.assigns (W : StoreTy) (env : EnvLoc) (sm : Summary) (inits : List String) :
    Assigns W s s' env sm inits := by
  intro l bs x t e e' _ _ he he'
  rw [hg.envs, he] at he'
  cases he'
  exact .inl rfl

/-- A step that only allocates objects other than closures. -/
theorem Grows.step {W : StoreTy} (h : StoreOK W s) (hc : Logic.CellsWF s') (hcl : ClosuresFrom s s')
    (env : EnvLoc) (sm : Summary) (inits : List String) (hm : s'.modules = s.modules := by rfl) :
    Step W s W s' env sm inits where
  ext := WorldExtends.refl W
  ok := hg.storeOK h hc
  preserves := hg.preserves W hm
  assigns := hg.assigns W env sm inits
  newObjs := fun _ _ h h' => by rw [h] at h'; cases h'
  newEnvs := fun _ _ h h' => by rw [h] at h'; cases h'
  closures := hcl.fragment

end grows

end JS.Types
