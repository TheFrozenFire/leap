import JS.Types.Metatheory.Narrowing
import JS.Types.Metatheory.Typeof
import JS.Types.Metatheory.Substitution

namespace JS.Types

/-- A current type gives its value's semantic type under the context substitution. -/
theorem EnvMatches.current_value {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow}
    (h : EnvMatches W s env Γ σ (some Φ)) {x : String} {vt : VarTy} {t : Ty}
    {l : EnvLoc} {b : Binding} {v : Value} (hx : Γ.lookup x = some vt)
    (hi : Φ.uninit.contains x = false) (ht : Φ.typeOf Γ x = some t)
    (hb : BindingAt s env x l b) (hv : b.value = some v) : ValueHasType W v (t.subst σ) := by
  obtain ⟨l', b', v', hb', hv', hty⟩ := h.binding hx hi ht
  have hh := (hb.unique hb').2
  subst b'
  have hh := Option.some.inj (hv.symm.trans hv')
  subst v'
  simpa using hty

/-- Both branches of an identifier truthiness test establish their computed flow facts. -/
theorem EnvMatches.narrowTruthy {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow}
    (h : EnvMatches W s env Γ σ (some Φ)) {x : String} {vt : VarTy} {t : Ty}
    {l : EnvLoc} {b : Binding} {v : Value} {pass : Bool} (hx : Γ.lookup x = some vt)
    (hi : Φ.uninit.contains x = false) (ht : Φ.typeOf Γ x = some t)
    (hb : BindingAt s env x l b) (hv : b.value = some v) (htest : toBoolean v = pass) :
    EnvMatches W s env Γ σ (Φ.refine x (t.narrowTruthy pass)) := by
  have hn := (h.current_value hx hi ht hb hv).narrowTruthy_subst htest
  exact h.refine_value hb hv hn.members_nonempty_of_subst (by simpa using hn)

/-- Both branches of a strict literal equality test establish their computed flow facts. -/
theorem EnvMatches.narrowEq {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow}
    (h : EnvMatches W s env Γ σ (some Φ)) {x : String} {vt : VarTy} {t u : Ty}
    {l : EnvLoc} {b : Binding} {v w : Value} {pass : Bool} (hx : Γ.lookup x = some vt)
    (hi : Φ.uninit.contains x = false) (ht : Φ.typeOf Γ x = some t)
    (hb : BindingAt s env x l b) (hv : b.value = some v) (hu : SingletonValue u w)
    (htest : isStrictlyEqual v w = pass) : EnvMatches W s env Γ σ (Φ.refine x (t.narrowEq u pass)) := by
  have hn := (h.current_value hx hi ht hb hv).narrowEq_subst hu htest
  exact h.refine_value hb hv hn.members_nonempty_of_subst (by simpa using hn)

/-- Both branches of a typeof test establish their computed flow facts. -/
theorem EnvMatches.narrowTypeof {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow}
    (h : EnvMatches W s env Γ σ (some Φ)) (hs : StoreOK W s)
    {x : String} {vt : VarTy} {t : Ty} {l : EnvLoc} {b : Binding} {v : Value}
    {actual tag : String} {pass : Bool} (hx : Γ.lookup x = some vt)
    (hi : Φ.uninit.contains x = false) (ht : Φ.typeOf Γ x = some t)
    (hb : BindingAt s env x l b) (hv : b.value = some v)
    (hr : (typeOf v).run s = (.ok (JSString.ofString actual), s)) (htest : (actual == tag) = pass) :
    EnvMatches W s env Γ σ (Φ.refine x (t.narrowTypeof tag pass)) := by
  have hn := (h.current_value hx hi ht hb hv).narrowTypeof_subst hs hr htest
  exact h.refine_value hb hv hn.members_nonempty_of_subst (by simpa using hn)

/-- The judgment's UTF-16 typeof equality test establishes its true or false branch facts. -/
theorem EnvMatches.narrowTypeof_test {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx}
    {σ : List (String × Ty)} {Φ : Flow} (h : EnvMatches W s env Γ σ (some Φ)) (hs : StoreOK W s)
    {x : String} {vt : VarTy} {t : Ty} {l : EnvLoc} {b : Binding} {v : Value}
    {actual : String} {tag : JSString} {pass : Bool} (hx : Γ.lookup x = some vt)
    (hi : Φ.uninit.contains x = false) (ht : Φ.typeOf Γ x = some t)
    (hb : BindingAt s env x l b) (hv : b.value = some v)
    (hr : (typeOf v).run s = (.ok (JSString.ofString actual), s))
    (htest : isStrictlyEqual (.string (JSString.ofString actual)) (.string tag) = pass) :
    EnvMatches W s env Γ σ (Φ.refine x (t.narrowTypeof tag.toString pass)) := by
  have hn := (h.current_value hx hi ht hb hv).narrowTypeof_test hs hr htest
  exact h.refine_value hb hv hn.members_nonempty_of_subst hn

end JS.Types
