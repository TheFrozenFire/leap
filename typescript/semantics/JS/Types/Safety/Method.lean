import JS.Types.Safety.CallExpr

/-!
# Method lookups

The admitted methods of arrays and strings are not own properties of their values: they are found
on `Array.prototype` and `String.prototype`, where the library holds built-ins satisfying their
contracts.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

theorem arrayMethod_name {t : Ty} {ro : Bool} {m : String} {F : Ty} (h : arrayMethod t ro m = some F) :
    m = "push" ∨ m = "slice" ∨ m = "indexOf" ∨ m = "includes" := by
  unfold arrayMethod at h
  split at h <;> simp_all

theorem stringMethod_name {m : String} {F : Ty} (h : stringMethod m = some F) :
    m = "slice" ∨ m = "substring" ∨ m = "charCodeAt" ∨ m = "indexOf" ∨ m = "lastIndexOf" ∨
      m = "includes" ∨ m = "startsWith" ∨ m = "endsWith" := by
  unfold stringMethod at h
  split at h <;> simp_all

/-- The key of a method name is neither an array index nor `length`. -/
theorem method_key {m : String}
    (h : m ∈ ["push", "slice", "indexOf", "includes", "substring", "charCodeAt", "lastIndexOf",
      "startsWith", "endsWith"]) :
    (PropertyKey.ofString m).isArrayIndex? = none ∧ PropertyKey.ofString m ≠ .string lengthKey := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem arrayMethod_key {t : Ty} {ro : Bool} {m : String} {F : Ty} (h : arrayMethod t ro m = some F) :
    (PropertyKey.ofString m).isArrayIndex? = none ∧ PropertyKey.ofString m ≠ .string lengthKey := by
  apply method_key
  rcases arrayMethod_name h with rfl | rfl | rfl | rfl <;> simp

theorem stringMethod_key {m : String} {F : Ty} (h : stringMethod m = some F) :
    (PropertyKey.ofString m).isArrayIndex? = none ∧ PropertyKey.ofString m ≠ .string lengthKey := by
  apply method_key
  rcases stringMethod_name h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem arrayMethod_subst (σ : List (String × Ty)) (t : Ty) (ro : Bool) (m : String) :
    (arrayMethod t ro m).map (·.subst σ) = arrayMethod (t.subst σ) ro m := by
  have hf : (σ.filter fun (x : String × Ty) => true) = σ := List.filter_eq_self.mpr (by simp)
  cases ro <;> unfold arrayMethod <;> split <;> simp [Ty.under, optNumber, hf]

theorem stringMethod_subst (σ : List (String × Ty)) (m : String) :
    (stringMethod m).map (·.subst σ) = stringMethod m := by
  unfold stringMethod
  split <;> simp [Ty.under, optNumber]

section found

variable {W : StoreTy} {s : State}

/-- A key that is neither an index nor `length` is not an own property of a typed array. -/
theorem ArrayRest.ownProperty_none {o : Obj} {t : Ty} {len : Nat} {w : Bool} (hk : o.kind = .array len w)
    (hr : ArrayRest W s o t) {key : PropertyKey} (hi : key.isArrayIndex? = none)
    (hlen : key ≠ .string lengthKey) : o.ownProperty? key = none := by
  simp only [Obj.ownProperty?, hk]
  split
  · rename_i h; exact absurd (by simpa using h) hlen
  apply List.lookup_eq_none_iff.mpr
  intro p hp
  obtain ⟨⟨i, hi', hki⟩, _⟩ := hr.2.2.2 p.1 p.2 hp
  simp only [bne_iff_ne, ne_eq]
  intro he
  rw [he, hki, Logic.PropertyKey.isArrayIndex?_ofNat hi'] at hi
  cases hi

/-- The object of a value of an array or tuple type, with its typed representation. -/
theorem ValueHasType.array_obj {σ : List (String × Ty)} {v : Value} {st : Ty} (hs : StoreOK W s)
    (hv : ValueHasType W v (st.subst σ)) (hst : (∃ e ro, st = .array e ro) ∨ (∃ ts ro, st = .tuple ts ro)) :
    ∃ l o t len w, v = .object l ∧ s.obj? l = some o ∧ o.kind = .array len w ∧ ArrayRest W s o t := by
  have : ∃ l d, v = .object l ∧ W.objs l = some d ∧ ((∃ e, d = .array e) ∨ (∃ ts, d = .tuple ts)) := by
    rcases hst with ⟨e, ro, rfl⟩ | ⟨ts, ro, rfl⟩
    · rw [Ty.subst_array] at hv
      obtain ⟨l, d, rfl, hd, hview⟩ := hv
      refine ⟨l, d, rfl, hd, ?_⟩
      cases d with
      | array e' => exact .inl ⟨e', rfl⟩
      | tuple ts => exact .inr ⟨ts, rfl⟩
      | record _ => simp [ObjTy.view, sub] at hview
      | function F | builtin _ F =>
        obtain ⟨o, _, hok⟩ := hs.objs l _ hd
        obtain ⟨_, _, _, _, _, rfl⟩ := hok.1
        simp [ObjTy.view, sub] at hview
    · rw [Ty.subst_tuple] at hv
      obtain ⟨l, d, rfl, hd, hview⟩ := hv
      refine ⟨l, d, rfl, hd, ?_⟩
      cases d with
      | array e' => exact .inl ⟨e', rfl⟩
      | tuple ts => exact .inr ⟨ts, rfl⟩
      | record _ => simp [ObjTy.view, sub] at hview
      | function F | builtin _ F =>
        obtain ⟨o, _, hok⟩ := hs.objs l _ hd
        obtain ⟨_, _, _, _, _, rfl⟩ := hok.1
        simp [ObjTy.view, sub] at hview
  obtain ⟨l, d, rfl, hd, hdk⟩ := this
  obtain ⟨o, ho, hok⟩ := hs.objs l d hd
  rcases hdk with ⟨e, rfl⟩ | ⟨ts, rfl⟩
  · obtain ⟨⟨len, hk, _, _⟩, hr⟩ := hok
    exact ⟨l, o, e, len, true, rfl, ho, hk, hr⟩
  · obtain ⟨⟨hk, _, _⟩, hr⟩ := hok
    exact ⟨l, o, _, ts.length, true, rfl, ho, hk, hr⟩

/-- An admitted array method read from a value of an array or tuple type: the library's built-in. -/
theorem array_method_found {σ : List (String × Ty)} (hs : StoreOK W s) (hl : LibraryOK W s)
    {st : Ty} {v : Value} (hv : ValueHasType W v (st.subst σ)) {t : Ty} {ro : Bool} {m : String}
    {F : Ty} (hm : arrayMethod t ro m = some F)
    (hst : (∃ e, st = .array e ro ∧ t = e) ∨ (∃ ts, st = .tuple ts ro ∧ t = Ty.ofMembers ts ∧ ro = true))
    {call : CallFn} :
    ∃ f fo b, run (getMember call v (.string (JSString.ofString m))) s = (.ok (.object f), s) ∧
      s.obj? f = some fo ∧ fo.kind = .builtin b ∧ BuiltinOK b (F.subst σ) := by
  obtain ⟨b, hma, hb⟩ := hl.2.2.2.2.1 (t.subst σ) ro m (F.subst σ)
    (by rw [← arrayMethod_subst, hm]; rfl)
  obtain ⟨ao, w, e, c, f, fo, hao, hown, hu, hf, hfk, _⟩ := hma
  obtain ⟨l, o, t', len, wr, rfl, ho, hk, hr⟩ := hv.array_obj hs (by
    rcases hst with ⟨e, rfl, _⟩ | ⟨ts, rfl, _⟩
    · exact .inl ⟨e, ro, rfl⟩
    · exact .inr ⟨ts, ro, rfl⟩)
  obtain ⟨hki, hkl⟩ := arrayMethod_key hm
  have hfind : FindsProp s (PropertyKey.ofString m) l (some (.data (.object f) w e c)) :=
    .proto ho (hr.ownProperty_none hk hki hkl) (by rw [hr.2.2.1]; rfl) hr.1 (.own hao hown)
  refine ⟨f, fo, b, ?_, hf, hfk, hb⟩
  rw [show PropertyKey.ofString m = .string (JSString.ofString m) from rfl] at hfind
  rw [run_getMember_object hs hfind, run_propertyValue_data]

/-- An admitted string method read from a string: the library's built-in. -/
theorem string_method_found (hs : StoreOK W s) (hl : LibraryOK W s) {str : JSString} {m : String}
    {F : Ty} (hm : stringMethod m = some F) {call : CallFn} :
    ∃ f fo b, run (getMember call (.string str) (.string (JSString.ofString m))) s = (.ok (.object f), s) ∧
      s.obj? f = some fo ∧ fo.kind = .builtin b ∧ BuiltinOK b F := by
  obtain ⟨b, hma, hb⟩ := hl.2.2.2.2.2.1 m F hm
  obtain ⟨so, w, e, c, f, fo, hso, hown, _, hf, hfk, _⟩ := hma
  obtain ⟨hki, hkl⟩ := stringMethod_key hm
  have hfind : FindsProp s (PropertyKey.ofString m) s.intrinsics.stringPrototype
      (some (.data (.object f) w e c)) := .own hso hown
  refine ⟨f, fo, b, ?_, hf, hfk, hb⟩
  have hprim : primitiveOwnProperty? (.string str) (PropertyKey.ofString m) = none := by
    simp only [primitiveOwnProperty?]
    split
    · rename_i h; exact absurd (by simpa using h) hkl
    · rw [hki]; rfl
  have hprim' : primitiveOwnProperty? (.string str) (.string (JSString.ofString m)) = none := hprim
  have hfind' : FindsProp s (.string (JSString.ofString m)) s.intrinsics.stringPrototype
      (some (.data (.object f) w e c)) := hfind
  simp only [getMember, getV, getPropOf, findPrimitiveProperty?, primitivePrototype, Bool.false_eq_true,
    ↓reduceIte]
  rw [run_bind, run_toPropertyKey_string]
  simp only [hprim', run_bind, JS.intrinsics, Logic.run_get, run_pure]
  rw [run_findProperty hs hfind']
  rfl

end found

end JS.Types
