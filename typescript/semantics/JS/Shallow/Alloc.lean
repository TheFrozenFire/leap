import JS.Shallow.Effects

/-!
# Objects

Expressions whose values are objects, `SimObj`: array literals with spread elements, slices,
record literals, literals of records, and calls of module functions returning objects. Each
evaluates without writing any existing object or record, to an object holding the shallow
contents that the evaluation allocated, or, for a call that returns one of its arguments, one of
a live variable. Declarations bind such objects to variables; `push` and field assignments
write the objects of variables the body owns.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

section pureSyntax

/-- The expressions whose values `evalPure` and `evalP` compute alike. -/
def pureSyntax : Expr → Bool
  | .num _ | .str _ | .bool _ | .null | .undefined | .ident _ => true
  | .member o _ => pureSyntax o
  | .index o k => pureSyntax o && pureSyntax k
  | _ => false

theorem evalPure_eq_evalP {s : State} {env : EnvLoc} :
    (e : Expr) → pureSyntax e = true → evalPure s env e = evalP s env e
  | .num _, _ | .str _, _ | .bool _, _ | .null, _ | .undefined, _ | .ident _, _ => rfl
  | .member o _, h => by
    simp only [evalPure, evalP, evalPure_eq_evalP o (by simpa [pureSyntax] using h)]
  | .index o k, h => by
    simp only [pureSyntax, Bool.and_eq_true] at h
    simp only [evalPure, evalP, evalPure_eq_evalP o h.1, evalPure_eq_evalP k h.2]

end pureSyntax

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

/-- Where an object value comes from: allocated after the state `st`, or, when `weak`, a live
variable's object that the body does not write. -/
def ObjFrom (Δ : Fn ν) (L : ν → Loc) (scs : List (Scope ν)) (s : σ) (st : State) (weak : Bool) (l : Loc) : Prop :=
  st.objs.size ≤ l ∨ (weak = true ∧ ∃ x, Live scs x ∧ (Vars.val s x).isObj = true ∧ x ∉ Δ.writable ∧ L x = l)

/-- An object-valued expression: it evaluates to an object holding the shallow value, in a later
world that keeps every cell of the state. -/
def SimObj {α : Type} [Shape α] (Δ : Fn ν) (scs : List (Scope ν)) (e : Expr) (f : σ → Option α) (weak : Bool) :
    Prop :=
  ∀ L E es s st a, RepL Δ L (E :: es) scs s st → f s = some a →
    Total (evalExpr · E e) ⟨fun v st' => World st' ∧ Extends st st' ∧ ∃ l, v = .object l ∧
      (Shape.toS a).Holds st' l ∧ ObjFrom Δ L scs s st weak l, fun _ _ => False⟩ st

theorem SimObj.weaken {α : Type} [Shape α] {e : Expr} {f : σ → Option α} {weak : Bool} (h : SimObj Δ scs e f weak) :
    SimObj Δ scs e f true := by
  intro L E es s st a hr ha
  refine Total.mono (h L E es s st a hr ha) (fun v st' ⟨hw, hx, l, hv, hh, hf⟩ => ⟨hw, hx, l, hv, hh, ?_⟩)
    (fun _ _ h => h)
  rcases hf with hf | ⟨-, hf⟩
  · exact .inl hf
  · exact .inr ⟨rfl, hf⟩

/-- `c ? t : e` with `c` without effects. -/
theorem simObj_cond {α : Type} [Shape α] {c t e : Expr} {fc : σ → Option Bool} {ft fe : σ → Option α} {weak : Bool}
    (hc : SimPure Δ scs c fc) (ht : SimObj Δ scs t ft weak) (he : SimObj Δ scs e fe weak) :
    SimObj Δ scs (.cond c t e) (fun s => (fc s).bind fun b => if b then ft s else fe s) weak := by
  intro L E es s st a hr hm
  simp only [Option.bind_eq_some_iff] at hm
  obtain ⟨b, hb, hm⟩ := hm
  have ec := (hc L E es s st b hr hb).1
  refine evalExpr_cond (Total.of_converges (evalP_converges c ec) ?_)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hm
    simp only [Enc.enc, toBoolean]
    exact he L E es s st a hr hm
  · simp only [↓reduceIte] at hm
    simp only [Enc.enc, toBoolean]
    exact ht L E es s st a hr hm

/-! ## Array literals -/

/-- The elements of an array literal evaluate to the encodings of the shallow array, in a later
world that keeps every cell. -/
def SimElems {α : Type} [Prim α] (Δ : Fn ν) (scs : List (Scope ν)) (elems : List ArrayElem)
    (f : σ → Option (Array α)) : Prop :=
  ∀ L E es s st a, RepL Δ L (E :: es) scs s st → f s = some a →
    Total (evalElems · E elems) ⟨fun vals st' => World st' ∧ Extends st st' ∧
      vals = (a.toList.map Enc.enc).map some, fun _ _ => False⟩ st

theorem elems_nil {α : Type} [Prim α] : SimElems (α := α) Δ scs [] (fun (_ : σ) => some #[]) := by
  intro L E es s st a hr ha
  cases ha
  exact evalElems_nil ⟨hr.world, Extends.refl st, rfl⟩

/-- An element without effects. -/
theorem elems_expr {α : Type} [Prim α] {e : Expr} {fe : σ → Option α} {rest : List ArrayElem}
    {fr : σ → Option (Array α)} (he : SimPure Δ scs e fe) (hr : SimElems Δ scs rest fr) :
    SimElems Δ scs (.expr e :: rest) (fun s => (fe s).bind fun x => (fr s).map fun r => #[x] ++ r) := by
  intro L E es s st a hrep ha
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
  obtain ⟨x, hx, r, hrr, rfl⟩ := ha
  obtain ⟨ev, -⟩ := he L E es s st x hrep hx
  refine evalElems_expr (Total.of_converges (evalP_converges e ev) ?_)
  refine Total.mono (hr L E es s st r hrep hrr) (fun vals st' ⟨hw, hx', hv⟩ => ⟨hw, hx', ?_⟩) (fun _ _ h => h)
  rw [hv]; simp

/-- A spread element over an array variable. -/
theorem elems_spreadVar {α : Type} [Prim α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (get : σ → Array α) (hget : ∀ s, Vars.val s sl.var = .arr ((get s).toList.map Enc.enc))
    {rest : List ArrayElem} {fr : σ → Option (Array α)} (hr : SimElems Δ scs rest fr) :
    SimElems Δ scs (.spread (.ident (VarNames.name sl.var)) :: rest)
      (fun s => (fr s).map fun r => get s ++ r) := by
  intro L E es s st a hrep ha
  simp only [Option.map_eq_some_iff] at ha
  obtain ⟨r, hrr, rfl⟩ := ha
  have hl := hrep.read_obj hsl hinit (hget s) rfl
  have hd : DenseArray st (L sl.var) ((get s).toList.map Enc.enc) := hrep.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) rfl
  refine evalElems_spread (Total.of_converges (evalP_converges (.ident _) (v := .object (L sl.var))
    (by simpa [evalP] using hl)) ⟨_, _, rfl, hrep.world, hd, fun st2 hw2 hx2 => ?_⟩)
  refine Total.mono (hr L E es s st2 r (hrep.extend hw2 hx2) hrr)
    (fun vals st' ⟨hw, hx', hv⟩ => ⟨hw, hx2.trans hx', ?_⟩) (fun _ _ h => h)
  rw [hv]; simp

/-- A spread element over an object-valued expression. -/
theorem elems_spreadObj {α : Type} [Prim α] {e : Expr} {fe : σ → Option (Array α)} {weak : Bool}
    (he : SimObj Δ scs e fe weak) {rest : List ArrayElem} {fr : σ → Option (Array α)} (hr : SimElems Δ scs rest fr) :
    SimElems Δ scs (.spread e :: rest) (fun s => (fe s).bind fun x => (fr s).map fun r => x ++ r) := by
  intro L E es s st a hrep ha
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
  obtain ⟨x, hx, r, hrr, rfl⟩ := ha
  refine evalElems_spread (Total.mono (he L E es s st x hrep hx) (fun v st1 ⟨hw1, hx1, l, hv, hd, _⟩ =>
    ⟨l, _, hv, hw1, hd, fun st2 hw2 hx2 => ?_⟩) (fun _ _ h => h))
  refine Total.mono (hr L E es s st2 r ((hrep.extend hw1 hx1).extend hw2 hx2) hrr)
    (fun vals st' ⟨hw, hx', hv'⟩ => ⟨hw, (hx1.trans hx2).trans hx', ?_⟩) (fun _ _ h => h)
  rw [hv']; simp

/-- An array of at most `2^32 - 1` elements, the arrays JavaScript can allocate. -/
@[inline] def arrayOf {α : Type} (a : Array α) : Option (Array α) := if a.size ≤ 2^32 - 1 then some a else none

/-- An array literal allocates a new array. -/
theorem simObj_array {α : Type} [Prim α] {elems : List ArrayElem} {f : σ → Option (Array α)}
    (h : SimElems Δ scs elems f) :
    SimObj Δ scs (.array elems) (fun s => (f s).bind arrayOf) false := by
  intro L E es s st a hr ha
  obtain ⟨a', ha', hs⟩ := Option.bind_eq_some_iff.1 ha
  unfold arrayOf at hs
  split at hs <;> cases hs
  rename_i hsize
  refine evalExpr_array (Total.mono (h L E es s st a hr ha') (fun vals st1 ⟨hw1, hx1, hv⟩ => ?_) (fun _ _ h => h))
  subst hv
  refine ⟨by simpa using hsize, ?_⟩
  rw [literalArray_some]
  have hwf : ObjWF { st1 with objs := st1.objs.push (denseArray st1.intrinsics.arrayPrototype (a.toList.map Enc.enc)) }
      st1.objs.size (denseArray st1.intrinsics.arrayPrototype (a.toList.map Enc.enc)) :=
    ObjWF.denseArray hw1.arrayPrototype_lt (by simpa using hsize) fun w hw => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw; exact Prim.valid x _
  refine ⟨hw1.pushObj hwf, hx1.trans (Extends.pushObj _), st1.objs.size, rfl, ?_, .inl hx1.objs_size⟩
  show DenseArray _ _ _
  simp [DenseArray, State.obj?]

/-! ## Slices -/

/-- `a.slice(i)` and `a.slice(i, j)` at nonnegative integers. -/
@[inline] def sliceA {α : Type} (a : Array α) (i : Int) (j : Option Int) : Option (Array α) :=
  if 0 ≤ i ∧ i ≤ 2^53 ∧ (∀ k, j = some k → 0 ≤ k ∧ k ≤ 2^53) then
    some (a.extract i.toNat ((j.getD a.size).toNat)) else none

theorem extract_map {α β : Type} (g : α → β) (a : Array α) (i j : Nat) :
    (a.extract i j).toList.map g = ((a.toList.map g).drop (min i a.size)).take (min j a.size - min i a.size) := by
  rw [Array.toList_extract, List.extract_eq_take_drop, List.map_take, List.map_drop]
  apply List.ext_getElem
  · simp; omega
  · intro n h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map]
    simp only [List.length_take, List.length_drop, List.length_map, Array.length_toList] at h1
    congr 2; omega

/-- `x.slice(i)` or `x.slice(i, j)` of an array variable, with integer arguments whose values
`evalPure` computes. -/
theorem simObj_slice {α : Type} [Prim α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (get : σ → Array α) (hget : ∀ s, Vars.val s sl.var = .arr ((get s).toList.map Enc.enc))
    {ie : Expr} {fi : σ → Option Int} (hi : SimPure Δ scs ie fi) (hpi : pureSyntax ie = true)
    {je : Option Expr} {fj : σ → Option (Option Int)}
    (hj : ∀ L E es s st b, RepL Δ L (E :: es) scs s st → fj s = some b →
      ∃ vs, evalPureArgs st E (je.toList.map .expr) = some vs ∧
        ∀ k, b = some k → vs = [.number (.ofInt k)] ∧ k.natAbs ≤ 2^53)
    (hjn : ∀ s b, fj s = some b → (b = none ↔ je = none)) :
    SimObj Δ scs (.call (.member (.ident (VarNames.name sl.var)) "slice") (.expr ie :: je.toList.map .expr))
      (fun s => (fi s).bind fun i => (fj s).bind fun j => sliceA (get s) i j) false := by
  intro L E es s st a hr ha
  simp only [Option.bind_eq_some_iff, sliceA] at ha
  obtain ⟨i, hiv, j, hjv, ha⟩ := ha
  split at ha <;> cases ha
  rename_i hb
  obtain ⟨hi0, hi53, hj0⟩ := hb
  have hl := hr.read_obj hsl hinit (hget s) rfl
  have hd : DenseArray st (L sl.var) ((get s).toList.map Enc.enc) := hr.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) rfl
  obtain ⟨ei, -⟩ := hi L E es s st i hr hiv
  obtain ⟨vs, hvs, hvsk⟩ := hj L E es s st j hr hjv
  have hkey : Number.ofInt i = Number.ofNat i.toNat := by rw [Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hi0]
  have hlen := hd.length_le hr.world
  simp only [List.length_map, Array.length_toList] at hlen
  refine evalExpr_call_slice (a := i.toNat) (vs := .number (.ofNat i.toNat) :: vs)
    (stop := min (j.getD (get s).size).toNat ((get s).toList.map Enc.enc).length) hr.world
    (by simpa [evalPure] using hl) hd
    (by simp only [evalPureArgs, evalPure_eq_evalP ie hpi, ei, Enc.enc, hkey, Option.bind_some, hvs, Option.map_some])
    rfl (by omega) ?_ ?_
  · cases j with
    | none =>
      have : je = none := (hjn s none hjv).1 rfl
      subst this
      simp only [Option.toList, List.map_nil, evalPureArgs, Option.some.injEq] at hvs
      subst hvs
      left; simp [arg]
    | some k =>
      obtain ⟨rfl, hk⟩ := hvsk k rfl
      obtain ⟨hk0, -⟩ := hj0 k rfl
      right
      refine ⟨k.toNat, ?_, by omega, by simp⟩
      simp [arg, Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hk0]
  · have hw' := hr.world.pushObj (o := denseArray st.intrinsics.arrayPrototype
      ((((get s).toList.map Enc.enc).drop (min i.toNat ((get s).toList.map Enc.enc).length)).take
        (min (j.getD (get s).size).toNat ((get s).toList.map Enc.enc).length -
          min i.toNat ((get s).toList.map Enc.enc).length)))
      (ObjWF.denseArray hr.world.arrayPrototype_lt (by simp; omega) fun w hw => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_drop (List.mem_of_mem_take hw))
        exact Prim.valid x _)
    refine ⟨hw', Extends.pushObj _, st.objs.size, rfl, ?_, .inl (Nat.le_refl _)⟩
    show DenseArray _ _ _
    simp only [DenseArray, State.obj?, Array.getElem?_push_size, List.length_map, Array.length_toList]
    rw [extract_map]

/-! ## Record literals -/

/-! ### Later worlds -/

theorem getMemberP_extends {s s' : State} (hx : Extends s s') {b k v : Value} (h : getMemberP s b k = some v) :
    getMemberP s' b k = some v := by
  cases b with
  | object l =>
    simp only [getMemberP, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨pk, hpk, hv⟩ := h
    exact ⟨pk, hpk, getPropP_kept hx.kept hv⟩
  | string t => exact h
  | _ => simp [getMemberP] at h

theorem mathBuiltin_of_spec {s : State} {env : EnvLoc} {m : String} {mo f : Loc} {fo : Obj}
    (hm : lookupVar s env "Math" = some (.object mo)) (hf : getPropP s mo (ofString m) = some (.object f))
    (hfo : s.obj? f = some fo) (hk : fo.kind = .builtin ("Math." ++ m)) :
    mathBuiltin s env m = some (mo, f) := by
  simp [mathBuiltin, hm, hf, hfo, hk]

theorem mathBuiltin_extends {s s' : State} (hx : Extends s s') {env : EnvLoc} {m : String} {r : Loc × Loc}
    (h : mathBuiltin s env m = some r) : mathBuiltin s' env m = some r := by
  obtain ⟨mo, f⟩ := r
  obtain ⟨hm, hf, fo, hfo, hk⟩ := mathBuiltin_spec h
  exact mathBuiltin_of_spec (lookupVar_extends hx hm) (getPropP_kept hx.kept hf)
    ((hx.obj _ (lt_of_obj? hfo)).trans hfo) hk

/-- An expression without effects has the same value in a later world that keeps every cell. -/
theorem evalP_extends {s s' : State} (hx : Extends s s') {env : EnvLoc} :
    (e : Expr) → {v : Value} → evalP s env e = some v → evalP s' env e = some v
  | .num _, _, h | .str _, _, h | .bool _, _, h | .null, _, h | .undefined, _, h => h
  | .ident x, _, h => lookupVar_extends hx h
  | .member obj name, v, h => by
    simp only [evalP, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨b, hb, hv⟩ := h
    exact ⟨b, evalP_extends hx obj hb, getMemberP_extends hx hv⟩
  | .index obj key, v, h => by
    simp only [evalP, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨b, hb, k, hk, hv⟩ := h
    exact ⟨b, evalP_extends hx obj hb, k, evalP_extends hx key hk, getMemberP_extends hx hv⟩
  | .unary op a, v, h => by
    simp only [evalP, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨x, hx', hv⟩ := h
    exact ⟨x, evalP_extends hx a hx', hv⟩
  | .binary op l r, v, h => by
    simp only [evalP] at h ⊢
    split at h
    · cases h
    · rename_i hop
      simp only [hop, ↓reduceIte, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨x, h1, y, h2, hv⟩ := h
      exact ⟨x, evalP_extends hx l h1, y, evalP_extends hx r h2, hv⟩
  | .logical op l r, v, h => by
    simp only [evalP, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨x, h1, hv⟩ := h
    refine ⟨x, evalP_extends hx l h1, ?_⟩
    cases op
    · by_cases hb : toBoolean x = true
      · simp only [hb, ↓reduceIte] at hv ⊢; exact evalP_extends hx r hv
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hv ⊢; exact hv
    · by_cases hb : toBoolean x = true
      · simp only [hb, ↓reduceIte] at hv ⊢; exact hv
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hv ⊢; exact evalP_extends hx r hv
    · cases x <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;>
        first | exact evalP_extends hx r hv | exact hv
  | .cond t c a, v, h => by
    simp only [evalP, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨b, hb, hv⟩ := h
    refine ⟨b, evalP_extends hx t hb, ?_⟩
    by_cases hb' : toBoolean b = true
    · simp only [hb', ↓reduceIte] at hv ⊢; exact evalP_extends hx c hv
    · simp only [hb', Bool.false_eq_true, ↓reduceIte] at hv ⊢; exact evalP_extends hx a hv
  | .call c args, v, h => by
    unfold evalP at h ⊢
    split at h
    · simp only [Option.bind_eq_some_iff] at h ⊢
      obtain ⟨r, hb, x, hx', hv⟩ := h
      exact ⟨r, mathBuiltin_extends hx hb, x, evalP_extends hx _ hx', hv⟩
    · simp only [Option.bind_eq_some_iff] at h ⊢
      obtain ⟨r, hb, x, hx', y, hy, hv⟩ := h
      exact ⟨r, mathBuiltin_extends hx hb, x, evalP_extends hx _ hx', y, evalP_extends hx _ hy, hv⟩
    · cases h
  | .template _ _, v, h | .this, v, h | .array _, v, h | .object _, v, h | .function _, v, h
  | .class _ _, v, h | .assign _ _ _, v, h | .update _ _ _, v, h
  | .superMember _, v, h | .superIndex _, v, h | .optionalChain _ _, v, h
  | .new _ _, v, h | .superCall _, v, h | .seq _ _, v, h | .yield _, v, h | .yieldStar _, v, h
  | .await _, v, h => by simp [evalP] at h
termination_by e => sizeOf e

/-! ### Record literals -/

/-- The data properties of record fields with the given keys and values. -/
def dataFields (keys : List JSString) (vs : List Value) : Fields :=
  (keys.zip vs).map fun (k, v) => (.string k, .data v)

/-- Pure expressions with values `vs`. -/
def SimVals (Δ : Fn ν) (scs : List (Scope ν)) (exprs : List Expr) (f : σ → Option (List Value)) : Prop :=
  ∀ L E es s st vs, RepL Δ L (E :: es) scs s st → f s = some vs →
    exprs.map (evalP st E) = vs.map some ∧ ∀ v ∈ vs, ∀ l, v ≠ .object l

theorem vals_nil : SimVals (σ := σ) Δ scs [] (fun _ => some []) := by
  intro L E es s st vs hr hv; cases hv; exact ⟨rfl, by simp⟩

theorem vals_cons {α : Type} [Slotted α] {e : Expr} {fe : σ → Option α} {rest : List Expr}
    {fr : σ → Option (List Value)} (he : SimPure Δ scs e fe) (hr : SimVals Δ scs rest fr) :
    SimVals Δ scs (e :: rest) (fun s => (fe s).bind fun a => (fr s).map fun vs => Enc.enc a :: vs) := by
  intro L E es s st vs hrep hv
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
  obtain ⟨a, ha, vs', hvs, rfl⟩ := hv
  obtain ⟨h1, h2⟩ := hr L E es s st vs' hrep hvs
  refine ⟨by simp [(he L E es s st a hrep ha).1, h1], ?_⟩
  intro v hv l
  simp only [List.mem_cons] at hv
  rcases hv with rfl | hv
  · rw [← Slotted.enc_toS a l]
    intro e
    have := Slotted.scalar a
    cases h : Slotted.toS a <;> simp_all [SVal.enc, SVal.isObj]
  · exact h2 v hv l

theorem lookup_append_none {α β : Type} [BEq α] {xs ys : List (α × β)} {k : α}
    (h1 : xs.lookup k = none) (h2 : ys.lookup k = none) : (xs ++ ys).lookup k = none := by
  induction xs with
  | nil => exact h2
  | cons p xs ih =>
    cases hb : k == p.1
    · simp only [List.cons_append, List.lookup, hb] at h1 ⊢; exact ih h1
    · simp [List.lookup, hb] at h1

theorem total_recordParts {st₀ : State} {E : EnvLoc} {l : Loc} (hw₀ : World st₀) (hl : st₀.objs.size ≤ l) :
    ∀ (parts : List (JSString × Expr)) (vs : List Value) (done : Fields) (st : State),
      World st → Extends st₀ st → st.obj? l = some (recordObject st.intrinsics.objectPrototype done) →
      (∀ k ∈ parts.map Prod.fst, done.lookup (.string k) = none) → (parts.map Prod.fst).Nodup →
      (∀ k ∈ parts.map Prod.fst, k ≠ ofString "__proto__") →
      (∀ p ∈ parts, (∀ f, p.2 ≠ .function f) ∧ ∀ n c, p.2 ≠ .class n c) →
      (parts.map Prod.snd).map (evalP st₀ E) = vs.map some → (∀ v ∈ vs, ∀ m, v ≠ .object m) →
      Total (fun k => recordParts k E l parts) ⟨fun _ st' => World st' ∧ Extends st₀ st' ∧
        st'.objs.size = st.objs.size ∧ (∀ m, m ≠ l → st'.obj? m = st.obj? m) ∧ st'.intrinsics = st.intrinsics ∧
        st'.obj? l = some (recordObject st.intrinsics.objectPrototype (done ++ dataFields (parts.map Prod.fst) vs)),
        fun _ _ => False⟩ st
  | [], vs, done, st, hw, hx, ho, _, _, _, _, hv, _ => by
    cases vs with
    | nil => exact recordParts_nil ⟨hw, hx, rfl, fun _ _ => rfl, rfl, by simpa [dataFields] using ho⟩
    | cons => simp at hv
  | (k, e) :: rest, vs, done, st, hw, hx, ho, hfree, hnd, hproto, hfn, hv, hprim => by
    cases vs with
    | nil => simp at hv
    | cons v vs =>
      simp only [List.map_cons, List.cons.injEq] at hv
      obtain ⟨hev, hvs⟩ := hv
      simp only [List.map_cons, List.mem_cons, forall_eq_or_imp, List.nodup_cons] at hfree hnd hproto
      obtain ⟨hfn1, hfn2⟩ := hfn (k, e) (by simp)
      refine recordParts_cons hproto.1 hfn1 hfn2 (Total.of_converges (evalP_converges e (evalP_extends hx e hev)) ?_)
      refine ⟨_, ho, rfl, rfl, rfl, by simpa [recordObject] using hfree.1, ?_⟩
      have hlt := lt_of_obj? ho
      have hvv : v.Valid st := by
        cases v with
        | object m => exact absurd rfl (hprim _ (by simp) m)
        | _ => trivial
      have hwf : ObjWF st l (recordObject st.intrinsics.objectPrototype (done ++ [(.string k, .data v)])) := by
        refine ObjWF.recordObject (by rw [hx.intrinsics]; exact Nat.lt_of_lt_of_le hw₀.objectPrototype_lt hl) fun kp hkp => ?_
        simp only [List.mem_append, List.mem_singleton] at hkp
        rcases hkp with hkp | rfl
        · exact (hw.cells.objs l _ ho).props kp hkp
        · exact hvv
      obtain ⟨hw', hx'⟩ := World.setObj hw₀ hx hw.cells hl hwf
      have ho' : ({ st with objs := st.objs.set! l (recordObject st.intrinsics.objectPrototype
          (done ++ [(.string k, .data v)])) } : State).obj? l = some (recordObject st.intrinsics.objectPrototype
          (done ++ [(.string k, .data v)])) := by simp [hlt]
      have hfree' : ∀ k' ∈ rest.map Prod.fst, (done ++ [(PropertyKey.string k, Property.data v)]).lookup (.string k') = none := by
        intro k' hk'
        refine lookup_append_none (hfree.2 k' hk') ?_
        have hne : k' ≠ k := fun e => hnd.1 (e ▸ hk')
        have hb : (PropertyKey.string k' == PropertyKey.string k) = false :=
          beq_false_of_ne fun e => hne (PropertyKey.string.inj e)
        simp only [List.lookup, hb]
      refine Total.mono (total_recordParts hw₀ hl rest vs _ _ hw' hx' ho' hfree' hnd.2 hproto.2
        (fun p hp => hfn p (by simp [hp])) hvs (fun w hw m => hprim w (by simp [hw]) m))
        (fun _ st'' ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, by simpa using h3, fun m hm => ?_, h5, ?_⟩) (fun _ _ h => h)
      · rw [h4 m hm]; simp [Ne.symm hm]
      · rw [h6]; simp [dataFields]

/-- A record literal with fixed distinct keys and fields without effects allocates a new record. -/
theorem simObj_record {α : Type} [Record α] (keys : List JSString) {exprs : List Expr}
    {F : σ → Option (List Value)} (hF : SimVals Δ scs exprs F) {f : σ → Option α}
    (hf : ∀ s a, f s = some a → ∃ vs, F s = some vs ∧ Record.fields a = dataFields keys vs)
    (hlen : keys.length = exprs.length) (hnd : keys.Nodup) (hproto : ∀ k ∈ keys, k ≠ ofString "__proto__")
    (hfn : ∀ e ∈ exprs, (∀ fn, e ≠ .function fn) ∧ ∀ n c, e ≠ .class n c) :
    SimObj Δ scs (.object ((keys.zip exprs).map fun (key, e) => .init (.lit key) e)) f false := by
  intro L E es s st a hr ha
  obtain ⟨vs, hvs, hfa⟩ := hf s a ha
  obtain ⟨hev, hprim⟩ := hF L E es s st vs hr hvs
  refine evalExpr_record ?_
  have hwf : ObjWF { st with objs := st.objs.push (recordObject st.intrinsics.objectPrototype []) } st.objs.size
      (recordObject st.intrinsics.objectPrototype []) :=
    ObjWF.recordObject hr.world.objectPrototype_lt (by simp)
  have hw1 := hr.world.pushObj hwf
  have hzip1 : (keys.zip exprs).map Prod.fst = keys := by simp [List.map_fst_zip, hlen]
  have hzip2 : (keys.zip exprs).map Prod.snd = exprs := by simp [List.map_snd_zip, hlen]
  refine Total.mono (total_recordParts hr.world (Nat.le_refl _) (keys.zip exprs) vs [] _ hw1 (Extends.pushObj _)
    (by simp) (by simp) (by rw [hzip1]; exact hnd) (by rw [hzip1]; exact hproto)
    (fun p hp => hfn p.2 (by rw [← hzip2]; exact List.mem_map_of_mem hp)) (by rw [hzip2]; exact hev) hprim)
    (fun _ st' ⟨h1, h2, _, _, _, h6⟩ => ⟨h1, h2, st.objs.size, rfl, ?_, .inl (Nat.le_refl _)⟩) (fun _ _ h => h)
  show st'.obj? st.objs.size = some (recordObject st'.intrinsics.objectPrototype (Record.fields a))
  rw [h6, hfa, hzip1, h2.intrinsics]
  simp

end JS.Shallow
