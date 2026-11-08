import JS.Logic
import JS.Shallow.Model

/-!
# The representation relation

How a shallow state represents the deep state of a running function body. `Rep Δ scs s E σ`
says that the deep state `σ`, running in the environment `E`, is represented by the shallow
state `s`, where the environment records from `E` out to the call's function environment record
hold the scopes `scs`:

- each scope is a list of slots, a variable with its mutability and whether it is initialized;
  the record of a scope binds exactly its slots' names, in order, initialized slots to the
  encoding of the variable's shallow value, an array by its location;
- each initialized object variable (an array of primitives, a record of primitive fields, or an
  array of records) holds its shallow contents at its own location, which no other variable
  shares, allocated after the realm, either during the call or passed by the caller;
- the temporaries of the running statements (the iterators of `for-of` loops) are kept;
- every cell of the caller's state other than the arrays it passed is kept.

The relation is the loop invariant of every loop and the frame of every statement: a statement's
simulation lemma says that from a represented state, the deep statement completes the way the
shallow one does, in a represented state.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

/-- A record of primitive fields: the data properties of an object literal. -/
abbrev Fields := List (PropertyKey × Property)

/-- The shallow value of a variable: a primitive, or an object given by its contents. -/
inductive SVal where
  | num (n : Number)
  | int (k : Int)
  | bool (b : Bool)
  | str (t : JSString)
  /-- A dense array of primitive values. -/
  | arr (vs : List Value)
  /-- An ordinary object with the given data properties. -/
  | record (fs : Fields)
  /-- A dense array of references to records. -/
  | records (rs : List Fields)
  /-- A function value, whose behavior a callback hypothesis on its location gives. -/
  | fn

/-- The deep value a shallow value encodes, with `l` the location of an object. -/
def SVal.enc (l : Loc) : SVal → Value
  | .num n => .number n
  | .int k => .number (.ofInt k)
  | .bool b => .bool b
  | .str t => .string t
  | .arr _ | .record _ | .records _ | .fn => .object l

/-- The shallow values that are objects. -/
def SVal.isObj : SVal → Bool
  | .arr _ | .record _ | .records _ | .fn => true
  | _ => false

/-- The representation invariant of a value: integers are exact Numbers. -/
def SVal.Ok : SVal → Prop
  | .int k => k.natAbs ≤ 2^53
  | _ => True

/-- The object at `l` of `st` holds the shallow object `v`. -/
def SVal.Holds (st : State) (l : Loc) : SVal → Prop
  | .arr vs => DenseArray st l vs
  | .record fs => st.obj? l = some (recordObject st.intrinsics.objectPrototype fs)
  | .records rs => ∃ refs : List Loc, DenseArray st l (refs.map .object) ∧ refs.length = rs.length ∧
      ∀ p ∈ refs.zip rs, st.obj? p.1 = some (recordObject st.intrinsics.objectPrototype p.2)
  | .fn => ∃ o c, st.obj? l = some o ∧ o.kind = .closure c
  | _ => True

/-- The JavaScript names of the variables of a function. -/
class VarNames (ν : Type) where
  name : ν → String

/-- The variables of a shallow state and their shallow values. -/
class Vars (σ : Type) (ν : outParam Type) where
  val : σ → ν → SVal

/-- A variable in a scope: whether it is mutable (`let`) and whether it is initialized. -/
structure Slot (ν : Type) where
  var : ν
  mutable : Bool
  init : Bool
  deriving DecidableEq

abbrev Scope (ν : Type) := List (Slot ν)

section

variable {σ ν : Type} [VarNames ν] [Vars σ ν]

/-- The binding a slot has in its record. -/
def bindingOf (L : ν → Loc) (s : σ) (sl : Slot ν) : String × Binding :=
  (VarNames.name sl.var, ⟨if sl.init then some ((Vars.val s sl.var).enc (L sl.var)) else none, sl.mutable⟩)

/-- The names of the scopes. -/
def names (scs : List (Scope ν)) : List String := scs.flatten.map fun sl => VarNames.name sl.var

end

/-- A scope after the declaration of `x` initializes it. -/
def Scope.initSlot {ν : Type} [DecidableEq ν] (sc : Scope ν) (x : ν) : Scope ν :=
  sc.map fun sl => if sl.var = x then { sl with init := true } else sl

/-- `s'` keeps every object of `s` except those at `owned`, every environment record, the
intrinsics and the global environment. -/
structure KeepsBut (s s' : State) (owned : List Loc) : Prop where
  objs_size : s.objs.size ≤ s'.objs.size
  envs_size : s.envs.size ≤ s'.envs.size
  obj : ∀ l, l < s.objs.size → l ∉ owned → s'.obj? l = s.obj? l
  env : ∀ e, e < s.envs.size → s'.env? e = s.env? e
  intrinsics : s'.intrinsics = s.intrinsics
  globalEnv : s'.globalEnv = s.globalEnv

theorem KeepsBut.trans {s s' s'' : State} {owned : List Loc} (h : KeepsBut s s' owned)
    (h' : KeepsBut s' s'' owned) : KeepsBut s s'' owned :=
  ⟨Nat.le_trans h.objs_size h'.objs_size, Nat.le_trans h.envs_size h'.envs_size,
   fun l hl ho => (h'.obj l (Nat.lt_of_lt_of_le hl h.objs_size) ho).trans (h.obj l hl ho),
   fun e he => (h'.env e (Nat.lt_of_lt_of_le he h.envs_size)).trans (h.env e he),
   h'.intrinsics.trans h.intrinsics, h'.globalEnv.trans h.globalEnv⟩

theorem KeepsBut.of_extends {s s' : State} {owned : List Loc} (h : Extends s s') : KeepsBut s s' owned :=
  ⟨h.objs_size, h.envs_size, fun l hl _ => h.obj l hl, h.env, h.intrinsics, h.globalEnv⟩

theorem KeepsBut.refl (s : State) (owned : List Loc) : KeepsBut s s owned :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

/-- The fixed parts of a running call: the caller's state `s₀`, an earlier world `realm` whose
cells the call keeps, the function environment record and the closure's environment, the
record's `this` binding and arguments object, the caller's arrays the call may write, the
object parameters with the locations they hold, the object variables the body may write, and
the temporaries of the running statements with their objects. -/
structure Fn (ν : Type) where
  s₀ : State
  realm : State
  fenv : EnvLoc
  menv : EnvLoc
  this : ThisBinding
  argsL : Loc
  owned : List Loc
  pins : List (ν × Loc)
  writable : List ν
  temps : List (Loc × Obj) := []
  /-- Whether the function is an arrow function, whose record binds neither `arguments` nor
  `this`. -/
  arrow : Bool := false

section

variable {σ ν : Type} [VarNames ν] [Vars σ ν]

/-- The bindings of the function environment record before those of the function scope: the
arguments object, except for an arrow function. -/
def Fn.pre (Δ : Fn ν) : List (String × Binding) :=
  if Δ.arrow then [] else [("arguments", ⟨some (.object Δ.argsL), false⟩)]

/-- The function environment record with the bindings of the function scope. -/
def Fn.record (Δ : Fn ν) (vars : List (String × Binding)) : EnvRec :=
  { vars := Δ.pre ++ vars, outer := some Δ.menv, thisBinding := if Δ.arrow then none else some Δ.this }

/-- The record of a block or loop scope. -/
def blockRec (vars : List (String × Binding)) (outer : EnvLoc) : EnvRec :=
  { vars, outer := some outer }

/-- The records at `Es`, from the current one out to the function environment record, hold the
scopes. -/
inductive Chain (Δ : Fn ν) (L : ν → Loc) (s : σ) (st : State) : List EnvLoc → List (Scope ν) → Prop
  | fn {sc : Scope ν} : st.env? Δ.fenv = some (Δ.record (sc.map (bindingOf L s))) → Chain Δ L s st [Δ.fenv] [sc]
  | blk {e e' : EnvLoc} {es : List EnvLoc} {sc : Scope ν} {scs : List (Scope ν)} :
      st.env? e = some (blockRec (sc.map (bindingOf L s)) e') → e' < e → Chain Δ L s st (e' :: es) scs →
      Chain Δ L s st (e :: e' :: es) (sc :: scs)

/-- An initialized slot of the scopes. -/
def Live (scs : List (Scope ν)) (x : ν) : Prop := ∃ sl ∈ scs.flatten, sl.var = x ∧ sl.init = true

/-- The representation relation with the locations `L` of the object variables, for the records
at `Es`. -/
structure RepL (Δ : Fn ν) (L : ν → Loc) (Es : List EnvLoc) (scs : List (Scope ν)) (s : σ) (st : State) : Prop where
  realmWorld : World Δ.realm
  world : World st
  realm : Extends Δ.realm st
  keeps : KeepsBut Δ.s₀ st Δ.owned
  realm_s₀ : Extends Δ.realm Δ.s₀
  fresh : Δ.s₀.envs.size ≤ Δ.fenv
  menv : Δ.menv < Δ.s₀.envs.size
  chain : Chain Δ L s st Es scs
  nodup : ("arguments" :: names scs).Nodup
  oks : ∀ x, Live scs x → (Vars.val s x).Ok
  objs : ∀ x, Live scs x → (Vars.val s x).isObj →
    (Vars.val s x).Holds st (L x) ∧ Δ.realm.objs.size ≤ L x ∧
      (x ∈ Δ.writable → Δ.s₀.objs.size ≤ L x ∨ L x ∈ Δ.owned) ∧
      (Δ.s₀.objs.size ≤ L x ∨ L x ∈ Δ.pins.map Prod.snd)
  distinct : ∀ x y, Live scs x → Live scs y → (Vars.val s x).isObj → (Vars.val s y).isObj →
    x ≠ y → (x ∈ Δ.writable ∨ y ∈ Δ.writable) → L x ≠ L y
  pins : ∀ p ∈ Δ.pins, L p.1 = p.2
  temps : ∀ p ∈ Δ.temps, st.obj? p.1 = some p.2 ∧ ∀ x, Live scs x → (Vars.val s x).isObj → L x ≠ p.1

/-- The representation relation: the code runs in the first record of `Es`. -/
def Rep (Δ : Fn ν) (Es : List EnvLoc) (scs : List (Scope ν)) (s : σ) (st : State) : Prop :=
  ∃ L, RepL Δ L Es scs s st

end

/-! ## Lists of bindings -/

section lists

variable {σ ν : Type} [VarNames ν] [Vars σ ν]

theorem lookup_map_bindingOf {L : ν → Loc} {s : σ} {sc : Scope ν} {x : String} :
    (sc.map (bindingOf L s)).lookup x =
      ((sc.find? fun sl => VarNames.name sl.var == x).map fun sl => (bindingOf L s sl).2) := by
  induction sc with
  | nil => rfl
  | cons sl sc ih =>
    rw [List.map_cons, List.find?_cons]
    by_cases h : VarNames.name sl.var = x
    · have h1 : (x == VarNames.name sl.var) = true := beq_iff_eq.2 h.symm
      have h2 : (VarNames.name sl.var == x) = true := beq_iff_eq.2 h
      rw [h2]; simp only [bindingOf, List.lookup, h1, Option.map_some]
    · have h1 : (x == VarNames.name sl.var) = false := beq_false_of_ne fun e => h e.symm
      have h2 : (VarNames.name sl.var == x) = false := beq_false_of_ne h
      rw [h2, ← ih]; simp only [bindingOf, List.lookup, h1]

theorem find?_name_of_mem {sc : Scope ν} (hnd : (sc.map fun sl => VarNames.name sl.var).Nodup)
    {sl : Slot ν} (hsl : sl ∈ sc) :
    sc.find? (fun sl' => VarNames.name sl'.var == VarNames.name sl.var) = some sl := by
  induction sc with
  | nil => cases hsl
  | cons a sc ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.1 hsl with rfl | hm
    · simp
    · have hne : VarNames.name a.var ≠ VarNames.name sl.var := fun e => hnd.1 sl hm e.symm
      rw [beq_false_of_ne hne]; exact ih hnd.2 hm

theorem find?_name_none {sc : Scope ν} {x : String}
    (hx : x ∉ sc.map fun sl => VarNames.name sl.var) :
    sc.find? (fun sl => VarNames.name sl.var == x) = none := by
  rw [List.find?_eq_none]
  intro sl hsl
  simp only [beq_iff_eq]
  intro e; exact hx (List.mem_map.2 ⟨sl, hsl, e⟩)

end lists

/-! ## Scopes -/

section scopes

variable {σ ν : Type} [VarNames ν] [Vars σ ν]

theorem nodup_cons_scope {sc : Scope ν} {scs : List (Scope ν)}
    (h : ("arguments" :: names (sc :: scs)).Nodup) :
    ("arguments" :: names scs).Nodup ∧ (sc.map fun sl => VarNames.name sl.var).Nodup ∧
      (∀ sl ∈ sc, VarNames.name sl.var ∉ names scs) ∧ (∀ sl ∈ sc, VarNames.name sl.var ≠ "arguments") := by
  simp only [names, List.flatten_cons, List.map_append, List.nodup_cons, List.mem_append, not_or,
    List.nodup_append] at h
  obtain ⟨⟨ha, hb⟩, hsc, hscs, hdisj⟩ := h
  refine ⟨List.nodup_cons.2 ⟨hb, hscs⟩, hsc, fun sl hsl hm => ?_, fun sl hsl he => ?_⟩
  · exact hdisj _ (List.mem_map_of_mem hsl) _ hm rfl
  · exact ha (he ▸ List.mem_map_of_mem hsl)

theorem map_bindingOf_congr {L : ν → Loc} {s s' : σ} {sc : Scope ν}
    (h : ∀ sl ∈ sc, Vars.val s' sl.var = Vars.val s sl.var) :
    sc.map (bindingOf L s') = sc.map (bindingOf L s) :=
  List.map_congr_left fun sl hsl => by simp [bindingOf, h sl hsl]

theorem slot_eq_of_name {sc : Scope ν} (hnd : (sc.map fun sl => VarNames.name sl.var).Nodup)
    {a b : Slot ν} (ha : a ∈ sc) (hb : b ∈ sc) (h : VarNames.name a.var = VarNames.name b.var) : a = b := by
  induction sc with
  | nil => cases ha
  | cons c sc ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · rw [ha', hb']
    · subst ha'; exact absurd h.symm (hnd.1 b hb')
    · subst hb'; exact absurd h (hnd.1 a ha')
    · exact ih hnd.2 ha' hb'

theorem updateVars_map_bindingOf {L : ν → Loc} {s s' : σ} {sc : Scope ν}
    (hnd : (sc.map fun sl => VarNames.name sl.var).Nodup) {sl : Slot ν} (hsl : sl ∈ sc)
    (hinit : sl.init = true) (hother : ∀ y, y ≠ sl.var → Vars.val s' y = Vars.val s y) :
    updateVars (sc.map (bindingOf L s)) (VarNames.name sl.var)
        ⟨some ((Vars.val s' sl.var).enc (L sl.var)), sl.mutable⟩ = sc.map (bindingOf L s') := by
  simp only [updateVars, List.map_map]
  refine List.map_congr_left fun sl' hsl' => ?_
  simp only [Function.comp, bindingOf]
  by_cases hn : VarNames.name sl'.var = VarNames.name sl.var
  · have := slot_eq_of_name hnd hsl' hsl hn
    subst this
    simp [hinit]
  · have hv : sl'.var ≠ sl.var := fun e => hn (e ▸ rfl)
    simp [hn, hother _ hv]

theorem lookup_scope {L : ν → Loc} {s : σ} {sc : Scope ν}
    (hnd : (sc.map fun sl => VarNames.name sl.var).Nodup) {sl : Slot ν} (hsl : sl ∈ sc) :
    (sc.map (bindingOf L s)).lookup (VarNames.name sl.var) = some (bindingOf L s sl).2 := by
  rw [lookup_map_bindingOf, find?_name_of_mem hnd hsl]; rfl

theorem lookup_scope_none {L : ν → Loc} {s : σ} {sc : Scope ν} {x : String}
    (hx : ∀ sl ∈ sc, VarNames.name sl.var ≠ x) : (sc.map (bindingOf L s)).lookup x = none := by
  rw [lookup_map_bindingOf, find?_name_none]
  · rfl
  · intro hm
    obtain ⟨sl, hsl, he⟩ := List.mem_map.1 hm
    exact hx sl hsl he

theorem lookup_args_ne {vars : List (String × Binding)} {b : Binding} {x : String} (hx : x ≠ "arguments") :
    (("arguments", b) :: vars).lookup x = vars.lookup x := by
  simp [List.lookup, beq_false_of_ne hx]

theorem updateVars_args_ne {vars : List (String × Binding)} {b b' : Binding} {x : String}
    (hx : x ≠ "arguments") :
    updateVars (("arguments", b) :: vars) x b' = ("arguments", b) :: updateVars vars x b' := by
  simp [updateVars, Ne.symm hx]

omit [VarNames ν] in
theorem lookup_pre_ne {Δ : Fn ν} {vars : List (String × Binding)} {x : String} (hx : x ≠ "arguments") :
    (Δ.pre ++ vars).lookup x = vars.lookup x := by
  unfold Fn.pre; split
  · rfl
  · exact lookup_args_ne hx

omit [VarNames ν] in
theorem updateVars_pre_ne {Δ : Fn ν} {vars : List (String × Binding)} {b' : Binding} {x : String}
    (hx : x ≠ "arguments") : updateVars (Δ.pre ++ vars) x b' = Δ.pre ++ updateVars vars x b' := by
  unfold Fn.pre; split
  · rfl
  · exact updateVars_args_ne hx

end scopes

/-! ## Chains -/

namespace Chain

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {L : ν → Loc} {s : σ} {st : State}

theorem lt {E : EnvLoc} {es : List EnvLoc} {scs : List (Scope ν)} (h : Chain Δ L s st (E :: es) scs) :
    E < st.envs.size := by
  cases h with
  | fn he => exact lt_of_env? he
  | blk he => exact lt_of_env? he

theorem fenv_le {E : EnvLoc} {es : List EnvLoc} {scs : List (Scope ν)} (h : Chain Δ L s st (E :: es) scs) :
    Δ.fenv ≤ E := by
  generalize hE : E :: es = Es at h
  induction h generalizing E es with
  | fn => cases hE; exact Nat.le_refl _
  | blk _ hlt _ ih => cases hE; have := ih rfl; lomega

/-- A chain is kept by a state that keeps its records. -/
theorem mono {st' : State} {E : EnvLoc} {es : List EnvLoc} {scs : List (Scope ν)}
    (h : Chain Δ L s st (E :: es) scs)
    (hk : ∀ e, Δ.fenv ≤ e → e ≤ E → st'.env? e = st.env? e) : Chain Δ L s st' (E :: es) scs := by
  generalize hE : E :: es = Es at h
  induction h generalizing E es with
  | fn he => cases hE; exact .fn ((hk _ (Nat.le_refl _) (Nat.le_refl _)).trans he)
  | @blk e e' es' sc scs he hlt hc ih =>
    cases hE
    exact .blk ((hk e (by have := hc.fenv_le; lomega) (Nat.le_refl _)).trans he) hlt
      (ih (fun e'' h1 h2 => hk e'' h1 (by lomega)) rfl)

/-- A chain for a shallow state whose variables have the same bindings. -/
theorem congr_bindings {s' : σ} {Es : List EnvLoc} {scs : List (Scope ν)} (h : Chain Δ L s st Es scs)
    (hv : ∀ sl ∈ scs.flatten, bindingOf L s' sl = bindingOf L s sl) : Chain Δ L s' st Es scs := by
  induction h with
  | fn he => exact .fn (by rw [List.map_congr_left (by simpa using hv)]; exact he)
  | @blk e e' es sc scs he hlt hc ih =>
    refine .blk (by rw [List.map_congr_left fun sl hsl => hv sl (by simp [hsl])]; exact he) hlt
      (ih fun sl hsl => hv sl (by simp only [List.flatten_cons, List.mem_append]; exact .inr hsl))

/-- A chain for other locations of the variables, with the same bindings. -/
theorem congr_bindings' {L' : ν → Loc} {Es : List EnvLoc} {scs : List (Scope ν)} (h : Chain Δ L s st Es scs)
    (hv : ∀ sl ∈ scs.flatten, bindingOf L' s sl = bindingOf L s sl) : Chain Δ L' s st Es scs := by
  induction h with
  | fn he => exact .fn (by rw [List.map_congr_left (by simpa using hv)]; exact he)
  | @blk e e' es sc scs he hlt hc ih =>
    refine .blk (by rw [List.map_congr_left fun sl hsl => hv sl (by simp [hsl])]; exact he) hlt
      (ih fun sl hsl => hv sl (by simp only [List.flatten_cons, List.mem_append]; exact .inr hsl))

/-- A chain for a shallow state that agrees on the chain's variables. -/
theorem congr {s' : σ} {Es : List EnvLoc} {scs : List (Scope ν)} (h : Chain Δ L s st Es scs)
    (hv : ∀ sl ∈ scs.flatten, Vars.val s' sl.var = Vars.val s sl.var) : Chain Δ L s' st Es scs :=
  h.congr_bindings fun sl hsl => by simp [bindingOf, hv sl hsl]

/-- A chain is kept by a state that keeps every record. -/
theorem extend {st' : State} {Es : List EnvLoc} {scs : List (Scope ν)} (h : Chain Δ L s st Es scs)
    (hx : ∀ e, e < st.envs.size → st'.env? e = st.env? e) : Chain Δ L s st' Es scs := by
  induction h with
  | fn he => exact .fn ((hx _ (lt_of_env? he)).trans he)
  | blk he hlt _ ih => exact .blk ((hx _ (lt_of_env? he)).trans he) hlt ih

/-- The chain below the innermost record. -/
theorem tail {E e : EnvLoc} {es : List EnvLoc} {sc : Scope ν} {scs : List (Scope ν)}
    (h : Chain Δ L s st (E :: e :: es) (sc :: scs)) : Chain Δ L s st (e :: es) scs := by
  cases h with
  | blk _ _ hc => exact hc

/-- A variable of the chain resolves to its slot's binding. -/
theorem lookupBinding_slot {E : EnvLoc} {es : List EnvLoc} {scs : List (Scope ν)}
    (h : Chain Δ L s st (E :: es) scs)
    (hnd : ("arguments" :: names scs).Nodup) {sl : Slot ν} (hsl : sl ∈ scs.flatten) :
    ∃ e r, lookupBinding st E (VarNames.name sl.var) = some (e, (bindingOf L s sl).2) ∧
      st.env? e = some r ∧ Δ.fenv ≤ e ∧ e ≤ E := by
  generalize hE : E :: es = Es at h
  induction h generalizing E es with
  | @fn sc he =>
    cases hE
    have hn := nodup_cons_scope (scs := []) hnd
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hsl
    refine ⟨_, _, lookupBinding_here he ?_, he, Nat.le_refl _, Nat.le_refl _⟩
    simp only [Fn.record]
    rw [lookup_pre_ne (hn.2.2.2 sl hsl), lookup_scope hn.2.1 hsl]
  | @blk e e' es' sc scs he hlt hc ih =>
    cases hE
    have hn := nodup_cons_scope hnd
    simp only [List.flatten_cons, List.mem_append] at hsl
    rcases hsl with hsl | hsl
    · exact ⟨_, _, lookupBinding_here he (lookup_scope hn.2.1 hsl), he, by have := hc.fenv_le; lomega,
        Nat.le_refl _⟩
    · obtain ⟨e₁, r₁, hl, hr, h1, h2⟩ := ih hn.1 hsl rfl
      have hnot : ∀ sl' ∈ sc, VarNames.name sl'.var ≠ VarNames.name sl.var := by
        intro sl' hsl' he'
        exact hn.2.2.1 sl' hsl' (he' ▸ List.mem_map_of_mem hsl)
      refine ⟨e₁, r₁, ?_, hr, h1, by lomega⟩
      rw [JS.Logic.lookupBinding_outer he (lookup_scope_none hnot) rfl rfl hlt, hl]

theorem lookupVar_slot {E : EnvLoc} {es : List EnvLoc} {scs : List (Scope ν)}
    (h : Chain Δ L s st (E :: es) scs)
    (hnd : ("arguments" :: names scs).Nodup) {sl : Slot ν} (hsl : sl ∈ scs.flatten) :
    lookupVar st E (VarNames.name sl.var) = (bindingOf L s sl).2.value := by
  obtain ⟨e, r, hl, -⟩ := h.lookupBinding_slot hnd hsl
  simp [lookupVar, hl]

/-- A name the chain does not bind resolves from the closure's environment. -/
theorem lookupBinding_outer {E : EnvLoc} {es : List EnvLoc} {scs : List (Scope ν)}
    (h : Chain Δ L s st (E :: es) scs)
    (hm : Δ.menv < Δ.fenv) {x : String} (hx : x ∉ names scs) (ha : x ≠ "arguments") :
    lookupBinding st E x = lookupBinding st Δ.menv x := by
  generalize hE : E :: es = Es at h
  induction h generalizing E es with
  | @fn sc he =>
    cases hE
    have hnot : ∀ sl ∈ sc, VarNames.name sl.var ≠ x := fun sl hsl e =>
      hx (by simp only [names, List.flatten_cons, List.flatten_nil, List.append_nil]; exact e ▸ List.mem_map_of_mem hsl)
    rw [JS.Logic.lookupBinding_outer he (by simp only [Fn.record]; rw [lookup_pre_ne ha, lookup_scope_none hnot]) rfl rfl hm]
  | @blk e e' es' sc scs he hlt hc ih =>
    cases hE
    have hnot : ∀ sl ∈ sc, VarNames.name sl.var ≠ x := fun sl hsl e =>
      hx (by simp only [names, List.flatten_cons, List.map_append, List.mem_append]; exact .inl (e ▸ List.mem_map_of_mem hsl))
    rw [JS.Logic.lookupBinding_outer he (lookup_scope_none hnot) rfl rfl hlt]
    exact ih (fun hm' => hx (by simp only [names, List.flatten_cons, List.map_append, List.mem_append]; exact .inr hm')) rfl

theorem not_mem_tail {sc : Scope ν} {scs : List (Scope ν)} (hnd : ("arguments" :: names (sc :: scs)).Nodup)
    {a b : Slot ν} (ha : a ∈ sc) (hb : b ∈ scs.flatten) : a.var ≠ b.var := by
  intro e
  exact (nodup_cons_scope hnd).2.2.1 a ha (e ▸ List.mem_map_of_mem hb)

/-- The record a variable of the chain is in, and the chain after writing that variable. -/
theorem write {E : EnvLoc} {es : List EnvLoc} {scs : List (Scope ν)} (h : Chain Δ L s st (E :: es) scs)
    (hnd : ("arguments" :: names scs).Nodup) {sl : Slot ν} (hsl : sl ∈ scs.flatten)
    (hinit : sl.init = true) {s' : σ} (hother : ∀ y, y ≠ sl.var → Vars.val s' y = Vars.val s y) :
    ∃ e r, st.env? e = some r ∧ Δ.fenv ≤ e ∧ e ≤ E ∧
      lookupBinding st E (VarNames.name sl.var) = some (e, (bindingOf L s sl).2) ∧
      Chain Δ L s' (writeBinding st e r (VarNames.name sl.var)
          ⟨some ((Vars.val s' sl.var).enc (L sl.var)), sl.mutable⟩) (E :: es) scs := by
  generalize hE : E :: es = Es at h
  induction h generalizing E es with
  | @fn sc he =>
    cases hE
    have hn := nodup_cons_scope (scs := []) hnd
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hsl
    refine ⟨_, _, he, Nat.le_refl _, Nat.le_refl _, lookupBinding_here he ?_, .fn ?_⟩
    · simp only [Fn.record]; rw [lookup_pre_ne (hn.2.2.2 sl hsl), lookup_scope hn.2.1 hsl]
    · rw [writeBinding_env?]
      simp only [lt_of_env? he, ↓reduceIte, Fn.record, Option.some.injEq]
      rw [updateVars_pre_ne (hn.2.2.2 sl hsl), updateVars_map_bindingOf hn.2.1 hsl hinit hother]
  | @blk e₀ e' es' sc scs he hlt hc ih =>
    cases hE
    have hn := nodup_cons_scope hnd
    simp only [List.flatten_cons, List.mem_append] at hsl
    rcases hsl with hsl | hsl
    · refine ⟨_, _, he, by have := hc.fenv_le; lomega, Nat.le_refl _,
        lookupBinding_here he (lookup_scope hn.2.1 hsl), .blk ?_ hlt ?_⟩
      · rw [writeBinding_env?]
        simp only [lt_of_env? he, ↓reduceIte, blockRec, Option.some.injEq]
        rw [updateVars_map_bindingOf hn.2.1 hsl hinit hother]
      · refine (hc.mono fun e h1 h2 => ?_).congr fun sl' hsl' => hother _ fun e => not_mem_tail hnd hsl hsl' e.symm
        rw [writeBinding_env?]; simp [show e₀ ≠ e by lomega]
    · obtain ⟨e₁, r₁, hr₁, h1, h2, hl₁, hc₁⟩ := ih hn.1 hsl rfl
      have hnot : ∀ sl' ∈ sc, VarNames.name sl'.var ≠ VarNames.name sl.var := by
        intro sl' hsl' he'
        exact hn.2.2.1 sl' hsl' (he' ▸ List.mem_map_of_mem hsl)
      refine ⟨e₁, r₁, hr₁, h1, by lomega, ?_, .blk ?_ hlt hc₁⟩
      · rw [JS.Logic.lookupBinding_outer he (lookup_scope_none hnot) rfl rfl hlt, hl₁]
      · rw [writeBinding_env?]
        simp only [show e₁ ≠ e₀ by lomega, ↓reduceIte, he, Option.some.injEq]
        rw [map_bindingOf_congr fun sl' hsl' => hother _ fun e => not_mem_tail hnd hsl' hsl e]

/-- SetMutableBinding of a mutable variable of the chain writes its record, which then holds the
new shallow value. -/
theorem setBinding {E : EnvLoc} {es : List EnvLoc} {scs : List (Scope ν)} (h : Chain Δ L s st (E :: es) scs)
    (hnd : ("arguments" :: names scs).Nodup) {sl : Slot ν} (hsl : sl ∈ scs.flatten)
    (hinit : sl.init = true) (hmut : sl.mutable = true) {s' : σ}
    (hother : ∀ y, y ≠ sl.var → Vars.val s' y = Vars.val s y) :
    ∃ e r, st.env? e = some r ∧ Δ.fenv ≤ e ∧ e ≤ E ∧
      run (JS.setBinding E (VarNames.name sl.var) ((Vars.val s' sl.var).enc (L sl.var))) st =
        (.ok ⟨⟩, writeBinding st e r (VarNames.name sl.var)
          ⟨some ((Vars.val s' sl.var).enc (L sl.var)), sl.mutable⟩) ∧
      Chain Δ L s' (writeBinding st e r (VarNames.name sl.var)
          ⟨some ((Vars.val s' sl.var).enc (L sl.var)), sl.mutable⟩) (E :: es) scs := by
  obtain ⟨e, r, hr, h1, h2, hl, hc⟩ := h.write hnd hsl hinit hother
  have hrun := run_setBinding (v := (Vars.val s' sl.var).enc (L sl.var)) hl hr
    (by simp [bindingOf, hinit]) (by simpa [bindingOf] using hmut)
  exact ⟨e, r, hr, h1, h2, by simpa [bindingOf] using hrun, hc⟩

end Chain

/-! ## The representation relation -/

section live

variable {ν : Type}

theorem Live.tail {sc : Scope ν} {scs : List (Scope ν)} {x : ν} (h : Live scs x) : Live (sc :: scs) x := by
  obtain ⟨sl, hsl, hx, hi⟩ := h
  exact ⟨sl, by simp only [List.flatten_cons, List.mem_append]; exact .inr hsl, hx, hi⟩

end live

/-! ## Objects -/

section holds

theorem SVal.enc_obj {v : SVal} (h : v.isObj = true) (l : Loc) : v.enc l = .object l := by
  cases v <;> simp_all [SVal.isObj, SVal.enc]

theorem SVal.Holds.kept {st st' : State} {l : Loc} {v : SVal} (h : v.Holds st l) (hk : Kept st st') :
    v.Holds st' l := by
  cases v with
  | arr vs => exact DenseArray.kept hk h
  | record fs =>
    show st'.obj? l = _
    rw [hk.intrinsics, hk.obj l (lt_of_obj? h)]; exact h
  | records rs =>
    obtain ⟨refs, hd, hn, hf⟩ := h
    refine ⟨refs, DenseArray.kept hk hd, hn, fun p hp => ?_⟩
    have hr := hf p hp
    rw [hk.intrinsics, hk.obj p.1 (lt_of_obj? hr)]; exact hr
  | fn => obtain ⟨o, c, ho, hc⟩ := h; exact ⟨o, c, (hk.obj l (lt_of_obj? ho)).trans ho, hc⟩
  | _ => trivial

/-- Writing the object at `m` keeps an object at another location, unless it is an array of
records and `m` holds a record. -/
theorem SVal.Holds.setObj {st : State} {l m : Loc} {o : Obj} {v : SVal} (h : v.Holds st l) (hl : l ≠ m)
    (hr : ∀ rs, v = .records rs → ∀ fs, st.obj? m ≠ some (recordObject st.intrinsics.objectPrototype fs)) :
    v.Holds { st with objs := st.objs.set! m o } l := by
  cases v with
  | arr vs => simpa [SVal.Holds, DenseArray, Ne.symm hl] using h
  | record fs => simpa [SVal.Holds, Ne.symm hl] using h
  | records rs =>
    obtain ⟨refs, hd, hn, hf⟩ := h
    refine ⟨refs, by simpa [DenseArray, Ne.symm hl] using hd, hn, fun p hp => ?_⟩
    have hr' := hf p hp
    have hne : m ≠ p.1 := by intro e; rw [← e] at hr'; exact hr rs rfl p.2 hr'
    simpa [hne] using hr'
  | fn => obtain ⟨o, c, ho, hc⟩ := h; exact ⟨o, c, by simpa [Ne.symm hl] using ho, hc⟩
  | _ => trivial

theorem SVal.Holds.of_objs {st st' : State} {l : Loc} {v : SVal} (h : v.Holds st l)
    (ho : st'.objs = st.objs) (hi : st'.intrinsics = st.intrinsics) : v.Holds st' l := by
  have hobj : ∀ m, st'.obj? m = st.obj? m := fun m => by simp [State.obj?, ho]
  cases v with
  | arr vs => simp only [SVal.Holds, DenseArray, hobj, hi]; exact h
  | record fs => simp only [SVal.Holds, hobj, hi]; exact h
  | records rs => simp only [SVal.Holds, DenseArray, hobj, hi]; exact h
  | fn => simp only [SVal.Holds, hobj]; exact h
  | _ => trivial

theorem SVal.Holds.lt {st : State} {l : Loc} {v : SVal} (h : v.Holds st l) (hv : v.isObj = true) :
    l < st.objs.size := by
  cases v with
  | arr vs => exact lt_of_obj? h
  | record fs => exact lt_of_obj? h
  | records rs => obtain ⟨_, hd, _, _⟩ := h; exact lt_of_obj? hd
  | fn => obtain ⟨_, _, ho, _⟩ := h; exact lt_of_obj? ho
  | _ => simp [SVal.isObj] at hv

/-- A dense array is not a record. -/
theorem DenseArray.not_record {st : State} {m : Loc} {vs : List Value} (hm : DenseArray st m vs) :
    ∀ fs, st.obj? m ≠ some (recordObject st.intrinsics.objectPrototype fs) := by
  intro fs he
  rw [hm] at he
  cases he

end holds

namespace RepL

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {L : ν → Loc} {s : σ} {st : State}

/-- The value of an initialized variable. -/
theorem read {E : EnvLoc} {es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L (E :: es) scs s st)
    {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true) :
    lookupVar st E (VarNames.name sl.var) = some ((Vars.val s sl.var).enc (L sl.var)) := by
  rw [h.chain.lookupVar_slot h.nodup hsl]; simp [bindingOf, hinit]

theorem menv_lt_fenv {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) :
    Δ.menv < Δ.fenv := Nat.lt_of_lt_of_le h.menv h.fresh

/-- The contents of a live object variable. -/
theorem holds {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {x : ν}
    (hx : Live scs x) {v : SVal} (hv : Vars.val s x = v) (ho : v.isObj = true) : v.Holds st (L x) := by
  subst hv; exact (h.objs x hx ho).1

/-- A later world that keeps every cell. -/
theorem extend {Es : List EnvLoc} {scs : List (Scope ν)} {st' : State} (h : RepL Δ L Es scs s st)
    (hw : World st') (hx : Extends st st') : RepL Δ L Es scs s st' where
  realmWorld := h.realmWorld
  world := hw
  realm := h.realm.trans hx
  keeps := h.keeps.trans (KeepsBut.of_extends hx)
  realm_s₀ := h.realm_s₀
  fresh := h.fresh
  menv := h.menv
  chain := h.chain.extend hx.env
  nodup := h.nodup
  oks := h.oks
  objs := fun x hx' ho => by
    obtain ⟨hd, h1, h3⟩ := h.objs x hx' ho
    exact ⟨hd.kept hx.kept, h1, h3⟩
  distinct := h.distinct
  pins := h.pins
  temps := fun p hp => by
    obtain ⟨h1, h3⟩ := h.temps p hp
    exact ⟨(hx.obj _ (lt_of_obj? h1)).trans h1, h3⟩

/-- The same state for a shallow state that agrees on the variables of the scopes. -/
theorem congr {Es : List EnvLoc} {scs : List (Scope ν)} {s' : σ} (h : RepL Δ L Es scs s st)
    (hv : ∀ sl ∈ scs.flatten, Vars.val s' sl.var = Vars.val s sl.var) : RepL Δ L Es scs s' st := by
  have hl : ∀ x, Live scs x → Vars.val s' x = Vars.val s x := by
    rintro x ⟨sl, hsl, rfl, -⟩; exact hv sl hsl
  exact ⟨h.realmWorld, h.world, h.realm, h.keeps, h.realm_s₀, h.fresh, h.menv, h.chain.congr hv, h.nodup,
    fun x hx => (hl x hx) ▸ h.oks x hx,
    fun x hx ho => by rw [hl x hx] at ho ⊢; exact h.objs x hx ho,
    fun x y hx hy ho1 ho2 => by rw [hl x hx] at ho1; rw [hl y hy] at ho2; exact h.distinct x y hx hy ho1 ho2,
    h.pins, fun p hp => by
      obtain ⟨h1, h3⟩ := h.temps p hp
      exact ⟨h1, fun x hx ho => by rw [hl x hx] at ho; exact h3 x hx ho⟩⟩

/-- Writing a scalar variable. -/
theorem assign {E : EnvLoc} {es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L (E :: es) scs s st)
    {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true) (hmut : sl.mutable = true)
    {s' : σ} (hother : ∀ y, y ≠ sl.var → Vars.val s' y = Vars.val s y)
    (hscalar' : (Vars.val s' sl.var).isObj = false)
    (hok : (Vars.val s' sl.var).Ok) :
    ∃ st', run (JS.setBinding E (VarNames.name sl.var) ((Vars.val s' sl.var).enc (L sl.var))) st = (.ok ⟨⟩, st') ∧
      RepL Δ L (E :: es) scs s' st' ∧ st'.objs = st.objs := by
  obtain ⟨e, r, hr, h1, h2, hrun, hc⟩ := h.chain.setBinding h.nodup hsl hinit hmut hother
  refine ⟨_, hrun, ?_, rfl⟩
  have hv : ∀ v, (some ((Vars.val s' sl.var).enc (L sl.var)) : Option Value) = some v → v.Valid st := by
    intro v hv; cases hv
    cases hs : Vars.val s' sl.var <;> simp_all [SVal.isObj, SVal.enc, Value.Valid]
  have hfresh : Δ.realm.envs.size ≤ e := by
    have := h.realm_s₀.envs_size; have := h.fresh; lomega
  obtain ⟨hw, hx⟩ := World.write (x := VarNames.name sl.var)
    (b := ⟨some ((Vars.val s' sl.var).enc (L sl.var)), sl.mutable⟩) h.realmWorld h.realm h.world.cells hfresh hr hv
  have hval : ∀ x, x ≠ sl.var → Vars.val s' x = Vars.val s x := hother
  have hne : ∀ x, (Vars.val s' x).isObj = true → x ≠ sl.var := fun x hx e => by
    subst e; rw [hscalar'] at hx; cases hx
  refine ⟨h.realmWorld, hw, hx, ?_, h.realm_s₀, h.fresh, h.menv, hc, h.nodup, ?_, ?_, ?_, h.pins, ?_⟩
  · refine ⟨by simpa using h.keeps.objs_size, by simpa using h.keeps.envs_size, fun l hl ho => ?_,
      fun e' he' => ?_, h.keeps.intrinsics, h.keeps.globalEnv⟩
    · simpa using h.keeps.obj l hl ho
    · rw [writeBinding_env?]; simp only [show e ≠ e' by have := h.fresh; lomega, ↓reduceIte]
      exact h.keeps.env e' he'
  · intro x hx
    by_cases hxe : x = sl.var
    · subst hxe; exact hok
    · rw [hval x hxe]; exact h.oks x hx
  · intro x hx ho
    have hxe := hne x ho
    rw [hval x hxe] at ho ⊢
    obtain ⟨hd, h3, h4, h5⟩ := h.objs x hx ho
    exact ⟨hd.of_objs rfl rfl, h3, h4, h5⟩
  · intro x y hx hy ho1 ho2 hxy
    have hxe := hne x ho1
    have hye := hne y ho2
    rw [hval x hxe] at ho1; rw [hval y hye] at ho2
    exact h.distinct x y hx hy ho1 ho2 hxy
  · intro p hp
    obtain ⟨h1, h3⟩ := h.temps p hp
    exact ⟨by simpa using h1, fun x hx ho => by
      have hxe := hne x ho; rw [hval x hxe] at ho; exact h3 x hx ho⟩

/-- Writing the object of an object variable: the object at its location becomes `o`, which
holds the variable's new contents. Arrays of records stay intact unless `x` holds a record. -/
theorem writeObj {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {x : ν}
    (hx : Live scs x) (hwr : x ∈ Δ.writable) (hobj : (Vars.val s x).isObj = true) {o : Obj}
    (ho : ObjWF st (L x) o) {s' : σ} (hobj' : (Vars.val s' x).isObj = true)
    (hholds : (Vars.val s' x).Holds { st with objs := st.objs.set! (L x) o } (L x))
    (hok : (Vars.val s' x).Ok)
    (hother : ∀ y, y ≠ x → Vars.val s' y = Vars.val s y)
    (hrecs : ∀ y, Live scs y → ∀ rs, Vars.val s y = .records rs →
      ∀ fs, st.obj? (L x) ≠ some (recordObject st.intrinsics.objectPrototype fs)) :
    RepL Δ L Es scs s' { st with objs := st.objs.set! (L x) o } := by
  obtain ⟨hd, hrealm, hown, horig⟩ := h.objs x hx hobj
  obtain ⟨hw, hxr⟩ := World.setObj h.realmWorld h.realm h.world.cells hrealm ho
  have hlt := hd.lt hobj
  have hbind : ∀ sl ∈ scs.flatten, bindingOf L s' sl = bindingOf L s sl := by
    intro sl hsl
    by_cases hv : sl.var = x
    · simp [bindingOf, hv, SVal.enc_obj hobj, SVal.enc_obj hobj']
    · simp [bindingOf, hother _ hv]
  have hkind : ∀ y, (Vars.val s' y).isObj = (Vars.val s y).isObj := by
    intro y; by_cases hy : y = x
    · subst hy; rw [hobj, hobj']
    · rw [hother y hy]
  refine ⟨h.realmWorld, hw, hxr, ?_, h.realm_s₀, h.fresh, h.menv,
    (h.chain.congr_bindings hbind).extend fun _ _ => rfl, h.nodup, ?_, ?_, ?_, h.pins, ?_⟩
  · refine ⟨by simpa using h.keeps.objs_size, by simpa using h.keeps.envs_size,
      fun l hl ho' => ?_, fun e he => h.keeps.env e he, h.keeps.intrinsics, h.keeps.globalEnv⟩
    have hne : L x ≠ l := by
      rintro rfl
      rcases hown hwr with h' | h'
      · lomega
      · exact ho' h'
    simp only [obj?_setObj, hne, ↓reduceIte]
    exact h.keeps.obj l hl ho'
  · intro y hy
    by_cases hye : y = x
    · subst hye; exact hok
    · rw [hother y hye]; exact h.oks y hy
  · intro y hy hoy
    by_cases hye : y = x
    · subst hye
      exact ⟨hholds, hrealm, hown, horig⟩
    · rw [hother y hye] at hoy ⊢
      obtain ⟨hdy, h3, h4, h5⟩ := h.objs y hy hoy
      have hne : L y ≠ L x := h.distinct y x hy hx hoy hobj hye (.inr hwr)
      exact ⟨hdy.setObj hne (hrecs y hy), h3, h4, h5⟩
  · intro y z hy hz hoy hoz hne
    rw [hkind] at hoy hoz
    exact h.distinct y z hy hz hoy hoz hne
  · intro p hp
    obtain ⟨h1, h3⟩ := h.temps p hp
    have hne : L x ≠ p.1 := h3 x hx hobj
    exact ⟨by simpa [hne] using h1, fun y hy hoy => by rw [hkind] at hoy; exact h3 y hy hoy⟩

/-- The state after writing the contents of an array variable. -/
def arrayWrite (st : State) (l : Loc) (vs : List Value) : State :=
  { st with objs := st.objs.set! l (denseArray st.intrinsics.arrayPrototype vs) }

/-- Writing the contents of an array variable. -/
theorem writeArr {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {x : ν}
    (hx : Live scs x) (hwr : x ∈ Δ.writable) {vs : List Value} (ha : Vars.val s x = .arr vs) {vs' : List Value}
    (hsize : vs'.length ≤ 2^32 - 1) (hvalid : ∀ v ∈ vs', v.Valid st) {s' : σ} (hx' : Vars.val s' x = .arr vs')
    (hother : ∀ y, y ≠ x → Vars.val s' y = Vars.val s y) :
    RepL Δ L Es scs s' (arrayWrite st (L x) vs') := by
  have hobj : (Vars.val s x).isObj = true := by rw [ha]; rfl
  have hd : DenseArray st (L x) vs := by have := h.holds hx ha (by rfl); exact this
  refine h.writeObj hx hwr hobj (ObjWF.denseArray (hd.proto_lt h.world) hsize hvalid)
    (by rw [hx']; rfl) ?_ (by rw [hx']; trivial) hother ?_
  · rw [hx']; simp [SVal.Holds, DenseArray, hd.lt]
  · intro _ _ _ _
    exact DenseArray.not_record hd

/-- Leaving a block: the representation of the enclosing scopes. -/
theorem tail {E e : EnvLoc} {es : List EnvLoc} {sc : Scope ν} {scs : List (Scope ν)}
    (h : RepL Δ L (E :: e :: es) (sc :: scs) s st) : RepL Δ L (e :: es) scs s st :=
  ⟨h.realmWorld, h.world, h.realm, h.keeps, h.realm_s₀, h.fresh, h.menv, h.chain.tail,
    (nodup_cons_scope h.nodup).1,
    fun x hx => h.oks x hx.tail, fun x hx => h.objs x hx.tail,
    fun x y hx hy => h.distinct x y hx.tail hy.tail, h.pins,
    fun p hp => by
      obtain ⟨h1, h3⟩ := h.temps p hp
      exact ⟨h1, fun x hx => h3 x hx.tail⟩⟩

end RepL

/-! ## Declarations, blocks and iterations -/

section decl

variable {σ ν : Type} [VarNames ν] [Vars σ ν] [DecidableEq ν]

theorem initSlot_names (sc : Scope ν) (x : ν) :
    (sc.initSlot x).map (fun sl => VarNames.name sl.var) = sc.map fun sl => VarNames.name sl.var := by
  simp only [Scope.initSlot, List.map_map]
  exact List.map_congr_left fun sl _ => by by_cases h : sl.var = x <;> simp [h]

theorem names_initSlot (sc : Scope ν) (scs : List (Scope ν)) (x : ν) :
    names (sc.initSlot x :: scs) = names (sc :: scs) := by
  simp only [names, List.flatten_cons, List.map_append]
  rw [initSlot_names]

omit [VarNames ν] in
theorem mem_initSlot {sc : Scope ν} {x : ν} {sl : Slot ν} (h : sl ∈ sc.initSlot x) :
    (sl.var = x ∧ sl.init = true) ∨ (sl.var ≠ x ∧ sl ∈ sc) := by
  simp only [Scope.initSlot, List.mem_map] at h
  obtain ⟨sl', hm, rfl⟩ := h
  by_cases hx : sl'.var = x
  · simp [hx]
  · simp [hx, hm]

theorem updateVars_initSlot {L : ν → Loc} {s s' : σ} {sc : Scope ν}
    (hnd : (sc.map fun sl => VarNames.name sl.var).Nodup) {sl : Slot ν} (hsl : sl ∈ sc)
    (hother : ∀ y, y ≠ sl.var → Vars.val s' y = Vars.val s y) :
    updateVars (sc.map (bindingOf L s)) (VarNames.name sl.var)
        ⟨some ((Vars.val s' sl.var).enc (L sl.var)), sl.mutable⟩ = (sc.initSlot sl.var).map (bindingOf L s') := by
  simp only [updateVars, Scope.initSlot, List.map_map]
  refine List.map_congr_left fun sl' hsl' => ?_
  simp only [Function.comp, bindingOf]
  by_cases hn : VarNames.name sl'.var = VarNames.name sl.var
  · have := slot_eq_of_name hnd hsl' hsl hn
    subst this
    simp
  · have hv : sl'.var ≠ sl.var := fun e => hn (e ▸ rfl)
    simp [hn, hv, hother _ hv]

/-- Initializing a variable of the innermost scope. -/
theorem Chain.declare {Δ : Fn ν} {L : ν → Loc} {s : σ} {st : State} {E : EnvLoc} {es : List EnvLoc}
    {sc : Scope ν} {scs : List (Scope ν)} (h : Chain Δ L s st (E :: es) (sc :: scs))
    (hnd : ("arguments" :: names (sc :: scs)).Nodup) {sl : Slot ν} (hsl : sl ∈ sc) (hun : sl.init = false)
    {s' : σ} (hother : ∀ y, y ≠ sl.var → Vars.val s' y = Vars.val s y) :
    ∃ r, st.env? E = some r ∧ r.vars.lookup (VarNames.name sl.var) = some ⟨none, sl.mutable⟩ ∧ Δ.fenv ≤ E ∧
      Chain Δ L s' (writeBinding st E r (VarNames.name sl.var)
        ⟨some ((Vars.val s' sl.var).enc (L sl.var)), sl.mutable⟩) (E :: es) (sc.initSlot sl.var :: scs) := by
  have hn := nodup_cons_scope hnd
  have hb : (sc.map (bindingOf L s)).lookup (VarNames.name sl.var) = some ⟨none, sl.mutable⟩ := by
    rw [lookup_scope hn.2.1 hsl]; simp [bindingOf, hun]
  have htail : ∀ sl' ∈ scs.flatten, Vars.val s' sl'.var = Vars.val s sl'.var :=
    fun sl' hsl' => hother _ fun e => Chain.not_mem_tail hnd hsl hsl' e.symm
  cases h with
  | fn he =>
    refine ⟨_, he, ?_, Nat.le_refl _, .fn ?_⟩
    · simp only [Fn.record]; rw [lookup_pre_ne (hn.2.2.2 sl hsl), hb]
    · rw [writeBinding_env?]
      simp only [lt_of_env? he, ↓reduceIte, Fn.record, Option.some.injEq]
      rw [updateVars_pre_ne (hn.2.2.2 sl hsl), updateVars_initSlot hn.2.1 hsl hother]
  | blk he hlt hc =>
    refine ⟨_, he, hb, by have := hc.fenv_le; lomega, .blk ?_ hlt ?_⟩
    · rw [writeBinding_env?]
      simp only [lt_of_env? he, ↓reduceIte, blockRec, Option.some.injEq]
      rw [updateVars_initSlot hn.2.1 hsl hother]
    · refine (hc.mono fun e h1 h2 => ?_).congr htail
      rw [writeBinding_env?]; simp [show E ≠ e by lomega]

omit [VarNames ν] in
/-- A live variable after a declaration is the declared one or was live before. -/
theorem Live.of_initSlot {sc : Scope ν} {scs : List (Scope ν)} {x y : ν} (h : Live (sc.initSlot x :: scs) y) :
    y = x ∨ Live (sc :: scs) y := by
  obtain ⟨sl, hsl, rfl, hi⟩ := h
  simp only [List.flatten_cons, List.mem_append] at hsl
  rcases hsl with hsl | hsl
  · rcases mem_initSlot hsl with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact .inl h1
    · exact .inr ⟨sl, by simp [h2], rfl, hi⟩
  · exact .inr ⟨sl, by simp [hsl], rfl, hi⟩

namespace RepL

variable {Δ : Fn ν} {L : ν → Loc} {s : σ} {st : State}

/-- Initializing a variable of the innermost scope, with `L'` its location. -/
theorem declareAt {E : EnvLoc} {es : List EnvLoc} {sc : Scope ν} {scs : List (Scope ν)}
    (h : RepL Δ L (E :: es) (sc :: scs) s st) {sl : Slot ν} (hsl : sl ∈ sc) (hun : sl.init = false)
    {s' : σ} (hother : ∀ y, y ≠ sl.var → Vars.val s' y = Vars.val s y) {L' : ν → Loc}
    (hL' : ∀ y, y ≠ sl.var → L' y = L y)
    (hvalid : ((Vars.val s' sl.var).enc (L' sl.var)).Valid st)
    (hok : (Vars.val s' sl.var).Ok)
    (hobj : (Vars.val s' sl.var).isObj = true →
      (Vars.val s' sl.var).Holds st (L' sl.var) ∧ Δ.realm.objs.size ≤ L' sl.var ∧
        (sl.var ∈ Δ.writable → Δ.s₀.objs.size ≤ L' sl.var ∨ L' sl.var ∈ Δ.owned) ∧
        (Δ.s₀.objs.size ≤ L' sl.var ∨ L' sl.var ∈ Δ.pins.map Prod.snd) ∧
        (∀ y, Live (sc :: scs) y → (Vars.val s y).isObj = true → (sl.var ∈ Δ.writable ∨ y ∈ Δ.writable) →
          L y ≠ L' sl.var) ∧
        (∀ p ∈ Δ.temps, L' sl.var ≠ p.1))
    (hpin : sl.var ∉ Δ.pins.map Prod.fst ∨ L' sl.var = L sl.var) :
    ∃ r, st.env? E = some r ∧ r.vars.lookup (VarNames.name sl.var) = some ⟨none, sl.mutable⟩ ∧
      RepL Δ L' (E :: es) (sc.initSlot sl.var :: scs) s'
        (writeBinding st E r (VarNames.name sl.var) ⟨some ((Vars.val s' sl.var).enc (L' sl.var)), sl.mutable⟩) := by
  have hlive : ∀ y, Live (sc.initSlot sl.var :: scs) y → y ≠ sl.var → Live (sc :: scs) y := fun y hy hne =>
    (Live.of_initSlot hy).resolve_left hne
  have hc0 : Chain Δ L' s st (E :: es) (sc :: scs) := by
    refine h.chain.congr_bindings' (L' := L') fun sl' hsl' => ?_
    by_cases hv : sl'.var = sl.var
    · have hsl'' : sl' = sl := by
        have hn := nodup_cons_scope h.nodup
        simp only [List.flatten_cons, List.mem_append] at hsl'
        rcases hsl' with hsl' | hsl'
        · exact slot_eq_of_name hn.2.1 hsl' hsl (by rw [hv])
        · exact absurd hv (Chain.not_mem_tail h.nodup hsl hsl').symm
      subst hsl''; simp [bindingOf, hun]
    · simp [bindingOf, hL' _ hv]
  obtain ⟨r, hrE, hlk, hle, hc⟩ := hc0.declare h.nodup hsl hun hother
  refine ⟨r, hrE, hlk, ?_⟩
  have hv : ∀ v, (some ((Vars.val s' sl.var).enc (L' sl.var)) : Option Value) = some v → v.Valid st := by
    intro v hv; cases hv; exact hvalid
  have hfresh : Δ.realm.envs.size ≤ E := by
    have := h.realm_s₀.envs_size; have := h.fresh; lomega
  obtain ⟨hw, hx⟩ := World.write (x := VarNames.name sl.var)
    (b := ⟨some ((Vars.val s' sl.var).enc (L' sl.var)), sl.mutable⟩) h.realmWorld h.realm h.world.cells hfresh hrE hv
  have hold : ∀ y, Live (sc.initSlot sl.var :: scs) y → y ≠ sl.var →
      Vars.val s' y = Vars.val s y ∧ L' y = L y ∧ Live (sc :: scs) y :=
    fun y hy hne => ⟨hother y hne, hL' y hne, hlive y hy hne⟩
  refine ⟨h.realmWorld, hw, hx, ?_, h.realm_s₀, h.fresh, h.menv, hc, by rw [names_initSlot]; exact h.nodup,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simpa using h.keeps.objs_size, by simpa using h.keeps.envs_size, fun l hl ho => ?_,
      fun e' he' => ?_, h.keeps.intrinsics, h.keeps.globalEnv⟩
    · simpa using h.keeps.obj l hl ho
    · rw [writeBinding_env?]; simp only [show E ≠ e' by have := h.fresh; lomega, ↓reduceIte]
      exact h.keeps.env e' he'
  · intro y hy
    by_cases hye : y = sl.var
    · subst hye; exact hok
    · obtain ⟨h1, -, h3⟩ := hold y hy hye; rw [h1]; exact h.oks y h3
  · intro y hy ho
    by_cases hye : y = sl.var
    · subst hye
      obtain ⟨hd, hrl, hwl, horig, -, -⟩ := hobj ho
      exact ⟨hd.of_objs rfl rfl, hrl, hwl, horig⟩
    · obtain ⟨h1, h2, h3⟩ := hold y hy hye
      rw [h1] at ho ⊢; rw [h2]
      obtain ⟨hd, h4, h5, h6⟩ := h.objs y h3 ho
      exact ⟨hd.of_objs rfl rfl, h4, h5, h6⟩
  · intro y z hy hz hoy hoz hne
    by_cases hye : y = sl.var
    · subst hye
      have hze : z ≠ sl.var := fun e => hne e.symm
      obtain ⟨h1, h2, h3⟩ := hold z hz hze
      rw [h1] at hoz; rw [h2]
      exact fun hw e => (hobj hoy).2.2.2.2.1 z h3 hoz hw e.symm
    · by_cases hze : z = sl.var
      · subst hze
        obtain ⟨h1, h2, h3⟩ := hold y hy hye
        rw [h1] at hoy; rw [h2]
        exact fun hw => (hobj hoz).2.2.2.2.1 y h3 hoy hw.symm
      · obtain ⟨h1, h2, h3⟩ := hold y hy hye
        obtain ⟨h1', h2', h3'⟩ := hold z hz hze
        rw [h1] at hoy; rw [h1'] at hoz; rw [h2, h2']
        exact h.distinct y z h3 h3' hoy hoz hne
  · intro p hp
    by_cases hpx : p.1 = sl.var
    · rcases hpin with hpin | hpin
      · exact absurd (hpx ▸ List.mem_map.2 ⟨p, hp, rfl⟩) hpin
      · rw [hpx, hpin, ← hpx]; exact h.pins p hp
    · rw [hL' p.1 hpx]; exact h.pins p hp
  · intro p hp
    obtain ⟨h1, h3⟩ := h.temps p hp
    refine ⟨by simpa using h1, fun y hy ho => ?_⟩
    by_cases hye : y = sl.var
    · subst hye; exact (hobj ho).2.2.2.2.2 p hp
    · obtain ⟨h4, h5, h6⟩ := hold y hy hye
      rw [h4] at ho; rw [h5]; exact h3 y h6 ho

/-- Initializing a scalar variable of the innermost scope. -/
theorem declare {E : EnvLoc} {es : List EnvLoc} {sc : Scope ν} {scs : List (Scope ν)}
    (h : RepL Δ L (E :: es) (sc :: scs) s st) {sl : Slot ν} (hsl : sl ∈ sc) (hun : sl.init = false)
    {s' : σ} (hother : ∀ y, y ≠ sl.var → Vars.val s' y = Vars.val s y)
    (hscalar' : (Vars.val s' sl.var).isObj = false)
    (hok : (Vars.val s' sl.var).Ok) :
    ∃ r, st.env? E = some r ∧ r.vars.lookup (VarNames.name sl.var) = some ⟨none, sl.mutable⟩ ∧
      RepL Δ L (E :: es) (sc.initSlot sl.var :: scs) s'
        (writeBinding st E r (VarNames.name sl.var) ⟨some ((Vars.val s' sl.var).enc (L sl.var)), sl.mutable⟩) :=
  h.declareAt hsl hun hother (fun _ _ => rfl)
    (by cases hs : Vars.val s' sl.var <;> simp_all [SVal.isObj, SVal.enc, Value.Valid]) hok
    (fun ho => by rw [hscalar'] at ho; cases ho) (.inr rfl)

omit [DecidableEq ν] in
/-- Entering a block whose declarations are the uninitialized slots of `sc`. -/
theorem push {E : EnvLoc} {es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L (E :: es) scs s st)
    (sc : Scope ν) (hun : ∀ sl ∈ sc, sl.init = false) (hnd : ("arguments" :: names (sc :: scs)).Nodup) :
    RepL Δ L (st.envs.size :: E :: es) (sc :: scs) s
      { st with envs := st.envs.push (blockRec (sc.map (bindingOf L s)) E) } := by
  have hE := h.chain.lt
  have hwf : EnvWF st st.envs.size (blockRec (sc.map (bindingOf L s)) E) := by
    refine ⟨fun o ho => by cases ho; exact hE, fun xb hxb v hv => ?_, fun b hb => by cases hb⟩
    obtain ⟨sl, hsl, rfl⟩ := List.mem_map.1 hxb
    simp [bindingOf, hun sl hsl] at hv
  have hlive : ∀ y, Live (sc :: scs) y → Live scs y := by
    rintro y ⟨sl, hsl, rfl, hi⟩
    simp only [List.flatten_cons, List.mem_append] at hsl
    rcases hsl with hsl | hsl
    · rw [hun sl hsl] at hi; cases hi
    · exact ⟨sl, hsl, rfl, hi⟩
  have hx := Extends.pushEnv (s := st) (blockRec (sc.map (bindingOf L s)) E)
  refine ⟨h.realmWorld, h.world.pushEnv hwf, h.realm.trans hx, h.keeps.trans (KeepsBut.of_extends hx),
    h.realm_s₀, h.fresh, h.menv, .blk (by simp) hE (h.chain.extend hx.env), hnd,
    fun y hy => h.oks y (hlive y hy), fun y hy ho => ?_,
    fun y z hy hz => h.distinct y z (hlive y hy) (hlive z hz), h.pins, fun p hp => ?_⟩
  · obtain ⟨hd, h3, h4, h5⟩ := h.objs y (hlive y hy) ho
    exact ⟨hd.of_objs rfl rfl, h3, h4, h5⟩
  · obtain ⟨h1, h3⟩ := h.temps p hp
    exact ⟨by simpa [State.obj?] using h1, fun x hx => h3 x (hlive x hx)⟩

end RepL

end decl

end JS.Shallow
