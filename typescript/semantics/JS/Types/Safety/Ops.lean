import JS.Types.Safety.Library

/-!
# Operations

Outcomes of the interpreter's primitive operations in typed states: throwing a native error,
and reading a binding.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_get run_set run_throw lookupBinding)
open _root_.JS.JSString (ofString)

/-- The prototype of the native errors of a kind. -/
def errorProto (i : Intrinsics) : ErrorKind → Loc
  | .type => i.typeErrorPrototype
  | .range => i.rangeErrorPrototype
  | .reference => i.referenceErrorPrototype
  | .syntax => i.syntaxErrorPrototype

/-- The error object `throwError` allocates. -/
def errorObj (i : Intrinsics) (kind : ErrorKind) : Obj :=
  { kind := .error, proto := some (errorProto i kind), unmodelled := [ofString "message", ofString "stack"] }

theorem run_throwError {α : Type} (kind : ErrorKind) (msg : String) (s : State) :
    run (throwError kind msg : M α) s =
      (.error (.throw (.object s.objs.size)), { s with objs := s.objs.push (errorObj s.intrinsics kind) }) := by
  cases kind <;> simp [throwError, newError, errorPrototype, allocObj, JS.intrinsics, run_bind,
    run_get, run_set, run_throw, errorProto, errorObj]

theorem errorProto_lt {W : StoreTy} {s : State} (hl : LibraryOK W s) (kind : ErrorKind) :
    errorProto s.intrinsics kind < s.objs.size := by
  have h := hl.2.2.2.2.2.2.2.2.2.2
  cases kind <;> simp_all [errorProto]

theorem cells_pushError {W : StoreTy} {s : State} (hs : StoreOK W s) (hl : LibraryOK W s)
    (kind : ErrorKind) : Logic.CellsWF { s with objs := s.objs.push (errorObj s.intrinsics kind) } :=
  hs.cells.pushObj ⟨fun p hp => by cases hp; exact errorProto_lt hl kind,
    fun _ h => by simp [errorObj] at h, trivial⟩

/-- Throwing a native error is a typed step. -/
theorem Out.throwError {α : Type} {W : StoreTy} {s : State} {env : EnvLoc} {sm : Summary}
    {inits : List String} {R : StoreTy → α → State → Prop} (hs : StoreOK W s) (hl : LibraryOK W s)
    (kind : ErrorKind) (msg : String) : Out W s env sm inits R (run (JS.throwError kind msg : M α) s) := by
  rw [run_throwError]
  exact ⟨W, (Grows.push s _).step hs (cells_pushError hs hl kind) env sm inits⟩

/-- Resolution as the logic's `lookupBinding`, in a well-formed state. -/
theorem BindingAt.lookupBinding {W : StoreTy} {s : State} {env l : EnvLoc} {x : String}
    {b : Binding} (hs : StoreOK W s) (h : BindingAt s env x l b) :
    lookupBinding s env x = some (l, b) := by
  obtain ⟨hr, e, he, hb⟩ := h
  induction hr with
  | here he' _ =>
    cases Option.some.inj (he'.symm.trans he)
    exact Logic.lookupBinding_here he hb
  | outer he' hx hu ho _ ih =>
    rw [Logic.lookupBinding_outer he' (Option.isNone_iff_eq_none.mp hx) hu ho
      ((hs.cells.envs _ _ he').outer _ ho)]
    exact ih he hb

/-- Reading a binding: its value, or a ReferenceError in its temporal dead zone. -/
theorem run_getBinding_none {W : StoreTy} {s : State} {env l : EnvLoc} {x : String} {b : Binding}
    (hs : StoreOK W s) (h : BindingAt s env x l b) (hv : b.value = none) :
    run (getBinding env x) s = run (JS.throwError .reference s!"Cannot access '{x}' before initialization" : M Value) s := by
  obtain ⟨r, hr, hb⟩ := Logic.lookupBinding_record (h.lookupBinding hs)
  simp [getBinding, run_bind, Logic.run_resolve (h.lookupBinding hs), Logic.run_getEnv hr, hb, hv]

end JS.Types
