import Layered.Stateful.Phys
import Layered.Nbe.Physical.EngineTermsFrame

/-!
# Term handles the evaluator keeps in range

Every value slot, local, frozen view and pending failure of an `nbe::Engine` holds only term handles
of its term store. The evaluator keeps this while it runs: the generated mutual fixpoint and its
helpers are covered component by component, as for the term-field frames of
`Layered.Nbe.Physical.EngineTermsFrame`. The carriers are chosen by type (`KeepsPhys`): engines,
stores, values, packed cells, frozen slices, types, pi views, evaluations and failures. A raw `U32`
carries no obligation; a handle the evaluator writes is in range because it was read successfully
from the store, or because it is a child of a cell that was.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Leap.Refinement.Fixpoint

namespace Layered.Stateful

/-! ### Pure physical `Store`, `Engine`, `Error`, and `Failure` predicates (`stateful-layer-frame.md` §3.1) -/

/-- Every term handle a value holds (a string literal, a closure's domain and body, a typed
lambda's body) is below `N`. -/
def ValTermsIn (N : Nat) : nbe.Val → Prop
  | .Str e => e.val < N
  | .Lam d _ b => d.val < N ∧ b.val < N
  | .Pi d _ b => d.val < N ∧ b.val < N
  | .LamType _ _ b => b.val < N
  | _ => True

theorem ValTermsIn.mono {N N' : Nat} {v : nbe.Val} (h : ValTermsIn N v) (hle : N ≤ N') :
    ValTermsIn N' v := by
  cases v <;> simp only [ValTermsIn] at h ⊢ <;> first | trivial | omega

/-- Name-blind term-handle bound on `nbe::Store`: every term handle held by a value slot or by a
local's value is a valid handle into the term store `sc`. -/
def StoreTermsIn (s : nbe.Store) (sc : scope_backend.Storage) : Prop :=
  (∀ (i : Nat) (slot : nbe.Slot), s.vals.val[i]? = some slot → ValTermsIn (termLen sc) slot.val) ∧
  (∀ (i : Nat) (li : nbe.LocalInfo), s.locals.val[i]? = some li →
    ∀ v, li.value = some v → v.val < termLen sc)

theorem StoreTermsIn.mono {s : nbe.Store} {sc sc' : scope_backend.Storage} (h : StoreTermsIn s sc)
    (hle : termLen sc ≤ termLen sc') : StoreTermsIn s sc' :=
  ⟨fun i slot hi => (h.1 i slot hi).mono hle, fun i li hi v hv => by have := h.2 i li hi v hv; omega⟩

/-- Name-boundedness half of `StorePhysOK`: every `Name` handle inside `s.u.levels` or `s.vals`'s
`Head::{Const, Proj}` is interned in `names`. -/
structure StoreNamesOK (s : nbe.Store)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop where
  lvlNames : ∀ i u, arenaCell s.u.levels i = some u → UnivNamesIn (arenaLen names) u
  valNames : ∀ (i : Nat) (slot : nbe.Slot), s.vals.val[i]? = some slot → match slot.val with
    | .Neutral (.Const n _ _) _ | .Neutral (.Proj n _ _) _ => n.val < arenaLen names
    | _ => True

/-- Pure physical invariant of an `nbe::Store` relative to `(sc, names)`.
Factors into the name-blind handle bound `StoreTermsIn` and the name bound `StoreNamesOK`. -/
structure StorePhysOK (s : nbe.Store) (sc : scope_backend.Storage)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop where
  termsIn : StoreTermsIn s sc
  names : StoreNamesOK s names

/-- Every resolved `Option Name` inside a `nbe::Known` is below `arenaLen names`. -/
def KnownNamesIn (k : nbe.Known) (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  (∀ n, k.nat = some n → n.val < arenaLen names) ∧
  (∀ n, k.nat_zero = some n → n.val < arenaLen names) ∧
  (∀ n, k.nat_succ = some n → n.val < arenaLen names) ∧
  (∀ n, k.string = some n → n.val < arenaLen names) ∧
  (∀ n, k.string_of_list = some n → n.val < arenaLen names) ∧
  (∀ n, k.char_ = some n → n.val < arenaLen names) ∧
  (∀ n, k.char_of_nat = some n → n.val < arenaLen names) ∧
  (∀ n, k.list = some n → n.val < arenaLen names) ∧
  (∀ n, k.list_nil = some n → n.val < arenaLen names) ∧
  (∀ n, k.list_cons = some n → n.val < arenaLen names) ∧
  (∀ n, k.bool_true = some n → n.val < arenaLen names) ∧
  (∀ n, k.bool_false = some n → n.val < arenaLen names) ∧
  (∀ n, k.eager_reduce = some n → n.val < arenaLen names) ∧
  (∀ n, k.and = some n → n.val < arenaLen names)

/-- Every resolved `Option Name` inside a `synthetic::Context` is interned in `names`. -/
def ContextNamesIn (ctx : synthetic.Context)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  (∀ o ∈ ctx.names.val, ∀ n, o = some n → n.val < arenaLen names) ∧
  KnownNamesIn ctx.known names

/-- Every local declaration registered on `Engine.locals` holds in-range expression handles. -/
def LocalsIn (locals : alloc.vec.Vec (U32 × Option U32))
    (sc : scope_backend.Storage) : Prop :=
  ∀ p ∈ locals.val, p.1.val < termLen sc ∧ ∀ v, p.2 = some v → v.val < termLen sc

/-- Extract the optional `error.Storage` attached to an `error_ast.Error error.Diagnostic`. -/
def errorStorage (err : error_ast.Error error.Diagnostic) : Option error.Storage :=
  match err with
  | .Invalid d | .Unsupported d => d.storage

/-- Every error whose `Diagnostic.storage` was attached carries well-formed, name-bounded terms. -/
def ErrorPhysOK (err : error_ast.Error error.Diagnostic)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  ∀ st, errorStorage err = some st → TermsPhysOK st.terms ∧ TermNamesIn st.terms names

/-- An error no `attach` has run on yet. -/
def ErrorNoStorage (err : error_ast.Error error.Diagnostic) : Prop :=
  errorStorage err = none

/-- Name-blind expression handle bound on a diagnostic expression. -/
def DiagExprSourceIn (de : nbe.diagnostic.DiagnosticExpr)
    (sc : scope_backend.Storage) : Prop :=
  match de with
  | .Source _ e => e.val < termLen sc
  | _ => True

/-- Name-boundedness half of a diagnostic expression. -/
def DiagExprProjIn (de : nbe.diagnostic.DiagnosticExpr)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  match de with
  | .Projection _ n _ => n.val < arenaLen names
  | _ => True

/-- Name-blind half of a `DiagnosticKind`: every `Source`/`Mismatch`/`LetTypeMismatch` expression
handle is `< termLen sc`, and every carried error has no storage yet. -/
def DiagKindExprPhysOK (kind : nbe.diagnostic.DiagnosticKind)
    (sc : scope_backend.Storage) : Prop :=
  match kind with
  | .Mismatch m => m.e.val < termLen sc ∧ m.a.val < termLen sc
  | .FunExpected de err | .InvalidProj de err => DiagExprSourceIn de sc ∧ ErrorNoStorage err
  | .TypeExpected de | .AppTypeMismatch de _ _ => DiagExprSourceIn de sc
  | .LetTypeMismatch e _ _ => e.val < termLen sc
  | .ExprTypeMismatch _ _ => True

/-- Name-bounded half of a `DiagnosticKind`: every `Projection` name is interned in `names`. -/
def DiagKindNamesOK (kind : nbe.diagnostic.DiagnosticKind)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  match kind with
  | .FunExpected de _ | .InvalidProj de _ | .TypeExpected de | .AppTypeMismatch de _ _ =>
    DiagExprProjIn de names
  | _ => True

/-- Name-blind half of `FailurePhysOK`: every `Source`/`Mismatch`/`LetTypeMismatch` expression
handle is `< termLen sc`, and every carried error has no storage yet. -/
def FailureExprPhysOK (f : nbe.Failure) (sc : scope_backend.Storage) : Prop :=
  match f with
  | .Error err => ErrorNoStorage err
  | .Diagnostic pd => DiagKindExprPhysOK pd.kind sc

/-- Name-bounded half of `FailurePhysOK`: every binder and `Projection` name inside `pd` is
interned in `names`. -/
def FailureNamesOK (f : nbe.Failure)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  match f with
  | .Error _ => True
  | .Diagnostic pd =>
    (∀ b ∈ pd.binders.val, ∀ n, b.2.2 = some n → n.val < arenaLen names) ∧
    DiagKindNamesOK pd.kind names

/-- Full failure invariant pairing `FailureExprPhysOK` and `FailureNamesOK`. -/
structure FailurePhysOK (f : nbe.Failure) (sc : scope_backend.Storage)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop where
  expr : FailureExprPhysOK f sc
  names : FailureNamesOK f names

/-- The term handles a packed cell holds in its own fields are below `N`: both children of an
application or binder, the type of a `let`, and the structure of a projection. -/
def PackedChildrenIn (N : Nat) (p : scope_backend.PackedNode) : Prop :=
  (p.kind = .App → p.a.val < N ∧ p.b.val < N) ∧ (p.kind = .Lam → p.a.val < N ∧ p.b.val < N) ∧
  (p.kind = .Pi → p.a.val < N ∧ p.b.val < N) ∧ (p.kind = .Let → p.a.val < N) ∧
  (p.kind = .Proj → p.a.val < N)

private theorem raw_child_lt {s : scope_backend.Storage} (hw : InMemoryArenaWF s.packed) {c : U32}
    {r : RawTerm} (h : RawTermDenotes (termCell s) c r) : c.val < termLen s := by
  obtain ⟨x, hx⟩ := rawTermDenotes_cell h
  exact termCell_some_lt hw hx

theorem packedChildrenIn_of_cell {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    (hok : TermStoreOK L s) {i : Nat} {p : scope_backend.PackedNode} (h : arenaCell s.packed i = some p) :
    PackedChildrenIn (termLen s) p := by
  have hi : i < termLen s := arenaCell_some_lt hok.store.packed h
  have hb := hok.store.packedBound
  have hk32 : i < 2 ^ UScalarTy.U32.numBits := by
    have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits, UScalarTy.numBits]
    have : termLen s = arenaLen s.packed := rfl
    omega
  have hval : (UScalar.ofNatCore i hk32 : U32).val = i := UScalar.ofNatCore_val_eq hk32
  obtain ⟨raw, hraw⟩ := hok.decodes (UScalar.ofNatCore i hk32) (by rw [hval]; exact hi)
  generalize hE : (UScalar.ofNatCore i hk32 : U32) = e at hraw
  have he : e.val = i := by rw [← hE]; exact hval
  have hw := hok.store.packed
  have hcell := h
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  all_goals
    cases hraw with
    | app hn hf ha =>
      simp only [termCell, he, hcell, hk, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, reduceCtorEq, expr_ast.Node.App.injEq, expr_ast.Node.Lam.injEq, expr_ast.Node.Pi.injEq, expr_ast.Node.Let.injEq, expr_ast.Node.Proj.injEq, Option.bind_eq_some_iff, and_false, false_and, exists_false, exists_const] at hn
      all_goals (obtain ⟨rfl, rfl⟩ := hn; exact ⟨raw_child_lt hw hf, raw_child_lt hw ha⟩)
    | lam hn hf ha =>
      simp only [termCell, he, hcell, hk, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, reduceCtorEq, expr_ast.Node.App.injEq, expr_ast.Node.Lam.injEq, expr_ast.Node.Pi.injEq, expr_ast.Node.Let.injEq, expr_ast.Node.Proj.injEq, Option.bind_eq_some_iff, and_false, false_and, exists_false, exists_const] at hn
      all_goals (obtain ⟨rfl, rfl⟩ := hn; exact ⟨raw_child_lt hw hf, raw_child_lt hw ha⟩)
    | pi hn hf ha =>
      simp only [termCell, he, hcell, hk, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, reduceCtorEq, expr_ast.Node.App.injEq, expr_ast.Node.Lam.injEq, expr_ast.Node.Pi.injEq, expr_ast.Node.Let.injEq, expr_ast.Node.Proj.injEq, Option.bind_eq_some_iff, and_false, false_and, exists_false, exists_const] at hn
      all_goals (obtain ⟨rfl, rfl⟩ := hn; exact ⟨raw_child_lt hw hf, raw_child_lt hw ha⟩)
    | letE hn ht _ _ =>
      simp only [termCell, he, hcell, hk, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, reduceCtorEq, expr_ast.Node.App.injEq, expr_ast.Node.Lam.injEq, expr_ast.Node.Pi.injEq, expr_ast.Node.Let.injEq, expr_ast.Node.Proj.injEq, Option.bind_eq_some_iff, and_false, false_and, exists_false, exists_const] at hn
      all_goals (obtain ⟨_, _, _, _, _, _, rfl, _⟩ := hn; exact raw_child_lt hw ht)
    | proj hn hs =>
      simp only [termCell, he, hcell, hk, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, reduceCtorEq, expr_ast.Node.App.injEq, expr_ast.Node.Lam.injEq, expr_ast.Node.Pi.injEq, expr_ast.Node.Let.injEq, expr_ast.Node.Proj.injEq, Option.bind_eq_some_iff, and_false, false_and, exists_false, exists_const] at hn
      all_goals (obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hn; exact raw_child_lt hw hs)
    | _ => (rename_i hn; simp only [termCell, he, hcell, hk, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, reduceCtorEq, expr_ast.Node.App.injEq, expr_ast.Node.Lam.injEq, expr_ast.Node.Pi.injEq, expr_ast.Node.Let.injEq, expr_ast.Node.Proj.injEq, Option.bind_eq_some_iff, and_false, false_and, exists_false, exists_const] at hn)

/-- The evaluator-state half of the name-blind engine invariant, relative to the term store `t`. -/
def EngineCore (t : term.Terms) (en : nbe.Engine) : Prop :=
  StoreTermsIn en.s t.scope ∧ LocalsIn en.locals t.scope ∧
  en.packed.val <+: arenaVals t.scope.packed ∧ en.extra.val <+: arenaVals t.scope.extra ∧
  ∀ f, en.failure = some f → FailureExprPhysOK f t.scope

end Layered.Stateful

open Layered.Stateful

/-- What a value of the carrier type keeps in range of the term store `t`. -/
class KeepsPhys (α : Type) where
  keeps : term.Terms → α → Prop

instance (priority := low) physUntracked {α : Type} : KeepsPhys α := ⟨fun _ _ => True⟩
instance : KeepsPhys nbe.Engine := ⟨fun t en => en.t = t ∧ EngineCore t en⟩
instance : KeepsPhys term.Terms := ⟨fun t out => out = t⟩
instance : KeepsPhys nbe.Store := ⟨fun t s => StoreTermsIn s t.scope⟩
instance : KeepsPhys nbe.Val := ⟨fun t v => ValTermsIn (termLen t.scope) v⟩
instance : KeepsPhys scope_backend.PackedNode :=
  ⟨fun t p => (∃ i, arenaCell t.scope.packed i = some p) ∧ PackedChildrenIn (termLen t.scope) p⟩
instance : KeepsPhys (alloc.vec.Vec (U32 × Option U32)) := ⟨fun t v => LocalsIn v t.scope⟩
instance : KeepsPhys nbe.diagnostic.DiagnosticKind := ⟨fun t k => DiagKindExprPhysOK k t.scope⟩
instance : KeepsPhys nbe.diagnostic.PendingDiagnostic := ⟨fun t pd => DiagKindExprPhysOK pd.kind t.scope⟩
instance : KeepsPhys nbe.diagnostic.DiagnosticExpr := ⟨fun t de => DiagExprSourceIn de t.scope⟩
instance : KeepsPhys (Slice scope_backend.PackedNode) := ⟨fun t sl => sl.val <+: arenaVals t.scope.packed⟩
instance : KeepsPhys (Slice (Std.Array U32 2#usize)) := ⟨fun t sl => sl.val <+: arenaVals t.scope.extra⟩
instance : KeepsPhys nbe.Failure := ⟨fun t f => FailureExprPhysOK f t.scope⟩
instance : KeepsPhys (error_ast.Error error.Diagnostic) := ⟨fun _ e => ErrorNoStorage e⟩
instance : KeepsPhys error.Diagnostic := ⟨fun _ d => d.storage = none⟩
instance : KeepsPhys nbe.View :=
  ⟨fun t v => v.t = t ∧ StoreTermsIn v.s t.scope ∧ v.packed.val <+: arenaVals t.scope.packed ∧
    v.extra.val <+: arenaVals t.scope.extra⟩
instance : KeepsPhys nbe.Ty := ⟨fun t ty => match ty with
  | .Term _ e => e.val < termLen t.scope
  | .Value _ => True⟩
instance : KeepsPhys nbe.Pi := ⟨fun t p => match p with
  | .Term _ d b => d.val < termLen t.scope ∧ b.val < termLen t.scope
  | .Closure _ _ b => b.val < termLen t.scope
  | .Value _ => True⟩
instance : KeepsPhys nbe.reduction.Evaluation := ⟨fun t ev => ev.expr.val < termLen t.scope⟩
instance {α β : Type} [KeepsPhys α] [KeepsPhys β] : KeepsPhys (α × β) :=
  ⟨fun t p => KeepsPhys.keeps t p.1 ∧ KeepsPhys.keeps t p.2⟩
instance {α β : Type} [KeepsPhys α] [KeepsPhys β] : KeepsPhys (α ⊕ β) :=
  ⟨fun t => Sum.elim (KeepsPhys.keeps t) (KeepsPhys.keeps t)⟩
instance {α β : Type} [KeepsPhys α] [KeepsPhys β] : KeepsPhys (core.result.Result α β) :=
  ⟨fun t r => match r with
    | .Ok a => KeepsPhys.keeps t a
    | .Err b => KeepsPhys.keeps t b⟩
instance {α : Type} [KeepsPhys α] : KeepsPhys (Option α) :=
  ⟨fun t o => ∀ a, o = some a → KeepsPhys.keeps t a⟩

/-! ### Failures built from messages and errors -/

private theorem diagnostic_from_string_storage {m : String} {d : error.Diagnostic}
    (h : (core.convert.IntoFrom error.Diagnostic.Insts.CoreConvertFromString).into m = .ok d) :
    d.storage = none := by
  simp only [core.convert.IntoFrom, error.Diagnostic.Insts.CoreConvertFromString] at h
  unfold error.Diagnostic.Insts.CoreConvertFromString.from at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  unfold error.Diagnostic.new at h
  cases Result.ok_injective h
  rfl

private theorem diagnostic_from_str_storage {m : Str} {d : error.Diagnostic}
    (h : (core.convert.IntoFrom error.Diagnostic.Insts.CoreConvertFromShared0Str).into m = .ok d) :
    d.storage = none := by
  simp only [core.convert.IntoFrom, error.Diagnostic.Insts.CoreConvertFromShared0Str] at h
  unfold error.Diagnostic.Insts.CoreConvertFromShared0Str.from at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact diagnostic_from_string_storage h

theorem diagnostic_str_fact (t : term.Terms) {m : Str} {d : error.Diagnostic}
    (h : (core.convert.IntoFrom error.Diagnostic.Insts.CoreConvertFromShared0Str).into m = .ok d) :
    KeepsPhys.keeps t d :=
  diagnostic_from_str_storage h

theorem diagnostic_string_fact (t : term.Terms) {m : String} {d : error.Diagnostic}
    (h : (core.convert.IntoFrom error.Diagnostic.Insts.CoreConvertFromString).into m = .ok d) :
    KeepsPhys.keeps t d :=
  diagnostic_from_string_storage h

theorem error_str_fact (t : term.Terms) {m : Str} {e : error_ast.Error error.Diagnostic}
    (h : (core.convert.IntoFrom error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str).into m = .ok e) :
    KeepsPhys.keeps t e := by
  simp only [core.convert.IntoFrom, error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str] at h
  unfold error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str.from at h
  obtain ⟨d, hd, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  show errorStorage (.Invalid d) = none
  exact diagnostic_from_str_storage hd

theorem error_string_fact (t : term.Terms) {m : String} {e : error_ast.Error error.Diagnostic}
    (h : (core.convert.IntoFrom error_ast.ErrorDiagnostic.Insts.CoreConvertFromString).into m = .ok e) :
    KeepsPhys.keeps t e := by
  simp only [core.convert.IntoFrom, error_ast.ErrorDiagnostic.Insts.CoreConvertFromString] at h
  unfold error_ast.ErrorDiagnostic.Insts.CoreConvertFromString.from at h
  obtain ⟨d, hd, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  show errorStorage (.Invalid d) = none
  exact diagnostic_from_string_storage hd

theorem failure_str_fact (t : term.Terms) {m : Str} {f : nbe.Failure}
    (h : (core.convert.IntoFrom nbe.Failure.Insts.CoreConvertFromShared0Str).into m = .ok f) :
    KeepsPhys.keeps t f := by
  simp only [core.convert.IntoFrom, nbe.Failure.Insts.CoreConvertFromShared0Str] at h
  unfold nbe.Failure.Insts.CoreConvertFromShared0Str.from at h
  obtain ⟨e, he, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  simp only [core.convert.IntoFrom, error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str] at he
  unfold error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str.from at he
  obtain ⟨d, hd, he⟩ := bind_eq_ok he
  cases Result.ok_injective he
  show errorStorage (.Invalid d) = none
  exact diagnostic_from_str_storage hd

theorem failure_string_fact (t : term.Terms) {m : String} {f : nbe.Failure}
    (h : (core.convert.IntoFrom nbe.Failure.Insts.CoreConvertFromString).into m = .ok f) :
    KeepsPhys.keeps t f := by
  simp only [core.convert.IntoFrom, nbe.Failure.Insts.CoreConvertFromString] at h
  unfold nbe.Failure.Insts.CoreConvertFromString.from at h
  obtain ⟨e, he, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  simp only [core.convert.IntoFrom, error_ast.ErrorDiagnostic.Insts.CoreConvertFromString] at he
  unfold error_ast.ErrorDiagnostic.Insts.CoreConvertFromString.from at he
  obtain ⟨d, hd, he⟩ := bind_eq_ok he
  cases Result.ok_injective he
  show errorStorage (.Invalid d) = none
  exact diagnostic_from_string_storage hd

theorem failure_same_fact (t : term.Terms) {f f' : nbe.Failure}
    (h : (core.convert.IntoFrom (core.convert.FromSame nbe.Failure)).into f = .ok f')
    (hf : KeepsPhys.keeps t f) : KeepsPhys.keeps t f' := by
  simp only [core.convert.IntoFrom, core.convert.FromSame] at h
  cases Result.ok_injective h
  exact hf

theorem failure_error_fact (t : term.Terms) {e : error_ast.Error error.Diagnostic} {f : nbe.Failure}
    (h : (core.convert.IntoFrom nbe.Failure.Insts.CoreConvertFromErrorDiagnostic).into e = .ok f)
    (he : KeepsPhys.keeps t e) : KeepsPhys.keeps t f := by
  simp only [core.convert.IntoFrom, nbe.Failure.Insts.CoreConvertFromErrorDiagnostic] at h
  unfold nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.from at h
  cases Result.ok_injective h
  exact he

/-- A packed cell read through an engine view is a cell of the store, at a handle in range. -/
theorem view_packed_fact (t : term.Terms) {v : nbe.View} {e : U32} {p : scope_backend.PackedNode}
    (h : nbe.View.impl.packed v e = .ok p) (hv : KeepsPhys.keeps t v) (ht : TermsPhysOK t) :
    e.val < termLen t.scope ∧ KeepsPhys.keeps t p := by
  obtain ⟨hvt, -, hpre, -⟩ := hv
  have hwf := ht.store.terms.store.packed
  have hcell : arenaCell t.scope.packed e.val = some p := by
    unfold nbe.View.impl.packed at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice at ho
    dsimp only at ho
    unfold core.slice.index.Usize.get at ho
    have ho' := (Result.ok_injective ho).symm
    cases o with
    | none =>
      rw [hvt] at h
      unfold scope_backend.Storage.packed_ref at h
      simp only [lift, bind_ok] at h
      have := arenaCell_of_index h
      rwa [cast_usize_val] at this
    | some q =>
      cases Result.ok_injective h
      rw [Slice.getElem?_Usize_eq, cast_usize_val] at ho'
      rw [arenaCell_eq_vals hwf]
      obtain ⟨rest, hrest⟩ := hpre
      rw [← hrest, List.getElem?_append_left]
      · exact ho'.symm
      · exact (List.getElem?_eq_some_iff.mp ho'.symm).1
  exact ⟨arenaCell_some_lt hwf hcell, ⟨e.val, hcell⟩, packedChildrenIn_of_cell ht.store.terms hcell⟩

/-- Every slot of a value vector holds term handles in range. -/
def VecTermsIn (v : alloc.vec.Vec nbe.Slot) (sc : scope_backend.Storage) : Prop :=
  ∀ (i : Nat) (slot : nbe.Slot), v.val[i]? = some slot → ValTermsIn (termLen sc) slot.val

theorem StoreTermsIn.vecTermsIn {s : nbe.Store} {sc : scope_backend.Storage} (h : StoreTermsIn s sc) :
    VecTermsIn s.vals sc :=
  h.1

theorem StoreTermsIn.localsIn {s : nbe.Store} {sc : scope_backend.Storage} (h : StoreTermsIn s sc) :
    ∀ (i : Nat) (li : nbe.LocalInfo), s.locals.val[i]? = some li →
      ∀ v, li.value = some v → v.val < termLen sc :=
  h.2

/-- Rewriting a slot's bookkeeping fields in place keeps its value, and so its handles. -/
theorem VecTermsIn.update {v : alloc.vec.Vec nbe.Slot} {sc : scope_backend.Storage} {i : Usize}
    {x y : nbe.Slot} {back : nbe.Slot → alloc.vec.Vec nbe.Slot} (hv : VecTermsIn v sc)
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice nbe.Slot) v i = .ok (x, back))
    (hy : y.val = x.val) : VecTermsIn (back y) sc := by
  obtain ⟨hr, hs⟩ := Layered.Nbe.vec_index_mut_val h
  intro j slot hj
  rw [hs] at hj
  by_cases hji : i.val = j
  · subst hji
    have hlt := (List.getElem?_eq_some_iff.mp hr).1
    simp only [List.getElem?_set, hlt, if_true, Option.some.injEq] at hj
    subst hj
    rw [hy]
    exact hv _ x hr
  · simp only [List.getElem?_set, hji, if_false] at hj
    exact hv j slot hj

open Lean Elab Meta Command Tactic

/-- A carrier type with an obligation of its own. -/
def physTracked (ty : Expr) : MetaM Bool := do
  unless (← inferType ty).isSort do return false
  unless (← whnf (← inferType ty)) == mkSort Level.one do return false
  try
    let inst ← synthInstance (mkApp (mkConst ``KeepsPhys) ty)
    return !(inst.getAppFn.isConstOf ``physUntracked)
  catch _ => return false

/-- Which arguments of a generated function stay fixed in its partial fixpoint induction. -/
def physFrameParameters (fnName : Name) : MetaM (Array Bool) := do
  let fn ← mkConstWithFreshMVarLevels fnName
  let arity ← forallTelescope (← inferType fn) fun xs _ => pure xs.size
  let fiName := fnName ++ `fixpoint_induct
  let some info := PartialFixpoint.eqnInfoExt.find? (← getEnv) fnName
    | return Array.replicate arity false
  if info.declNames.size != 1 then return Array.replicate arity false
  executeReservedNameAction fiName
  let fi ← mkConstWithFreshMVarLevels fiName
  let all ← forallTelescope (← inferType fn)
    fun xs _ => xs.mapM fun x => return (← x.fvarId!.getDecl).userName
  let fixed ← forallTelescope (← inferType fi) fun xs _ => do
    (xs.extract 0 (xs.size - 3)).mapM fun x => return (← x.fvarId!.getDecl).userName
  return all.map (fun x => fixed.contains x)

def physFrameArgs (args : Array Expr) (parameters : Array Bool) : Array Expr :=
  let fixed := (args.zip parameters).filterMap fun (x, b) => if b then some x else none
  let rest := (args.zip parameters).filterMap fun (x, b) => if b then none else some x
  fixed ++ rest

/-- The `U32` arguments, by position, that a function stores as term handles: its frame asks for
them to be in range. -/
def physHandleTable : List (Name × List Nat) :=
  [(``nbe.diagnostic.Engine.replace_invalid_proj, [2])]

/-- `∀ t fixed rest out, f args = ok out → TermsPhysOK t → (tracked arguments keep t) →
(handle arguments in range) → out keeps t`. -/
def physFrameType (fn : Expr) (parameters : Array Bool) : MetaM Expr := do
  let handles := match fn.getAppFn.constName? with
    | some n => (physHandleTable.lookup n).getD []
    | none => []
  forallTelescopeReducing (← inferType fn) fun xs result => do
    unless result.isAppOfArity ``Result 1 do
      throwError "expected evaluator result for {fn}, got {result}"
    withLocalDeclD `t (mkConst ``term.Terms) fun t => do
    withLocalDeclD `out result.appArg! fun out => do
      let eq ← mkEq (mkAppN fn xs) (← mkAppM ``Result.ok #[out])
      let mut prems := #[← mkAppM ``Layered.Stateful.TermsPhysOK #[t]]
      for x in xs do
        if ← physTracked (← inferType x) then
          prems := prems.push (← mkAppM ``KeepsPhys.keeps #[t, x])
      let len ← mkAppM ``Leap.Refinement.Terms.termLen #[← mkAppM ``term.Terms.scope #[t]]
      for i in handles do
        let some x := xs[i]? | throwError "handle position {i} out of range for {fn}"
        prems := prems.push (← mkAppM ``LT.lt #[← mkAppM ``UScalar.val #[x], len])
      let concl ← mkAppM ``KeepsPhys.keeps #[t, out]
      let body ← prems.foldrM (fun p acc => mkArrow p acc) concl
      let body ← mkArrow eq body
      mkForallFVars ((#[t] ++ physFrameArgs xs parameters).push out) body

elab "helper_phys_type " n:ident : command => liftTermElabM do
  let getter ← realizeGlobalConstNoOverloadWithInfo n
  let levels := (← getConstInfo getter).levelParams
  let pred ← physFrameType (mkConst getter (levels.map mkLevelParam)) (← physFrameParameters getter)
  addDecl (.defnDecl {
    «name» := getter ++ `PhysFrame
    levelParams := levels
    type := mkSort .zero
    value := pred
    hints := .regular 0
    safety := .safe })

elab "intro_fixed_phys " n:ident : tactic => withMainContext do
  let declName ← realizeGlobalConstNoOverloadWithInfo n
  let n := (← physFrameParameters declName).count true
  let (_, g) ← (← getMainGoal).introN n
  replaceMainGoal [g]

/-- Name the hypothesis `f … = ok …` about the function under proof. -/
elab "name_phys_call " id:ident : tactic => withMainContext do
  for ld in (← getLCtx) do
    if ld.isImplementationDetail then continue
    let some (_, _, rhs) := (← instantiateMVars ld.type).eq? | continue
    if rhs.isAppOf ``Result.ok then
      let g ← (← getMainGoal).rename ld.fvarId id.getId
      replaceMainGoal [g]
      return
  throwError "no returned call"

/-- The simp set that unfolds carrier obligations to field facts. -/
macro "phys_unfold" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [KeepsPhys.keeps, EngineCore, Sum.elim_inl, Sum.elim_inr, true_and, and_true,
      forall_const, implies_true, ErrorNoStorage, errorStorage, Option.some.injEq, forall_eq',
      FailureExprPhysOK, ValTermsIn, DiagKindExprPhysOK, DiagExprSourceIn, PackedChildrenIn, reduceCtorEq,
      false_implies, Option.getD_some] $[$loc]?)

/-- Rewrite the facts with the branch equations `x.field = v` of the current case. -/
elab "phys_subst_fields" : tactic => withMainContext do
  let mut hs : Array Term := #[]
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let some (_, lhs, rhs) := (← instantiateMVars ld.type).eq? | continue
    if rhs.isAppOf ``Result.ok then continue
    let some n := lhs.getAppFn.constName? | continue
    unless (← getEnv).isProjectionFn n do continue
    unless lhs.getAppNumArgs > 0 && lhs.appArg!.isFVar do continue
    hs := hs.push (← Term.exprToSyntax ld.toExpr)
  unless hs.isEmpty do
    evalTactic (← `(tactic| try simp only [$[$hs:term],*] at *))

/-- Close a carrier obligation from the facts in context: unfold carriers, split conjunctions in the
facts and in the goal, and close each part by a fact. -/
macro "phys_close_core" : tactic =>
  `(tactic| first
    | trivial
    | assumption
    | (try subst_vars
       phys_subst_fields
       phys_unfold at *
       try casesm* _ ∧ _, ∃ _, _
       repeat' first | assumption | rfl | apply And.intro
       all_goals first | assumption | rfl | trivial | solve_by_elim (maxDepth := 3) | solve_by_elim (maxDepth := 5) [VecTermsIn.update, StoreTermsIn.vecTermsIn, StoreTermsIn.localsIn]))

/-- The parts of a carrier obligation `phys_close_core` leaves open, for error reports. -/
def physResidue (g : MVarId) : TacticM MessageData := do
  let saved ← saveState
  setGoals [g]
  try
    evalTactic (← `(tactic| try subst_vars))
    evalTactic (← `(tactic| phys_subst_fields))
    evalTactic (← `(tactic| try phys_unfold at *))
    evalTactic (← `(tactic| try casesm* _ ∧ _, ∃ _, _))
    evalTactic (← `(tactic| repeat' first | assumption | rfl | apply And.intro))
    evalTactic (← `(tactic| all_goals try first | assumption | rfl | trivial))
  catch _ => pure ()
  let gs ← getGoals
  let mut msg : MessageData := m!""
  if let some g0 := gs.head? then
    msg := msg ++ m!"\n  first open goal:\n{← ppGoal g0}"
  for g' in gs do
    let tgt ← g'.withContext do instantiateMVars (← g'.getType)
    msg := msg ++ m!"\n  open: {← g'.withContext (ppExpr tgt)}"
  saved.restore
  return msg

/-- `phys_close_core`, and a failure converted from a message or an error. -/
macro "phys_close" : tactic =>
  `(tactic| first
    | phys_close_core
    | (intro f hf
       first
       | exact failure_str_fact _ hf
       | exact failure_string_fact _ hf
       | (apply failure_error_fact _ hf; phys_close_core)
       | (apply failure_same_fact _ hf; phys_close_core)))

/-- Lemmas that conclude a carrier obligation from a returned call that has no frame. -/
def physFactLemmas : Array Name := #[``failure_str_fact, ``failure_string_fact, ``failure_error_fact,
  ``failure_same_fact, ``diagnostic_str_fact, ``diagnostic_string_fact, ``error_str_fact,
  ``error_string_fact, ``view_packed_fact]

/-- The phys frame of a call: the induction hypothesis for the recursive call, or the proved frame
of the callee. -/
def physFrameOf (loop ih : Option Expr) (fn : Expr) (args : Array Expr) (t : Expr) :
    MetaM (Option (Expr × Array Expr)) := do
  if loop == some fn then
    return ih.map fun i => (i, args)
  let some n := fn.constName? | return none
  let frameName := n ++ `phys_kept
  unless (← getEnv).contains frameName do return none
  let args := physFrameArgs args (← physFrameParameters n)
  let lvls := if (← getConstInfo frameName).levelParams.length == fn.constLevels!.length then
    fn.constLevels! else []
  return some (mkConst frameName lvls, #[t] ++ args)

/-- Apply `proof` (a frame or fact lemma applied to a returned call) as a new fact, discharging its
remaining premises by `phys_close`. -/
def physAssertFact (proof : Expr) : TacticM Unit := do
  let g ← getMainGoal
  let (newGoal, obligations) ← withMainContext do
    let ty ← inferType proof
    let (mvars, _, concl) ← forallMetaTelescopeReducing ty
    let full := mkAppN proof mvars
    let factName ← mkFreshUserName `physFact
    let g' ← g.assert factName concl full
    let (_, g'') ← g'.intro1P
    return (g'', mvars.map Expr.mvarId!)
  for ob in obligations do
    setGoals [ob]
    let saved ← saveState
    try evalTactic (← `(tactic| phys_close))
    catch _ =>
      saved.restore
      let shown ← withMainContext do ppExpr (← instantiateMVars (← ob.getType))
      let residue ← physResidue ob
      throwError "phys obligation not discharged: {shown}{residue}"
  setGoals [newGoal]

/-- Record, for each returned call of the body, what its frame concludes, discharging the carrier
obligations of its arguments from the facts already recorded; a call without a frame contributes
what the first applicable fact lemma concludes. -/
def physHelperFacts (callName loopName ihName : Name) (recursive : Bool) (t ht : Expr) : TacticM Unit := do
  let loop ← if recursive then withMainContext do pure (some (← getLocalDeclFromUserName loopName).toExpr) else pure none
  let ih ← if recursive then withMainContext do pure (some (← getLocalDeclFromUserName ihName).toExpr) else pure none
  let hyps ← withMainContext do return (← getLCtx).getFVarIds
  for h in hyps do
    let info ← withMainContext do
      let some ld := (← getLCtx).find? h | return none
      let ty ← instantiateMVars ld.type
      let some (_, lhs, rhs) := ty.eq? | return none
      unless rhs.isAppOf ``Result.ok do return none
      let lhs := lhs.consumeMData
      return some (lhs, rhs)
    let some (lhs, rhs) := info | continue
    let frame ← withMainContext do physFrameOf loop ih lhs.getAppFn lhs.getAppArgs t
    match frame with
    | some (frame, args) =>
      physAssertFact (mkApp3 (mkAppN frame args) rhs.appArg! (.fvar h) ht)
    | none =>
      for lem in physFactLemmas do
        let saved ← saveState
        let applied ← try
            let proof ← withMainContext do mkAppM lem #[t, .fvar h]
            physAssertFact proof
            pure true
          catch _ => saved.restore; pure false
        if applied then break

def finishPhys (call : Ident) (loopName ihName : Name) (recursive : Bool) : TacticM Unit := do
  let impossible ← withMainContext do
    for ld in ← getLCtx do
      let some (_, lhs, rhs) := ld.type.eq? | continue
      if rhs.isAppOf ``Result.ok then
        if lhs.isAppOf ``Result.fail then
          let h := mkIdent ld.userName
          evalTactic (← `(tactic| exact (vis_not_ok $h:ident).elim))
          return true
        if lhs.isAppOf ``Result.div then
          let h := mkIdent ld.userName
          evalTactic (← `(tactic| exact (div_not_ok $h:ident).elim))
          return true
    return false
  if impossible then return
  let (t, ht) ← withMainContext do
    let mut found := none
    for ld in ← getLCtx do
      let ty ← instantiateMVars ld.type
      if ty.isAppOf ``Layered.Stateful.TermsPhysOK then found := some (ty.appArg!, ld.toExpr)
    let some r := found | throwError "no TermsPhysOK hypothesis"
    pure r
  physHelperFacts call.getId loopName ihName recursive t ht
  evalTactic (← `(tactic| try cases Result.ok_injective $call:ident))
  let saved ← saveState
  try evalTactic (← `(tactic| phys_close))
  catch _ =>
    saved.restore
    let residue ← physResidue (← getMainGoal)
    throwError "phys goal not closed:{residue}"

elab "finish_phys_external " call:ident : tactic => finishPhys call `_ `_ false
elab "finish_phys_loop " call:ident loop:ident ih:ident : tactic => finishPhys call loop.getId ih.getId true

elab "derive_phys_frame " fn:ident : command => do
  let declName ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo fn)
  let frameType := mkIdent (declName ++ `PhysFrame)
  let theoremName := mkIdent (declName ++ `phys_kept)
  let recursive ← liftTermElabM do
    pure (PartialFixpoint.eqnInfoExt.find? (← getEnv) declName).isSome
  elabCommand (← `(command| helper_phys_type $fn))
  if recursive then
    elabWithHeartbeats 4000000 (← `(command|
      theorem $theoremName:ident : $frameType := by
        unfold $frameType
        intro t
        intro_fixed_phys $fn
        partial_induct $fn
        intro loop ih
        intros
        name_phys_call call
        try simp only [scope_backend.PackedNode.binary, scope_backend.PackedNode.unary, scope_backend.PackedNode.impl.kind, core.option.Option.as_mut, core.option.Option.as_ref, core.option.Option.take] at call
        unwind call
        all_goals finish_phys_loop call loop ih))
  else
    elabWithHeartbeats 4000000 (← `(command|
      theorem $theoremName:ident : $frameType := by
        unfold $frameType
        intro t
        intros
        name_phys_call call
        unfold $fn at call
        try simp only [scope_backend.PackedNode.binary, scope_backend.PackedNode.unary, scope_backend.PackedNode.impl.kind, core.option.Option.as_mut, core.option.Option.as_ref, core.option.Option.take] at call
        unwind call
        all_goals finish_phys_external call))

theorem vec_push_val_phys {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = .ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

/-- Pushing a value whose handles are in range keeps every slot in range. -/
theorem StoreTermsIn.push_val {s : nbe.Store} {sc : scope_backend.Storage} {sl : nbe.Slot}
    {v : alloc.vec.Vec nbe.Slot} (h : StoreTermsIn s sc) (hsl : ValTermsIn (termLen sc) sl.val)
    (hv : alloc.vec.Vec.push s.vals sl = .ok v) : StoreTermsIn { s with vals := v } sc := by
  refine ⟨fun i slot hi => ?_, h.2⟩
  simp only [vec_push_val_phys hv] at hi
  by_cases hlt : i < s.vals.val.length
  · rw [List.getElem?_append_left hlt] at hi
    exact h.1 i slot hi
  · rw [List.getElem?_append_right (by omega)] at hi
    have h0 : i - s.vals.val.length = 0 := by
      cases hk : i - s.vals.val.length with
      | zero => rfl
      | succ k => rw [hk] at hi; simp at hi
    rw [h0] at hi
    simp at hi
    subst hi
    exact hsl

helper_phys_type Kernel.nbe.Engine.push
/-- `Engine::push` writes one value slot, keeping the store in range when the value is. -/
theorem Kernel.nbe.Engine.push.phys_kept : Kernel.nbe.Engine.push.PhysFrame := by
  unfold Kernel.nbe.Engine.push.PhysFrame
  intro t self val out h _ hself hval
  unfold nbe.Engine.push at h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold nbe.Slot.new at hsl
  cases Result.ok_injective hsl
  obtain ⟨het, hst, hloc, hp, hx, hf⟩ := hself
  exact ⟨trivial, het, StoreTermsIn.push_val hst hval hv, hloc, hp, hx, hf⟩

/-- `Engine::fail` records a converted failure; it stays in range when the conversion's output does. -/
theorem Kernel.nbe.Engine.fail.phys_kept (t : term.Terms) {T1 : Type}
    (inst : core.convert.Into T1 nbe.Failure) (self : nbe.Engine) (failure : T1) (out : nbe.Fail × nbe.Engine)
    (h : nbe.Engine.fail inst self failure = .ok out) (_ : TermsPhysOK t) (hself : KeepsPhys.keeps t self)
    (hconv : ∀ f, inst.into failure = .ok f → FailureExprPhysOK f t.scope) : KeepsPhys.keeps t out := by
  unfold nbe.Engine.fail at h
  obtain ⟨f, hf, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨het, hst, hloc, hp, hx, _⟩ := hself
  exact ⟨trivial, het, hst, hloc, hp, hx, fun f' hf' => by cases Option.some.inj hf'; exact hconv f hf⟩

derive_phys_frame Kernel.nbe.Engine.view
derive_phys_frame Kernel.nbe.Engine.fresh
derive_phys_frame Kernel.error.Diagnostic.new
derive_phys_frame Kernel.error.Diagnostic.resource
derive_phys_frame Kernel.limits.exceeded
derive_phys_frame Kernel.limits.Budget.beat
derive_phys_frame Kernel.nbe.Engine.fail_str
derive_phys_frame Kernel.nbe.Engine.heartbeat
derive_phys_frame Kernel.nbe.Engine.fail_depth_limit
derive_phys_frame Kernel.nbe.Engine.charge_probe
derive_phys_frame Kernel.nbe.Engine.level_eq
derive_phys_frame Kernel.nbe.Engine.nat
derive_phys_frame Kernel.nbe.Engine.neutral_apply_head
derive_phys_frame Kernel.nbe.Engine.neutral_apply_slice
derive_phys_frame Kernel.nbe.Engine.apply_many_loop0_loop0
derive_phys_frame Kernel.nbe.Engine.intern_frame_one
derive_phys_frame Kernel.nbe.Engine.intern_frame
derive_phys_frame Kernel.nbe.Engine.sparse_key_loop1_loop0
derive_phys_frame Kernel.nbe.Engine.prune_sparse_loop0_loop0
derive_phys_frame Kernel.nbe.Engine.prune_sparse_loop0_loop1
derive_phys_frame Kernel.nbe.Engine.sparse_frame
derive_phys_frame Kernel.nbe.Engine.prune_sparse_loop0
derive_phys_frame Kernel.nbe.Engine.prune_sparse
derive_phys_frame Kernel.nbe.Engine.neutral_proj
derive_phys_frame Kernel.nbe.Engine.import_level
derive_phys_frame Kernel.nbe.Engine.subst_level
derive_phys_frame Kernel.nbe.Engine.sort
derive_phys_frame Kernel.nbe.Engine.const_levels_loop
derive_phys_frame Kernel.nbe.Engine.list
derive_phys_frame Kernel.nbe.Engine.const_levels
derive_phys_frame Kernel.nbe.Engine.subst_list_loop
derive_phys_frame Kernel.nbe.Engine.subst_list
derive_phys_frame Kernel.nbe.Engine.constant
derive_phys_frame Kernel.nbe.Engine.named
derive_phys_frame Kernel.nbe.Engine.impl.string_expansion_supported
derive_phys_frame Kernel.nbe.Engine.infer_compound_loop1_loop0
derive_phys_frame Kernel.nbe.Engine.binds_unused
derive_phys_frame Kernel.nbe.Engine.conv_loop1
derive_phys_frame Kernel.nbe.Engine.nat_predecessor
derive_phys_frame Kernel.nbe.Engine.levels_eq_loop
derive_phys_frame Kernel.nbe.Engine.levels_eq
derive_phys_frame Kernel.nbe.Engine.same_head
derive_phys_frame Kernel.nbe.Engine.neutral_apply
derive_phys_frame Kernel.nbe.Engine.absent_arguments
derive_phys_frame Kernel.nbe.Engine.pi_uses_binder
derive_phys_frame Kernel.nbe.Engine.eval_const_head
derive_phys_frame Kernel.nbe.Engine.native_count
derive_phys_frame Kernel.error.ErrorDiagnostic.with_presentation
derive_phys_frame Kernel.error.ErrorDiagnostic.structured
derive_phys_frame Kernel.nbe.Engine.extend_loop
derive_phys_frame Kernel.nbe.Engine.exact_vars_loop0
derive_phys_frame Kernel.nbe.Engine.closed_loop_loop
derive_phys_frame Kernel.nbe.LookupErr.into_failure
derive_phys_frame Kernel.nbe.diagnostic.Engine.diagnostic
derive_phys_frame Kernel.nbe.Engine.fail_lookup
derive_phys_frame Kernel.nbe.Engine.lookup
derive_phys_frame Kernel.nbe.Engine.extend
derive_phys_frame Kernel.nbe.Engine.eval_under_args_mut_loop
derive_phys_frame Kernel.nbe.Engine.exact_vars
derive_phys_frame Kernel.nbe.Engine.complete_env_loop0
derive_phys_frame Kernel.env.Environment.unknown_constant
derive_phys_frame Kernel.nbe.Engine.unknown_decl
derive_phys_frame Kernel.nbe.Engine.decl
derive_phys_frame Kernel.nbe.Engine.never_zero
derive_phys_frame Kernel.nbe.Engine.projection_error
derive_phys_frame Kernel.nbe.Engine.closed_loop
derive_phys_frame Kernel.nbe.Engine.closed
derive_phys_frame Kernel.nbe.Engine.literal
derive_phys_frame Kernel.nbe.Engine.infer_compound_loop1_loop2_loop0
derive_phys_frame Kernel.nbe.Engine.infer_compound_loop1_loop2_loop1
derive_phys_frame Kernel.nbe.Engine.same_closure
derive_phys_frame Kernel.nbe.Engine.value_type_expected
derive_phys_frame Kernel.nbe.Engine.subst_root
derive_phys_frame Kernel.nbe.Engine.infer_compound_loop1_loop1_loop0
derive_phys_frame Kernel.nbe.Engine.infer_compound_loop1_loop1_loop1
derive_phys_frame Kernel.nbe.Engine.eval_lam_args_loop0_loop0
derive_phys_frame Kernel.nbe.Engine.major_function_expected

helper_phys_type Kernel.nbe.diagnostic.Engine.binder_failure
theorem Kernel.nbe.diagnostic.Engine.binder_failure.phys_kept :
    Kernel.nbe.diagnostic.Engine.binder_failure.PhysFrame := by
  unfold Kernel.nbe.diagnostic.Engine.binder_failure.PhysFrame
  intro t self dom out h _ hself
  unfold nbe.diagnostic.Engine.binder_failure at h
  obtain ⟨state, -, h⟩ := bind_eq_ok h
  obtain ⟨het, hst, hloc, hp, hx, hf⟩ := hself
  simp only [core.option.Option.as_mut] at h
  rcases hfo : self.failure with _ | f
  · rw [hfo] at h
    simp only [bind_ok] at h
    cases Result.ok_injective h
    exact ⟨trivial, het, hst, hloc, hp, hx, fun f hf' => by simp at hf'⟩
  · rw [hfo] at h
    simp only [bind_ok] at h
    cases f with
    | Error a =>
      cases Result.ok_injective h
      exact ⟨trivial, het, hst, hloc, hp, hx, fun f' hf' => by
        simp only [Option.getD_some, Option.some.injEq] at hf'; subst hf'; exact hf _ hfo⟩
    | Diagnostic d =>
      obtain ⟨v, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨trivial, het, hst, hloc, hp, hx, fun f' hf' => by
        simp only [Option.getD_some, Option.some.injEq] at hf'; subst hf'; have := hf _ hfo; exact this⟩

helper_phys_type Kernel.nbe.diagnostic.Engine.source_binder
theorem Kernel.nbe.diagnostic.Engine.source_binder.phys_kept :
    Kernel.nbe.diagnostic.Engine.source_binder.PhysFrame := by
  unfold Kernel.nbe.diagnostic.Engine.source_binder.PhysFrame
  intro t self binder out h _ hself
  unfold nbe.diagnostic.Engine.source_binder at h
  obtain ⟨het, hst, hloc, hp, hx, hf⟩ := hself
  simp only [core.option.Option.as_mut] at h
  rcases hfo : self.failure with _ | f
  · rw [hfo] at h
    simp only [bind_ok] at h
    cases Result.ok_injective h
    exact ⟨trivial, het, hst, hloc, hp, hx, fun f hf' => by simp at hf'⟩
  · rw [hfo] at h
    simp only [bind_ok] at h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    try dsimp only at h
    cases f with
    | Error a =>
      try dsimp only at h
      cases Result.ok_injective h
      exact ⟨trivial, het, hst, hloc, hp, hx, fun f' hf' => by
        simp only [Option.getD_some, Option.some.injEq] at hf'; subst hf'; exact hf _ hfo⟩
    | Diagnostic d =>
      try dsimp only at h
      split at h
      · simp only [lift, bind_ok] at h
        obtain ⟨⟨⟨ds, v, o⟩, back⟩, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨trivial, het, hst, hloc, hp, hx, fun f' hf' => by
          simp only [Option.getD_some, Option.some.injEq] at hf'; subst hf'; have := hf _ hfo; exact this⟩
      · cases Result.ok_injective h
        exact ⟨trivial, het, hst, hloc, hp, hx, fun f' hf' => by
          simp only [Option.getD_some, Option.some.injEq] at hf'; subst hf'; exact hf _ hfo⟩

helper_phys_type Kernel.nbe.Engine.take_error_if_msg
theorem Kernel.nbe.Engine.take_error_if_msg.phys_kept :
    Kernel.nbe.Engine.take_error_if_msg.PhysFrame := by
  unfold Kernel.nbe.Engine.take_error_if_msg.PhysFrame
  intro t self expected out h _ hself
  unfold nbe.Engine.take_error_if_msg at h
  obtain ⟨het, hst, hloc, hp, hx, hf⟩ := hself
  simp only [core.option.Option.as_ref, core.option.Option.take, bind_ok] at h
  rcases hfo : self.failure with _ | f
  · rw [hfo] at h
    cases Result.ok_injective h
    exact ⟨fun a ha => (by cases ha), het, hst, hloc, hp, hx, hf⟩
  · rw [hfo] at h
    cases f with
    | Diagnostic d =>
      cases Result.ok_injective h
      exact ⟨fun a ha => (by cases ha), het, hst, hloc, hp, hx, hf⟩
    | Error a =>
      have ha : ErrorNoStorage a := hf _ hfo
      obtain ⟨ke, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · cases Result.ok_injective h
        exact ⟨fun a' ha' => (by cases ha'; exact ha), het, hst, hloc, hp, hx, fun f hf' => by cases hf'⟩
      · cases Result.ok_injective h
        exact ⟨fun a ha => (by cases ha), het, hst, hloc, hp, hx, hf⟩

helper_phys_type Kernel.nbe.diagnostic.Engine.replace_invalid_proj
theorem Kernel.nbe.diagnostic.Engine.replace_invalid_proj.phys_kept :
    Kernel.nbe.diagnostic.Engine.replace_invalid_proj.PhysFrame := by
  unfold Kernel.nbe.diagnostic.Engine.replace_invalid_proj.PhysFrame
  intro t self env1 e out h _ hself he
  unfold nbe.diagnostic.Engine.replace_invalid_proj at h
  obtain ⟨state, -, h⟩ := bind_eq_ok h
  obtain ⟨het, hst, hloc, hp, hx, hf⟩ := hself
  simp only [core.option.Option.as_mut] at h
  rcases hfo : self.failure with _ | f
  · rw [hfo] at h
    simp only [bind_ok] at h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    try dsimp only at h
    cases Result.ok_injective h
    exact ⟨het, hst, hloc, hp, hx, fun f hf' => by simp at hf'⟩
  · rw [hfo] at h
    simp only [bind_ok] at h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    try dsimp only at h
    cases f with
    | Error a =>
      try dsimp only at h
      cases Result.ok_injective h
      exact ⟨het, hst, hloc, hp, hx, fun f' hf' => by
        simp only [Option.getD_some, Option.some.injEq] at hf'; subst hf'; exact hf _ hfo⟩
    | Diagnostic d =>
      try dsimp only at h
      split at h
      · rename_i x e1 heqk
        obtain ⟨v, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨het, hst, hloc, hp, hx, fun f' hf' => by
          simp only [Option.getD_some, Option.some.injEq] at hf'
          subst hf'
          have h1 := hf _ hfo
          simp only [FailureExprPhysOK, heqk, DiagKindExprPhysOK] at h1
          exact ⟨he, h1.2⟩⟩
      · cases Result.ok_injective h
        exact ⟨het, hst, hloc, hp, hx, fun f' hf' => by
          simp only [Option.getD_some, Option.some.injEq] at hf'; subst hf'; exact hf _ hfo⟩

helper_phys_type Kernel.synthetic.require.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once
/-- The error `synthetic::require` builds for a missing spelling has no storage. -/
theorem Kernel.synthetic.require.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once.phys_kept :
    Kernel.synthetic.require.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once.PhysFrame := by
  unfold Kernel.synthetic.require.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once.PhysFrame
  intro t c u out h ht
  obtain ⟨e, args⟩ := c
  unfold synthetic.require.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once at h
  try dsimp only at h
  obtain ⟨m, -, h⟩ := bind_eq_ok h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    exact error_string_fact t h
  | some n => exact Kernel.env.Environment.unknown_constant.phys_kept t e n out h ht

helper_phys_type Kernel.synthetic.require
/-- `synthetic::require` fails only with the error its closure builds. -/
theorem Kernel.synthetic.require.phys_kept : Kernel.synthetic.require.PhysFrame := by
  unfold Kernel.synthetic.require.PhysFrame
  intro t env1 context text out h ht
  unfold synthetic.require at h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  simp only [core.option.Option.ok_or_else] at h
  cases o with
  | some x => cases Result.ok_injective h; trivial
  | none =>
    obtain ⟨e, he, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact Kernel.synthetic.require.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once.phys_kept
      t _ _ e he ht

derive_phys_frame Kernel.error.universe_arity
derive_phys_frame Kernel.error.undefined_universe_loop
derive_phys_frame Kernel.error.undefined_universe
derive_phys_frame Kernel.nbe.Engine.complete_env_loop1
derive_phys_frame Kernel.nbe.Engine.complete_env
derive_phys_frame Kernel.nbe.Engine.check_constant
derive_phys_frame Kernel.nbe.Engine.impl.known
derive_phys_frame Kernel.nbe.Engine.string_type
derive_phys_frame Kernel.nbe.Engine.nat_constructor
derive_phys_frame Kernel.nbe.Engine.string_parts
