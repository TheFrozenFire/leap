import Layered.Check.QuotientSteps
import Layered.Check.Iter

/-!
# Recursor Rules (`inductive::Recursors::rule`)

`Recursors::rule` builds the computation rule of one constructor: under binders for the parameters,
motives, minor premises and the constructor's fields, the minor premise applied to the fields and to
one induction hypothesis per recursive field. Each induction hypothesis abstracts the recursive
field's binders over the recursor applied to the parameters, motives, minor premises, the field's
indices and the field applied to its binders.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Terms

namespace Layered.Check

/-- A recursive field `(f, j, is, xs)` decoded over the node arena `N` with checker locals `locals`:
the recursor name it uses, the field, its indices, its binders and their locals. -/
def RecDecoded (self : inductive.Recursors) (N : scope_backend.Storage)
    (locals : alloc.vec.Vec (U32 × Option U32))
    (elem : U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)
    (dec : U32 × RawTerm × List RawTerm × List RawTerm × List (U32 × RawTerm)) : Prop :=
  self.names.val[elem.2.1.val]? = some dec.1 ∧
    RawTermDenotes (termCell N) elem.1 dec.2.1 ∧
    List.Forall₂ (RawTermDenotes (termCell N)) elem.2.2.1.val dec.2.2.1 ∧
    List.Forall₂ (RawTermDenotes (termCell N)) elem.2.2.2.val dec.2.2.2.1 ∧
    List.Forall₂ (VarOK N locals) elem.2.2.2.val dec.2.2.2.2 ∧
    elem.2.2.2.val.length < 2 ^ 32

theorem RecDecoded.mono {self : inductive.Recursors} {a b : scope_backend.Storage}
    {locals : alloc.vec.Vec (U32 × Option U32)} (hx : TermArenasExtend a b)
    {elem : U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32}
    {dec : U32 × RawTerm × List RawTerm × List RawTerm × List (U32 × RawTerm)}
    (h : RecDecoded self a locals elem dec) : RecDecoded self b locals elem dec := by
  sorry

/-- The decoded induction hypothesis of a recursive field: its binders closed over the recursor
applied to `pre` (parameters, motives, minor premises) and the field's indices, applied to the field
at its binders. -/
def ihRaw (us : List U32) (pre : List RawTerm)
    (dec : U32 × RawTerm × List RawTerm × List RawTerm × List (U32 × RawTerm)) : RawTerm :=
  bindRaw true dec.2.2.2.2
    (.app ((pre ++ dec.2.2.1).foldl .app (.const dec.1 us)) (dec.2.2.2.1.foldl .app dec.2.1))

/-- `Recursors::rule` loop (`inductive.rs:1697-1706`): one induction hypothesis per recursive field. -/
theorem rule_loop_ok (self : inductive.Recursors) (N0 : scope_backend.Storage)
    (locals : alloc.vec.Vec (U32 × Option U32)) (P M Mi : List RawTerm)
    (hP : List.Forall₂ (RawTermDenotes (termCell N0)) self.params.val P)
    (hM : List.Forall₂ (RawTermDenotes (termCell N0)) self.motives.val M)
    (hMi : List.Forall₂ (RawTermDenotes (termCell N0)) self.minors.val Mi) :
    ∀ (iter : core.slice.iter.Iter (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))
      (ck : check.Checker) (ihs : alloc.vec.Vec U32) (res : check.Checker × alloc.vec.Vec U32),
      inductive.Recursors.rule_loop self iter ck ihs = Result.ok res →
      ∀ D, List.Forall₂ (RecDecoded self N0 locals) (sliceRest iter) D →
      StoreOK ck.en.t.u.levels ck.en.t.scope → TermArenasExtend N0 ck.en.t.scope → ck.en.locals = locals →
      res.1 = { ck with en := { ck.en with t := res.1.en.t } } ∧
        StoreOK res.1.en.t.u.levels res.1.en.t.scope ∧ TermArenasExtend ck.en.t.scope res.1.en.t.scope ∧
        res.1.en.t.u = ck.en.t.u ∧ res.2.val.take ihs.val.length = ihs.val ∧
        List.Forall₂ (RawTermDenotes (termCell res.1.en.t.scope)) (res.2.val.drop ihs.val.length)
          (D.map (ihRaw self.levels.val (P ++ M ++ Mi))) := by
  sorry

/-- The decoded right-hand side `Recursors::rule` builds for a constructor with fields `Fv`, minor
premise `m` and recursive fields `D`. -/
def ruleRaw (us : List U32) (Pv Mv Miv : List (U32 × RawTerm)) (P M Mi : List RawTerm)
    (Fv : List (U32 × RawTerm)) (Fr : List RawTerm) (m : RawTerm)
    (D : List (U32 × RawTerm × List RawTerm × List RawTerm × List (U32 × RawTerm))) : RawTerm :=
  bindRaw true Pv (bindRaw true Mv (bindRaw true Miv (bindRaw true Fv
    ((Fr ++ D.map (ihRaw us (P ++ M ++ Mi))).foldl .app m))))

/-- `Recursors::rule` (`inductive.rs:1688-1718`). -/
theorem rule_ok {self : inductive.Recursors} {ck ck' : check.Checker} {ctor minor : U32}
    {fields : Slice U32} {recursive : Slice (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)}
    {row : env.Rule} (N0 : scope_backend.Storage)
    {P M Mi Fr : List RawTerm} {Pv Mv Miv Fv : List (U32 × RawTerm)} {m : RawTerm}
    {D : List (U32 × RawTerm × List RawTerm × List RawTerm × List (U32 × RawTerm))}
    (hP : List.Forall₂ (RawTermDenotes (termCell N0)) self.params.val P)
    (hM : List.Forall₂ (RawTermDenotes (termCell N0)) self.motives.val M)
    (hMi : List.Forall₂ (RawTermDenotes (termCell N0)) self.minors.val Mi)
    (hPv : List.Forall₂ (VarOK N0 ck.en.locals) self.params.val Pv)
    (hMv : List.Forall₂ (VarOK N0 ck.en.locals) self.motives.val Mv)
    (hMiv : List.Forall₂ (VarOK N0 ck.en.locals) self.minors.val Miv)
    (hF : List.Forall₂ (RawTermDenotes (termCell N0)) fields.val Fr)
    (hFv : List.Forall₂ (VarOK N0 ck.en.locals) fields.val Fv)
    (hm : RawTermDenotes (termCell N0) minor m)
    (hD : List.Forall₂ (RecDecoded self N0 ck.en.locals) recursive.val D)
    (hsmall : self.params.val.length < 2 ^ 32 ∧ self.motives.val.length < 2 ^ 32 ∧
      self.minors.val.length < 2 ^ 32 ∧ fields.val.length < 2 ^ 32)
    (hok : StoreOK ck.en.t.u.levels ck.en.t.scope) (hx0 : TermArenasExtend N0 ck.en.t.scope)
    (h : inductive.Recursors.rule self ck ctor fields recursive minor = Result.ok (row, ck')) :
    row.ctor = ctor ∧ row.nfields = Slice.len fields ∧ ck' = { ck with en := { ck.en with t := ck'.en.t } } ∧
      StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ TermArenasExtend ck.en.t.scope ck'.en.t.scope ∧
      ck'.en.t.u = ck.en.t.u ∧
      RawTermDenotes (termCell ck'.en.t.scope) row.rhs (ruleRaw self.levels.val Pv Mv Miv P M Mi Fv Fr m D) := by
  sorry

#print axioms rule_ok

end Layered.Check
