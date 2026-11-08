import JS.Shallow.Class

/-!
# Constructors

`new C(args)` for a base class `C` whose instance fields have no initializers and whose constructor
body assigns each field once, in order, a parameter, a literal or a new empty array
(`construct_assigns`): the construction allocates an ordinary object with the class prototype,
defines the fields as `undefined`, runs the body, which assigns them, and returns the object.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

/-- The constructor of a base class in the realm: the class constructor closure at `F` with the
instance fields `fields` and the code `code` over the class environment `cenv`, whose `prototype`
property holds the ordinary object `P`. -/
def CtorAt (realm : State) (F P : Loc) (fields : List ClassField) (code : Code) (cenv : EnvLoc) : Prop :=
  ∃ fo c, realm.obj? F = some fo ∧ fo.kind = .closure c ∧ c.kind = .classConstructor .base fields ∧
    c.code = code ∧ c.env = cenv ∧ fo.unmodelled = [] ∧
    fo.ownProperty? (.string (ofString "prototype")) = some (.data (.object P) false false false) ∧
    ∃ po, realm.obj? P = some po ∧ po.kind = .ordinary

section run

variable {s : State} {call : CallFn}

theorem run_ordinaryCreateFromConstructor {F P : Loc} {fo po : Obj} (hF : s.obj? F = some fo)
    (hp : fo.ownProperty? (.string (ofString "prototype")) = some (.data (.object P) false false false))
    (hpo : s.obj? P = some po) (hpk : po.kind = .ordinary) :
    run (ordinaryCreateFromConstructor call (.object F)) s =
      (.ok s.objs.size, { s with objs := s.objs.push { kind := .ordinary, proto := some P } }) := by
  have hg : getPropP s F (.string (ofString "prototype")) = some (.object P) := getPropP_own hF hp
  simp [ordinaryCreateFromConstructor, getPrototypeFromConstructor, run_bind, run_getProp hg, checkPrototype,
    run_getObj hpo, hpk, ordinaryObjectCreate, run_allocObj, intrinsics]

end run

end JS.Shallow
