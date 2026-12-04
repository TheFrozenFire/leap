import Layered.Nbe.Judgments
import Layered.Terms.MetaExact
import LeapRefinement.EndStatement.Calls

/-!
# Environment rows and reserved names

The environment invariant relates declaration and checking tables to the term arenas. The known-constant invariant relates each cached name to its resolution in the checking context.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Terms Layered.Nbe

namespace Layered.Check

/-- The physical record of a declaration. -/
def declInfo (d : env.Decl) : DeclInfo := ⟨d.params.val, d.ty, d.kind, d.unsafe_, d.«partial»⟩

/-- The class `View::class` reads off a `DeclMeta` class code (`nbe.rs:1000-1010`). -/
def codeClass (c : U8) : nbe.Class :=
  match c with
  | 1#uscalar => .Definition
  | 2#uscalar => .Recursor
  | 3#uscalar => .Constructor
  | 4#uscalar => .Inductive
  | 5#uscalar => .QuotLift
  | 6#uscalar => .QuotInd
  | 7#uscalar => .QuotMk
  | _ => .Opaque

def declSafe (d : env.Decl) : Prop := d.unsafe_ = false ∧ d.«partial» = false

def plainKind : env.Kind → Prop
  | .Axiom | .Opaque | .Definition _ _ => True
  | _ => False

/-- Transport keeps safe declarations exactly. For flagged declarations it preserves the type
and retains the kind and nonpartial flag of each nonplain, nonpartial source. -/
def RowKept (d d' : env.Decl) : Prop :=
  (declSafe d → d' = d) ∧
  (¬ declSafe d → ¬ declSafe d' ∧ d'.ty = d.ty ∧
    (¬ plainKind d.kind → d.«partial» = false → d'.kind = d.kind ∧ d'.«partial» = false))

theorem RowKept.refl (d : env.Decl) : RowKept d d :=
  ⟨fun _ => rfl, fun h => ⟨h, rfl, fun _ hp => ⟨rfl, hp⟩⟩⟩

def RowsKept (evs evt : env.Environment) : Prop :=
  ∀ m d, lookupDeclInMap evs.decls m = Result.ok (some d) →
    ∃ d', lookupDeclInMap evt.decls m = Result.ok (some d') ∧ RowKept d d'

theorem RowsKept.safe {evs evt : env.Environment} (h : RowsKept evs evt) {m : U32} {d : env.Decl}
    (hd : lookupDeclInMap evs.decls m = Result.ok (some d)) (hs : declSafe d) :
    lookupDeclInMap evt.decls m = Result.ok (some d) := by
  obtain ⟨d', hd', hk⟩ := h m d hd
  rwa [hk.1 hs] at hd'

/-- A non-recursive inductive of one constructor and no indices (`nbe.rs:1363-1368`). -/
def NonrecRow : Option env.Decl → Prop
  | some d => ∃ np ctors refl nst all res idx,
      d.kind = .Inductive np 0#usize ctors false refl nst all res idx ∧ ctors.val.length = 1
  | none => False

/-- `rows` is the declaration map of `env`, and the checking tables agree with it. -/
structure EnvRows (ev : env.Environment) (rows : U32 → Option env.Decl) : Prop where
  map : ∀ n, lookupDeclInMap ev.decls n = ok (rows n)
  names : ∀ n d, rows n = some d → d.name = n
  dense : ∀ c ds, ev.checking_cache = some c → c.dense_decls = some ds →
    ∀ n : U32, (ds.val[n.val]?).join = rows n
  metaAbsent : ∀ c ms, ev.checking_cache = some c → c.decl_meta = some ms →
    ∀ n : U32, ms.val[n.val]? = none → rows n = none
  metaClass : ∀ c ms, ev.checking_cache = some c → c.decl_meta = some ms →
    ∀ (n : U32) m, ms.val[n.val]? = some m → codeClass m.«class» = classOf ((rows n).map declInfo)
  metaNonrec : ∀ c ms, ev.checking_cache = some c → c.decl_meta = some ms →
    ∀ (n : U32) m, ms.val[n.val]? = some m → (((m.flags &&& 2#u8) != 0#u8) = true ↔ NonrecRow (rows n))
  metaPresent : ∀ c ms, ev.checking_cache = some c → c.decl_meta = some ms →
    ∀ (n : U32) m, ms.val[n.val]? = some m → (((m.flags &&& 1#u8) != 0#u8) = true ↔ (rows n).isSome)

/-- Term `e` of the store is closed: it reads a raw term with no free variable. -/
def TermClosed (t : term.Terms) (e : U32) : Prop :=
  ∃ raw, RawTermDenotes (arenaCell t.scope.nodes) e raw ∧ raw.freeBound = 0

/-- The reserved names whose rows `builtins::validate` requires to be safe and which native
results and numerals name (`builtins.rs:68-77`). -/
def reservedTexts : List Str :=
  [toStr "Nat", toStr "Nat.zero", toStr "Nat.succ", toStr "Bool.true", toStr "Bool.false"]

/-- The environment invariant. -/
structure EnvOK (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context)
    (rows : U32 → Option env.Decl) : Prop where
  table : EnvRows ev rows
  tyClosed : ∀ n d, rows n = some d → TermClosed t d.ty
  valueClosed : ∀ n d val hints, rows n = some d → d.kind = .Definition val hints → TermClosed t val
  rhsClosed : ∀ n d np ni nm nmin rules k ind r, rows n = some d →
    d.kind = .Recursor np ni nm nmin rules k ind → r ∈ rules.val → TermClosed t r.rhs
  resLevel : ∀ n d np ni ctors rec refl nst all res idx, rows n = some d →
    d.kind = .Inductive np ni ctors rec refl nst all res idx → res.val < arenaLen t.u.levels
  ctorFields : ∀ n d parent cparams fields, rows n = some d →
    d.kind = .Constructor parent cparams fields → fields.val ≤ 2 ^ 32
  reservedSafe : ∀ n d text, rows n = some d → arenaCell ev.names n.val = some text → text ∈ reservedTexts →
    d.unsafe_ = false ∧ d.«partial» = false
  reservedNamed : ∀ text n, text ∈ reservedTexts → synthetic.resolve ev ctx text = ok (some n) →
    arenaCell ev.names n.val = some text
  rowsNamed : ∀ n d, rows n = some d → n.val < arenaLen ev.names
  namesWF : InMemoryArenaWF ev.names
  quotKind : ∀ n d q, rows n = some d → d.kind = .Quot q → ∃ x, StdModel.strOfString q = ok x

/-- The number of resolutions stored in a synthetic checking context. -/
abbrev spellingSlotCount : Usize :=
  (fun {n : Usize} (_ : Array Str n) => n) synthetic.SPELLINGS

/-- Each known constant's slot with the name it resolves (`nbe::Known::resolved`). -/
def knownSlots (k : nbe.Known) : List (Option U32 × Str) :=
  [(k.nat, toStr "Nat"), (k.nat_zero, toStr "Nat.zero"), (k.nat_succ, toStr "Nat.succ"),
   (k.string, toStr "String"), (k.string_of_list, toStr "String.ofList"), (k.char_, toStr "Char"),
   (k.char_of_nat, toStr "Char.ofNat"), (k.list, toStr "List"), (k.list_nil, toStr "List.nil"),
   (k.list_cons, toStr "List.cons"), (k.bool_true, toStr "Bool.true"),
   (k.bool_false, toStr "Bool.false")]

/-- Every known constant is what its name resolves to. -/
def KnownOK (ev : env.Environment) (ctx : synthetic.Context) (known : nbe.Known) : Prop :=
  ∀ slot text, (slot, text) ∈ knownSlots known → synthetic.resolve ev ctx text = ok slot

/-- Every index read of `a` answers the same in `b`. -/
def IndexExtends {α : Type} (a b : verified_arena.Arena α) : Prop :=
  ∀ i x, verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i = ok x →
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index b i = ok x

theorem IndexExtends.refl {α : Type} (a : verified_arena.Arena α) : IndexExtends a a := fun _ _ h => h

end Layered.Check
