import Proof.Native.BuiltinValidatedTypes
import Proof.Nbe.ValidatedSignatures
import Proof.Nbe.StoredSyntax
import Proof.Reader.NameCoherence

open Aeneas Aeneas.Std Kernel.Proof.Spec ConLeche
namespace Kernel.Proof.Native
open Nbe

/-- A constant reading with no universe arguments exposes its structural
name and the empty raw universe vector independently of the local assignment. -/
theorem builtin_constant_source_shape {t environment locals handle nm}
    (reading : ExprReads t environment locals handle (.const nm [])) :
    ∃ raw args, (arenaData t.scope.nodes)[handle.val]? = some (.Const raw args) ∧
      CNameReads environment raw nm ∧ universeIds args = [] := by
  generalize expressionEq : Expr.const nm [] = expression at reading
  cases reading <;> simp only [Expr.const.injEq, reduceCtorEq] at expressionEq
  case const named universes slot =>
    rename_i raw args sourceName levels
    obtain ⟨nameEq, levelsEq⟩ := expressionEq
    have empty : universeIds args = [] := by
      have length := universes.length_eq
      rw [← levelsEq] at length
      exact List.eq_nil_of_length_eq_zero length
    exact ⟨_, _, slot, ⟨_, named, nameEq⟩, empty⟩

/-- An installed successor type's exact source reading exposes the raw Π and
both known-Nat constants required by `NatSuccSignature`. The node lookup and
name-interner invariants connect the source certificate to the current world. -/
theorem builtin_nat_succ_world_shape {W : World} {locals ty nat}
    (nodes : W.SyntaxStored)
    (names : Levels.NamesInjective W.environment.name_keys)
    (knownNat : W.Known W.known.nat nat)
    (namedNat : CNameReads W.environment nat (.str .anonymous "Nat"))
    (signature : ExprReads W.terms W.environment locals ty
      (.forallE (.const (.str .anonymous "Nat") []) (.const (.str .anonymous "Nat") []))) :
    ∃ domain body domainArgs bodyArgs, W.Known W.known.nat nat ∧
      W.node ty = some (.Pi domain body) ∧
      W.node domain = some (.Const nat domainArgs) ∧ W.args domainArgs = some [] ∧
      W.node body = some (.Const nat bodyArgs) ∧ W.args bodyArgs = some [] := by
  cases signature with
  | pi node domain body =>
    rename_i a b
    obtain ⟨domainName, domainArgs, domainNode, domainNamed, domainEmpty⟩ :=
      builtin_constant_source_shape domain
    obtain ⟨bodyName, bodyArgs, bodyNode, bodyNamed, bodyEmpty⟩ :=
      builtin_constant_source_shape body
    obtain ⟨natName, natRead, natEq⟩ := namedNat
    obtain ⟨domainSource, domainRead, domainEq⟩ := domainNamed
    obtain ⟨bodySource, bodyRead, bodyEq⟩ := bodyNamed
    have domainSame : domainName = nat :=
      names _ _ _ _ domainRead natRead (domainEq.symm.trans natEq)
    have bodySame : bodyName = nat :=
      names _ _ _ _ bodyRead natRead (bodyEq.symm.trans natEq)
    subst domainName
    subst bodyName
    refine ⟨a, b, domainArgs, bodyArgs, knownNat, ?_, ?_, ?_, ?_, ?_⟩
    · rw [nodes _]; exact node
    · rw [nodes _]; exact domainNode
    · simp [World.args, domainEmpty]
    · rw [nodes _]; exact bodyNode
    · simp [World.args, bodyEmpty]


/-- Exact installed successor readings supply the constructor-gated interface
used by substitution. The world may retain an arbitrary local assignment:
closed constant and Π readings do not inspect it. -/
theorem natSuccSignature_of_readings {W : World} {locals nat}
    (nodes : W.SyntaxStored)
    (names : Levels.NamesInjective W.environment.name_keys)
    (knownNat : W.Known W.known.nat nat)
    (namedNat : CNameReads W.environment nat (.str .anonymous "Nat"))
    (signatures : ∀ n declaration, W.known.nat_succ = some n →
      W.decl n = some declaration → W.cls n = .Constructor →
      ExprReads W.terms W.environment locals declaration.ty
        (.forallE (.const (.str .anonymous "Nat") [])
          (.const (.str .anonymous "Nat") []))) : NatSuccSignature W := by
  intro n declaration known declared constructor
  exact ⟨nat, builtin_nat_succ_world_shape nodes names knownNat namedNat
    (signatures n declaration known declared constructor)⟩

/-- Atomic reserved signatures restrict to their closed committed reading and
persist into the current world through append-only term and name growth.
The nonaxiom gate is the validator's actual signature-check gate. -/
theorem builtin_atomic_world_reading_of_committed_validation
    {W : World} {before after : term.Terms} {environment declaration locals expression}
    (atom : AtomicSignature)
    (invariant : Terms.StoreInvariant before environment locals)
    (names : Levels.NamesInjective environment.name_keys)
    (display : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index environment.names
      (UScalar.cast .Usize declaration.name) = Aeneas.Std.Result.ok (toStr atom.spelling))
    (gate : declaration.kind ≠ .Axiom)
    (dependencies : ∀ target, atom.parent = some target → ∃ handle,
      Reader.displayLookup environment (toStr target) = Aeneas.Std.Result.ok (some handle) ∧
        CNameReads environment handle (.str .anonymous target))
    (accepted : builtins.validate before environment declaration =
      Aeneas.Std.Result.ok (.Ok (), after))
    (committed : ExprReads before environment noLocals declaration.ty expression)
    (currentGrowth : ReadingExtends before W.terms environment W.environment) :
    ExprReads W.terms W.environment noLocals declaration.ty atom.expression := by
  have validated := builtin_validated_atomic atom invariant names display gate dependencies accepted
  exact (builtin_closed_signature_restrict committed validated.1 validated.2).mono currentGrowth

/-- Validation fixes the committed successor type before scratch syntax is
rewound. Transport to the current world needs only the committed store's
surviving readings, independently of the temporary expected-type nodes. -/
theorem builtin_nat_succ_world_shape_of_committed_validation
    {W : World} {before after : term.Terms} {environment declaration locals nat parent params fields expression}
    (invariant : Terms.StoreInvariant before environment locals)
    (sourceNames : Levels.NamesInjective environment.name_keys)
    (display : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index environment.names
      (UScalar.cast .Usize declaration.name) = Aeneas.Std.Result.ok (toStr "Nat.succ"))
    (constructor : declaration.kind = .Constructor parent params fields)
    (lookup : Reader.displayLookup environment (toStr "Nat") = Aeneas.Std.Result.ok (some nat))
    (named : CNameReads environment nat (.str .anonymous "Nat"))
    (accepted : builtins.validate before environment declaration =
      Aeneas.Std.Result.ok (.Ok (), after))
    (committed : ExprReads before environment noLocals declaration.ty expression)
    (currentGrowth : ReadingExtends before W.terms environment W.environment)
    (nodes : W.SyntaxStored)
    (names : Levels.NamesInjective W.environment.name_keys)
    (knownNat : W.Known W.known.nat nat) :
    ∃ domain body domainArgs bodyArgs, W.Known W.known.nat nat ∧
      W.node declaration.ty = some (.Pi domain body) ∧
      W.node domain = some (.Const nat domainArgs) ∧ W.args domainArgs = some [] ∧
      W.node body = some (.Const nat bodyArgs) ∧ W.args bodyArgs = some [] := by
  have validated := builtin_validated_nat_succ invariant sourceNames display constructor lookup named accepted
  have source := builtin_closed_signature_restrict committed validated.1 validated.2
  exact builtin_nat_succ_world_shape nodes names knownNat (named.mono currentGrowth) (source.mono currentGrowth)

end Kernel.Proof.Native
