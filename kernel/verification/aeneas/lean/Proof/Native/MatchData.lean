module

public import Proof.Spec.Read
public import Proof.Reader.NameLookup

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native

/-- The logical keys in a matcher memo set, independently of hash-table layout. -/
def cacheKeys (s : std.collections.hash.set.HashSet K S A) : List K :=
  s.map.contents.entries.map Prod.fst

/-- The generated matcher starts each declaration with independent empty
expression and level memos and that declaration's two universe-binder lists. -/
def declarationMatcher (t : term.Terms) (e : env.Environment) (r : native.Reference)
    (a b : env.Decl) (hs : std.collections.hash.set.HashSet (U32 × U32)
      rustc_hash.FxBuildHasher alloc.alloc.Global) : native.Match :=
  {actual := t, env := e, reference := r, dependencies := alloc.vec.Vec.new U32,
   expressions := hs, levels := hs, params := a.params.deref, reference_params := b.params.deref}

/-- A successful declaration comparison records its exact map lookups,
universe arity, safety checks, and type and kind comparisons. -/
def DeclarationCheck (t : term.Terms) (e : env.Environment) (r : native.Reference)
    (n : U32) (out : native.Match) : Prop :=
  ∃ (actualId : U32) (actual expected : env.Decl)
    (memo : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global)
    (typed : native.Match) (display : alloc.sync.Arc Str),
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index r.input.env.names
      (UScalar.cast .Usize n) = ok display ∧
    Reader.displayLookup e display = ok (some actualId) ∧
    r.declarations.contents.lookup n = some expected ∧
    Spec.lookupDecl e actualId = ok (some actual) ∧ cacheKeys memo = [] ∧
    actual.params.val.length = expected.params.val.length ∧
    actual.unsafe_ = false ∧ actual.partial = false ∧
    native.Match.name (declarationMatcher t e r actual expected memo) actualId n = ok true ∧
    native.Match.expr (declarationMatcher t e r actual expected memo)
      actual.ty expected.ty = ok (true, typed) ∧
    native.Match.kind typed actual.kind expected.kind = ok (true, out)


/-- A finite set of checked declarations, closed under every dependency
recorded by their comparisons and every member of their loader groups. -/
def CheckedPackage (t : term.Terms) (e : env.Environment) (r : native.Reference)
    (members : List U32) : Prop :=
  ∀ n ∈ members, ∃ out, DeclarationCheck t e r n out ∧
    (∀ k ∈ out.dependencies.val, k ∈ members) ∧
    (∀ group, r.group.contents.lookup n = some group → ∀ k ∈ group.val, k ∈ members)

end Kernel.Proof.Native
