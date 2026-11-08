import Proof.Native.DeclarationReading
import Proof.Reader.NameCoherence

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Native

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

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
    e.name_map.contents.lookup display = some actualId ∧
    r.declarations.contents.lookup n = some expected ∧
    Spec.lookupDecl e actualId = ok (some actual) ∧ cacheKeys memo = [] ∧
    actual.params.val.length = expected.params.val.length ∧
    actual.unsafe_ = false ∧ actual.partial = false ∧
    native.Match.name (declarationMatcher t e r actual expected memo) actualId n = ok true ∧
    native.Match.expr (declarationMatcher t e r actual expected memo)
      actual.ty expected.ty = ok (true, typed) ∧
    native.Match.kind typed actual.kind expected.kind = ok (true, out)

/-- A package traversal's complete finite sequence of worklist transitions.
Every first visit checks a declaration and appends all generated dependencies
and all members of its loader group before continuing. -/
inductive PackageTrace (t : term.Terms) (e : env.Environment) (r : native.Reference) :
    alloc.vec.Vec U32 → std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher
      alloc.alloc.Global → Prop
  | done {todo seen} : todo.val = [] → PackageTrace t e r todo seen
  | seen {todo rest seen seen' n} :
      alloc.vec.Vec.pop alloc.alloc.Global todo = ok (some n, rest) →
      std.collections.hash.set.HashSet.insert core.cmp.EqU32 U32.Insts.CoreHashHash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher seen n = ok (false, seen') →
      PackageTrace t e r rest seen' → PackageTrace t e r todo seen
  | checked {todo rest seen seen' n out extended next} :
      alloc.vec.Vec.pop alloc.alloc.Global todo = ok (some n, rest) →
      std.collections.hash.set.HashSet.insert core.cmp.EqU32 U32.Insts.CoreHashHash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher seen n = ok (true, seen') →
      DeclarationCheck t e r n out →
      alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend alloc.alloc.Global
        (core.iter.traits.collect.IntoIteratorVec U32) rest out.dependencies = ok extended →
      (r.group.contents.lookup n = none ∧ next = extended ∨
        ∃ group, r.group.contents.lookup n = some group ∧
          alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend alloc.alloc.Global
            core.marker.CopyU32
            (SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter U32 alloc.alloc.Global)
            extended group = ok next) →
      PackageTrace t e r next seen' → PackageTrace t e r todo seen

/-- The fresh hash sets used by generated declaration comparisons have no
logical keys, independently of their capacity representation. -/
theorem default_cache_empty {K : Type} {hs : std.collections.hash.set.HashSet K
    rustc_hash.FxBuildHasher alloc.alloc.Global}
    (h : std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default K
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = ok hs) : cacheKeys hs = [] := by
  simp [std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default] at h
  cases h
  rfl

private theorem result_if_cases {α : Type} {c : Prop} [Decidable c]
    {left right : Result α} {v : α} (h : (if c then left else right) = ok v) :
    (c ∧ left = ok v) ∨ (¬c ∧ right = ok v) := by
  by_cases hc : c <;> simp_all

open Lean Elab Tactic in
/-- Decompose the successful equations of a generated package computation,
including its intermediate sum-valued computations. -/
syntax "package_decompose " ident : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| package_decompose $h:ident) => withMainContext do
    let saved ← saveState
    let mut normalized := false
    try
      evalTactic (← `(tactic| first
        | dsimp! (config := {zeta := true, iota := true, proj := true}) only at $h:ident
        | simp only [lift, bind_ok, Aeneas.Std.bind_assoc, alloc.sync.Arc.deref] at $h:ident))
      normalized := true
    catch _ => saved.restore
    if normalized then
      evalTactic (← `(tactic| package_decompose $h))
      return
    let fvar ← getFVarId h
    let lhs := (← inferType (mkFVar fvar)).getAppArgs[1]!
    if lhs.isAppOf ``ite then
      evalTactic (← `(tactic| (
        have step := result_if_cases $h
        clear $h
        rcases step with ⟨hcase, $h:ident⟩ | ⟨hcase, $h:ident⟩ <;> package_decompose $h)))
      return
    if lhs.isAppOf ``Aeneas.Std.bind || lhs.isAppOf ``Bind.bind then
      let call := lhs.getAppArgs[lhs.getAppArgs.size - 2]!
      let out := mkIdent `packageOut
      let typed := mkIdent `packageTyped
      let memo := mkIdent `packageMemo
      let hkind := mkIdent `packageKind
      let htype := mkIdent `packageType
      let hname := mkIdent `packageName
      let hmemo := mkIdent `packageEmpty
      let group := mkIdent `packageGroup
      let hgroup := mkIdent `packageGroupLookup
      let yes := mkIdent `packageYes
      if call.isAppOf ``native.Match.expr then
        evalTactic (← `(tactic| (
          have step := bind_eq_ok $h
          clear $h
          obtain ⟨⟨$yes:ident, $typed:ident⟩, $htype:ident, $h:ident⟩ := step
          cases $yes:ident <;> package_decompose $h)))
      else if call.isAppOf ``native.Match.kind then
        evalTactic (← `(tactic| (
          have step := bind_eq_ok $h
          clear $h
          obtain ⟨⟨$yes:ident, $out:ident⟩, $hkind:ident, $h:ident⟩ := step
          cases $yes:ident <;> package_decompose $h)))
      else if call.isAppOf ``native.Match.name then
        evalTactic (← `(tactic| (
          have step := bind_eq_ok $h
          clear $h
          obtain ⟨$yes:ident, $hname:ident, $h:ident⟩ := step
          cases $yes:ident <;> package_decompose $h)))
      else if call.isAppOf ``std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default then
        evalTactic (← `(tactic| (
          have step := bind_eq_ok $h
          clear $h
          obtain ⟨$memo:ident, $hmemo:ident, $h:ident⟩ := step
          package_decompose $h)))
      else if call.isAppOf ``std.collections.hash.map.HashMap.get then
        evalTactic (← `(tactic| (
          have step := bind_eq_ok $h
          clear $h
          obtain ⟨option, $hgroup:ident, $h:ident⟩ := step
          rcases option with _ | $group:ident <;> package_decompose $h)))
      else
        evalTactic (← `(tactic| (
          have step := bind_eq_ok $h
          clear $h
          obtain ⟨value, hcall, $h:ident⟩ := step
          package_decompose hcall
          all_goals package_decompose $h)))
      return
    if lhs.isAppOf ``Result.ok then
      evalTactic (← `(tactic| cases Result.ok_injective $h))
      return
    if ← isMatcherApp lhs then
      evalTactic (← `(tactic| split at $h:ident <;> package_decompose $h))
      return

/-- Every successful generated package traversal has a finite trace containing
all declaration checks, dependency appends, group appends and visited-set hits. -/
theorem matches_loop_trace : ∀ todo r t e nm root seen,
    native.matches_loop todo r t e nm root seen = ok (Sum.inl ()) →
      PackageTrace t e r todo seen := by
  partial_induct native.matches_loop
  intro rec ih todo r t e nm root seen h
  dsimp only at h
  have step := bind_eq_ok h
  clear h
  obtain ⟨⟨item, rest⟩, hp, h⟩ := step
  cases item with
  | none =>
    apply PackageTrace.done
    simp only [alloc.vec.Vec.pop, Result.ok.injEq, Prod.mk.injEq] at hp
    exact List.getLast?_eq_none_iff.mp hp.1
  | some n =>
    have step := bind_eq_ok h
    clear h
    obtain ⟨⟨fresh, seen'⟩, hins, h⟩ := step
    cases fresh with
    | false =>
      try simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact .seen hp hins (ih _ _ _ _ _ _ _ h)
    | true =>
      try simp only [↓reduceIte] at h
      have step := bind_eq_ok h
      clear h
      obtain ⟨expectedOpt, he, h⟩ := step
      cases expectedOpt with
      | none => simp at h
      | some expected =>
        dsimp! only at h
        simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at h
        have step := bind_eq_ok h
        clear h
        obtain ⟨display, hd, h⟩ := step
        have step := bind_eq_ok h
        clear h
        obtain ⟨actualIdOpt, hi, h⟩ := step
        cases actualIdOpt with
        | none => simp at h
        | some actualId =>
          dsimp! only at h
          simp only [Aeneas.Std.bind_assoc] at h
          have step := bind_eq_ok h
          clear h
          obtain ⟨actualOpt, ha, h⟩ := step
          cases actualOpt with
          | none => simp at h
          | some actual =>
            package_decompose h
            all_goals try simp_all only [Result.ok.injEq, Prod.mk.injEq]
            all_goals subst_vars
            all_goals first
            | contradiction
            | (simp_all; done)
            | (have tail := ih _ _ _ _ _ _ _ (by assumption)
               apply PackageTrace.checked (out := packageOut) hp hins
               · unfold DeclarationCheck
                 refine ⟨actualId, actual, expected, packageMemo, packageTyped, display, hd, ?_, ?_, ha, ?_, ?_, ?_, ?_, packageName, packageType, packageKind⟩
                 · exact Result.ok_injective ((Terms.map_get_lookup Reader.display_eq_spec _ _).symm.trans hi)
                 · exact Result.ok_injective ((Terms.map_get_lookup Terms.u32_eq_spec _ _).symm.trans he)
                 · exact default_cache_empty packageEmpty
                 · scalar_tac
                 · simpa only [Bool.not_eq_true] using (by assumption : ¬ actual.unsafe_ = true)
                 · simpa only [Bool.not_eq_true] using (by assumption : ¬ actual.partial = true)
               · assumption
               · first
                 | (left; constructor
                    · exact Result.ok_injective ((Terms.map_get_lookup Terms.u32_eq_spec _ _).symm.trans (by assumption))
                    · rfl)
                 | (right; refine ⟨packageGroup, ?_, ?_⟩
                    · exact Result.ok_injective ((Terms.map_get_lookup Terms.u32_eq_spec _ _).symm.trans (by assumption))
                    · assumption)
               · exact tail)

end Kernel.Proof.Native
