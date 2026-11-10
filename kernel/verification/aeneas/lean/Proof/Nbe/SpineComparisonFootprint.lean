import Proof.Nbe.ConvActionFootprint
import Proof.Nbe.SpinePairs
import Proof.Nbe.SignatureFootprint

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxSynthPendingDepth 256
set_option synthInstance.maxSize 1000000000000000
set_option maxHeartbeats 2000000

/-- Both sides of every retained elimination pair fit the common local prefix. -/
def ElimPairsPrefix (W : World) (n : Nat) (codes : List (CElim × CElim)) : Prop :=
  ∀ p ∈ codes, CElim.LocalPrefixAll W n [p.1] ∧ CElim.LocalPrefixAll W n [p.2]

/-- The engine returned by an ordinary spine-comparison loop. -/
def convSpinesEngine : Sum nbe.Engine (core.result.Result Bool nbe.Failure × nbe.Engine) → nbe.Engine
  | .inl en => en
  | .inr p => p.2

/-- The collected-spine loop bounds its state by the prefixes of its remaining pairs. -/
def ConvSpinesLoopFootprint (W : World) (names : verified_arena.Arena env.NameKey)
    (f : core.iter.adapters.rev.Rev (core.slice.iter.Iter SpinePair) → nbe.Engine → nbe.V → nbe.V →
      U32 → U32 → U64 → SpinePairs → U32 → U32 → Slice SpinePair → env.Environment →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment →
      Result (Sum nbe.Engine (core.result.Result Bool nbe.Failure × nbe.Engine))) : Prop :=
  ∀ iter self x y sx sy ignored pairs sx1 sy1 slice env nodes metadata env1 out,
    f iter self x y sx sy ignored pairs sx1 sy1 slice env nodes metadata env1 = ok out →
    ∀ G Δ codes key o, Inv W G Δ names self → key Δ.depth → o.Allows Δ →
      ElimPairsIn (Rd.ofEngine names self) G key o (iter.iter.slice.val.drop iter.iter.i).reverse codes →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → ElimPairsPrefix W n codes →
      LocalFootprint n self (convSpinesEngine out) ∧
        StorePrefixInv W (Rd.ofEngine names (convSpinesEngine out))

/-- Every generated comparison of a retained pair preserves the pairs' common prefix. -/
theorem conv_spines_loop1_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (conv : Scalar2FootprintContract W names (Proof.Core.conv fs))
    (loop : ConvSpinesLoopFootprint W names (Proof.Core.conv_spines_loop1 fs)) :
    ConvSpinesLoopFootprint W names (Proof.Core.conv_spines_loop1 (Proof.Core.body fs)) := by
  intro iter self x y sx sy ignored pairs sx1 sy1 slice env nodes metadata env1 out call
    G Δ codes key o inv hk ho reads n prefixes within
  dsimp only [Proof.Core.conv_spines_loop1, Proof.Core.body] at call
  obtain ⟨⟨next, iter'⟩, stepped, call⟩ := bind_eq_ok call
  have remaining := reverse_next_remaining stepped
  cases next with
  | none =>
    cases Result.ok_injective call
    exact ⟨.refl _ _, prefixes⟩
  | some pair =>
    rw [remaining] at reads
    cases reads with
    | @cons pair code ps tail head tailReads =>
      obtain ⟨pos, ex, ey⟩ := pair
      obtain ⟨cx, cy⟩ := code
      obtain ⟨hcx, hcy, bcx, bcy, ux, uy⟩ := head
      have headPrefix := within (cx, cy) (by simp)
      have tailPrefix : ElimPairsPrefix W n tail := fun p hp => within p (by simp [hp])
      have recurse : ∀ en G1 Δ1, GhostExtends G G1 (Rd.ofEngine names self) →
          FrameGrows Δ Δ1 → Inv W G1 Δ1 names en →
          EngineExtends G G1 (Rd.ofEngine names self) (Rd.ofEngine names en) →
          LocalFootprint n self en → StorePrefixInv W (Rd.ofEngine names en) →
          Proof.Core.conv_spines_loop1 fs iter' en x y sx sy ignored pairs sx1 sy1 slice env nodes metadata env1 = ok out →
          LocalFootprint n self (convSpinesEngine out) ∧
            StorePrefixInv W (Rd.ofEngine names (convSpinesEngine out)) := by
        intro en G1 Δ1 ghost frame inv1 growth foot prefixes1 called
        obtain ⟨foot2, prefixes2⟩ := loop iter' en x y sx sy ignored pairs sx1 sy1 slice env nodes metadata env1 out called
          G1 Δ1 tail key o inv1 (frame.depth ▸ hk) (frame.allows ho)
          (ElimPairsIn.grow tailReads growth.toStoreExtends ghost) n prefixes1 tailPrefix
        cases out <;> exact ⟨foot.trans foot2, prefixes2⟩
      cases ex with
      | App ax =>
        cases hcx with
        | app ha =>
          cases ey with
          | Proj m i =>
            repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
            cases Result.ok_injective call
            exact ⟨.refl _ _, prefixes⟩
          | App ay =>
            cases hcy with
            | app hb =>
              repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
              obtain ⟨⟨r, en⟩, compared, call⟩ := bind_eq_ok call
              obtain ⟨foot, prefixes1⟩ := conv self ax ay _ compared G Δ _ _ inv ha hb
                (bcx _ hk).1 (bcy _ hk).1 (ux ax rfl _ ho) (uy ay rfl _ ho) n prefixes
                headPrefix.1.1 headPrefix.2.1
              obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, _⟩ := ih.conv self ax ay _ compared G Δ _ _ inv ha hb
                (bcx _ hk).1 (bcy _ hk).1 (ux ax rfl _ ho) (uy ay rfl _ ho)
              cases r with
              | Err err =>
                repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
                cases Result.ok_injective call
                exact ⟨foot, prefixes1⟩
              | Ok same =>
                repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
                split at call
                · repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
                  exact recurse en G1 Δ1 ghost1 frame1 inv1 growth1 foot prefixes1 call
                · repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
                  cases Result.ok_injective call
                  exact ⟨foot, prefixes1⟩
      | Proj m i =>
        cases hcx
        cases ey with
        | App ay =>
          repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
          cases Result.ok_injective call
          exact ⟨.refl _ _, prefixes⟩
        | Proj k j =>
          cases hcy
          repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
          split at call
          · repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
            exact recurse self G Δ (.refl _ _) (.refl _) inv (.refl _) (.refl _ _) prefixes call
          · repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
            cases Result.ok_injective call
            exact ⟨.refl _ _, prefixes⟩

/-- Collected-spine footprint clauses persist at limits of approximation chains. -/
theorem convSpinesLoopFootprint_admissible (W : World) (names : verified_arena.Arena env.NameKey) :
    Lean.Order.admissible (fun fs => ConvSpinesLoopFootprint W names (Proof.Core.conv_spines_loop1 fs)) := by
  exact Proof.Core.conv_spines_loop1.admissible (ConvSpinesLoopFootprint W names)
    (by unfold ConvSpinesLoopFootprint; admissible_ok_imp)

end Kernel.Proof.Nbe
