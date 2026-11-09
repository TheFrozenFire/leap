import Proof.Nbe.PrefixContracts
import Proof.Nbe.TypingBodies

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- A level callback preserves the common local prefix of a captured type and its argument. -/
def ValueBinderLevelPrefixContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.V →
      Result (core.result.Result U32 nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self p x out, f self p x = ok out → ∀ G Δ P X,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p P →
    ReadsVal (Rd.ofEngine names self) x X → P.Below Δ.depth → X.Below Δ.depth →
    G.UsableVal Δ p → G.UsableVal Δ x → MemoPrefixes W (Rd.ofEngine names self) →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → P.LocalPrefix W n → X.LocalPrefix W n →
      StatePrefixPost W names n self out (fun _ _ => True)

/-- The type-level binder callback composes instantiation and recursive level footprints. -/
theorem type_level_closure_closure_prefix_body {W names fs} (ih : CoreSpec W names fs)
    (instantiate : Value2PrefixContract W names (Proof.Core.instantiate fs))
    (level : LevelPrefixContract W names (Proof.Core.type_level fs)) :
    ValueBinderLevelPrefixContract W names (fun self p x =>
      Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once
        (Proof.Core.body fs) p (self, x)) := by
  intro self p x out call G Δ P X inv hp hx bp bx up ux memos n prefixes within argWithin
  dsimp only [Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once,
    Proof.Core.body] at call
  obtain ⟨⟨r, en⟩, instantiated, call⟩ := bind_eq_ok call
  obtain ⟨⟨foot, prefixes1, result⟩, memos1⟩ :=
    instantiate self p x _ instantiated G Δ P X inv hp hx bp bx up ux memos n prefixes within argWithin
  cases r with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨foot, prefixes1, memos1, fun _ _ => trivial⟩
  | Ok b =>
    obtain ⟨G1, Δ1, hg1, hf1, inv1, growth1, result1⟩ :=
      ih.instantiate self p x _ instantiated G Δ P X inv hp hx bp bx up ux
    obtain ⟨B, hB, scopeB, usableB, _⟩ := result1 b rfl
    obtain ⟨B', hB', bounded⟩ := result b rfl
    cases Reads.functional hB' hB
    obtain ⟨foot2, prefixes2, memos2, result2⟩ := level en b out call G1 Δ1 B inv1 hB
      (scopeB _ ⟨hf1.depth ▸ bp, hf1.depth ▸ bx⟩)
      (usableB _ (hf1.allows (LocalOrigin.join_allows up ux))) memos1 n prefixes1 bounded
    exact ⟨foot.trans foot2, prefixes2, memos2, result2⟩

/-- The checked lambda-type binder callback composes instantiation, full typing and sort footprints. -/
theorem checked_type_closure_closure_2_prefix_body {W names fs} (ih : CoreSpec W names fs)
    (instantiate : Value2PrefixContract W names (Proof.Core.instantiate fs))
    (checked : ValuePrefixContract W names (Proof.Core.checked_type fs))
    (sort : LevelPrefixContract W names (Proof.Core.sort_level fs)) :
    ValueBinderLevelPrefixContract W names (fun self p x =>
      Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once
        (Proof.Core.body fs) p (self, x)) := by
  intro self p x out call G Δ P X inv hp hx bp bx up ux memos n prefixes within argWithin
  dsimp only [Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once,
    Proof.Core.body] at call
  obtain ⟨⟨r, en⟩, instantiated, call⟩ := bind_eq_ok call
  obtain ⟨⟨foot, prefixes1, result⟩, memos1⟩ :=
    instantiate self p x _ instantiated G Δ P X inv hp hx bp bx up ux memos n prefixes within argWithin
  cases r with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨foot, prefixes1, memos1, fun _ _ => trivial⟩
  | Ok b =>
    obtain ⟨G1, Δ1, hg1, hf1, inv1, growth1, result1⟩ :=
      ih.instantiate self p x _ instantiated G Δ P X inv hp hx bp bx up ux
    obtain ⟨B, hB, scopeB, usableB, _⟩ := result1 b rfl
    obtain ⟨B', hB', boundedB⟩ := result b rfl
    cases Reads.functional hB' hB
    have belowB := scopeB _ ⟨hf1.depth ▸ bp, hf1.depth ▸ bx⟩
    have useB := usableB _ (hf1.allows (LocalOrigin.join_allows up ux))
    obtain ⟨⟨r2, en2⟩, typed, call⟩ := bind_eq_ok call
    obtain ⟨⟨foot2, prefixes2, result2⟩, memos2⟩ :=
      checked en b _ typed G1 Δ1 B inv1 hB belowB useB memos1 n prefixes1 boundedB
    cases r2 with
    | Err err =>
      cases Result.ok_injective call
      exact ⟨foot.trans foot2, prefixes2, memos2, fun _ _ => trivial⟩
    | Ok t =>
      obtain ⟨G2, Δ2, hg2, hf2, inv2, growth2, resultT⟩ :=
        (ih.checked_type.exact) en b _ typed G1 Δ1 B inv1 hB belowB useB
      obtain ⟨T, hT, scopeT, usableT, _⟩ := resultT t rfl
      obtain ⟨T', hT', boundedT⟩ := result2 t rfl
      cases Reads.functional hT' hT
      obtain ⟨foot3, prefixes3, memos3, result3⟩ := sort en2 t out call G2 Δ2 T inv2 hT
        (scopeT _ (hf2.depth ▸ belowB)) (usableT _ (hf2.allows useB)) memos2 n prefixes2 boundedT
      exact ⟨(foot.trans foot2).trans foot3, prefixes3, memos3, result3⟩

end Kernel.Proof.Nbe
