import Proof.Native.LoaderRefinement
import Proof.Native.FixedJsonCertificates

open Aeneas Aeneas.Std Result ConLeche
namespace Kernel.Proof.Native
open Spec Reader

/-- A returning parser unwrap identifies the exact successful parser result. -/
theorem parser_unwrap_success {α : Type} {result : core.result.Result α error_ast.Error} {value}
    (h : core.result.Result.unwrap error_ast.Error.Insts.CoreFmtDebug result = ok value) :
    result = .Ok value := by
  cases result with
  | Err error => simp [core.result.Result.unwrap] at h
  | Ok out => cases Result.ok_injective h; rfl

/-- Pushing a package member preserves its complete ordered structural reading. -/
theorem package_member_push {e : env.Environment} {before after : alloc.vec.Vec U32}
    {names : List Name} {id nm}
    (ht : List.Forall₂ (CNameReads e) before.val names) (hn : CNameReads e id nm)
    (h : alloc.vec.Vec.push before id = ok after) :
    List.Forall₂ (CNameReads e) after.val (names ++ [nm]) := by
  rw [Levels.vec_push_val h]
  have append : ∀ {xs ys}, List.Forall₂ (CNameReads e) xs ys →
      List.Forall₂ (CNameReads e) (xs ++ [id]) (ys ++ [nm]) := by
    intro xs ys hr
    induction hr with
    | nil => exact .cons hn .nil
    | cons head _ ih => exact .cons head ih
  exact append ht

/-- The complete successful group loop refines every inserted package member,
retaining all outside groups and their exact private enumeration. -/
theorem package_group_reads {e : env.Environment}
    {before after : std.collections.hash.map.HashMap U32 (alloc.vec.Vec U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {groups names} {members : alloc.vec.Vec U32} {iter}
    (hw : NamesCoherent e) (ht : GroupMapReads e before.contents groups)
    (hm : List.Forall₂ (CNameReads e) members.val names)
    (hi : SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
      alloc.alloc.Global members = ok iter)
    (h : native.Reference.record_loop3 iter before members = ok after) :
    GroupMapReads e after.contents
      (names.foldl (fun groups key => insertGroupReading groups key names) groups) := by
  simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
    core.slice.Slice.iter] at hi
  cases Result.ok_injective hi
  rw [reference_group_loop_contents members _ _ _ h]
  simp only [List.drop_zero]
  exact ht.updates (fun a b nm ha hb => by
    obtain ⟨A, hA, heA⟩ := ha
    obtain ⟨B, hB, heB⟩ := hb
    exact hw.namesInjective _ _ _ _ hA hB (heA.symm.trans heB)) hm hm

end Kernel.Proof.Native
