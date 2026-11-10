import Proof.Nbe.SemanticReading

open Aeneas Aeneas.Std Aeneas.Data.ListN

namespace Kernel.Proof.Nbe.Storage

/-! # Concrete stored terms

Term storage and environments holding given node and level lists and nothing
else, for readings of small fixed worlds. -/

theorem small_le_usize {n : Nat} (h : n ≤ 4294967295) : n ≤ Usize.max := by
  rcases Usize.bounds_eq with h' | h' <;> rw [h'] <;>
    simp [U32.max, U64.max, U32.numBits, U64.numBits, UScalarTy.numBits] <;> omega

def vec {T : Type} (l : List T) (h : l.length ≤ 4294967295) : alloc.vec.Vec T :=
  ⟨⟨l.length, ListN.fromList l, small_le_usize h⟩⟩

theorem vec_val {T : Type} (l : List T) (h) : (vec l h).val = l := by
  simp [vec, alloc.vec.Vec.val, Slice.val, ListN.from_to_inverse]

def emptyMap {K W S A : Type} : std.collections.hash.map.HashMap K W S A :=
  ⟨⟨[], List.nodup_nil⟩, 0#usize, by simp⟩

def emptyStorageMap {K W : Type} : storage.Map K W :=
  ⟨none, emptyMap, ⟨emptyMap⟩, 0#usize, none⟩

def arena {T : Type} (l : List T) (h : l.length ≤ 4294967295) : verified_arena.Arena T :=
  ⟨⟨vec l h, alloc.vec.Vec.len (vec l h), none⟩, vec [] (by simp), false⟩

theorem arena_data {T : Type} (l : List T) (h) : Spec.arenaData (arena l h) = l := by
  simp only [Spec.arenaData, Spec.baseData, arena, alloc.sync.Arc.deref]
  rw [vec_val, vec_val]
  simp

def emptyCache : verified_cache.Cache := ⟨emptyMap⟩

/-- Term storage of the given nodes and levels. -/
def terms (nodes : List expr_ast.Node) (levels : List level_ast.Univ)
    (hn : nodes.length ≤ 4294967295) (hl : levels.length ≤ 4294967295) : term.Terms where
  scope := ⟨arena nodes hn, arena [] (by simp), ⟨emptyStorageMap, emptyMap, false⟩, emptyCache, emptyCache,
    emptyCache, emptyCache, vec [] (by simp), 0#usize⟩
  u := ⟨arena levels hl, ⟨emptyStorageMap, emptyMap, false⟩⟩
  instantiated := emptyMap
  instance_params := vec [] (by simp)
  instance_levels := vec [] (by simp)

theorem terms_nodes (nodes levels hn hl) :
    Spec.arenaData (terms nodes levels hn hl).scope.nodes = nodes := arena_data _ _

theorem terms_levels (nodes levels hn hl) :
    Spec.arenaData (terms nodes levels hn hl).u.levels = levels := arena_data _ _

/-- The environment without declarations or names. -/
def environment : env.Environment :=
  ⟨emptyStorageMap, arena [] (by simp), emptyStorageMap, arena [] (by simp), emptyStorageMap⟩

end Kernel.Proof.Nbe.Storage
