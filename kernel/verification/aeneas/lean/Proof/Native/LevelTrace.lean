import Proof.Native.BoundPositions
import Proof.Reader.FastCursor

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Native

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A successful pair insertion in the universe memo, before either a cached
return or the node checks that justify a newly inserted pair. -/
def LevelInsert (m : native.Match) (a b : U32) (fresh : Bool)
    (hs : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global) : Prop :=
  std.collections.hash.set.HashSet.insert
    (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
    (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m.levels (a, b) = ok (fresh, hs)

/-- The stored node pair read by a universe comparison. -/
def LevelNodes (m : native.Match) (a b : U32) (u v : level_ast.Univ) : Prop :=
  verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index m.actual.u.levels
      (UScalar.cast .Usize a) = ok u ∧
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index m.reference.input.t.u.levels
      (UScalar.cast .Usize b) = ok v

/-- A finite trace of a successful generated universe comparison. Memo hits
are recorded explicitly; they carry no equality assumption. Every newly
inserted pair has checked nodes and finite successful child traces. -/
inductive LevelTrace : native.Match → U32 → U32 → native.Match → Prop
  | hit {m a b hs} : LevelInsert m a b false hs →
      LevelTrace m a b {m with levels := hs}
  | zero {m a b hs} : LevelInsert m a b true hs → LevelNodes m a b .Zero .Zero →
      LevelTrace m a b {m with levels := hs}
  | param {m a b hs p q} : LevelInsert m a b true hs → LevelNodes m a b (.Param p) (.Param q) →
      ParameterAlignment m p q → LevelTrace m a b {m with levels := hs}
  | succ {m a b hs p q out} : LevelInsert m a b true hs → LevelNodes m a b (.Succ p) (.Succ q) →
      LevelTrace {m with levels := hs} p q out → LevelTrace m a b out
  | max {m a b hs p q r s mid out} : LevelInsert m a b true hs →
      LevelNodes m a b (.Max p q) (.Max r s) →
      LevelTrace {m with levels := hs} p r mid → LevelTrace mid q s out → LevelTrace m a b out
  | imax {m a b hs p q r s mid out} : LevelInsert m a b true hs →
      LevelNodes m a b (.IMax p q) (.IMax r s) →
      LevelTrace {m with levels := hs} p r mid → LevelTrace mid q s out → LevelTrace m a b out

/-- Returning true supplies a finite successful trace of the actual generated
comparator, including cached returns and positional universe-parameter tests. -/
theorem match_level_trace : ∀ m a b out,
    native.Match.level m a b = ok (true, out) → LevelTrace m a b out := by
  partial_induct native.Match.level
  intro rec ih m a b out h
  dsimp only at h
  obtain ⟨⟨fresh, hs⟩, hinsert, h⟩ := bind_eq_ok h
  cases fresh with
  | false =>
    try simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    exact .hit hinsert
  | true =>
    try simp only [↓reduceIte] at h
    repeat' first
    | dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    | simp only [lift, bind_ok, Aeneas.Std.bind_assoc, core.slice.Slice.iter] at h
    | split at h
    | (guard_cursor_bind h
       obtain ⟨value, hr, h⟩ := bind_eq_ok h
       first
       | (have ht := fun (hb : value.1 = true) => ih _ _ _ value.2
           (by simpa only [← hb, Prod.eta] using hr))
       | skip)
    all_goals first
    | (have ht' := ih _ _ _ _ h
       first
       | exact .max hinsert ⟨by assumption, by assumption⟩ (by apply ht; assumption) ht'
       | exact .imax hinsert ⟨by assumption, by assumption⟩ (by apply ht; assumption) ht')
    | (simp only [Result.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨htrue, rfl⟩ := h
       first
       | exact .zero hinsert ⟨by assumption, by assumption⟩
       | exact .succ hinsert ⟨by assumption, by assumption⟩ (by apply ht; assumption)
       | (apply LevelTrace.param hinsert ⟨by assumption, by assumption⟩
          apply parameterAlignment_of_scans (by assumption) (by assumption)
          simp_all only [ScannedParameterAlignment, decide_eq_true_eq, Bool.false_eq_true, native.Match.name])
       | contradiction)

end Kernel.Proof.Native
