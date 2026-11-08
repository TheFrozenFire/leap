import Proof.Reader.NameInvariant
import Proof.Reader.NameStrings
import Proof.Reader.NameLifecycle

open Aeneas Aeneas.Std Result Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Every stored string key has a valid UTF-8 component. -/
theorem NamesCoherent.key_readable {before : env.Environment} {id : U32} {key : env.NameKey}
    (hw : NamesCoherent before) (hk : (arenaData before.name_keys)[id.val]? = some key) :
    NameComponentsReadable key := by
  obtain ⟨n, hn⟩ := hw.readable _ _ hk
  have hr := name_key_reading_of_slot hk hn
  cases hr with
  | root => trivial
  | str hp hs => exact ⟨_, hs⟩
  | num => trivial

variable {P : env.Environment → Prop} [NameInvariant P]

/-- Name splitting preserves structural coherence at every returning loop state. -/
theorem name_loop_names_coherent (s : Str) (hs : StrReadable s) (bytes : Slice U8) : ∀ before n start i id after,
    env.Environment.name_loop s before bytes n start i = ok (id,after) →
    P before → P after := by
  partial_induct env.Environment.name_loop
  intro loop ih before n start i id after h hw
  dsimp! only at h
  repeat' (first
    | (guard_cursor_call h Str.Insts.CoreOpsIndexIndex.index
       have step := bind_eq_ok h
       clear h
       obtain ⟨part, hp, h⟩ := step
       have hr := str_index_readable hs hp)
    | (guard_cursor_call h env.Environment.str_name
       have step := bind_eq_ok h
       clear h
       obtain ⟨⟨freshHandle, environment⟩, hn, h⟩ := step
       obtain ⟨text, ht⟩ := (by assumption : StrReadable part)
       have hw' := NameInvariant.strName (h := hn) hw ht)
    | dependency_step h)
  all_goals first
  | (cases Result.ok_injective h; exact hw)
  | (apply ih <;> first | exact h | assumption)

/-- Display-name lookup and component interning retain the coherent structural interner. -/
theorem name_names_coherent {before after : env.Environment} {text : Str} {id : U32}
    (hw : P before) (hs : StrReadable text)
    (h : env.Environment.name before text = ok (id,after)) : P after := by
  unfold env.Environment.name at h
  repeat' dependency_step h
  all_goals first
  | (cases Result.ok_injective h; exact hw)
  | exact name_loop_names_coherent _ hs _ _ _ _ _ _ _ h hw

/-- Replacing a structural prefix preserves the name interner, including missing-prefix returns. -/
theorem replace_prefix_names_coherent (before : env.Environment) (old new : U32) : ∀ n id after,
    env.Environment.replace_prefix before n old new = ok (id,after) →
    P before → P after := by
  partial_induct env.Environment.replace_prefix
  intro loop ih n id after h hw
  dsimp! only at h
  repeat' (first
    | (guard_cursor_call h verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
       have step := bind_eq_ok h
       clear h
       obtain ⟨key, hk, h⟩ := step
       have hslot := Levels.arena_get hk
       have hc : (UScalar.cast .Usize n).val = n.val := by scalar_tac
       rw [hc] at hslot
       have hr := (NameInvariant.coherent hw).key_readable hslot
       simp only [name_key_clone, bind_ok] at h
       cases key <;> dsimp only [NameComponentsReadable] at hr)
    | (guard_cursor_call h env.Environment.str_name
       have step := bind_eq_ok h
       clear h
       obtain ⟨⟨freshHandle, environment⟩, hn, h⟩ := step
       obtain ⟨text, ht⟩ := hr
       have hw'' := NameInvariant.strName (h := hn) hw' ht)
    | (guard_cursor_call h env.Environment.num_name
       have step := bind_eq_ok h
       clear h
       obtain ⟨⟨freshHandle, environment⟩, hn, h⟩ := step
       have hw'' := NameInvariant.numName hw' hn)
    | (guard_cursor_bind h
       have step := bind_eq_ok h
       clear h
       obtain ⟨⟨found, environment⟩, hp, h⟩ := step
       have hw' := ih _ _ _ hp hw
       cases found)
    | dependency_step h)
  all_goals
    cases Result.ok_injective h
    assumption

/-- Appending a textual suffix allocates only coherent structural names. -/
theorem append_after_names_coherent {before after : env.Environment} {n id : U32} {suffix : Str}
    (hw : P before) (hs : StrReadable suffix)
    (h : env.Environment.append_after before n suffix = ok (id,after)) : P after := by
  unfold env.Environment.append_after at h
  repeat' (first
    | (guard_cursor_call h alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
       have step := bind_eq_ok h
       clear h
       obtain ⟨part, hp, h⟩ := step
       have hr := str_of_string_reads hp)
    | dependency_step h)
  all_goals
    apply NameInvariant.strName hw (h := h)
    first | assumption | exact hs.choose_spec

end
end Kernel.Proof.Reader
