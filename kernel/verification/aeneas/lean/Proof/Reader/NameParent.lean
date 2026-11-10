import Proof.Reader.NameAllocation
import Proof.Reader.DeclarationCapture

open Aeneas Aeneas.Std Result Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Every occupied display slot has a readable structural key at the same handle. -/
theorem NamesCoherent.display_readable {e : env.Environment} {id : U32} {text : alloc.sync.Arc Str}
    (hw : NamesCoherent e) (h : (arenaData e.names)[id.val]? = some text) :
    ∃ n, NameReads e.name_keys id n := by
  have hb := (List.getElem?_eq_some_iff.mp h).1
  rw [hw.aligned] at hb
  exact hw.readable id _ (List.getElem?_eq_some_iff.mpr ⟨hb, rfl⟩)

/-- Successful parent display access certifies the parent's structural reading. -/
theorem NamesCoherent.parent_index {e : env.Environment} {id : U32} {text : alloc.sync.Arc Str}
    (hw : NamesCoherent e)
    (h : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index e.names (UScalar.cast .Usize id) = ok text) :
    ∃ n, NameReads e.name_keys id n := by
  change verified_arena.Arena.get _ _ = ok text at h
  have hi := Levels.arena_get h hw.displayStorage
  have hc : (UScalar.cast .Usize id).val = id.val := by scalar_tac
  rw [hc] at hi
  exact hw.display_readable hi

/-- A readable occupied key has the structural reading of its arena entry. -/
theorem name_key_reading_of_slot {e : env.Environment} {id : U32} {key : env.NameKey} {n : Lean.Name}
    (hk : (arenaData e.name_keys)[id.val]? = some key) (hn : NameReads e.name_keys id n) :
    NameKeyReads e.name_keys key n := by
  cases hn with
  | root hi => cases Option.some.inj (hk.symm.trans hi); exact .root
  | str hi hp hs => cases Option.some.inj (hk.symm.trans hi); exact .str hp hs
  | num hi hp hs => cases Option.some.inj (hk.symm.trans hi); exact .num hp hs

/-- String components supplied to the interner carry valid UTF-8; numeric keys need no string premise. -/
def NameComponentsReadable : env.NameKey → Prop
  | .Str _ part => ∃ text, StrReads (alloc.sync.Arc.deref part) text
  | _ => True

/-- Successful interning certifies the structural validity of its key's parent, including occupied-key returns. -/
theorem intern_name_key_readable {before after : env.Environment} {key : env.NameKey} {id : U32}
    (hw : NamesCoherent before) (hc : NameComponentsReadable key)
    (h : env.Environment.intern_name before key = ok (id, after)) :
    ∃ n, NameKeyReads before.name_keys key n := by
  unfold env.Environment.intern_name at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨entry, back⟩, he, h⟩ := bind_eq_ok h
  have heffect := Terms.overlay_entry_effect _ _ _ _ _ name_key_eq_spec
    name_key_clone (fun _ => rfl) he
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  cases entry with
  | Occupied occupied =>
    have hk := (hw.intern _ _).mp heffect.1
    obtain ⟨n, hn⟩ := hw.readable _ _ hk
    exact ⟨n, name_key_reading_of_slot hk hn⟩
  | Vacant vacant =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨_, vacancy⟩ := heffect
    obtain ⟨⟨⟨copied, prepared⟩, keyBack⟩, withKey, h⟩ := bind_eq_ok h
    obtain ⟨hkey, _⟩ := vacancy _ _ _ withKey
    subst copied
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases key with
    | Root => exact ⟨.anonymous, .root⟩
    | Str pre part =>
      obtain ⟨text, hs⟩ := hc
      by_cases hz : pre = 0#u32
      · subst pre
        exact ⟨.str .anonymous text, .str (.root hw.root) hs⟩
      · repeat' (first
          | (guard_cursor_call h verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
             have step := bind_eq_ok h
             clear h
             obtain ⟨parentText, hp, h⟩ := step
             obtain ⟨parent, hr⟩ := hw.parent_index hp
             exact ⟨.str parent text, .str hr hs⟩)
          | dependency_step h)
        all_goals simp_all
    | Num pre value =>
      by_cases hz : pre = 0#u32
      · subst pre
        exact ⟨.num .anonymous value.val, .num (.root hw.root) rfl⟩
      · repeat' (first
          | (guard_cursor_call h verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
             have step := bind_eq_ok h
             clear h
             obtain ⟨parentText, hp, h⟩ := step
             obtain ⟨parent, hr⟩ := hw.parent_index hp
             exact ⟨.num parent value.val, .num hr rfl⟩)
          | dependency_step h)
        all_goals simp_all

/-- Every successful interner operation preserves coherence when its string component is valid UTF-8. -/
theorem intern_name_names_coherent {before after : env.Environment} {key : env.NameKey} {id : U32}
    (hw : NamesCoherent before) (hc : NameComponentsReadable key)
    (h : env.Environment.intern_name before key = ok (id, after)) : NamesCoherent after := by
  obtain ⟨n, hn⟩ := intern_name_key_readable hw hc h
  exact (intern_name_spec hw hn h).1

/-- Successful string-name allocation preserves coherence without a separate parent-handle premise. -/
theorem str_name_names_coherent {before after : env.Environment} {pre id : U32}
    {part : Str} {text : String} (hw : NamesCoherent before) (hs : StrReads part text)
    (h : env.Environment.str_name before pre part = ok (id,after)) : NamesCoherent after := by
  simp only [env.Environment.str_name, core.convert.IntoFrom.into,
    alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str,
    alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, bind_ok] at h
  exact intern_name_names_coherent (key := .Str pre part) hw ⟨text,hs⟩ h

/-- Successful numeric-name allocation certifies its parent and retains the coherent interner. -/
theorem num_name_names_coherent {before after : env.Environment} {pre id : U32} {value}
    (hw : NamesCoherent before)
    (h : env.Environment.num_name before pre value = ok (id,after)) : NamesCoherent after :=
  intern_name_names_coherent (key := .Num pre value) hw trivial h

/-- Initial reader states have injective structural-name readings. -/
theorem input_new_names_injective {threads initial}
    (h : parse.Input.new threads = ok initial) : Levels.NamesInjective initial.env.name_keys :=
  (input_new_names_coherent h).namesInjective

end
end Kernel.Proof.Reader
