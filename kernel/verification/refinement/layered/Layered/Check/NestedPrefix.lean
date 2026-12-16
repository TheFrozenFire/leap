import Layered.Check.CheckBlockBasics
import Layered.Check.BaseLen
import Layered.Stateful.Phys
import Layered.Check.CheckSoundness
import Layered.Check.GenerateNested
import Layered.Check.GenerateInnerOk
import Layered.Session.Spelling

/-!
# Preparing a Nested Inductive Block

The nested prefix opens the parameters, rewrites constructor types, and reserves recursor names.
The name frame tracks spelling lookups and declaration rows through interning. The term frame tracks
scope and arena growth through the constructor walk and level copying.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Layered.Session (bv sbv bv_strOfString bv_stringOfStr sbv_append sbv_push sbv_empty sbv_singleton_ascii num_display_bytes)
open Layered.Stateful (terms_rewind_store_frame)
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Leap.Refinement.Terms Leap.Refinement.Levels

namespace Layered.Check

private theorem stringDisplayChildBytes {ev : env.Environment} {pre : U32}
    {part : Str} {d : alloc.sync.Arc Str} (hne : pre ≠ 0#u32)
    (h : keyDisplay ev (.Str pre part) = .ok (some d)) :
    ∃ p, arenaCell ev.names pre.val = some p ∧ (bv d = bv p ++ 46 :: bv part ∨
      bv d = bv p ++ 46 :: (sbv "«" ++ bv part ++ sbv "»")) := by
  unfold keyDisplay at h
  obtain ⟨⟨display, scratch⟩, hformat, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.format_str_display at hformat
  simp only [hne, ↓reduceIte, lift, bind_ok, alloc.sync.Arc.deref,
    alloc.string.String.clear, alloc.string.String.push, alloc.string.String.as_str,
    alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from,
    alloc.string.String.push_str, Aeneas.Std.bind_assoc] at hformat
  obtain ⟨p, hp, hformat⟩ := bind_eq_ok hformat
  have hc := arenaCell_of_index (α := alloc.sync.Arc Str) hp
  rw [cast_usize_val] at hc
  obtain ⟨decoded, hdecode, hformat⟩ := bind_eq_ok hformat
  obtain ⟨_, _, hformat⟩ := bind_eq_ok hformat
  refine ⟨p, hc, ?_⟩
  split at hformat
  · obtain ⟨partText, hpartText, hformat⟩ := bind_eq_ok hformat
    obtain ⟨rendered, hrendered, hformat⟩ := bind_eq_ok hformat
    cases Result.ok_injective hformat
    rw [bv_strOfString hrendered, sbv_push, sbv_append, sbv_push, sbv_push, sbv_append, sbv_empty,
      List.nil_append, ← bv_stringOfStr hdecode]
    rw [sbv_singleton_ascii (by decide : ('.' : Char).toNat < 128)]
    exact .inr (by rw [← bv_stringOfStr hpartText]; simp [List.append_assoc])
  · obtain ⟨partText, hpartText, hformat⟩ := bind_eq_ok hformat
    obtain ⟨rendered, hrendered, hformat⟩ := bind_eq_ok hformat
    cases Result.ok_injective hformat
    rw [bv_strOfString hrendered, sbv_append, sbv_push, sbv_append, sbv_empty,
      List.nil_append, ← bv_stringOfStr hdecode]
    rw [sbv_singleton_ascii (by decide : ('.' : Char).toNat < 128)]
    exact .inl (by rw [← bv_stringOfStr hpartText]; simp)

private theorem stringDisplayRootBytes {ev : env.Environment} {part : Str} {d : alloc.sync.Arc Str}
    (h : keyDisplay ev (.Str 0#u32 part) = .ok (some d)) :
    bv d = bv part ∨ bv d = sbv "«" ++ bv part ++ sbv "»" := by
  unfold keyDisplay at h
  obtain ⟨⟨display, scratch⟩, hformat, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.format_str_display at hformat
  simp only [↓reduceIte, lift, bind_ok, alloc.sync.Arc.deref,
    alloc.string.String.clear, alloc.string.String.push, alloc.string.String.as_str,
    alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, alloc.sync.Arc.clone,
    alloc.string.String.push_str, Aeneas.Std.bind_assoc] at hformat
  obtain ⟨_, _, hformat⟩ := bind_eq_ok hformat
  split at hformat
  · obtain ⟨text, htext, hformat⟩ := bind_eq_ok hformat
    obtain ⟨rendered, hrendered, hformat⟩ := bind_eq_ok hformat
    cases Result.ok_injective hformat
    right
    rw [bv_strOfString hrendered, sbv_push, sbv_append, sbv_push, sbv_empty,
      List.nil_append, ← bv_stringOfStr htext]
    rfl
  · cases Result.ok_injective hformat
    exact .inl rfl

private theorem stringDisplayRootCases {ev : env.Environment} {part : Str} {d : alloc.sync.Arc Str}
    (h : keyDisplay ev (.Str 0#u32 part) = .ok (some d)) :
    (bv d = bv part ∧ env.needs_escape part = .ok false) ∨
      bv d = sbv "«" ++ bv part ++ sbv "»" := by
  unfold keyDisplay at h
  obtain ⟨⟨display, scratch⟩, hformat, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.format_str_display at hformat
  simp only [↓reduceIte, lift, bind_ok, alloc.sync.Arc.deref,
    alloc.string.String.clear, alloc.string.String.push, alloc.string.String.as_str,
    alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, alloc.sync.Arc.clone,
    alloc.string.String.push_str, Aeneas.Std.bind_assoc] at hformat
  obtain ⟨e, esc, hformat⟩ := bind_eq_ok hformat
  split at hformat
  · obtain ⟨text, htext, hformat⟩ := bind_eq_ok hformat
    obtain ⟨rendered, hrendered, hformat⟩ := bind_eq_ok hformat
    cases Result.ok_injective hformat
    right
    rw [bv_strOfString hrendered, sbv_push, sbv_append, sbv_push, sbv_empty,
      List.nil_append, ← bv_stringOfStr htext]
    rfl
  · rename_i hn
    cases Result.ok_injective hformat
    exact .inl ⟨rfl, by cases e <;> simp_all⟩

private theorem stringDisplayComponent {ev : env.Environment} {pre : U32}
    {part : Str} {d : alloc.sync.Arc Str}
    (h : keyDisplay ev (.Str pre part) = .ok (some d)) :
    bv part <:+: bv d := by
  by_cases root : pre = 0#u32
  · subst pre
    rcases stringDisplayRootBytes h with eq | eq
    · exact ⟨[], [], by simp [eq]⟩
    · exact ⟨sbv "«", sbv "»", by simp [eq, List.append_assoc]⟩
  · obtain ⟨p, _, eq | eq⟩ := stringDisplayChildBytes root h
    · exact ⟨bv p ++ [46], [], by simp [eq]⟩
    · exact ⟨bv p ++ [46] ++ sbv "«", sbv "»", by simp [eq, List.append_assoc]⟩

private theorem recComponent_not_spelling {ev : env.Environment} {pre : U32} {part : Str}
    {d : alloc.sync.Arc Str} (rec : sbv "rec" <+: bv part)
    (display : keyDisplay ev (.Str pre part) = .ok (some d)) : ¬ SpellingText d := by
  intro spelling
  obtain ⟨K, hK, rfl⟩ := spellingText_mem spelling
  have bad : ¬ sbv "rec" <:+: sbv K := by
    simp only [spellingStrings, List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Layered.Session.sbv_eq_encode]; decide)
  apply bad
  rw [← bv_strOfString (strOfString_toStr (lit_fits K (rec_safe_spellings K hK).1))]
  exact rec.isInfix.trans (stringDisplayComponent display)


private theorem stringDisplayParent {ev : env.Environment} {pre : U32}
    {part : Str} {d : alloc.sync.Arc Str} (hne : pre ≠ 0#u32)
    (h : keyDisplay ev (.Str pre part) = .ok (some d)) :
    ∃ p, arenaCell ev.names pre.val = some p ∧ ∃ tail, bv d = bv p ++ 46 :: tail := by
  unfold keyDisplay at h
  obtain ⟨⟨display, scratch⟩, hformat, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.format_str_display at hformat
  simp only [hne, ↓reduceIte, lift, bind_ok, alloc.sync.Arc.deref,
    alloc.string.String.clear, alloc.string.String.push, alloc.string.String.as_str,
    alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from,
    alloc.string.String.push_str, Aeneas.Std.bind_assoc] at hformat
  obtain ⟨p, hp, hformat⟩ := bind_eq_ok hformat
  have hc := arenaCell_of_index (α := alloc.sync.Arc Str) hp
  rw [cast_usize_val] at hc
  obtain ⟨decoded, hdecode, hformat⟩ := bind_eq_ok hformat
  obtain ⟨_, _, hformat⟩ := bind_eq_ok hformat
  refine ⟨p, hc, ?_⟩
  split at hformat
  · obtain ⟨partText, _, hformat⟩ := bind_eq_ok hformat
    obtain ⟨rendered, hrendered, hformat⟩ := bind_eq_ok hformat
    cases Result.ok_injective hformat
    rw [bv_strOfString hrendered, sbv_push, sbv_append, sbv_push, sbv_push, sbv_append, sbv_empty,
      List.nil_append, ← bv_stringOfStr hdecode]
    rw [sbv_singleton_ascii (by decide : ('.' : Char).toNat < 128)]
    exact ⟨sbv "«" ++ (sbv partText ++ sbv "»"), by simp [List.append_assoc]⟩
  · obtain ⟨partText, _, hformat⟩ := bind_eq_ok hformat
    obtain ⟨rendered, hrendered, hformat⟩ := bind_eq_ok hformat
    cases Result.ok_injective hformat
    rw [bv_strOfString hrendered, sbv_append, sbv_push, sbv_append, sbv_empty,
      List.nil_append, ← bv_stringOfStr hdecode]
    rw [sbv_singleton_ascii (by decide : ('.' : Char).toNat < 128)]
    exact ⟨sbv partText, by simp [List.append_assoc]⟩

private theorem numDisplayParent {ev : env.Environment} {pre : U32}
    {digit : num_bigint.biguint.BigUint} {d : alloc.sync.Arc Str}
    (hne : pre ≠ 0#u32)
    (h : keyDisplay ev (.Num pre digit) = .ok (some d)) :
    ∃ p, arenaCell ev.names pre.val = some p ∧ bv p <+: bv d := by
  unfold keyDisplay at h
  obtain ⟨⟨display, _⟩, hformat, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨_, _, read⟩ := num_display_bytes hformat
  obtain ⟨p, cell, bytes⟩ := read hne
  exact ⟨p, cell, bytes.symm ▸ List.prefix_append ..⟩

private def NestedText (s : Str) : Prop :=
  sbv "_nested" <+: bv s ∨ sbv "«_nested" <+: bv s

private theorem NestedText.mono {a b : Str} (ha : NestedText a) (h : bv a <+: bv b) : NestedText b :=
  ha.imp (·.trans h) (·.trans h)

private theorem NestedText.not_spelling {s : Str} (hn : NestedText s) : ¬ SpellingText s := by
  intro hsp
  obtain ⟨K, hK, rfl⟩ := spellingText_mem hsp
  have bad : ¬ sbv "_nested" <+: sbv K ∧ ¬ sbv "«_nested" <+: sbv K := by
    simp only [spellingStrings, List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Layered.Session.sbv_eq_encode]; decide)
  rw [NestedText, bv_strOfString (strOfString_toStr (lit_fits K (rec_safe_spellings K hK).1))] at hn
  exact hn.elim bad.1 bad.2

private def NestedName (ev : env.Environment) (n : U32) : Prop :=
  n ≠ 0#u32 ∧ ∃ text, arenaCell ev.names n.val = some text ∧ NestedText text

private theorem NestedName.mono {ev ev' : env.Environment} {n : U32}
    (h : NestedName ev n) (extend : ArenaExtends ev.names ev'.names) : NestedName ev' n := by
  obtain ⟨hn, text, cell, display⟩ := h
  exact ⟨hn, text, extend _ _ cell, display⟩

structure NestedNameFrame (before after : env.Environment) : Prop where
  tables : NameTablesOK after
  compact : after.compact_name_intern = none
  declarations : DeclsKept before after
  growth : NamesGrow before after
  names : ArenaExtends before.names after.names
  keys : ArenaExtends before.name_keys after.name_keys
  spelling : ∀ text, SpellingText text → nameGet after text = nameGet before text
  total : NameMapTotal before → NameMapTotal after
  journaled : ∀ snaps, EnvJournaled before snaps → EnvJournaled after snaps
  written : after.written = before.written
  nameMapFlat : after.name_map.flat = before.name_map.flat

private theorem NestedNameFrame.refl {e : env.Environment}
    (ht : NameTablesOK e) (hc : e.compact_name_intern = none) : NestedNameFrame e e :=
  ⟨ht, hc, .refl _, .refl _, .refl _, .refl _, (fun _ _ => rfl), id, (fun _ => id), rfl, rfl⟩

private theorem NestedNameFrame.trans {a b c : env.Environment}
    (ab : NestedNameFrame a b) (bc : NestedNameFrame b c) : NestedNameFrame a c :=
  ⟨bc.tables, bc.compact, ab.declarations.trans bc.declarations, ab.growth.trans bc.growth,
    ab.names.trans bc.names, ab.keys.trans bc.keys, (fun t ht => (bc.spelling t ht).trans (ab.spelling t ht)),
    bc.total ∘ ab.total, (fun snaps hj => bc.journaled snaps (ab.journaled snaps hj)),
    bc.written.trans ab.written, bc.nameMapFlat.trans ab.nameMapFlat⟩

private theorem nestedInternFrame {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    {buf buf' : String} (tables : NameTablesOK ev) (nonroot : key ≠ .Root)
    (compact : ev'.compact_name_intern = none)
    (nonspelling : ∀ d, keyDisplay ev key = Result.ok (some d) → ¬ SpellingText d)
    (call : env.Environment.intern_name_in ev key buf true = Result.ok (n, ev', buf')) :
    NestedNameFrame ev ev' ∧ arenaCell ev'.name_keys n.val = some key := by
  obtain ⟨final, lookup, keyAt, keys⟩ := intern_name_tables tables call
  refine ⟨⟨final, compact, intern_name_kept call, intern_name_grow call,
    (intern_name_keep call tables.1).2, keys, ?_, ?_, ?_, ?_, intern_name_map_flat call⟩, keyAt⟩
  · intro text fixed
    rcases lookup text with equal | ⟨new, hdisplay, rfl, _⟩
    · exact equal
    · exact (nonspelling _ hdisplay fixed).elim
  · intro total text
    rcases lookup text with equal | ⟨_, _, _, read⟩
    · obtain ⟨result, read⟩ := total text
      exact ⟨result, equal.trans read⟩
    · exact ⟨some n, read⟩
  · intro snaps saved
    exact intern_name_journaled saved tables.1 tables.2.1 call
  · obtain ⟨_, _, _, _, _, _, _, shape, _⟩ := intern_name_in_frame nonroot call
    rw [shape]

private theorem strNameOrdinary {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (hc : ev.compact_name_intern = none)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    ∃ buf buf', env.Environment.intern_name_in ev (.Str pre part) buf true = Result.ok (n, ev', buf') := by
  unfold env.Environment.str_name at h
  obtain ⟨buf, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, buf'⟩, step, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.str_name_in core.option.Option.as_mut at step
  simp only [hc, bind_ok] at step
  obtain ⟨partArc, hpart, step⟩ := bind_eq_ok step
  change Result.ok part = Result.ok partArc at hpart
  cases Result.ok_injective hpart
  exact ⟨buf, buf', by simpa only [← hc] using step⟩

private theorem numNameOrdinary {ev ev' : env.Environment} {pre n : U32} {dig : num_bigint.biguint.BigUint}
    (hc : ev.compact_name_intern = none)
    (h : env.Environment.num_name ev pre dig = Result.ok (n, ev')) :
    ∃ buf buf', env.Environment.intern_name_in ev (.Num pre dig) buf true = Result.ok (n, ev', buf') := by
  unfold env.Environment.num_name at h
  obtain ⟨buf, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, buf'⟩, step, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.num_name_in core.option.Option.as_mut at step
  simp only [hc, bind_ok, Aeneas.Std.uncurry_apply_pair] at step
  exact ⟨buf, buf', by simpa only [← hc] using step⟩

private theorem nestedChildDisplay {ev : env.Environment} {pre : U32} {key : env.NameKey} {d : alloc.sync.Arc Str}
    (parent : NestedName ev pre)
    (shape : (∃ part, key = .Str pre part) ∨ ∃ digit, key = .Num pre digit)
    (h : keyDisplay ev key = Result.ok (some d)) : NestedText d := by
  obtain ⟨hne, text, cell, named⟩ := parent
  have inherited : ∃ p, arenaCell ev.names pre.val = some p ∧ bv p <+: bv d := by
    rcases shape with ⟨part, rfl⟩ | ⟨digit, rfl⟩
    · obtain ⟨p, read, tail, same⟩ := stringDisplayParent hne h
      exact ⟨p, read, same.symm ▸ (List.prefix_append ..)⟩
    · exact numDisplayParent hne h
  obtain ⟨p, read, pfx⟩ := inherited
  rw [cell] at read
  cases Option.some.inj read
  exact named.mono pfx

private theorem nestedChildIntern {ev ev' : env.Environment} {n pre : U32} {key : env.NameKey}
    {buf buf' : String} (ht : NameTablesOK ev) (hc : ev'.compact_name_intern = none)
    (parent : NestedName ev pre)
    (shape : (∃ part, key = .Str pre part) ∨ ∃ digit, key = .Num pre digit)
    (h : env.Environment.intern_name_in ev key buf true = .ok (n, ev', buf')) :
    NestedNameFrame ev ev' ∧ NestedName ev' n := by
  obtain ⟨frame, keyAt⟩ := nestedInternFrame ht (by rcases shape with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro eq <;> cases eq) hc
    (fun d hd => (nestedChildDisplay parent shape hd).not_spelling) h
  have pos : 0 < n.val := by
    by_contra hn
    have hz : n.val = 0 := by omega
    rw [hz, frame.tables.2.2.2.1] at keyAt
    rcases shape with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases keyAt
  obtain ⟨d, display, cell⟩ := frame.tables.2.2.2.2.2.2.2.2 n.val key pos keyAt
  exact ⟨frame, (fun he => by subst n; simp at pos), d, cell,
    nestedChildDisplay (parent.mono frame.names) shape display⟩

private theorem replacePrefixNested (ev : env.Environment) (old new : U32) :
    ∀ (n : U32) (out : Option U32 × env.Environment),
      env.Environment.replace_prefix ev n old new = Result.ok out →
      NameTablesOK ev → ev.compact_name_intern = none → NestedName ev new →
      NestedNameFrame ev out.2 ∧ (∀ a, out.1 = some a → NestedName out.2 a) := by
  partial_induct env.Environment.replace_prefix
  intro loop ih n out h ht hc hnew
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    exact ⟨.refl ht hc, fun a he => (Option.some.inj he) ▸ hnew⟩
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨key, _, h⟩ := bind_eq_ok h
    obtain ⟨clone, _, h⟩ := bind_eq_ok h
    cases clone with
    | Root =>
      cases Result.ok_injective h
      exact ⟨.refl ht hc, fun a he => by cases he⟩
    | Str pre component =>
      obtain ⟨⟨head, active⟩, recur, h⟩ := bind_eq_ok h
      obtain ⟨frame, nested⟩ := ih _ _ recur ht hc hnew
      cases head with
      | none =>
        cases Result.ok_injective h
        exact ⟨frame, fun a he => by cases he⟩
      | some head =>
        obtain ⟨part, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨result, final⟩, step, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨_, _, intern⟩ := strNameOrdinary frame.compact step
        obtain ⟨lastFrame, named⟩ := nestedChildIntern frame.tables (str_name_compact frame.compact step)
          (nested head rfl) (.inl ⟨part, rfl⟩) intern
        exact ⟨frame.trans lastFrame, fun a he => (Option.some.inj he) ▸ named⟩
    | Num pre digit =>
      obtain ⟨⟨head, active⟩, recur, h⟩ := bind_eq_ok h
      obtain ⟨frame, nested⟩ := ih _ _ recur ht hc hnew
      cases head with
      | none =>
        cases Result.ok_injective h
        exact ⟨frame, fun a he => by cases he⟩
      | some head =>
        obtain ⟨⟨result, final⟩, step, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨_, _, intern⟩ := numNameOrdinary frame.compact step
        obtain ⟨lastFrame, named⟩ := nestedChildIntern frame.tables (num_name_compact frame.compact step)
          (nested head rfl) (.inr ⟨digit, rfl⟩) intern
        exact ⟨frame.trans lastFrame, fun a he => (Option.some.inj he) ▸ named⟩

private theorem prefixBeforeBoundary {pat base tail : List Nat} {boundary : Nat} (nonDot : boundary ∉ pat)
    (h : pat <+: base ++ boundary :: tail) : pat <+: base := by
  obtain ⟨suffix, same⟩ := h
  by_cases short : pat.length ≤ base.length
  · have taken := congrArg (List.take pat.length) same
    have approach : pat = List.take pat.length base := by
      simpa only [List.take_left, List.take_append_of_le_length short] using taken
    exact ⟨base.drop pat.length,
      (congrArg (· ++ base.drop pat.length) approach).trans (List.take_append_drop pat.length base)⟩
  · have inPat : base.length < pat.length := by omega
    have read := congrArg (fun xs : List Nat => xs[base.length]?) same
    rw [List.getElem?_append_left inPat,
      List.getElem?_append_right (Nat.le_refl base.length), Nat.sub_self] at read
    exact (nonDot (List.mem_of_getElem? read)).elim

private theorem NestedText.before_dot {base child : Str} {tail : List Nat}
    (shape : bv child = bv base ++ 46 :: tail) (hn : NestedText child) : NestedText base := by
  unfold NestedText at hn ⊢
  rw [shape] at hn
  exact hn.imp (prefixBeforeBoundary (by rw [Layered.Session.sbv_eq_encode]; decide))
    (prefixBeforeBoundary (by rw [Layered.Session.sbv_eq_encode]; decide))

private theorem nestedText_head {s : Str} (hn : NestedText s) :
    (bv s).head? = some 95 ∨ (bv s).head? = some 194 := by
  rcases hn with ⟨tail, h⟩ | ⟨tail, h⟩
  · left
    have root : sbv "_nested" = [95, 110, 101, 115, 116, 101, 100] := by
      rw [Layered.Session.sbv_eq_encode]
      decide
    rw [← h, root]
    rfl
  · right
    have root : sbv "«_nested" = [194, 171, 95, 110, 101, 115, 116, 101, 100] := by
      rw [Layered.Session.sbv_eq_encode]
      decide
    rw [← h, root]
    rfl

private theorem nameKeyCell {ev : env.Environment} {n : U32} {key : env.NameKey}
    (h : env.Environment.name_key ev n = Result.ok key) : arenaCell ev.name_keys n.val = some key := by
  unfold env.Environment.name_key at h
  simp only [lift, bind_ok] at h
  simpa only [cast_usize_val] using (arenaCell_of_index (α := env.NameKey) h)

private theorem needsEscape_of_guillemet {part : Str}
    (begins : sbv "«" <+: bv part) (h : env.needs_escape part = .ok false) : False := by
  have guillemet : sbv "«" = [194, 171] := by
    rw [Layered.Session.sbv_eq_encode]
    decide
  obtain ⟨tail, bytes⟩ := begins
  rw [guillemet] at bytes
  unfold bv at bytes
  have len : 2 ≤ part.val.length := by
    have := congrArg List.length bytes
    simp at this
    omega
  have atZero : part.val[0] = 194#u8 := by
    apply UScalar.eq_of_val_eq
    have := congrArg (fun l : List Nat => l[0]?) bytes
    simpa [List.getElem?_map, List.getElem?_eq_getElem (by omega : 0 < part.val.length)] using this.symm
  have atOne : part.val[1] = 171#u8 := by
    apply UScalar.eq_of_val_eq
    have := congrArg (fun l : List Nat => l[1]?) bytes
    simpa [List.getElem?_map, List.getElem?_eq_getElem (by omega : 1 < part.val.length)] using this.symm
  have readZero (b : U8) (read : Slice.index_usize part 0#usize = .ok b) :
      b = 194#u8 := by
    have hr := Layered.Nbe.slice_index_usize_eq read
    simpa [List.getElem?_eq_getElem (by omega : 0 < part.val.length), atZero] using hr.symm
  have readOne (b : U8) (read : Slice.index_usize part 1#usize = .ok b) :
      b = 171#u8 := by
    have hr := Layered.Nbe.slice_index_usize_eq read
    simpa [List.getElem?_eq_getElem (by omega : 1 < part.val.length), atOne] using hr.symm
  unfold env.needs_escape at h
  obtain ⟨bs, hbs, h⟩ := bind_eq_ok h
  simp only [core.str.Str.as_bytes] at hbs
  cases Result.ok_injective hbs
  obtain ⟨empty, hemp, h⟩ := bind_eq_ok h
  simp only [core.slice.Slice.is_empty] at hemp
  cases Result.ok_injective hemp
  split at h
  · cases Result.ok_injective h
  · obtain ⟨b, read, h⟩ := bind_eq_ok h
    have hb := readZero _ read
    subst b
    simp only [show (194#u8) ≠ 35#u8 by decide, ↓reduceIte] at h
    obtain ⟨branch, call, h⟩ := bind_eq_ok h
    change env.needs_escape_loop (show Slice U8 from part) 0#usize 194#u8 = .ok branch at call
    rw [env.needs_escape_loop.eq_1] at call
    split at call
    · obtain ⟨b, read, call⟩ := bind_eq_ok call
      have hb := readZero _ read
      subst b
      simp only [show (194#u8) ≠ 46#u8 by decide, ↓reduceIte, read, bind_ok] at call
      have one : Usize.wrapping_add 0#usize 1#usize = 1#usize := by
        apply UScalar.eq_of_val_eq
        have hsize : part.val.length ≤ Usize.max := by
          have := Slice.len_val part
          scalar_tac
        rw [Leap.Refinement.Models.usize_wrapping_succ_val 0#usize (len := part.val.length)
          (by scalar_tac) hsize]
        decide
      have bound : 1#usize < Slice.len part := by
        have := Slice.len_val part
        scalar_tac
      simp only [one, lift, bind_ok, bound, ↓reduceIte, Aeneas.Std.bind_assoc] at call
      obtain ⟨byte, hbyte, call⟩ := bind_eq_ok call
      have second := readOne byte hbyte
      subst byte
      simp only [bind_ok, ↓reduceIte] at call
      cases Result.ok_injective call
      cases Result.ok_injective h
    · rename_i bad
      have := Slice.len_val part
      scalar_tac

private theorem nestedNameKeyDisplay {ev : env.Environment} {n : U32} {key : env.NameKey}
    (tables : NameTablesOK ev) (named : NestedName ev n)
    (hkey : env.Environment.name_key ev n = Result.ok key) :
    ∃ d, keyDisplay ev key = Result.ok (some d) ∧ NestedText d := by
  obtain ⟨hne, text, cell, htext⟩ := named
  have pos : 0 < n.val := by
    by_contra hn
    exact hne (UScalar.eq_of_val_eq (by simpa using Nat.eq_zero_of_not_pos hn))
  obtain ⟨d, display, read⟩ :=
    tables.2.2.2.2.2.2.2.2 n.val key pos (nameKeyCell hkey)
  rw [cell] at read
  cases Option.some.inj read
  exact ⟨_, display, htext⟩

private theorem nestedNameStringParent {ev : env.Environment} {n pre : U32}
    {part : alloc.sync.Arc Str} (tables : NameTablesOK ev) (named : NestedName ev n)
    (read : env.Environment.name_key ev n = Result.ok (.Str pre part)) (hne : pre ≠ 0#u32) :
    NestedName ev pre := by
  obtain ⟨d, display, htext⟩ := nestedNameKeyDisplay tables named read
  obtain ⟨p, cell, _, shape⟩ := stringDisplayParent hne display
  exact ⟨hne, p, cell, NestedText.before_dot shape htext⟩

private theorem nestedNameNumericParent {ev : env.Environment} {n pre : U32}
    {digit : num_bigint.biguint.BigUint} (tables : NameTablesOK ev) (named : NestedName ev n)
    (read : env.Environment.name_key ev n = Result.ok (.Num pre digit)) :
    NestedName ev pre := by
  obtain ⟨d, display, htext⟩ := nestedNameKeyDisplay tables named read
  unfold keyDisplay at display
  obtain ⟨⟨value, _⟩, hformat, display⟩ := bind_eq_ok display
  cases Result.ok_injective display
  obtain ⟨_, hroot, hstep⟩ := num_display_bytes hformat
  by_cases hne : pre = 0#u32
  · have head := nestedText_head htext
    rw [hroot hne] at head
    cases head with
    | inl h => cases h
    | inr h => cases h
  · obtain ⟨p, cell, shape⟩ := hstep hne
    exact ⟨hne, p, cell, NestedText.before_dot shape htext⟩

private theorem nestedRootComponent {ev : env.Environment} {part : Str} {d : alloc.sync.Arc Str}
    (h : keyDisplay ev (.Str 0#u32 part) = .ok (some d)) (named : NestedText d) :
    sbv "_nested" <+: bv part := by
  rcases stringDisplayRootCases h with ⟨eq, escape⟩ | eq
  · rw [NestedText, eq] at named
    rcases named with named | named
    · exact named
    · exact (needsEscape_of_guillemet (show sbv "«" <+: bv part from
        (show sbv "«" <+: sbv "«_nested" by simp only [Layered.Session.sbv_eq_encode]; decide).trans named) escape).elim
  · unfold NestedText at named
    rw [eq] at named
    simp only [Layered.Session.sbv_eq_encode] at named
    change ([95, 110, 101, 115, 116, 101, 100] : List Nat) <+:
        [194, 171] ++ bv part ++ [194, 187] ∨
      ([194, 171, 95, 110, 101, 115, 116, 101, 100] : List Nat) <+:
        [194, 171] ++ bv part ++ [194, 187] at named
    rcases named with ⟨_, impossible⟩ | ⟨suffix, same⟩
    · cases impossible
    · have htail : [95, 110, 101, 115, 116, 101, 100] ++ suffix = bv part ++ [194, 187] := by
        exact List.cons.inj (List.cons.inj same).2 |>.2
      rw [Layered.Session.sbv_eq_encode]
      change [95, 110, 101, 115, 116, 101, 100] <+: bv part
      exact prefixBeforeBoundary (by decide : 194 ∉ [95, 110, 101, 115, 116, 101, 100]) ⟨suffix, htail⟩

private theorem nestedRootDisplay {ev : env.Environment} {part : Str} {d : alloc.sync.Arc Str}
    (h : keyDisplay ev (.Str 0#u32 part) = .ok (some d))
    (named : sbv "_nested" <+: bv part) : NestedText d := by
  rcases stringDisplayRootBytes h with eq | eq
  · exact .inl (eq.symm ▸ named)
  · right
    rw [eq, show sbv "«_nested" = sbv "«" ++ sbv "_nested" by rw [← sbv_append]; rfl]
    obtain ⟨tail, ht⟩ := named
    exact ⟨tail ++ sbv "»", by simp [← ht, List.append_assoc]⟩

private theorem appendAfterTail {ev : env.Environment} (ht : NameTablesOK ev) :
    ∀ n tail, env.Environment.append_after_loop0 n ev = Result.ok tail →
      NestedName ev n → NestedName ev tail := by
  partial_induct env.Environment.append_after_loop0
  intro loop ih n tail h named
  obtain ⟨key, read, h⟩ := bind_eq_ok h
  cases key with
  | Root => cases Result.ok_injective h; exact named
  | Str pre part => cases Result.ok_injective h; exact named
  | Num pre digit => exact ih _ _ h (nestedNameNumericParent ht named read)

private theorem nestedMacroParent {ev : env.Environment} {n pre : U32}
    {part : alloc.sync.Arc Str} (tables : NameTablesOK ev) (named : NestedName ev n)
    (read : env.Environment.name_key ev n = Result.ok (.Str pre part))
    (marker : part = toStr "_@" ∨ part = toStr "_hyg") :
    NestedName ev pre := by
  apply nestedNameStringParent tables named read
  intro root
  subst pre
  obtain ⟨d, display, text⟩ := nestedNameKeyDisplay tables named read
  have bytes : bv part = [95, 64] ∨ bv part = [95, 104, 121, 103] := by
    rcases marker with rfl | rfl
    · left
      rw [bv_strOfString (strOfString_toStr (lit_fits "_@" (by decide))), Layered.Session.sbv_eq_encode]
      decide
    · right
      rw [bv_strOfString (strOfString_toStr (lit_fits "_hyg" (by decide))), Layered.Session.sbv_eq_encode]
      decide
  have hnonempty : part.val ≠ [] := by
    intro hn
    simp [bv, hn] at bytes
  have hclean : ∀ b ∈ part.val, b.val ≠ 46 ∧ b.val ≠ 194 := by
    intro b hb
    have hm : b.val ∈ bv part := List.mem_map_of_mem hb
    rcases bytes with eq | eq <;> rw [eq] at hm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;> omega
  have hhead : ∀ b, part.val.head? = some b → b.val ≠ 35 := by
    intro b hb
    have first : (bv part).head? = some 95 := bytes.elim (fun h => h ▸ rfl) (fun h => h ▸ rfl)
    rw [bv, List.head?_map, hb] at first
    have eq : b.val = 95 := Option.some.inj first
    omega
  have eq := keyDisplay_root_plain display hnonempty hhead hclean
  rw [eq] at text
  unfold NestedText at text
  rcases bytes with same | same <;> rw [same, Layered.Session.sbv_eq_encode, Layered.Session.sbv_eq_encode] at text <;>
    exact (by decide : ¬ _) text

private theorem appendAfterMacroBase (ev : env.Environment) (n tail base pre : U32)
    (s : alloc.sync.Arc Str) (mark : Str) (tables : NameTablesOK ev) (hbase : NestedName ev base) :
    ∀ p out, env.Environment.append_after_loop1 ev n tail base pre s p mark = Result.ok out →
      (p = 0#u32 ∨ NestedName ev p) → NestedName ev out := by
  partial_induct env.Environment.append_after_loop1
  intro loop ih p out h hp
  obtain ⟨key, read, h⟩ := bind_eq_ok h
  have named : key ≠ .Root → NestedName ev p := by
    intro hk
    rcases hp with rfl | named
    · have cell := nameKeyCell read
      change arenaCell ev.name_keys 0 = some key at cell
      rw [tables.2.2.2.1] at cell
      exact (hk (Option.some.inj cell).symm).elim
    · exact named
  cases key with
  | Root =>
    simp only [bind_ok] at h
    cases Result.ok_injective h
    exact hbase
  | Num pre digit =>
    simp only [bind_ok] at h
    exact ih _ _ h (.inr (nestedNameNumericParent tables (named (by intro eq; cases eq)) read))
  | Str pre part =>
    obtain ⟨choice, selected, h⟩ := bind_eq_ok h
    obtain ⟨part', hpart, selected⟩ := bind_eq_ok selected
    change Result.ok part = Result.ok part' at hpart
    cases Result.ok_injective hpart
    obtain ⟨isMarker, matched, selected⟩ := bind_eq_ok selected
    split at selected
    · rename_i yes
      cases Result.ok_injective selected
      cases Result.ok_injective h
      have he : part = toStr "_@" := by
        have hdecision := str_eq_ok matched
        rw [yes] at hdecision
        exact of_decide_eq_true hdecision.symm
      exact nestedMacroParent tables (named (by intro h; cases h)) read (.inl he)
    · cases Result.ok_injective selected
      by_cases root : pre = 0#u32
      · exact ih _ _ h (.inl root)
      · exact ih _ _ h (.inr (nestedNameStringParent tables (named (by intro h; cases h)) read root))

private theorem nestedStrName {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (ht : NameTablesOK ev) (hc : ev.compact_name_intern = none)
    (nested : ∀ (active : env.Environment) (d : alloc.sync.Arc Str),
      ArenaWF active.names → ArenaExtends ev.names active.names →
      keyDisplay active (.Str pre part) = .ok (some d) → NestedText d)
    (h : env.Environment.str_name ev pre part = .ok (n, ev')) :
    NestedNameFrame ev ev' ∧ NestedName ev' n := by
  obtain ⟨_, _, intern⟩ := strNameOrdinary hc h
  obtain ⟨frame, key⟩ := nestedInternFrame ht (by intro eq; cases eq) (str_name_compact hc h)
    (fun d hd => (nested _ d ht.1 (.refl _) hd).not_spelling) intern
  have pos : 0 < n.val := by
    by_contra hn
    have hz : n.val = 0 := by omega
    rw [hz, frame.tables.2.2.2.1] at key
    cases key
  obtain ⟨d, display, cell⟩ := frame.tables.2.2.2.2.2.2.2.2 n.val (.Str pre part) pos key
  exact ⟨frame, (fun he => by subst n; simp at pos), d, cell,
    nested ev' d frame.tables.1 frame.names display⟩

private theorem appendAfterNested {ev ev' : env.Environment} {n out : U32} {suffix : Str}
    (tables : NameTablesOK ev) (compact : ev.compact_name_intern = none) (named : NestedName ev n)
    (h : env.Environment.append_after ev n suffix = .ok (out, ev')) :
    NestedNameFrame ev ev' ∧ NestedName ev' out := by
  unfold env.Environment.append_after at h
  obtain ⟨tail, tailStep, h⟩ := bind_eq_ok h
  obtain ⟨key, read, h⟩ := bind_eq_ok h
  obtain ⟨base, baseStep, h⟩ := bind_eq_ok h
  have baseNamed : NestedName ev base := by
    cases key with
    | Root => cases Result.ok_injective baseStep; exact named
    | Num pre digit => cases Result.ok_injective baseStep; exact named
    | Str pre component =>
      obtain ⟨s, hs, baseStep⟩ := bind_eq_ok baseStep
      change Result.ok component = Result.ok s at hs
      cases Result.ok_injective hs
      obtain ⟨test, checked, baseStep⟩ := bind_eq_ok baseStep
      split at baseStep
      · rename_i yes
        have matchMarker : component = toStr "_hyg" := by
          have hd := str_eq_ok checked
          rw [yes] at hd
          exact of_decide_eq_true hd.symm
        have tailNamed := appendAfterTail tables _ _ tailStep named
        have preNamed := nestedMacroParent tables tailNamed read (.inr matchMarker)
        exact appendAfterMacroBase ev n tail n pre component (toStr "_hyg") tables named
          pre base baseStep (.inr preNamed)
      · cases Result.ok_injective baseStep
        exact named
  obtain ⟨baseKey, readBase, h⟩ := bind_eq_ok h
  obtain ⟨shape, cloned, h⟩ := bind_eq_ok h
  rw [nameKey_clone] at cloned
  cases Result.ok_injective cloned
  obtain ⟨⟨mid, value⟩, hAppend, h⟩ := bind_eq_ok h
  have update : NestedNameFrame ev mid ∧ NestedName mid value := by
    cases baseKey with
    | Root =>
      obtain ⟨⟨n', ev'⟩, step, hAppend⟩ := bind_eq_ok hAppend
      cases Result.ok_injective hAppend
      exact nestedStrName tables compact
        (fun _ _ wf extend hd => nestedChildDisplay (baseNamed.mono extend) (.inl ⟨suffix, rfl⟩) hd) step
    | Num pre digit =>
      obtain ⟨⟨n', ev'⟩, step, hAppend⟩ := bind_eq_ok hAppend
      cases Result.ok_injective hAppend
      exact nestedStrName tables compact
        (fun _ _ wf extend hd => nestedChildDisplay (baseNamed.mono extend) (.inl ⟨suffix, rfl⟩) hd) step
    | Str pre component =>
      simp only [lift, bind_ok, alloc.sync.Arc.deref,
        alloc.string.String.push_str, Aeneas.Std.bind_assoc] at hAppend
      iterate 2 obtain ⟨_, _, hAppend⟩ := bind_eq_ok hAppend
      obtain ⟨_, cap, hAppend⟩ := bind_eq_ok hAppend
      rename_i initial
      have empty : initial = "" := by
        unfold alloc.string.String.with_capacity at cap
        split at cap
        · exact (Result.ok_injective cap).symm
        · simp at cap
      subst initial
      obtain ⟨decoded, hdecode, hAppend⟩ := bind_eq_ok hAppend
      obtain ⟨suffixText, _, hAppend⟩ := bind_eq_ok hAppend
      obtain ⟨part, hpart, hAppend⟩ := bind_eq_ok hAppend
      obtain ⟨⟨n', ev'⟩, step, hAppend⟩ := bind_eq_ok hAppend
      cases Result.ok_injective hAppend
      by_cases root : pre = 0#u32
      · subst pre
        obtain ⟨_, display, nested⟩ := nestedNameKeyDisplay tables baseNamed readBase
        have bytes := nestedRootComponent display nested
        have grown : bv component <+: bv part := by
          rw [bv_strOfString hpart, sbv_append, sbv_append, sbv_empty, List.nil_append,
            ← bv_stringOfStr hdecode]
          exact List.prefix_append ..
        exact nestedStrName tables compact
          (fun _ _ _ _ hd => nestedRootDisplay hd (bytes.trans grown)) step
      · have pn := nestedNameStringParent tables baseNamed readBase root
        exact nestedStrName tables compact
          (fun _ _ wf extend hd => nestedChildDisplay (pn.mono extend) (.inl ⟨part, rfl⟩) hd) step
  obtain ⟨frame, named'⟩ := update
  split at h
  · cases Result.ok_injective h
    exact ⟨frame, named'⟩
  · split at h
    · cases Result.ok_injective h
      exact ⟨frame, named'⟩
    · obtain ⟨⟨option, final⟩, replace, h⟩ := bind_eq_ok h
      obtain ⟨nextFrame, nextNamed⟩ :=
        replacePrefixNested _ _ _ _ _ replace frame.tables frame.compact named'
      cases option with
      | none => simp [core.option.Option.expect] at h
      | some found =>
        obtain ⟨selected, select, h⟩ := bind_eq_ok h
        simp [core.option.Option.expect, Result.ofOption] at select
        subst selected
        cases Result.ok_injective h
        exact ⟨frame.trans nextFrame, nextNamed _ rfl⟩

private theorem nestedRootFrame {ev ev' : env.Environment} {n : U32}
    (ht : NameTablesOK ev) (hc : ev.compact_name_intern = none)
    (h : env.Environment.name ev (toStr "_nested") = .ok (n, ev')) :
    NestedNameFrame ev ev' ∧ NestedName ev' n := by
  let text := toStr "_nested"
  have bytes : bv text = sbv "_nested" :=
    bv_strOfString (strOfString_toStr (lit_fits "_nested" (by decide)))
  have namedText : NestedText text := .inl (bytes.symm ▸ (by exact ⟨[], List.append_nil _⟩))
  have literal : bv text = [95, 110, 101, 115, 116, 101, 100] := by
    rw [bytes, Layered.Session.sbv_eq_encode]
    decide
  unfold env.Environment.name at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨lookup, hlookup, h⟩ := bind_eq_ok h
  cases lookup with
  | some _ =>
    cases Result.ok_injective h
    have read := ht.2.2.2.2.2.1 text n hlookup
    refine ⟨.refl ht hc, ?_, text, read, namedText⟩
    intro root
    subst n
    have eq := Option.some.inj (read.symm.trans ht.2.2.2.2.1)
    have impossible := congrArg bv eq
    rw [literal, bv_strOfString (strOfString_toStr (lit_fits "" (by decide))), sbv_empty] at impossible
    cases impossible
  | none =>
    have hlen : 0 < text.val.length := by
      have := congrArg List.length literal
      simp [bv] at this
      omega
    have clean : ∀ b ∈ text.val, b.val ≠ 46 := by
      intro b hb
      have hm : b.val ∈ bv text := List.mem_map_of_mem hb
      rw [literal] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      omega
    obtain ⟨allBytes, hBytes, h⟩ := bind_eq_ok h
    simp only [core.str.Str.as_bytes] at hBytes
    cases Result.ok_injective hBytes
    have step := (name_loop_plain text text ev 0#u32 0#usize 0#usize (n, ev') h rfl clean hlen).2
      (Nat.zero_le _) rfl rfl
    exact nestedStrName ht hc
      (fun _ _ _ _ hd => nestedRootDisplay hd (bytes.symm ▸ (by exact ⟨[], List.append_nil _⟩))) step

private theorem auxNameLoopFrame (j : U32) :
    ∀ (nst : inductive.Nested) (inp : parse.Input) out,
      inductive.Nested.auxiliary_name_loop nst inp j = .ok out →
      NameTablesOK inp.env → inp.env.compact_name_intern = none →
      out.2.1 = { inp with env := out.2.1.env } ∧
      NestedNameFrame inp.env out.2.1.env ∧ NestedName out.2.1.env out.2.2 := by
  partial_induct inductive.Nested.auxiliary_name_loop
  intro loop ih nst inp out h ht hc
  obtain ⟨⟨rootName, opened⟩, hroot, h⟩ := bind_eq_ok h
  obtain ⟨first, rooted⟩ := nestedRootFrame ht hc hroot
  obtain ⟨⟨option, renamed⟩, replace, h⟩ := bind_eq_ok h
  obtain ⟨second, subName⟩ :=
    replacePrefixNested _ _ _ _ _ replace first.tables first.compact rooted
  cases option with
  | none => simp [core.option.Option.unwrap, Result.ofOption] at h
  | some b =>
    obtain ⟨unwrapped, unwrap, h⟩ := bind_eq_ok h
    change Result.ok b = Result.ok unwrapped at unwrap
    cases Result.ok_injective unwrap
    iterate 4 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨aux, final⟩, append, h⟩ := bind_eq_ok h
    obtain ⟨third, auxNamed⟩ := appendAfterNested second.tables second.compact (subName b rfl) append
    have frame := (first.trans second).trans third
    iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨eq, nextFrame, nextNamed⟩ := ih _ _ _ h frame.tables frame.compact
      exact ⟨eq, frame.trans nextFrame, nextNamed⟩
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      split at h
      · obtain ⟨eq, nextFrame, nextNamed⟩ := ih _ _ _ h frame.tables frame.compact
        exact ⟨eq, frame.trans nextFrame, nextNamed⟩
      · cases Result.ok_injective h
        exact ⟨rfl, frame, auxNamed⟩

private theorem reserveIsSpelling {text : Str} (member : text ∈ reservedTexts) :
    SpellingText text := by
  simp only [reservedTexts, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · refine ⟨11, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
  · refine ⟨13, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
  · refine ⟨12, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
  · refine ⟨3, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
  · refine ⟨2, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl

private theorem pushDecimalPrefix (text : String) :
    ∀ n out, env.push_decimal text n = Result.ok out → ∃ D, out = text ++ D := by
  partial_induct env.push_decimal
  intro loop ih n out h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨base, step, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨D₁, rfl⟩ := ih _ _ step
    obtain ⟨D₂, rfl⟩ := Layered.Session.push_digit_prefix h
    exact ⟨D₁ ++ D₂, by simp [String.append_assoc]⟩
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact Layered.Session.push_digit_prefix h

private theorem recNameFrame {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (ht : NameTablesOK ev) (hc : ev.compact_name_intern = none)
    (prefixBytes : sbv "rec" <+: bv part)
    (h : env.Environment.str_name ev pre part = .ok (n, ev')) :
    NestedNameFrame ev ev' ∧ RecGood ev' n := by
  obtain ⟨_, _, intern⟩ := strNameOrdinary hc h
  obtain ⟨frame, key⟩ := nestedInternFrame ht (by intro eq; cases eq) (str_name_compact hc h)
    (fun _ display => recComponent_not_spelling prefixBytes display) intern
  have pos : 0 < n.val := by
    by_contra hn
    have hz : n.val = 0 := by omega
    rw [hz, frame.tables.2.2.2.1] at key
    cases key
  obtain ⟨d, display, cell⟩ := frame.tables.2.2.2.2.2.2.2.2 n.val (.Str pre part) pos key
  refine ⟨frame, frame.tables.1.some_lt cell, fun text htext reserved => ?_⟩
  rw [cell] at htext
  cases Option.some.inj htext
  exact recComponent_not_spelling prefixBytes display (reserveIsSpelling reserved)

/-- Interning the reserved recursor name `p.rec` keeps the nested name frame. -/
theorem reservedRecNameFrame {ev ev' : env.Environment} {pre n : U32}
    (ht : NameTablesOK ev) (hc : ev.compact_name_intern = none)
    (h : env.Environment.str_name ev pre (toStr "rec") = .ok (n, ev')) : NestedNameFrame ev ev' :=
  (recNameFrame ht hc (by rw [bv_strOfString (strOfString_toStr (lit_fits "rec" (by decide)))]) h).1

private theorem vecPushValues {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = Result.ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

private theorem recNameSuffix {prefixText decimal : String} {i : U64} {part : Str}
    (start : alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "rec_") = .ok prefixText)
    (digits : env.push_decimal prefixText i = .ok decimal)
    (render : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref decimal = .ok part) :
    sbv "rec" <+: bv part := by
  obtain ⟨D, rfl⟩ := pushDecimalPrefix _ _ _ digits
  have bytes := bv_stringOfStr start
  rw [bv_strOfString (strOfString_toStr (lit_fits "rec_" (by decide)))] at bytes
  rw [bv_strOfString render, sbv_append, ← bytes]
  exact (show sbv "rec" <+: sbv "rec_" by rw [Layered.Session.sbv_eq_encode, Layered.Session.sbv_eq_encode]; decide).trans
    (List.prefix_append ..)

private theorem freshLocalNameNone {nst nst' : inductive.Nested} {len : Usize} {r}
    (noneLocal : nst.local_names = none)
    (h : inductive.Nested.fresh_local_name nst len = .ok (r, nst')) :
    r = .Ok none ∧ nst' = nst := by
  unfold inductive.Nested.fresh_local_name core.option.Option.as_mut at h
  simp only [noneLocal, bind_ok] at h
  have eq : { nst with local_names := none } = nst := by cases nst; simp_all
  change Result.ok (.Ok none, { nst with local_names := none }) = Result.ok (r, nst') at h
  rw [eq] at h
  exact Prod.mk.inj (Result.ok_injective h).symm

private theorem auxNameFresh {nst nst' : inductive.Nested} {inp out : parse.Input} {j aux : U32}
    (noneLocal : nst.local_names = none)
    (ht : NameTablesOK inp.env) (hc : inp.env.compact_name_intern = none)
    (h : inductive.Nested.auxiliary_name nst inp j = .ok (.Ok aux, nst', out)) :
    out = { inp with env := out.env } ∧
      NestedNameFrame inp.env out.env ∧ NestedName out.env aux ∧ nst'.local_names = none := by
  have loopNone : ∀ (start : inductive.Nested) (s : parse.Input) r,
      inductive.Nested.auxiliary_name_loop start s j = .ok r →
      start.local_names = none → r.1.local_names = none := by
    partial_induct inductive.Nested.auxiliary_name_loop
    intro loop ih start s r h initial
    unwind h
    all_goals first
      | (cases Result.ok_injective h; exact initial)
      | exact ih _ _ _ h initial
  unfold inductive.Nested.auxiliary_name at h
  iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨r, nst0⟩, fresh, h⟩ := bind_eq_ok h
  obtain ⟨returned, same⟩ := freshLocalNameNone noneLocal fresh
  rw [returned, same] at h
  obtain ⟨⟨nst1, s1, n⟩, call, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨fields, names, nested⟩ := auxNameLoopFrame j _ _ _ call ht hc
  exact ⟨fields, names, nested, loopNone _ _ _ call noneLocal⟩

private theorem nestedInstantiateFields {ns : inductive.Nested} {inp out : parse.Input}
    {e : U32} {params : Slice U32} {r}
    (h : inductive.Nested.instantiate_params ns inp e params = .ok (r, out)) :
    out = { inp with t := out.t } := by
  have loopKeeps : ∀ (it : core.slice.iter.Iter U32) (s : parse.Input) (e0 : U32) res,
      inductive.Nested.instantiate_params_loop it s e0 = .ok res → res.2 = { s with t := res.2.t } := by
    partial_induct inductive.Nested.instantiate_params_loop
    intro loop ih it s e0 res run
    unwind run
    all_goals first
      | (cases Result.ok_injective run; rfl)
      | (have fields := ih _ _ _ _ run; exact fields)
  unfold inductive.Nested.instantiate_params at h
  unwind h
  exact loopKeeps _ _ _ _ h

private theorem nestedBindFields {ns : inductive.Nested} {inp out : parse.Input}
    {e r : U32} {lam : Bool}
    (h : inductive.Nested.bind ns inp e lam = .ok (r, out)) :
    out = { inp with t := out.t } := by
  unfold inductive.Nested.bind at h
  unwind h
  cases Result.ok_injective h
  rfl

private theorem auxCtorNameFrame {self next : inductive.Nested} {inp out : parse.Input}
    {j aux : U32} {idx : Usize} {cn : U32} {us params : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (noneLocal : self.local_names = none) (auxNamed : NestedName inp.env aux)
    (ht : NameTablesOK inp.env) (hc : inp.env.compact_name_intern = none)
    (h : inductive.Nested.add_auxiliary_ctor self inp j aux idx cn us params = .ok (r, next, out)) :
    out = { inp with t := out.t, env := out.env } ∧ NestedNameFrame inp.env out.env ∧
      next.local_names = none ∧ (∀ an, r = .Ok an → NestedName out.env an) := by
  unfold inductive.Nested.add_auxiliary_ctor at h
  obtain ⟨d, _, h⟩ := bind_eq_ok h
  cases d with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨rfl, .refl ht hc, noneLocal, fun _ accepted => by cases accepted⟩
  | Ok d =>
    iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, self1⟩, fresh, h⟩ := bind_eq_ok h
    obtain ⟨returned, same⟩ := freshLocalNameNone noneLocal fresh
    rw [returned, same] at h
    obtain ⟨choice, selected, h⟩ := bind_eq_ok h
    obtain ⟨⟨o, ev⟩, hr, selected⟩ := bind_eq_ok selected
    have ⟨frame, nested⟩ := replacePrefixNested _ _ _ _ _ hr ht hc auxNamed
    obtain ⟨r, ho, selected⟩ := bind_eq_ok selected
    cases o with
    | none =>
      change Result.ok (.Err (toStr "constructor is outside inductive namespace")) = Result.ok r at ho
      cases Result.ok_injective ho
      obtain ⟨_, _, selected⟩ := bind_eq_ok selected
      cases Result.ok_injective selected
      cases Result.ok_injective h
      exact ⟨rfl, frame, noneLocal, fun _ accepted => by cases accepted⟩
    | some new =>
      change Result.ok (.Ok new) = Result.ok r at ho
      cases Result.ok_injective ho
      cases Result.ok_injective selected
      obtain ⟨⟨copied, t⟩, _, h⟩ := bind_eq_ok h
      cases copied with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨rfl, frame, noneLocal, fun _ accepted => by cases accepted⟩
      | Ok ty =>
        obtain ⟨⟨prepared, inp1⟩, instantiate, h⟩ := bind_eq_ok h
        have first := nestedInstantiateFields instantiate
        cases prepared with
        | Err err =>
          have envEq : inp1.env = ev := congrArg parse.Input.env first
          cases Result.ok_injective h
          exact ⟨by rw [first], envEq.symm ▸ frame, noneLocal, fun _ accepted => by cases accepted⟩
        | Ok applied =>
          obtain ⟨⟨cty, inp2⟩, bindCall, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          have fields : inp2 = { inp with t := inp2.t, env := ev } := by
            rw [nestedBindFields bindCall, first]
          have envEq : inp2.env = ev := congrArg parse.Input.env fields
          split at h
          · obtain ⟨_, _, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            exact ⟨by rw [envEq]; exact fields, envEq.symm ▸ frame, noneLocal,
              fun _ accepted => by cases accepted⟩
          · iterate 4 obtain ⟨_, _, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            refine ⟨by rw [envEq]; exact fields, envEq.symm ▸ frame, noneLocal, ?_⟩
            intro an accepted
            cases core.result.Result.Ok.inj accepted
            exact envEq.symm ▸ nested _ rfl

private theorem auxCtorLoopNames (us params : Slice U32) (j aux : U32) :
    ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32))
      (self : inductive.Nested) (inp : parse.Input) (names : alloc.vec.Vec U32) r,
      inductive.Nested.add_auxiliary_loop us params it self inp j aux names = .ok r →
      self.local_names = none → NestedName inp.env aux →
      NameTablesOK inp.env → inp.env.compact_name_intern = none →
      let (next, out) := match r with
        | .inl (next, out, _) => (next, out)
        | .inr (_, next, out) => (next, out)
      out = { inp with t := out.t, env := out.env } ∧ NestedNameFrame inp.env out.env ∧
        next.local_names = none := by
  partial_induct inductive.Nested.add_auxiliary_loop
  intro loop ih it self inp names r h localNone namesAux tables compact
  obtain ⟨⟨item, it1⟩, _, h⟩ := bind_eq_ok h
  cases item with
  | none =>
    cases Result.ok_injective h
    exact ⟨rfl, .refl tables compact, localNone⟩
  | some item =>
    obtain ⟨idx, cn⟩ := item
    obtain ⟨⟨rs, self1, inp1⟩, ctorCall, h⟩ := bind_eq_ok h
    obtain ⟨fields1, names1, local1, _⟩ := auxCtorNameFrame localNone namesAux tables compact ctorCall
    cases rs with
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨fields1, names1, local1⟩
    | Ok added =>
      obtain ⟨names1', push, h⟩ := bind_eq_ok h
      have tail := ih _ _ _ _ _ h local1
        (namesAux.mono names1.names) names1.tables names1.compact
      cases r with
      | inl built =>
        obtain ⟨next, out, more⟩ := built
        obtain ⟨fields2, names2, local2⟩ := tail
        exact ⟨by rw [fields2, fields1], names1.trans names2, local2⟩
      | inr stopped =>
        obtain ⟨err, next, out⟩ := stopped
        obtain ⟨fields2, names2, local2⟩ := tail
        exact ⟨by rw [fields2, fields1], names1.trans names2, local2⟩

private theorem addAuxNames {self next : inductive.Nested} {inp out : parse.Input} {j : U32}
    {us params : Slice U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (localNone : self.local_names = none) (tables : NameTablesOK inp.env) (compact : inp.env.compact_name_intern = none)
    (h : inductive.Nested.add_auxiliary self inp j us params = .ok (r, next, out)) :
    out = { inp with t := out.t, env := out.env } ∧ NestedNameFrame inp.env out.env ∧
      next.local_names = none := by
  unfold inductive.Nested.add_auxiliary at h
  obtain ⟨entry, _, h⟩ := bind_eq_ok h
  cases entry with
  | Err _ =>
    cases Result.ok_injective h
    exact ⟨rfl, .refl tables compact, localNone⟩
  | Ok d =>
    obtain ⟨copy, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨⟨r, self1, inp1⟩, named, h⟩ := bind_eq_ok h
      cases r with
      | Err code =>
        unfold inductive.Nested.auxiliary_name at named
        iterate 2 obtain ⟨_, _, named⟩ := bind_eq_ok named
        obtain ⟨⟨_, _⟩, fresh, named⟩ := bind_eq_ok named
        obtain ⟨hr, _⟩ := freshLocalNameNone localNone fresh
        rw [hr] at named
        obtain ⟨⟨_, _, _⟩, _, named⟩ := bind_eq_ok named
        cases (Prod.mk.inj (Result.ok_injective named)).1
      | Ok n =>
        obtain ⟨fields1, names1, auxNamed, local1⟩ := auxNameFresh localNone tables compact named
        iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨copied, t2⟩, _, h⟩ := bind_eq_ok h
        cases copied with
        | Err _ =>
          cases Result.ok_injective h
          exact ⟨by rw [fields1], names1, local1⟩
        | Ok applied =>
          obtain ⟨⟨prepared, inp2⟩, instantiate, h⟩ := bind_eq_ok h
          have fields2 := nestedInstantiateFields instantiate
          cases prepared with
          | Err _ =>
            have envEq : inp2.env = inp1.env := by rw [fields2]
            cases Result.ok_injective h
            exact ⟨by rw [fields2, fields1], envEq.symm ▸ names1, local1⟩
          | Ok prepared =>
            obtain ⟨⟨ty, inp3⟩, binder, h⟩ := bind_eq_ok h
            iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨result, auxCtors, h⟩ := bind_eq_ok h
            have fields3 := nestedBindFields binder
            have sameEnv : inp3.env = inp1.env := by rw [fields3, fields2]
            have tail := auxCtorLoopNames us params j n _ _ _ _ _ auxCtors
              local1 (sameEnv.symm ▸ auxNamed) (sameEnv.symm ▸ names1.tables) (sameEnv.symm ▸ names1.compact)
            cases result with
            | inr err =>
              obtain ⟨err, next, declined⟩ := err
              obtain ⟨fields4, names4, local4⟩ := tail
              cases Result.ok_injective h
              rw [sameEnv] at names4
              exact ⟨by rw [fields4, fields3, fields2, fields1], names1.trans names4, local4⟩
            | inl built =>
              obtain ⟨self2, inp4, auxctors⟩ := built
              obtain ⟨fields4, names4, local4⟩ := tail
              iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              rw [sameEnv] at names4
              exact ⟨by rw [fields4, fields3, fields2, fields1], names1.trans names4, local4⟩
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨rfl, .refl tables compact, localNone⟩

private abbrev NestedReplaceResult :=
  core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input

structure NestedInputNames (inp out : parse.Input) : Prop where
  fields : out = { inp with t := out.t, env := out.env }
  env : NestedNameFrame inp.env out.env

private theorem NestedInputNames.trans {a b c : parse.Input}
    (ab : NestedInputNames a b) (bc : NestedInputNames b c) : NestedInputNames a c :=
  ⟨by rw [bc.fields, ab.fields], ab.env.trans bc.env⟩

private theorem NestedInputNames.onlyTerms {a b : parse.Input}
    (ht : NameTablesOK a.env) (hc : a.env.compact_name_intern = none)
    (fields : b = { a with t := b.t }) : NestedInputNames a b := by
  have ee := congrArg parse.Input.env fields
  change b.env = a.env at ee
  refine ⟨?_, ee.symm ▸ NestedNameFrame.refl ht hc⟩
  rw [ee]
  exact fields

private theorem replaceUncachedLoopNames (e f n : U32) (empty : Bool) (np : Usize) (f1 n1 : U32)
    (empty1 : Bool) (np1 : Usize) (args : small_args.Arguments) (d : alloc.sync.Arc env.Decl)
    (all : alloc.vec.Vec U32) (i : U32) (v : alloc.vec.Vec U32) (i1 : U32) (i2 i3 : Usize) (v1 : alloc.vec.Vec U32)
    (b b1 : Bool) (i4 : Usize) (i5 i6 : U32) (b2 b3 : Bool) (o : Option (alloc.sync.Arc env.Identity))
    (us : smallvec.SmallVec (Array U32 4#usize) U32) (nested : U32) :
    ∀ (self : inductive.Nested) (input : parse.Input) (result : Option U32) («at» : Usize) (out : NestedReplaceResult),
      inductive.Nested.replace_uncached_loop self input e f n empty np f1 n1 empty1 np1 args d all i v i1 i2 i3 v1
        b b1 i4 i5 i6 b2 b3 o us nested result «at» = .ok out →
      self.local_names = none → NameTablesOK input.env → input.env.compact_name_intern = none →
      NestedInputNames input out.2.2 ∧ out.2.1.local_names = none := by
  partial_induct inductive.Nested.replace_uncached_loop
  intro loop ih self inp result atIndex out run localNames tables compact
  dsimp only at run
  obtain ⟨step, branch, run⟩ := bind_eq_ok run
  split at branch
  · iterate 4 obtain ⟨_, _, branch⟩ := bind_eq_ok branch
    obtain ⟨⟨r, self1, inp1⟩, auxCall, branch⟩ := bind_eq_ok branch
    obtain ⟨fields1, names1, local1⟩ := addAuxNames localNames tables compact auxCall
    have entryFrame : NestedInputNames inp inp1 := ⟨fields1, names1⟩
    cases r with
    | Err code =>
      cases Result.ok_injective branch
      cases Result.ok_injective run
      exact ⟨entryFrame, local1⟩
    | Ok aux =>
      obtain ⟨⟨self2, inp2, result2⟩, select, branch⟩ := bind_eq_ok branch
      have ⟨fields2, env2, selfEq⟩ :
          inp2 = { inp1 with t := inp2.t } ∧ inp2.env = inp1.env ∧ self2 = self1 := by
        split at select
        · iterate 5 obtain ⟨_, _, select⟩ := bind_eq_ok select
          cases Result.ok_injective select
          exact ⟨rfl, rfl, rfl⟩
        · cases Result.ok_injective select
          exact ⟨rfl, rfl, rfl⟩
      simp only [lift, bind_ok] at branch
      cases Result.ok_injective branch
      obtain ⟨names2, local2⟩ := ih _ _ _ _ _ run (selfEq.symm ▸ local1)
        (env2.symm ▸ names1.tables) (env2.symm ▸ names1.compact)
      exact ⟨entryFrame.trans ((NestedInputNames.onlyTerms names1.tables names1.compact fields2).trans names2), local2⟩
  · obtain ⟨_, _, branch⟩ := bind_eq_ok branch
    cases Result.ok_injective branch
    cases Result.ok_injective run
    exact ⟨.onlyTerms tables compact rfl, localNames⟩

private theorem replaceUncachedLoopNamesCall {self : inductive.Nested} {input : parse.Input}
    {e f n : U32} {empty : Bool} {np : Usize} {f1 n1 : U32} {empty1 : Bool} {np1 : Usize}
    {args : small_args.Arguments} {d : alloc.sync.Arc env.Decl} {all : alloc.vec.Vec U32} {i : U32}
    {v : alloc.vec.Vec U32} {i1 : U32} {i2 i3 : Usize} {v1 : alloc.vec.Vec U32} {b b1 : Bool} {i4 : Usize}
    {i5 i6 : U32} {b2 b3 : Bool} {o : Option (alloc.sync.Arc env.Identity)}
    {us : smallvec.SmallVec (Array U32 4#usize) U32} {nested : U32} {result : Option U32} {«at» : Usize}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input}
    (h : inductive.Nested.replace_uncached_loop self input e f n empty np f1 n1 empty1 np1 args d all i v i1 i2 i3 v1
        b b1 i4 i5 i6 b2 b3 o us nested result «at» = Result.ok out) :
    self.local_names = none → NameTablesOK input.env → input.env.compact_name_intern = none →
    NestedInputNames input out.2.2 ∧ out.2.1.local_names = none :=
  replaceUncachedLoopNames e f n empty np f1 n1 empty1 np1 args d all i v i1 i2 i3 v1 b b1 i4 i5 i6 b2 b3
    o us nested self input result «at» out h

private theorem NestedInputNames.moreTerms {a b : parse.Input} {t : term.Terms}
    (ab : NestedInputNames a b) : NestedInputNames a { b with t } :=
  ab.trans (.onlyTerms ab.env.tables ab.env.compact rfl)

private theorem NestedInputNames.beforeTerms {a b : parse.Input} {t : term.Terms}
    (tables : NameTablesOK a.env) (compact : a.env.compact_name_intern = none)
    (ab : NestedInputNames { a with t } b) : NestedInputNames a b :=
  (NestedInputNames.onlyTerms (a := a) (b := { a with t }) tables compact rfl).trans ab

private def NestedNamesSpec
    (fn : inductive.Nested → parse.Input → U32 → Result NestedReplaceResult) : Prop :=
  ∀ self inp e out, fn self inp e = .ok out →
    self.local_names = none → NameTablesOK inp.env → inp.env.compact_name_intern = none →
    NestedInputNames inp out.2.2 ∧ out.2.1.local_names = none

private theorem replaceBinaryNames {replace : inductive.Nested → parse.Input → U32 → Result NestedReplaceResult}
    (ih : NestedNamesSpec replace) (mk : U32 → U32 → expr_ast.Node)
    (self : inductive.Nested) (inp : parse.Input) (a b : U32) (out : NestedReplaceResult)
    (run : (do
      let (r, self1, input1) ← replace self inp a
      match r with
      | .Ok val =>
        let (r1, self2, input2) ← replace self1 input1 b
        match r1 with
        | .Ok val1 =>
          let (i, t) ← term.Terms.node input2.t (mk val val1)
          Result.ok (core.result.Result.Ok i, self2, { input2 with t })
        | .Err _ => Result.ok (r1, self2, input2)
      | .Err _ => Result.ok (r, self1, input1)) = .ok out)
    (localNames : self.local_names = none) (tables : NameTablesOK inp.env) (compact : inp.env.compact_name_intern = none) :
    NestedInputNames inp out.2.2 ∧ out.2.1.local_names = none := by
  obtain ⟨⟨r1, state1, inp1⟩, step1, run⟩ := bind_eq_ok run
  obtain ⟨before, local1⟩ := ih _ _ _ _ step1 localNames tables compact
  cases r1 with
  | Err err => cases Result.ok_injective run; exact ⟨before, local1⟩
  | Ok val1 =>
    obtain ⟨⟨r2, state2, inp2⟩, step2, run⟩ := bind_eq_ok run
    obtain ⟨after, local2⟩ := ih _ _ _ _ step2 local1 before.env.tables before.env.compact
    cases r2 with
    | Err err => cases Result.ok_injective run; exact ⟨before.trans after, local2⟩
    | Ok val2 =>
      obtain ⟨⟨i, t⟩, _, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      exact ⟨(before.trans after).moreTerms, local2⟩

private theorem nestedReplaceNames : NestedNamesSpec inductive.Nested.replace := by
  refine inductive.Nested.replace.fixpoint_induct NestedNamesSpec NestedNamesSpec
    (by unfold NestedNamesSpec; admissible_call_eq_ok)
    (by unfold NestedNamesSpec; admissible_call_eq_ok) ?_ ?_
  · intro uncached ih self inp e out run localNames tables compact
    unwind run
    all_goals first
      | (cases Result.ok_injective run; exact ⟨.onlyTerms tables compact rfl, localNames⟩)
      | (have pass := ih _ _ _ _ (by assumption) localNames tables compact
         cases Result.ok_injective run
         exact pass)
  · intro replace ih self inp e out run localNames tables compact
    obtain ⟨hit, hhit, run⟩ := bind_eq_ok run
    cases hit with
    | none =>
      simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at run
      obtain ⟨nv, _, run⟩ := bind_eq_ok run
      cases nv with
      | App a b => exact replaceBinaryNames ih .App self inp a b out run localNames tables compact
      | Lam a b => exact replaceBinaryNames ih .Lam self inp a b out run localNames tables compact
      | Pi a b => exact replaceBinaryNames ih .Pi self inp a b out run localNames tables compact
      | Proj n i a =>
        obtain ⟨⟨r, _, _⟩, call, run⟩ := bind_eq_ok run
        obtain ⟨pass, local1⟩ := ih _ _ _ _ call localNames tables compact
        cases r with
        | Err _ => cases Result.ok_injective run; exact ⟨pass, local1⟩
        | Ok _ =>
          obtain ⟨_, _, run⟩ := bind_eq_ok run
          cases Result.ok_injective run
          exact ⟨pass.moreTerms, local1⟩
      | Let a b c =>
        obtain ⟨⟨r, _, _⟩, first, run⟩ := bind_eq_ok run
        obtain ⟨pass1, local1⟩ := ih _ _ _ _ first localNames tables compact
        cases r with
        | Err _ => cases Result.ok_injective run; exact ⟨pass1, local1⟩
        | Ok _ =>
          obtain ⟨⟨r, _, _⟩, second, run⟩ := bind_eq_ok run
          obtain ⟨pass2, local2⟩ := ih _ _ _ _ second local1 pass1.env.tables pass1.env.compact
          cases r with
          | Err _ => cases Result.ok_injective run; exact ⟨pass1.trans pass2, local2⟩
          | Ok _ =>
            obtain ⟨⟨r, _, _⟩, third, run⟩ := bind_eq_ok run
            obtain ⟨pass3, local3⟩ := ih _ _ _ _ third local2 pass2.env.tables pass2.env.compact
            cases r with
            | Err _ => cases Result.ok_injective run; exact ⟨(pass1.trans pass2).trans pass3, local3⟩
            | Ok _ =>
              obtain ⟨_, _, run⟩ := bind_eq_ok run
              cases Result.ok_injective run
              exact ⟨((pass1.trans pass2).trans pass3).moreTerms, local3⟩
      | _ =>
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        exact ⟨.onlyTerms tables compact rfl, localNames⟩
    | some hit =>
      unwind run
      all_goals first
        | exact False.elim (vis_not_ok run)
        | (cases Result.ok_injective run; exact ⟨.onlyTerms tables compact rfl, localNames⟩)
        | (have pass := replaceUncachedLoopNamesCall run localNames tables compact
           exact ⟨pass.1.beforeTerms tables compact, pass.2⟩)

theorem replaceCtorsNames {self next : inductive.Nested} {inp out : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.Nested.replace_ctors self inp = .ok (r, next, out))
    (localNames : self.local_names = none) (tables : NameTablesOK inp.env)
    (compact : inp.env.compact_name_intern = none) :
    NestedInputNames inp out ∧ next.local_names = none := by
  have work : ∀ (self : inductive.Nested) (inp : parse.Input) (idx : Usize) r,
      inductive.Nested.replace_ctors_loop self inp idx = .ok r →
      self.local_names = none → NameTablesOK inp.env → inp.env.compact_name_intern = none →
      NestedInputNames inp r.2.2 ∧ r.2.1.local_names = none := by
    partial_induct inductive.Nested.replace_ctors_loop
    intro loop ih self inp idx r h localNames tables compact
    dsimp only at h
    split at h
    · iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨.onlyTerms tables compact rfl, localNames⟩
      · obtain ⟨⟨prepared, inp1⟩, instantiate, h⟩ := bind_eq_ok h
        have pass1 := NestedInputNames.onlyTerms tables compact (nestedInstantiateFields instantiate)
        cases prepared with
        | Err _ =>
          cases Result.ok_injective h
          exact ⟨pass1, localNames⟩
        | Ok applied =>
          obtain ⟨⟨replaced, state, inp2⟩, replace, h⟩ := bind_eq_ok h
          obtain ⟨pass2, local2⟩ :=
            nestedReplaceNames _ _ _ _ replace localNames pass1.env.tables pass1.env.compact
          cases replaced with
          | Err _ =>
            cases Result.ok_injective h
            exact ⟨pass1.trans pass2, local2⟩
          | Ok rewritten =>
            obtain ⟨⟨_, inp3⟩, bindCall, h⟩ := bind_eq_ok h
            have pass3 := NestedInputNames.onlyTerms pass2.env.tables pass2.env.compact (nestedBindFields bindCall)
            obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
            obtain ⟨nextIdx, _, h⟩ := bind_eq_ok h
            obtain ⟨pass4, local4⟩ := ih _ _ _ _ h local2 pass3.env.tables pass3.env.compact
            exact ⟨((pass1.trans pass2).trans pass3).trans pass4, local4⟩
    · cases Result.ok_injective h
      exact ⟨.onlyTerms tables compact rfl, localNames⟩
  exact work _ _ _ _ h localNames tables compact

/-- Recursor-name allocation keeps the input's declarations, including on a name collision. -/
theorem nestedRecursorNameFrame {inp out : parse.Input} {nst : inductive.Nested}
    {inds : Slice inductive.Ind} {recnames : Slice U32}
    {r : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U32))
      (error_ast.Error error.Diagnostic)}
    (h : inductive.Nested.recursor_names nst inp inds recnames = .ok (r, out))
    (tables : NameTablesOK inp.env) (compact : inp.env.compact_name_intern = none)
    {rows : U32 → Option env.Decl} (rowMap : EnvRows inp.env rows) :
    out = { inp with env := out.env } ∧ NestedInputNames inp out ∧
    ∀ names map, r = .Ok (names, map) →
      names.val = recnames.val ++ map.val.map Prod.fst ∧ ∀ p ∈ map.val, rows p.2 = none := by
  have work : ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind))
      (s : parse.Input) (names : alloc.vec.Vec U32) (map : alloc.vec.Vec (U32 × U32)) result,
      inductive.Nested.recursor_names_loop inds it nst s names map = .ok result →
      NameTablesOK s.env → s.env.compact_name_intern = none → EnvRows s.env rows →
      (names.val = recnames.val ++ map.val.map Prod.fst) → (∀ p ∈ map.val, rows p.2 = none) →
      result.2 = { s with env := result.2.env } ∧ NestedNameFrame s.env result.2.env ∧
      ∀ finalNames finalMap, result.1 = .Ok (finalNames, finalMap) →
        finalNames.val = recnames.val ++ finalMap.val.map Prod.fst ∧
          ∀ p ∈ finalMap.val, rows p.2 = none := by
    partial_induct inductive.Nested.recursor_names_loop
    intro loop ih it s names map result run nt cn er acc fresh
    obtain ⟨⟨next, nextIt⟩, hNext, run⟩ := bind_eq_ok run
    cases next with
    | none =>
      cases Result.ok_injective run
      refine ⟨rfl, .refl nt cn, ?_⟩
      intro finalNames finalMap accepted
      cases core.result.Result.Ok.inj accepted
      exact ⟨acc, fresh⟩
    | some entry =>
      obtain ⟨idx, member⟩ := entry
      obtain ⟨⟨old, firstEnv⟩, holdName, run⟩ := bind_eq_ok run
      obtain ⟨_, start, run⟩ := bind_eq_ok run
      iterate 2 obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨_, digits, run⟩ := bind_eq_ok run
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨_, render, run⟩ := bind_eq_ok run
      obtain ⟨⟨new, nextEnv⟩, hnewName, run⟩ := bind_eq_ok run
      have oldPrefix : sbv "rec" <+: bv (toStr "rec") := by
        rw [bv_strOfString (strOfString_toStr (lit_fits "rec" (by decide)))]
      obtain ⟨first, _⟩ := recNameFrame nt cn oldPrefix holdName
      obtain ⟨second, _⟩ := recNameFrame first.tables first.compact
        (recNameSuffix start digits render) hnewName
      have both := first.trans second
      obtain ⟨taken, hTaken, run⟩ := bind_eq_ok run
      split at run
      · obtain ⟨_, _, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        exact ⟨rfl, both, fun _ _ accepted => by cases accepted⟩
      · rename_i notTaken
        have free : rows new = none := taken_false_rows (er.kept both.declarations)
          (by have eq : taken = false := Bool.eq_false_of_not_eq_true notTaken; simpa only [eq] using hTaken)
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
        simp only [Aeneas.Std.uncurry_apply_pair] at run
        split at run
        · obtain ⟨_, _, run⟩ := bind_eq_ok run
          cases Result.ok_injective run
          exact ⟨rfl, both, fun _ _ accepted => by cases accepted⟩
        · obtain ⟨_, _, run⟩ := bind_eq_ok run
          obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
          simp only [Aeneas.Std.uncurry_apply_pair] at run
          split at run
          · obtain ⟨_, _, run⟩ := bind_eq_ok run
            cases Result.ok_injective run
            exact ⟨rfl, both, fun _ _ accepted => by cases accepted⟩
          · obtain ⟨names', pushNames, run⟩ := bind_eq_ok run
            obtain ⟨map', pushMap, run⟩ := bind_eq_ok run
            have namesEq := vecPushValues pushNames
            have mapEq := vecPushValues pushMap
            have appended : names'.val = recnames.val ++ map'.val.map Prod.fst := by
              simp only [namesEq, mapEq, acc, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
            have freeMap : ∀ p ∈ map'.val, rows p.2 = none := by
              intro p mem
              rw [mapEq, List.mem_append, List.mem_singleton] at mem
              rcases mem with mem | rfl
              · exact fresh _ mem
              · exact free
            obtain ⟨shape, frame, final⟩ := ih _ _ _ _ _ run both.tables both.compact
              (er.kept both.declarations) appended freeMap
            exact ⟨shape, both.trans frame, final⟩
  unfold inductive.Nested.recursor_names at h
  obtain ⟨prior, hprior, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
  have priorEq : prior.val = recnames.val := by
    unfold alloc.slice.Slice.to_vec at hprior
    obtain ⟨copy, step, hprior⟩ := bind_eq_ok hprior
    cases Result.ok_injective hprior
    have spec := Slice.clone_spec (s := recnames) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
    rw [step, WP.spec_ok] at spec
    exact (congrArg Slice.val spec).symm
  obtain ⟨shape, frame, final⟩ := work _ _ _ _ _ h tables compact rowMap
    (by simpa [alloc.vec.Vec.new] using priorEq) (by simp [alloc.vec.Vec.new])
  change out = { inp with env := out.env } at shape
  exact ⟨shape, ⟨by rw [shape], frame⟩, final⟩

theorem NestedInputNames.cached {inp out : parse.Input}
    (pass : NestedInputNames inp out) (cache : CachedContextOK inp) : CachedContextOK out := by
  have ctx : out.context = inp.context := by rw [pass.fields]
  have views : out.views = inp.views := by rw [pass.fields]
  have generations : out.generations = inp.generations := by rw [pass.fields]
  obtain ⟨known, dead, bound, consistent⟩ := cache
  refine ⟨?_, ctx.symm ▸ dead, by rwa [ctx, generations], ?_⟩
  · intro i text answer listed actual
    rw [ctx, resolve_nonlive_env dead]
    exact known i text answer listed (by rw [← ctx]; exact actual)
  · intro text fixed answer spelled
    have same := spelling_eq_of_name_lookup (inp := inp) (inp' := out) views
      pass.env.declarations.1 (pass.env.spelling text fixed)
    rw [ctx, resolve_nonlive_env dead]
    exact consistent text fixed answer (by rw [← same]; exact spelled)

private theorem NestedInputNames.envOK {inp out : parse.Input} {rows : U32 → Option env.Decl}
    (pass : NestedInputNames inp out)
    (env : EnvOK out.t inp.env inp.context rows) : EnvOK out.t out.env out.context rows := by
  have ctx : out.context = inp.context := by rw [pass.fields]
  rw [ctx]
  exact env.intern pass.env.declarations pass.env.growth (fun _ => ⟨pass.env.tables.1, pass.env.names⟩)
    (fun _ text n lookup _ => pass.env.tables.2.2.2.2.2.1 text n lookup) pass.env.nameMapFlat

theorem NestedInputNames.rowsKept {inp out : parse.Input}
    (pass : NestedInputNames inp out) : RowsKept inp.env out.env := by
  intro n d hit
  exact ⟨d, by rwa [pass.env.declarations.1], .refl _⟩

/-! ### Parameter scope and level copying -/

private theorem checkerLocalBase {a b : check.Checker} {ty result : U32}
    {value binder : Option U32}
    (call : check.Checker.local a ty value binder = .ok (result, b)) :
    b.en.t.scope.base_len = a.en.t.scope.base_len := by
  unfold check.Checker.local at call
  obtain ⟨⟨idx, en⟩, push, call⟩ := bind_eq_ok call
  have keep : en.t = a.en.t := by
    unfold nbe.Engine.push_local at push
    unwind push
    cases Result.ok_injective push
    rfl
  unwind call using [terms_node_base_len]
  all_goals
    cases Result.ok_injective call
    rw [← keep]
    assumption

private theorem checkedLocalBase {G : Ghost} {Δ : Ctx} {a b : check.Checker}
    {ty out : U32} {binder : Option U32}
    (inv : Inv (engineWorld a.en) G Δ a.en)
    (call : check.Checker.checked_local a ty binder = .ok (.Ok out, b)) :
    b.en.t.scope.base_len = a.en.t.scope.base_len := by
  unfold check.Checker.checked_local at call
  obtain ⟨⟨r, checked⟩, infer, call⟩ := bind_eq_ok call
  cases r with
  | Err err => cases (Prod.mk.inj (Result.ok_injective call)).1
  | Ok _ =>
    unfold nbe.Engine.infer_term at infer
    obtain ⟨⟨value, en⟩, hinfer, infer⟩ := bind_eq_ok infer
    cases value with
    | Err fail =>
      obtain ⟨_, eq⟩ := verdict_err (f := fail) infer
      cases eq
    | Ok val =>
      obtain ⟨_, hchecked⟩ := verdict_ok (v := val) infer
      subst checked
      have root : EnvRep (EngineRd a.en) nbe.ROOT CEnv.empty := envRep_root_id inv.cache.substRoots
      have allows : (G.handles.env nbe.ROOT).Allows Δ := by rw [inv.cache.substRootsOrigin.1]; trivial
      obtain ⟨_, engine, _⟩ := engine_infer_sound (engineWorld a.en) inv root CEnv.Below.root allows hinfer
      obtain ⟨⟨u, b'⟩, localCall, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact (checkerLocalBase localCall).trans (congrArg (fun t => t.scope.base_len) engine.sameT)

private theorem paramLocalsScopedFrame {rows : U32 → Option env.Decl} :
    ∀ (iter : core.ops.range.Range Usize) (ck : check.Checker) (ty : U32)
      (params : alloc.vec.Vec U32)
      (out : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker),
      inductive.param_locals_loop iter ck ty params = Result.ok out →
      ∀ params' ck', out = (.Ok params', ck') →
      ∀ (G : Ghost) (Δ : Ctx), Inv (engineWorld ck.en) G Δ ck.en → OuterOK rows ck.en →
        GadgetsInv ck.en.t rows ck.gadgets →
        ∀ qs, RawScoped ck.en.t.scope ty (paramsF qs) →
        OpenedRun ck.en.t.scope ck.en.locals params.val qs → ValueFree ck.en.locals qs →
        TeleScoped (fun _ => False) qs →
        ∃ G' qs', QuotePost rows G Δ ck.en ck'.en G' ∧ GadgetsInv ck'.en.t rows ck'.gadgets ∧
          OpenedRun ck'.en.t.scope ck'.en.locals params'.val qs' ∧ ValueFree ck'.en.locals qs' ∧ TeleScoped (fun _ => False) qs' ∧
          ck'.en.t.scope.base_len = ck.en.t.scope.base_len := by
  partial_induct inductive.param_locals_loop
  intro loop ih iter ck ty params out h params' ck' hout G Δ hi ho hg qs hty hopened hfree teleScoped
  subst hout
  obtain ⟨⟨item, it⟩, -, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases item with
  | none =>
    obtain ⟨hparams, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases hparams
    exact ⟨G, qs, .refl hi ho, hg, hopened, hfree, teleScoped, rfl⟩
  | some _ =>
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
    obtain ⟨view, hview, h⟩ := bind_eq_ok h
    cases view with
    | Pi a b =>
      obtain ⟨raw, hraw, hf⟩ := hty
      obtain ⟨node, hcell⟩ := rawTermDenotes_cell hraw
      have hp := view_node_cell hview hcell
      subst node
      obtain ⟨ra, rb, rfl, ha, hb⟩ := raw_inv hcell hraw
      obtain ⟨⟨domain, ckU⟩, hu, h⟩ := bind_eq_ok h
      obtain ⟨g, rfl, _, hgU, hstrip⟩ := unannotated_gadgets ho.env.table ho.store.terms.store hg hu
      obtain ⟨ra', ha', hun⟩ := hstrip ra ha
      obtain ⟨⟨r, ckL⟩, hl, h⟩ := bind_eq_ok h
      cases r with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok v =>
        obtain ⟨x, hx, hloc, -, hxN, -, hxcell, -, -, -, hgL, G1, hq1, -⟩ :=
          checked_local_ok (ck := { ck with gadgets := some g }) hi ho hl
        have post : QuotePost rows G Δ ck.en ckL.en G1 := hq1
        obtain ⟨p, hpush, h⟩ := bind_eq_ok h
        obtain ⟨⟨body, t⟩, hsubst, h⟩ := bind_eq_ok h
        have slot : ckL.en.locals.val[x.val]? = some (domain, none) := by
          rw [hloc, hx]
          simp
        have hv : VarOK ckL.en.t.scope ckL.en.locals v (x, ra') := ⟨domain, none, hxcell, slot, ha'.mono hxN.cells⟩
        have past (q : U32 × RawTerm) (hq : q ∈ qs) : q.1.val < x.val := by
          obtain ⟨_, hqv⟩ := forall₂_mem_right hopened.1 hq
          rw [hx]
          exact hqv.lt_len
        have opened : OpenedRun ckL.en.t.scope ckL.en.locals p.val (qs ++ [(x, ra')]) := by
          rw [Layered.Nbe.vec_push hpush]
          exact (hopened.grow hxN post.locals).push hv past
        have free : ValueFree ckL.en.locals (qs ++ [(x, ra')]) := by
          intro q hq t v hentry
          rw [List.mem_append, List.mem_singleton] at hq
          rcases hq with hq | rfl
          · exact hfree.grow' hopened post.locals q hq t v hentry
          · rw [slot] at hentry
            exact (Prod.mk.inj (Option.some.inj hentry)).2.symm
        obtain ⟨hq2, hbody⟩ := subst_post post.inv post.outer (by rw [hloc]; simp)
          (hb.mono hxN.cells) (.free hxcell) hsubst
        have hg2 : GadgetsInv t rows ckL.gadgets := hgU.of_eq hgL
          (hxN.trans hq2.xN) (post.xL.trans hq2.xL)
        have tele : TeleScoped (fun _ => False) (qs ++ [(x, ra')]) :=
          TeleScoped.append teleScoped ⟨fun i hi => hf i (.inl (freeIn_unannotates hun hi)), trivial⟩
        have bodyScoped : RawScoped t.scope body (paramsF (qs ++ [(x, ra')])) := by
          refine ⟨_, hbody, fun i hi => ?_⟩
          rcases freeIn_substBlock hi with inBody | ⟨value, mem, isFree⟩
          · rcases hf i (.inr inBody) with bad | ⟨q, hq, nameEq⟩
            · exact bad.elim
            · exact .inr ⟨q, List.mem_append_left _ hq, nameEq⟩
          · have eq := List.mem_singleton.mp mem
            subst value
            exact .inr ⟨(x, ra'), List.mem_append_right _ List.mem_cons_self,
              congrArg UScalar.val isFree⟩
        obtain ⟨G', qs', hq3, hg', hop', hfree', tele', base'⟩ := ih _ _ _ _ _ h _ _ rfl G1 Δ hq2.inv hq2.outer hg2
          _ bodyScoped (opened.grow hq2.xN hq2.locals) (free.grow' opened hq2.locals) tele
        exact ⟨G', qs', (post.trans hq2).trans hq3, hg', hop', hfree', tele',
          base'.trans ((terms_subst_base_len hsubst).trans (checkedLocalBase (a := { ck with gadgets := some g }) hi hl))⟩
    | _ =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1



private theorem setNestedCountLoop (nested : Usize) (orig : List inductive.Ind) :
    ∀ (it : core.slice.iter.IterMut inductive.Ind)
      (back : core.slice.iter.IterMut inductive.Ind → core.slice.iter.IterMut inductive.Ind)
      (out : core.slice.iter.IterMut inductive.Ind),
      inductive.Nested.set_nested_count_loop it back nested = .ok out →
      it.slice.val = orig → ∀ expected,
      (∀ final : core.slice.iter.IterMut inductive.Ind, final.slice.val.length = orig.length →
        (∀ j (hj : j < orig.length), it.i ≤ j →
          final.slice.val[j]? = some { orig[j]'hj with nested }) →
        (back final).slice.val = expected) →
      out.slice.val = expected := by
  partial_induct inductive.Nested.set_nested_count_loop
  intro loop ih it back out h same expected mk
  unfold core.slice.iter.IteratorIterMut.next at h
  dsimp only at h
  split at h
  · rename_i hlt
    have indexed : it.i < orig.length := by rw [← same]; simpa [Slice.len] using hlt
    simp only [bind_ok] at h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    refine ih _ _ _ h same expected fun final length values => ?_
    apply mk _ (by simp [Slice.setAtNat, Slice.from_val, length])
    intro j hj before
    simp only [Slice.setAtNat, Slice.from_val]
    by_cases atJ : it.i = j
    · subst j
      rw [List.getElem?_set_self (by omega)]
      have eq : it.slice[it.i] = orig[it.i] := List.getElem_of_eq same _
      rw [eq]
    · rw [List.getElem?_set_ne atJ]
      exact values j hj (show it.i + 1 ≤ j by omega)
  · rename_i exhausted
    simp only [bind_ok] at h
    cases Result.ok_injective h
    apply mk it (by rw [same])
    intro j hj before
    have : it.i < it.slice.len := by simp [Slice.len, same]; omega
    exact (exhausted this).elim

theorem setNestedCount {before after : inductive.Nested} {nested : Usize}
    (h : inductive.Nested.set_nested_count before nested = .ok after) :
    after = { before with inds := after.inds } ∧
      after.inds.val = before.inds.val.map (fun d => { d with nested }) := by
  unfold inductive.Nested.set_nested_count at h
  simp only [MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
    core.slice.Slice.iter_mut, bind_ok] at h
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  simp only [bind_ok] at h
  obtain ⟨res, loop, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  refine ⟨rfl, ?_⟩
  have values := setNestedCountLoop nested before.inds.val _ _ _ loop rfl
    (before.inds.val.map (fun d => { d with nested })) (fun final length read => by
      apply List.ext_getElem?
      intro i
      by_cases existsIndex : i < before.inds.val.length
      · rw [read i existsIndex (Nat.zero_le _)]
        simp [existsIndex]
      · have tooLarge : before.inds.val.length ≤ i := by omega
        rw [List.getElem?_eq_none (by rwa [length]), List.getElem?_eq_none (by simpa using tooLarge)])
  simpa [alloc.vec.Vec.val, alloc.vec.Vec.deref, Slice.from_val] using values

private def LevelCopyStep (self : inductive.LevelCopy) (t : term.Terms)
    (out : U32 × inductive.LevelCopy × term.Terms) : Prop :=
  LevelSteps t out.2.2 ∧ out.2.1.ls = self.ls ∧ out.2.1.copied = self.copied ∧
  (StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
    out.1.val < arenaLen out.2.2.u.levels)

private theorem levelCopyMax {self : inductive.LevelCopy} {t : term.Terms} {a b : U32}
    {out : U32 × inductive.LevelCopy × term.Terms}
    (ha : a.val < arenaLen t.u.levels) (hb : b.val < arenaLen t.u.levels)
    (run : inductive.LevelCopy.mk_max self t a b = .ok out) :
    LevelCopyStep self t out := by
  unfold inductive.LevelCopy.mk_max at run
  obtain ⟨⟨b1, k1⟩, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨b2, k2⟩, -, run⟩ := bind_eq_ok run
  simp only [Aeneas.Std.uncurry_apply_pair] at run
  obtain ⟨bz, -, run⟩ := bind_eq_ok run
  obtain ⟨s, hs, run⟩ := bind_eq_ok run
  cases s with
  | inr res =>
    have hres : res = (a, self, t) ∨ res = (b, self, t) := by
      cases bz with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hs; cases Result.ok_injective hs
      | true =>
        simp only [↓reduceIte] at hs
        obtain ⟨b3, -, hs⟩ := bind_eq_ok hs
        cases b3 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at hs; cases Result.ok_injective hs
        | true =>
          simp only [↓reduceIte] at hs
          split at hs <;> (cases Result.ok_injective hs; first | exact .inl rfl | exact .inr rfl)
    cases Result.ok_injective run
    rcases hres with rfl | rfl
    · exact ⟨.refl, rfl, rfl, fun _ _ _ => ha⟩
    · exact ⟨.refl, rfl, rfl, fun _ _ _ => hb⟩
  | inl _ =>
    dsimp only at run
    split at run
    · cases Result.ok_injective run; exact ⟨.refl, rfl, rfl, fun _ _ _ => ha⟩
    · obtain ⟨b3, -, run⟩ := bind_eq_ok run
      cases b3 with
      | true => simp only [↓reduceIte] at run; cases Result.ok_injective run; exact ⟨.refl, rfl, rfl, fun _ _ _ => hb⟩
      | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨b4, -, run⟩ := bind_eq_ok run
      cases b4 with
      | true => simp only [↓reduceIte] at run; cases Result.ok_injective run; exact ⟨.refl, rfl, rfl, fun _ _ _ => ha⟩
      | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨_, -, run⟩ := bind_eq_ok run
      obtain ⟨u, -, run⟩ := bind_eq_ok run
      obtain ⟨s1, hs1, run⟩ := bind_eq_ok run
      cases s1 with
      | inr res =>
        have hres : res = (b, self, t) := by
          cases u with
          | Max x y =>
            dsimp only at hs1
            split at hs1
            · cases Result.ok_injective hs1; rfl
            · split at hs1
              · cases Result.ok_injective hs1; rfl
              · cases Result.ok_injective hs1
          | _ => cases Result.ok_injective hs1
        cases Result.ok_injective run
        subst hres; exact ⟨.refl, rfl, rfl, fun _ _ _ => hb⟩
      | inl _ =>
        obtain ⟨_, -, run⟩ := bind_eq_ok run
        obtain ⟨u1, -, run⟩ := bind_eq_ok run
        obtain ⟨s2, hs2, run⟩ := bind_eq_ok run
        cases s2 with
        | inr res =>
          have hres : res = (a, self, t) := by
            cases u1 with
            | Max x y =>
              dsimp only at hs2
              split at hs2
              · cases Result.ok_injective hs2; rfl
              · split at hs2
                · cases Result.ok_injective hs2; rfl
                · cases Result.ok_injective hs2
            | _ => cases Result.ok_injective hs2
          cases Result.ok_injective run
          subst hres; exact ⟨.refl, rfl, rfl, fun _ _ _ => ha⟩
        | inl _ =>
          dsimp only at run
          split at run
          · split at run
            · cases Result.ok_injective run; exact ⟨.refl, rfl, rfl, fun _ _ _ => ha⟩
            · cases Result.ok_injective run; exact ⟨.refl, rfl, rfl, fun _ _ _ => hb⟩
          · obtain ⟨⟨l11, t1⟩, hlev, run⟩ := bind_eq_ok run
            cases Result.ok_injective run
            refine ⟨.step .refl hlev, rfl, rfl, fun hok hlw hi => ?_⟩
            obtain ⟨_, _, hw, _, _, read⟩ := terms_level_ok hok hlw hi hlev
            exact hw.mem.some_lt read

private theorem levelCopyIsNotZeroFields (t : term.Terms) :
    ∀ (self : inductive.LevelCopy) (l : U32) (out : Bool × inductive.LevelCopy),
      inductive.LevelCopy.is_not_zero self t l = .ok out →
      out.2.ls = self.ls ∧ out.2.copied = self.copied := by
  partial_induct inductive.LevelCopy.is_not_zero
  intro loop ih self l out run
  unwind run
  all_goals
    cases Result.ok_injective run
    first
    | exact ⟨rfl, rfl⟩
    | have next := ih _ _ _ (by assumption)
      exact next
    | have first := ih self _ _ (by assumption)
      have next := ih _ _ _ (by assumption)
      exact ⟨next.1.trans first.1, next.2.trans first.2⟩

private theorem levelCopyIMax {self : inductive.LevelCopy} {t : term.Terms} {a b : U32}
    {out : U32 × inductive.LevelCopy × term.Terms}
    (ha : a.val < arenaLen t.u.levels) (hb : b.val < arenaLen t.u.levels)
    (run : inductive.LevelCopy.mk_imax self t a b = .ok out) :
    LevelCopyStep self t out := by
  unfold inductive.LevelCopy.mk_imax at run
  obtain ⟨⟨positive, self1⟩, test, run⟩ := bind_eq_ok run
  obtain ⟨ls, memo⟩ := levelCopyIsNotZeroFields _ _ _ _ test
  have maxFrame (call : inductive.LevelCopy.mk_max self1 t a b = .ok out) : LevelCopyStep self t out := by
    obtain ⟨step, ls1, memo1, bound⟩ := levelCopyMax ha hb call
    exact ⟨step, ls1.trans ls, memo1.trans memo, bound⟩
  unwind run
  all_goals first
    | exact maxFrame run
    | (cases Result.ok_injective run
       first
       | exact ⟨.refl, ls, memo, fun _ _ _ => ha⟩
       | exact ⟨.refl, ls, memo, fun _ _ _ => hb⟩
       | refine ⟨.step .refl (by assumption), ls, memo, fun hok hlw hi => ?_⟩
         obtain ⟨_, _, hw, _, _, read⟩ := terms_level_ok hok hlw hi (by assumption)
         exact hw.mem.some_lt read)

private def LevelCopyTracked (t : term.Terms) (copy : inductive.LevelCopy) : Prop :=
  (∀ l ∈ copy.ls.val, l.val < arenaLen t.u.levels) ∧
  (∀ k l changed, (k, (l, changed)) ∈ copy.copied.contents.entries → l.val < arenaLen t.u.levels)

private theorem LevelCopyTracked.mono {t t' : term.Terms} {copy : inductive.LevelCopy}
    (h : LevelCopyTracked t copy) (w : LevelArenaWF t.u.levels) (w' : LevelArenaWF t'.u.levels)
    (x : ArenaExtends t.u.levels t'.u.levels) : LevelCopyTracked t' copy := by
  have le := arenaLen_le_of_extends w.mem w'.mem x
  exact ⟨fun l mem => (h.1 l mem).trans_le le, fun k l b mem => (h.2 k l b mem).trans_le le⟩

private theorem LevelCopyTracked.congr {t : term.Terms} {a b : inductive.LevelCopy}
    (h : LevelCopyTracked t a) (ls : b.ls = a.ls) (memo : b.copied = a.copied) : LevelCopyTracked t b := by
  unfold LevelCopyTracked at *
  rwa [ls, memo]

private theorem LevelCopyTracked.insert {t : term.Terms} {copy : inductive.LevelCopy}
    {k l : U32} {changed : Bool} {memo old}
    (h : LevelCopyTracked t copy) (bound : l.val < arenaLen t.u.levels)
    (insert : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher copy.copied k (l, changed) = .ok (old, memo)) :
    LevelCopyTracked t { copy with copied := memo } := by
  refine ⟨h.1, fun key value flag mem => ?_⟩
  rcases hashmap_insert_mem_u32 insert _ _ mem with ⟨_, equal⟩ | prior
  · have eq := (Prod.mk.inj equal).1
    rw [eq]
    exact bound
  · exact h.2 key value flag prior

private theorem levelCopyLevel :
    ∀ (self : inductive.LevelCopy) (t : term.Terms) (l : U32) (out : (U32 × Bool) × inductive.LevelCopy × term.Terms),
      inductive.LevelCopy.level self t l = .ok out →
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t → LevelCopyTracked t self →
      LevelSteps t out.2.2 ∧ LevelCopyTracked out.2.2 out.2.1 ∧ out.1.1.val < arenaLen out.2.2.u.levels := by
  partial_induct inductive.LevelCopy.level
  intro loop ih self t l out h hok hlw hi tracked
  obtain ⟨hit, lookup, h⟩ := bind_eq_ok h
  cases hit with
  | some entry =>
    obtain ⟨l', flag⟩ := entry
    cases Result.ok_injective h
    exact ⟨.refl, tracked, tracked.2 l l' flag (hashmap_get_mem_u32 lookup)⟩
  | none =>
    simp only [lift, bind_ok] at h
    obtain ⟨node, read, h⟩ := bind_eq_ok h
    have readCell := index_cell_iff.mp read
    rw [cast_usize_val] at readCell
    have lbound := hlw.mem.some_lt readCell
    cases node with
    | Zero =>
      obtain ⟨⟨_, _⟩, ins, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨.refl, tracked.insert lbound ins, lbound⟩
    | Param p =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨idx, _⟩, _, h⟩ := bind_eq_ok h
      cases idx with
      | none =>
        obtain ⟨⟨_, _⟩, ins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨.refl, tracked.insert lbound ins, lbound⟩
      | some i =>
        obtain ⟨value, readParam, h⟩ := bind_eq_ok h
        have bound := tracked.1 value (List.mem_of_getElem? (slice_index_usize_val readParam))
        obtain ⟨⟨_, _⟩, ins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨.refl, tracked.insert bound ins, bound⟩
    | Succ a =>
      obtain ⟨⟨⟨a1, changed⟩, copy1, t1⟩, call, h⟩ := bind_eq_ok h
      obtain ⟨steps, kept, bound⟩ := ih _ _ _ _ call hok hlw hi tracked
      obtain ⟨_, hok1, hw1, hi1, hx1⟩ := steps.ok hok hlw hi
      by_cases yes : changed = true
      · simp only [yes] at h
        obtain ⟨⟨value, t2⟩, level, h⟩ := bind_eq_ok h
        obtain ⟨_, _, hw2, _, hx2, cell⟩ := terms_level_ok hok1 hw1 hi1 level
        have outBound := hw2.mem.some_lt cell
        obtain ⟨⟨_, _⟩, ins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨.step steps level, (kept.mono hw1 hw2 hx2).insert outBound ins, outBound⟩
      · simp only [yes] at h
        have oldBound := lbound.trans_le (arenaLen_le_of_extends hlw.mem hw1.mem hx1)
        obtain ⟨⟨_, _⟩, ins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨steps, kept.insert oldBound ins, oldBound⟩
    | Max a b | IMax a b =>
      obtain ⟨⟨⟨a1, changedA⟩, copy1, t1⟩, callA, h⟩ := bind_eq_ok h
      obtain ⟨stepsA, keptA, boundA⟩ := ih _ _ _ _ callA hok hlw hi tracked
      obtain ⟨_, hok1, hw1, hi1, hx1⟩ := stepsA.ok hok hlw hi
      obtain ⟨⟨⟨b1, changedB⟩, copy2, t2⟩, callB, h⟩ := bind_eq_ok h
      obtain ⟨stepsB, keptB, boundB⟩ := ih _ _ _ _ callB hok1 hw1 hi1 keptA
      obtain ⟨_, hok2, hw2, hi2, hx2⟩ := stepsB.ok hok1 hw1 hi1
      have boundA2 := boundA.trans_le (arenaLen_le_of_extends hw1.mem hw2.mem hx2)
      have oldBound := lbound.trans_le (arenaLen_le_of_extends hlw.mem hw2.mem (hx1.trans hx2))
      by_cases yesA : changedA = true
      · simp only [yesA, ↓reduceIte] at h
        obtain ⟨⟨r, copy3, t3⟩, call, h⟩ := bind_eq_ok h
        have step : LevelCopyStep copy2 t2 (r, copy3, t3) := by
          first
          | exact levelCopyMax boundA2 boundB call
          | exact levelCopyIMax boundA2 boundB call
        obtain ⟨steps, ls, memo, bounded⟩ := step
        obtain ⟨_, _, hw3, _, hx3⟩ := steps.ok hok2 hw2 hi2
        have outBound := bounded hok2 hw2 hi2
        obtain ⟨⟨_, _⟩, ins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨(stepsA.trans stepsB).trans steps,
          ((keptB.mono hw2 hw3 hx3).congr ls memo).insert outBound ins, outBound⟩
      · simp only [yesA] at h
        by_cases yesB : changedB = true
        · simp only [yesB] at h
          obtain ⟨⟨r, copy3, t3⟩, call, h⟩ := bind_eq_ok h
          have step : LevelCopyStep copy2 t2 (r, copy3, t3) := by
            first
            | exact levelCopyMax boundA2 boundB call
            | exact levelCopyIMax boundA2 boundB call
          obtain ⟨steps, ls, memo, bounded⟩ := step
          obtain ⟨_, _, hw3, _, hx3⟩ := steps.ok hok2 hw2 hi2
          have outBound := bounded hok2 hw2 hi2
          obtain ⟨⟨_, _⟩, ins, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact ⟨(stepsA.trans stepsB).trans steps,
            ((keptB.mono hw2 hw3 hx3).congr ls memo).insert outBound ins, outBound⟩
        · simp only [yesB] at h
          obtain ⟨⟨_, _⟩, ins, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact ⟨stepsA.trans stepsB, keptB.insert oldBound ins, oldBound⟩


private theorem levelCopyMany (e c c1 : U32) (empty empty1 : Bool)
    (us : smallvec.SmallVec (Array U32 4#usize) U32)
    (memo : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global) :
    ∀ (it : core.slice.iter.Iter U32) (t : term.Terms) (copy : inductive.LevelCopy)
      (acc : alloc.vec.Vec U32) (out : term.Terms × inductive.LevelCopy × alloc.vec.Vec U32),
      inductive.copy_levels.go_loop it t e copy memo c empty c1 empty1 us acc = .ok out →
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t → LevelCopyTracked t copy →
      (∀ l ∈ acc.val, l.val < arenaLen t.u.levels) →
      LevelSteps t out.1 ∧ LevelCopyTracked out.1 out.2.1 ∧
        ∀ l ∈ out.2.2.val, l.val < arenaLen out.1.u.levels := by
  partial_induct inductive.copy_levels.go_loop
  intro loop ih it t copy acc out h hok hw hi tracked bounded
  obtain ⟨⟨step, it1⟩, _, h⟩ := bind_eq_ok h
  cases step with
  | none => cases Result.ok_injective h; exact ⟨.refl, tracked, bounded⟩
  | some l =>
    obtain ⟨⟨⟨value, changed⟩, copy1, t1⟩, copyLevel, h⟩ := bind_eq_ok h
    obtain ⟨steps, kept, bound⟩ := levelCopyLevel _ _ _ _ copyLevel hok hw hi tracked
    obtain ⟨_, hok1, hw1, hi1, hx1⟩ := steps.ok hok hw hi
    obtain ⟨acc1, push, h⟩ := bind_eq_ok h
    have bounded1 : ∀ l ∈ acc1.val, l.val < arenaLen t1.u.levels := by
      intro l mem
      rw [Layered.Nbe.vec_push push, List.mem_append, List.mem_singleton] at mem
      rcases mem with mem | rfl
      · exact (bounded _ mem).trans_le (arenaLen_le_of_extends hw.mem hw1.mem hx1)
      · exact bound
    obtain ⟨steps1, kept1, allBound⟩ := ih _ _ _ _ _ h hok1 hw1 hi1 kept bounded1
    exact ⟨steps.trans steps1, kept1, allBound⟩

private abbrev CopyExprMemo := std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private def CopyExprMemoOK (nodes : scope_backend.Storage) (F : Nat → Prop) (memo : CopyExprMemo) : Prop :=
  ∀ k v, (k, v) ∈ memo.contents.entries → RawScoped nodes v F

private theorem CopyExprMemoOK.mono {a b : scope_backend.Storage} {F : Nat → Prop} {memo : CopyExprMemo}
    (h : CopyExprMemoOK a F memo) (grow : TermArenasExtend a b) : CopyExprMemoOK b F memo :=
  fun k v mem => (h k v mem).mono grow fun _ x => x

private theorem CopyExprMemoOK.insert {nodes : scope_backend.Storage} {F : Nat → Prop} {memo memo' : CopyExprMemo}
    {k v : U32} {old}
    (h : CopyExprMemoOK nodes F memo) (valid : RawScoped nodes v F)
    (insert : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher memo k v = .ok (old, memo')) :
    CopyExprMemoOK nodes F memo' := by
  intro k' v' mem
  rcases hashmap_insert_mem_u32 insert _ _ mem with ⟨_, rfl⟩ | prior
  · exact valid
  · exact h _ _ prior

private theorem nestedNodeScoped {t t' : term.Terms} {node : expr_ast.Node} {out : U32} {raw : RawTerm}
    {F : Nat → Prop}
    (hok : StoreOK t.u.levels t.scope)
    (view : RawOfNode (termCell t.scope) node raw)
    (allowed : ∀ i, FreeIn i raw → F i.val)
    (h : term.Terms.node t node = .ok (out, t')) :
    ScopeGrow t t' ∧ RawScoped t'.scope out F := by
  obtain ⟨hst, extend, _, _⟩ := terms_node_store_ok hok h
  obtain ⟨_, _, _, read⟩ := node_raw hok.terms.store view h
  exact ⟨⟨hst, extend, terms_node_scopeOnly h⟩, raw, read, allowed⟩

private abbrev CopyExprOut := U32 × term.Terms × inductive.LevelCopy × CopyExprMemo

private def CopyExprRun (t : term.Terms) (F : Nat → Prop) (out : CopyExprOut) : Prop :=
  TermsGrow t out.2.1 ∧ LevelCopyTracked out.2.1 out.2.2.1 ∧
  CopyExprMemoOK out.2.1.scope F out.2.2.2 ∧ RawScoped out.2.1.scope out.1 F

private theorem LevelSteps.termsGrow {t t' : term.Terms} (h : LevelSteps t t') : TermsGrow t t' := by
  intro hok hw hi
  obtain ⟨eq, hok1, hw1, hi1, hx1⟩ := h.ok hok hw hi
  exact ⟨hok1, hw1, hi1, by rw [eq]; exact .refl _, hx1⟩

private theorem copyExprFinish {t : term.Terms} {node : expr_ast.Node}
    {lc : inductive.LevelCopy} {memo : CopyExprMemo} {e : U32}
    {F : Nat → Prop} {out : CopyExprOut}
    (hok : StoreOK t.u.levels t.scope) (record : LevelCopyTracked t lc)
    (kept : CopyExprMemoOK t.scope F memo) (source : RawScoped t.scope e F)
    (build : ∃ raw, RawOfNode (termCell t.scope) node raw ∧ (∀ j, FreeIn j raw → F j.val))
    (h : (do
      let b ← scope_backend.Storage.same_node t.scope e node
      if b then
        let (_, updated) ← std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher memo e e
        Result.ok (e, t, lc, updated)
      else
        let (r, t1) ← term.Terms.node t node
        let (_, updated) ← std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher memo e r
        Result.ok (r, t1, lc, updated)) = .ok out) :
    CopyExprRun t F out := by
  obtain ⟨same, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨⟨_, _⟩, inserted, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨.refl _, record, kept.insert source inserted, source⟩
  · obtain ⟨⟨r, t1⟩, step, h⟩ := bind_eq_ok h
    obtain ⟨raw, nodeRaw, scopedNode⟩ := build
    obtain ⟨grow, result⟩ := nestedNodeScoped hok nodeRaw scopedNode step
    obtain ⟨⟨_, _⟩, inserted, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have same := ScopeOnly.u grow.2.2
    exact ⟨grow.termsGrow, by
      change LevelCopyTracked t1 lc
      unfold LevelCopyTracked at *
      rwa [same], (kept.mono grow.2.1).insert result inserted, result⟩

private def CopyExprReady (t : term.Terms) (F : Nat → Prop)
    (out : term.Terms × inductive.LevelCopy × CopyExprMemo × expr_ast.Node) : Prop :=
  TermsGrow t out.1 ∧ LevelCopyTracked out.1 out.2.1 ∧ CopyExprMemoOK out.1.scope F out.2.2.1 ∧
    ∃ raw, RawOfNode (termCell out.1.scope) out.2.2.2 raw ∧ (∀ j, FreeIn j raw → F j.val)

private def CopyExprCallable (go : term.Terms → U32 → inductive.LevelCopy → CopyExprMemo → Result CopyExprOut) (F : Nat → Prop) : Prop :=
  ∀ t e copy memo out, go t e copy memo = .ok out →
    StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
    LevelCopyTracked t copy → CopyExprMemoOK t.scope F memo → RawScoped t.scope e F → CopyExprRun t F out

private def CopyExprOutcome (t : term.Terms) (F : Nat → Prop)
    (out : Sum (term.Terms × inductive.LevelCopy × CopyExprMemo × expr_ast.Node) CopyExprOut) : Prop :=
  match out with
  | .inl out => CopyExprReady t F out
  | .inr out => CopyExprRun t F out

private theorem copyExprBinary {loop : term.Terms → U32 → inductive.LevelCopy → CopyExprMemo → Result CopyExprOut}
    {F : Nat → Prop} (ih : CopyExprCallable loop F)
    (mk : U32 → U32 → expr_ast.Node) (mkRaw : RawTerm → RawTerm → RawTerm)
    (node : ∀ nodes a b ra rb, RawTermDenotes nodes a ra → RawTermDenotes nodes b rb →
      RawOfNode nodes (mk a b) (mkRaw ra rb))
    (frees : ∀ i ra rb, FreeIn i (mkRaw ra rb) → FreeIn i ra ∨ FreeIn i rb)
    {t : term.Terms} {a b : U32} {copy : inductive.LevelCopy} {memo : CopyExprMemo}
    {out : Sum (term.Terms × inductive.LevelCopy × CopyExprMemo × expr_ast.Node) CopyExprOut}
    (h : (do
      let (a1, t1, copy1, memo1) ← loop t a copy memo
      let (b1, t2, copy2, memo2) ← loop t1 b copy1 memo1
      Result.ok (Sum.inl (t2, copy2, memo2, mk a1 b1))) = .ok out)
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels) (hi : InstOK t)
    (tracked : LevelCopyTracked t copy) (memoOK : CopyExprMemoOK t.scope F memo)
    (aOK : RawScoped t.scope a F) (bOK : RawScoped t.scope b F) :
    CopyExprOutcome t F out := by
  obtain ⟨⟨a1, t1, copy1, memo1⟩, callA, h⟩ := bind_eq_ok h
  obtain ⟨growA, copyA, memoA, termA⟩ := ih _ _ _ _ _ callA hok hw hi tracked memoOK aOK
  obtain ⟨hok1, hw1, hi1, hx1, _⟩ := growA hok hw hi
  obtain ⟨⟨b1, t2, copy2, memo2⟩, callB, h⟩ := bind_eq_ok h
  obtain ⟨growB, copyB, memoB, termB⟩ := ih _ _ _ _ _ callB hok1 hw1 hi1 copyA memoA
    (bOK.mono hx1 (fun _ x => x))
  cases Result.ok_injective h
  obtain ⟨ra, ha, fa⟩ := termA
  obtain ⟨rb, hb, fb⟩ := termB
  have hx2 := (growB hok1 hw1 hi1).2.2.2.1
  exact ⟨growA.trans growB, copyB, memoB, _, node _ _ _ _ _ (ha.mono hx2.cells) hb,
    fun j occ => (frees _ _ _ occ).elim (fa j) (fb j)⟩


private theorem copyExprConstReady {t : term.Terms} {e c : U32} {empty : Bool}
    {copy : inductive.LevelCopy} {memo : CopyExprMemo} {F : Nat → Prop}
    {out : term.Terms × inductive.LevelCopy × expr_ast.universe_args.UniverseArgs}
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels) (hi : InstOK t)
    (tracked : LevelCopyTracked t copy) (memoOK : CopyExprMemoOK t.scope F memo)
    (h : (if empty then
      do
        let ua ← expr_ast.universe_args.UniverseArgs.new (alloc.vec.Vec.new U32)
        Result.ok (t, copy, ua)
      else
        do
          let us ← scope_backend.Storage.const_universe_args t.scope e
          let i ← smallvec.SmallVec.len (ArrayT4.Insts.SmallvecArray U32) us
          let acc := alloc.vec.Vec.with_capacity U32 i
          let it ← SharedASmallVec.Insts.CoreIterTraitsCollectIntoIteratorSharedAClause0_ItemIter.into_iter
            (ArrayT4.Insts.SmallvecArray U32) us
          let (t1, copy1, args) ← inductive.copy_levels.go_loop it t e copy memo c empty c empty us acc
          let ua ← expr_ast.universe_args.UniverseArgs.new args
          Result.ok (t1, copy1, ua)) = .ok out) :
    CopyExprReady t F (out.1, out.2.1, memo, .Const c out.2.2) := by
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨.refl _, tracked, memoOK, _, rfl, fun _ occ => occ.elim⟩
  · obtain ⟨us, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨it, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨t1, copy1, args⟩, copied, h⟩ := bind_eq_ok h
    obtain ⟨grow, tracked1, _⟩ := levelCopyMany _ _ _ _ _ _ _ _ _ _ _ _ copied hok hw hi tracked
      (by change ∀ l ∈ ([] : List U32), l.val < arenaLen t.u.levels; simp)
    obtain ⟨hs, _, _, _, _⟩ := grow.ok hok hw hi
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨grow.termsGrow, tracked1, hs.symm ▸ memoOK, _, rfl, fun _ occ => occ.elim⟩

private theorem copyExprScoped (F : Nat → Prop) : CopyExprCallable inductive.copy_levels.go F := by
  unfold CopyExprCallable
  partial_induct inductive.copy_levels.go
  intro loop ih t e copy memo out run hok hw hi tracked memoOK source
  have ih' : CopyExprCallable loop F := ih
  obtain ⟨hit, lookup, run⟩ := bind_eq_ok run
  cases hit with
  | some value =>
    cases Result.ok_injective run
    exact ⟨.refl _, tracked, memoOK, memoOK _ _ (hashmap_get_mem_u32 lookup)⟩
  | none =>
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at run
    obtain ⟨view, read, run⟩ := bind_eq_ok run
    obtain ⟨stage, select, run⟩ := bind_eq_ok run
    have certificate : CopyExprOutcome t F stage := by
      obtain ⟨raw, decoded, freeness⟩ := source
      obtain ⟨cell, readCell⟩ := rawTermDenotes_cell decoded
      cases view with
      | «Sort» level =>
        obtain ⟨⟨⟨l1, changed⟩, copy1, t1⟩, step, select⟩ := bind_eq_ok select
        cases Result.ok_injective select
        obtain ⟨grown, tracked1, _⟩ := levelCopyLevel _ _ _ _ step hok hw hi tracked
        have hs := (grown.ok hok hw hi).1
        exact ⟨grown.termsGrow, tracked1, hs.symm ▸ memoOK, _, rfl, fun _ absent => absent.elim⟩
      | Const c empty =>
        obtain ⟨⟨t1, copy1, args⟩, levels, select⟩ := bind_eq_ok select
        cases Result.ok_injective select
        exact copyExprConstReady (e := e) (c := c) (empty := empty) hok hw hi tracked memoOK levels
      | App a b | Lam a b | Pi a b =>
        cases view_node_cell read readCell
        obtain ⟨ra, rb, rfl, hA, hB⟩ := raw_inv readCell decoded
        have ha : RawScoped t.scope a F := ⟨_, hA, fun j occurs => freeness j (.inl occurs)⟩
        have hb : RawScoped t.scope b F := ⟨_, hB, fun j occurs => freeness j (.inr occurs)⟩
        first
        | refine copyExprBinary ih' .App .app (fun _ _ _ _ _ h1 h2 => ⟨_, _, rfl, h1, h2⟩)
            (fun _ _ _ h => h) ?_ hok hw hi tracked memoOK ha hb
          exact select
        | refine copyExprBinary ih' .Lam .lam (fun _ _ _ _ _ h1 h2 => ⟨_, _, rfl, h1, h2⟩)
            (fun _ _ _ h => h) ?_ hok hw hi tracked memoOK ha hb
          exact select
        | refine copyExprBinary ih' .Pi .pi (fun _ _ _ _ _ h1 h2 => ⟨_, _, rfl, h1, h2⟩)
            (fun _ _ _ h => h) ?_ hok hw hi tracked memoOK ha hb
          exact select
      | Let a b c =>
        cases view_node_cell read readCell
        obtain ⟨ra, rb, rc, rfl, hA, hB, hC⟩ := raw_inv readCell decoded
        have ha : RawScoped t.scope a F := ⟨_, hA, fun j occurs => freeness j (.inl occurs)⟩
        have hb : RawScoped t.scope b F := ⟨_, hB, fun j occurs => freeness j (.inr (.inl occurs))⟩
        have hc : RawScoped t.scope c F := ⟨_, hC, fun j occurs => freeness j (.inr (.inr occurs))⟩
        obtain ⟨⟨a1, t1, copy1, memo1⟩, callA, select⟩ := bind_eq_ok select
        obtain ⟨growA, keepA, memoA, termA⟩ := ih' _ _ _ _ _ callA hok hw hi tracked memoOK ha
        obtain ⟨hok1, hw1, hi1, hx1, _⟩ := growA hok hw hi
        obtain ⟨⟨b1, t2, copy2, memo2⟩, callB, select⟩ := bind_eq_ok select
        obtain ⟨growB, keepB, memoB, termB⟩ := ih' _ _ _ _ _ callB hok1 hw1 hi1 keepA memoA
          (hb.mono hx1 (fun _ x => x))
        obtain ⟨hok2, hw2, hi2, hx2, _⟩ := growB hok1 hw1 hi1
        obtain ⟨⟨c1, t3, copy3, memo3⟩, callC, select⟩ := bind_eq_ok select
        obtain ⟨growC, keepC, memoC, termC⟩ := ih' _ _ _ _ _ callC hok2 hw2 hi2 keepB memoB
          (hc.mono (hx1.trans hx2) (fun _ x => x))
        obtain ⟨_, _, _, hx3, _⟩ := growC hok2 hw2 hi2
        cases Result.ok_injective select
        obtain ⟨ra1, ha1, fa1⟩ := termA
        obtain ⟨rb1, hb1, fb1⟩ := termB
        obtain ⟨rc1, hc1, fc1⟩ := termC
        exact ⟨(growA.trans growB).trans growC, keepC, memoC, _,
          ⟨_, _, _, rfl, ha1.mono (hx2.trans hx3).cells, hb1.mono hx3.cells, hc1⟩,
          fun j occ => occ.elim (fa1 j) (fun sum => sum.elim (fb1 j) (fc1 j))⟩
      | Proj n i a =>
        cases view_node_cell read readCell
        obtain ⟨ra, rfl, ha⟩ := raw_inv readCell decoded
        obtain ⟨⟨a1, t1, copy1, memo1⟩, call, select⟩ := bind_eq_ok select
        cases Result.ok_injective select
        obtain ⟨grow, keep, memoValid, rawScoped⟩ :=
          ih' _ _ _ _ _ call hok hw hi tracked memoOK ⟨_, ha, freeness⟩
        obtain ⟨ra1, ha1, fa1⟩ := rawScoped
        exact ⟨grow, keep, memoValid, _, ⟨_, rfl, ha1⟩, fa1⟩
      | _ =>
        cases Result.ok_injective select
        exact ⟨.refl _, tracked, memoOK, raw, decoded, freeness⟩
    cases stage with
    | inr reused =>
      cases Result.ok_injective run
      exact certificate
    | inl built =>
      obtain ⟨t1, copy1, memo1, node⟩ := built
      obtain ⟨grow, keep, memoValid, rebuild⟩ := certificate
      obtain ⟨hok1, _, _, hx1, _⟩ := grow hok hw hi
      obtain ⟨grow1, keep1, memoValid1, scoped1⟩  := copyExprFinish (e := e) (lc := copy1) (memo := memo1) (node := node) hok1 keep memoValid
        (source.mono hx1 (fun _ x => x)) rebuild run
      exact ⟨grow.trans grow1, keep1, memoValid1, scoped1⟩

private theorem newHashEmpty {V : Type} {memo : std.collections.hash.map.HashMap U32 V
    rustc_hash.FxBuildHasher alloc.alloc.Global}
    (h : std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default U32 V
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = .ok memo) : memo.contents.entries = [] := by
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

/-- Successful level copying extends the term store and preserves the source expression's free-variable scope. -/
theorem copyLevelsScoped {t t' : term.Terms} {e r : U32} {ps ls : Slice U32} {F : Nat → Prop}
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels) (hi : InstOK t)
    (bounds : ∀ l ∈ ls.val, l.val < arenaLen t.u.levels)
    (source : RawScoped t.scope e F)
    (h : inductive.copy_levels t e ps ls = .ok (.Ok r, t')) :
    TermsGrow t t' ∧ RawScoped t'.scope r F := by
  unfold inductive.copy_levels at h
  simp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  · obtain ⟨empty, _, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h
      exact ⟨.refl _, source⟩
    · obtain ⟨copy, created, h⟩ := bind_eq_ok h
      obtain ⟨memo, memoNew, h⟩ := bind_eq_ok h
      have tracked : LevelCopyTracked t copy := by
        unfold inductive.LevelCopy.new at created
        obtain ⟨first, hfirst, created⟩ := bind_eq_ok created
        obtain ⟨zero, _, created⟩ := bind_eq_ok created
        cases Result.ok_injective created
        refine ⟨bounds, fun _ _ _ mem => ?_⟩
        simp [newHashEmpty hfirst] at mem
      have memoOK : CopyExprMemoOK t.scope F memo := by
        intro k v hmem
        simp [newHashEmpty memoNew] at hmem
      obtain ⟨⟨value, final, copy1, memo1⟩, step, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨grow, _, _, result⟩ := copyExprScoped F _ _ _ _ _ step hok hw hi tracked memoOK source
      exact ⟨grow, result⟩


private def NestedIndOK (inp : parse.Input) (ind : inductive.Ind) : Prop :=
  DeclFacts inp.t inp.env ind.d ∧ ind.d.unsafe_ = false

private def NestedCtorOK (inp : parse.Input) (ctor : inductive.Ctor) : Prop :=
  DeclFacts inp.t inp.env ctor.d ∧ ctor.fields.val ≤ 2 ^ 32 ∧ ctor.d.unsafe_ = false

private structure NestedPrepared (rows : U32 → Option env.Decl) (nst : inductive.Nested)
    (inp : parse.Input) (pqs : List (U32 × RawTerm)) : Prop where
  store : StoreOK inp.t.u.levels inp.t.scope
  level : LevelArenaWF inp.t.u.levels
  inst : InstOK inp.t
  env : EnvOK inp.t inp.env inp.context rows
  tables : NameTablesOK inp.env
  compact : inp.env.compact_name_intern = none
  locals : nst.local_names = none
  safe : nst.unsafe_ = false
  restore : NestedRestoreAt inp.t.scope nst pqs
  inds : ∀ i ∈ nst.inds.val, NestedIndOK inp i
  ctors : ∀ c ∈ nst.ctors.val, NestedCtorOK inp c
  memo : CopyExprMemoOK inp.t.scope (paramsF pqs) nst.replaced

private theorem NestedPrepared.advance {rows self inp out pqs}
    (prior : NestedPrepared rows self inp pqs) (frame : NestedInputNames inp out) (grow : TermsGrow inp.t out.t) :
    NestedPrepared rows self out pqs := by
  obtain ⟨hok, hw, hi, hx, hl⟩ := grow prior.store prior.level prior.inst
  refine ⟨hok, hw, hi, frame.envOK (prior.env.grow hx prior.level.mem hw.mem hl), frame.env.tables,
    frame.env.compact, prior.locals, prior.safe, prior.restore.mono hx, ?_, ?_, prior.memo.mono hx⟩
  · intro i mem
    obtain ⟨facts, safe⟩ := prior.inds i mem
    exact ⟨facts.grow hx prior.tables.1 frame.env.tables.1 frame.env.names, safe⟩
  · intro c mem
    obtain ⟨facts, bound, safe⟩ := prior.ctors c mem
    exact ⟨facts.grow hx prior.tables.1 frame.env.tables.1 frame.env.names, bound, safe⟩

private theorem NestedPrepared.terms {rows self inp pqs} {t : term.Terms}
    (prior : NestedPrepared rows self inp pqs) (grow : TermsGrow inp.t t) :
    NestedPrepared rows self { inp with t } pqs :=
  prior.advance (.onlyTerms prior.tables prior.compact rfl) grow

/-- The universe arguments of a container head are handles in the term store. -/
theorem nestedLevelsBound {t : term.Terms} {head n : U32} {empty : Bool}
    {us : smallvec.SmallVec (Array U32 4#usize) U32}
    (hok : StoreOK t.u.levels t.scope)
    (hv : scope_backend.Storage.view_node t.scope head = .ok (.Const n empty))
    (hargs : (if empty then smallvec.SmallVec.new (ArrayT4.Insts.SmallvecArray U32) else
      scope_backend.Storage.const_universe_args t.scope head) = .ok us) :
    ∀ l ∈ us.data.val, l.val < arenaLen t.u.levels := by
  cases empty
  · simp only [Bool.false_eq_true, ↓reduceIte] at hargs
    have read := hv
    unfold scope_backend.Storage.view_node at read
    simp only [lift, bind_ok] at read
    obtain ⟨_, hp, _⟩ := bind_eq_ok read
    have packed := arenaCell_of_index (α := scope_backend.PackedNode) hp
    rw [cast_usize_val] at packed
    obtain ⟨raw, hraw⟩ := hok.terms.decodes head (hok.terms.store.packed.some_lt packed)
    obtain ⟨node, cell⟩ := rawTermDenotes_cell hraw
    obtain ⟨p, ls, native, hpc, hcl, hus, rfl, _⟩ := view_node_cell hv cell
    unfold scope_backend.Storage.const_universe_args at hargs
    simp only [lift, bind_ok] at hargs
    obtain ⟨p', hp', hargs⟩ := bind_eq_ok hargs
    have packed' := arenaCell_of_index (α := scope_backend.PackedNode) hp'
    rw [cast_usize_val, hpc] at packed'
    cases Option.some.inj packed'
    have argsVal := const_universe_args_spec hok.terms.store.level_args hok.terms.store.levelArgsBound hcl hargs
    rw [argsVal, ← universeArgsOfList_toList hus]
    exact hok.terms.levelsIn _ _ cell
  · simp only [↓reduceIte] at hargs
    rw [smallvec_new_val hargs]
    simp


private structure ReplacePost (rows : U32 → Option env.Decl) (pqs : List (U32 × RawTerm))
    (inp out : parse.Input) (nst : inductive.Nested) (value : U32) : Prop where
  growth : TermsGrow inp.t out.t
  names : NestedInputNames inp out
  state : NestedPrepared rows nst out pqs
  result : RawScoped out.t.scope value (paramsF pqs)

private theorem ReplacePost.trans {rows pqs a b c nst1 nst2 v1 v2}
    (ab : ReplacePost rows pqs a b nst1 v1) (bc : ReplacePost rows pqs b c nst2 v2) :
    ReplacePost rows pqs a c nst2 v2 :=
  ⟨ab.growth.trans bc.growth, ab.names.trans bc.names, bc.state, bc.result⟩

private theorem NestedPrepared.node {rows self inp pqs} {t : term.Terms}
    {node : expr_ast.Node} {out : U32} {raw : RawTerm}
    (prior : NestedPrepared rows self inp pqs)
    (view : RawOfNode (termCell inp.t.scope) node raw)
    (free : ∀ i, FreeIn i raw → paramsF pqs i.val)
    (h : term.Terms.node inp.t node = .ok (out, t)) :
    ReplacePost rows pqs inp { inp with t } self out := by
  obtain ⟨grow, scopedResult⟩ := nestedNodeScoped prior.store view free h
  exact ⟨grow.termsGrow, .onlyTerms prior.tables prior.compact rfl, prior.terms grow.termsGrow, scopedResult⟩

/-- A successful clone of a constructor returns the same constructor. -/
theorem cloneCtorEq {a b : inductive.Ctor}
    (h : inductive.Ctor.Insts.CoreCloneClone.clone a = .ok b) : b = a := by
  unfold inductive.Ctor.Insts.CoreCloneClone.clone at h
  obtain ⟨d, clone, h⟩ := bind_eq_ok h
  have eq := decl_clone_eq clone
  subst d
  simp only [lift, bind_ok, core.clone.impls.CloneU32.clone, core.clone.impls.CloneUsize.clone] at h
  exact (Result.ok_injective h).symm

/-- A successful clone of a former returns the same former. -/
theorem cloneIndEq {a b : inductive.Ind}
    (h : inductive.Ind.Insts.CoreCloneClone.clone a = .ok b) : b = a := by
  unfold inductive.Ind.Insts.CoreCloneClone.clone at h
  obtain ⟨d, clone, h⟩ := bind_eq_ok h
  have eq := decl_clone_eq clone
  subst d
  simp only [lift, bind_ok, core.clone.impls.CloneUsize.clone, core.clone.impls.CloneBool.clone] at h
  rw [vec_clone_ok (fun _ => rfl)] at h
  simp only [bind_ok] at h
  rw [vec_clone_ok (fun _ => rfl)] at h
  simp only [bind_ok] at h
  exact (Result.ok_injective h).symm

/-- Cloning a slice into a vector keeps the elements when every successful clone is exact. -/
theorem sliceCloneFromEq {α : Type} {inst : core.clone.Clone α} {s : Slice α}
    {v : alloc.vec.Vec α} (clone : ∀ a b, inst.clone a = .ok b → b = a)
    (h : alloc.slice.Slice.to_vec inst s = .ok v) : v.val = s.val := by
  have work : ∀ l copy, List.clone inst.clone l = .ok copy → copy.val = l := by
    intro l
    induction l with
    | nil => intro out h; cases Result.ok_injective h; rfl
    | cons a rest ih =>
      intro out h
      simp only [List.clone, List.mapM_with_length] at h
      obtain ⟨tail, htail, h⟩ := bind_eq_ok h
      obtain ⟨item, hitem, h⟩ := bind_eq_ok h
      have tailEq := ih _ htail
      have itemEq := clone _ _ hitem
      cases Result.ok_injective h
      simp only [tailEq, itemEq]
  unfold alloc.slice.Slice.to_vec Slice.clone at h
  obtain ⟨sl, read, h⟩ := bind_eq_ok h
  obtain ⟨items, copied, read⟩ := bind_eq_ok read
  have eq := work _ _ copied
  cases Result.ok_injective read
  cases Result.ok_injective h
  simpa [alloc.vec.Vec.val, Slice.from_val] using eq

private structure TemplatePrepared (rows : U32 → Option env.Decl) (nst : inductive.Nested)
    (inp : parse.Input) (pqs : List (U32 × RawTerm)) : Prop where
  store : StoreOK inp.t.u.levels inp.t.scope
  level : LevelArenaWF inp.t.u.levels
  inst : InstOK inp.t
  env : EnvOK inp.t inp.env inp.context rows
  locals : nst.local_names.isSome
  restore : NestedRestoreAt inp.t.scope nst pqs
  ctors : ∀ c ∈ nst.ctors.val, TermClosed inp.t c.d.ty
  memo : CopyExprMemoOK inp.t.scope (paramsF pqs) nst.replaced

private theorem TemplatePrepared.advance {rows self inp out pqs}
    (prior : TemplatePrepared rows self inp pqs)
    (shape : out = { inp with t := out.t }) (grow : TermsGrow inp.t out.t) :
    TemplatePrepared rows self out pqs := by
  obtain ⟨hok, hw, hi, hx, hl⟩ := grow prior.store prior.level prior.inst
  have env' : EnvOK out.t out.env out.context rows := by
    have sameEnv : out.env = inp.env := by rw [shape]
    have sameContext : out.context = inp.context := by rw [shape]
    rw [sameEnv, sameContext]
    exact prior.env.grow hx prior.level.mem hw.mem hl
  exact ⟨hok, hw, hi, env', prior.locals, prior.restore.mono hx,
    fun c hc => termClosed_mono (prior.ctors c hc) hx, prior.memo.mono hx⟩

private def InputTermsOnly (a b : parse.Input) : Prop :=
  b = { a with t := b.t }

private theorem InputTermsOnly.trans {a b c : parse.Input} (h : InputTermsOnly a b) (h' : InputTermsOnly b c) :
    InputTermsOnly a c := by
  unfold InputTermsOnly at *
  rw [h', h]

private theorem InputTermsOnly.before {a b : parse.Input} {t : term.Terms} (h : InputTermsOnly { a with t } b) :
    InputTermsOnly a b :=
  InputTermsOnly.trans (a := a) (b := { a with t }) rfl h

private theorem TemplatePrepared.terms {rows self inp pqs} {t : term.Terms}
    (prior : TemplatePrepared rows self inp pqs) (grow : TermsGrow inp.t t) :
    TemplatePrepared rows self { inp with t } pqs :=
  prior.advance rfl grow

private structure TemplateReplacePost (rows : U32 → Option env.Decl) (pqs : List (U32 × RawTerm))
    (inp out : parse.Input) (nst : inductive.Nested) (value : U32) : Prop where
  growth : TermsGrow inp.t out.t
  fields : InputTermsOnly inp out
  base : out.t.scope.base_len = inp.t.scope.base_len
  state : TemplatePrepared rows nst out pqs
  result : RawScoped out.t.scope value (paramsF pqs)

private theorem TemplateReplacePost.trans {rows pqs a b c nst1 nst2 v1 v2}
    (ab : TemplateReplacePost rows pqs a b nst1 v1) (bc : TemplateReplacePost rows pqs b c nst2 v2) :
    TemplateReplacePost rows pqs a c nst2 v2 :=
  ⟨ab.growth.trans bc.growth, ab.fields.trans bc.fields, bc.base.trans ab.base, bc.state, bc.result⟩

private theorem TemplatePrepared.node {rows self inp pqs} {t : term.Terms}
    {node : expr_ast.Node} {out : U32} {raw : RawTerm}
    (prior : TemplatePrepared rows self inp pqs)
    (view : RawOfNode (termCell inp.t.scope) node raw)
    (free : ∀ i, FreeIn i raw → paramsF pqs i.val)
    (h : term.Terms.node inp.t node = .ok (out, t)) :
    TemplateReplacePost rows pqs inp { inp with t } self out := by
  obtain ⟨grow, scopedResult⟩ := nestedNodeScoped prior.store view free h
  exact ⟨grow.termsGrow, rfl, terms_node_base_len h, prior.terms grow.termsGrow, scopedResult⟩

private structure ZeroRankGrowth (a b : parse.Input) : Prop where
  input : b = { a with t := b.t }
  terms : TermsGrow a.t b.t
  base : b.t.scope.base_len = a.t.scope.base_len

private theorem ZeroRankGrowth.refl (inp : parse.Input) : ZeroRankGrowth inp inp :=
  ⟨rfl, .refl _, rfl⟩

private theorem ZeroRankGrowth.trans {a b c : parse.Input}
    (h : ZeroRankGrowth a b) (h' : ZeroRankGrowth b c) : ZeroRankGrowth a c := by
  refine ⟨h'.input.trans ?_, h.terms.trans h'.terms, h'.base.trans h.base⟩
  rw [h.input]

end Layered.Check
