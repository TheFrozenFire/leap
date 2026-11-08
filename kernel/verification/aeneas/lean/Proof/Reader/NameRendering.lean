import Proof.Reader.NameEscape
import Proof.Reader.DecimalRendering
import Std.Data.String.ToNat

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader
open Spec
noncomputable section

/-- A structural name's components, before display quoting. -/
def nameComponents : Lean.Name → List (String ⊕ Nat)
  | .anonymous => []
  | .str parent text => nameComponents parent ++ [.inl text]
  | .num parent value => nameComponents parent ++ [.inr value]

/-- The kernel's rendering of a single structural component. Numeric components carry an explicit `#` prefix. -/
def renderComponent : String ⊕ Nat → List Char
  | .inl text => if needsEscapeText text then '«' :: (text.toList ++ ['»']) else text.toList
  | .inr value => '#' :: value.repr.toList

/-- The exact Rust name display, as characters; the root has the empty display. -/
def renderName (nm : Lean.Name) : List Char :=
  ['.'].intercalate ((nameComponents nm).map renderComponent)

private theorem intercalate_snoc {parts : List (List Char)} (nonempty : parts ≠ []) (last : List Char) :
    ['.'].intercalate (parts ++ [last]) = ['.'].intercalate parts ++ ['.'] ++ last := by
  induction parts with
  | nil => contradiction
  | cons first rest ih =>
    cases rest with
    | nil => simp
    | cons second rest =>
      simp only [List.cons_append, List.intercalate_cons_cons]
      simp only [List.cons_append] at ih
      rw [ih (by simp)]
      simp only [List.append_assoc]

/-- Rendering a child inserts a separator precisely when its structural parent is not the root. -/
theorem renderName_child (parent : Lean.Name) (component : String ⊕ Nat) :
    ['.'].intercalate ((nameComponents parent ++ [component]).map renderComponent) =
      if parent = .anonymous then renderComponent component
      else renderName parent ++ ['.'] ++ renderComponent component := by
  cases parent with
  | anonymous => simp [nameComponents]
  | str p text =>
    simp only [reduceCtorEq, ite_false, List.map_append, List.map_singleton]
    exact intercalate_snoc (by simp [nameComponents]) _
  | num p value =>
    simp only [reduceCtorEq, ite_false, List.map_append, List.map_singleton]
    exact intercalate_snoc (by simp [nameComponents]) _

private def readComponent (chars : List Char) : Option (String ⊕ Nat) :=
  if chars.head? == some '#' then
    (String.ofList chars.tail).toNat?.map Sum.inr
  else some (.inl (String.ofList chars))

private theorem component_readback (component : String ⊕ Nat)
    (safe : '«' ∉ renderComponent component) :
    readComponent (renderComponent component) = some component ∧
      '.' ∉ renderComponent component ∧ renderComponent component ≠ [] := by
  cases component with
  | inl text =>
    simp only [renderComponent] at safe ⊢
    split at safe
    all_goals simp only [*] at *
    · simp at safe
    · next unescaped =>
      have valid := needsEscapeText_false unescaped
      exact ⟨by simp [readComponent, valid.2.1], valid.2.2, valid.1⟩
  | inr value =>
    refine ⟨by simp only [renderComponent, readComponent, List.head?_cons, beq_self_eq_true, ite_true, List.tail_cons, String.ofList_toList, Nat.toNat?_repr, Option.map_some], ?_, by simp [renderComponent]⟩
    simp only [renderComponent, List.mem_cons, Char.reduceEq, false_or, Nat.toList_repr]
    intro member
    have digit := Nat.isDigit_of_mem_toDigits (by decide : 0 < 10) (by decide : 10 ≤ 10) member
    simp at digit

private theorem components_safe {components : List (String ⊕ Nat)}
    (safe : '«' ∉ ['.'].intercalate (components.map renderComponent)) :
    ∀ component ∈ components, '«' ∉ renderComponent component := by
  induction components with
  | nil => simp
  | cons first rest ih =>
    cases rest with
    | nil => simpa using safe
    | cons second rest =>
      simp only [List.map_cons, List.intercalate_cons_cons, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false, not_or] at safe
      intro component member
      rcases List.mem_cons.mp member with rfl | member
      · exact safe.1.1
      · exact ih safe.2 component member

private theorem components_readback (components : List (String ⊕ Nat))
    (safe : '«' ∉ ['.'].intercalate (components.map renderComponent)) :
    (if ['.'].intercalate (components.map renderComponent) = [] then []
      else ((['.'].intercalate (components.map renderComponent)).splitOn '.').map readComponent) =
      components.map some := by
  have valid := fun c hc => component_readback c (components_safe safe c hc)
  cases components with
  | nil => simp
  | cons component components =>
    have hne : ['.'].intercalate ((component :: components).map renderComponent) ≠ [] := by
      cases components with
      | nil => simpa using (valid component (by simp)).2.2
      | cons c cs =>
        simp only [List.map_cons, List.intercalate_cons_cons]
        intro empty
        exact (valid component (by simp)).2.2 (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp empty).1).1
    rw [ite_eq_right hne, List.splitOn_intercalate]
    · simpa only [List.map_map, Function.comp_def] using List.map_congr_left (fun c hc => (valid c hc).1)
    · intro chars member
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp member
      exact (valid c hc).2.1
    · simp

private theorem components_injective : Function.Injective nameComponents := by
  have rebuild (nm : Lean.Name) :
      (nameComponents nm).foldl (fun (parent : Lean.Name) component =>
        match component with | .inl text => .str parent text | .inr value => .num parent value)
        .anonymous = nm := by
    induction nm <;> simp_all [nameComponents, List.foldl_append]
  intro a b equal
  rw [← rebuild a, ← rebuild b, equal]

/-- Rendering is injective whenever the shared display contains no opening quotation delimiter. Escaped displays may collide. -/
theorem renderName_injective_escapeFree {a b : Lean.Name}
    (safe : '«' ∉ renderName a) (equal : renderName a = renderName b) : a = b := by
  apply components_injective
  have left := components_readback (nameComponents a) safe
  have right := components_readback (nameComponents b) (show '«' ∉ renderName b by rw [← equal]; exact safe)
  change renderName a = renderName b at equal
  unfold renderName at equal
  rw [equal] at left
  have mapped := left.symm.trans right
  exact (List.map_inj_right (fun _ _ h => Option.some.inj h)).mp mapped

/-- Distinct structural owners can share a display key only when that key contains an opening quotation delimiter. Thus a shadowing insert cannot replace an escape-free owner's handle. -/
theorem renderName_collision_escaped {a b : Lean.Name}
    (distinct : a ≠ b) (equal : renderName a = renderName b) :
    '«' ∈ renderName a := by
  by_contra safe
  exact distinct (renderName_injective_escapeFree safe equal)

/-- Every occupied display slot is the Rust rendering of the structural name at the same handle. Display strings with quotation delimiters may have several structural owners. -/
def NamesRendered (e : env.Environment) : Prop :=
  ∀ (id : U32) text, (arenaData e.names)[id.val]? = some text →
    ∃ nm display, NameReads e.name_keys id nm ∧
      StrReads (alloc.sync.Arc.deref text) display ∧ display.toList = renderName nm

/-- Rendering readings are preserved by a frame that keeps both name arenas. -/
theorem NamesRendered.congr {before after : env.Environment} (rendered : NamesRendered before)
    (keys : after.name_keys = before.name_keys)
    (texts : arenaData after.names = arenaData before.names) : NamesRendered after := by
  intro id text slot
  rw [texts] at slot
  simpa only [keys] using rendered id text slot

/-- Appending a correctly rendered name preserves the rendering equation for every occupied slot. -/
theorem NamesRendered.append {before after : env.Environment} {key : env.NameKey}
    {text : alloc.sync.Arc Str} {fresh : U32} {nm : Lean.Name} {display : String}
    (coherent : NamesCoherent before) (rendered : NamesRendered before)
    (freshIndex : fresh.val = (arenaData before.name_keys).length)
    (keys : arenaData after.name_keys = arenaData before.name_keys ++ [key])
    (texts : arenaData after.names = arenaData before.names ++ [text])
    (reading : NameReads after.name_keys fresh nm)
    (shown : StrReads (alloc.sync.Arc.deref text) display)
    (equation : display.toList = renderName nm) : NamesRendered after := by
  have arenaGrowth : ArenaExtends before.name_keys after.name_keys := by
    apply arenaExtends_of_prefix
    rw [keys]
    exact List.prefix_append _ _
  intro id txt slot
  rw [texts, name_arena_append_lookup (freshIndex.trans coherent.aligned.symm)] at slot
  split at slot
  · next same =>
    subst id
    cases Option.some.inj slot
    exact ⟨nm, display, reading, shown, equation⟩
  · obtain ⟨oldName, oldDisplay, hr, hs, he⟩ := rendered id txt slot
    exact ⟨oldName, oldDisplay, hr.mono arenaGrowth, hs, he⟩

/-- An escape-free display selects its own structural handle in the map used by `Known::new` and native dispatch. -/
theorem NamesRendered.lookup_escapeFree {e : env.Environment}
    (coherent : NamesCoherent e) (rendered : NamesRendered e)
    {id : U32} {text : alloc.sync.Arc Str} {display : String}
    (slot : (arenaData e.names)[id.val]? = some text)
    (reads : StrReads (alloc.sync.Arc.deref text) display)
    (safe : '«' ∉ display.toList) : e.name_map.contents.lookup text = some id := by
  obtain ⟨owner, found⟩ := coherent.displayComplete id text slot
  obtain ⟨nm, shown, hn, hs, he⟩ := rendered id text slot
  obtain ⟨other, shown', ho, hs', he'⟩ := rendered owner text (coherent.displaySound text owner found)
  have same := StrReads.functional hs reads
  have same' := StrReads.functional hs' reads
  subst shown
  subst shown'
  have namesEqual := renderName_injective_escapeFree (he ▸ safe) (he.symm.trans he')
  have handlesEqual := coherent.namesInjective _ _ _ _ ho hn (congrArg ConLeche.Name.ofLeanName namesEqual.symm)
  exact handlesEqual ▸ found

/-- Structural readings with an escape-free rendering resolve through the display map, including when the caller supplies the display as a Rust string literal. -/
theorem NamesRendered.lookup_name {e : env.Environment}
    (coherent : NamesCoherent e) (rendered : NamesRendered e)
    {id : U32} {nm : Lean.Name} {text : alloc.sync.Arc Str} {display : String}
    (reading : NameReads e.name_keys id nm)
    (literal : StrReads (alloc.sync.Arc.deref text) display)
    (equation : display.toList = renderName nm) (safe : '«' ∉ display.toList) :
    e.name_map.contents.lookup text = some id := by
  have bound : id.val < (arenaData e.name_keys).length := by
    cases reading with
    | root slot => exact (List.getElem?_eq_some_iff.mp slot).1
    | str slot _ _ => exact (List.getElem?_eq_some_iff.mp slot).1
    | num slot _ _ => exact (List.getElem?_eq_some_iff.mp slot).1
  rw [← coherent.aligned] at bound
  have slot : (arenaData e.names)[id.val]? = some (arenaData e.names)[id.val] :=
    List.getElem?_eq_some_iff.mpr ⟨bound, rfl⟩
  obtain ⟨nm', display', hn, hs, he⟩ := rendered id _ slot
  have same := hn.functional reading
  subst nm'
  have sameDisplay : display' = display := String.toList_inj.mp (he.trans equation.symm)
  subst display'
  have sameText := StrReads.injective hs literal
  simp only [alloc.sync.Arc.deref] at sameText
  rw [sameText] at slot
  exact NamesRendered.lookup_escapeFree coherent rendered slot literal safe

private theorem model_string_reads {bytes : Str} {text : String} (reading : StrReads bytes text) :
    StdModel.stringOfStr bytes = ok text := by
  simp only [StdModel.stringOfStr, StrReads, strBytes] at reading ⊢
  rw [reading]

/-- The generated string-component display block produces exactly the quoted or unquoted structural component. -/
theorem string_component_rendering {component out : alloc.sync.Arc Str} {text : String}
    {escaped : Bool} (reading : StrReads (alloc.sync.Arc.deref component) text)
    (escape : escaped = needsEscapeText text)
    (run : (if escaped then do
      let initial ← alloc.string.String.new
      let opened ← alloc.string.String.push_str initial (toStr "«")
      let inside ← alloc.string.String.push_str opened (alloc.sync.Arc.deref component)
      let closed ← alloc.string.String.push_str inside (toStr "»")
      alloc.sync.ArcStr.Insts.CoreConvertFromString.from closed
      else ok (alloc.sync.Arc.clone component)) = ok out) :
    ∃ display, StrReads (alloc.sync.Arc.deref out) display ∧
      display.toList = renderComponent (.inl text) := by
  rw [escape] at run
  split at run
  · next quoted =>
    have opened : StdModel.stringOfStr (toStr "«") = ok "«" := by cbv
    have closed : StdModel.stringOfStr (toStr "»") = ok "»" := by cbv
    have textModel := model_string_reads reading
    simp only [alloc.sync.Arc.deref] at textModel
    simp only [alloc.string.String.new, alloc.string.String.push_str,
      opened, closed, textModel, lift, alloc.sync.Arc.deref,
      bind_ok, bind_tc_ok, String.empty_append,
      alloc.sync.ArcStr.Insts.CoreConvertFromString.from] at run
    refine ⟨"«" ++ text ++ "»", str_of_string_reads run, ?_⟩
    simp [renderComponent, quoted, String.toList_append, List.append_assoc]
  · next unquoted =>
    cases Result.ok_injective run
    exact ⟨text, reading, by simp [renderComponent, unquoted]⟩

private theorem root_handle_iff {e : env.Environment} (coherent : NamesCoherent e)
    {id : U32} {nm : Lean.Name} (reading : NameReads e.name_keys id nm) :
    id = 0#u32 ↔ nm = .anonymous := by
  constructor
  · intro zero
    subst id
    exact reading.functional (.root coherent.root)
  · intro root
    subst nm
    exact coherent.namesInjective _ _ _ _ reading (.root coherent.root) rfl

private theorem parent_display_rendered {e : env.Environment}
    (rendered : NamesRendered e) {id : U32} {nm : Lean.Name} {text : alloc.sync.Arc Str}
    (reading : NameReads e.name_keys id nm)
    (indexed : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index e.names
      (UScalar.cast .Usize id) = ok text) :
    ∃ display, StrReads (alloc.sync.Arc.deref text) display ∧ display.toList = renderName nm := by
  change verified_arena.Arena.get e.names (UScalar.cast .Usize id) = ok text at indexed
  have slot := Levels.arena_get indexed
  rw [U32.cast_Usize_val_eq] at slot
  obtain ⟨other, display, hn, hs, he⟩ := rendered id text slot
  have same := hn.functional reading
  subst other
  exact ⟨display, hs, he⟩

private theorem name_commit_rendered {before after : env.Environment} {key : env.NameKey}
    {nm : Lean.Name} {id fresh : U32} {text : alloc.sync.Arc Str} {display : String}
    {vacant : std.collections.hash.map.VacantEntry env.NameKey U32 alloc.alloc.Global}
    {back : std.collections.hash.map.Entry env.NameKey U32 alloc.alloc.Global →
      std.collections.hash.map.HashMap env.NameKey U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (coherent : NamesCoherent before) (rendered : NamesRendered before)
    (reading : NameKeyReads before.name_keys key nm)
    (freshIndex : fresh.val = (arenaData before.name_keys).length)
    (shown : StrReads (alloc.sync.Arc.deref text) display)
    (equation : display.toList = renderName nm)
    (run : (do
      let keys ← verified_arena.Arena.push before.name_keys key
      let names ← verified_arena.Arena.push before.names text
      let (borrowed, commit) ← env.copy_on_write
        (std.collections.hash.map.HashMap.Insts.CoreCloneClone
          (core.clone.CloneArc Str) core.clone.CloneU32
          rustc_hash.FxBuildHasher.Insts.CoreCloneClone core.clone.CloneGlobal) before.name_map
      let (_, displayMap) ← std.collections.hash.map.HashMap.insert
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher borrowed text fresh
      ok (fresh, {before with name_keys := keys, names := names, name_map := commit displayMap, name_intern := back (.Vacant {vacant with value := some fresh})})) = ok (id, after)) :
    NamesRendered after := by
  obtain ⟨keys, hk, run⟩ := Proof.Fixpoint.bind_eq_ok run
  obtain ⟨texts, ht, run⟩ := Proof.Fixpoint.bind_eq_ok run
  obtain ⟨⟨borrowed, commit⟩, hc, run⟩ := Proof.Fixpoint.bind_eq_ok run
  obtain ⟨⟨_, displayMap⟩, hd, run⟩ := Proof.Fixpoint.bind_eq_ok run
  cases Result.ok_injective run
  have grows := Levels.arena_push_extends hk
  have read := (reading.mono grows).at_handle (id := id)
    (by rw [Levels.arena_push hk, freshIndex]; simp)
  exact NamesRendered.append coherent rendered freshIndex
    (Levels.arena_push hk) (Levels.arena_push ht) read shown equation

private theorem name_commit_part_rendered {before after : env.Environment} {key : env.NameKey}
    {nm parent : Lean.Name} {pre id fresh : U32} {part : alloc.sync.Arc Str} {shown : String}
    {component : String ⊕ Nat}
    {vacant : std.collections.hash.map.VacantEntry env.NameKey U32 alloc.alloc.Global}
    {back : std.collections.hash.map.Entry env.NameKey U32 alloc.alloc.Global →
      std.collections.hash.map.HashMap env.NameKey U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (coherent : NamesCoherent before) (rendered : NamesRendered before)
    (reading : NameKeyReads before.name_keys key nm)
    (parentReading : NameReads before.name_keys pre parent)
    (freshIndex : fresh.val = (arenaData before.name_keys).length)
    (partReading : StrReads (alloc.sync.Arc.deref part) shown)
    (partEquation : shown.toList = renderComponent component)
    (components : nameComponents nm = nameComponents parent ++ [component])
    (run : (do
    if pre = 0#u32
    then
      let (i1, insert_back) ←
        std.collections.hash.map.VacantEntry.insert vacant fresh
      let a ← verified_arena.Arena.push before.name_keys key
      let a2 ← verified_arena.Arena.push before.names (alloc.sync.Arc.clone part)
      let (hm, copy_on_write_back) ←
        env.copy_on_write
          (std.collections.hash.map.HashMap.Insts.CoreCloneClone
          (core.clone.CloneArc Str) core.clone.CloneU32
          rustc_hash.FxBuildHasher.Insts.CoreCloneClone
          core.clone.CloneGlobal) before.name_map
      let (_, hm1) ←
        std.collections.hash.map.HashMap.insert
          (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global
          Str.Insts.CoreCmpEq) (alloc.sync.Arc.Insts.CoreHashHash
          alloc.alloc.Global Str.Insts.CoreHashHash)
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher hm part
          fresh
      let a3 := copy_on_write_back hm1
      let entry1 := insert_back i1
      let hm2 := back (std.collections.hash.map.Entry.Vacant entry1)
      ok (fresh,
        {
          before
            with
            names := a2, name_map := a3, name_keys := a, name_intern := hm2
        })
    else
      let «prefix» ←
        verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index before.names
          (UScalar.cast .Usize pre)
      let i2 ← core.str.Str.len (alloc.sync.Arc.deref «prefix»)
      let i3 ← i2 + 1#usize
      let i4 ← core.str.Str.len (alloc.sync.Arc.deref part)
      let i5 ← i3 + i4
      let text ← alloc.string.String.with_capacity i5
      let text1 ← alloc.string.String.push_str text (alloc.sync.Arc.deref «prefix»)
      let text2 ← alloc.string.String.push text1 '.'
      let text3 ← alloc.string.String.push_str text2 (alloc.sync.Arc.deref part)
      let display ←
        core.convert.IntoFrom.into
          alloc.sync.ArcStr.Insts.CoreConvertFromString text3
      let (i6, insert_back) ←
        std.collections.hash.map.VacantEntry.insert vacant fresh
      let a ← verified_arena.Arena.push before.name_keys key
      let a2 ← verified_arena.Arena.push before.names (alloc.sync.Arc.clone display)
      let (hm, copy_on_write_back) ←
        env.copy_on_write
          (std.collections.hash.map.HashMap.Insts.CoreCloneClone
          (core.clone.CloneArc Str) core.clone.CloneU32
          rustc_hash.FxBuildHasher.Insts.CoreCloneClone
          core.clone.CloneGlobal) before.name_map
      let (_, hm1) ←
        std.collections.hash.map.HashMap.insert
          (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global
          Str.Insts.CoreCmpEq) (alloc.sync.Arc.Insts.CoreHashHash
          alloc.alloc.Global Str.Insts.CoreHashHash)
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher hm
          display fresh
      let a3 := copy_on_write_back hm1
      let entry1 := insert_back i6
      let hm2 := back (std.collections.hash.map.Entry.Vacant entry1)
      ok (fresh,
        {
          before
            with
            names := a2, name_map := a3, name_keys := a, name_intern := hm2
        })) = ok (id, after)) : NamesRendered after := by
  have child : renderName nm = if parent = .anonymous then renderComponent component
      else renderName parent ++ ['.'] ++ renderComponent component := by
    unfold renderName
    rw [components]
    exact renderName_child parent component
  split at run
  · next root =>
    have parentRoot := (root_handle_iff coherent parentReading).mp root
    simp only [std.collections.hash.map.VacantEntry.insert, bind_ok, lift,
      alloc.sync.Arc.clone] at run
    try dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
    apply name_commit_rendered coherent rendered reading freshIndex partReading _ run
    simpa only [child, parentRoot, ↓reduceIte] using partEquation
  · next nonroot =>
    simp only [lift, bind_ok] at run
    obtain ⟨prefixText, indexed, run⟩ := bind_eq_ok run
    obtain ⟨prefixDisplay, prefixReading, prefixEquation⟩ := parent_display_rendered rendered parentReading indexed
    try simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨initial, allocated, run⟩ := bind_eq_ok run
    have empty : initial = "" := by
      unfold alloc.string.String.with_capacity at allocated
      split at allocated
      · exact (Result.ok_injective allocated).symm
      · simp at allocated
    subst initial
    simp only [lift, bind_ok, alloc.sync.Arc.deref] at run
    obtain ⟨left, pushedLeft, run⟩ := bind_eq_ok run
    have prefixModel := model_string_reads prefixReading
    simp only [alloc.sync.Arc.deref] at prefixModel
    simp only [alloc.string.String.push_str, prefixModel,
      bind_ok, bind_tc_ok, String.empty_append] at pushedLeft
    cases Result.ok_injective pushedLeft
    obtain ⟨dot, pushedDot, run⟩ := bind_eq_ok run
    simp only [alloc.string.String.push] at pushedDot
    cases Result.ok_injective pushedDot
    obtain ⟨text, pushedPart, run⟩ := bind_eq_ok run
    have partModel := model_string_reads partReading
    simp only [alloc.sync.Arc.deref] at partModel
    simp only [alloc.string.String.push_str, partModel,
      bind_ok, bind_tc_ok] at pushedPart
    cases Result.ok_injective pushedPart
    obtain ⟨display, encoded, run⟩ := bind_eq_ok run
    change StdModel.strOfString (prefixDisplay.push '.' ++ shown) = ok display at encoded
    have displayReading := str_of_string_reads encoded
    have displayEquation : (prefixDisplay.push '.' ++ shown).toList = renderName nm := by
      have parentNonroot : parent ≠ .anonymous := fun h => nonroot ((root_handle_iff coherent parentReading).mpr h)
      rw [child, ite_eq_right parentNonroot, String.toList_append, String.toList_push,
        prefixEquation, partEquation]
    simp only [std.collections.hash.map.VacantEntry.insert, bind_ok, lift,
      alloc.sync.Arc.clone] at run
    try dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
    exact name_commit_rendered coherent rendered reading freshIndex displayReading displayEquation run

private theorem name_render_length_cast {length : Usize} {r : core.result.Result U32 core.num.error.TryFromIntError}
    {fresh : U32}
    (hc : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from length = ok r)
    (he : core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug
      r (toStr "name arena exhausted its index type") = ok fresh) : fresh.val = length.val := by
  unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar at hc
  split at hc
  · cases Result.ok_injective hc
    simp only [core.result.Result.expect, bind_ok] at he
    cases Result.ok_injective he
    simp only [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    scalar_tac
  · cases Result.ok_injective hc
    simp [core.result.Result.expect] at he


/-- Structural interning preserves the exact rendering equation, including insertions whose escaped display shadows an existing handle. -/
theorem intern_name_rendered {before after : env.Environment} {key : env.NameKey}
    {nm : Lean.Name} {id : U32} (coherent : NamesCoherent before) (rendered : NamesRendered before)
    (reading : NameKeyReads before.name_keys key nm)
    (run : env.Environment.intern_name before key = ok (id, after)) : NamesRendered after := by
  unfold env.Environment.intern_name at run
  obtain ⟨length, hlen, run⟩ := bind_eq_ok run
  obtain ⟨cast, hc, run⟩ := bind_eq_ok run
  obtain ⟨fresh, hf, run⟩ := bind_eq_ok run
  have freshIndex : fresh.val = (arenaData before.name_keys).length :=
    (name_render_length_cast hc hf).trans ((Levels.arena_len hlen).trans coherent.aligned)
  obtain ⟨⟨entry, back⟩, entered, run⟩ := bind_eq_ok run
  have effect := map_entry_effect name_key_eq_spec entered
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
  cases entry with
  | Occupied occupied =>
    simp only [std.collections.hash.map.OccupiedEntry.get, bind_ok] at run
    cases Result.ok_injective run
    exact rendered.congr rfl rfl
  | Vacant vacant =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
    obtain ⟨keyEq, absent, update⟩ := effect
    simp only [std.collections.hash.map.VacantEntry.key, bind_ok, keyEq, name_key_clone] at run
    cases key with
    | Root =>
      have present := (coherent.intern .Root 0#u32).mpr coherent.root
      simp [absent] at present
    | Str pre component =>
      have keyReading := reading
      cases reading with
      | str parentReading textReading =>
        simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at run
        obtain ⟨escaped, escapeRun, run⟩ := bind_eq_ok run
        obtain ⟨part, partRun, run⟩ := bind_eq_ok run
        obtain ⟨display, partReading, partEquation⟩ :=
          string_component_rendering textReading (needs_escape_result textReading escapeRun) partRun
        try dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
        exact name_commit_part_rendered (part := part) (vacant := vacant) (back := back) (id := id) coherent rendered keyReading parentReading freshIndex
          partReading partEquation rfl run
    | Num pre number =>
      have keyReading := reading
      cases reading with
      | num parentReading numberReading =>
        cases numberReading
        simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at run
        obtain ⟨initial, initialized, run⟩ := bind_eq_ok run
        have hashText : alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "#") = ok "#" := by cbv
        have initialEq := Result.ok_injective (hashText.symm.trans initialized)
        subst initial
        obtain ⟨numberText, written, run⟩ := bind_eq_ok run
        have numberEquation := push_big_decimal_rendering written
        obtain ⟨part, encoded, run⟩ := bind_eq_ok run
        change StdModel.strOfString numberText = ok part at encoded
        have partReading := str_of_string_reads encoded
        have partEquation : numberText.toList = renderComponent (.inr number.val) := by
          rw [numberEquation]
          simp [renderComponent, String.toList_append]
        try dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
        exact name_commit_part_rendered (part := part) (vacant := vacant) (back := back) (id := id) coherent rendered keyReading parentReading freshIndex
          partReading partEquation rfl run

/-- Interning any further name retains the handle selected by every escape-free structural display. Escaped shadowing therefore leaves these lookups unchanged. -/
theorem intern_name_lookup_escapeFree {before after : env.Environment} {key : env.NameKey}
    {nm oldName : Lean.Name} {id oldId : U32} {text : alloc.sync.Arc Str} {display : String}
    (coherent : NamesCoherent before) (rendered : NamesRendered before)
    (reading : NameKeyReads before.name_keys key nm)
    (oldReading : NameReads before.name_keys oldId oldName)
    (literal : StrReads (alloc.sync.Arc.deref text) display)
    (equation : display.toList = renderName oldName) (safe : '«' ∉ display.toList)
    (run : env.Environment.intern_name before key = ok (id, after)) :
    after.name_map.contents.lookup text = some oldId := by
  obtain ⟨coherentAfter, growth, _⟩ := intern_name_spec coherent reading run
  exact NamesRendered.lookup_name coherentAfter (intern_name_rendered coherent rendered reading run)
    (oldReading.mono growth) literal equation safe

/-- Every successful string-component insertion preserves name rendering. -/
theorem str_name_rendered {before after : env.Environment} {pre id : U32}
    {part : Str} {text : String} (coherent : NamesCoherent before) (rendered : NamesRendered before)
    (reading : StrReads part text)
    (run : env.Environment.str_name before pre part = ok (id, after)) : NamesRendered after := by
  simp only [env.Environment.str_name, core.convert.IntoFrom.into,
    alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str,
    alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, bind_ok] at run
  obtain ⟨nm, keyReading⟩ := intern_name_key_readable coherent (key := .Str pre part) ⟨text, reading⟩ run
  exact intern_name_rendered coherent rendered keyReading run

/-- Every successful numeric-component insertion preserves name rendering. -/
theorem num_name_rendered {before after : env.Environment} {pre id : U32} {number}
    (coherent : NamesCoherent before) (rendered : NamesRendered before)
    (run : env.Environment.num_name before pre number = ok (id, after)) : NamesRendered after := by
  obtain ⟨nm, keyReading⟩ := intern_name_key_readable coherent (key := .Num pre number) trivial run
  exact intern_name_rendered coherent rendered keyReading run

/-- The initial environment's sole display is the empty rendering of its structural root. -/
theorem environment_new_names_rendered {e : env.Environment}
    (run : env.Environment.new = ok e) : NamesRendered e := by
  have coherent := environment_new_names_coherent run
  unfold env.Environment.new at run
  obtain ⟨initial, initialized, run⟩ := bind_eq_ok run
  obtain ⟨rootText, encoded, run⟩ := bind_eq_ok run
  obtain ⟨texts, pushed, run⟩ := bind_eq_ok run
  obtain ⟨keys, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨_, intern⟩, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨borrowed, back⟩, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨_, displayMap⟩, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  have emptyNames : arenaData initial.names = [] := by
    unfold env.Environment.Insts.CoreDefaultDefault.default at initialized
    obtain ⟨_, _, initialized⟩ := bind_eq_ok initialized
    obtain ⟨names, defaultNames, initialized⟩ := bind_eq_ok initialized
    obtain ⟨_, _, initialized⟩ := bind_eq_ok initialized
    obtain ⟨_, _, initialized⟩ := bind_eq_ok initialized
    obtain ⟨_, _, initialized⟩ := bind_eq_ok initialized
    cases Result.ok_injective initialized
    exact Levels.arena_default_empty defaultNames
  have slots := Levels.arena_push pushed
  rw [emptyNames, List.nil_append] at slots
  intro id text slot
  change (arenaData texts)[id.val]? = some text at slot
  rw [slots] at slot
  have bound : id.val < 1 := by simpa using (List.getElem?_eq_some_iff.mp slot).1
  have zeroIndex : id.val = 0 := by omega
  have zero : id = 0#u32 := UScalar.eq_of_val_eq (by scalar_tac)
  rw [zeroIndex] at slot
  cases Option.some.inj slot
  simp only [alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from] at encoded
  cases Result.ok_injective encoded
  refine ⟨.anonymous, "", ?_,
    str_of_string_reads (Native.FixedEval.runtime_string_eq _ (by rw [U32.max_eq]; decide)), rfl⟩
  rw [zero]
  exact .root coherent.root

end
end Kernel.Proof.Reader
