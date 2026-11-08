import Proof.Native.PrivateGroups
import Proof.Native.PackageTrace

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Native

noncomputable section

/-- The native loader's private declaration map type. -/
abbrev DeclarationMap := std.collections.hash.map.HashMap U32 env.Decl
  rustc_hash.FxBuildHasher alloc.alloc.Global

/-- The exact finite contents update for an ordered declaration sequence.
Every original binding outside the sequence's names is retained. -/
def declarationUpdates (before : Model.FiniteMap U32 env.Decl)
    (declarations : List env.Decl) : Model.FiniteMap U32 env.Decl :=
  declarations.foldl (fun map decl => map.put decl.name decl) before

/-- A declaration came from the generated base-declaration parser at the
retained input snapshot, with the exact native kind supplied by its caller. -/
def ParsedNativeDeclaration (input : parse.Input) (decl : env.Decl) : Prop :=
  ∃ value kind, parse.Input.base_decl input value kind = ok (.Ok decl)

/-- Unwrapping a successful base-declaration result exposes exactly its
original parsed declaration; the error case cannot be inserted in a map. -/
theorem ParsedNativeDeclaration.of_unwrap {input value kind status decl}
    (hbase : parse.Input.base_decl input value kind = ok status)
    (hunwrap : core.result.Result.unwrap error_ast.Error.Insts.CoreFmtDebug status = ok decl) :
    ParsedNativeDeclaration input decl := by
  cases status with
  | Ok parsed =>
    cases Result.ok_injective hunwrap
    exact ⟨value, kind, hbase⟩
  | Err error => simp [core.result.Result.unwrap] at hunwrap

/-- Complete private-map and package-member enumeration for one generated
loader loop. The parsed declarations are kept in source order, even though
finite-map insertion enumerates newest bindings first. -/
def DeclarationChunk (input : parse.Input) (before after : DeclarationMap)
    (members result : alloc.vec.Vec U32) : Prop :=
  ∃ declarations, after.contents = declarationUpdates before.contents declarations ∧
    result.val = members.val ++ declarations.map env.Decl.name ∧
    ∀ decl ∈ declarations, ParsedNativeDeclaration input decl

/-- An exhausted declaration loop inserts no bindings or package members. -/
theorem DeclarationChunk.nil (input : parse.Input) (before : DeclarationMap)
    (members : alloc.vec.Vec U32) : DeclarationChunk input before before members members :=
  ⟨[], rfl, by simp, by simp⟩

/-- A successful generated insertion prepends precisely its parsed declaration
to the source-ordered chunk witness, retaining both complete map contents and
complete package members. -/
theorem DeclarationChunk.cons {input before middle after members pushed result decl old}
    (hdecl : ParsedNativeDeclaration input decl)
    (hpush : alloc.vec.Vec.push members decl.name = ok pushed)
    (hput : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher before decl.name decl = ok (old, middle))
    (tail : DeclarationChunk input middle after pushed result) :
    DeclarationChunk input before after members result := by
  obtain ⟨declarations, hcontents, hnames, hparsed⟩ := tail
  refine ⟨decl :: declarations, ?_, ?_, ?_⟩
  · rw [hcontents, Terms.map_insert_contents Terms.u32_eq_spec hput]
    rfl
  · rw [hnames, Levels.vec_push_val hpush]
    simp only [List.map_cons, List.append_assoc, List.singleton_append]
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hdecl
    · exact hparsed d hd

/-- Successive native declaration loops compose in source order, including
replacement of any earlier binding with the same raw name handle. -/
theorem DeclarationChunk.append {input before middle after members next result}
    (left : DeclarationChunk input before middle members next)
    (right : DeclarationChunk input middle after next result) :
    DeclarationChunk input before after members result := by
  obtain ⟨ds, hd, hn, hp⟩ := left
  obtain ⟨es, he, hm, hq⟩ := right
  refine ⟨ds ++ es, ?_, ?_, ?_⟩
  · rw [he, hd]
    simp only [declarationUpdates, List.foldl_append]
  · rw [hm, hn, List.map_append, List.append_assoc]
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hp d hd
    · exact hq d hd

macro "native_declaration_step " h:ident : tactic => `(tactic|
  first
  | dsimp! (config := {zeta := true, iota := true, proj := true}) only at $h:ident
  | simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at $h:ident
  | (guard_cursor_call $h parse.Input.base_decl
     obtain ⟨status, hbase, $h⟩ := bind_eq_ok $h
     obtain ⟨decl, hunwrap, $h⟩ := bind_eq_ok $h
     have hparsed := ParsedNativeDeclaration.of_unwrap hbase hunwrap)
  | (guard_cursor_call $h alloc.vec.Vec.push
     obtain ⟨pushed, hpush, $h⟩ := bind_eq_ok $h)
  | (guard_cursor_call $h std.collections.hash.map.HashMap.insert
     obtain ⟨⟨old, middle⟩, hput, $h⟩ := bind_eq_ok $h)
  | (guard_cursor_bind $h
     obtain ⟨value, hcall, $h⟩ := bind_eq_ok $h))

/-- Every successful generated type loop exposes its complete ordered
private declaration updates and package-member list. -/
theorem reference_type_declarations {input : parse.Input}
    {group : std.collections.hash.map.HashMap U32 (alloc.vec.Vec U32)
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    {value package : json.Value} {index : U32} {s0 s1 s2 s3 s4 last : Str}
    {doc doc1 : json.Document} :
    ∀ iter (before : DeclarationMap) members out,
      native.Reference.record_loop0 iter input before group value members package index s0 s1 s2 s3 s4 doc last doc1 = ok out →
        DeclarationChunk input before out.1 members out.2.2.1 := by
  partial_induct native.Reference.record_loop0
  intro loop ih iter before members out h
  dsimp only at h
  obtain ⟨⟨item, next⟩, hn, h⟩ := bind_eq_ok h
  cases item with
  | none =>
    cases Result.ok_injective h
    exact .nil _ _ _
  | some value =>
    repeat' native_declaration_step h
    exact DeclarationChunk.cons (by assumption) (by assumption) (by assumption)
      (ih next _ _ out h)

/-- Every successful generated constructor loop exposes its complete ordered
private declaration updates and package-member list. -/
theorem reference_constructor_declarations {input : parse.Input}
    {group : std.collections.hash.map.HashMap U32 (alloc.vec.Vec U32)
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    {value package : json.Value} {index : U32} {s0 s1 s2 s3 s4 s5 last : Str}
    {doc doc1 : json.Document} :
    ∀ iter (before : DeclarationMap) members out,
      native.Reference.record_loop1 iter input before group value members package index s0 s1 s2 s3 s4 s5 doc last doc1 = ok out →
        DeclarationChunk input before out.1 members out.2.2.1 := by
  partial_induct native.Reference.record_loop1
  intro loop ih iter before members out h
  dsimp only at h
  obtain ⟨⟨item, next⟩, hn, h⟩ := bind_eq_ok h
  cases item with
  | none =>
    cases Result.ok_injective h
    exact .nil _ _ _
  | some value =>
    repeat' native_declaration_step h
    exact DeclarationChunk.cons (by assumption) (by assumption) (by assumption)
      (ih next _ _ out h)

/-- Every successful generated recursor loop exposes its complete ordered
private declaration updates and package-member list. -/
theorem reference_recursor_declarations {input : parse.Input}
    {group : std.collections.hash.map.HashMap U32 (alloc.vec.Vec U32)
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    {value package : json.Value} {index : U32} {s0 s1 s2 s3 s4 s5 s6 last : Str}
    {doc doc1 : json.Document} :
    ∀ iter (before : DeclarationMap) members out,
      native.Reference.record_loop2 iter input before group value members package index s0 s1 s2 s3 s4 s5 s6 doc last doc1 = ok out →
        DeclarationChunk input before out.1 members out.2.1 := by
  partial_induct native.Reference.record_loop2
  intro loop ih iter before members out h
  dsimp only at h
  obtain ⟨⟨item, next⟩, hn, h⟩ := bind_eq_ok h
  cases item with
  | none =>
    cases Result.ok_injective h
    exact .nil _ _ _
  | some value =>
    repeat' native_declaration_step h
    exact DeclarationChunk.cons (by assumption) (by assumption) (by assumption)
      (ih next _ _ out h)

end
end Kernel.Proof.Native
