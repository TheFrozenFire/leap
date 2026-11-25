import Lean

/-!
`leap-views LIST`: lean-rt's typed views (`elab/lean-rt/src/views.rs`) of the types `LIST` names, one per line,
`hosted` after a type whose values may be host handles. Each constructor's layout is the one stock's compiler stored
for it (`Lean.Compiler.LCNF.getCtorLayout`): object fields, `USize` fields and scalars at their offsets, irrelevant
fields dropped. A type with computed fields is laid out as its implementation (`T._impl`), a structure with one
relevant field as that field (`hasTrivialImpureStructure?`).
-/

open Lean Meta Compiler.LCNF

structure VEntry where
  name : Name
  hosted : Bool

def rustKeywords : List String :=
  ["as", "break", "const", "continue", "crate", "else", "enum", "extern", "false", "fn", "for", "if", "impl", "in",
   "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return", "self", "Self", "static", "struct", "super",
   "trait", "true", "type", "unsafe", "use", "where", "while", "async", "await", "dyn", "abstract", "become", "box",
   "do", "final", "macro", "override", "priv", "typeof", "unsized", "virtual", "yield", "try", "gen"]

/-- Methods every handle has (`Ref<'a, T>`), which a field accessor must not shadow. -/
def handleMethods : List String :=
  ["raw", "to_owned", "erase", "cast", "same", "is_scalar", "unbox", "index", "tag", "obj_tag", "is_external",
   "is_shared", "addr", "obj_field", "usize_field", "scalar_at", "hosted_tag", "hosted_field", "hosted_scalar", "view",
   "this", "clone", "new"]

def isIdent (s : String) : Bool :=
  !s.isEmpty && !(s.front.isDigit) && s.all fun c => c.isAlphanum || c == '_'

def snake (s : String) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    if c.isUpper then
      unless out.isEmpty || out.back == '_' do out := out.push '_'
      out := out.push c.toLower
    else
      out := out.push c
  return out

def camel (s : String) : String :=
  String.join <| (s.splitOn "_").map String.capitalize

/-- An accessor's or builder parameter's name for field `n` (field `i` of its constructor). -/
def fieldName (n : Name) (i : Nat) : String :=
  let s := match n with
    | .str .anonymous s => snake s
    | _ => ""
  if !isIdent s then s!"field{i}"
  else if rustKeywords.contains s || handleMethods.contains s then s ++ "_"
  else s

/-- The Rust marker of type `n`: its components after `Lean`, joined. -/
def marker (n : Name) : String :=
  let cs := n.components.map toString
  let cs := if cs.head? == some "Lean" && cs.length > 1 then cs.tail! else cs
  String.join (cs.map String.capitalize)

/-- The Rust marker of a field of type `ty`: a viewed type's, a container's of its elements', or `Any`. A definition
that is not a viewed type (an abbreviation such as `LMVarId`) is unfolded. -/
partial def tyMarker (known : NameMap String) (ty : Expr) : MetaM String := do
  let ty := ty.consumeMData.headBeta
  let .const n _ := ty.getAppFn | return "Any"
  let args := ty.getAppArgs
  if let some m := known.find? n then return m
  match n, args with
  | ``Array, #[a] => return s!"Array<{← tyMarker known a}>"
  | ``List, #[a] => return s!"List<{← tyMarker known a}>"
  | ``Option, #[a] => return s!"Opt<{← tyMarker known a}>"
  | ``Prod, #[a, b] => return s!"Prod<{← tyMarker known a}, {← tyMarker known b}>"
  | ``Nat, _ => return "Nat"
  | ``String, _ => return "Str"
  | _, _ =>
    match ← unfoldDefinition? ty with
    | some ty' => tyMarker known ty'
    | none => return "Any"

def scalarType (sz : Nat) (leanTy : Expr) : String :=
  match sz, leanTy.consumeMData.getAppFn.constName? with
  | 1, some ``Bool => "bool"
  | 1, _ => "u8"
  | 2, _ => "u16"
  | 4, some ``Float32 => "f32"
  | 4, _ => "u32"
  | 8, some ``Float => "f64"
  | _, _ => "u64"

/-- One relevant field of a constructor: its accessor name, Lean type, and place. -/
inductive VField where
  | obj (name : String) (lean : String) (marker : String) (i : Nat)
  | usize (name : String) (lean : String) (i : Nat)
  | scalar (name : String) (lean : String) (rust : String) (off : Nat)

structure VCtor where
  name : Name
  /-- The constructor the runtime builds: `name` or its implementation. -/
  runtime : Name
  variant : String
  layout : CtorLayout
  fields : Array VField

def ctorOf (known : NameMap String) (ctor : Name) : MetaM VCtor := do
  let env ← getEnv
  let runtime := if env.contains (ctor ++ `_impl) then ctor ++ `_impl else ctor
  let layout ← getCtorLayout runtime
  let .ctorInfo info ← getConstInfo runtime | throwError "{runtime} is not a constructor"
  let .ctorInfo source ← getConstInfo ctor | throwError "{ctor} is not a constructor"
  -- An implementation's constructor takes the computed fields first, then the constructor's own.
  let computed := info.numFields - source.numFields
  forallTelescopeReducing info.type fun xs _ => do
    let own ← (List.range source.numFields).mapM fun j =>
      return fieldName (← xs[info.numParams + computed + j]!.fvarId!.getDecl).userName j
    let mut fields := #[]
    for j in [0:info.numFields] do
      let x := xs[info.numParams + j]!
      let decl ← x.fvarId!.getDecl
      let name := if j < computed then
          let n := fieldName decl.userName j
          if own.contains n then n ++ "_computed" else n
        else own[j - computed]!
      let lean := (toString (← ppExpr decl.type)).replace "\n" " "
      match layout.fieldInfo[j]! with
      | .object i _ => fields := fields.push (.obj name lean (← tyMarker known decl.type) i)
      | .usize i => fields := fields.push (.usize name lean i)
      | .scalar sz off _ => fields := fields.push (.scalar name lean (scalarType sz decl.type) off)
      | .erased | .void => pure ()
    let variant := match ctor with
      | .str _ s => camel (snake s)
      | _ => "Ctor"
    return { name := ctor, runtime, variant, layout, fields }

def docField : VField → String
  | .obj n l _ _ | .usize n l _ | .scalar n l _ _ => s!"    /// `{n} : {l}`\n"

/-- The accessors of `c`'s fields on `self`, a `Ref<'a, _>` of a value it built (`this` the expression for it). -/
def accessors (c : VCtor) (hosted : Bool) (this : String) : String := Id.run do
  let info := c.layout.ctorInfo
  let (cidx, size, n) := (info.cidx, info.size, info.size + info.usize)
  let mut out := ""
  for f in c.fields do
    out := out ++ docField f ++ "    #[inline(always)]\n"
    out := out ++ match f, hosted with
      | .obj name _ m i, false =>
        s!"    pub fn {name}(self) -> Ref<'a, {m}> \{ unsafe \{ {this}.obj_field({cidx}, {size}, {i}) } }\n"
      | .obj name _ m i, true =>
        s!"    pub fn {name}<H: Host>(self, rt: &mut Rt<H>) -> R<Ref<'a, {m}>> \{ unsafe \{ {this}.hosted_field(rt, {cidx}, {size}, {i}) } }\n"
      | .usize name _ i, _ =>
        s!"    pub fn {name}(self) -> usize \{ unsafe \{ {this}.usize_field({cidx}, {size}, {i}) } }\n"
      | .scalar name _ t off, false =>
        s!"    pub fn {name}(self) -> {t} \{ unsafe \{ {this}.scalar_at({cidx}, {size}, {n}, {off}) } }\n"
      | .scalar name _ t off, true =>
        s!"    pub fn {name}<H: Host>(self, rt: &mut Rt<H>) -> R<{t}> \{ unsafe \{ {this}.hosted_scalar(rt, {cidx}, {size}, {n}, {off}) } }\n"
  return out

/-- A builder of `c`'s values from their relevant fields, named `fn`. -/
def builder (c : VCtor) (fnName : String) : String := Id.run do
  let info := c.layout.ctorInfo
  let params := c.fields.toList.map fun
    | .obj name _ t _ => s!"{name}: Obj<{t}>"
    | .usize name _ _ => s!"{name}: usize"
    | .scalar name _ t _ => s!"{name}: {t}"
  let mut out := s!"    /// `{c.name}`\n    pub fn {fnName}({", ".intercalate params}) -> Self \{\n"
  if info.size == 0 && info.usize == 0 && info.ssize == 0 then
    return out ++ s!"        unsafe \{ Obj::scalar({info.cidx}).cast() }\n    }\n"
  let objs := c.fields.toList.filterMap fun | .obj name .. => some s!"{name}.erase()" | _ => none
  out := out ++ s!"        let mut o = Obj::ctor::<{objs.length}>({info.cidx}, [{", ".intercalate objs}], {8 * info.usize + info.ssize});\n"
  for f in c.fields do
    match f with
    | .usize name _ i => out := out ++ s!"        o.set_usize_field({i}, {name});\n"
    | .scalar name _ _ off => out := out ++ s!"        o.set_scalar_field({info.size + info.usize}, {off}, {name});\n"
    | .obj .. => pure ()
  return out ++ "        unsafe { o.cast() }\n    }\n"

def emitType (known : NameMap String) (e : VEntry) : MetaM (String × Array VCtor) := do
  let m := (known.find? e.name).get!
  let .inductInfo iv ← getConstInfo e.name | throwError "{e.name} is not an inductive type"
  if let some t ← hasTrivialImpureStructure? e.name then
    let .ctorInfo ci ← getConstInfo t.ctorName | unreachable!
    let fieldTy ← forallTelescopeReducing ci.type fun xs _ => xs[t.numParams + t.fieldIdx]!.fvarId!.getType
    let target ← tyMarker known fieldTy
    return (s!"/// `{e.name}`, represented as its one relevant field.\npub type {m} = {target};\n\n", #[])
  let ctors ← iv.ctors.toArray.mapM (ctorOf known)
  let computed := (← getEnv).contains (e.name ++ `_impl)
  let mut out := s!"/// `{e.name}`\npub enum {m} \{}\n\n"
  if h : ctors.size = 1 then
    let c := ctors[0]
    out := out ++ s!"impl<'a> Ref<'a, {m}> \{\n{accessors c e.hosted "self"}}\n\n"
    unless e.hosted || computed do
      out := out ++ s!"impl Obj<{m}> \{\n{builder c "new"}}\n\n"
    return (out, ctors)
  -- An enumeration's view holds no value.
  let (lt, derives) := if ctors.all (·.fields.isEmpty) then ("", "Clone, Copy, PartialEq, Eq, Debug") else ("<'a>", "Clone, Copy")
  let viewTy := s!"{m}View"
  out := out ++ s!"/// A `{e.name}` by its constructor.\n#[derive({derives})]\npub enum {viewTy}{lt} \{\n"
  for c in ctors do
    if c.fields.isEmpty then out := out ++ s!"    {c.variant},\n"
    else out := out ++ s!"    {c.variant}({m}{c.variant}<'a>),\n"
  out := out ++ "}\n\n"
  for c in ctors do
    unless c.fields.isEmpty do
      out := out ++ s!"/// A `{c.name}`.\n#[derive(Clone, Copy)]\npub struct {m}{c.variant}<'a>(Ref<'a, {m}>);\n\n"
      out := out ++ s!"impl<'a> {m}{c.variant}<'a> \{\n    #[inline(always)]\n    pub fn this(self) -> Ref<'a, {m}> \{ self.0 }\n"
      out := out ++ accessors c e.hosted "self.0" ++ "}\n\n"
  let arms := ctors.toList.map fun c =>
    if c.fields.isEmpty then s!"            {c.layout.ctorInfo.cidx} => {viewTy}::{c.variant},\n"
    else s!"            {c.layout.ctorInfo.cidx} => {viewTy}::{c.variant}({m}{c.variant}(self)),\n"
  let arms := String.join arms
  out := out ++ s!"impl<'a> Ref<'a, {m}> \{\n    /// The value by its constructor.\n    #[inline(always)]\n"
  if e.hosted then
    out := out ++ s!"    pub fn view<H: Host>(self, rt: &mut Rt<H>) -> R<{viewTy}{lt}> \{\n        Ok(match self.hosted_tag(rt)? \{\n{arms}            t => return trap(format!(\"a {e.name} of constructor index \{t}\")),\n        })\n    }\n}\n\n"
  else
    out := out ++ s!"    pub fn view(self) -> {viewTy}{lt} \{\n        match self.obj_tag() \{\n{arms}            t => unreachable!(\"a {e.name} of constructor index \{t}\"),\n        }\n    }\n}\n\n"
  unless e.hosted || computed do
    out := out ++ s!"impl Obj<{m}> \{\n"
    for c in ctors do
      let n := match c.name with | .str _ s => fieldName (.str .anonymous s) 0 | _ => "ctor"
      out := out ++ builder c n
    out := out ++ "}\n\n"
  return (out, ctors)

def run (entries : Array VEntry) : MetaM String := do
  let known := entries.foldl (fun m e => m.insert e.name (marker e.name)) {}
  let mut seen : Std.HashMap String Name := {}
  for e in entries do
    let m := (known.find? e.name).get!
    if let some other := seen[m]? then throwError "{e.name} and {other} have the same marker {m}"
    seen := seen.insert m e.name
  let mut body := ""
  let mut layouts := ""
  for e in entries do
    let (out, ctors) ← emitType known e
    body := body ++ out
    for c in ctors do
      let i := c.layout.ctorInfo
      layouts := layouts ++ s!"    Layout \{ name: \"{c.runtime}\", cidx: {i.cidx}, size: {i.size}, usize: {i.usize}, ssize: {i.ssize} },\n"
  let header := "//! Generated by `lake exe leap-views src/views.list` (`elab/lean-meta/Views.lean`); `views::tests` checks that it\n//! is current. Typed views of the Lean types `views.list` names, at the layouts stock's compiler gives them.\n#![allow(clippy::all, unused_mut, unused_imports)]\nuse crate::interp::{trap, Host, R, Rt};\nuse crate::obj::{Any, Obj, Ref};\nuse crate::view::{Array, Layout, List, Nat, Opt, Prod, Str};\n\n"
  return header ++ body ++ s!"/// The constructors these views read, as every compiled use must build them.\npub const LAYOUTS: &[Layout] = &[\n{layouts}];\n"

unsafe def main (args : List String) : IO Unit := do
  let [list] := args | throw <| IO.userError "usage: leap-views LIST"
  let entries := (← IO.FS.lines list).filterMap fun l =>
    match (l.splitOn " ").filter (!·.isEmpty) with
    | [n] => some { name := n.toName, hosted := false }
    | [n, "hosted"] => some { name := n.toName, hosted := true }
    | _ => none
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Lean }, { module := `LeapMeta }] {}
  let ctx : Core.Context := { fileName := "<views>", fileMap := default, maxHeartbeats := 0 }
  let (out, _) ← (run entries).run' {} |>.toIO ctx { env }
  IO.print out
