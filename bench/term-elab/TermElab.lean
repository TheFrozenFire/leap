/-
Harness for the elaboration benchmarks (see ../term-elab.md and ../verif-elab.md), run with stock
Lean 4.35 and the LEAN_PATH of the project whose files it reads:

  lean --load-dynlib=libinstructions.so --run TermElab.lean OPTIONS extract MODULE FILE OUT
  lean --load-dynlib=libinstructions.so --run TermElab.lean OPTIONS replay CORPUS OUT MODULE...
  lean --load-dynlib=libinstructions.so --run TermElab.lean OPTIONS survey MODULE FILE OUT
  lean --run TermElab.lean meta OUT_DIR MODULE... [-- MODULE...]

OPTIONS are the project's Lean options from its lakefile, as `-Dname=value` arguments.

`extract` elaborates FILE with stock Lean, command by command, and writes one JSON line per
declaration (`theorem`, `def`, `abbrev` or `instance`, without `match`, `do`, recursion or `where`)
that elaborated without errors: its constant name, kind, the syntax kinds inside its `by` blocks
(empty for a term-mode declaration), the declaration's syntax with term macros expanded (inside
`by` blocks too, where tactic syntax stays as written), and the
preamble of scope commands in effect (`namespace`, `section`, `open`, `variable`, `universe`,
`set_option`, `include`, `omit`, local `attribute`s).

`replay` imports MODULE... once and, for each corpus line, elaborates the preamble and then the
declaration from its recorded syntax, renamed so that it does not clash with the original,
stripped of attributes and with definitions made `noncomputable` so that code generation does not
run. It counts the user instructions of the declaration's elaboration on the calling thread
(kernel checking skipped, `Elab.async` off), checks that the result's type, and value for
definitions, is definitionally equal to the original declaration's, and then, untimed, checks the
replayed declaration and the auxiliary declarations its elaboration made with the kernel
(`kernelError`, null when the kernel accepts them).

`meta` imports MODULE... and writes the environment data that term elaboration, unification,
whnf and instance synthesis consult beyond kernel terms, one JSON object per line whose first key
names the record kind: non-semireducible reducibility statuses, instances (global and scoped, in
the order of the instance extension, with their discrimination tree keys), default instances,
classes, structures with fields, defaults and resolution order, projections, matchers,
`elab_as_elim`, `elab_without_expected_type`, coercions and `coe_decl`, unification hints,
auxiliary recursors, `noConfusion` shapes, structural recursion argument positions, deprecated
argument names, term elaborators and macros, `export` aliases, protected names and namespaces. It
writes one file per module of the import closure (see `exportMeta`), so that after a change only the
changed modules' files are written again (`-- MODULE...`).
-/
import Lean
open Lean Elab Command

@[extern "l_Leap_instructions"] opaque Leap.instructions : BaseIO Nat

namespace TermElab

/-! ## Syntax as JSON

A name is an array of components from the root; positions are dropped. -/

def nameToJson (n : Name) : Json :=
  Json.arr (go n []).toArray
where
  go : Name → List Json → List Json
    | .anonymous, acc => acc
    | .str p s, acc => go p (Json.str s :: acc)
    | .num p k, acc => go p ((k : Json) :: acc)

def nameFromJson (j : Json) : Except String Name := do
  (← j.getArr?).foldlM (init := .anonymous) fun n c =>
    match c with
    | .str s => pure (n.str s)
    | _ => return n.num (← c.getNat?)

partial def stxToJson : Syntax → Json
  | .missing => Json.null
  | .atom _ v => Json.mkObj [("a", v)]
  | .ident _ _ v pre => Json.mkObj [("i", nameToJson v), ("p", Json.arr (pre.map preToJson).toArray)]
  | .node _ k args => Json.mkObj [("k", nameToJson k), ("c", Json.arr (args.map stxToJson))]
where
  preToJson : Syntax.Preresolved → Json
    | .namespace ns => Json.mkObj [("ns", nameToJson ns)]
    | .decl n fs => Json.mkObj [("decl", nameToJson n), ("fields", Json.arr (fs.map Json.str).toArray)]

partial def stxFromJson (j : Json) : Except String Syntax := do
  if j.isNull then return .missing
  if let .ok v := j.getObjValAs? String "a" then return .atom .none v
  if let .ok i := j.getObjVal? "i" then
    let v ← nameFromJson i
    let pre ← (← (← j.getObjVal? "p").getArr?).mapM fun p => do
      if let .ok ns := p.getObjVal? "ns" then return Syntax.Preresolved.namespace (← nameFromJson ns)
      let fs ← (← (← p.getObjVal? "fields").getArr?).mapM (·.getStr?)
      return .decl (← nameFromJson (← p.getObjVal? "decl")) fs.toList
    return .ident .none v.toString.toRawSubstring v pre.toList
  let k ← nameFromJson (← j.getObjVal? "k")
  return .node .none k (← (← (← j.getObjVal? "c").getArr?).mapM stxFromJson)

/-! ## Classifying commands -/

def declKinds : List Name :=
  [`Lean.Parser.Command.theorem, `Lean.Parser.Command.definition,
   `Lean.Parser.Command.abbrev, `Lean.Parser.Command.instance]

/-- Syntax that takes a declaration out of the benchmarks. -/
def excludedKinds : List Name :=
  [`Lean.Parser.Term.match,
   `Lean.Parser.Term.matchAlts, `Lean.Parser.Term.do, `Lean.Parser.Term.letrec,
   `Lean.Parser.Term.whereDecls, `Lean.Parser.Termination.terminationBy,
   `Lean.Parser.Termination.decreasingBy, `Lean.Parser.Term.nomatch, `Lean.Parser.Term.nofun,
   `Lean.Parser.Command.declValEqns, `Lean.Parser.Command.whereStructInst]

partial def hasKind (ks : List Name) : Syntax → Bool
  | .node _ k args => ks.contains k || args.any (hasKind ks)
  | _ => false

partial def hasAtom (a : String) : Syntax → Bool
  | .atom _ v => v == a
  | .node _ _ args => args.any (hasAtom a)
  | _ => false

def candidateDecl? (stx : Syntax) : Option Name :=
  if stx.getKind == `Lean.Parser.Command.declaration && declKinds.contains stx[1].getKind
    && !hasKind excludedKinds stx then some stx[1].getKind else none

/-- The syntax kinds inside the declaration's `by` blocks, which name the tactics it uses; empty
for a term-mode declaration. -/
def tacticKinds (stx : Syntax) : Array Name :=
  (go false stx {}).toArray.qsort Name.lt
where
  go (inTactic : Bool) : Syntax → NameSet → NameSet
    | .node _ k args, acc =>
      let isBy := k == `Lean.Parser.Term.byTactic || k == `Lean.Parser.Term.byTactic'
      let acc := if inTactic && k != nullKind then acc.insert k else acc
      args.foldl (fun acc a => go (inTactic || isBy) a acc) acc
    | _, acc => acc

/-- The number of scopes a `namespace`, `section` or `end` with identifier `A.B.C` opens or closes:
one per component, as Lean pushes and pops them. -/
def scopeComponents (stx : Syntax) : List Name :=
  match stx.find? (·.isIdent) with
  | some id => id.getId.eraseMacroScopes.components
  | none => [.anonymous]

partial def setIdent (id : Name) (new : Syntax) : Syntax → Syntax
  | s@(.ident ..) => if s.getId == id then new else s
  | .node info k args => .node info k (args.map (setIdent id new))
  | s => s

/-- One preamble frame per scope a `namespace` or `section` command opens, each headed by the same
command for that one component, so that `end` of the inner components leaves the outer ones open. -/
def scopeFrames (stx : Syntax) : List (Array Syntax) :=
  match stx.find? (·.isIdent) with
  | none => [#[stx]]
  | some id => id.getId.eraseMacroScopes.components.map fun c =>
    #[setIdent id.getId (mkIdent c) stx]

def opensScope (stx : Syntax) : Bool :=
  [`Lean.Parser.Command.namespace, `Lean.Parser.Command.section,
   `Lean.Parser.Command.noncomputableSection].contains stx.getKind

/-- Commands whose effect on the scope a declaration's preamble must reproduce. -/
def scopeCommand (stx : Syntax) : Bool :=
  [`Lean.Parser.Command.open, `Lean.Parser.Command.variable, `Lean.Parser.Command.universe,
   `Lean.Parser.Command.set_option, `Lean.Parser.Command.include, `Lean.Parser.Command.omit].contains stx.getKind
  || (stx.getKind == `Lean.Parser.Command.attribute
      && (hasAtom "local" stx || hasKind [`Lean.Parser.Command.eraseAttr] stx))

def errorCount (msgs : MessageLog) : Nat :=
  msgs.toList.filter (·.severity == .error) |>.length

def localConstants (env : Environment) : NameSet :=
  env.constants.map₂.foldl (init := {}) fun s n _ => s.insert n

/-! ## Extraction -/

structure ExtractState where
  /-- Preamble frames: each `namespace` or `section` opens one, `end` closes it. -/
  frames : List (Array Syntax) := [#[]]
  out : Array Json := #[]

def preamble (frames : List (Array Syntax)) : Array Json :=
  frames.reverse.foldl (init := #[]) fun acc f => acc ++ f.map stxToJson

/-- Expand macros as `expandMacros` does, and inside `by` blocks expand only term-category macros:
tactic syntax stays as written, since `evalTactic` tries a tactic's macro alternatives in turn. -/
partial def expandX (termKinds : NameSet) (inTactic : Bool) (stx : Syntax) : MacroM Syntax :=
  withRef stx do
    match stx with
    | .node info k args =>
      let isBy := k == `Lean.Parser.Term.byTactic || k == `Lean.Parser.Term.byTactic'
      if !isBy && (!inTactic || termKinds.contains k) then
        if let some s ← expandMacro? stx then
          return ← expandX termKinds inTactic s
      let args ← Macro.withIncRecDepth stx <| args.mapM (expandX termKinds (inTactic || isBy))
      return .node info k args
    | _ => return stx

def expand (stx : Syntax) : CommandElabM Syntax := do
  let cats := (Parser.parserExtension.getState (← getEnv)).categories
  let termKinds : NameSet := match cats.find? `term with
    | some c => c.kinds.foldl (fun s k _ => s.insert k) {}
    | none => {}
  liftMacroM (expandX termKinds false stx)

/-- The constant a declaration command added: a new non-internal constant whose name ends in the
declaration's identifier, or the only new instance of an anonymous `instance`. -/
def mainConstant? (decl : Syntax) (new : List Name) : CommandElabM (Option Name) := do
  let user := new.filter fun n => !(privateToUserName n).isInternal
  let declId := if decl.getKind == `Lean.Parser.Command.instance then decl[3][0] else decl[1]
  if declId.isMissing then
    let insts ← user.filterM fun n => return Meta.isInstanceCore (← getEnv) n
    return if let [n] := insts then some n else none
  let id := declId[0].getId.eraseMacroScopes
  return match user.filter fun n => id.isSuffixOf (privateToUserName n) with
    | [n] => some n
    | _ => none

partial def extractLoop (module : Name) (file : System.FilePath) (inputCtx : Parser.InputContext)
    (ps : Parser.ModuleParserState) (cs : Command.State) (st : ExtractState) : IO ExtractState := do
  let scope := cs.scopes.head!
  let pmctx := { env := cs.env, options := scope.opts, currNamespace := scope.currNamespace,
                 openDecls := scope.openDecls }
  let (cmd, ps, msgs) := Parser.parseCommand inputCtx pmctx ps cs.messages
  let cs := { cs with messages := msgs }
  if Parser.isTerminalCommand cmd then return st
  let ctx : Command.Context := { fileName := file.toString, fileMap := inputCtx.fileMap,
                                 snap? := none, cancelTk? := none }
  -- A declaration under `open … in` or `set_option … in` carries the prefix in its preamble.
  let (extra, decl) :=
    if cmd.getKind == `Lean.Parser.Command.in then (#[cmd[0]], cmd[2]) else (#[], cmd)
  let before := localConstants cs.env
  let errs := errorCount cs.messages
  let act : CommandElabM (Option Json × List (Array Syntax)) := do
    let pre ← try extra.mapM expand catch _ => pure #[]
    -- Term macros only: the declaration command's own macro (moving `def A.b` into
    -- `namespace A`) is the elaborator's job.
    let candidate ← if candidateDecl? decl |>.isSome then
        try some <$> (decl.setArg 1 <$> expand decl[1]) catch _ => pure none
      else pure none
    elabCommandTopLevel cmd
    let mut frames := st.frames
    if opensScope cmd then frames := (scopeFrames cmd).foldl (fun fs f => f :: fs) frames
    else if cmd.getKind == `Lean.Parser.Command.end then
      frames := frames.drop (scopeComponents cmd).length
    else if scopeCommand cmd then
      frames := (frames.head!.push (← expand cmd)) :: frames.tail
    let new := (localConstants (← getEnv)).toList.filter (!before.contains ·)
    let ok := errorCount (← get).messages == errs
    -- A `local instance` declaration becomes an `attribute [local instance]` for later
    -- declarations; anonymous or private ones cannot be written as an identifier.
    if ok && decl.getKind == `Lean.Parser.Command.declaration
        && decl[1].getKind == `Lean.Parser.Command.instance && hasAtom "local" decl[1][0] then
      if let some n ← mainConstant? decl[1] new then
        if !isPrivateName n then
          frames := (frames.head!.push (← `(attribute [local instance] $(mkIdent n)))) :: frames.tail
    let some d := candidate | return (none, frames)
    let some name ← mainConstant? decl[1] new | return (none, frames)
    if !ok then return (none, frames)
    return (some <| Json.mkObj [
      ("module", toJson module.toString), ("name", nameToJson name),
      ("kind", toJson (candidateDecl? decl).get!.getString!),
      ("tactics", Json.arr (tacticKinds d |>.map nameToJson)),
      ("preamble", Json.arr (preamble frames ++ pre.map stxToJson)),
      ("decl", stxToJson d)], frames)
  match ← (act ctx |>.run cs).toBaseIO with
  | .error e => throw <| IO.userError s!"{file}: {← e.toMessageData.toString}"
  | .ok ((json?, frames), cs) =>
    extractLoop module file inputCtx ps cs
      { st with frames, out := match json? with | some j => st.out.push j | none => st.out }

def extract (projectOpts : Options) (module : Name) (file : System.FilePath) (out : System.FilePath) :
    IO Unit := do
  let input ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext input file.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let opts := projectOpts.setBool `Elab.async false
  let (env, messages) ← processHeader header opts messages inputCtx (mainModule := module)
  if errorCount messages > 0 then
    throw <| IO.userError s!"{file}: header failed"
  let st ← extractLoop module file inputCtx parserState (Command.mkState env messages opts) {}
  IO.FS.writeFile out (String.intercalate "\n" (st.out.map (·.compress)).toList ++
    (if st.out.isEmpty then "" else "\n"))

/-! ## Survey -/

/-- The features a declaration is surveyed for, by the syntax kinds that write them. -/
def surveyFeatures : List (String × List Name) :=
  [("match", [`Lean.Parser.Term.match, `Lean.Parser.Term.matchAlts, `Lean.Parser.Term.nomatch,
     `Lean.Parser.Term.nofun, `Lean.Parser.Command.declValEqns]),
   ("do", [`Lean.Parser.Term.do]),
   ("let rec", [`Lean.Parser.Term.letrec]),
   ("where", [`Lean.Parser.Term.whereDecls, `Lean.Parser.Command.whereStructInst]),
   ("termination hint", [`Lean.Parser.Termination.terminationBy, `Lean.Parser.Termination.decreasingBy])]

/-- How the constants a command added recurse: structurally, by well-founded recursion, as a partial
fixpoint, or as a `partial` definition (`_unsafe_rec`). -/
def recursionKinds (env : Environment) (new : List Name) : Array String := Id.run do
  let mut out := #[]
  for n in new do
    let k? := if (Elab.Structural.eqnInfoExt.find? env n).isSome then some "structural"
      else if (Elab.WF.eqnInfoExt.find? env n).isSome then some "wf"
      else if (Elab.PartialFixpoint.eqnInfoExt.find? env n).isSome then some "partial fixpoint"
      else if n matches .str _ "_unsafe_rec" then some "partial"
      else none
    if let some k := k? then
      unless out.contains k do out := out.push k
  return out

partial def surveyLoop (module : Name) (file : System.FilePath) (inputCtx : Parser.InputContext)
    (ps : Parser.ModuleParserState) (cs : Command.State) (out : Array Json) : IO (Array Json) := do
  let scope := cs.scopes.head!
  let pmctx := { env := cs.env, options := scope.opts, currNamespace := scope.currNamespace,
                 openDecls := scope.openDecls }
  let (cmd, ps, msgs) := Parser.parseCommand inputCtx pmctx ps cs.messages
  let cs := { cs with messages := msgs }
  if Parser.isTerminalCommand cmd then return out
  let ctx : Command.Context := { fileName := file.toString, fileMap := inputCtx.fileMap,
                                 snap? := none, cancelTk? := none }
  let decl := if cmd.getKind == `Lean.Parser.Command.in then cmd[2] else cmd
  let before := localConstants cs.env
  let errs := errorCount cs.messages
  let act : CommandElabM (Option Json) := do
    let i₀ ← Leap.instructions
    elabCommandTopLevel cmd
    let i₁ ← Leap.instructions
    let isMutual := decl.getKind == `Lean.Parser.Command.mutual
    unless isMutual || (decl.getKind == `Lean.Parser.Command.declaration && declKinds.contains decl[1].getKind) do
      return none
    let env ← getEnv
    let new := (localConstants env).toList.filter (!before.contains ·)
    let features := surveyFeatures.filterMap fun (f, ks) => if hasKind ks decl then some f else none
    let features := if isMutual then "mutual" :: features else features
    let matchers := new.filter fun n => match n with | .str _ s => s.startsWith "match_" | _ => false
    return some <| Json.mkObj [
      ("module", toJson module.toString),
      ("kind", toJson (if isMutual then "mutual" else decl[1].getKind.getString!)),
      ("name", match ← mainConstant? decl[1] new with | some n => nameToJson n | none => Json.null),
      ("features", toJson features), ("recursion", toJson (recursionKinds env new)),
      ("matchers", toJson matchers.length), ("tactic", toJson (hasKind [`Lean.Parser.Term.byTactic] decl)),
      ("candidate", toJson (candidateDecl? decl).isSome),
      ("ok", toJson (errorCount (← get).messages == errs)), ("instructions", toJson (i₁ - i₀))]
  match ← (act ctx |>.run cs).toBaseIO with
  | .error e => throw <| IO.userError s!"{file}: {← e.toMessageData.toString}"
  | .ok (json?, cs) =>
    surveyLoop module file inputCtx ps cs (match json? with | some j => out.push j | none => out)

/-- `survey`: elaborates FILE command by command as a build does (kernel checking skipped, `Elab.async` off)
and writes a JSON line per declaration command, `mutual` blocks included: the features it is written with
(`surveyFeatures`), how its constants recurse, the matchers it made, whether `extract` takes it, and the user
instructions of its elaboration. -/
def survey (projectOpts : Options) (module : Name) (file : System.FilePath) (out : System.FilePath) : IO Unit := do
  let input ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext input file.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let opts := projectOpts.setBool `Elab.async false |>.setBool `debug.skipKernelTC true
  let (env, messages) ← processHeader header opts messages inputCtx (mainModule := module)
  if errorCount messages > 0 then
    throw <| IO.userError s!"{file}: header failed"
  let js ← surveyLoop module file inputCtx parserState (Command.mkState env messages opts) #[]
  IO.FS.writeFile out (String.intercalate "\n" (js.map (·.compress)).toList ++ (if js.isEmpty then "" else "\n"))

/-! ## Replay -/

/-- The declaration renamed with `suffix`, without attributes, and, for definitions,
`noncomputable`. -/
def forReplay (stx : Syntax) (suffix : String) : Syntax := Id.run do
  let mods := stx[0]
  let decl := stx[1]
  let kind := decl.getKind
  let mods := mods.setArg 1 mkNullNode
  let mods := if kind == `Lean.Parser.Command.theorem then mods else
    mods.setArg 4 (mkNullNode #[mkNode `Lean.Parser.Command.noncomputable #[mkAtom "noncomputable"]])
  let rename (declId : Syntax) : Syntax :=
    declId.setArg 0 (mkIdent (declId[0].getId.eraseMacroScopes.appendAfter suffix))
  let decl :=
    if kind == `Lean.Parser.Command.instance then
      if decl[3][0].isMissing then
        decl.setArg 3 (mkNullNode #[mkNode `Lean.Parser.Command.declId
          #[mkIdent (Name.mkSimple s!"inst{suffix}"), mkNullNode]])
      else decl.setArg 3 (mkNullNode #[rename decl[3][0]])
    else decl.setArg 1 (rename decl[1])
  return (stx.setArg 0 mods).setArg 1 decl

/-- Whether `c` is an auxiliary declaration made while elaborating `n`: `n` (or its private form) followed by
components of which the first starts with `_` (`mkAuxLemma`'s `n._proof_i` among them) or is a matcher's
`match_i`. -/
def isAuxOf (n c : Name) : Bool :=
  let c := (privateToUserName? c).getD c
  n.isPrefixOf c && c != n && go c
where
  go : Name → Bool
    | .str p s => if p == n then s.startsWith "_" || s.startsWith "match_" else go p
    | .num p _ => p != n && go p
    | .anonymous => false

/-- The auxiliary declarations of `n` its value reaches, through each other, dependencies first. -/
partial def auxOf (env : Environment) (n : Name) (v : Expr) : Array ConstantInfo :=
  (go v ({}, #[])).2
where
  go (e : Expr) (s : NameSet × Array ConstantInfo) : NameSet × Array ConstantInfo :=
    e.getUsedConstants.foldl (init := s) fun (seen, out) c =>
      if seen.contains c || !isAuxOf n c then (seen, out) else
      match env.find? c with
      | some ci =>
        let (seen, out) := match ci.value? (allowOpaque := true) with
          | some v => go v (seen.insert c, out)
          | none => (seen.insert c, out)
        (seen, out.push ci)
      | none => (seen, out)

/-- The kernel's verdict on `ci` and the auxiliary declarations its elaboration made, each checked again under a
fresh name (the replay adds them unchecked): `none` if it accepts them, else its error. -/
def kernelCheck (env : Environment) (ci : ConstantInfo) : IO (Option String) := do
  let fresh := `leap_kcheck
  let decl (i : Nat) : ConstantInfo → Option Declaration
    | .thmInfo v => some (.thmDecl { v with name := fresh.num i })
    | .defnInfo v => some (.defnDecl { v with name := fresh.num i })
    | .opaqueInfo v => some (.opaqueDecl { v with name := fresh.num i })
    | _ => none
  let aux := match ci.value? (allowOpaque := true) with
    | some v => auxOf env ci.name v
    | none => #[]
  for (a, i) in (aux.push ci).zipIdx do
    let some d := decl i a | continue
    if let .error e := env.addDeclCore 0 defaultMaxRecDepth.toUSize d none then
      return some (← (e.toMessageData {}).toString)
  return none

def replayOne (env : Environment) (opts : Options) (line : Json) : IO Json := do
  let ofJ {α} (r : Except String α) : IO α := IO.ofExcept (r.mapError IO.userError)
  let name ← ofJ <| nameFromJson (← ofJ <| line.getObjVal? "name")
  let module := (← ofJ <| line.getObjValAs? String "module").toName
  let preamble ← ofJ <| (← ofJ <| (← ofJ <| line.getObjVal? "preamble").getArr?).mapM stxFromJson
  let decl ← ofJ <| stxFromJson (← ofJ <| line.getObjVal? "decl")
  let suffix := "_leapReplay"
  let env := env.setMainModule module
  let ctx : Command.Context := { fileName := "<replay>", fileMap := default, snap? := none, cancelTk? := none }
  let act : CommandElabM Json := do
    for cmd in preamble do
      try elabCommand cmd catch _ => pure ()
    let before := localConstants (← getEnv)
    let errs := errorCount (← get).messages
    let i₀ ← Leap.instructions
    elabCommand (forReplay decl suffix)
    let i₁ ← Leap.instructions
    let result (ok : Bool) (reason : String) (kernel : Json := Json.null) : Json := Json.mkObj
      [("name", nameToJson name), ("ok", ok), ("reason", reason), ("instructions", i₁ - i₀), ("kernelError", kernel)]
    if errorCount (← get).messages != errs then return result false "error"
    let new := (localConstants (← getEnv)).toList.filter fun n =>
      !before.contains n && (privateToUserName n).toString.endsWith suffix
    let [r] := new | return result false "no replayed constant"
    let some orig := (← getEnv).find? name | return result false "original not found"
    let some rep := (← getEnv).find? r | return result false "replayed constant not found"
    if orig.levelParams != rep.levelParams then return result false "universe parameters differ"
    let same ← liftTermElabM do
      let typeEq ← Meta.isDefEq orig.type rep.type
      match orig.value?, rep.value?, orig matches .thmInfo _ with
      | some v, some w, false => return typeEq && (← Meta.isDefEq v w)
      | _, _, _ => return typeEq
    -- The kernel check of the replayed declaration, untimed (`debug.skipKernelTC` skips it while elaborating).
    let kernel ← kernelCheck (← getEnv) rep
    return result same (if same then "" else "not definitionally equal") (toJson kernel)
  match ← (act ctx |>.run (Command.mkState env {} opts)).toBaseIO with
  | .ok (j, _) => return j
  | .error e => return Json.mkObj [("name", nameToJson name), ("ok", false),
      ("reason", s!"exception: {← e.toMessageData.toString}"), ("instructions", (0 : Nat))]

def replay (projectOpts : Options) (corpus out : System.FilePath) (imports : Array Import)
    (level := OLeanLevel.private) : IO Unit := do
  let opts := projectOpts.setBool `Elab.async false |>.setBool `debug.skipKernelTC true
  let env ← importModules imports opts (loadExts := true) (level := level)
  let h ← IO.FS.Handle.mk out .write
  for line in (← IO.FS.lines corpus) do
    if line.isEmpty then continue
    let j ← IO.ofExcept (Json.parse line |>.mapError IO.userError)
    h.putStrLn (← replayOne env opts j).compress
    h.flush

/-! ## Elaboration metadata -/

def keyToString : Meta.DiscrTree.Key → String
  | .const n a => s!"const:{n}:{a}"
  | .fvar .. => "fvar"
  | .lit (.natVal v) => s!"lit:{v}"
  | .lit (.strVal v) => s!"lit:{v.quote}"
  | .star => "*"
  | .other => "other"
  | .arrow => "arrow"
  | .proj s i n => s!"proj:{s}:{i}:{n}"

def optName : Option Name → Json
  | some n => nameToJson n
  | none => Json.null

def scopeOf {α} : ScopedEnvExtension.Entry α → Json × α
  | .global a => (Json.null, a)
  | .scoped ns a => (nameToJson ns, a)

def reducibilityToString : ReducibilityStatus → String
  | .reducible => "reducible"
  | .semireducible => "semireducible"
  | .irreducible => "irreducible"
  | .implicitReducible => "implicitReducible"
  | .instanceReducible => "instanceReducible"

def binderInfoToString : BinderInfo → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

def sortedNames (ns : Array Name) : Array Name :=
  ns.qsort Name.lt

/-- Writes one JSON object per line, keys in the given order, the first naming the record kind,
and counts records per kind. -/
structure MetaOut where
  h : IO.FS.Handle
  counts : IO.Ref (Std.HashMap String Nat)

def MetaOut.emit (o : MetaOut) (fields : List (String × Json)) : IO Unit := do
  let kind := fields.head!.1
  let body := ",".intercalate (fields.map fun (k, v) => s!"{(Json.str k).compress}:{v.compress}")
  o.h.putStrLn s!"\{{body}}"
  o.counts.modify (·.alter kind (some <| ·.getD 0 + 1))

/-- The reducibility status `n`'s own module gives it (`getReducibilityStatusCore` without the overrides of
later modules, which `emitModuleEntries` writes where they are made). -/
def declaredReducibilityStatus (env : Environment) (n : Name) : ReducibilityStatus :=
  match env.getModuleIdxFor? n with
  | some i =>
    match (reducibilityCoreExt.getModuleEntries env i).binSearch (n, .semireducible) (fun a b => Name.quickLt a.1 b.1) with
    | some (_, status) => status
    | none => .semireducible
  | none => (reducibilityCoreExt.getState (asyncDecl := n) env).find? n |>.getD .semireducible

def emitConstant (o : MetaOut) (n : Name) : CoreM Unit := do
  let env ← getEnv
  let j := nameToJson n
  let status := declaredReducibilityStatus env n
  if status != .semireducible then
    o.emit [("reducibility", j), ("status", reducibilityToString status), ("scope", Json.null)]
  if let some info := getStructureInfo? env n then
    let fields := info.fieldNames.filterMap fun f => getFieldInfo? env n f |>.map fun fi =>
      Json.mkObj [("name", nameToJson f), ("projFn", nameToJson fi.projFn),
        ("subobject", optName fi.subobject?), ("binderInfo", binderInfoToString fi.binderInfo),
        ("default", optName (getDefaultFnForField? env n f)),
        ("inheritedDefault", optName ((getEffectiveDefaultFnForField? env n f).filter
          (some · != getDefaultFnForField? env n f))),
        ("autoParam", optName (getAutoParamFnForField? env n f))]
    let parents := info.parentInfo.map fun p => Json.mkObj [("structName", nameToJson p.structName),
      ("subobject", p.subobject), ("projFn", nameToJson p.projFn)]
    let order ← getStructureResolutionOrder n
    o.emit [("structure", j), ("fieldNames", Json.arr (info.fieldNames.map nameToJson)),
      ("fields", Json.arr fields), ("parents", Json.arr parents),
      ("resolutionOrder", Json.arr (order.map nameToJson))]
  if let some p := env.getProjectionFnInfo? n then
    o.emit [("projection", j), ("ctor", nameToJson p.ctorName), ("nparams", p.numParams),
      ("i", p.i), ("fromClass", p.fromClass)]
  if let some m := Meta.getMatcherInfoCore? env n then
    let overlaps := (m.overlaps.map.toArray.qsort (·.1 < ·.1)).map fun (i, s) =>
      Json.arr #[i, Json.arr (s.toArray.map toJson)]
    o.emit [("matcher", j), ("numParams", m.numParams), ("numDiscrs", m.numDiscrs),
      ("altNumParams", toJson m.altNumParams),
      ("altInfos", Json.arr (m.altInfos.map fun a => Json.mkObj [("numFields", a.numFields),
        ("numOverlaps", a.numOverlaps), ("hasUnitThunk", a.hasUnitThunk)])),
      ("uElimPos", toJson m.uElimPos?),
      ("discrInfos", Json.arr (m.discrInfos.map fun d => Json.mkObj [("hName", optName d.hName?)])),
      ("overlaps", Json.arr overlaps)]
  if Elab.Term.elabAsElim.hasTag env n then o.emit [("elabAsElim", j)]
  if Elab.Term.elabWithoutExpectedTypeAttr.hasTag env n then o.emit [("elabWithoutExpectedType", j)]
  if Meta.coeDeclAttr.hasTag env n then o.emit [("coeDecl", j)]
  if isProtected env n then o.emit [("protected", j)]
  if defeqAttr.hasTag env n then o.emit [("defeq", j)]
  if isAuxRecursor env n then o.emit [("auxRecursor", j)]
  if hasMatchPatternAttribute env n then o.emit [("matchPattern", j)]
  if let some info := noConfusionExt.find? env n then
    o.emit <| ("noConfusion", j) :: match info with
      | .regular arity lhs rhs => [("arity", toJson arity), ("lhs", toJson lhs), ("rhs", toJson rhs)]
      | .perCtor arity fields => [("arity", toJson arity), ("fields", toJson fields)]
  if let some info := Elab.Structural.eqnInfoExt.find? env n then
    o.emit [("structuralRec", j), ("recArgPos", info.recArgPos)]
  if (Elab.WF.eqnInfoExt.find? env n).isSome then o.emit [("wfRec", j)]
  if (Elab.PartialFixpoint.eqnInfoExt.find? env n).isSome then o.emit [("partialFixpoint", j)]
  -- A theorem whose statement has `no_index` annotations, which the kernel export drops: the keys
  -- of the simp theorems `simp [n]` and `simp [← n]` make of it.
  if let some (.thmInfo t) := env.find? n then
    if (t.type.find? Meta.DiscrTree.hasNoindexAnnotation).isSome then
      for inv in [false, true] do
        let thms? ← try some <$> (Meta.mkSimpTheoremFromConst n (inv := inv)).run' catch _ => pure none
        if let some thms := thms? then
          o.emit [("noIndex", j), ("inv", toJson inv),
            ("keys", Json.arr (thms.map fun t => toJson (t.keys.map keyToString)))]

/-- A module's entries of Mathlib's `@[eqns]` overrides (`eqnsAttribute`, a name map extension
the exporter does not link): declarations with their equation theorems. -/
unsafe def eqnsEntriesUnsafe (env : Environment) (i : ModuleIdx) : Array (Name × Array Name) := Id.run do
  let mut out := #[]
  for (n, es) in env.header.moduleData[i]!.entries do
    if n == `eqnsAttribute then
      for e in es do
        out := out.push (unsafeCast e : Name × Array Name)
  return out

@[implemented_by eqnsEntriesUnsafe]
opaque eqnsEntries (env : Environment) (i : ModuleIdx) : Array (Name × Array Name)

/-- Entries that a module adds to extensions, in the order the module adds them. -/
def emitModuleEntries (o : MetaOut) (env : Environment) (i : ModuleIdx) : IO Unit := do
  for (decl, thms) in eqnsEntries env i do
    o.emit [("eqns", nameToJson decl), ("thms", Json.arr (thms.map nameToJson))]
  for e in Meta.instanceExtension.ext.getModuleEntries env i do
    let (scope, e) := scopeOf e
    let some n := e.globalName? | continue
    -- The class is the head of the instance's type after `forallMetaTelescopeReducing` and
    -- `whnfR`, which is the first discrimination tree key.
    let cls := match (e.keys[0]? : Option Meta.DiscrTree.Key) with | some (.const c _) => nameToJson c | _ => Json.null
    o.emit [("instance", nameToJson n), ("class", cls), ("priority", e.priority),
      ("synthOrder", toJson e.synthOrder), ("scope", scope),
      ("keys", toJson (e.keys.map keyToString))]
  for e in PersistentEnvExtension.getModuleEntries Meta.defaultInstanceExtension env i do
    o.emit [("defaultInstance", nameToJson e.instanceName), ("class", nameToJson e.className),
      ("priority", e.priority)]
  for e in PersistentEnvExtension.getModuleEntries classExtension env i do
    o.emit [("class", nameToJson e.name), ("outParams", toJson e.outParams),
      ("outLevelParams", toJson e.outLevelParams)]
  for e in reducibilityExtraExt.ext.getModuleEntries env i do
    let (scope, (n, status)) := scopeOf e
    o.emit [("reducibility", nameToJson n), ("status", reducibilityToString status), ("scope", scope)]
  for e in Meta.coeExt.ext.getModuleEntries env i do
    let (scope, (n, info)) := scopeOf e
    let type := match info.type with | .coe => "coe" | .coeFun => "coeFun" | .coeSort => "coeSort"
    o.emit [("coe", nameToJson n), ("type", type), ("numArgs", info.numArgs),
      ("coercee", info.coercee), ("scope", scope)]
  for e in Meta.unificationHintExtension.ext.getModuleEntries env i do
    let (scope, e) := scopeOf e
    o.emit [("unificationHint", nameToJson e.val), ("scope", scope),
      ("keys", toJson (e.keys.map keyToString))]
  for e in PersistentEnvExtension.getModuleEntries Elab.deprecatedArgExt env i do
    o.emit [("deprecatedArg", nameToJson e.declName), ("oldArg", nameToJson e.oldArg),
      ("newArg", optName e.newArg?)]
  for e in Meta.customEliminatorExt.ext.getModuleEntries env i do
    let (scope, e) := scopeOf e
    o.emit [("customEliminator", nameToJson e.elimName), ("induction", toJson e.induction),
      ("typeNames", Json.arr (e.typeNames.map nameToJson)), ("scope", scope)]
  for e in Meta.Ext.extExtension.ext.getModuleEntries env i do
    let (scope, e) := scopeOf e
    o.emit [("ext", nameToJson e.declName), ("priority", e.priority),
      ("keys", toJson (e.keys.map keyToString)), ("scope", scope)]
  for e in Meta.congrExtension.ext.getModuleEntries env i do
    let (scope, e) := scopeOf e
    o.emit [("congr", nameToJson e.theoremName), ("fun", nameToJson e.funName),
      ("hyps", toJson e.hypothesesPos), ("priority", e.priority), ("scope", scope)]
  for e in Meta.Rfl.reflExt.ext.getModuleEntries env i do
    let (scope, (decl, keys)) := scopeOf e
    o.emit [("refl", nameToJson decl), ("keys", toJson (keys.map keyToString)), ("scope", scope)]
  let keyed := Elab.Term.termElabAttribute.ext.ext.getModuleEntries env i |>.map (("termElab", ·))
    |>.append (Elab.macroAttribute.ext.ext.getModuleEntries env i |>.map (("macro", ·)))
  for (kind, e) in keyed do
    let (scope, e) := scopeOf e
    o.emit [(kind, nameToJson e.key), ("decl", nameToJson e.declName), ("scope", scope)]

/-- A module's entries of every simp set and simproc set, sets in name order. -/
def emitSimpEntries (o : MetaOut) (env : Environment) (i : ModuleIdx) : IO Unit := do
  let sets := (← Meta.simpExtensionMapRef.get).toArray.qsort (fun a b => Name.lt a.1 b.1)
  -- `norm_cast`'s three simp sets, which are not simp attributes.
  let normCast := #[(`Lean.Meta.NormCast.normCastExt.up, Meta.NormCast.normCastExt.up),
    (`Lean.Meta.NormCast.normCastExt.down, Meta.NormCast.normCastExt.down),
    (`Lean.Meta.NormCast.normCastExt.squash, Meta.NormCast.normCastExt.squash)]
  for (attr, ext) in sets ++ normCast do
    for e in ext.ext.getModuleEntries env i do
      let (scope, e) := scopeOf e
      match e with
      | .thm t =>
        let (n, inv) := match t.origin with
          | .decl n _ inv => (nameToJson n, inv)
          | _ => (Json.null, false)
        -- The proof is the declaration itself, or the auxiliary lemma its preprocessing produced
        -- (an equation from a non-equation, `←`, a conjunct).
        let proof := match t.proof with
          | .const p _ => nameToJson p
          | _ => Json.null
        o.emit [("simp", nameToJson attr), ("thm", n), ("proof", proof),
          ("levelParams", Json.arr (t.levelParams.map nameToJson)), ("inv", toJson inv),
          ("keys", toJson (t.keys.map keyToString)), ("priority", t.priority), ("post", toJson t.post),
          ("perm", toJson t.perm), ("rfl", toJson t.rfl), ("scope", scope)]
      | .toUnfold n => o.emit [("simp", nameToJson attr), ("unfold", nameToJson n), ("scope", scope)]
      | .toUnfoldThms n thms =>
        o.emit [("simp", nameToJson attr), ("unfoldThms", nameToJson n),
          ("thms", Json.arr (thms.map nameToJson)), ("scope", scope)]
  let procs := (← Meta.Simp.simprocExtensionMapRef.get).toArray.qsort (fun a b => Name.lt a.1 b.1)
  for (attr, ext) in procs do
    for e in ext.ext.getModuleEntries env i do
      let (scope, e) := scopeOf e
      o.emit [("simproc", nameToJson e.declName), ("set", nameToJson attr), ("post", toJson e.post),
        ("keys", toJson (e.keys.map keyToString)), ("scope", scope)]

/-- The simprocs built into Lean's default simp set. -/
def emitBuiltinSimprocs (o : MetaOut) : IO Unit := do
  let s ← Meta.Simp.builtinSimprocsRef.get
  for e in s.pre.values ++ s.post.values do
    o.emit [("simproc", nameToJson e.declName), ("set", nameToJson `simp), ("builtin", toJson true),
      ("post", toJson e.post), ("keys", toJson (e.keys.map keyToString)), ("scope", Json.null)]

/-- The name Lean's private `namespacesExt` registers its module entries under. -/
def namespacesExtName : Name := Name.mkStr (Name.mkStr (Name.mkNum `_private.Lean.Namespace 0) "Lean") "namespacesExt"

/-- The namespaces module `i` registers: its module entries of Lean's private `namespacesExt`, read by name. -/
unsafe def namespaceEntriesImpl (env : Environment) (i : Nat) : Array Name :=
  match env.header.moduleData[i]!.entries.find? (·.1 == namespacesExtName) with
  | some (_, es) => es.map unsafeCast
  | none => #[]

@[implemented_by namespaceEntriesImpl]
opaque namespaceEntries (env : Environment) (i : Nat) : Array Name

/--
Writes the elaboration data of `modules`' import closure to `dir`: `head.jsonl` (Lean's builtin simprocs),
`i.jsonl` for the `i`-th module in import order (whose names `modules.txt` lists) with its entries,
constants, aliases and namespaces; of the modules `only?` names if given. Read in that order, the files are the
data of the environment, and the data a module sees is that of the modules it imports.
-/
def exportMeta (dir : System.FilePath) (modules : List Name) (only? : Option (List Name)) : IO Unit := do
  let env ← importModules (modules.toArray.map ({ module := · })) {} (loadExts := true)
  -- A module records entries only for extensions it has entries of; Init.Prelude has namespaces.
  unless env.header.moduleData.any (·.entries.any (·.1 == namespacesExtName)) do
    throw <| IO.userError s!"no module has entries of {namespacesExtName}: the extension was renamed"
  IO.FS.createDirAll dir
  let names := env.header.moduleNames
  IO.FS.writeFile (dir / "modules.txt") (String.join (names.toList.map (s!"{·}\n")))
  let counts ← IO.mkRef {}
  let file (f : String) : IO MetaOut := return { h := ← IO.FS.Handle.mk (dir / f) .write, counts }
  let o ← file "head.jsonl"
  emitBuiltinSimprocs o
  o.h.flush
  let act : CoreM Unit := do
    for i in [0:names.size] do
      if only?.any (!·.contains names[i]!) then continue
      let o ← file s!"{i}.jsonl"
      emitModuleEntries o env i
      emitSimpEntries o env i
      for n in env.header.moduleData[i]!.constNames do
        emitConstant o n
      for (a, t) in aliasExtension.getModuleEntries env i do
        o.emit [("alias", nameToJson a), ("target", nameToJson t)]
      for n in namespaceEntries env i do
        unless n.isAnonymous do
          o.emit [("namespace", nameToJson n)]
      o.h.flush
  discard <| act.toIO { fileName := "<meta>", fileMap := default, options := {}, maxHeartbeats := 0 }
    { env }
  for (k, c) in (← counts.get).toArray.qsort (·.1 < ·.1) do
    IO.eprintln s!"{k}: {c}"

end TermElab

/-- The project's Lean options, given as leading `-Dname=value` arguments as to `lean`. -/
def parseOptions : List String → Options × List String
  | arg :: rest =>
    if arg.startsWith "-D" then
      let (opts, rest) := parseOptions rest
      match (arg.drop 2).toString.splitOn "=" with
      | [k, "true"] => (opts.setBool k.toName true, rest)
      | [k, "false"] => (opts.setBool k.toName false, rest)
      | [k, v] => match v.toNat? with
        | some n => (opts.set k.toName n, rest)
        | none => (opts.set k.toName v, rest)
      | _ => (opts, rest)
    else ({}, arg :: rest)
  | [] => ({}, [])

unsafe def main (args : List String) : IO UInt32 := do
  let (opts, args) := parseOptions args
  match args with
  | ["extract", module, file, out] => do
    enableInitializersExecution
    TermElab.extract opts module.toName file out
    return 0
  | ["survey", module, file, out] => do
    enableInitializersExecution
    TermElab.survey opts module.toName file out
    return 0
  | "replay" :: corpus :: out :: modules => do
    enableInitializersExecution
    TermElab.replay opts corpus out (modules.toArray.map ({ module := ·.toName }))
    return 0
  | ["replay-module", corpus, out, module] => do
    enableInitializersExecution
    -- What a build of `module` sees: its own declarations in full, its imports as its header gives them.
    TermElab.replay opts corpus out #[{ module := module.toName, importAll := true }] (level := .exported)
    return 0
  | "meta" :: out :: args => do
    enableInitializersExecution
    let (modules, only) := args.span (· != "--")
    TermElab.exportMeta out (modules.map String.toName) (only.tail?.map (·.map String.toName))
    return 0
  | _ => do
    IO.eprintln "usage: TermElab.lean [-Dname=value...] (extract MODULE FILE OUT | survey MODULE FILE OUT | replay CORPUS OUT MODULE... | replay-module CORPUS OUT MODULE | meta OUT_DIR MODULE... [-- MODULE...])"
    return 2
