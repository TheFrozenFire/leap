/-
`lean --run ParseExport.lean OUT MODULE...`: the parser state leap's parser loads (../file-build.md). OUT gets
one JSON line with the builtin state (the tokens, categories and parsers Lean's own initialization registers,
which leap's parser implements natively and checks against), then one line per module of the import closure of
MODULE... with its direct imports (whether each is exported, `import all`, `meta`) and its parser-extension entries: tokens, node kinds, categories with their declaration and
leading-identifier behavior, and parsers by declaration name with category and priority, each global or scoped
to a namespace. The parsers themselves are the declarations' values, read from the environment export.
-/
import Lean
open Lean Parser

def nameJ (n : Name) : Json :=
  Json.arr (go n []).toArray
where
  go : Name → List Json → List Json
    | .anonymous, acc => acc
    | .str p s, acc => go p (Json.str s :: acc)
    | .num p k, acc => go p ((k : Json) :: acc)

def behaviorStr : LeadingIdentBehavior → String
  | .default => "default" | .symbol => "symbol" | .both => "both"

def oleanJ : ParserExtension.OLeanEntry → List (String × Json)
  | .token t => [("token", t)]
  | .kind k => [("kind", nameJ k)]
  | .category c d b => [("category", nameJ c), ("decl", nameJ d), ("behavior", behaviorStr b)]
  | .parser c d p => [("parser", nameJ d), ("cat", nameJ c), ("prio", p)]

def entryJ : ScopedEnvExtension.Entry ParserExtension.OLeanEntry → Json
  | .global e => Json.mkObj (oleanJ e)
  | .scoped ns e => Json.mkObj (oleanJ e ++ [("scoped", nameJ ns)])

/-- The leading flag and priority of the parser whose kinds include `k`, from a category's tables. -/
def prioOf (t : PrattParsingTables) (k : Name) : Option (Bool × Nat) := Id.run do
  let has (p : Parser) := (p.info.collectKinds {}).contains k
  for (_, ps) in t.leadingTable do
    for (p, prio) in ps do
      if has p then return some (true, prio)
  for (p, prio) in t.leadingParsers do
    if has p then return some (true, prio)
  for (_, ps) in t.trailingTable do
    for (p, prio) in ps do
      if has p then return some (false, prio)
  for (p, prio) in t.trailingParsers do
    if has p then return some (false, prio)
  return none

def builtinJ (env : Environment) : Json := Id.run do
  let s := parserExtension.getState env
  let mut cats : Array Json := #[]
  for (c, cat) in s.categories.toList do
    let ps := cat.kinds.toList.toArray.map fun (k, _) =>
      let (l, p) := (prioOf cat.tables k).getD (true, 0)
      Json.arr #[nameJ k, l, p]
    cats := cats.push <| Json.mkObj [("cat", nameJ c), ("decl", nameJ cat.declName), ("behavior", behaviorStr cat.behavior), ("parsers", Json.arr ps)]
  return Json.mkObj [("tokens", Json.arr (s.tokens.values.map Json.str)),
    ("kinds", Json.arr (s.kinds.toList.toArray.map (nameJ ·.1))), ("categories", Json.arr cats)]

def main (args : List String) : IO Unit := do
  let out :: mods := args | throw <| IO.userError "usage: ParseExport.lean OUT MODULE..."
  initSearchPath (← findSysroot)
  let h ← IO.FS.Handle.mk out .write
  h.putStrLn <| Json.compress <| Json.mkObj [("builtin", builtinJ (← mkEmptyEnvironment))]
  let env ← importModules (mods.toArray.map fun m => { module := m.toName : Import }) {} (trustLevel := 1024)
  for i in [0:env.header.moduleNames.size] do
    let es := parserExtension.ext.getModuleEntries env i
    let imports := env.header.moduleData[i]!.imports.map fun imp =>
      Json.mkObj [("module", nameJ imp.module), ("exported", imp.isExported), ("all", imp.importAll), ("meta", imp.isMeta)]
    h.putStrLn <| Json.compress <| Json.mkObj [("module", nameJ env.header.moduleNames[i]!), ("imports", Json.arr imports), ("entries", Json.arr (es.map entryJ))]
  h.flush
