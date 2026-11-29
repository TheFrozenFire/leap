import Lean
import Kernel

open Lean

def m1PublicRoots : List Name :=
  [ `Kernel.parse.Input.new
  , `Kernel.parse.Input.str_name
  , `Kernel.parse.Input.num_name
  , `Kernel.parse.Input.level
  , `Kernel.parse.Input.node
  , `Kernel.declaration.Input.declare
  , `Kernel.parse.Input.flush
  , `Kernel.storage.Map.get
  ]

def m1CallbackRoots : List Name :=
  m1PublicRoots ++
  [ `Kernel.check.check_typed
  , `Kernel.parse.worker_entry
  , `Kernel.parse.worker_loop
  ]

def m1m3Roots : List Name :=
  m1CallbackRoots ++
  [ `Kernel.parse.transaction.Input.checkpoint
  , `Kernel.parse.transaction.Input.commit_checkpoint
  , `Kernel.parse.transaction.Input.rollback
  , `Kernel.parse.transaction.Input.owns_checkpoint
  , `Kernel.parse.query.Input.infer_under
  , `Kernel.parse.query.Input.whnf_under
  , `Kernel.parse.query.Input.is_def_eq_under
  ]

def walkEnv (env : Environment) (roots : List Name) :
    Std.HashMap Name (Option Name) := Id.run do
  let mut parent : Std.HashMap Name (Option Name) := {}
  let mut queue : Array Name := #[]
  for r in roots do
    if !env.contains r then
      dbg_trace s!"WARNING: missing root {r}"
    if env.contains r && !parent.contains r then
      parent := parent.insert r none
      queue := queue.push r
  let mut head : Nat := 0
  while h : head < queue.size do
    let u := queue[head]
    head := head + 1
    if let some ci := env.find? u then
      let mut deps : NameSet := {}
      deps := ci.type.foldConsts deps (fun c s => s.insert c)
      if let some val := ci.value? (allowOpaque := true) then
        deps := val.foldConsts deps (fun c s => s.insert c)
      match ci with
      | .inductInfo ii =>
        for ctor in ii.ctors do
          deps := deps.insert ctor
      | _ => pure ()
      for d in deps do
        if !parent.contains d then
          parent := parent.insert d (some u)
          queue := queue.push d
  return parent

def dumpClosure (env : Environment) (label : String) (roots : List Name) : IO Unit := do
  let parent := walkEnv env roots
  let mut axioms : Array (Name × Name × String) := #[]
  let mut modelDefs : Array (Name × Name × String) := #[]
  for (n, pOpt) in parent.toList do
    if let some ci := env.find? n then
      let modName :=
        match env.getModuleIdxFor? n with
        | some idx => env.allImportedModuleNames[idx.toNat]!
        | none => .anonymous
      let modStr := modName.toString
      let via := match pOpt with | some p => p.toString | none => "<ROOT>"
      match ci with
      | .axiomInfo _ =>
        if n != `propext && n != `Classical.choice && n != `Quot.sound then
          axioms := axioms.push (n, modName, via)
      | _ =>
        if modStr.startsWith "KernelModel." then
          modelDefs := modelDefs.push (n, modName, via)
  let axiomsSorted := axioms.qsort (fun a b => a.1.toString < b.1.toString)
  let modelDefsSorted := modelDefs.qsort (fun a b => a.1.toString < b.1.toString)
  IO.println s!"=== {label}: total_consts={parent.size}, non_logical_axioms={axiomsSorted.size}, kernelmodel_consts={modelDefsSorted.size} ==="
  IO.println "--- AXIOMS ---"
  for (n, m, via) in axiomsSorted do
    IO.println s!"AX\t{n}\t{m}\t{via}"
  IO.println "--- KERNELMODEL_CONSTS ---"
  for (n, m, via) in modelDefsSorted do
    IO.println s!"KM\t{n}\t{m}\t{via}"

#eval show MetaM Unit from do
  let env ← getEnv
  dumpClosure env "M1_PUBLIC" m1PublicRoots
  dumpClosure env "M1_CALLBACKS" m1CallbackRoots
  dumpClosure env "M1_M3_CALLBACKS" m1m3Roots
