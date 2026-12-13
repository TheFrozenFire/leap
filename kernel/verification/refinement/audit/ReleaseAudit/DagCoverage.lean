import Layered.Stateful.DagSim
import ReleaseAudit.Coverage

namespace ReleaseAudit
open Aeneas Aeneas.Std Leap.EndStatement Leap.Statement Layered.Stateful Layered.Host

private def dummyDigest : Model.Digest := Vector.replicate 32 0

private def dummyAbiModuleArg : AbiModuleArg :=
  { index := 0#u32, «name» := "", toolchain := dummyDigest, imports := [], partialAxioms := [] }

private def dummyThreads : NonZeroUsize := .mkUsize ⟨1#usize, by decide⟩

/-- One inhabitant of each M6-only call constructor. Only its ABI entry and `m6SourceCall`
target are used. -/
private def representativeCallsM6Only : List CallM6 :=
  [.newRoot dummyThreads,
   .nameNativeModule 0 0#u32 "",
   .enterRootView 0 0#u32 "" ([]) ([]),
   .beginModuleArtifact 0 dummyAbiModuleArg,
   .commitModuleArtifact 0 0 dummyAbiModuleArg .source,
   .rollbackModuleArtifact 0 0,
   .importModuleArtifact 0 dummyAbiModuleArg ([]) dummyDigest,
   .writeBootstrap 0 "" ([]) dummyDigest,
   .loadBootstrapMapped ([]) ([]) dummyDigest dummyThreads,
   .loadBootstrapMappedRoot ([]) ([]) dummyDigest dummyThreads,
   .freeze 0,
   .thaw 0 dummyThreads]

/-- One inhabitant of each session call constructor wrapped in `CallM6.session`. -/
private def representativeSessionCallsM6 : List CallM6 :=
  [.session (.newInput dummyThreads),
   .session (.strName 0 0#u32 ""),
   .session (.numName 0 0#u32 ⟨0⟩),
   .session (.level 0 .Zero),
   .session (.node 0 (.Bound 0#u32)),
   .session (.declare 0 (.Axiom ⟨0#u32, listToVec ([]) (Nat.zero_le _), 0#u32⟩ false)),
   .session (.flush 0),
   .session (.checkpoint 0),
   .session (.commitCp 0 (0, 0)),
   .session (.rollbackCp 0 (0, 0)),
   .session (.whnfUnder 0 ([]) 0#u32 0#usize),
   .session (.inferUnder 0 ([]) 0#u32 0#usize),
   .session (.defEqUnder 0 ([]) 0#u32 0#u32 0#usize),
   .session (.inspect 0 (.getDecl 0#u32)),
   .session (.inspect 0 (.nameKey 0#u32)),
   .session (.inspect 0 (.nameText 0#u32)),
   .session (.inspect 0 .nameCount),
   .session (.inspect 0 (.getLevel 0#u32)),
   .session (.inspect 0 (.getNode 0#u32)),
   .session (.inspect 0 .termCounts),
   .session (.inspect 0 (.visibleConstant 0#u32)),
   .session (.inspect 0 (.declared 0#u32)),
   .session (.inspect 0 (.repeated 0#u32)),
   .session (.inspect 0 .viewGeneration),
   .session (.viewOp 0 (.declarationName 0#u32)),
   .session (.viewOp 0 (.displayName 0#u32)),
   .session (.releaseMem 0),
   .session (.takeRelease 0)]

/-- Complete list of 40 representative `CallM6` values (28 session + 12 M6-only). -/
def allRepresentativeCallsM6 : List CallM6 :=
  representativeSessionCallsM6 ++ representativeCallsM6Only

/-- Every `AbiEntry` permitted by `InventoryModeledM6`: the session entries, the twelve M6
entries, and the stateless exempt entry `.snapshotPath`. -/
def modeledEntriesM6 : List AbiEntry :=
  .snapshotPath :: (modeledEntries ++ representativeCallsM6Only.map CallM6.entry)

private theorem callM6_entry_mem (c : CallM6) : c.entry ∈ modeledEntriesM6 := by
  cases c with
  | session s =>
    simp only [CallM6.entry, modeledEntriesM6, List.mem_cons, List.mem_append]
    right; left
    cases s with
    | inspect _ op => cases op <;> simp only [Call.entry] <;> decide
    | viewOp _ op => cases op <;> simp only [Call.entry] <;> decide
    | _ => simp only [Call.entry]; decide
  | _ =>
    simp only [CallM6.entry, modeledEntriesM6, List.mem_cons, List.mem_append]
    right; right
    decide

/-- Decidable check spanning both complete consumer inventories against `InventoryModeledM6`,
using actual `CallM6` constructors as witnesses plus the explicit `.snapshotPath` exemption.
Note: `InventoryModeledM6` (`DagSim.lean`) is an applicability check beside `kernel_sound_dag`. -/
theorem inventoryModeledM6_iff (b : BuildIdentity) :
    InventoryModeledM6 b ↔
      (b.elaborator.inventory ++ b.cli.inventory).all (modeledEntriesM6.contains ·) = true := by
  simp only [InventoryModeledM6, List.all_eq_true, List.mem_append, List.contains_iff_mem]
  constructor
  · intro h e he
    rcases h e he with rfl | ⟨c, rfl⟩
    · exact List.mem_cons_self ..
    · exact callM6_entry_mem c
  · intro h e he
    have hmem := h e he
    simp only [modeledEntriesM6, List.mem_cons, List.mem_append] at hmem
    rcases hmem with rfl | hmem | hmem
    · exact Or.inl rfl
    · right
      have hses : ∃ c : Call, c.entry = e := by
        have hiff := (inventoryModeled_iff
          { kernel := b.kernel
            elaborator := { b.elaborator with inventory := [e] }
            cli := { b.cli with inventory := [] } }).mpr (by
              simp [hmem])
        exact hiff e (Or.inl (List.mem_singleton_self e))
      obtain ⟨c, rfl⟩ := hses
      exact ⟨.session c, rfl⟩
    · right
      obtain ⟨c, _, hc⟩ := List.mem_map.mp hmem
      exact ⟨c, hc⟩

/-- Negative check: `Input::count` (`.count`) is explicitly rejected by `InventoryModeledM6`. -/
theorem modeledEntriesM6_rejects_count : modeledEntriesM6.contains .count = false := by
  decide

/-- Negative check: any build whose elaborator or CLI inventory contains `.count` fails
`InventoryModeledM6`. -/
theorem not_inventoryModeledM6_of_count (b : BuildIdentity)
    (hc : AbiEntry.count ∈ b.elaborator.inventory ∨ AbiEntry.count ∈ b.cli.inventory) :
    ¬ InventoryModeledM6 b := by
  intro h
  have hall := (inventoryModeledM6_iff b).mp h
  rw [List.all_eq_true] at hall
  have hmem : AbiEntry.count ∈ b.elaborator.inventory ++ b.cli.inventory :=
    List.mem_append.mpr hc
  have htrue := hall .count hmem
  rw [modeledEntriesM6_rejects_count] at htrue
  cases htrue

open Lean Elab Command Meta in
/-- Unfold `m6SourceCall` (and `sessionSourceCall` for `.session`) on a concrete `CallM6`
constructor `c` with a free argument variable `args`, then collect every constant in the
reduced arm that lives in `Kernel.Funs` or `Kernel.FunsExternal`. Fails closed unless
exactly one such extracted `Kernel.*` entry constant appears. -/
private partial def extractKernelDecl (e : Expr) : MetaM Name := do
  let env ← getEnv
  let e' ← Meta.whnfCore e
  let fn := e'.getAppFn
  if let .const n _ := fn then
    let mod := modNameOf env n
    if mod == `Kernel.Funs || mod == `Kernel.FunsExternal then
      return n
    if n == ``Layered.Host.m6SourceCall || n == ``Leap.Statement.sessionSourceCall then
      let unfolded ← unfoldDefinition e'
      return ← extractKernelDecl unfolded
    -- Also unfold helper wrappers whose name is a matcher or Body.lift without touching Kernel.*.
    if let some cinfo := env.find? n then
      if cinfo.isDefinition && mod != `Kernel.Funs && mod != `Kernel.FunsExternal then
        if n == ``Layered.Host.m6SourceCall || n == ``Leap.Statement.sessionSourceCall ||
           n.toString.endsWith "match_1" || n.toString.endsWith "match_2" then
          let unfolded ← unfoldDefinition e'
          return ← extractKernelDecl unfolded
  let mut found : Lean.NameSet := {}
  for c in e'.getUsedConstants do
    let mod := modNameOf env c
    if mod == `Kernel.Funs || mod == `Kernel.FunsExternal then
      found := found.insert c
  let list := found.toList
  match list with
  | [single] => return single
  | [] => throwError "no Kernel.Funs/FunsExternal declaration found in elaborated call {e'}"
  | many => throwError "ambiguous Kernel declarations {many} found in elaborated call {e'}"

open Lean Elab Command Meta in
private partial def collectExprList (e : Expr) : MetaM (List Expr) := do
  let e' ← whnf e
  if e'.isAppOfArity ``List.nil 1 then return []
  if e'.isAppOfArity ``List.cons 3 then
    return e'.appFn!.appArg! :: (← collectExprList e'.appArg!)
  throwError "expected concrete list of CallM6, got {e'}"

open Lean Elab Command Meta in
/-- Emit and verify the elaborated `(AbiEntry, KernelDecl, status)` table for all 42 `AbiEntry`
constructors directly from Lean (`CallM6.entry`, `m6SourceCall`, `sessionSourceCall`,
`snapshot.path`, and `Kernel.parse.Input.impl.count`). -/
elab "#audit_abi_mapping " path:str : command => do
  let rows ← liftTermElabM do
    let env ← getEnv
    let some (.inductInfo abiInfo) := env.find? ``Leap.EndStatement.AbiEntry
      | throwError "AbiEntry inductive not found"
    let listExpr ← unfoldDefinition (mkConst ``ReleaseAudit.allRepresentativeCallsM6)
    let calls ← collectExprList listExpr
    let mut rows : Array String := #[]
    let mut seenAbi : Lean.NameSet := {}
    for cExpr in calls do
      let entryVal ← whnf (mkApp (mkConst ``Layered.Stateful.CallM6.entry) cExpr)
      let .const abiCtor _ := entryVal.getAppFn
        | throwError "expected AbiEntry constructor, got {entryVal}"
      let argsTy := mkApp (mkConst ``Layered.Host.SimpleArgsM6) cExpr
      let kDecl ← withLocalDeclD `args argsTy fun argsFVar => do
        let callApp := mkApp2 (mkConst ``Layered.Host.m6SourceCall) cExpr argsFVar
        extractKernelDecl callApp
      let abiShort := abiCtor.eraseMacroScopes.getString!
      let kShort := (kDecl.replacePrefix `Kernel .anonymous).toString
      seenAbi := seenAbi.insert abiCtor
      rows := rows.push s!"{abiShort}\t{kShort}\tmodeled"
    -- Verify the two non-CallM6 AbiEntry constants exist in the extracted Kernel environment.
    for (abiCtor, kDecl, status) in
        #[(``Leap.EndStatement.AbiEntry.snapshotPath, ``snapshot.path, "exempt"),
          (``Leap.EndStatement.AbiEntry.count, ``Kernel.parse.Input.impl.count, "rejected")] do
      unless env.contains kDecl do
        throwError "extracted constant {kDecl} not found in environment"
      let abiShort := abiCtor.eraseMacroScopes.getString!
      let kShort := (kDecl.replacePrefix `Kernel .anonymous).toString
      seenAbi := seenAbi.insert abiCtor
      rows := rows.push s!"{abiShort}\t{kShort}\t{status}"
    -- Verify complete 1-to-1 coverage of every constructor of `AbiEntry`.
    for ctor in abiInfo.ctors do
      unless seenAbi.contains ctor do
        throwError "AbiEntry constructor {ctor} missing from emitted mapping"
    if rows.size != abiInfo.ctors.length then
      throwError "expected {abiInfo.ctors.length} mapping rows, got {rows.size}"
    return rows
  let text := "abi_entry\tkernel_decl\tstatus\n" ++
    String.intercalate "\n" (rows.qsort (· < ·)).toList ++ "\n"
  let expected : System.FilePath := path.getString
  let output := System.FilePath.mk ".lake/build/release-audit" / expected.fileName.get!
  IO.FS.createDirAll output.parent.get!
  IO.FS.writeFile output text
  unless (← IO.FS.readFile expected) == text do
    throwError "ABI mapping changed; compare {expected} and {output}"
  logInfo m!"Checked elaborated ABI mapping for {rows.size} AbiEntry constructors."

#audit_abi_mapping "audit/contracts/abi-m6-mapping.tsv"

open Lean Elab Command in
run_cmd do
  liftCoreM (checkTheoremAxioms `ReleaseAudit.inventoryModeledM6_iff)
  liftCoreM (checkTheoremAxioms `ReleaseAudit.modeledEntriesM6_rejects_count)
  liftCoreM (checkTheoremAxioms `ReleaseAudit.not_inventoryModeledM6_of_count)

end ReleaseAudit
