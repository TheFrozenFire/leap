module
import all Kernel.Types
import all Kernel.Funs
import Lean

open Lean Elab Command Aeneas Aeneas.Std

/-- External axioms classified as unused in the decoder and artifact host-refinement rows. -/
private def unusedExternals : List Name := [
  ``alloc.io.buffered.bufwriter.BufWriter,
  ``alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.fold,
  ``alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.fold,
  ``core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.fold,
  ``core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.fold,
  ``core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.fold,
  ``core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.fold,
  ``core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.fold,
  ``core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.fold,
  ``core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.fold,
  ``core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.fold,
  ``core.iter.traits.iterator.Iterator.fold.default,
  ``flat.writer.Writer,
  ``json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.fold,
  ``snapshot.BOOTSTRAP_SOURCE,
  ``snapshot.Backing,
  ``snapshot.Frozen,
  ``snapshot.KEPT_BASES,
  ``snapshot.Pools,
  ``snapshot.base,
  ``snapshot.create,
  ``snapshot.encode,
  ``snapshot.encode_decl_record,
  ``snapshot.freeze,
  ``snapshot.freeze_within,
  ``snapshot.from_export_image,
  ``snapshot.from_image,
  ``snapshot.hashes_from_base_table,
  ``snapshot.load_bootstrap_mapped,
  ``snapshot.load_bootstrap_mapped_root,
  ``snapshot.load_mapped,
  ``snapshot.narrow,
  ``snapshot.old_hint_key,
  ``snapshot.path,
  ``snapshot.prune_bases,
  ``snapshot.shared_base_image,
  ``snapshot.stream_hint_table,
  ``snapshot.thaw,
  ``snapshot.write,
  ``snapshot.write_bootstrap,
  ``snapshot.write_image,
  ``std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.fold,
  ``std.fs.File,
  ``std.path.PathBuf]

run_cmd do
  let env ← getEnv
  let mut unused : NameSet := {}
  for n in unusedExternals do
    unless (env.find? n).any (fun c => c.isAxiom) do
      throwError "expected a registered external axiom: {n}"
    unused := unused.insert n
  for (n, c) in env.constants.map₁ do
    let some idx := env.getModuleIdxFor? n | continue
    unless [`Kernel.Types, `Kernel.Funs].contains env.allImportedModuleNames[idx.toNat]! do continue
    let check (e : Expr) : CommandElabM Unit := do
      for dep in e.getUsedConstantsAsSet do
        if unused.contains dep then
          throwError "generated declaration {n} refers to external {dep} classified as unused"
    check c.type
    if let some body := c.value? (allowOpaque := true) then check body
    if let .recInfo r := c then
      for rule in r.rules do check rule.rhs
  logInfo m!"checked {unusedExternals.length} unused externals in Kernel.Types and Kernel.Funs"
