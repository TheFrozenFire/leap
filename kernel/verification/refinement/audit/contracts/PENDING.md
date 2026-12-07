# Contract changes `expected.tsv` does not reflect

`expected.tsv` is regenerated only when `ReleaseAudit/Claims.lean` elaborates, which needs `EntryPointsSoundness` and `NdjsonEntry` to build. Until then the signed changes below are in the Lean sources but not in the manifest. The first green regeneration is checked against this list: each item must appear in the `expected.tsv` diff exactly as stated, and is removed from this file when it does.

## Delta K: the dead batch-flush side condition (a3393b94ba)

- The binder rows `M1EntryStep.flushBatch 009 hJobsKindOrName`, `M1FlushStep.batch 009 hJobsKindOrName` and `m4_nonempty_in_view_declare_flush_commit_chain 037 hJobsKindOrName` are removed.
- The later binder indices of those three declarations shift down by one (`hJobsWorld`, `hRust`, `admit` of both constructors move from 010–012 to 009–011).
- The constructor hashes of `M1EntryStep.flushBatch` and `M1FlushStep.batch` change, and so do the records of `m4_nonempty_in_view_declare_flush_commit_chain`.

## The fixed spellings are the pin's registry

- The definition row `Leap.EndStatement.fixedSpellings` changes hash: the list is the 25 names of `synthetic::SPELLINGS` at `f7b82d7bdb` (the 14 `Known` slots, the 7 reserved-signature and quotient prerequisites, the 4 binder gadgets), without the 95 native-group names the registry dropped with `a2dd63b07c`.
- The records of every declaration whose elaborated body reads `fixedSpellings` change with it; no binder row is added or removed.
