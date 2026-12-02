import Layered.Builtins.Validate
import Layered.Check.AddTyped
import Layered.Check.ArenaShrink
import Layered.Check.CheckBlock
import Layered.Check.CheckBlockNested
import Layered.Check.CheckSoundness
import Layered.Check.Continuing
import Layered.Check.Ctors
import Layered.Check.Declarations
import Layered.Check.DropRecs
import Layered.Check.EntryPointsSoundness
import Layered.Check.EnvGrow
import Layered.Check.EnvOps
import Layered.Check.EnvTransaction
import Layered.Check.FamAxBridge
import Layered.Check.FreshEngine
import Layered.Check.FreshUniverse
import Layered.Check.GenerateInner
import Layered.Check.GenerateInnerOk
import Layered.Check.GenerateNested
import Layered.Check.InductiveBridge
import Layered.Check.InductiveClosed
import Layered.Check.InductiveEndToEnd
import Layered.Check.InductiveSoundness
import Layered.Check.InstallUninterpreted
import Layered.Check.InternName
import Layered.Check.MapJournal
import Layered.Check.MinorPremise
import Layered.Check.NameScoping
import Layered.Check.NativeFrame
import Layered.Check.NdjsonBuilders
import Layered.Check.NdjsonDeps
import Layered.Check.NdjsonFastLine
import Layered.Check.NdjsonFootprint
import Layered.Check.NdjsonInductive
import Layered.Check.NdjsonRecords
import Layered.Check.NdjsonTables
import Layered.Check.NestedRestore
import Layered.Check.ParamsWithin
import Layered.Check.ParseSoundness
import Layered.Check.Query
import Layered.Check.QueryRead
import Layered.Check.QueryReclose
import Layered.Check.QuoteMotive
import Layered.Check.QuoteSound
import Layered.Check.RecursorClosed
import Layered.Check.RecursorDeclarations
import Layered.Check.RecursorRule
import Layered.Check.Recursors
import Layered.Check.Replays
import Layered.Check.ReserveNames
import Layered.Check.Scoping
import Layered.Check.Stage1Bridge
import Layered.Check.Strengthen
import Layered.Check.Transaction
import Layered.Check.TypeFormers
import Layered.Nbe.CTermNames
import Layered.Nbe.NbeSoundness
import Layered.Nbe.Sound.DerivesSound
import Layered.Nbe.Sound.NatOpEquations
import Layered.Nbe.Sound.WorldAgreesWitness
import Layered.Terms.Import
/-!
# Layered Verification Root Target

Imports every soundness entrypoint and proof leaf under `Layered.*` so that `lake build Layered`
builds the entire layered kernel verification library in one target.
-/
