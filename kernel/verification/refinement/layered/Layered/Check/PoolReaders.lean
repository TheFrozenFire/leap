import Layered.Check.StorePool
import Layered.Check.PooledNameRows

/-! Transport of pooled stores between the readers eligible to select them. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem StorePoolEntryOK.reframe {a b : parse.Input} {rows s} (entry : StorePoolEntryOK a rows s)
    (terms : b.t = a.t) (env : b.env = a.env) (ctx : b.context = a.context)
    (gen : b.generations = a.generations) (jobs : b.jobs = a.jobs) :
    StorePoolEntryOK b rows s := by
  sorry

/-- A store returned by a successful job can be pooled on a drained input. Only the
captured reader can select it there, and every positive entry names an existing row. -/
theorem StorePoolEntryOK.of_finished_job {inp : parse.Input} {rows} {s : nbe.Store} {tag : synthetic.Context} {G : Ghost}
    (gen : s.generation = some tag.generation) (dead : tag.live = false)
    (bound : tag.generation.val ≤ inp.generations.val)
    (agrees : tag.generation = inp.context.generation → tag = inp.context)
    (jobs : inp.jobs.val = [])
    (holder : HolderOK inp.t inp.env s.verdict_known s.native)
    (known : KnownOK inp.env tag tag.known) (envOK : EnvOK inp.t inp.env tag rows)
    (values : StoreInv (staticWorld inp.t inp.env tag tag.known) G s inp.env)
    (empty : ∀ lid, G.locals s.context.val lid = none) : StorePoolEntryOK inp rows s := by
  sorry

/-- After a mask's forced context refresh no reader of a pooled store's generation is eligible, so the store stays
valid over the kept rows. -/
theorem StorePoolEntryOK.after_mask {i out : parse.Input} {rows rows' s} (entry : StorePoolEntryOK i rows s)
    (fresh : i.generations.val < out.context.generation.val) (jobs : out.jobs.val = []) (terms : out.t = i.t)
    (gens : i.generations.val ≤ out.generations.val) (keys : out.env.name_keys = i.env.name_keys)
    (names : out.env.names = i.env.names) (rowsKept : RowsKept i.env out.env)
    (newRows : EnvRows out.env rows') : StorePoolEntryOK out rows' s := by
  sorry

end Layered.Check
