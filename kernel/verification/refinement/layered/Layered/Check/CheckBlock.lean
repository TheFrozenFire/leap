import Layered.Check.RecordedStore
import Layered.Check.CheckBlockBasics
import Layered.Check.HolderTransport
import Layered.Check.ValidateAllDeps

/-!
# Checking an Inductive Block

Verdict recording supplies the input for the block's closedness and literal checks. Recursor name reservation preserves the recorded map. After generation, the inductive metadata rows replace the formers' rows.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The recursor records a block supplies. -/
def suppliedRecs : inductive.BlockRecords → List inductive.Rec
  | .Generated => []
  | .Export recs => recs.val

/-- The tail of `inductive::check_block` (`inductive.rs:593-602`): the metadata rows replace the
formers' and `validate_all` revisits the names `used`. Once the input satisfies the environment
invariant over some rows, the metadata rows keep it, and every name of `used` has a row that is safe
when its text is reserved. -/
theorem block_tail_ok (hbv : BuiltinsValidateFrame) {inX input5 out : parse.Input}
    {inds : alloc.vec.Vec inductive.Ind} {recursive reflexive : Bool} {nested : Usize} {res : U32}
    {ils : alloc.vec.Vec U32} {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hinst : inductive.install_inductive_metadata inX (alloc.vec.Vec.deref inds) recursive reflexive nested res
      (alloc.vec.Vec.deref ils) = Result.ok input5)
    (hval : inductive.validate_all input5 used = Result.ok (.Ok (), out)) :
    ∀ R : U32 → Option env.Decl, StoreOK inX.t.u.levels inX.t.scope → LevelArenaWF inX.t.u.levels →
      InstOK inX.t → EnvOK inX.t inX.env synthetic.Context.LIVE R →
      res.val < arenaLen inX.t.u.levels → (∀ i ∈ inds.val, DeclFacts inX.t inX.env i.d) →
      ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested res) (inds.val.zip ils.val) ds ∧
        out.package_verdicts = inX.package_verdicts ∧ out.env.names = inX.env.names ∧ out.env.name_map = inX.env.name_map ∧
        out.env.name_keys = inX.env.name_keys ∧ out.env.name_intern = inX.env.name_intern ∧
        (NameTablesOK inX.env → NameTablesOK out.env) ∧ StoreOK out.t.u.levels out.t.scope ∧
        LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
        TermArenasExtend inX.t.scope out.t.scope ∧ ArenaExtends inX.t.u.levels out.t.u.levels ∧
        EnvOK out.t out.env synthetic.Context.LIVE
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) ∧
        (DepClosed inX → DepClosed out ∧ out.recording_deps = inX.recording_deps ∧
          (inX.recording_deps = false → out.stream_memo = inX.stream_memo)) ∧
        ∀ n, SetMem used n →
          ∃ d, (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) n
            = some d ∧ (∀ text, arenaCell out.env.names n.val = some text → text ∈ reservedTexts →
              d.unsafe_ = false ∧ d.«partial» = false) ∧
              ∃ (t t' : term.Terms) (ctx : synthetic.Context), builtins.validate t out.env ctx d = Result.ok (.Ok (), t') := by
  sorry

#print axioms block_tail_ok

/-- `inductive::check_block` (`inductive.rs:559-602`), up to `generate_nested`, for generated or
supplied recursors. The closedness and literal checks use the input returned by verdict recording.
The block's types and supplied recursors are closed, its names distinct and
untaken, its metadata and constructor parameters uniform, and its recursor names fresh; the recursor
names are interned, keeping the environment invariant, the known constants, the store invariant and
the live receipts of the recorded map, and they are unreserved interned names. `generate_nested` runs on the input
with the recursor names. With generated recursors, the generated recursors' names join the names
`validate_all` revisits; with supplied ones, the block's flags match the computed ones and `verify_recs`
runs before the metadata rows. -/
theorem check_block_front (hRA : RecursorNamesAuthFrame)
    {rows : U32 → Option env.Decl} {input out : parse.Input} {inds : alloc.vec.Vec inductive.Ind}
    {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader} {kn : nbe.Known}
    {recursors : inductive.BlockRecords} (vf : VerifierFrame)
    (hokI : StoreOK input.t.u.levels input.t.scope) (hlwI : LevelArenaWF input.t.u.levels) (hinstI : InstOK input.t)
    (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new input.env synthetic.Context.LIVE = Result.ok kn)
    (cached : CachedContextOK input) (hclosed : DeclsClosed input.t input.env)
    (unpacked : input.env.name_map.flat = none) (route : SpellingRouteTotal input)
    (checks : HolderOK input.t input.env input.package_verdicts.1 input.package_verdicts.2)
    (base : HolderOK input.t input.env input.base_verdicts.1 input.base_verdicts.2)
    (hntI : NameTablesOK input.env) (hnp : header.np.val < 2 ^ 32)
    (h : inductive.check_block input inds ctors header recursors = Result.ok (.Ok (), out)) :
    ∃ (store : nbe.Store) (recorded after : parse.Input) (checked : nbe.Store),
      parse.Input.take_package_store input = Result.ok (store, recorded) ∧
      inductive.check_block_with_store recorded store inds ctors header recursors = Result.ok (.Ok (), after, checked) ∧
      out = { after with package_verdicts := (checked.verdict_known, checked.native) } ∧ recorded.env = input.env ∧
      termCell recorded.t.scope = termCell input.t.scope ∧
      arenaCell recorded.t.u.levels = arenaCell input.t.u.levels ∧
      StoreOK recorded.t.u.levels recorded.t.scope ∧ LevelArenaWF recorded.t.u.levels ∧ InstOK recorded.t ∧
      EnvOK recorded.t input.env input.context rows ∧ VerdictsOK recorded.t input.env input.context store.native ∧
      HolderOK recorded.t input.env store.verdict_known store.native ∧ CachedContextOK recorded ∧
      recorded.base_verdicts = input.base_verdicts ∧ recorded.views = input.views ∧
      inductive.check_block_closed recorded (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) recursors = Result.ok (.Ok ()) ∧
    ∃ (input3 : parse.Input) (recnames : alloc.vec.Vec U32) (out4 : parse.Input)
      (decls : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize) (res : U32)
      (ils : alloc.vec.Vec U32) (checks1 : nbe.Store) (i0 : inductive.Ind)
      (used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
      inds.val[0]? = some i0 ∧
      (∀ i ∈ inds.val, TermClosed input.t i.d.ty) ∧ (∀ c ∈ ctors.val, TermClosed input.t c.d.ty) ∧
      (∀ rc ∈ suppliedRecs recursors, TermClosed input.t rc.d.ty ∧
        ∀ np ni nm nmin rules k ind, rc.d.kind = .Recursor np ni nm nmin rules k ind →
          ∀ rule ∈ rules.val, TermClosed input.t rule.rhs) ∧
      (blockNames inds.val ctors.val (suppliedRecs recursors)).Nodup ∧
      (∀ n ∈ blockNames inds.val ctors.val (suppliedRecs recursors),
        env.Environment.taken input.env n = Result.ok false) ∧
      (∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = header.np ∧ i.d.params.val = header.ps.val ∧
        i.all.val = header.names.val) ∧
      (∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = header.ps.val ∧ c.params = header.np ∧
        ∀ raw, RawTermDenotes (termCell input.t.scope) c.d.ty raw →
          Uniform header.names.val header.levels.val header.np.val
            (inductive.literal_has_occ input.env (Array.to_slice term.NAT_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = Result.ok false)
            (inductive.literal_has_occ input.env (Array.to_slice term.STRING_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = Result.ok false) 0 raw) ∧
      recnames.val.length = header.names.val.length ∧
      (∀ rn ∈ recnames.val, env.Environment.taken input3.env rn = Result.ok false ∧ rn ∉ header.names.val ∧
        ∀ c ∈ ctors.val, c.d.name ≠ rn) ∧
      input3.t = recorded.t ∧ input3.package_verdicts = recorded.package_verdicts ∧ ArenaExtends input.env.names input3.env.names ∧
      EnvOK recorded.t input3.env synthetic.Context.LIVE rows ∧
      nbe.Known.new input3.env synthetic.Context.LIVE = Result.ok kn ∧
      inductive.generate_nested input3 store (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref recnames) recursors = Result.ok (.Ok (decls, recursive, reflexive, nested, res, ils), out4, checks1) ∧
      (∃ input1 : parse.Input, input1.t = recorded.t ∧ input1.env = input.env ∧ input1.package_verdicts = recorded.package_verdicts ∧
        inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3)) ∧
      NameTablesOK input3.env ∧ (∀ rn ∈ recnames.val, RecGood input3.env rn) ∧
      (∀ q, SetMem used q ↔ q ∈ blockNames inds.val ctors.val (suppliedRecs recursors)) ∧
      (recursors = .Generated →
        ∃ (used1 : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
          (input5 : parse.Input),
          (∀ q, SetMem used1 q ↔ SetMem used q ∨ q ∈ decls.val.map (·.name)) ∧
          inductive.install_inductive_metadata out4 (alloc.vec.Vec.deref inds) recursive reflexive nested res
            (alloc.vec.Vec.deref ils) = Result.ok input5 ∧
          inductive.validate_all input5 used1 = Result.ok (.Ok (), after)) ∧
      (∀ recs, recursors = .Export recs →
        (∀ i ∈ inds.val, i.recursive = recursive ∧ i.reflexive = reflexive) ∧
        ∃ input5 input6 : parse.Input,
          inductive.verify_recs out4 (alloc.vec.Vec.deref recs) (alloc.vec.Vec.deref decls)
            (alloc.vec.Vec.deref header.names) = Result.ok (.Ok (), input5) ∧
          inductive.install_inductive_metadata input5 (alloc.vec.Vec.deref inds) recursive reflexive nested res
            (alloc.vec.Vec.deref ils) = Result.ok input6 ∧
          inductive.validate_all input6 used = Result.ok (.Ok (), after)) ∧
      DepFields input3 input ∧
      ∃ (input1 : parse.Input) (s2 : Slice inductive.Ind) (s3 : Slice inductive.Ctor)
        (r : core.result.Result Unit (error_ast.Error error.Diagnostic)),
        inductive.check_block_literals recorded s2 s3 recursors = Result.ok (r, input1) ∧
        inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3) := by
  sorry

#print axioms check_block_front

/-- `check_block_front` for generated recursors, with the metadata rows and `validate_all` read off. -/
theorem check_block_front_generated (hRA : RecursorNamesAuthFrame)
    (hbv : BuiltinsValidateFrame)
    {rows : U32 → Option env.Decl} {input out : parse.Input} {inds : alloc.vec.Vec inductive.Ind}
    {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader} {kn : nbe.Known}
    (vf : VerifierFrame)
    (hokI : StoreOK input.t.u.levels input.t.scope) (hlwI : LevelArenaWF input.t.u.levels) (hinstI : InstOK input.t)
    (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new input.env synthetic.Context.LIVE = Result.ok kn)
    (cached : CachedContextOK input) (hclosed : DeclsClosed input.t input.env)
    (unpacked : input.env.name_map.flat = none) (route : SpellingRouteTotal input)
    (checks : HolderOK input.t input.env input.package_verdicts.1 input.package_verdicts.2)
    (base : HolderOK input.t input.env input.base_verdicts.1 input.base_verdicts.2)
    (hntI : NameTablesOK input.env) (hnp : header.np.val < 2 ^ 32)
    (h : inductive.check_block input inds ctors header .Generated = Result.ok (.Ok (), out)) :
    ∃ (store : nbe.Store) (recorded after : parse.Input) (checked : nbe.Store),
      parse.Input.take_package_store input = Result.ok (store, recorded) ∧
      inductive.check_block_with_store recorded store inds ctors header .Generated = Result.ok (.Ok (), after, checked) ∧
      out = { after with package_verdicts := (checked.verdict_known, checked.native) } ∧ recorded.env = input.env ∧
      termCell recorded.t.scope = termCell input.t.scope ∧
      arenaCell recorded.t.u.levels = arenaCell input.t.u.levels ∧
      StoreOK recorded.t.u.levels recorded.t.scope ∧ LevelArenaWF recorded.t.u.levels ∧ InstOK recorded.t ∧
      EnvOK recorded.t input.env input.context rows ∧ VerdictsOK recorded.t input.env input.context store.native ∧
      HolderOK recorded.t input.env store.verdict_known store.native ∧ CachedContextOK recorded ∧
      recorded.base_verdicts = input.base_verdicts ∧ recorded.views = input.views ∧
      inductive.check_block_closed recorded (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated = Result.ok (.Ok ()) ∧
    ∃ (input3 : parse.Input) (recnames : alloc.vec.Vec U32) (out4 : parse.Input)
      (decls : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize) (res : U32)
      (ils : alloc.vec.Vec U32) (checks1 : nbe.Store) (i0 : inductive.Ind),
      inds.val[0]? = some i0 ∧
      (∀ i ∈ inds.val, TermClosed input.t i.d.ty) ∧ (∀ c ∈ ctors.val, TermClosed input.t c.d.ty) ∧
      (blockNames inds.val ctors.val ([] : List _)).Nodup ∧
      (∀ n ∈ blockNames inds.val ctors.val ([] : List _), env.Environment.taken input.env n = Result.ok false) ∧
      (∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = header.np ∧ i.d.params.val = header.ps.val ∧
        i.all.val = header.names.val) ∧
      (∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = header.ps.val ∧ c.params = header.np ∧
        ∀ raw, RawTermDenotes (termCell input.t.scope) c.d.ty raw →
          Uniform header.names.val header.levels.val header.np.val
            (inductive.literal_has_occ input.env (Array.to_slice term.NAT_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = Result.ok false)
            (inductive.literal_has_occ input.env (Array.to_slice term.STRING_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = Result.ok false) 0 raw) ∧
      recnames.val.length = header.names.val.length ∧
      (∀ rn ∈ recnames.val, env.Environment.taken input3.env rn = Result.ok false ∧ rn ∉ header.names.val ∧
        ∀ c ∈ ctors.val, c.d.name ≠ rn) ∧
      input3.t = recorded.t ∧ input3.package_verdicts = recorded.package_verdicts ∧ ArenaExtends input.env.names input3.env.names ∧
      EnvOK recorded.t input3.env synthetic.Context.LIVE rows ∧
      nbe.Known.new input3.env synthetic.Context.LIVE = Result.ok kn ∧
      inductive.generate_nested input3 store (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref recnames) .Generated = Result.ok (.Ok (decls, recursive, reflexive, nested, res, ils), out4, checks1) ∧
      (∃ input1 : parse.Input, InputFrame recorded input1 ∧
        inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3)) ∧
      NameTablesOK input3.env ∧ (∀ rn ∈ recnames.val, RecGood input3.env rn) ∧ DepFields input3 input ∧
      (∃ (used1 : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
          (input5 : parse.Input),
        inductive.install_inductive_metadata out4 (alloc.vec.Vec.deref inds) recursive reflexive nested res
          (alloc.vec.Vec.deref ils) = Result.ok input5 ∧
        inductive.validate_all input5 used1 = Result.ok (.Ok (), after) ∧
        ∀ n, n ∈ blockNames inds.val ctors.val ([] : List _) ∨ n ∈ decls.val.map (·.name) → SetMem used1 n) ∧
      SpellingRouteTotal input3 ∧
      (∀ R : U32 → Option env.Decl, StoreOK out4.t.u.levels out4.t.scope → LevelArenaWF out4.t.u.levels →
        InstOK out4.t → EnvOK out4.t out4.env synthetic.Context.LIVE R →
        res.val < arenaLen out4.t.u.levels → (∀ i ∈ inds.val, DeclFacts out4.t out4.env i.d) →
        ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested res) (inds.val.zip ils.val) ds ∧
          after.package_verdicts = out4.package_verdicts ∧ after.env.names = out4.env.names ∧ after.env.name_map = out4.env.name_map ∧
          after.env.name_keys = out4.env.name_keys ∧ after.env.name_intern = out4.env.name_intern ∧
          (NameTablesOK out4.env → NameTablesOK after.env) ∧ StoreOK after.t.u.levels after.t.scope ∧ LevelArenaWF after.t.u.levels ∧ InstOK after.t ∧
          TermArenasExtend out4.t.scope after.t.scope ∧ ArenaExtends out4.t.u.levels after.t.u.levels ∧
          EnvOK after.t after.env synthetic.Context.LIVE
            (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) ∧
          (DepClosed out4 → DepClosed out ∧ after.recording_deps = out4.recording_deps ∧
            (out4.recording_deps = false → after.stream_memo = out4.stream_memo)) ∧
          ∀ n, n ∈ blockNames inds.val ctors.val ([] : List _) ∨ n ∈ decls.val.map (·.name) →
            ∃ d, (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) n
              = some d ∧ (∀ text, arenaCell after.env.names n.val = some text → text ∈ reservedTexts →
                d.unsafe_ = false ∧ d.«partial» = false) ∧
                ∃ (t t' : term.Terms) (ctx : synthetic.Context), builtins.validate t after.env ctx d = Result.ok (.Ok (), t')) := by
  sorry

#print axioms check_block_front_generated

/-- `inductive::check_block` (`inductive.rs:559-602`) on a block of generated recursors. The block's
types are closed, its names distinct and untaken, its metadata and constructor parameters uniform, and
its recursor names fresh; the recursor names are interned, keeping the environment invariant, the known
constants and the store invariant. When the nested pass finds no nested occurrence, the block is
`generate_inner`'s run on the input the pass leaves, which satisfies the invariants `generate_inner_ok`
reads; and once that run's output satisfies the environment invariant over some rows, the metadata rows
replacing the formers' keep it. The checking store at the input with the recursor names interned satisfies the
store invariant at its context. -/
theorem check_block_generated_ok (hRA : RecursorNamesAuthFrame)
    (hbv : BuiltinsValidateFrame)
    {rows : U32 → Option env.Decl} {input out : parse.Input} {inds : alloc.vec.Vec inductive.Ind}
    {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader} {kn : nbe.Known}
    (vf : VerifierFrame)
    (hokI : StoreOK input.t.u.levels input.t.scope) (hlwI : LevelArenaWF input.t.u.levels) (hinstI : InstOK input.t)
    (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new input.env synthetic.Context.LIVE = Result.ok kn)
    (cached : CachedContextOK input) (hclosed : DeclsClosed input.t input.env)
    (unpacked : input.env.name_map.flat = none) (idle : input.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash input.views.local = Result.ok 0#usize)
    (checks : HolderOK input.t input.env input.package_verdicts.1 input.package_verdicts.2)
    (base : HolderOK input.t input.env input.base_verdicts.1 input.base_verdicts.2)
    (hntI : NameTablesOK input.env) (hnp : header.np.val < 2 ^ 32)
    (h : inductive.check_block input inds ctors header .Generated = Result.ok (.Ok (), out)) :
    ∃ (store : nbe.Store) (recorded after : parse.Input) (checked : nbe.Store),
      parse.Input.take_package_store input = Result.ok (store, recorded) ∧
      inductive.check_block_with_store recorded store inds ctors header .Generated = Result.ok (.Ok (), after, checked) ∧
      out = { after with package_verdicts := (checked.verdict_known, checked.native) } ∧ recorded.env = input.env ∧
      termCell recorded.t.scope = termCell input.t.scope ∧
      arenaCell recorded.t.u.levels = arenaCell input.t.u.levels ∧
    ∃ (input3 : parse.Input) (recnames : alloc.vec.Vec U32) (out4 : parse.Input)
      (decls : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize) (res : U32)
      (ils : alloc.vec.Vec U32) (checks1 : nbe.Store) (i0 : inductive.Ind),
      inds.val[0]? = some i0 ∧
      (∀ i ∈ inds.val, TermClosed input.t i.d.ty) ∧ (∀ c ∈ ctors.val, TermClosed input.t c.d.ty) ∧
      (blockNames inds.val ctors.val ([] : List _)).Nodup ∧
      (∀ n ∈ blockNames inds.val ctors.val ([] : List _), env.Environment.taken input.env n = Result.ok false) ∧
      (∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = header.np ∧ i.d.params.val = header.ps.val ∧
        i.all.val = header.names.val) ∧
      (∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = header.ps.val ∧ c.params = header.np ∧
        ∀ raw, RawTermDenotes (termCell input.t.scope) c.d.ty raw →
          Uniform header.names.val header.levels.val header.np.val
            (inductive.literal_has_occ input.env (Array.to_slice term.NAT_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = Result.ok false)
            (inductive.literal_has_occ input.env (Array.to_slice term.STRING_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = Result.ok false) 0 raw) ∧
      recnames.val.length = header.names.val.length ∧
      (∀ rn ∈ recnames.val, env.Environment.taken input3.env rn = Result.ok false ∧ rn ∉ header.names.val ∧
        ∀ c ∈ ctors.val, c.d.name ≠ rn) ∧
      input3.t = recorded.t ∧ input3.package_verdicts = recorded.package_verdicts ∧ ArenaExtends input.env.names input3.env.names ∧
      EnvOK recorded.t input3.env synthetic.Context.LIVE rows ∧
      nbe.Known.new input3.env synthetic.Context.LIVE = Result.ok kn ∧
      CachedContextOK input3 ∧
      input3.env.name_map.flat = none ∧ input3.views.current = none ∧
      storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash input3.views.local = Result.ok 0#usize ∧
      HolderOK input3.t input3.env store.verdict_known store.native ∧
      HolderOK input3.t input3.env input3.base_verdicts.1 input3.base_verdicts.2 ∧
      NameTablesOK input3.env ∧ (∀ rn ∈ recnames.val, RecGood input3.env rn) ∧ DepFields input3 input ∧
      StoreOK input3.t.u.levels input3.t.scope ∧ LevelArenaWF input3.t.u.levels ∧ InstOK input3.t ∧
      TermArenasExtend input.t.scope input3.t.scope ∧ ArenaExtends input.t.u.levels input3.t.u.levels ∧
      (∃ input1' : parse.Input, InputFrame recorded input1' ∧
        inductive.reserved_recursor_names input1' (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3)) ∧
      inductive.generate_nested input3 store (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref recnames) .Generated = Result.ok (.Ok (decls, recursive, reflexive, nested, res, ils), out4, checks1) ∧
      (nested = 0#usize → inductive.may_have_nested input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
          .Generated = Result.ok false ∧
        inductive.generate input3 store (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
          (alloc.vec.Vec.deref recnames) = Result.ok (.Ok (decls, recursive, reflexive, res, ils), out4, checks1)) ∧
      (∀ R : U32 → Option env.Decl, StoreOK out4.t.u.levels out4.t.scope → LevelArenaWF out4.t.u.levels →
        InstOK out4.t → EnvOK out4.t out4.env synthetic.Context.LIVE R →
        res.val < arenaLen out4.t.u.levels → (∀ i ∈ inds.val, DeclFacts out4.t out4.env i.d) →
        ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested res) (inds.val.zip ils.val) ds ∧
          after.package_verdicts = out4.package_verdicts ∧ after.env.names = out4.env.names ∧ after.env.name_map = out4.env.name_map ∧
          after.env.name_keys = out4.env.name_keys ∧ after.env.name_intern = out4.env.name_intern ∧
          (NameTablesOK out4.env → NameTablesOK after.env) ∧ StoreOK after.t.u.levels after.t.scope ∧ LevelArenaWF after.t.u.levels ∧ InstOK after.t ∧
          TermArenasExtend out4.t.scope after.t.scope ∧ ArenaExtends out4.t.u.levels after.t.u.levels ∧
          EnvOK after.t after.env synthetic.Context.LIVE
            (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) ∧
          (DepClosed out4 → DepClosed out ∧ after.recording_deps = out4.recording_deps ∧
            (out4.recording_deps = false → after.stream_memo = out4.stream_memo)) ∧
          ∀ n, n ∈ blockNames inds.val ctors.val ([] : List _) ∨ n ∈ decls.val.map (·.name) →
            ∃ d, (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) n
              = some d ∧ (∀ text, arenaCell after.env.names n.val = some text → text ∈ reservedTexts →
                d.unsafe_ = false ∧ d.«partial» = false) ∧
                ∃ (t t' : term.Terms) (ctx : synthetic.Context), builtins.validate t after.env ctx d = Result.ok (.Ok (), t')) ∧
      (∃ (used1 : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
          (input5 : parse.Input),
        inductive.install_inductive_metadata out4 (alloc.vec.Vec.deref inds) recursive reflexive nested res
          (alloc.vec.Vec.deref ils) = Result.ok input5 ∧
        inductive.validate_all input5 used1 = Result.ok (.Ok (), after) ∧
        ∀ n, n ∈ blockNames inds.val ctors.val ([] : List _) ∨ n ∈ decls.val.map (·.name) → SetMem used1 n) ∧
      ∃ G, StoreInv (staticWorld input3.t input3.env input3.context input3.context.known) G store input3.env := by
  sorry

#print axioms check_block_generated_ok

/-- `inductive::check_block` (`inductive.rs:559-602`) on a block of supplied recursors: as with generated
recursors, the front facts and, when the nested pass finds no nested occurrence, `generate_inner`'s run on the
pass's input with the invariants `generate_inner_ok` reads; the supplied recursors are closed and their names
untaken, and the tail verifies them against the generated ones, installs the formers' metadata and validates the
block's names. -/
theorem check_block_export_ok (hRA : RecursorNamesAuthFrame)
    {rows : U32 → Option env.Decl} {input out : parse.Input} {inds : alloc.vec.Vec inductive.Ind}
    {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader} {kn : nbe.Known}
    {recs : alloc.vec.Vec inductive.Rec}
    (vf : VerifierFrame)
    (hokI : StoreOK input.t.u.levels input.t.scope) (hlwI : LevelArenaWF input.t.u.levels) (hinstI : InstOK input.t)
    (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new input.env synthetic.Context.LIVE = Result.ok kn)
    (cached : CachedContextOK input) (hclosed : DeclsClosed input.t input.env)
    (unpacked : input.env.name_map.flat = none) (idle : input.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash input.views.local = Result.ok 0#usize)
    (checks : HolderOK input.t input.env input.package_verdicts.1 input.package_verdicts.2)
    (base : HolderOK input.t input.env input.base_verdicts.1 input.base_verdicts.2)
    (hntI : NameTablesOK input.env) (hnp : header.np.val < 2 ^ 32)
    (h : inductive.check_block input inds ctors header (.Export recs) = Result.ok (.Ok (), out)) :
    ∃ (store : nbe.Store) (recorded after : parse.Input) (checked : nbe.Store),
      parse.Input.take_package_store input = Result.ok (store, recorded) ∧
      inductive.check_block_with_store recorded store inds ctors header (.Export recs) = Result.ok (.Ok (), after, checked) ∧
      out = { after with package_verdicts := (checked.verdict_known, checked.native) } ∧ recorded.env = input.env ∧
      termCell recorded.t.scope = termCell input.t.scope ∧
      arenaCell recorded.t.u.levels = arenaCell input.t.u.levels ∧
    ∃ (input3 : parse.Input) (recnames : alloc.vec.Vec U32) (out4 : parse.Input)
      (decls : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize) (res : U32)
      (ils : alloc.vec.Vec U32) (checks1 : nbe.Store) (i0 : inductive.Ind),
      inds.val[0]? = some i0 ∧
      (∀ i ∈ inds.val, TermClosed input.t i.d.ty) ∧ (∀ c ∈ ctors.val, TermClosed input.t c.d.ty) ∧
      (∀ rc ∈ recs.val, TermClosed input.t rc.d.ty ∧
        ∀ np ni nm nmin rules k ind, rc.d.kind = .Recursor np ni nm nmin rules k ind →
          ∀ rule ∈ rules.val, TermClosed input.t rule.rhs) ∧
      (blockNames inds.val ctors.val recs.val).Nodup ∧
      (∀ n ∈ blockNames inds.val ctors.val recs.val, env.Environment.taken input.env n = Result.ok false) ∧
      (∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = header.np ∧ i.d.params.val = header.ps.val ∧
        i.all.val = header.names.val) ∧
      (∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = header.ps.val ∧ c.params = header.np ∧
        ∀ raw, RawTermDenotes (termCell input.t.scope) c.d.ty raw →
          Uniform header.names.val header.levels.val header.np.val
            (inductive.literal_has_occ input.env (Array.to_slice term.NAT_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = Result.ok false)
            (inductive.literal_has_occ input.env (Array.to_slice term.STRING_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = Result.ok false) 0 raw) ∧
      recnames.val.length = header.names.val.length ∧
      (∀ rn ∈ recnames.val, env.Environment.taken input3.env rn = Result.ok false ∧ rn ∉ header.names.val ∧
        ∀ c ∈ ctors.val, c.d.name ≠ rn) ∧
      input3.t = recorded.t ∧ input3.package_verdicts = recorded.package_verdicts ∧ ArenaExtends input.env.names input3.env.names ∧
      EnvOK recorded.t input3.env synthetic.Context.LIVE rows ∧
      nbe.Known.new input3.env synthetic.Context.LIVE = Result.ok kn ∧
      CachedContextOK input3 ∧
      input3.env.name_map.flat = none ∧ input3.views.current = none ∧
      storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash input3.views.local = Result.ok 0#usize ∧
      HolderOK input3.t input3.env store.verdict_known store.native ∧
      HolderOK input3.t input3.env input3.base_verdicts.1 input3.base_verdicts.2 ∧
      NameTablesOK input3.env ∧ (∀ rn ∈ recnames.val, RecGood input3.env rn) ∧ DepFields input3 input ∧
      StoreOK input3.t.u.levels input3.t.scope ∧ LevelArenaWF input3.t.u.levels ∧ InstOK input3.t ∧
      TermArenasExtend input.t.scope input3.t.scope ∧ ArenaExtends input.t.u.levels input3.t.u.levels ∧
      (∃ input1' : parse.Input, InputFrame recorded input1' ∧
        inductive.reserved_recursor_names input1' (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3)) ∧
      inductive.generate_nested input3 store (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref recnames) (.Export recs) = Result.ok (.Ok (decls, recursive, reflexive, nested, res, ils), out4, checks1) ∧
      (nested = 0#usize → inductive.may_have_nested input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
          (.Export recs) = Result.ok false ∧
        inductive.generate input3 store (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
          (alloc.vec.Vec.deref recnames) = Result.ok (.Ok (decls, recursive, reflexive, res, ils), out4, checks1)) ∧
      (∀ i ∈ inds.val, i.recursive = recursive ∧ i.reflexive = reflexive) ∧
      ∃ (input5 input6 : parse.Input)
        (used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
        (∀ q, SetMem used q ↔ q ∈ blockNames inds.val ctors.val recs.val) ∧
        inductive.verify_recs out4 (alloc.vec.Vec.deref recs) (alloc.vec.Vec.deref decls)
          (alloc.vec.Vec.deref header.names) = Result.ok (.Ok (), input5) ∧
        inductive.install_inductive_metadata input5 (alloc.vec.Vec.deref inds) recursive reflexive nested res
          (alloc.vec.Vec.deref ils) = Result.ok input6 ∧
        inductive.validate_all input6 used = Result.ok (.Ok (), after) := by
  sorry

#print axioms check_block_export_ok


end Layered.Check
