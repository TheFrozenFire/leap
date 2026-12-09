import Layered.Stateful.Query

/-!
# Milestone 3 & 4 simulation blueprint: `declare` (all 7 variants) and `flush`

Decomposes `declaration.Input.declare` and `parse.Input.flush` into routine per-component lemmas
matching `stateful-layer-plan.md` §3.4 and `stateful-layer-m3-inductive.md` §1:
- Denotation of submitted raw `declaration.Declaration` into `Model.Decl` (`DenotesDeclaration`,
  `DenotesInductiveBlock`, `DenotesSignature`, `DenotesMutualDef`);
- `identical_redeclaration` simulation (`Model.Identical`);
- `parse.Input.install` (constant/flagged/mutual declarations);
- `quotient.declare` (immediate quotient declarations `.type`/`.ctor`/`.lift`/`.ind`);
- `inductive.add_typed` §1 ↔ §2 contract (`IndFailCore`, `inductive_add_typed_ok`,
  `inductive_add_typed_err`);
- `parse.Input.check_queued_with_order`, `parse.Input.flush_with_order`, and `parse.Input.flush` (M4 S1 simulation contract);
- Top-level uniform 3.4 simulation theorem `declare_sim` across all declaration kinds.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim

namespace Layered.Stateful

/-! ### Denotation of submitted declarations into `Model.Decl` -/

def safetyOfRaw : declaration.Safety → Model.Safety
  | .Safe => .safe
  | .Unsafe => .unsafe
  | .Partial => .partial

def quotKindOfRaw : declaration.QuotientKind → Model.QuotKind
  | .«Type» => .type
  | .Constructor => .ctor
  | .Lift => .lift
  | .Induction => .ind

/-- Raw `declaration.Signature` denotes `Model.Signature` in `s`. -/
def DenotesDeclSig (s : parse.Input) (raw : declaration.Signature) (sig : Model.Signature) : Prop :=
  DenotesName s raw.«name» sig.name ∧
  List.Forall₂ (DenotesName s) raw.params.val sig.params ∧
  DenotesTerm s raw.ty sig.type

/-- Raw `declaration.Constructor` denotes `Model.CtorDecl` in `s`. -/
def DenotesCtorDecl (s : parse.Input) (raw : declaration.Constructor) (c : Model.CtorDecl) : Prop :=
  DenotesDeclSig s raw.signature c.sig ∧
  raw.fields.val = c.fields ∧
  raw.unsafe_ = c.unsafeFlag

/-- Raw `declaration.Inductive` denotes `Model.IndDecl` in `s`. -/
def DenotesIndDecl (s : parse.Input) (raw : declaration.Inductive) (t : Model.IndDecl) : Prop :=
  DenotesDeclSig s raw.signature t.sig ∧
  raw.indices.val = t.indices ∧
  List.Forall₂ (DenotesCtorDecl s) raw.constructors.val t.ctors ∧
  raw.unsafe_ = t.unsafeFlag

/-- Raw `declaration.InductiveBlock` denotes `Model.BlockDecl` in `s`. -/
def DenotesInductiveBlock (s : parse.Input) (raw : declaration.InductiveBlock)
    (b : Model.BlockDecl) : Prop :=
  raw.params.val = b.params ∧
  List.Forall₂ (DenotesIndDecl s) raw.types.val b.types

/-- Raw `declaration.MutualDefinition` denotes `Model.MutualDef` in `s`. -/
def DenotesMutualDef (s : parse.Input) (raw : declaration.MutualDefinition)
    (md : Model.MutualDef) : Prop :=
  DenotesDeclSig s raw.signature md.sig ∧
  DenotesTerm s raw.value md.value ∧
  hintsOfRaw raw.hints = md.hints

/-- Raw `declaration.Declaration` denotes `Model.Decl` in `s`. -/
def DenotesDeclaration (s : parse.Input) : declaration.Declaration → Model.Decl → Prop
  | .Axiom sig u, .axiom sig' u' =>
      DenotesDeclSig s sig sig' ∧ u = u'
  | .Definition sig v h sf, .definition sig' v' h' sf' =>
      DenotesDeclSig s sig sig' ∧ DenotesTerm s v v' ∧ hintsOfRaw h = h' ∧ safetyOfRaw sf = sf'
  | .Theorem sig v, .theorem sig' v' =>
      DenotesDeclSig s sig sig' ∧ DenotesTerm s v v'
  | .Opaque sig v u, .opaque sig' v' u' =>
      DenotesDeclSig s sig sig' ∧ DenotesTerm s v v' ∧ u = u'
  | .Inductive block, .inductive np types =>
      DenotesInductiveBlock s block ⟨np, types⟩
  | .Quotient sig qk, .quotient sig' qk' =>
      DenotesDeclSig s sig sig' ∧ quotKindOfRaw qk = qk'
  | .MutualDefinitions defs sf, .mutualDefs defs' sf' =>
      List.Forall₂ (DenotesMutualDef s) defs.val defs' ∧ safetyOfRaw sf = sf'
  | _, _ => False

/-- `DenotesDeclaration` is monotone across `ArenasExtend`. -/
theorem DenotesDeclaration.mono {s₀ s : parse.Input} {raw : declaration.Declaration}
    {d : Model.Decl} (hext : ArenasExtend s₀ s) (h : DenotesDeclaration s₀ raw d) :
    DenotesDeclaration s raw d := by
  sorry

/-! ### Identical redeclaration (`declaration/identical.rs`) -/

/-- `identical_redeclaration` reads `s` without mutating it; returning `.Ok true` establishes
`Model.Identical k.entries d` via `RepRows` + `DeclIdentityOK` + `FingerprintsValidFor`. -/
theorem identical_redeclaration_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration} {d : Model.Decl}
    (hrep : Rep s k g ctr) (hden : DenotesDeclaration s raw d)
    (hcall : declaration.identical.Input.identical_redeclaration s raw = .ok (.Ok true)) :
    Model.Identical k.entries d := by
  sorry

/-! ### Constant, flagged, and mutual declarations (`parse.Input.install`) -/

/-- `parse.Input.check_closed` is read-only and verifies `s.t`'s free-variable mask at `root` is 0
(no free variables in `root`). -/
theorem check_closed_sound {s : parse.Input} {rows : U32 → Option env.Decl}
    {nm root : U32} {tm : Model.Term}
    (hp : RepPhysFailed s rows) (hden : DenotesTerm s root tm)
    (hcall : parse.Input.check_closed s nm root = .ok (.Ok ())) :
    root.val < termLen s.t.scope := by
  sorry

/-- `parse.Input.check_dependencies` marks every constant reached by `e` in `s.dependencies`
(recording `dependency_undo`), verifying every mentioned constant is installed and visible in
`s.env`, while preserving `Rep` and exact arenas (`s'.t = s.t ∧ s'.env = s.env`). -/
theorem check_dependencies_rep_frame {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {e : U32} {tm : Model.Term}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hden : DenotesTerm s e tm)
    (hcall : parse.Input.check_dependencies s e = .ok (r, s')) :
    s'.t = s.t ∧ s'.env = s.env ∧
    (r = .Ok () →
      (∀ n ∈ tm.mentions, ∃ r0 ∈ Model.allRows k.entries, r0.name = n) ∧
      Rep s' k g ctr) ∧
    (∀ err, r = .Err err →
      RepPhysFailed s' g.rows ∧ RepMarks s' k g ctr ∧ RepCachesFailed s' ∧ RepJobsFailed s') := by
  sorry

/-- `parse.Input.check_universe_scope` updates only universe-scope memo tables while keeping
`s'.t = s.t` and `s'.env = s.env`, preserving `Rep` on both `Ok` and `Err`. -/
theorem check_universe_scope_rep_frame {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {root nm : U32} {params : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hroot : root.val < termLen s.t.scope)
    (hcall : parse.Input.check_universe_scope s root params nm = .ok (r, s')) :
    s'.t = s.t ∧ s'.env = s.env ∧ Rep s' k g ctr := by
  sorry

/-- Deferred/flagged installation (`parse.Input.install`) for a safe constant (`Axiom false`,
`Definition .safe`, `Theorem`, `Opaque false`), chaining `check_closed`, `check_dependencies`,
`check_universe_scope`, `check_string_literals`, `builtins::validate`, `insert_decl`, and
job queuing:
- on `.Ok ()`, appends one unchecked deferred `Entry` (matching `Model.Step.declareDeferred`)
  and preserves `Rep` and `ArenasExtend`;
- on `.Err _`, preserves the physical failed core (`IndFailCore`-equivalent before
  `transaction_result` sets `transaction_failed = true`). -/
theorem install_deferred_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {rawRow : env.Decl} {val : Option U32} {isThm fp : Bool}
    {d : Model.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hnotImm : ¬ Model.Immediate d)
    (hcall : parse.Input.install s rawRow val isThm fp = .ok (r, s')) :
    ArenasExtend s s' ∧
    (r = .Ok () →
      ∃ sp rs g',
        sp ⊆ Model.spelledNames ∧
        Model.RowsOf k.entries d rs ∧
        Rep s' { k with entries := k.entries ++ [⟨d, rs, false, sp⟩] } g' ctr) ∧
    (∀ err, r = .Err err →
      ∃ rows', RepPhysFailed s' rows' ∧ RepMarks s' k { g with rows := rows' } ctr ∧
        RepCachesFailed s' ∧ RepJobsFailed s') := by
  sorry

/-- `declaration.Input.mutual_definition_block`: installs a non-empty unsafe/partial mutual
definition block with `checked = true` (`Model.Step.declareNow` on `.mutualDefs`), preserving
`ArenasExtend`, `Rep` on `Ok`, and the physical failed core on `Err`. -/
theorem mutual_definition_block_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {rawDefs : alloc.vec.Vec declaration.MutualDefinition} {rawSf : declaration.Safety}
    {defs : List Model.MutualDef} {sf : Model.Safety}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hdefs : List.Forall₂ (DenotesMutualDef s) rawDefs.val defs) (hsf : safetyOfRaw rawSf = sf)
    (hcall : declaration.Input.mutual_definition_block s rawDefs rawSf = .ok (r, s')) :
    ArenasExtend s s' ∧
    (r = .Ok () →
      ∃ sp rs g',
        sp ⊆ Model.spelledNames ∧
        Model.RowsOf k.entries (.mutualDefs defs sf) rs ∧
        Rep s' { k with entries := k.entries ++ [⟨.mutualDefs defs sf, rs, true, sp⟩] } g' ctr) ∧
    (∀ err, r = .Err err →
      ∃ rows', RepPhysFailed s' rows' ∧ RepMarks s' k { g with rows := rows' } ctr ∧
        RepCachesFailed s' ∧ RepJobsFailed s') := by
  sorry

/-- Immediate flagged single-row or mutual-definition declaration (`Axiom true`,
`Definition .unsafe/.partial`, `Opaque true`, `MutualDefinitions`):
installed directly with `checked = true` and `Checks` trivial (`Model.Step.declareNow`). -/
theorem declare_flagged_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration} {d : Model.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hden : DenotesDeclaration s raw d)
    (hflag : Model.Immediate d ∧ (∀ np ts, d ≠ .inductive np ts) ∧ (∀ sig qk, d ≠ .quotient sig qk))
    (hcall : declaration.Input.declare s raw = .ok (r, s')) :
    ∃ k' g',
      Model.Step k (.declare d) (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
      ArenasExtend s s' ∧
      (r = .Ok () → Rep s' k' g' ctr) ∧
      (∀ err, r = .Err err → k' = { k with failed := true } ∧ RepFailed s' k' g' ctr) := by
  sorry

/-! ### Quotient declarations (`quotient.declare`) -/

/-- Quotient helper 1 (`quotient.check_eq`): verifies the `Eq` inductive type and its `Eq.refl`
constructor match the standard equality schema in `ck`, preserving `EnginePhysOK` and `TermsPrefix`. -/
theorem quotient_check_eq_sim {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {eq eu : U32} {eqInfo eqCtor : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hcall : quotient.check_eq ck eq eu eqInfo eqCtor = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-- Quotient helper 2 (`quotient.check_quotient_type`): builds the expected schema type for
`kind ∈ {"type", "ctor", "lift", "ind"}` over `(quot, mk, eq, u, v)` and checks definitional
equality with `d.ty`, preserving `EnginePhysOK` and `TermsPrefix`. -/
theorem quotient_check_quotient_type_sim {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {d : env.Decl} {kind : Str} {quot mk eq u v : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hcall : quotient.check_quotient_type ck d kind quot mk eq u v = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-- Quotient helper 3 (`quotient.check_primitive`): runs `check_eq` and `check_quotient_type`
on a local default store at `Context::LIVE`, preserving `Rep` on `Ok` and `RepPhysFailed` on `Err`
with `s'.env = s.env` and `ArenasExtend s s'`. -/
theorem quotient_check_primitive_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {kind : Str} {quot mk : U32} {eq : Option U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr)
    (hcall : quotient.check_primitive s d kind quot mk eq = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧
    (r = .Ok () → Rep s' k g ctr) ∧
    (∀ err, r = .Err err →
      RepPhysFailed s' g.rows ∧ RepMarks s' k g ctr ∧ RepCachesFailed s' ∧ RepJobsFailed s') := by
  sorry

/-- Immediate quotient declaration (`quotient.declare`, all four kinds `.type`, `.ctor`, `.lift`,
`.ind`): chains `check_closed`, `prerequisite`, `quotient_check_primitive_sim`,
`check_quotient_member`, `builtins::validate`, and `insert_decl` to establish `Model.RowsOf` and
`Model.Checks` (`Model.Step.declareNow`) on `Ok`, and the physical failed core on `Err`. -/
theorem quotient_declare_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {rawRow : env.Decl} {kindStr : Str} {sig : Model.Signature} {qk : Model.QuotKind}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hsig : DenotesSig s rawRow sig)
    (hkind : strToUTF8? kindStr = some (match qk with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"))
    (hcall : quotient.declare s rawRow kindStr = .ok (r, s')) :
    ArenasExtend s s' ∧
    (r = .Ok () →
      ∃ sp rs g',
        sp ⊆ Model.spelledNames ∧
        Model.RowsOf k.entries (.quotient sig qk) rs ∧
        Model.Checks sp k.entries (.quotient sig qk) rs ∧
        Rep s' { k with entries := k.entries ++ [⟨.quotient sig qk, rs, true, sp⟩] } g' ctr) ∧
    (∀ err, r = .Err err →
      ∃ rows', RepPhysFailed s' rows' ∧ RepMarks s' k { g with rows := rows' } ctr ∧
        RepCachesFailed s' ∧ RepJobsFailed s') := by
  sorry

/-! ### Inductive declarations (`inductive.add_typed`, `stateful-layer-m3-inductive.md` §1.1) -/

/-- Physical core preserved by every mutation inside `inductive::add_typed` on `Err`,
before `transaction_result` flips `transaction_failed` to `true`. -/
def IndFailCore (s₀ : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat)
    (s : parse.Input) : Prop :=
  s.transaction_failed = false ∧
  ArenasExtend s₀ s ∧
  ∃ rows',
    RepPhysFailed s rows' ∧
    RepRowsForward s k { g with rows := rows' } ∧
    RepMarks s k { g with rows := rows' } ctr ∧
    RepCachesFailed s ∧
    RepJobsFailed s

/-- §1 ↔ §2 contract on acceptance: `inductive.add_typed` installs `rs`, establishes `RowsOf`
and host-parametric `Checks` at `sp ⊆ spelledNames`, preserves `ArenasExtend`, and restores `Rep`
for `k` extended by the checked inductive entry. -/
theorem inductive_add_typed_ok {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock} {b : Model.BlockDecl}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hden : DenotesInductiveBlock s block b)
    (hrun : inductive.add_typed s block = .ok (.Ok (), s')) :
    ∃ sp rs g',
      sp ⊆ Model.spelledNames ∧
      Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
      Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
      ((b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
        Model.RefsInCone sp k.entries (.inductive b.params b.types) rs) ∧
      ArenasExtend s s' ∧
      Rep s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] } g' ctr := by
  sorry

/-- §1 ↔ §2 contract on refusal: every error exit from `inductive.add_typed` preserves
`IndFailCore`, which `transaction_result` turns directly into `RepFailed`. -/
theorem inductive_add_typed_err {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock} {b : Model.BlockDecl}
    {err : error_ast.Error error.Diagnostic}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hden : DenotesInductiveBlock s block b)
    (hrun : inductive.add_typed s block = .ok (.Err err, s')) :
    IndFailCore s k g ctr s' := by
  sorry

/-! ### Top-level `declare` and `flush` simulation theorems (`stateful-layer-plan.md` §3.4) -/

/-- Uniform 3.4 simulation theorem for `declaration.Input.declare` across all 7 declaration kinds. -/
theorem declare_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hcall : declaration.Input.declare s raw = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (r = .Ok () →
        ∃ d, DenotesDeclaration s raw d ∧
          (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
          Model.Step k (.declare d) .ok k' ∧ Rep s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ d, Model.Step k (.declare d) .err k') ∧
        k' = { k with failed := true } ∧ RepFailed s' k' g' ctr) := by
  sorry

/-- Milestone 4 queued-batch checking contract (`parse.Input.check_queued_with_order`):
runs `dispatch_batch` + `settle_batch` on a stack-local `parse.Batch` (with `Terms.fork_leased` /
`retire` and `Env.snapshot_for_checking` / `retire_snapshot`), returns pooled stores satisfying
`StorePoolEntryOK ∧ StorePhysOK`, and on `.Ok ()` proves `k.FlushOK`, restores `Rep` at
`k.flushed`, and empties `s'.jobs`; on `.Err _` (including cold `recheck`), preserves
`IndFailCore`. -/
theorem check_queued_with_order_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {store_budget : Usize × Usize} {use_ns_lex : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hcall : parse.Input.check_queued_with_order s store_budget use_ns_lex = .ok (r, s')) :
    ArenasExtend s s' ∧
    (r = .Ok () → k.FlushOK ∧ ArenasExtend s' s ∧ Rep s' k.flushed g ctr ∧ s'.jobs.val = []) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s') := by
  sorry

/-- Uniform 3.4 simulation theorem for `parse.Input.flush_with_order`: runs
`transaction_ready`, `check_queued_with_order`, `clique_complete`, and `transaction_result`:
- on `.Ok ()`, establishes `k.FlushOK` (`Model.Step.flush`) and restores `Rep s' k.flushed g ctr`
  with `s'.jobs.val = []`;
- on `.Err _`, poisons (`k' = { k with failed := true }`, `Model.Step.flushRefused`) and
  establishes `RepFailed s' k' g' ctr`. -/
theorem flush_with_order_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {use_ns_lex : Bool} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hcall : parse.Input.flush_with_order s use_ns_lex = .ok (r, s')) :
    ∃ k' g',
      Model.Step k .flush (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
      ArenasExtend s s' ∧
      (r = .Ok () → k' = k.flushed ∧ ArenasExtend s' s ∧
        s'.jobs.val = [] ∧ Rep s' k' g' ctr) ∧
      (∀ err, r = .Err err → k' = { k with failed := true } ∧ RepFailed s' k' g' ctr) := by
  sorry

/-- Uniform 3.4 simulation theorem for `parse.Input.flush` (direct corollary of
`flush_with_order_sim` at `use_ns_lex := false`). -/
theorem flush_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hcall : parse.Input.flush s = .ok (r, s')) :
    ∃ k' g',
      Model.Step k .flush (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
      ArenasExtend s s' ∧
      (r = .Ok () → k' = k.flushed ∧ ArenasExtend s' s ∧
        s'.jobs.val = [] ∧ Rep s' k' g' ctr) ∧
      (∀ err, r = .Err err → k' = { k with failed := true } ∧ RepFailed s' k' g' ctr) :=
  flush_with_order_sim hrep hinv (by simpa [parse.Input.flush] using hcall)

/-- Full `checkpoint` simulation (`flush` + `checkpoint_after_flush`) on an unpoisoned input:
- on `.Ok cp`, flushes `k` (`Model.Step.checkpoint`), pushes `m` onto `g.marks`, preserves exact
  arena contents (`ArenasExtend s s' ∧ ArenasExtend s' s`), and advances `ctr` to `cp.owner.val`;
- on `.Err err`, either `flush` poisoned (`RepFailed`) or `checkpoint_after_flush` refused after
  `flush` without poisoning (`Rep` at `k.flushed`). -/
theorem checkpoint_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    {tid : TokenId}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hown : ∀ cp, r = .Ok cp → ctr < cp.owner.val)
    (hcall : parse.transaction.Input.checkpoint s = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (∀ cp, r = .Ok cp →
        ∃ e0,
          let m : SavedMark := ⟨s', cp, tid, e0, g.rows⟩
          k' = { k.flushed with marks := k.entries.length :: k.marks } ∧
          g' = { g with marks := m :: g.marks } ∧
          Model.Step k .checkpoint .ok k' ∧
          ArenasExtend s' s ∧
          Rep s' k' g' cp.owner.val) ∧
      (∀ err, r = .Err err →
        Model.Step k .checkpoint .err k' ∧
        (k'.failed = false → Rep s' k' g' ctr) ∧
        (k'.failed = true → RepFailed s' k' g' ctr)) := by
  sorry

/-- Full `commit_checkpoint` simulation on an owned innermost checkpoint `m` of an unpoisoned
input: combines `owns_checkpoint`, `flush_sim`, and `rep_commit_checkpoint_ok`. -/
theorem commit_checkpoint_owned_sim {s s' : parse.Input} {k : Model.K} {m : SavedMark}
    {rest : List SavedMark} {rows : U32 → Option env.Decl} {ctr cut : Nat} {krest : List Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hinv : Model.Inv { k with marks := cut :: krest })
    (hcall : parse.transaction.Input.commit_checkpoint s m.cp = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (r = .Ok () →
        k' = { k.flushed with marks := krest } ∧
        g' = ⟨rows, rest⟩ ∧
        Model.Step { k with marks := cut :: krest } .commit .ok k' ∧
        Rep s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        Model.Step { k with marks := cut :: krest } .commit .err k' ∧
        k'.failed = true ∧ RepFailed s' k' g' ctr) := by
  sorry

end Layered.Stateful
