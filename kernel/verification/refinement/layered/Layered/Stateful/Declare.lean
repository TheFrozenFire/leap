import Layered.Stateful.Query
import Layered.Check.AddTypedFlat
import Layered.Check.IntoDecl
import Layered.Stateful.RepStep
import Layered.Check.QuotientDeclareSound
import Layered.Check.ModuleScope

/-!
# Milestone 3 declaration building blocks (`declaration.rs`, `quotient.rs`, `parse.rs`)

Defines the shared declaration denotation predicates, `IndFailCore`, and per-component simulation
lemmas for non-inductive declarations matching `stateful-layer-plan.md` §3.4 and `fd7185ea7f`:
- Denotation of submitted raw `declaration.Declaration` into `Model.Decl` (`DenotesDeclaration`,
  `DenotesInductiveBlock`, `DenotesDeclSig`, `DenotesMutualDef`, `DenotesInstallInput`);
- `IndFailCore` (physical failed core before `transaction_result`, shared by `Inductive`,
  `InductiveZeroRank`, and `Flush`);
- `identical_redeclaration` simulation (`Model.Identical`);
- `parse.Input.{check_closed, check_dependencies, check_universe_scope, install, finish_package}`
  for both safe deferred declarations (`install_deferred_sim`) and immediate flagged single-row
  declarations (`install_immediate_sim`);
- `declaration.Input.mutual_definition_block` (`mutual_definition_block_sim`);
- `quotient.{check_eq, check_quotient_type, check_primitive, declare}` (`quotient_declare_sim`).

The top-level body-level `save_decls` chain (`addTypedReply` → `declareInnerReply` → `declareReply`,
`inductive_add_typed_body_{Result.ok,err}`, `declare_body_sim`, and their source corollaries at
`deviceReply`) lives at the end of `Layered/Stateful/Inductive.lean` after `checkBlockReply`.
The top-level flush/checkpoint/commit simulation theorems (`check_queued_with_order_sim`,
`flush_with_order_sim`, `flush_sim`, `checkpoint_sim`, `commit_checkpoint_owned_sim`) live at the
end of `Layered/Stateful/Flush.lean` after `settle_batch_sound` and `clique_complete_sound`.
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

theorem DenotesDeclSig.mono {s₀ s : parse.Input} (hext : ArenasExtend s₀ s)
    {raw : declaration.Signature} {sig : Model.Signature} (h : DenotesDeclSig s₀ raw sig) :
    DenotesDeclSig s raw sig :=
  ⟨DenotesName.mono hext h.1, h.2.1.imp fun _ _ hr => DenotesName.mono hext hr,
    DenotesTerm.mono hext h.2.2⟩

theorem DenotesCtorDecl.mono {s₀ s : parse.Input} (hext : ArenasExtend s₀ s)
    {raw : declaration.Constructor} {c : Model.CtorDecl} (h : DenotesCtorDecl s₀ raw c) :
    DenotesCtorDecl s raw c :=
  ⟨DenotesDeclSig.mono hext h.1, h.2.1, h.2.2⟩

theorem DenotesIndDecl.mono {s₀ s : parse.Input} (hext : ArenasExtend s₀ s)
    {raw : declaration.Inductive} {t : Model.IndDecl} (h : DenotesIndDecl s₀ raw t) :
    DenotesIndDecl s raw t :=
  ⟨DenotesDeclSig.mono hext h.1, h.2.1, h.2.2.1.imp fun _ _ hc => DenotesCtorDecl.mono hext hc,
    h.2.2.2⟩

theorem DenotesInductiveBlock.mono {s₀ s : parse.Input} (hext : ArenasExtend s₀ s)
    {raw : declaration.InductiveBlock} {b : Model.BlockDecl} (h : DenotesInductiveBlock s₀ raw b) :
    DenotesInductiveBlock s raw b :=
  ⟨h.1, h.2.imp fun _ _ hi => DenotesIndDecl.mono hext hi⟩

theorem DenotesMutualDef.mono {s₀ s : parse.Input} (hext : ArenasExtend s₀ s)
    {raw : declaration.MutualDefinition} {md : Model.MutualDef} (h : DenotesMutualDef s₀ raw md) :
    DenotesMutualDef s raw md :=
  ⟨DenotesDeclSig.mono hext h.1, DenotesTerm.mono hext h.2.1, h.2.2⟩

/-- `DenotesDeclaration` is monotone across `ArenasExtend`. -/
theorem DenotesDeclaration.mono {s₀ s : parse.Input} {raw : declaration.Declaration}
    {d : Model.Decl} (hext : ArenasExtend s₀ s) (h : DenotesDeclaration s₀ raw d) :
    DenotesDeclaration s raw d := by
  cases raw <;> cases d <;> simp only [DenotesDeclaration] at h ⊢ <;>
    first
    | exact h.elim
    | exact ⟨DenotesDeclSig.mono hext h.1, h.2⟩
    | exact ⟨DenotesDeclSig.mono hext h.1, DenotesTerm.mono hext h.2.1, h.2.2.1, h.2.2.2⟩
    | exact ⟨DenotesDeclSig.mono hext h.1, DenotesTerm.mono hext h.2⟩
    | exact ⟨DenotesDeclSig.mono hext h.1, DenotesTerm.mono hext h.2.1, h.2.2⟩
    | exact DenotesInductiveBlock.mono hext h
    | exact ⟨h.1.imp fun _ _ hm => DenotesMutualDef.mono hext hm, h.2⟩

/-- Exact coupling between `(rawRow, val, isThm)` passed to `parse.Input.install` (constructed via
`declaration.Signature.into_decl`) and the corresponding single-row `Model.Decl`. -/
def DenotesInstallInput (s : parse.Input) (rawRow : env.Decl) (val : Option U32)
    (isThm : Bool) : Model.Decl → Prop
  | .axiom sig u =>
      DenotesSig s rawRow sig ∧ rawRow.params.val.Nodup ∧ rawRow.kind = .Axiom ∧
      rawRow.unsafe_ = u ∧ rawRow.«partial» = false ∧ rawRow.identity = none ∧
      val = none ∧ isThm = false
  | .definition sig v h sf =>
      ∃ vh rh,
        DenotesSig s rawRow sig ∧ rawRow.params.val.Nodup ∧
        DenotesTerm s vh v ∧ hintsOfRaw rh = h ∧
        rawRow.kind = .Definition vh rh ∧
        rawRow.unsafe_ = (sf == .unsafe) ∧ rawRow.«partial» = (sf == .partial) ∧
        rawRow.identity = none ∧ val = some vh ∧ isThm = false
  | .theorem sig v =>
      ∃ vh,
        DenotesSig s rawRow sig ∧ rawRow.params.val.Nodup ∧
        DenotesTerm s vh v ∧ rawRow.kind = .Opaque ∧
        rawRow.unsafe_ = false ∧ rawRow.«partial» = false ∧
        rawRow.identity = none ∧ val = some vh ∧ isThm = true
  | .opaque sig v u =>
      ∃ vh,
        DenotesSig s rawRow sig ∧ rawRow.params.val.Nodup ∧
        DenotesTerm s vh v ∧ rawRow.kind = .Opaque ∧
        rawRow.unsafe_ = u ∧ rawRow.«partial» = false ∧
        rawRow.identity = none ∧ val = some vh ∧ isThm = false
  | _ => False

/-- An occupied cell of a well-formed arena sits below its length. -/
private theorem lt_arenaLen_of_cell {α : Type} [Leap.EndStatement.ArenaRecord α]
    {a : Kernel.verified_arena.Arena α} (hw : ArenaWF a) {i : Nat} {x : α}
    (h : Leap.EndStatement.arenaCell a i = some x) : i < Leap.EndStatement.arenaLen a := by
  by_contra hc
  rw [hw.past i (by omega)] at h
  cases h

/-- The name-key arena of a well-formed environment decodes every one of its cells: a key's parent
slot is below it (`strParent`/`numParent`), so a strong induction on the index reaches `.Root`. -/
private theorem nameKeyDenotes_of_tables {ev : env.Environment} (hk : NameKeysOK ev) :
    ∀ (i : Nat) (n : U32) (k : env.NameKey), n.val = i →
      Leap.EndStatement.arenaCell ev.name_keys n.val = some k →
      ∃ nm, NameKeyDenotes (Leap.EndStatement.arenaCell ev.name_keys) n nm := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro n k hn hcell
    have hlen : n.val < Leap.EndStatement.arenaLen ev.name_keys :=
      lt_arenaLen_of_cell hk.tables.2.1 hcell
    cases k with
    | Root => exact ⟨.anonymous, .root hcell⟩
    | Str p s =>
      obtain ⟨str, hstr⟩ := hk.utf8 n.val p s hcell
      have hp : p.val < i := by rw [← hn]; exact hk.strParent n.val p s hcell
      obtain ⟨k', hcell'⟩ := hk.tables.2.1.cells p.val (by omega)
      obtain ⟨nm, hnm⟩ := ih p.val hp p k' rfl hcell'
      exact ⟨.str nm str, .str hcell hstr hnm⟩
    | Num p kk =>
      have hp : p.val < i := by rw [← hn]; exact hk.numParent n.val p kk hcell
      obtain ⟨k', hcell'⟩ := hk.tables.2.1.cells p.val (by omega)
      obtain ⟨nm, hnm⟩ := ih p.val hp p k' rfl hcell'
      exact ⟨.num nm kk.val, .num hcell hnm⟩

/-- `declaration.Input.valid_name` succeeds only on handles denoting a name in `s.env.names`. -/
theorem valid_name_denotes {s : parse.Input} {rows : U32 → Option env.Decl} {nm : U32}
    (hp : RepPhysFailed s rows)
    (hcall : declaration.Input.valid_name s nm = .ok (.Ok ())) :
    ∃ n, DenotesName s nm n := by
  unfold declaration.Input.valid_name at hcall
  simp only [env.Environment.impl.names, lift, bind_ok] at hcall
  obtain ⟨o, ho, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases o with
  | none =>
    simp only [core.option.Option.is_none, ↓reduceIte] at hcall
    obtain ⟨e, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    cases Result.ok_injective hcall
  | some x =>
    have hcell : Leap.EndStatement.arenaCell s.env.names nm.val = some x := by
      rw [← arenaCell_of_try_get ho]
      simp [U32.cast_Usize_val_eq]
    have hlenN : nm.val < Leap.EndStatement.arenaLen s.env.names :=
      lt_arenaLen_of_cell hp.keys.tables.1 hcell
    exact denotesName_total_of_wf hp.keys (by rw [← hp.keys.tables.2.2.1]; exact hlenN)

/-- `declaration.Input.valid_expr` succeeds only on handles denoting a term in `s.t`. -/
theorem valid_expr_denotes {s : parse.Input} {rows : U32 → Option env.Decl} {e : U32}
    (hp : RepPhysFailed s rows)
    (hcall : declaration.Input.valid_expr s e = .ok (.Ok ())) :
    ∃ tm, DenotesTerm s e tm := by
  unfold declaration.Input.valid_expr at hcall
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at hcall
  obtain ⟨o, ho, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases o with
  | none =>
    simp only [core.option.Option.is_none, ↓reduceIte] at hcall
    obtain ⟨err, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    cases Result.ok_injective hcall
  | some v =>
    unfold scope_backend.Storage.try_view_node at ho
    simp only [lift, bind_ok] at ho
    obtain ⟨p, hp0, ho⟩ := Leap.Refinement.Fixpoint.bind_eq_ok ho
    cases p with
    | none =>
      simp only [core.option.Option.map] at ho
      cases Result.ok_injective ho
    | some pn =>
      have hcell : Leap.EndStatement.arenaCell s.t.scope.packed e.val = some pn := by
        rw [← arenaCell_of_try_get hp0]
        simp [U32.cast_Usize_val_eq]
      exact denotesTerm_total_of_wf hp
        (lt_arenaLen_of_cell hp.terms.store.terms.store.packed hcell)

/-- A list each of whose members has a `P`-related witness has a `Forall₂`-related list. -/
private theorem exists_forall₂ {α β : Type} {P : α → β → Prop} :
    ∀ (l : List α), (∀ q ∈ l, ∃ b, P q b) → ∃ l', List.Forall₂ P l l' := by
  intro l
  induction l with
  | nil => intro _; exact ⟨[], List.Forall₂.nil⟩
  | cons a tl ih =>
    intro h
    obtain ⟨b, hb⟩ := h a (by simp)
    obtain ⟨l', hl'⟩ := ih (fun q hq => h q (by simp [hq]))
    exact ⟨b :: l', List.Forall₂.cons hb hl'⟩

/-- `declaration.Signature.into_decl` validates the declaration name, every universe parameter name
(requiring no duplicates), and the type expression handle, producing a `Model.Signature` denoted by
both `raw` and the resulting `env.Decl`. -/
theorem into_decl_denotes {s : parse.Input} {rows : U32 → Option env.Decl}
    {raw : declaration.Signature} {kind : env.Kind} {u p : Bool} {d : env.Decl}
    (hp : RepPhysFailed s rows)
    (hcall : declaration.Signature.into_decl raw s kind u p = .ok (.Ok d)) :
    ∃ sig,
      DenotesDeclSig s raw sig ∧ DenotesSig s d sig ∧
      d.params.val.Nodup ∧ d.kind = kind ∧ d.unsafe_ = u ∧ d.«partial» = p ∧
      d.identity = none := by
  unfold declaration.Signature.into_decl at hcall
  obtain ⟨r, hr, h1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases r with
  | Err _ => cases Result.ok_injective h1
  | Ok u0 =>
    cases u0
    simp only at h1
    obtain ⟨iter, hiter, h2⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h1
    unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at hiter
    cases Result.ok_injective hiter
    obtain ⟨sres, hs, h3⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h2
    cases sres with
    | inl r1 =>
      cases Result.ok_injective h3
      obtain ⟨e, he⟩ := Layered.Check.into_decl_loop_err raw s u p _ _ hs
      cases he
    | inr t =>
      rcases t with ⟨i, i1, b, b1⟩
      cases Result.ok_injective h3
      obtain ⟨hall, hnd, hty, rfl, rfl, rfl, rfl⟩ :=
        Layered.Check.into_decl_loop_ok raw s u p _ _ _ _ _ hs
      obtain ⟨nm, hnm⟩ := valid_name_denotes hp hr
      have hpar : ∀ q ∈ raw.params.val, ∃ n, DenotesName s q n := by
        intro q hq
        obtain ⟨x, hx⟩ := hall q (by simpa [Layered.Check.sliceRest, alloc.vec.Vec.val] using hq)
        have hlen : q.val < Leap.EndStatement.arenaLen s.env.names :=
          lt_arenaLen_of_cell hp.keys.tables.1 hx
        exact denotesName_total_of_wf hp.keys (by rw [← hp.keys.tables.2.2.1]; exact hlen)
      obtain ⟨names, hnames⟩ := exists_forall₂ raw.params.val hpar
      obtain ⟨x, hx⟩ := hty
      obtain ⟨tm, htm⟩ := denotesTerm_total_of_wf hp
        (termCell_some_lt hp.terms.store.terms.store.packed hx)
      exact ⟨⟨nm, names, tm⟩, ⟨hnm, hnames, htm⟩, ⟨hnm, hnames, htm⟩, hnd,
        rfl, rfl, rfl, rfl⟩

/-! ### Shared failed-core invariant (`IndFailCore`, `stateful-layer-m3-inductive.md` §1.1) -/

/-- Physical core preserved by every mutation inside `declare_inner` / `inductive::add_typed` /
`check_queued_with_order` on `Err`, before `transaction_result` flips `transaction_failed` to
`true`. Shared across `Declare`, `Inductive`, `InductiveZeroRank`, and `Flush`. -/
def IndFailCore (s₀ : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat)
    (s : parse.Input) : Prop :=
  s.transaction_failed = false ∧
  ArenasExtend s₀ s ∧
  ∃ rows',
    RepPhysFailed s rows' ∧
    RepRowsForward s k { g with rows := rows' } ∧
    RepMarks s k { g with rows := rows' } ctr ∧
    RepCachesFailed s

/-! ### Identical redeclaration (`declaration/identical.rs`) -/

/-- `identical_redeclaration` reads `s` without mutating it; returning `.Ok true` establishes both
that `raw` denotes a `Model.Decl` (every compared handle is verified in `s.t` / `s.env` by
`Equal::expr` or `Fingerprints::expr`) and `Model.Identical k.entries d` via `RepRows` +
`DeclIdentityOK` + `FingerprintsValidFor`. -/
theorem identical_redeclaration_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration}
    (hrep : Rep s k g ctr)
    (hcall : declaration.identical.Input.identical_redeclaration s raw = .ok (.Ok true)) :
    ∃ d, DenotesDeclaration s raw d ∧ Model.Identical k.entries d := by
  sorry

/-! ### Constant, flagged, and mutual declarations (`parse.Input.install`, `mutual_definition_block`) -/

/-- `parse.Input.check_closed` is read-only and verifies `s.t`'s free-variable mask at `root` is 0
(`TermClosed s.t root`, no free variables in `root`). -/
theorem check_closed_sound {s : parse.Input} {rows : U32 → Option env.Decl}
    {nm root : U32} {tm : Model.Term}
    (hp : RepPhysFailed s rows) (hden : DenotesTerm s root tm)
    (hcall : parse.Input.check_closed s nm root = .ok (.Ok ())) :
    TermClosed s.t root ∧ root.val < termLen s.t.scope := by
  have hclosed := check_closed_ok hp.terms.store hcall
  exact ⟨hclosed, TermClosed.lt hclosed (TermArenasExtend.refl s.t.scope) hp.terms.store.terms.store⟩

private theorem denotes_mentions_reach {s : parse.Input} {root : U32} {tm : Model.Term}
    (den : DenotesTerm s root tm) {nm : Model.Name} (member : nm ∈ tm.mentions) :
    ∃ n, DenotesName s n nm ∧ ConstReach (termCell s.t.scope) root n := by
  have below {u r : U32} {nd : expr_ast.Node}
      (cell : termCell s.t.scope u.val = some nd) (child : r ∈ nodeChildren nd)
      (h : ∃ n, DenotesName s n nm ∧ ConstReach (termCell s.t.scope) r n) :
      ∃ n, DenotesName s n nm ∧ ConstReach (termCell s.t.scope) u n := by
    obtain ⟨n, den, reach⟩ := h
    exact ⟨n, den, .child cell child reach⟩
  induction den with
  | bound _ | free _ | sort _ _ | natLit _ | strLit _ => simp [Model.Term.mentions] at member
  | const cell named _ =>
    simp only [Model.Term.mentions, List.mem_singleton] at member
    subst nm
    exact ⟨_, named, .here cell (by simp [nodeConsts])⟩
  | app cell _ _ ihL ihR | lam cell _ _ ihL ihR | pi cell _ _ ihL ihR =>
    rcases List.mem_append.mp member with left | right
    · exact below cell (by simp [nodeChildren]) (ihL left)
    · exact below cell (by simp [nodeChildren]) (ihR right)
  | letE cell _ _ _ ihT ihV ihB =>
    simp only [Model.Term.mentions, List.mem_append] at member
    rcases member with (left | mid) | right
    · exact below cell (by simp [nodeChildren]) (ihT left)
    · exact below cell (by simp [nodeChildren]) (ihV mid)
    · exact below cell (by simp [nodeChildren]) (ihB right)
  | proj cell named _ ih =>
    rcases List.mem_cons.mp member with rfl | child
    · exact ⟨_, named, .here cell (by simp [nodeConsts])⟩
    · exact below cell (by simp [nodeChildren]) (ih child)

private theorem fields_reverse {s s' : parse.Input} (h : RepFieldsEq s s') : RepFieldsEq s' s :=
  ⟨h.t.symm, h.env.symm, h.names.symm, h.levels.symm, h.exprs.symm, h.threads.symm, h.jobs.symm,
    h.recording_deps.symm, h.stores.symm, h.package_verdicts.symm, h.base_verdicts.symm, h.context.symm,
    h.generations.symm, h.dependencies.symm, h.transaction.symm, h.dependency_undo.symm,
    h.transaction_failed.symm, h.clique.symm, h.views.symm, h.fingerprints.symm, h.root.symm⟩

/-- `parse.Input.check_dependencies` marks every constant reached by `e` in `s.dependencies`
(recording `dependency_undo`), verifying every mentioned constant is installed and visible in
`s.env`, while preserving `Rep` on `Ok`, `IndFailCore` on `Err`, and exact arenas
(`s'.t = s.t ∧ s'.env = s.env`). -/
theorem check_dependencies_rep_frame {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {e : U32} {tm : Model.Term}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hden : DenotesTerm s e tm)
    (hcall : parse.Input.check_dependencies s e = .ok (r, s')) :
    s'.t = s.t ∧ s'.env = s.env ∧
    (r = .Ok () →
      (∀ n ∈ tm.mentions, ∃ r0 ∈ Model.allRows k.entries, r0.name = n) ∧
      Rep s' k g ctr) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s') := by
  obtain ⟨failed, kf, hp, hr, hm, hc, hj⟩ := hrep
  have plain := hc.constant.1
  obtain ⟨ht, he, hn, hl, hx, th, jobs, plain', st, pk, base, ctx, gen, tx, tf, cl, views, fp, rt, tail, undo⟩ :=
    check_dependencies_rep_fields plain hp.core.depsTail hcall
  let mid : parse.Input := { s with
    dependencies := s'.dependencies
    dependency_undo := s'.dependency_undo
    string_package := s'.string_package }
  have fields : RepFieldsEq mid s' := ⟨ht, he, hn, hl, hx, th, jobs, plain'.trans plain.symm,
    st, pk, base, ctx, gen, rfl, tx, rfl, tf, cl, views, fp, rt⟩
  have reframe : RepStep mid s' := RepStep.of_fields_string fields rfl
  have core : RepPhysFailed mid g.rows :=
    { hp.core with depsTail := tail }
  have live : RepPhys mid g.rows := ⟨core, hp.partialShape, hp.live⟩
  have grow : ArenasExtend s mid := ArenasExtend.refl s
  have rows := hr.of_arenasExtend grow hr.envRows
  have marks : RepMarks mid k g ctr := by
    refine ⟨hm.mark, hm.views.congr rfl rfl, hm.readers, hm.transaction, hm.parents, hm.owners, hm.journaled,
      hm.chain, hm.nameChain, ?_, ?_, hm.depUndoDesc, hm.outermostUndo, hm.constant, hm.model⟩
    · intro m mem
      have present : s.transaction.isSome = true := by
        rw [hm.transaction]
        cases hs : g.marks with
        | nil => simp [hs] at mem
        | cons h t => rfl
      exact depUndoAt_check_dependencies (s' := s') plain present (hm.depUndo m mem) hcall
    · intro empty
      have htx : s.transaction = none := by rw [hm.transaction, empty]; rfl
      change s'.dependency_undo.val = []
      rw [undo htx]
      exact hm.outermost empty
  refine ⟨ht, he, ?_, ?_⟩
  · intro accepted
    have success := accepted ▸ hcall
    have dep := dep_ok hp.core.terms.store.terms.store hc.entry.1.2.2 success
    have literals := (plain_dependencies_literals plain hp.core.keys.tables hp.core.terms.store.terms.store
      hc.entry.1.2.2 hc.literals success).2.1
    have midClosed : DepClosed mid := by
      have closed := dep.2.2.2.2.1
      simp only [DepClosed, plain', Bool.false_eq_true, ↓reduceIte] at closed
      simp only [DepClosed, show mid.recording_deps = false from plain, Bool.false_eq_true, ↓reduceIte]
      rw [ht] at closed
      refine ⟨fun u x hu hx => ?_, closed.present, closed.tail⟩
      rcases closed.closed u x hu hx with pending | ⟨found, child⟩
      · exact .inl pending
      · exact .inr ⟨fun n hn => (declared_congr (inp := mid) views he).mp (found n hn), child⟩
    have lit := (RepStep.of_fields_string (fields_reverse fields) rfl).lit plain' literals
    have caches : RepCaches mid g := by
      refine ⟨hc.cached, hc.packageHolder, hc.baseHolder, ?_, hc.poolPhys,
        ⟨⟨hc.entry.1.1, plain, midClosed⟩, hc.entry.2⟩, lit, ?_, hc.constant⟩
      · intro st mem
        rcases hc.pool st mem with pool | ⟨tag, gen, hlive, le, hold, dom, all⟩
        · exact .inl pool
        · refine .inr ⟨tag, gen, hlive, le, hold, dom, fun reader ctx eligible num => ?_⟩
          cases eligible with
          | captured => exact all _ _ .captured num
          | queued hj => exact all _ _ (.queued hj) num
      · exact hc.fingerprints.mono ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
    have j : RepJobs mid k g := by
      refine ⟨fun job mem => ?_, hj.model.1, ?_⟩
      · have checked := hj.jobs job mem
        exact ⟨checked.row, checked.safe, checked.params, checked.dead, checked.known, checked.env, checked.closed⟩
      · intro i bounded
        obtain ⟨ent, index, checked, ⟨row, mem, slot, den⟩, body, mentions, spec, spelled⟩ := hj.model.2 i bounded
        refine ⟨ent, index, checked, ⟨row, mem, slot, den.mono grow⟩, ?_, mentions, ?_, ?_⟩
        · cases decl : ent.decl
          all_goals rw [decl] at body
          case' «axiom» _ u => cases u
          case' definition _ _ _ safety => cases safety
          case' «opaque» _ _ u => cases u
          all_goals simp only [JobBodyMatches] at body ⊢
          all_goals
            first
            | exact body
            | obtain ⟨e, he, read, kind⟩ := body; exact ⟨e, he, read.mono grow, kind⟩
        · intro text mem has
          exact (spec text mem has).trans ⟨fun ⟨nm, den, rest⟩ => ⟨nm, den.mono grow, rest⟩,
            fun ⟨nm, den, rest⟩ => ⟨nm, den.mono (show ArenasExtend mid s from ArenasExtend.refl s), rest⟩⟩
        · intro nm
          exact (spelled nm).trans ⟨fun ⟨text, h, read, slot, den⟩ => ⟨text, h, read, slot, den.mono grow⟩,
            fun ⟨text, h, read, slot, den⟩ =>
              ⟨text, h, read, slot, den.mono (show ArenasExtend mid s from ArenasExtend.refl s)⟩⟩
    refine ⟨?_, (show Rep mid k g ctr from ⟨failed, kf, live, rows, marks, caches, j⟩).of_repStep reframe⟩
    intro nm mem
    obtain ⟨n, den, reach⟩ := denotes_mentions_reach hden mem
    obtain ⟨raw, run⟩ := dep.2.2.2.2.2.1 n reach
    have slot := (env_get_rows hp.core.envRows n raw).mp (get_dependency_fields run).2
    obtain ⟨row, mem, named⟩ := hr.sound n raw slot
    have coord := hr.envRows.names n raw slot
    exact ⟨row, mem, DenotesName.functional (coord ▸ named.name) den⟩
  · intro _ _
    have extend := grow.trans (ArenasExtend.of_repFields fields)
    exact ⟨tf.trans failed, extend,
      g.rows, RepPhysFailed.of_repFields core fields, (RepRows.of_repFields rows fields).complete,
      RepMarks.of_repFields marks fields, RepCachesFailed.of_repFields (s := mid) ⟨hc.baseHolder, hc.constant⟩ fields⟩

/-- `parse.Input.check_universe_scope` updates only universe-scope memo tables while keeping
`s'.t = s.t` and `s'.env = s.env`, preserving `Rep` on both `Ok` and `Err`.
(Object-level `TermLevelsIn` is established at the checker boundary in `check_typed`, not from
the `expr_param_ok` memo fast path.) -/
theorem check_universe_scope_rep_frame {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {root nm : U32} {params : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr)
    (hcall : parse.Input.check_universe_scope s root params nm = .ok (r, s')) :
    s'.t = s.t ∧ s'.env = s.env ∧ Rep s' k g ctr := by
  have hs := check_universe_scope_repStep hrep.2.2.1.core.keys.tables hcall
  exact ⟨hs.fields.t, hs.fields.env, hrep.of_repStep hs⟩

/-- Deferred installation (`parse.Input.install`) for a safe constant (`Axiom false`,
`Definition .safe`, `Theorem`, `Opaque false`), chaining `reject_copy_name`, `has_root "_nested"`,
`taken`, `check_closed`, `check_dependencies`, `check_universe_scope`, `fingerprint_of`,
`validate_signature`, `insert_decl_arc`, and job queuing:
- on `.Ok ()`, appends one unchecked deferred `Entry` (matching `Model.Step.declareDeferred`)
  and preserves `Rep` and `ArenasExtend`;
- on `.Err _`, preserves `IndFailCore` (including `RepRowsForward`) before `transaction_result`. -/
theorem install_deferred_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {rawRow : env.Decl} {val : Option U32} {isThm fp : Bool}
    {d : Model.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hden : DenotesInstallInput s rawRow val isThm d)
    (hfp : fp = true → isThm = true)
    (hnotImm : ¬ Model.Immediate d)
    (hcall : parse.Input.install s rawRow val isThm fp = .ok (r, s')) :
    ArenasExtend s s' ∧
    (r = .Ok () →
      ∃ sp rs g',
        sp ⊆ Model.spelledNames ∧
        Model.RowsOf k.entries d rs ∧
        Rep s' { k with entries := k.entries ++ [⟨d, rs, false, sp⟩] } g' ctr) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s') := by
  sorry

/-- Immediate flagged single-row installation (`parse.Input.install`) for `Axiom true`,
`Definition .unsafe/.partial`, or `Opaque true`, chaining `reject_copy_name`, `has_root "_nested"`,
`taken`, `check_closed`, `check_uninterpreted_expr`, `validate_signature`, and `insert_decl`:
- on `.Ok ()`, appends one checked immediate `Entry` (matching `Model.Step.declareNow`, where
  `Model.Checks` is vacuous) and preserves `Rep` and `ArenasExtend`;
- on `.Err _`, preserves `IndFailCore`. -/
theorem install_immediate_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {rawRow : env.Decl} {val : Option U32} {isThm fp : Bool}
    {d : Model.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hden : DenotesInstallInput s rawRow val isThm d)
    (hfp : fp = true → isThm = true)
    (himm : Model.Immediate d)
    (hcall : parse.Input.install s rawRow val isThm fp = .ok (r, s')) :
    ArenasExtend s s' ∧
    (r = .Ok () →
      ∃ sp rs g',
        sp ⊆ Model.spelledNames ∧
        Model.RowsOf k.entries d rs ∧
        Model.Checks sp k.entries d rs ∧
        Rep s' { k with entries := k.entries ++ [⟨d, rs, true, sp⟩] } g' ctr) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s') := by
  sorry

/-- `declaration.Input.mutual_definition_block`: validates every member via `valid_expr` and
`into_decl` and installs a non-empty unsafe/partial mutual definition block with `checked = true`
(`Model.Step.declareNow` on `.mutualDefs`), preserving `ArenasExtend`, producing the denoted
`defs` and `Rep` on `Ok`, and preserving `IndFailCore` on `Err` (including when a handle is
unknown). -/
theorem mutual_definition_block_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {rawDefs : alloc.vec.Vec declaration.MutualDefinition} {rawSf : declaration.Safety}
    {sf : Model.Safety}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hsf : safetyOfRaw rawSf = sf)
    (hcall : declaration.Input.mutual_definition_block s rawDefs rawSf = .ok (r, s')) :
    ArenasExtend s s' ∧
    (r = .Ok () →
      ∃ defs sp rs g',
        List.Forall₂ (DenotesMutualDef s) rawDefs.val defs ∧
        sp ⊆ Model.spelledNames ∧
        Model.RowsOf k.entries (.mutualDefs defs sf) rs ∧
        Model.Checks sp k.entries (.mutualDefs defs sf) rs ∧
        Rep s' { k with entries := k.entries ++ [⟨.mutualDefs defs sf, rs, true, sp⟩] } g' ctr) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s') := by
  sorry

/-- `parse.Input.finish_package`: on `.Ok ()`, wraps-increments `s.count` and leaves all arenas,
environment, marks, and verdicts unchanged; on `.Err _`, returns `(res, s)` verbatim, preserving
`RepPhysFailed`, `IndFailCore`, and `Rep`. -/
theorem finish_package_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {res r' : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcall : parse.Input.finish_package s res = .ok (r', s')) :
    r' = res ∧
    (res = .Ok () → s' = { s with count := Std.Usize.wrapping_add s.count 1#usize }) ∧
    (∀ err, res = .Err err → s' = s) ∧
    s'.t = s.t ∧ s'.env = s.env ∧ s'.package_verdicts = s.package_verdicts ∧
    (∀ rows, RepPhysFailed s rows → RepPhysFailed s' rows) ∧
    (IndFailCore s₀ k g ctr s → IndFailCore s₀ k g ctr s') ∧
    (Rep s k g ctr → Rep s' k g ctr) := by
  unfold parse.Input.finish_package at hcall
  cases res with
  | Err e =>
    cases Result.ok_injective hcall
    exact ⟨rfl, (fun h => by cases h), (fun err he => by cases he; rfl), rfl, rfl, rfl,
      (fun rows hp => hp), (fun h => h), (fun h => h)⟩
  | Ok u =>
    cases u
    obtain ⟨i, hi, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    cases Result.ok_injective hi
    cases Result.ok_injective hcall
    have hs : RepStep s { s with count := Std.Usize.wrapping_add s.count 1#usize } :=
      RepStep.of_count _
    refine ⟨rfl, (fun _ => rfl), (fun err he => by cases he), rfl, rfl, rfl,
      (fun rows hp => hp.of_repFields hs.fields), ?_, (fun h => h.of_repStep hs)⟩
    rintro ⟨htf, hext, rows', hpf, hrf, hm, hcf⟩
    exact ⟨hs.fields.transaction_failed.trans htf,
      hext.trans (ArenasExtend.of_repFields hs.fields), rows',
      hpf.of_repFields hs.fields, hrf.of_repFields hs.fields, hm.of_repFields hs.fields,
      hcf.of_repFields hs.fields⟩

/-! ### Quotient declarations (`quotient.rs`) -/

/-- Quotient helper 1 (`quotient.check_eq`, `quotient.rs:255-282`): verifies by structural
α-equality (`Terms::same_structure`) that `eqInfo` and `eqCtor` match the canonical `Eq` schema at
universe `eu`, preserving `EnginePhysOK` and `TermsPrefix`. -/
theorem quotient_check_eq_sim {s : parse.Input} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {eq eu : U32} {eqInfo eqCtor : env.Decl}
    {eqNm uNm : Model.Name} {eqTy eqCtorTy : Model.Term} {eqCtorPs : List Model.Name}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (henv : ck.en.env = s.env)
    (heq : DenotesName s eq eqNm)
    (heu : DenotesLevel { s with t := ck.en.t } eu (.param uNm))
    (hinfoH : DeclHandlesIn ck.en.t eqInfo ∧ DeclNamesIn (arenaLen ck.en.env.names) eqInfo)
    (hctorH : DeclHandlesIn ck.en.t eqCtor ∧ DeclNamesIn (arenaLen ck.en.env.names) eqCtor)
    (hinfoTy : DenotesTerm { s with t := ck.en.t } eqInfo.ty eqTy)
    (hctorTy : DenotesTerm { s with t := ck.en.t } eqCtor.ty eqCtorTy)
    (hctorPs : List.Forall₂ (DenotesName s) eqCtor.params.val eqCtorPs)
    (hctorLevels : eqCtorTy.LevelsIn eqCtorPs)
    (hcall : quotient.check_eq ck eq eu eqInfo eqCtor = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    (r = .Ok () →
      eqTy = Model.expectedEqType eqNm ([uNm]) ∧
      ∀ ctorU, eqCtorPs = [ctorU] →
        eqCtorTy = Model.expectedEqReflType eqNm ([ctorU])) := by
  sorry

/-- Quotient helper 2 (`quotient.check_quotient_type`, `quotient.rs:287-340`): builds the canonical
schema type for `kind ∈ {"type", "ctor", "lift", "ind"}` over `(quot, mk, eq, u, v)` and checks
structural α-equality (`Terms::same_structure`) with `d.ty`, preserving `EnginePhysOK` and
`TermsPrefix` and establishing `Model.canonicalQuotTypeAt` on `.Ok ()`. -/
theorem quotient_check_quotient_type_sim {s : parse.Input} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {d : env.Decl} {kind : Str} {quot mk eq u v : U32}
    {qk : Model.QuotKind} {quotNm mkNm eqNm uNm vNm : Model.Name} {dTy : Model.Term}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (henv : ck.en.env = s.env)
    (hdH : DeclHandlesIn ck.en.t d ∧ DeclNamesIn (arenaLen ck.en.env.names) d)
    (hdTy : DenotesTerm { s with t := ck.en.t } d.ty dTy)
    (hquot : DenotesName s quot quotNm) (hmk : DenotesName s mk mkNm)
    (heq : qk = .lift → DenotesName s eq eqNm)
    (hu : DenotesLevel { s with t := ck.en.t } u (.param uNm))
    (hv : qk = .lift → DenotesLevel { s with t := ck.en.t } v (.param vNm))
    (hkind : strToUTF8? kind = some (match qk with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"))
    (hcall : quotient.check_quotient_type ck d kind quot mk eq u v = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    (r = .Ok () →
      dTy = Model.canonicalQuotTypeAt qk quotNm mkNm eqNm
        (if qk = .lift then [uNm, vNm] else [uNm])) := by
  sorry

/-- Quotient helper 3 (`quotient.check_primitive`, `quotient.rs:163-244`): verifies universe arity,
prerequisite `Quot`/`Quot.mk` kinds, canonical `Eq` shape (via `quotient_check_eq_sim`), and `d.ty`
(via `quotient_check_quotient_type_sim`) on a local default store at `Context::LIVE`, preserving
`Rep` on `Ok` and `IndFailCore` on `Err` with `s'.env = s.env` and `ArenasExtend s s'`. -/
theorem quotient_check_primitive_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {kind : Str} {quot mk : U32} {eq : Option U32}
    {sig : Model.Signature} {qk : Model.QuotKind} {quotNm mkNm : Model.Name}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr)
    (hsig : DenotesSig s d sig)
    (hdH : DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d)
    (hquot : DenotesName s quot quotNm) (hmk : DenotesName s mk mkNm)
    (heq : ∀ e, eq = some e → e.val < arenaLen s.env.names)
    (hkind : strToUTF8? kind = some (match qk with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"))
    (hcall : quotient.check_primitive s d kind quot mk eq = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧
    (r = .Ok () →
      Rep s' k g ctr ∧
      sig.params.length = Model.quotArity qk ∧
      (∀ e eqNm, eq = some e → DenotesName s e eqNm →
        Model.HasCanonicalEqAt eqNm (Model.logical k.entries) ∧
        sig.type = Model.canonicalQuotTypeAt qk quotNm mkNm eqNm sig.params)) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s') := by
  sorry

/-- Immediate quotient declaration (`quotient.declare`, all four kinds `.type`, `.ctor`, `.lift`,
`.ind`): chains `check_closed`, `primitive_name`, `prerequisite`, `quotient_check_primitive_sim`,
`check_quotient_member`, `builtins::validate`, and `insert_decl` to establish `Model.RowsOf` and
`Model.Checks` (`Model.Step.declareNow`) on `Ok`, and `IndFailCore` on `Err`. Proof route:
`Check.quotient_declare_sound` (`Check/QuotientDeclareSound`) and `HostBridge.constCheckEv_of_derives`. -/
theorem quotient_declare_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {rawRow : env.Decl} {kindStr : Str} {sig : Model.Signature} {qk : Model.QuotKind}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hsig : DenotesSig s rawRow sig)
    (hnodup : rawRow.params.val.Nodup)
    (hrowKind : rawRow.kind = .Quot (match qk with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"))
    (hrowSafe : rawRow.unsafe_ = false ∧ rawRow.«partial» = false)
    (hkind : strToUTF8? kindStr = some (match qk with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"))
    (hcall : quotient.declare s rawRow kindStr = .ok (r, s')) :
    ArenasExtend s s' ∧
    (r = .Ok () →
      sig.name = Model.quotName qk ∧
      ∃ sp rs g',
        sp ⊆ Model.spelledNames ∧
        Model.RowsOf k.entries (.quotient sig qk) rs ∧
        Model.Checks sp k.entries (.quotient sig qk) rs ∧
        Rep s' { k with entries := k.entries ++ [⟨.quotient sig qk, rs, true, sp⟩] } g' ctr) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s') := by
  sorry

end Layered.Stateful
