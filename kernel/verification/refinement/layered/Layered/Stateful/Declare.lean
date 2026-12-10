import Layered.Check.EnvGrow
import Layered.Check.EnvInsert
import Layered.Check.Fingerprints
import Layered.Check.InputShape
import Layered.Check.InstallDecls
import Layered.Check.InstallUninterpreted
import Layered.Check.RecordedStore
import Layered.Check.SpellTrack
import Layered.Check.StageTrack
import Layered.Check.Unwind
import Layered.Check.ValidateAll
import Layered.Session.Spelling
import Layered.Stateful.Rep
import Model.Reserved
import Model.Restrict
import Layered.Stateful.Query
import Layered.Check.AddTypedFlat
import Layered.Check.IntoDecl
import Layered.Stateful.RepStep
import Layered.Stateful.EqualSound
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
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check Layered.Session Layered.Sim Layered.Nbe Layered.Nbe.Physical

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
        (lt_arenaLen_of_cell hp.terms.store.terms.store.packed hx)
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

private theorem redeclRow {s : parse.Input} {k : Model.K} {g : RepGhost}
    (hr : RepRows s k g) (keys : NameKeysOK s.env) {n : U32} {d : env.Decl}
    (read : lookupDeclInMap s.env.decls n = .ok (some d)) :
    g.rows n = some d ∧ ∃ r, Model.findRow k.entries r.name = some r ∧ DenotesRow s d r := by
  have actual := hr.envRows.map n
  rw [read] at actual
  have row := (Result.ok_injective actual).symm
  refine ⟨row, ?_⟩
  obtain ⟨r, mem, den⟩ := hr.sound n d row
  cases hit : Model.findRow k.entries r.name with
  | none =>
    unfold Model.findRow at hit
    have no := List.find?_eq_none.mp hit r mem
    simp at no
  | some found =>
    have foundHit := hit
    unfold Model.findRow at foundHit
    have equalNames : (found.name == r.name) = true := List.find?_some (p := fun row : Model.Row => row.name == r.name) foundHit
    have eqName := beq_iff_eq.mp equalNames
    obtain ⟨slot, raw, slotEq, dRaw⟩ := hr.complete found (List.mem_of_find?_eq_some foundHit)
    have dName : DenotesName s raw.name r.name := eqName ▸ dRaw.name
    have same := DenotesName.inj keys dName den.name
    have slotSame := (hr.envRows.names slot raw slotEq).symm.trans (same.trans (hr.envRows.names n d row))
    subst slot
    rw [row] at slotEq
    cases slotEq
    exact ⟨found, by rw [eqName]; exact hit, dRaw⟩

private theorem redeclSigFunctional {s : parse.Input} {d : env.Decl} {a b : Model.Signature}
    (wa : DenotesSig s d a) (wb : DenotesSig s d b) : a = b := by
  have params {xs : List U32} {as_ bs : List Model.Name}
      (x : List.Forall₂ (DenotesName s) xs as_) (y : List.Forall₂ (DenotesName s) xs bs) : as_ = bs := by
    induction x generalizing bs with
    | nil => cases y; rfl
    | cons h ht ih => cases y with | cons h' ht' => rw [DenotesName.functional h h', ih ht']
  cases a; cases b
  cases DenotesName.functional wa.1 wb.1
  cases params wa.2.1 wb.2.1
  cases DenotesTerm.functional wa.2.2 wb.2.2
  rfl

private theorem redeclSignature {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPhysFailed s rows) {raw : declaration.Signature} {d : env.Decl} {r : Model.Row}
    {eq eq' : declaration.identical.Equal} (den : DenotesRow s d r)
    (default : declaration.identical.Equal.Insts.CoreDefaultDefault.default = .ok eq)
    (run : declaration.identical.Equal.signature eq s raw d = .ok (true, eq')) :
    EqualInv s.t eq' ∧ DenotesDeclSig s raw ⟨r.name, r.params, r.type⟩ := by
  obtain ⟨valid, _, _, transfer⟩ := equal_signature_sound hp (equal_default_inv default) run
  exact ⟨valid, transfer _ ⟨den.name, den.params, den.type⟩⟩

private theorem redeclBody {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPhysFailed s rows) {eq eq' : declaration.identical.Equal} {v old : U32} {tm : Model.Term}
    (hi : EqualInv s.t eq) (den : DenotesTerm s old tm)
    (run : declaration.identical.Equal.expr eq s.t v old = .ok (true, eq')) : DenotesTerm s v tm := by
  obtain ⟨inv, _, _, pair⟩ := equal_expr_sound hp.terms.levels.mem hp.terms.store.terms.store hi run
  exact inv.denotesTerm den _ pair

private def redeclSig (r : Model.Row) : Model.Signature := ⟨r.name, r.params, r.type⟩

private theorem redeclAxiom {s : parse.Input} {es : List Model.Entry} {old : env.Decl} {r : Model.Row}
    {raw : declaration.Signature} {flag : Bool} (den : DenotesRow s old r)
    (sig : DenotesDeclSig s raw (redeclSig r)) (found : Model.findRow es r.name = some r)
    (shape : old.kind = .Axiom) (safety : old.unsafe_ = flag) (total : old.partial = false) :
    ∃ d, DenotesDeclaration s (.Axiom raw flag) d ∧ Model.Identical es d := by
  have kind := den.kind
  rw [shape] at kind
  have rowKind : r.kind = .axiom := by cases h : r.kind <;> simp_all only [DenotesKind]
  exact ⟨.axiom (redeclSig r) flag, ⟨sig, rfl⟩, r.name, r, rfl, found,
    ⟨rfl, rfl, rfl⟩, rowKind, den.unsafeEq.symm.trans safety, den.partialEq.symm.trans total⟩

private theorem redeclDefinition {s : parse.Input} {es : List Model.Entry} {rows : U32 → Option env.Decl}
    {old : env.Decl} {r : Model.Row} {raw : declaration.Signature} {v oldV : U32}
    {hints oldHints : env.Hints} {sf : declaration.Safety} {eq eq' : declaration.identical.Equal}
    (hp : RepPhysFailed s rows) (hi : EqualInv s.t eq) (den : DenotesRow s old r)
    (sig : DenotesDeclSig s raw (redeclSig r)) (found : Model.findRow es r.name = some r)
    (shape : old.kind = .Definition oldV oldHints)
    (safety : old.unsafe_ = (safetyOfRaw sf == .unsafe)) (total : old.partial = (safetyOfRaw sf == .partial))
    (hh : declaration.identical.hints_equal hints oldHints = .ok true)
    (compared : declaration.identical.Equal.expr eq s.t v oldV = .ok (true, eq')) :
    ∃ d, DenotesDeclaration s (.Definition raw v hints sf) d ∧ Model.Identical es d := by
  have kind := den.kind
  rw [shape] at kind
  cases hr : r.kind <;> simp only [hr, DenotesKind] at kind
  case definition val oldH =>
    have read := redeclBody hp hi kind.1 compared
    have hint := (hints_equal_sound hh).trans kind.2
    exact ⟨.definition (redeclSig r) val oldH (safetyOfRaw sf), ⟨sig, read, hint, rfl⟩,
      r.name, r, rfl, found, ⟨rfl, rfl, rfl⟩, hr, den.unsafeEq.symm.trans safety, den.partialEq.symm.trans total⟩

private theorem redeclOpaqueKind {s : parse.Input} {old : env.Decl} {r : Model.Row}
    (den : DenotesRow s old r) (shape : old.kind = .Opaque) : r.kind = .opaque := by
  have kind := den.kind
  rw [shape] at kind
  cases h : r.kind <;> simp_all only [DenotesKind]

private theorem redeclTheorem {s : parse.Input} {es : List Model.Entry} {old : env.Decl} {r : Model.Row}
    {raw : declaration.Signature} {v : U32} {tm : Model.Term}
    (den : DenotesRow s old r) (sig : DenotesDeclSig s raw (redeclSig r))
    (found : Model.findRow es r.name = some r) (shape : old.kind = .Opaque)
    (safety : old.unsafe_ = false) (total : old.partial = false) (body : DenotesTerm s v tm)
    (member : ∃ e ∈ es, ∃ sig tm, e.decl = .theorem sig tm ∧ DenotesSig s old sig) :
    ∃ d, DenotesDeclaration s (.Theorem raw v) d ∧ Model.Identical es d := by
  obtain ⟨e, mem, sig0, tm0, ed, sigDen⟩ := member
  have eq : sig0 = redeclSig r := redeclSigFunctional sigDen ⟨den.name, den.params, den.type⟩
  exact ⟨.theorem (redeclSig r) tm, ⟨sig, body⟩, r.name, r, rfl, found,
    ⟨rfl, rfl, rfl⟩, redeclOpaqueKind den shape, den.unsafeEq.symm.trans safety,
    den.partialEq.symm.trans total, e, mem, tm0, eq ▸ ed⟩

private theorem redeclOpaque {s : parse.Input} {es : List Model.Entry} {rows : U32 → Option env.Decl}
    {old : env.Decl} {r : Model.Row} {raw : declaration.Signature} {v oldV : U32} {flag : Bool}
    {eq eq' : declaration.identical.Equal} (hp : RepPhysFailed s rows) (hi : EqualInv s.t eq)
    (den : DenotesRow s old r) (sig : DenotesDeclSig s raw (redeclSig r))
    (found : Model.findRow es r.name = some r) (shape : old.kind = .Opaque)
    (safety : old.unsafe_ = flag) (total : old.partial = false)
    (member : ∃ e ∈ es, ∃ sig tm u, e.decl = .opaque sig tm u ∧
      DenotesSig s old sig ∧ DenotesTerm s oldV tm ∧ old.unsafe_ = u)
    (compared : declaration.identical.Equal.expr eq s.t v oldV = .ok (true, eq')) :
    ∃ d, DenotesDeclaration s (.Opaque raw v flag) d ∧ Model.Identical es d := by
  obtain ⟨e, mem, sig0, tm, u, ed, sigDen, body, uEq⟩ := member
  have eq : sig0 = redeclSig r := redeclSigFunctional sigDen ⟨den.name, den.params, den.type⟩
  have flagEq : u = flag := uEq.symm.trans safety
  exact ⟨.opaque (redeclSig r) tm flag, ⟨sig, redeclBody hp hi body compared, rfl⟩, r.name, r, rfl, found,
    ⟨rfl, rfl, rfl⟩, redeclOpaqueKind den shape, den.unsafeEq.symm.trans safety,
    den.partialEq.symm.trans total, e, mem, eq ▸ flagEq ▸ ed⟩

private theorem redeclQuotient {s : parse.Input} {es : List Model.Entry} {old : env.Decl} {r : Model.Row}
    {raw : declaration.Signature} {k : declaration.QuotientKind} {stored : String} {text : Str}
    (den : DenotesRow s old r) (sig : DenotesDeclSig s raw (redeclSig r))
    (found : Model.findRow es r.name = some r) (shape : old.kind = .Quot stored)
    (safety : old.unsafe_ = false) (total : old.partial = false)
    (asStr : declaration.QuotientKind.as_str k = .ok text)
    (same : alloc.string.String.Insts.CoreCmpPartialEqStr.eq stored text = .ok true) :
    ∃ d, DenotesDeclaration s (.Quotient raw k) d ∧ Model.Identical es d := by
  unfold alloc.string.String.Insts.CoreCmpPartialEqStr.eq at same
  obtain ⟨encoded, storedBytes, verdict⟩ := bind_eq_ok same
  have cmp : encoded = text := decide_eq_true_eq.mp (Result.ok_injective verdict)
  have parsed : quotKindOfStr? stored = some (quotKindOfRaw k) := by
    have parseSame {str : String} (bound : str.toByteArray.size ≤ U32.max)
        (textEq : text = toStr str) : stored = str :=
      strOfString_inj bound (by rwa [cmp, textEq] at storedBytes) (strOfString_toStr bound)
    cases k <;> have textEq := (Result.ok_injective asStr).symm <;>
      rw [parseSame (lit_fits _ (by decide)) textEq] <;> rfl
  have kind := den.kind
  rw [shape] at kind
  cases hr : r.kind <;> simp only [hr, DenotesKind] at kind
  case quotient qk fam eqName =>
    have hk : qk = quotKindOfRaw k := Option.some.inj (kind.symm.trans parsed)
    exact ⟨.quotient (redeclSig r) qk, ⟨sig, hk.symm⟩, r.name, r, rfl, found,
      ⟨rfl, rfl, rfl⟩, ⟨fam, eqName, hr⟩, den.unsafeEq.symm.trans safety, den.partialEq.symm.trans total⟩

private theorem fingerprints_accepted_value {T E F : Type} {fn : core.ops.function.FnOnce F T Bool}
    {r : core.result.Result T E} {f : F} (h : core.result.Result.is_ok_and fn r f = .ok true) :
    ∃ x, r = .Ok x := by
  cases r with
  | Ok x => exact ⟨x, rfl⟩
  | Err _ => cases Result.ok_injective h

private theorem redeclTheoremBody {s : parse.Input} {es : List Model.Entry} {rows : U32 → Option env.Decl}
    {old : env.Decl} {r : Model.Row} {raw : declaration.Signature} {v oldV : U32}
    {eq eq' : declaration.identical.Equal} (hp : RepPhysFailed s rows) (hi : EqualInv s.t eq)
    (den : DenotesRow s old r) (sig : DenotesDeclSig s raw (redeclSig r))
    (found : Model.findRow es r.name = some r) (shape : old.kind = .Opaque)
    (safety : old.unsafe_ = false) (total : old.partial = false)
    (member : ∃ e ∈ es, ∃ sig tm, e.decl = .theorem sig tm ∧ DenotesSig s old sig ∧ DenotesTerm s oldV tm)
    (compared : declaration.identical.Equal.expr eq s.t v oldV = .ok (true, eq')) :
    ∃ d, DenotesDeclaration s (.Theorem raw v) d ∧ Model.Identical es d := by
  obtain ⟨entry, mem, named, tm, declared, valid, body⟩ := member
  exact redeclTheorem den sig found shape safety total (redeclBody hp hi body compared)
    ⟨entry, mem, named, tm, declared, valid⟩

private theorem redeclTheoremFingerprint {s : parse.Input} {es : List Model.Entry} {rows : U32 → Option env.Decl}
    {old : env.Decl} {r : Model.Row} {raw : declaration.Signature} {v : U32}
    {fp fp' : declaration.identical.Fingerprints} {rFP : core.result.Result U128 (error_ast.Error error.Diagnostic)}
    {functor : Type} {fn : core.ops.function.FnOnce functor U128 Bool} {arg : functor}
    (hp : RepPhysFailed s rows) (den : DenotesRow s old r) (sig : DenotesDeclSig s raw (redeclSig r))
    (found : Model.findRow es r.name = some r) (shape : old.kind = .Opaque)
    (safety : old.unsafe_ = false) (total : old.partial = false)
    (member : ∃ e ∈ es, ∃ sig tm, e.decl = .theorem sig tm ∧ DenotesSig s old sig)
    (fresh : declaration.identical.Fingerprints.Insts.CoreDefaultDefault.default = .ok fp)
    (read : declaration.identical.Fingerprints.expr fp s v = .ok (rFP, fp'))
    (accept : core.result.Result.is_ok_and fn rFP arg = .ok true) :
    ∃ d, DenotesDeclaration s (.Theorem raw v) d ∧ Model.Identical es d := by
  obtain ⟨value, rfl⟩ := fingerprints_accepted_value accept
  obtain ⟨tm, body⟩ := fingerprints_expr_denotes hp fresh read
  exact redeclTheorem den sig found shape safety total body member

private theorem redecl_unsafe_flag {sf : declaration.Safety} {flag : Bool}
    (off : sf ≠ .Unsafe) (eq : flag = false) : flag = (safetyOfRaw sf == .unsafe) := by
  cases sf <;> first | exact eq | exact (off rfl).elim

private theorem redecl_partial_flag {sf : declaration.Safety} {flag : Bool}
    (off : sf ≠ .Partial) (eq : flag = false) : flag = (safetyOfRaw sf == .partial) := by
  cases sf <;> first | exact eq | exact (off rfl).elim

set_option maxHeartbeats 1500000 in
-- The dispatch normalizes the extracted guards for five single-row kinds.
/-- `identical_redeclaration` reads `s` without mutating it; returning `.Ok true` establishes both
that `raw` denotes a `Model.Decl` (every compared handle is verified in `s.t` / `s.env` by
`Equal::expr` or `Fingerprints::expr`) and `Model.Identical k.entries d` via `RepRows` +
`DeclIdentityOK` + `FingerprintsValidFor`. -/
theorem identical_redeclaration_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration}
    (hrep : Rep s k g ctr)
    (hcall : declaration.identical.Input.identical_redeclaration s raw = .ok (.Ok true)) :
    ∃ d, DenotesDeclaration s raw d ∧ Model.Identical k.entries d := by
  have h := hcall
  have rep := hrep
  have ⟨_, _, hp, hr, _⟩ := rep
  rw [declaration.identical.Input.identical_redeclaration.eq_def] at h
  cases raw
  case Inductive block =>
    obtain ⟨types, den, identical⟩ := identical_block_sound rep h
    refine ⟨.inductive block.params.val types, ⟨rfl, ?_⟩, identical⟩
    apply den.imp
    intro raw model den
    refine ⟨⟨den.1, den.2.1, den.2.2.1⟩, den.2.2.2.1, ?_, den.2.2.2.2.2⟩
    exact den.2.2.2.2.1.imp fun _ _ c => ⟨⟨c.1, c.2.1, c.2.2.1⟩, c.2.2.2⟩
  case MutualDefinitions defs sf =>
    obtain ⟨model, den, identical⟩ := identical_mutual_definitions_sound rep h
    cases sf <;> refine ⟨.mutualDefs model (safetyOfRaw _), ⟨?_, rfl⟩, identical⟩
    all_goals
      simpa only [alloc.vec.Vec.deref, Slice.from_val] using
        (den.imp (fun _ _ m => (show DenotesMutualDef s _ _ from ⟨⟨m.1, m.2.1, m.2.2.1⟩, m.2.2.2⟩)))
  all_goals
    simp only [env.Environment.impl.decls, lift, alloc.sync.Arc.deref, bind_ok] at h
    peel h as ⟨entry, looked⟩
    cases entry with
    | none => cases Result.ok_injective h
    | some old =>
      have data_ := redeclRow hr hp.core.keys looked
      obtain ⟨row, r, found, den⟩ := data_
      peel h as ⟨eq, created⟩
      peel h as ⟨pair, compared⟩
      obtain ⟨sameSig, eq'⟩ := pair
      have identity := hr.identityOK _ old row
      have kind := den.kind
      have flag : sameSig = true := by
        by_contra off
        simp only [Aeneas.Std.uncurry_apply_pair, off, ↓reduceIte, bind_ok, Bool.false_eq_true] at h
        unwind h
        cases Result.ok_injective h
      subst sameSig
      obtain ⟨inv, submitted⟩ := redeclSignature hp.core den created compared
      simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte, core.option.Option.as_deref,
        core.ops.deref.DerefArc, core.option.Option.map, bind_ok] at h
      obtain ⟨step, check, h⟩ := bind_eq_ok h
      first
      | have accepted : step = true := by
          by_contra off
          simp only [Aeneas.Std.uncurry_apply_pair, off, ↓reduceIte] at h
          unwind h
          cases Result.ok_injective h
      | obtain ⟨_, same⟩ := step
        have accepted : same = true := by
          by_contra off
          simp only [Aeneas.Std.uncurry_apply_pair, off, ↓reduceIte] at h
          unwind h
          cases Result.ok_injective h
      rw [accepted] at check
      clear h
      unwind check
      all_goals simp_all only [alloc.sync.Arc.deref, Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, reduceCtorEq,
        decide_eq_true_eq, not_false_eq_true, and_true, true_and, and_false]
      all_goals try (obtain ⟨sigEq, verdict⟩ := check; cases sigEq; cases verdict)
      all_goals try subst_vars
      all_goals first
      | exact redeclAxiom den submitted found (by assumption) (by first | rfl | assumption)
          (Bool.eq_false_of_not_eq_true (by assumption))
      | exact redeclDefinition hp.core inv den submitted found (by assumption)
          (by first | assumption | exact redecl_unsafe_flag (by assumption) (by assumption))
          (by first | assumption | exact redecl_partial_flag (by assumption) (by assumption))
          (by assumption) (by assumption)
      | exact redeclOpaque hp.core inv den submitted found (by assumption) (by first | rfl | assumption)
          (Bool.eq_false_of_not_eq_true (by assumption)) identity (by assumption)
      | exact redeclTheoremBody hp.core inv den submitted found (by assumption)
          (Bool.eq_false_of_not_eq_true (by assumption)) (Bool.eq_false_of_not_eq_true (by assumption))
          identity (by assumption)
      | exact redeclTheoremFingerprint hp.core den submitted found (by assumption)
          (Bool.eq_false_of_not_eq_true (by assumption)) (Bool.eq_false_of_not_eq_true (by assumption))
          identity (by assumption) (by assumption) check
      | exact redeclQuotient den submitted found (by assumption) (Bool.eq_false_of_not_eq_true (by assumption))
          (Bool.eq_false_of_not_eq_true (by assumption)) (by assumption) (by assumption)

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

private theorem insert_if_absent_flat {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K}
    {SH : storage.StableHash K} {C : core.clone.Clone K} {P : storage.PageRecord (K × V)}
    {m m' : storage.Map K V} {key : K} {value : V} {wrote : Bool}
    (call : storage.Map.insert_if_absent H E SH C P m key value = .ok (wrote, m')) :
    m'.flat = m.flat := by
  unfold storage.Map.insert_if_absent at call
  obtain ⟨step, run, call⟩ := bind_eq_ok call
  cases step with
  | inl _ =>
    peel call as ⟨present, _found⟩
    cases present with
    | true =>
      cases Result.ok_injective call
      rfl
    | false =>
      obtain ⟨_, ins, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact map_insert_flat ins
  | inr out =>
    obtain ⟨_, _⟩ := out
    cases Result.ok_injective call
    cases flat : m.flat
    · cases undo : m.undo
      · simp only [flat, undo, core.option.Option.is_none] at run
        obtain ⟨⟨entry, back⟩, _, run⟩ := bind_eq_ok run
        cases entry with
        | Occupied _ => cases Result.ok_injective run; rfl
        | Vacant _ =>
          obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
          cases Result.ok_injective run
          rfl
      · simp only [flat, undo, core.option.Option.is_none] at run
        cases Result.ok_injective run
    · simp only [flat, core.option.Option.is_none] at run
      cases Result.ok_injective run

private theorem env_insert_backing {a b : env.Environment} {d : env.Decl}
    (plain : a.written = none)
    (call : env.Environment.insert a d = .ok (.Ok (), b)) :
    b.decls.flat = a.decls.flat ∧ b.decls_ledger.holders = a.decls_ledger.holders ∧
      b.names_ledger = a.names_ledger ∧ b.saved_decls_undo = a.saved_decls_undo ∧
      b.compact_name_intern = a.compact_name_intern ∧ b.written = none := by
  let Keep (x : env.Environment) :=
    x.decls.flat = a.decls.flat ∧ x.decls_ledger.holders = a.decls_ledger.holders ∧
      x.names_ledger = a.names_ledger ∧ x.saved_decls_undo = a.saved_decls_undo ∧
      x.compact_name_intern = a.compact_name_intern ∧ x.written = none
  change Keep b
  have putBack {out : env.Environment}
      (put : env.Environment.put { a with checking_cache := none } d = .ok out) :
      Keep out := by
    unfold env.Environment.put at put
    simp only [plain, lift, alloc.sync.Arc.deref, bind_ok] at put
    obtain ⟨⟨m, back⟩, borrow, put⟩ := bind_eq_ok put
    obtain ⟨m', ins, put⟩ := bind_eq_ok put
    cases Result.ok_injective put
    obtain ⟨before, after, -, -⟩ := decls_mut_back borrow m'
    obtain ⟨holders, ledger, undo, compact, written⟩ := decls_mut_back_fields borrow m'
    exact ⟨by rw [after, map_insert_flat ins, before], holders, ledger, undo, compact, written⟩
  unfold env.Environment.insert env.Environment.insert_arc at call
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, bind_ok] at call
  by_cases anon : d.name = 0#u32
  · rw [ite_eq_left anon] at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases (Prod.mk.inj (Result.ok_injective call)).1
  rw [ite_eq_right anon] at call
  obtain ⟨held, _, call⟩ := bind_eq_ok call
  obtain ⟨step, choose, call⟩ := bind_eq_ok call
  have running : match step with
      | .inl out => out = a
      | .inr out => out.1 = .Ok () → Keep out.2 := by
    cases held with
    | true =>
      cases Result.ok_injective choose
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at choose
      obtain ⟨path, select, choose⟩ := bind_eq_ok choose
      have keepsPath : match path with
          | .inl map => map = a.decls
          | .inr out => out.1 = .Ok () → Keep out.2 := by
        simp only [plain, core.option.Option.is_none] at select
        obtain ⟨⟨opened, back⟩, borrow, select⟩ := bind_eq_ok select
        rcases arcGetMutLaw a.decls opened back borrow with ⟨rfl, restore⟩ | ⟨rfl, restore⟩
        · cases Result.ok_injective select
          exact restore
        · obtain ⟨⟨added, m⟩, ins, select⟩ := bind_eq_ok select
          cases added with
          | true =>
            obtain ⟨⟨_, _⟩, _, select⟩ := bind_eq_ok select
            have eq := Result.ok_injective select
            subst path
            intro _
            exact ⟨by change (back (some m)).flat = a.decls.flat
                      rw [restore, insert_if_absent_flat ins], rfl, rfl, rfl, rfl, rfl⟩
          | false =>
            iterate 6 obtain ⟨_, _, select⟩ := bind_eq_ok select
            have eq := Result.ok_injective select
            subst path
            intro no
            change core.result.Result.Err _ = core.result.Result.Ok () at no
            cases no
      cases path with
      | inl m => cases Result.ok_injective choose; cases keepsPath; rfl
      | inr out => cases Result.ok_injective choose; exact keepsPath
  cases step with
  | inl input =>
    rw [show input = a from running] at call
    peel call as ⟨present, _lookup⟩
    cases present with
    | true =>
      simp only [↓reduceIte] at call
      unwind call
      cases (Prod.mk.inj (Result.ok_injective call)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at call
      peel call as ⟨out, put⟩
      cases Result.ok_injective call
      exact putBack put
  | inr out =>
    cases Result.ok_injective call
    exact running rfl


private theorem install_phys_frame {s s' : parse.Input} {rows : U32 → Option env.Decl} {d : env.Decl}
    (phys : RepPhys s rows) (plain : s.env.written = none)
    (namesOK : DeclNamesIn (arenaLen s.env.names) d) (handlesOK : DeclHandlesIn s.t d)
    (ordinary : plainKind d.kind) (admissible : RowOK s.t s.env d)
    (call : parse.Input.insert_decl s d = .ok (.Ok (), s')) :
    let rows' := Function.update rows d.name (some d)
    RepPhys s' rows' ∧ ArenasExtend s s' ∧ rows d.name = none := by
  intro rows'
  have ins := insert_decl_env call
  obtain ⟨record, progress⟩ := insert_decl_frame call
  have terms : s'.t = s.t := by rw [record]
  have deps : s'.dependencies = s.dependencies := by rw [record]
  obtain ⟨absent, table, names, nameMap, keys, intern⟩ := env_insert_rows phys.core.envRows ins
  obtain ⟨flat, holders, ledger, undo, compact, _⟩ := env_insert_backing plain ins
  have origin {n x} (hit : rows' n = some x) : x = d ∨ rows n = some x := by
    change Function.update rows d.name (some d) n = some x at hit
    by_cases atNew : n = d.name
    · subst n
      simp only [Function.update_self, Option.some.injEq] at hit
      exact .inl hit.symm
    · rw [Function.update_of_ne atNew] at hit
      exact .inr hit
  have notSpecial : ∀ q, d.kind ≠ .Quot q := by
    intro q eq
    rw [eq] at ordinary
    exact ordinary
  have core : RepPhysFailed s' rows' := by
    refine ⟨table, NameKeysOK.congr_names phys.core.keys names nameMap keys intern,
      terms.symm ▸ phys.core.terms, ?_, ?_, ?_, ?_, ?_, terms.symm ▸ phys.core.freshBase,
      compact.symm ▸ phys.core.compactNone, ?_, deps.symm ▸ phys.core.depsTail⟩
    · rw [terms, names]
      exact phys.core.termNames
    · rw [names]
      intro n x hit
      rcases origin hit with rfl | old
      · exact namesOK
      · exact phys.core.envNames n x old
    · rw [terms]
      intro n x hit
      rcases origin hit with rfl | old
      · exact handlesOK
      · exact phys.core.envHandles n x old
    · intro n x q hit kind
      rcases origin hit with rfl | old
      · exact (notSpecial q kind).elim
      · exact phys.core.quotValid n x q old kind
    · unfold InputUnpacked
      rw [terms, names, nameMap, keys, intern, flat]
      exact phys.core.unpacked
    · simpa only [Unleased, terms, names, keys, holders, ledger, undo] using phys.core.unleased
  have grow : ArenasExtend s s' := arenasExtend_of_prefix_wf phys.core core (terms.symm ▸ Layered.Check.TermsPrefix.refl s.t)
    ⟨by rw [names], by rw [keys]⟩
  refine ⟨⟨core, ?_, terms.symm ▸ phys.live.insert ins admissible⟩, grow, absent⟩
  intro n x hit partial_
  rw [table.map] at hit
  rcases origin (Result.ok_injective hit) with rfl | old
  · exact ordinary
  · exact phys.partialShape n x (by rw [phys.core.envRows.map, old]) partial_


private theorem install_marks_frame {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} (hm : RepMarks s k g ctr) (table : EnvRows s.env g.rows)
    (call : parse.Input.insert_decl s d = .ok (.Ok (), s')) (entry : Model.Entry) :
    RepMarks s' { k with entries := k.entries ++ [entry] }
      { g with rows := Function.update g.rows d.name (some d) } ctr := by
  have ins := insert_decl_env call
  obtain ⟨record, _⟩ := insert_decl_frame call
  obtain ⟨_, _, names, _, keys, _⟩ := env_insert_rows table ins
  have hp := hm.model.append [entry]
  refine ⟨hm.mark, hm.views.congr (by rw [record]) (by rw [record]), ?_, ?_, hm.parents, hm.owners,
    env_insert_journaled hm.journaled ins, ?_, ?_, fun m mem => ?_, fun empty => ?_, hm.depUndoDesc,
    hm.outermostUndo, fun m mem => ?_, ⟨hp.lenEq, hp.markBounds, hp.markDesc, hp.markRows, hp.markChecked⟩⟩
  · rw [record]
    exact hm.readers
  · rw [record]
    exact hm.transaction
  · obtain ⟨past, tail⟩ := List.pairwise_append.mp hm.chain
    apply List.pairwise_append.mpr
    refine ⟨past, List.pairwise_singleton _ _, fun t member x hx => ?_⟩
    rw [List.mem_singleton] at hx
    subst x
    have eq : s'.t = s.t := by rw [record]
    exact eq.symm ▸ tail.2 t member s.t (List.mem_singleton_self _)
  · obtain ⟨past, tail⟩ := List.pairwise_append.mp hm.nameChain
    apply List.pairwise_append.mpr
    refine ⟨past, List.pairwise_singleton _ _, fun v member x hx => ?_⟩
    rw [List.mem_singleton] at hx
    subst x
    unfold NamesPrefix
    rw [names, keys]
    exact tail.2 v member s.env (List.mem_singleton_self _)
  · unfold DepUndoAt
    rw [record]
    exact hm.depUndo m mem
  · rw [record]
    exact hm.outermost empty
  · rw [record]
    exact hm.constant m mem

private theorem install_context_frame {s s' : parse.Input} {rows : U32 → Option env.Decl} {d : env.Decl}
    (phys : RepPhysFailed s rows) (cache : CachedContextOK s) {marks : Nat} (views : ViewsIdle s marks)
    (call : parse.Input.insert_decl s d = .ok (.Ok (), s')) : CachedContextOK s' := by
  have localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.local = Result.ok 0#usize := views.localMap.1
  have track := CacheTrack.start cache (SpellingRouteTotal.idle views.current localLen)
    (NameMapTotal.of_unpacked phys.unpacked.2.2.2.2.2.2.2.2.2.2.2.1) phys.envRows phys.keys.tables
  have arcCall : parse.Input.insert_decl_arc s (alloc.sync.Arc.new d) = .ok (.Ok (), s') := by
    unfold parse.Input.insert_decl at call
    simpa only [lift, bind_ok] using call
  obtain ⟨_, tracked, _⟩ := track.insert_decl_arc arcCall
  exact tracked.cached


private theorem declaration_identity_insert
    {s s' : parse.Input} {rows rows' : U32 → Option env.Decl} (views : s'.views = s.views)
    (table : EnvRows s.env rows) (table' : EnvRows s'.env rows')
    (keep : ∀ n d, rows n = some d → rows' n = some d) {n : U32} {di : parse.DeclarationIdentity}
    (read : parse.views.Input.declaration_identity s n = .ok (some di)) :
    parse.views.Input.declaration_identity s' n = .ok (some di) := by
  unfold parse.views.Input.declaration_identity at read ⊢
  rw [views]
  obtain ⟨entry, ownerRead, read⟩ := bind_eq_ok read
  rw [ownerRead, bind_ok]
  cases entry with
  | some _ => exact read
  | none =>
    obtain ⟨owner, foundOwner, read⟩ := bind_eq_ok read
    simp only [foundOwner, bind_ok]
    obtain ⟨step, choose, read⟩ := bind_eq_ok read
    rw [choose, bind_ok]
    cases step with
    | inr _ => exact read
    | inl _ =>
      have contains {ev : env.Environment} {rs : U32 → Option env.Decl} (table : EnvRows ev rs) :
          storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
            U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
            U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
            PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord ev.decls n =
            .ok (rs n).isSome := by
        unfold storage.Map.contains_key
        have h := table.map n
        unfold lookupDeclInMap at h
        rw [h, bind_ok]
        cases rs n <;> rfl
      simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok, contains table] at read
      cases row : rows n with
      | none => simp [row] at read
      | some d =>
        simpa only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok, contains table', keep n d row] using
          (show (if (some d).isSome = true then Result.ok (some ⟨.Local 0#u32, n⟩) else Result.ok none) =
            Result.ok (some di) by simpa only [row] using read)


set_option maxHeartbeats 1500000 in
private theorem install_caches_frame {s s' : parse.Input} {g : RepGhost} {marks : Nat} {d : env.Decl}
    (phys : RepPhys s g.rows) (views : ViewsIdle s marks) (hc : RepCaches s g)
    (out : RepPhys s' (Function.update g.rows d.name (some d))) (grow : ArenasExtend s s')
    (call : parse.Input.insert_decl s d = .ok (.Ok (), s')) :
    RepCaches s' { g with rows := Function.update g.rows d.name (some d) } := by
  let rows' := Function.update g.rows d.name (some d)
  have ins := insert_decl_env call
  obtain ⟨record, progress⟩ := insert_decl_frame call
  obtain ⟨fresh, table, names, nameMap, keys, _⟩ := env_insert_rows phys.core.envRows ins
  have written := (env_insert_backing hc.constant.2 ins).2.2.2.2.2
  have terms : s'.t = s.t := by rw [record]
  have hv : s'.views = s.views := by rw [record]
  have jobs : s'.jobs = s.jobs := by rw [record]
  have recEq : s'.recording_deps = s.recording_deps := by rw [record]
  have stream : s'.stream_memo = s.stream_memo := by rw [record]
  have deps : s'.dependencies = s.dependencies := by rw [record]
  have keep (n : U32) (row : env.Decl) (found : g.rows n = some row) : rows' n = some row := by
    have ne : n ≠ d.name := by
      intro eq
      rw [eq, fresh] at found
      cases found
    change Function.update g.rows d.name (some d) n = some row
    rwa [Function.update_of_ne ne]
  have rowsKept : RowsKept s.env s'.env := by
    intro n old read
    have found := Result.ok_injective ((phys.core.envRows.map n).symm.trans read)
    exact ⟨old, by rw [table.map]; exact congrArg Result.ok (keep n old found), RowKept.refl _⟩
  have transportHolder {kn : nbe.Known} {native : NativeVerdicts} :
      HolderOK s.t s.env kn native → HolderOK s'.t s'.env kn native :=
    fun h => h.grow grow.2.2.1 grow.2.2.2.1 (IndexExtends.of_extends grow.2.2.2.2.2)
      (IndexExtends.of_extends grow.2.2.2.2.1) rowsKept
  have declaredKeep (n : U32) : Declared s n → Declared s' n := by
    rintro ⟨row, run⟩
    obtain ⟨visible, declared⟩ := get_dependency_fields run
    have found := (env_get_rows phys.core.envRows n row).mp declared
    have declared' := (env_get_rows table n row).mpr (keep n row found)
    refine ⟨row, ?_⟩
    unfold parse.views.Input.get_dependency parse.views.Input.check_dependency_visibility
    rw [hv, visible, bind_ok]
    simpa only [↓reduceIte, bind_ok] using declared'
  have lits : LiteralAdmission s' := by
    refine ⟨fun flag nm mem => ?_, fun root nm marked lit => ?_⟩
    · have hflag : s.string_package = true := by rw [record] at flag; exact flag
      exact spelled_insert phys.core.envRows ins (hc.literals.cached hflag nm mem)
    · apply spelled_insert phys.core.envRows ins
      rw [terms] at lit
      unfold DepMarked at marked
      rw [recEq, stream, deps] at marked
      exact hc.literals.memo root nm marked lit
  have caches := install_context_frame phys.core hc.cached views call
  refine ⟨caches, ?_, ?_, ?_, ?_, ?_, lits, ?_, ⟨recEq.trans hc.constant.1, written⟩⟩
  · rw [show s'.package_verdicts = s.package_verdicts by rw [record]]
    exact transportHolder hc.packageHolder
  · rw [show s'.base_verdicts = s.base_verdicts by rw [record]]
    exact transportHolder hc.baseHolder
  · intro store mem
    have mem' : store ∈ s.stores.val := by rw [record] at mem; exact mem
    rcases hc.pool store mem' with ⟨gen, hold, inv⟩ | ⟨tag, gen, dead, bound, hold, range, readers⟩
    · exact .inl ⟨gen, transportHolder hold, inv⟩
    · refine .inr ⟨tag, gen, dead, Nat.le_trans bound progress.1, transportHolder hold,
        fun n mem => by rw [names]; exact range n mem, fun reader ctx eligible matchesGen => ?_⟩
      have eligibility : PoolEligible s s.env ctx := by
        cases eligible with
        | captured =>
          rcases progress.2 with same | advanced
          · rw [same]
            exact .captured
          · have equ := congrArg (fun x : U64 => x.val) matchesGen
            omega
        | queued member => exact .queued (jobs ▸ member)
      obtain ⟨same, oldRows, ghost, rowsEq, known, envOK, inv, locals⟩ :=
        readers s.env ctx eligibility matchesGen
      subst ctx
      have rowsEq := rowsEq rfl
      subst oldRows
      have readerEq : reader = s'.env := by cases eligible <;> rfl
      subst reader
      have after := EnvOK.nonlive_grow dead envOK out.live grow.2.2.2.2.1
      have afterSame : EnvOK s.t s'.env tag rows' := terms ▸ after
      have world := staticWorld_extends_grow (kn := tag.known) dead envOK afterSame
        (TermArenasExtend.refl _) (ArenaExtends.refl _) grow.2.2.2.2.1 grow.2.2.2.2.2 keep
      have natOpEq :
          (staticWorld s.t s'.env tag tag.known).natOp =
            (staticWorld s.t s.env tag tag.known).natOp := by
        funext n
        have read : env.Environment.impl.names s'.env = env.Environment.impl.names s.env :=
          congrArg Result.ok names
        unfold staticWorld
        rw [read]
      have inv' := (Layered.Check.StoreInv.env_grow inv envOK afterSame keep).mono_world world
        (fun n op _ h => by rwa [natOpEq] at h)
      have known' : KnownOK s'.env tag tag.known := by
        intro slot text mem
        rw [resolve_nonlive_env dead text (ev := s.env)]
        exact known slot text mem
      exact ⟨rfl, rows', ghost, fun _ => rfl, known', after, by rw [terms]; exact inv', locals⟩
  · intro store mem
    rw [record] at mem
    rw [terms, names]
    exact hc.poolPhys store mem
  · refine ⟨⟨?_, recEq.trans hc.constant.1,
      hc.entry.1.2.2.grow phys.core.terms.store grow.2.2.1 declaredKeep recEq stream deps⟩, ?_⟩
    · have hIngest := hc.entry.1.1
      unfold IngestTablesOK at hIngest ⊢
      have nameOK : NameOK s'.env = NameOK s.env := by funext n; unfold NameOK; rw [keys]
      simpa only [nameOK, terms, show s'.names = s.names by rw [record],
        show s'.levels = s.levels by rw [record], show s'.exprs = s.exprs by rw [record]] using hIngest
    · rw [record]
      exact hc.entry.2
  · rw [show s'.fingerprints = s.fingerprints by rw [record]]
    exact hc.fingerprints.mono ⟨fun e node h => grow.2.2.1.cells e.val node h,
      fun l u h => by rw [terms]; exact h,
      fun n key h => by unfold env.Environment.name_key at h ⊢; rw [keys]; exact h,
      fun _ _ h => declaration_identity_insert hv phys.core.envRows table keep h⟩

private theorem identity_grow_entries {s : parse.Input} {rows : U32 → Option env.Decl} {es more : List Model.Entry}
    (h : DeclIdentityOK s es rows) : DeclIdentityOK s (es ++ more) rows := by
  intro n d found
  have identity := h n d found
  revert identity
  split <;> intro identity
  all_goals first
    | exact identity
    | obtain ⟨entry, mem, rest⟩ := identity
      exact ⟨entry, List.mem_append_left _ mem, rest⟩

private theorem rep_rows_insert_single {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {d : env.Decl} {r : Model.Row} {entry : Model.Entry}
    (old : RepRows s k g) (grow : ArenasExtend s s')
    (table : EnvRows s'.env (Function.update g.rows d.name (some d)))
    (fresh : g.rows d.name = none) (den : DenotesRow s' d r) (single : entry.rows = [r])
    (ordinary : ¬ (isInductiveKind d.kind ∨ isConstructorKind d.kind))
    (identity : DeclIdentityOK s' (k.entries ++ [entry]) (Function.update (fun _ => none) d.name (some d))) :
    RepRows s' { k with entries := k.entries ++ [entry] }
      { g with rows := Function.update g.rows d.name (some d) } := by
  have memRows (row : Model.Row) :
      row ∈ Model.allRows (k.entries ++ [entry]) ↔ row ∈ Model.allRows k.entries ∨ row = r := by
    simp only [Model.allRows, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      single, List.mem_append, List.mem_singleton]
  have keep {n : U32} {oldD : env.Decl} (found : g.rows n = some oldD) :
      Function.update g.rows d.name (some d) n = some oldD := by
    have ne : n ≠ d.name := by
      intro eq
      rw [eq, fresh] at found
      cases found
    rwa [Function.update_of_ne ne]
  have oldIdentity := identity_grow_entries (more := [entry]) (old.identityOK.of_arenasExtend grow)
  have oldSafe := old.safeBlockRefs.of_arenasExtend grow (by
    intro n oldD present
    obtain ⟨_, _, h⟩ := old.sound n oldD present
    exact ⟨_, h.type⟩)
  refine ⟨table, ?_, ?_, ?_, ?_⟩
  · intro row member
    rcases (memRows row).mp member with back | rfl
    · obtain ⟨n, raw, found, read⟩ := old.complete row back
      exact ⟨n, raw, keep found, read.mono grow⟩
    · exact ⟨d.name, d, Function.update_self _ _ _, den⟩
  · intro n raw found
    change Function.update g.rows d.name (some d) n = some raw at found
    by_cases same : n = d.name
    · subst n
      simp only [Function.update_self, Option.some.injEq] at found
      subst raw
      exact ⟨r, (memRows r).mpr (.inr rfl), den⟩
    · rw [Function.update_of_ne same] at found
      obtain ⟨row, member, read⟩ := old.sound n raw found
      exact ⟨row, (memRows row).mpr (.inl member), read.mono grow⟩
  · intro n raw found
    change Function.update g.rows d.name (some d) n = some raw at found
    by_cases same : n = d.name
    · subst n
      simp only [Function.update_self, Option.some.injEq] at found
      subst raw
      exact identity _ _ (Function.update_self _ _ _)
    · rw [Function.update_of_ne same] at found
      exact oldIdentity n raw found
  · intro n raw found safe kind head reach
    change Function.update g.rows d.name (some d) n = some raw at found
    change Function.update g.rows d.name (some d) n = some raw at found
    by_cases same : n = d.name
    · subst n
      simp only [Function.update_self, Option.some.injEq] at found
      subst raw
      exact (ordinary kind).elim
    · rw [Function.update_of_ne same] at found
      obtain ⟨prior, named, flag, partial_⟩ := oldSafe n raw found safe kind head reach
      exact ⟨prior, keep named, flag, partial_⟩

private theorem install_fresh_name {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {d : env.Decl} {n : Model.Name}
    (phys : RepPhysFailed s g.rows) (rows : RepRows s k g) (inv : Model.Inv k)
    (den : DenotesName s d.name n) (call : env.Environment.insert s.env d = .ok (.Ok (), s'.env)) :
    Model.FreshName k.entries n := by
  have named : d.name ≠ 0#u32 := by
    intro anon
    unfold env.Environment.insert env.Environment.insert_arc at call
    simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, bind_ok, anon, ↓reduceIte] at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases (Prod.mk.inj (Result.ok_injective call)).1
  have fresh := (env_insert_rows phys.envRows call).1
  have missing : n ∉ (Model.allRows k.entries).map (·.name) := by
    intro present
    obtain ⟨row, member, nameEq⟩ := List.mem_map.mp present
    obtain ⟨key, raw, found, read⟩ := rows.complete row member
    have rowKey := rows.envRows.names key raw found
    have same := DenotesName.inj phys.keys den (nameEq ▸ (rowKey ▸ read.name))
    rw [← same, fresh] at found
    cases found
  refine ⟨?_, missing, ?_⟩
  · intro anon
    have root : DenotesName s 0#u32 .anonymous := .root phys.keys.tables.2.2.2.1
    exact named (DenotesName.inj phys.keys (anon ▸ den) root)
  · rintro ⟨former, member, np, ni, ctor, rec, refl, nst, all, res, idx, kind, generated⟩
    obtain ⟨e, inEntries, row⟩ := List.mem_flatMap.mp member
    obtain ⟨i, index⟩ := List.mem_iff_getElem?.mp inEntries
    obtain ⟨recRow, recMem, recName⟩ := Model.rowsOf_former_recRows (inv.rows i e index) row kind generated
    exact missing (List.mem_map.mpr ⟨recRow, List.mem_flatMap.mpr ⟨e, inEntries, recMem⟩, recName⟩)

private theorem install_params_nodup {s : parse.Input} {row : env.Decl} {sig : Model.Signature}
    (keys : NameKeysOK s.env) (den : DenotesSig s row sig) (nd : row.params.val.Nodup) : sig.params.Nodup := by
  have unique : Relator.BiUnique (DenotesName s) :=
    ⟨fun _ _ _ a b => DenotesName.inj keys a b, fun _ _ _ a b => DenotesName.functional a b⟩
  exact (List.rel_nodup unique den.2.1).mp nd

private theorem deferred_indices_snoc (es : List Model.Entry) (e : Model.Entry) :
    deferredIndices (es ++ [e]) =
      deferredIndices es ++ (if e.checked then [] else [es.length]) := by
  have forget (xs : List Model.Entry) :
      deferredIndices xs = (List.finRange xs.length).filterMap
        (fun i => if (xs[i.val]?).any (fun row => !row.checked) then some i.val else none) := by
    unfold deferredIndices
    congr 1
    funext i
    rw [List.getElem?_eq_getElem i.isLt]
    cases h : xs[i.val].checked <;> simp [Option.any, h]
  rw [forget, forget]
  rw [show (es ++ [e]).length = es.length + 1 by simp]
  rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map]
  have prior :
      ((fun i : Fin (es.length + 1) =>
          if ((es ++ [e])[i.val]?).any (fun row => !row.checked) then some i.val else none) ∘
            Fin.castSucc) =
        (fun i : Fin es.length => if (es[i.val]?).any (fun row => !row.checked) then some i.val else none) := by
    funext i
    simp only [Function.comp_apply, Fin.val_castSucc]
    rw [List.getElem?_append_left i.isLt]
  rw [prior]
  congr 1
  simp only [List.filterMap_cons, List.filterMap_nil, Fin.val_last]
  rw [List.getElem?_append_right (Nat.le_refl es.length), Nat.sub_self]
  cases h : e.checked <;> simp [h, Option.any]

private theorem install_keeps_jobs {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {d : env.Decl} {e : Model.Entry}
    (phys : RepPhys s g.rows) (jobs : RepJobs s k g)
    (ready : e.checked = true) (admissible : RowOK s.t s.env d)
    (grow : ArenasExtend s s')
    (call : parse.Input.insert_decl s d = .ok (.Ok (), s')) :
    RepJobs s' { k with entries := k.entries ++ [e] }
      { g with rows := Function.update g.rows d.name (some d) } := by
  let rows' := Function.update g.rows d.name (some d)
  let k' := { k with entries := k.entries ++ [e] }
  have ins := insert_decl_env call
  obtain ⟨record, progress⟩ := insert_decl_frame call
  obtain ⟨absent, table, names, _, keys, _⟩ := env_insert_rows phys.core.envRows ins
  have th : s'.t = s.t := by rw [record]
  have jh : s'.jobs = s.jobs := by rw [record]
  have back : ArenasExtend s' s := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [th]; exact Layered.Check.TermsPrefix.refl _
    · rw [NamesPrefix, names, keys]; exact ⟨List.prefix_rfl, List.prefix_rfl⟩
    · rw [th]; exact TermArenasExtend.refl _
    · rw [th]; exact ArenaExtends.refl _
    · rw [names]; exact ArenaExtends.refl _
    · rw [keys]; exact ArenaExtends.refl _
  have keep (n : U32) (row : env.Decl) (found : g.rows n = some row) : rows' n = some row := by
    have ne : n ≠ d.name := by
      intro eq
      rw [eq, absent] at found
      cases found
    change Function.update g.rows d.name (some d) n = some row
    rwa [Function.update_of_ne ne]
  have ix : deferredIndices k'.entries = deferredIndices k.entries := by
    change deferredIndices (k.entries ++ [e]) = _
    simp only [deferred_indices_snoc, ready, ↓reduceIte, List.append_nil]
  have len : s'.jobs.val.length = (deferredIndices k'.entries).length := by
    rw [jh, ix]
    exact jobs.model.lenEq
  refine ⟨?_, len, ?_⟩
  · intro j mem
    have good := jobs.jobs j (jh ▸ mem)
    refine ⟨keep _ _ good.row, good.safe, good.params, ⟨good.dead.1, good.dead.2.trans progress.1⟩,
      ?_, th.symm ▸ good.env.insert ins admissible, th.symm ▸ good.closed⟩
    intro i text o keys hknown
    rw [resolve_nonlive_env good.dead.1 text (ev := s.env)]
    exact good.known i text o keys hknown
  · intro j hj
    have inside : j < s.jobs.val.length := by simpa only [jh] using hj
    let jOld := s.jobs.val[j]'inside
    have jEq : s'.jobs.val[j]'hj = jOld := by unfold jOld; simp [jh]
    have idxEq : (deferredIndices k'.entries)[j]'(len ▸ hj) =
        (deferredIndices k.entries)[j]'(jobs.model.lenEq ▸ inside) := by simp [ix]
    have mem : jOld ∈ s.jobs.val := List.getElem_mem inside
    have dead := (jobs.jobs jOld mem).dead.1
    obtain ⟨entry, index, checked, ⟨row, one, hit, read⟩, body, mentions, spec, spelled⟩ :=
      jobs.model.entries j inside
    rw [jEq, idxEq]
    have oldIndex : j < (deferredIndices k.entries).length := jobs.model.lenEq ▸ inside
    obtain ⟨room, _⟩ := List.getElem?_eq_some_iff.mp index
    have take : k'.entries.take (deferredIndices k.entries)[j] =
        k.entries.take (deferredIndices k.entries)[j] :=
      List.take_append_of_le_length (Nat.le_of_lt room)
    refine ⟨entry, ?_, checked, ⟨row, one, keep _ _ hit, read.mono grow⟩, ?_, ?_, ?_, ?_⟩
    · exact (List.getElem?_append_left room).trans index
    · cases decl : entry.decl <;> rw [decl] at body
      case' «axiom» _ flag => cases flag
      case' definition _ _ _ safety => cases safety
      case' «opaque» _ _ flag => cases flag
      all_goals
        first
        | exact body
        | obtain ⟨v, atValue, den, isThm⟩ := body; exact ⟨v, atValue, den.mono grow, isThm⟩
    · rw [take]; exact mentions
    · intro text fixed h
      rw [take, resolve_nonlive_env dead text (ev := s.env), names]
      exact (spec text fixed h).trans ⟨fun ⟨nm, den, rest⟩ => ⟨nm, den.mono grow, rest⟩,
        fun ⟨nm, den, rest⟩ => ⟨nm, den.mono back, rest⟩⟩
    · intro nm
      exact (spelled nm).trans ⟨fun ⟨text, h, read, slot, den⟩ =>
        ⟨text, h, read, (resolve_nonlive_env dead text).trans slot, den.mono grow⟩,
        fun ⟨text, h, read, slot, den⟩ =>
          ⟨text, h, read, (resolve_nonlive_env dead text).symm.trans slot, den.mono back⟩⟩

private def immediateRow (d : env.Decl) (val : Option U32) (isThm : Bool) : env.Decl :=
  { d with identity :=
    match d.kind, val with
    | .Opaque, some v => some (alloc.sync.Arc.new (.Body v isThm))
    | _, _ => d.identity }

set_option maxHeartbeats 1500000 in
private theorem install_immediate_pass {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {val : Option U32} {isThm : Bool}
    (hrep : Rep s k g ctr) (flagged : d.unsafe_ = true ∨ d.«partial» = true)
    (identity : d.identity = none) (ordinary : plainKind d.kind)
    (opaqueValue : d.kind = .Opaque → ∃ v, val = some v)
    (call : parse.Input.install s d val isThm false = .ok (.Ok (), s')) :
    let row := immediateRow d val isThm
    parse.Input.check_closed s d.name d.ty = .ok (.Ok ()) ∧
    (∀ v, val = some v → parse.Input.check_closed s d.name v = .ok (.Ok ())) ∧
    ∃ a ctx t out,
      ArenasExtend s a ∧ Rep a k g ctr ∧
      parse.validate_signature a.t a.env ctx row = .ok (.Ok (), t) ∧
      parse.Input.insert_decl { a with t := t } row = .ok (.Ok (), out) ∧
      s' = { out with count := s'.count } := by
  let Good (x : parse.Input) := ArenasExtend s x ∧ Rep x k g ctr
  have here : Good s := ⟨ArenasExtend.refl s, hrep⟩
  have walk {a b : parse.Input} {e : U32} {params : Slice U32} {scope : Slice (U32 × Usize)}
      {rejects : Bool} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
      (call : parse.Input.check_uninterpreted_expr a e params scope rejects = .ok (r, b)) :
      Good a → Good b := by
    intro h
    have step := check_uninterpreted_expr_repStep h.2.2.2.1.core.keys.tables call
    exact ⟨h.1.trans (ArenasExtend.of_repFields step.fields), h.2.of_repStep step⟩
  have flag : (if d.unsafe_ = true then .ok true else .ok d.«partial» : Result Bool) = .ok true := by
    rcases flagged with h | h <;> simp [h]
  unfold parse.Input.install at call
  rw [flag] at call
  simp only [lift, bind_ok, ↓reduceIte, Bool.false_eq_true] at call
  peel call as ⟨reject, hreject⟩
  cases reject
  case Err => cases (Prod.mk.inj (Result.ok_injective call)).1
  peel call as ⟨nested, hnested⟩
  cases nested
  case true =>
    simp only [↓reduceIte] at call
    unwind call
    cases (Prod.mk.inj (Result.ok_injective call)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at call
  peel call as ⟨taken, htaken⟩
  cases taken
  case true =>
    simp only [↓reduceIte] at call
    unwind call
    cases (Prod.mk.inj (Result.ok_injective call)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at call
  peel call as ⟨closed, hclosed⟩
  cases closed
  case Err => cases (Prod.mk.inj (Result.ok_injective call)).1
  rename_i unit
  cases unit
  cases value : val
  all_goals try simp only [value, bind_ok, ↓reduceIte] at call
  case' some v =>
    peel call as ⟨valueVerdict, valueRun⟩
    cases valueVerdict
    case Err =>
      simp only [bind_ok] at call
      cases (Prod.mk.inj (Result.ok_injective call)).1
    rename_i unit
    cases unit
  all_goals
    peel call as ⟨tyOut, tyRun⟩
    obtain ⟨tyVerdict, afterTy⟩ := tyOut
    have goodTy := walk tyRun here
    peel call as ⟨mapped, _mappedRun⟩
    cases mapped
    case Err =>
      simp only [bind_ok] at call
      cases (Prod.mk.inj (Result.ok_injective call)).1
    cases kd : d.kind <;> simp only [kd, plainKind] at ordinary
    all_goals try exact ordinary.elim
  all_goals
    try
      guard_hyp kd : d.kind = .Opaque
      guard_hyp value : val = none
      obtain ⟨_, contra⟩ := opaqueValue kd
      rw [value] at contra
      cases contra
  all_goals
    simp only [kd, identity, core.option.Option.is_none, core.option.Option.expect,
      Option.isNone, ofOption, lift, bind_ok, ↓reduceIte, Bool.false_eq_true] at call
  all_goals
    repeat' first
    | dsimp only at call
    | simp only [core.option.Option.is_none, core.option.Option.expect, Option.isNone, ofOption,
        lift, bind_ok, Aeneas.Std.bind_assoc, bind_assoc_eq, Std.uncurry_apply_pair,
        ↓reduceIte, Bool.false_eq_true] at call
  all_goals
    first
    | guard_hyp value : val = none
    | peel call as ⟨bodyOut, bodyRun⟩
      obtain ⟨bodyVerdict, afterBody⟩ := bodyOut
      have goodBody := walk bodyRun goodTy
      peel call as ⟨mappedBody, _mappedBodyRun⟩
      cases mappedBody
      case Err =>
        simp only [bind_ok] at call
        cases (Prod.mk.inj (Result.ok_injective call)).1
  all_goals
    repeat' first
    | dsimp only at call
    | simp only [core.option.Option.is_none, core.option.Option.expect, Option.isNone, ofOption,
        lift, bind_ok, Aeneas.Std.bind_assoc, bind_assoc_eq, Std.uncurry_apply_pair,
        ↓reduceIte, Bool.false_eq_true] at call
    peel call as ⟨ctx, _ctxRun⟩
    peel call as ⟨validated, validRun⟩
    obtain ⟨vr, ts⟩ := validated
    cases vr
    case Err => cases (Prod.mk.inj (Result.ok_injective call)).1
    case' Ok u => cases u
    peel call as ⟨inserted, insRun⟩
    obtain ⟨ir, out⟩ := inserted
    cases ir
    case Err => cases (Prod.mk.inj (Result.ok_injective call)).1
    case' Ok u => cases u
    have result := (Prod.mk.inj (Result.ok_injective call)).2.symm
    have count : s' = { out with count := s'.count } := by rw [result]
    refine ⟨hclosed, ?_, ?_⟩
    · intro v hv
      cases hv <;> assumption
    · simp only [immediateRow, kd, identity]
      first
      | guard_hyp value : val = none
        exact ⟨afterTy, ctx.deref, ts, out, goodTy.1, goodTy.2, validRun, insRun, count⟩
      | exact ⟨afterBody, ctx.deref, ts, out, goodBody.1, goodBody.2, validRun, insRun, count⟩

private theorem insert_decl_refused {a b : parse.Input} {row : env.Decl} {err : error_ast.Error error.Diagnostic}
    (call : parse.Input.insert_decl a row = .ok (.Err err, b)) : b = a := by
  unfold parse.Input.insert_decl parse.Input.insert_decl_arc at call
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, bind_ok] at call
  obtain ⟨⟨r, ev⟩, ins, call⟩ := bind_eq_ok call
  cases r with
  | Err err₁ =>
    obtain ⟨_, eq⟩ := Prod.mk.inj (Result.ok_injective call)
    have keep := env_insert_err (ev := a.env) (ev' := ev) (d := row) (e := err₁) (by
      unfold env.Environment.insert
      simp only [lift, bind_ok]
      exact ins)
    rw [← eq, keep]
  | Ok _ =>
    peel call as ⟨spelling, _run⟩
    cases spelling with
    | false => cases (Prod.mk.inj (Result.ok_injective call)).1
    | true =>
      simp only [↓reduceIte] at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases (Prod.mk.inj (Result.ok_injective call)).1

set_option maxHeartbeats 1500000 in
private theorem install_immediate_error {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {rawRow : env.Decl} {val : Option U32} {isThm : Bool} {err : error_ast.Error error.Diagnostic}
    (hrep : Rep s k g ctr)
    (flagged : rawRow.unsafe_ = true ∨ rawRow.«partial» = true)
    (hcall : parse.Input.install s rawRow val isThm false = .ok (.Err err, s')) :
    IndFailCore s k g ctr s' := by
  let Good (x : parse.Input) := ArenasExtend s x ∧ Rep x k g ctr
  have here : Good s := ⟨ArenasExtend.refl s, hrep⟩
  have failed {x : parse.Input} (h : Good x) : IndFailCore s k g ctr x :=
    ⟨h.2.1, h.1, g.rows, h.2.2.2.1.core, h.2.2.2.2.1.complete, h.2.2.2.2.2.1,
      ⟨h.2.2.2.2.2.2.1.baseHolder, h.2.2.2.2.2.2.1.constant⟩⟩
  have walk {a b : parse.Input} {e : U32} {params : Slice U32} {scope : Slice (U32 × Usize)}
      {rejects : Bool} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
      (call : parse.Input.check_uninterpreted_expr a e params scope rejects = .ok (r, b)) :
      Good a → Good b := by
    intro h
    have step := check_uninterpreted_expr_repStep h.2.2.2.1.core.keys.tables call
    exact ⟨h.1.trans (ArenasExtend.of_repFields step.fields), h.2.of_repStep step⟩
  have validate {a : parse.Input} {out : term.Terms} {ctx : synthetic.Context} {row : env.Decl}
      {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
      (call : parse.validate_signature a.t a.env ctx row = .ok (r, out)) :
      Good a → Good { a with t := out } := by
    intro h
    obtain ⟨grow, _, keep, _⟩ := validate_signature_rep_frame h.2 call
    exact ⟨h.1.trans grow, keep⟩
  have closeErr {a b : parse.Input} {row : env.Decl} {er : error_ast.Error error.Diagnostic}
      (call : parse.Input.insert_decl a row = .ok (.Err er, b)) :
      Good a → Good b := by
    intro ha
    rw [insert_decl_refused call]
    exact ha
  have flag : (if rawRow.unsafe_ = true then .ok true else .ok rawRow.«partial» : Result Bool) = .ok true := by
    rcases flagged with h | h <;> simp [h]
  unfold parse.Input.install at hcall
  rw [flag] at hcall
  simp only [lift, bind_ok, Bool.false_eq_true, ↓reduceIte] at hcall
  unwind hcall
  all_goals try
    first
    | (have e := (Prod.mk.inj (Result.ok_injective hcall)).1
       change core.result.Result.Ok () = core.result.Result.Err err at e
       cases e)
    | (have eq := (Prod.mk.inj (Result.ok_injective hcall)).2
       subst s'
       apply failed
       repeat first
         | exact here
         | (apply walk; assumption)
         | (apply closeErr; assumption)
         | (apply validate; assumption))

private theorem flagged_validation_name {t t' : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {d : env.Decl} (flag : d.unsafe_ = true ∨ d.«partial» = true)
    (call : builtins.validate t ev ctx d = .ok (.Ok (), t')) :
    ∃ text, arenaCell ev.names d.name.val = some text ∧
      builtins.quotient_name text = .ok false ∧ builtins.reserved_shape text = .ok none := by
  unfold builtins.validate at call
  simp only [env.Environment.impl.names, lift, alloc.sync.Arc.as_ref, bind_ok] at call
  obtain ⟨text, index, call⟩ := bind_eq_ok call
  obtain ⟨quotient, quotientRun, call⟩ := bind_eq_ok call
  obtain ⟨shape, shapeRun, call⟩ := bind_eq_ok call
  obtain ⟨route, routeRun, call⟩ := bind_eq_ok call
  cases route with
  | inl _ =>
    rcases flag with hu | partial_
    · simp only [hu, ↓reduceIte] at call
      iterate 5 obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases (Prod.mk.inj (Result.ok_injective call)).1
    · cases hu : d.unsafe_ <;>
        simp only [hu, partial_, Bool.false_eq_true, ↓reduceIte] at call <;>
        (iterate 5 obtain ⟨_, _, call⟩ := bind_eq_ok call
         cases (Prod.mk.inj (Result.ok_injective call)).1)
  | inr _ =>
    cases quotient with
    | true =>
      simp only [↓reduceIte] at routeRun
      cases Result.ok_injective routeRun
    | false =>
      cases shape with
      | some shape =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at routeRun
        cases Result.ok_injective routeRun
      | none =>
        have cell := arenaCell_of_index index
        rw [cast_usize_val] at cell
        exact ⟨text, cell, quotientRun, shapeRun⟩

set_option maxHeartbeats 1500000 in
private theorem fixed_reserved_name {nm : Model.Name} (member : Model.isReservedName nm = true) :
    ∃ text : Str, PlainName nm ∧ nm ≠ .anonymous ∧ bv text = joinBytes nm ∧
      (builtins.quotient_name text = .ok true ∨ ∃ p, builtins.reserved_shape text = .ok (some p)) := by
  simp only [Model.isReservedName, Bool.or_eq_true, beq_iff_eq, or_assoc] at member
  have named {nm : Model.Name} (text : String) (plain : plainNameB nm = true)
      (bytes : joinBytes nm = text.toList.map Char.toNat)
      (short : text.length ≤ 1000)
      (ascii : text.toList.all (fun c => decide (c.toNat < 128)) = true)
      (shape : builtins.quotient_name (toStr text) = .ok true ∨
        ∃ p, builtins.reserved_shape (toStr text) = .ok (some p)) :
      ∃ s : Str, PlainName nm ∧ nm ≠ .anonymous ∧ bv s = joinBytes nm ∧
        (builtins.quotient_name s = .ok true ∨ ∃ p, builtins.reserved_shape s = .ok (some p)) := by
    obtain ⟨hp, nonempty⟩ := plainName_of plain
    refine ⟨toStr text, hp, nonempty, ?_, shape⟩
    rw [bytes, bv]
    apply toStr_ascii (lit_fits text short)
    simpa only [List.all_eq_true, decide_eq_true_eq] using ascii
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply named "Quot" (by decide) (by decide) (by decide) (by decide)
    left
    simp [builtins.quotient_name, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]
  · apply named "Quot.mk" (by decide) (by decide) (by decide) (by decide)
    left
    simp [builtins.quotient_name, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]
  · apply named "Quot.lift" (by decide) (by decide) (by decide) (by decide)
    left
    simp [builtins.quotient_name, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]
  · apply named "Quot.ind" (by decide) (by decide) (by decide) (by decide)
    left
    simp [builtins.quotient_name, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]
  · apply named "False" (by decide) (by decide) (by decide) (by decide)
    right
    simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape,
      Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]
  · apply named "True" (by decide) (by decide) (by decide) (by decide)
    right
    simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape,
      Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]
  · apply named "True.intro" (by decide) (by decide) (by decide) (by decide)
    right
    simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape,
      Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]
  · apply named "Eq" (by decide) (by decide) (by decide) (by decide)
    right
    simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape,
      Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]
  · apply named "Eq.refl" (by decide) (by decide) (by decide) (by decide)
    right
    simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape,
      Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]
  · apply named "Nat" (by decide) (by decide) (by decide) (by decide)
    right
    simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape,
      Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]
  · apply named "Nat.zero" (by decide) (by decide) (by decide) (by decide)
    right
    simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape,
      Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]
  · apply named "Nat.succ" (by decide) (by decide) (by decide) (by decide)
    right
    simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape,
      Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]
  · apply named "Bool" (by decide) (by decide) (by decide) (by decide)
    right
    simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape,
      Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]
  · apply named "Bool.false" (by decide) (by decide) (by decide) (by decide)
    right
    simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape,
      Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]
  · apply named "Bool.true" (by decide) (by decide) (by decide) (by decide)
    right
    simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape,
      Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]
  · apply named "Nonempty" (by decide) (by decide) (by decide) (by decide)
    right
    simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape,
      Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]
  · apply named "Nonempty.intro" (by decide) (by decide) (by decide) (by decide)
    right
    simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape,
      Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]
  · apply named "Iff" (by decide) (by decide) (by decide) (by decide)
    right
    simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape,
      Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]
  · apply named "Iff.intro" (by decide) (by decide) (by decide) (by decide)
    right
    simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape,
      Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]
  · apply named "propext" (by decide) (by decide) (by decide) (by decide)
    right
    simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape,
      Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]
  · apply named "Classical.choice" (by decide) (by decide) (by decide) (by decide)
    right
    simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape,
      Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]
  · apply named "Quot.sound" (by decide) (by decide) (by decide) (by decide)
    right
    simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape,
      Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]
  · apply named "Lean.trustCompiler" (by decide) (by decide) (by decide) (by decide)
    right
    simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape,
      Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]

private theorem flagged_model_reserved {t t' : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {d : env.Decl} {before : List Model.Row} {row : Model.Row}
    (namesOK : NameTablesOK ev) (den : NameKeyDenotes (arenaCell ev.name_keys) d.name row.name)
    (flagged : d.unsafe_ = true ∨ d.«partial» = true)
    (validated : builtins.validate t ev ctx d = .ok (.Ok (), t')) :
    Model.ReservedOK before row := by
  obtain ⟨shown, atName, quotient, shape⟩ := flagged_validation_name flagged validated
  have excluded : Model.isReservedName row.name = false := by
    cases decision : Model.isReservedName row.name
    · rfl
    · obtain ⟨spelling, plain, nonempty, eq, tested⟩ := fixed_reserved_name decision
      obtain ⟨other, atSame, bytes⟩ := denotes_display namesOK den plain nonempty
      have same := Option.some.inj (atName.symm.trans atSame)
      subst other
      have textEq : shown = spelling :=
        Slice.ext _ _ (List.map_injective_iff.mpr (fun x y h => UScalar.eq_of_val_eq h) (bytes.trans eq.symm))
      subst shown
      rcases tested with good | ⟨_, good⟩
      · cases Result.ok_injective (quotient.symm.trans good)
      · cases Result.ok_injective (shape.symm.trans good)
  simp only [Model.isReservedName, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at excluded
  simp [Model.ReservedOK, excluded]

private theorem install_checked_single {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {row : Model.Row} {entry : Model.Entry}
    (hrep : Rep s k g ctr) (call : parse.Input.insert_decl s d = .ok (.Ok (), s'))
    (namesOK : DeclNamesIn (arenaLen s.env.names) d) (handlesOK : DeclHandlesIn s.t d)
    (ordinary : plainKind d.kind) (admissible : RowOK s.t s.env d)
    (denotes : DenotesRow s d row) (one : entry.rows = [row]) (done : entry.checked = true)
    (identity : DeclIdentityOK s (k.entries ++ [entry])
      (Function.update (fun _ => none) d.name (some d))) :
    ArenasExtend s s' ∧ Rep s' { k with entries := k.entries ++ [entry] }
      { g with rows := Function.update g.rows d.name (some d) } ctr := by
  obtain ⟨failed, ready, oldPhys, oldRows, marks, caches, jobs⟩ := hrep
  obtain ⟨newPhys, grow, fresh⟩ :=
    install_phys_frame oldPhys caches.constant.2 namesOK handlesOK ordinary admissible call
  obtain ⟨record, _⟩ := insert_decl_frame call
  have failed' : s'.transaction_failed = false := by rw [record]; exact failed
  have noBlock : ¬ (isInductiveKind d.kind ∨ isConstructorKind d.kind) := by
    cases kind : d.kind <;> simp only [kind, plainKind, isInductiveKind, isConstructorKind, or_false,
      not_false_eq_true] at ordinary ⊢
    all_goals exact ordinary.elim
  exact ⟨grow, failed', ready, newPhys,
    rep_rows_insert_single oldRows grow newPhys.core.envRows fresh (denotes.mono grow) one noBlock
      (identity.of_arenasExtend grow),
    install_marks_frame marks oldPhys.core.envRows call entry,
    install_caches_frame oldPhys marks.views caches newPhys grow call,
    install_keeps_jobs oldPhys jobs done admissible grow call⟩

private theorem immediate_install_model {s : parse.Input} {raw : env.Decl} {value : Option U32}
    {isThm : Bool} {d : Model.Decl} (keys : NameKeysOK s.env)
    (den : DenotesInstallInput s raw value isThm d) (immediate : Model.Immediate d) :
    raw.identity = none ∧ (raw.unsafe_ = true ∨ raw.«partial» = true) ∧ isThm = false ∧
    plainKind raw.kind ∧ (∀ v hints, raw.kind = .Definition v hints → value = some v) ∧
    (raw.kind = .Opaque → ∃ v, value = some v) ∧
    ∃ row,
      DenotesRow s (immediateRow raw value isThm) row ∧
      (∀ before, Model.FreshName before row.name → Model.ReservedOK (Model.allRows before) row →
        Model.RowsOf before d (List.singleton row)) ∧
      (∀ before, Model.Checks [] before d (List.singleton row)) ∧
      ∀ before, DeclIdentityOK s (before ++ [⟨d, [row], true, []⟩])
        (Function.update (fun _ => none) raw.name (some (immediateRow raw value isThm))) := by
  cases d with
  | «axiom» sig flagged =>
    cases flagged
    · exact immediate.elim
    · obtain ⟨sigDen, nodup, kind, u, p, id, rfl, rfl⟩ := den
      let row : Model.Row := ⟨sig.name, sig.params, sig.type, .«axiom», true, false⟩
      have den : DenotesRow s (immediateRow raw none false) row := by
        exact ⟨sigDen.1, sigDen.2.1, sigDen.2.2, by simp [immediateRow, row, kind, DenotesKind], u, p⟩
      refine ⟨id, .inl u, rfl, ?_, ?_, ?_, row, den, ?_, ?_, ?_⟩
      · rw [kind]; trivial
      · intro _ _ contradiction; rw [kind] at contradiction; cases contradiction
      · intro contradiction; rw [kind] at contradiction; cases contradiction
      · intro _ fresh reserved; exact ⟨.inl rfl, install_params_nodup keys sigDen nodup, fresh, reserved, rfl⟩
      · intro _ _ _ _ _ _; exact ⟨⟨⟩⟩
      · intro before n d' lookup
        by_cases atNew : n = raw.name
        · subst n
          rw [Function.update_self] at lookup
          cases Option.some.inj lookup
          simp [immediateRow, kind, id]
        · rw [Function.update_of_ne atNew] at lookup
          cases lookup
  | definition sig v h safety =>
    obtain ⟨root, rawHints, sigDen, nodup, body, hints, kind, u, p, id, rfl, rfl⟩ := den
    cases safety
    · exact immediate.elim
    all_goals
      let row : Model.Row := ⟨sig.name, sig.params, sig.type, .definition v h, raw.unsafe_, raw.«partial»⟩
      have flags : raw.unsafe_ = true ∨ raw.«partial» = true := by
        first | exact .inl u | exact .inr p
      have den : DenotesRow s (immediateRow raw (some root) false) row := by
        exact ⟨sigDen.1, sigDen.2.1, sigDen.2.2, by simpa [immediateRow, row, kind, DenotesKind] using And.intro body hints, rfl, rfl⟩
      refine ⟨id, flags, rfl, ?_, ?_, ?_, row, den, ?_, ?_, ?_⟩
      · rw [kind]; trivial
      · intro v0 hints0 eq
        rw [kind] at eq
        cases eq
        rfl
      · intro contradiction; rw [kind] at contradiction; cases contradiction
      · intro before fresh reserved
        change Model.RowsOf before _ (List.singleton row)
        first
        | have up : raw.unsafe_ = true := u
          have pp : raw.«partial» = false := p
          exact ⟨.inl rfl, install_params_nodup keys sigDen nodup, fresh,
            by simpa only [row, up, pp] using reserved, by simp only [row, up, pp]; rfl⟩
        | have up : raw.unsafe_ = false := u
          have pp : raw.«partial» = true := p
          exact ⟨.inr rfl, install_params_nodup keys sigDen nodup, fresh,
            by simpa only [row, up, pp] using reserved, by simp only [row, up, pp]; rfl⟩
      · intro _ _ _ _ _ _; exact ⟨⟨⟩⟩
      · intro before n d' lookup
        by_cases atNew : n = raw.name
        · subst n
          rw [Function.update_self] at lookup
          cases Option.some.inj lookup
          simp [immediateRow, kind, id]
        · rw [Function.update_of_ne atNew] at lookup
          cases lookup
  | «opaque» sig v flagged =>
    cases flagged
    · exact immediate.elim
    · obtain ⟨root, sigDen, nodup, body, kind, u, p, id, rfl, rfl⟩ := den
      let row : Model.Row := ⟨sig.name, sig.params, sig.type, .«opaque», true, false⟩
      have den : DenotesRow s (immediateRow raw (some root) false) row := by
        exact ⟨sigDen.1, sigDen.2.1, sigDen.2.2, by simp [immediateRow, row, kind, DenotesKind], u, p⟩
      refine ⟨id, .inl u, rfl, ?_, ?_, ?_, row, den, ?_, ?_, ?_⟩
      · rw [kind]; trivial
      · intro _ _ contradiction; rw [kind] at contradiction; cases contradiction
      · exact fun _ => ⟨root, rfl⟩
      · intro _ fresh reserved; exact ⟨.inl rfl, install_params_nodup keys sigDen nodup, fresh, reserved, rfl⟩
      · intro _ _ _ _ _ _; exact ⟨⟨⟩⟩
      · intro before n d' lookup
        by_cases atNew : n = raw.name
        · subst n
          rw [Function.update_self] at lookup
          cases Option.some.inj lookup
          simp only [immediateRow, kind]
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), sig, v, true, rfl, sigDen, body, u⟩
        · rw [Function.update_of_ne atNew] at lookup
          cases lookup
  | «theorem» _ _ => exact immediate.elim
  | «quotient» _ _ | «inductive» _ _ | mutualDefs _ _ => exact den.elim

private theorem plain_row_admissible {s : parse.Input} {rows : U32 → Option env.Decl} {d : env.Decl} {row : Model.Row}
    (phys : RepPhysFailed s rows) (den : DenotesRow s d row) (ordinary : plainKind d.kind)
    (typeClosed : TermClosed s.t d.ty)
    (valueClosed : ∀ v hints, d.kind = .Definition v hints → TermClosed s.t v)
    (safe : ∀ text, arenaCell s.env.names d.name.val = some text → text ∈ reservedTexts →
      d.unsafe_ = false ∧ d.«partial» = false) :
    DeclNamesIn (arenaLen s.env.names) d ∧ DeclHandlesIn s.t d ∧ RowOK s.t s.env d := by
  have nameBound {n : U32} {nm : Model.Name} (atName : DenotesName s n nm) : n.val < arenaLen s.env.names := by
    rw [phys.keys.tables.2.2.1]
    cases atName <;> exact phys.keys.tables.2.1.some_lt ‹_›
  have bounds {ps : List U32} {ns : List Model.Name} (read : List.Forall₂ (DenotesName s) ps ns) :
      ∀ p ∈ ps, p.val < arenaLen s.env.names := by
    induction read with
    | nil => simp
    | cons atName rest ih =>
      intro p member
      rcases List.mem_cons.mp member with rfl | old
      · exact nameBound atName
      · exact ih p old
  have params := bounds den.params
  have bound {v : U32} (closed : TermClosed s.t v) : v.val < termLen s.t.scope :=
    closed.lt (TermArenasExtend.refl _) phys.terms.store.terms.store
  refine ⟨⟨nameBound den.name, params, ?_⟩, ⟨bound typeClosed, ?_⟩,
    typeClosed, valueClosed, ?_, ?_, ?_, safe, nameBound den.name, ?_⟩
  · cases kind : d.kind <;> simp [kind, plainKind] at ordinary ⊢
  · cases kind : d.kind <;> simp [kind, plainKind] at ordinary ⊢
    exact bound (valueClosed _ _ kind)
  all_goals
    cases kind : d.kind <;> simp [kind, plainKind] at ordinary ⊢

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
  obtain ⟨identity, flag, noTheorem, ordinary, defValue, opaqueValue, row, den, layout, checks, identityOK⟩ :=
    immediate_install_model hrep.2.2.1.core.keys hden himm
  have noFp : fp = false := by cases fp <;> simp_all
  subst fp
  cases r with
  | Err _ =>
    have fail := install_immediate_error hrep flag hcall
    exact ⟨fail.2.1, (fun h => by cases h), fun _ _ => fail⟩
  | Ok u =>
    cases u
    obtain ⟨typeCall, valueCall, a, ctx, t, out, growA, repA, valid, ins, result⟩ :=
      install_immediate_pass hrep flag identity ordinary opaqueValue hcall
    obtain ⟨growT, _, repT, validRaw⟩ := validate_signature_rep_frame repA valid
    obtain ⟨_, validated⟩ := validRaw rfl
    let rowRaw := immediateRow rawRow val isThm
    let prepared : parse.Input := { a with t := t }
    have growPrep : ArenasExtend s prepared := growA.trans growT
    have denPrep : DenotesRow prepared rowRaw row := den.mono growPrep
    have phys := repT.2.2.1.core
    have typeClosed : TermClosed prepared.t rowRaw.ty :=
      termClosed_mono (check_closed_ok hrep.2.2.1.core.terms.store typeCall) growPrep.2.2.1
    have valueClosed (v : U32) (hints : env.Hints)
        (eq : rowRaw.kind = .Definition v hints) : TermClosed prepared.t v :=
      termClosed_mono (check_closed_ok hrep.2.2.1.core.terms.store (valueCall v (defValue v hints eq)))
        growPrep.2.2.1
    have safe (text : Str) (named : arenaCell prepared.env.names rowRaw.name.val = some text)
        (reserved : text ∈ reservedTexts) : rowRaw.unsafe_ = false ∧ rowRaw.«partial» = false := by
      obtain ⟨read, atName, _, noneShape⟩ := flagged_validation_name flag validated
      have eq := Option.some.inj (named.symm.trans atName)
      subst read
      obtain ⟨_, shape⟩ := reserved_shape_reserved reserved
      cases Result.ok_injective (noneShape.symm.trans shape)
    obtain ⟨names, handles, admitted⟩ := plain_row_admissible phys denPrep ordinary typeClosed valueClosed safe
    have ord := insert_decl_env ins
    have fresh := install_fresh_name phys repT.2.2.2.1 hinv denPrep.name ord
    have denA : DenotesRow a rowRaw row := den.mono growA
    have reserved := flagged_model_reserved (before := Model.allRows k.entries)
      repA.2.2.1.core.keys.tables denA.name flag validated
    let entry : Model.Entry := ⟨d, [row], true, []⟩
    obtain ⟨growOut, repOut⟩ :=
      install_checked_single (entry := entry) repT ins names handles ordinary admitted denPrep rfl rfl
        ((identityOK k.entries).of_arenasExtend growPrep)
    have countStep : RepStep out s' := result.symm ▸ RepStep.of_count s'.count
    exact ⟨growPrep.trans (growOut.trans (ArenasExtend.of_repFields countStep.fields)),
      fun _ => ⟨[], [row], _, List.nil_subset _, layout _ fresh reserved, checks _, repOut.of_repStep countStep⟩,
      fun _ h => by cases h⟩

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

/-- Quotient helper 1 (`quotient.check_eq`, `quotient.rs:255-282`; `stateful-layer-m1a.md` §6.4):
verifies by structural α-equality (`Terms::same_structure`) that `eqInfo` and `eqCtor` match the
canonical `Eq` schema at universe `eu`, preserving `EnginePhysOK` and `TermsPrefix`. When
`eqCtor.params` is the single parameter `p` whose `.Param p` level is `eu`,
`Terms::instantiate_levels` takes its `verified_level_subst::identity` fast path (no `make_max`
normalization; `Check.instantiate_levels_identity`) and `same_structure` pins `eqCtorTy`
syntactically to `Model.expectedEqReflType eqNm [uNm]`. -/
theorem quotient_check_eq_sim {s : parse.Input} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {eq eu : U32} {eqInfo eqCtor : env.Decl}
    {eqNm uNm : Model.Name} {eqTy eqCtorTy : Model.Term}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (henv : ck.en.env = s.env)
    (heq : DenotesName s eq eqNm)
    (heu : DenotesLevel { s with t := ck.en.t } eu (.param uNm))
    (hinfoH : DeclHandlesIn ck.en.t eqInfo ∧ DeclNamesIn (arenaLen ck.en.env.names) eqInfo)
    (hctorH : DeclHandlesIn ck.en.t eqCtor ∧ DeclNamesIn (arenaLen ck.en.env.names) eqCtor)
    (hinfoTy : DenotesTerm { s with t := ck.en.t } eqInfo.ty eqTy)
    (hctorTy : DenotesTerm { s with t := ck.en.t } eqCtor.ty eqCtorTy)
    (hcall : quotient.check_eq ck eq eu eqInfo eqCtor = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    (r = .Ok () →
      eqTy = Model.expectedEqType eqNm ([uNm]) ∧
      ∀ p, eqCtor.params.val = [p] →
        arenaCell ck.en.t.u.levels eu.val = some (.Param p) →
        eqCtorTy = Model.expectedEqReflType eqNm ([uNm])) := by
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

/-- Quotient helper 3 (`quotient.check_primitive`, `quotient.rs:163-244`;
`stateful-layer-m1a.md` §6.4, `stateful-layer-m6.md` §2.3): verifies universe arity, prerequisite
`Quot`/`Quot.mk` kinds, canonical `Eq` shape (via `quotient_check_eq_sim`, using `hinv : Model.Inv k`
to align the safe inductive former/constructor universe parameters so `instantiate_levels` takes its
identity fast path), and `d.ty` (via `quotient_check_quotient_type_sim`) on a local default store at
`Context::LIVE`, preserving `Rep` on `Ok` and `IndFailCore` on `Err` with `s'.env = s.env` and
`ArenasExtend s s'`. -/
theorem quotient_check_primitive_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {kind : Str} {quot mk : U32} {eq : Option U32}
    {sig : Model.Signature} {qk : Model.QuotKind} {quotNm mkNm : Model.Name}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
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
