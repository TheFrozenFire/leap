import Layered.Check.InstallDecls
import Layered.Check.QuotientDeclareSound
import Layered.Check.QuotientReplayFrame
import Layered.Check.RawDecls
import Layered.Check.WorkerRetry
import Layered.Check.StageLit
import Layered.Check.ValidateFrameProof
import Layered.Nbe.Physical.EngineTermsFrame
import Layered.Check.CallFacts

/-!
# Closed Declarations across `quotient::declare` (`quotient.rs:44-77`)

A quotient primitive's type is compared with the canonical signature of its kind, whose constants are the
prerequisites `Quot`, `Quot.mk` and `Eq` that `check_primitive` reads as declared rows, and which has no literal.
The checks intern the prerequisites' names and grow the term store, so the older rows and marks keep their
declarations and spellings, and the inserted row names only declared constants.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### Constants and literals of a decoded term -/

/-- The constants a raw term names. -/
def rawConsts : RawTerm → List U32
  | .const n _ => [n]
  | .app f a => rawConsts f ++ rawConsts a
  | .lam t b => rawConsts t ++ rawConsts b
  | .pi t b => rawConsts t ++ rawConsts b
  | .letE t v b => rawConsts t ++ rawConsts v ++ rawConsts b
  | .proj n _ s => n :: rawConsts s
  | _ => []

/-- Whether a raw term has a literal. -/
def rawLit : RawTerm → Bool
  | .natLit _ => true
  | .strLit _ => true
  | .app f a => rawLit f || rawLit a
  | .lam t b => rawLit t || rawLit b
  | .pi t b => rawLit t || rawLit b
  | .letE t v b => rawLit t || rawLit v || rawLit b
  | .proj _ _ s => rawLit s
  | _ => false

/-- Every node below a decoded root decodes to a subterm of the root's term. -/
theorem raw_below {nodes : Nat → Option expr_ast.Node} {root : U32} {raw : RawTerm}
    (hr : RawTermDenotes nodes root raw) {e : U32} (hb : NodeBelow nodes root e) :
    ∃ sub, RawTermDenotes nodes e sub ∧ (∀ n ∈ rawConsts sub, n ∈ rawConsts raw) ∧
      (rawLit sub = true → rawLit raw = true) := by
  induction hb with
  | root => exact ⟨raw, hr, fun _ h => h, id⟩
  | child _ cell mem ih =>
    obtain ⟨sub, hs, hc, hl⟩ := ih
    cases hs with
    | bound hx | free hx | sort hx | const hx | natLit hx | strLit hx =>
      rw [cell] at hx; cases hx; simp [nodeChildren] at mem
    | app hx hf ha =>
      rw [cell] at hx; cases hx
      simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨_, hf, fun n h => hc n (by simp [rawConsts, h]), fun h => hl (by simp [rawLit, h])⟩
      · exact ⟨_, ha, fun n h => hc n (by simp [rawConsts, h]), fun h => hl (by simp [rawLit, h])⟩
    | lam hx hf ha =>
      rw [cell] at hx; cases hx
      simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨_, hf, fun n h => hc n (by simp [rawConsts, h]), fun h => hl (by simp [rawLit, h])⟩
      · exact ⟨_, ha, fun n h => hc n (by simp [rawConsts, h]), fun h => hl (by simp [rawLit, h])⟩
    | pi hx hf ha =>
      rw [cell] at hx; cases hx
      simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨_, hf, fun n h => hc n (by simp [rawConsts, h]), fun h => hl (by simp [rawLit, h])⟩
      · exact ⟨_, ha, fun n h => hc n (by simp [rawConsts, h]), fun h => hl (by simp [rawLit, h])⟩
    | letE hx ht hv hb' =>
      rw [cell] at hx; cases hx
      simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact ⟨_, ht, fun n h => hc n (by simp [rawConsts, h]), fun h => hl (by simp [rawLit, h])⟩
      · exact ⟨_, hv, fun n h => hc n (by simp [rawConsts, h]), fun h => hl (by simp [rawLit, h])⟩
      · exact ⟨_, hb', fun n h => hc n (by simp [rawConsts, h]), fun h => hl (by simp [rawLit, h])⟩
    | proj hx hs' =>
      rw [cell] at hx; cases hx
      simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at mem
      subst mem
      exact ⟨_, hs', fun n h => hc n (by simp [rawConsts, h]), fun h => hl (by simp [rawLit, h])⟩

/-- A constant named below a decoded root is a constant of its term. -/
theorem raw_reach {nodes : Nat → Option expr_ast.Node} {root : U32} {raw : RawTerm}
    (hr : RawTermDenotes nodes root raw) {n : U32} (h : ConstReach nodes root n) : n ∈ rawConsts raw := by
  have path : ∃ e x, NodeBelow nodes root e ∧ nodes e.val = some x ∧ n ∈ nodeConsts x := by
    clear hr
    induction h with
    | here hx hn => exact ⟨_, _, .root, hx, hn⟩
    | child hx hc _ ih =>
      obtain ⟨e, x, hb, hex, hn⟩ := ih
      exact ⟨e, x, hb.lift hx hc, hex, hn⟩
  obtain ⟨e, x, hb, hex, hn⟩ := path
  obtain ⟨sub, hs, hc, -⟩ := raw_below hr hb
  apply hc
  cases hs with
  | const hx => rw [hex] at hx; cases hx; simpa [nodeConsts, rawConsts] using hn
  | proj hx _ => rw [hex] at hx; cases hx; simp only [nodeConsts, List.mem_singleton] at hn; simp [rawConsts, hn]
  | bound hx | free hx | sort hx | natLit hx | strLit hx | app hx _ _ | lam hx _ _ | pi hx _ _ | letE hx _ _ _ =>
    rw [hex] at hx; cases hx; simp [nodeConsts] at hn

/-- A literal below a decoded root is a literal of its term. -/
theorem raw_literal {nodes : Nat → Option expr_ast.Node} {root : U32} {raw : RawTerm}
    (hr : RawTermDenotes nodes root raw) {nm : Lean.Name} (h : LiteralAt nodes root nm) : rawLit raw = true := by
  obtain ⟨e, hb, needs⟩ := h
  obtain ⟨sub, hs, -, hl⟩ := raw_below hr hb
  apply hl
  rcases needs with ⟨⟨k, cell⟩, -⟩ | ⟨⟨x, cell⟩, -⟩ <;> cases hs <;> simp_all [rawLit]

theorem quotSig_noLit (kind : Str) (quot mk eq u v : U32) : rawLit (quotSigRaw kind quot mk eq u v) = false := by
  unfold quotSigRaw
  split_ifs <;> rfl

theorem quotSig_consts {kind : Str} {quot mk eq u v n : U32}
    (hkind : kind = toStr "type" ∨ kind = toStr "ctor" ∨ kind = toStr "lift" ∨ kind = toStr "ind")
    (h : n ∈ rawConsts (quotSigRaw kind quot mk eq u v)) :
    (kind ≠ toStr "type" ∧ n = quot) ∨ ((kind = toStr "lift" ∨ kind = toStr "ind") ∧ n = mk) ∨ n = eq := by
  unfold quotSigRaw at h
  split_ifs at h with h1 h2 h3
  · simp [quotTypeRaw, quotRelRaw, rawConsts] at h
  · simp only [quotCtorRaw, quotRelRaw, rawConsts, List.nil_append, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at h
    exact .inl ⟨h1, h⟩
  · simp only [quotLiftRaw, quotRelRaw, rawConsts, List.nil_append, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_append] at h
    rcases h with h | h
    · exact .inr (.inr h)
    · exact .inl ⟨h1, h⟩
  · have hind : kind = toStr "ind" := by
      rcases hkind with h' | h' | h' | h'
      · exact absurd h' h1
      · exact absurd h' h2
      · exact absurd h' h3
      · exact h'
    simp only [quotIndRaw, quotRelRaw, rawConsts, List.nil_append, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_append] at h
    rcases h with h | h | h
    · exact .inl ⟨h1, h⟩
    · exact .inr (.inl ⟨.inr hind, h⟩)
    · exact .inl ⟨h1, h⟩

/-! ### Interning names -/

/-- Interning names keeps the declarations and the name tables, and only adds names. -/
def NameStep (ev ev' : env.Environment) : Prop :=
  DeclsKept ev ev' ∧ NamesGrow ev ev' ∧ NameTablesOK ev' ∧ ArenaExtends ev.names ev'.names ∧
    ArenaExtends ev.name_keys ev'.name_keys

theorem NameStep.refl {ev : env.Environment} (hnt : NameTablesOK ev) : NameStep ev ev :=
  ⟨DeclsKept.refl ev, NamesGrow.refl ev, hnt, ArenaExtends.refl _, ArenaExtends.refl _⟩

theorem NameStep.trans {a b c : env.Environment} (h1 : NameStep a b) (h2 : NameStep b c) : NameStep a c := by
  have hc : c.checking_cache = a.checking_cache ∨ c.checking_cache = none := by
    rcases h2.1.2 with e2 | e2
    · rcases h1.1.2 with e1 | e1
      · exact .inl (e2.trans e1)
      · exact .inr (e2.trans e1)
    · exact .inr e2
  exact ⟨⟨h2.1.1.trans h1.1.1, hc⟩, h1.2.1.trans h2.2.1, h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
    h1.2.2.2.2.trans h2.2.2.2.2⟩

theorem NameStep.of_str {ev ev' : env.Environment} {pre n : U32} {part : Str} (hnt : NameTablesOK ev)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) : NameStep ev ev' := by
  obtain ⟨hk, hg, hkeep, -⟩ := str_name_interns h
  obtain ⟨hnt', -, -, xk⟩ := str_name_tables hnt h
  exact ⟨hk, hg, hnt', (hkeep hnt.1).2, xk⟩

theorem name_loop_step (s : Str) (bytes : Slice U8) :
    ∀ (ev : env.Environment) (n : U32) (start i : Usize) (out : U32 × env.Environment),
      NameTablesOK ev → env.Environment.name_loop s ev bytes n start i = Result.ok out → NameStep ev out.2 := by
  partial_induct env.Environment.name_loop
  intro loop ih ev n start i out hnt h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact NameStep.refl hnt)
    | exact ih _ _ _ _ _ hnt h
    | exact (NameStep.of_str hnt ‹env.Environment.str_name _ _ _ = Result.ok _›).trans
        (ih _ _ _ _ _ (NameStep.of_str hnt ‹env.Environment.str_name _ _ _ = Result.ok _›).2.2.1 h)

theorem env_name_step {ev ev' : env.Environment} {s : Str} {n : U32} (hnt : NameTablesOK ev)
    (h : env.Environment.name ev s = Result.ok (n, ev')) : NameStep ev ev' := by
  unfold env.Environment.name at h
  unwind h
  · exact name_loop_step s _ ev 0#u32 0#usize 0#usize (n, ev') hnt h
  · cases Result.ok_injective h; exact NameStep.refl hnt

theorem NameStep.spelled {ev ev' : env.Environment} (hs : NameStep ev ev') (hnt : NameTablesOK ev) {nm : Lean.Name}
    (hnm : nm ∈ strLitNames) (sp : Spelled ev nm) : Spelled ev' nm :=
  Spelled.intern hnt hs.2.2.1 hs.1.1 hs.2.2.2.1 hs.2.2.2.2 hs.2.1 (strLit_fixed nm hnm) sp

/-! ### The term store across the checks -/

theorem infer_sort_nodes {stage checked : check.Checker} {ty l : U32}
    (call : check.Checker.infer_sort stage ty true = Result.ok (.Ok l, checked))
    (store : StoreOK stage.en.t.u.levels stage.en.t.scope) (levels : LevelArenaWF stage.en.t.u.levels)
    (inst : InstOK stage.en.t) :
    ArenaExtends stage.en.t.scope.nodes checked.en.t.scope.nodes ∧ StoreOK checked.en.t.u.levels checked.en.t.scope ∧
      LevelArenaWF checked.en.t.u.levels ∧ InstOK checked.en.t := by
  obtain ⟨mid, normalized, v, w, inferred, head, writes⟩ := infer_sort_level_steps call
  have kept := (engine_whnf_terms_frame head).trans (engine_infer_terms_frame inferred)
  rw [kept] at writes
  obtain ⟨scope, store', levels', memo, -⟩ := writes.ok store levels inst
  refine ⟨?_, store', levels', memo⟩
  rw [scope]
  exact ArenaExtends.refl _

theorem check_primitive_grows {input output : parse.Input} {d : env.Decl} {kind : Str} {quot mk : U32}
    {eq : Option U32} (run : quotient.check_primitive input d kind quot mk eq = Result.ok (.Ok (), output))
    (store : StoreOK input.t.u.levels input.t.scope) (levels : LevelArenaWF input.t.u.levels)
    (inst : InstOK input.t)
    (rows : ∀ key row, env.Environment.get input.env key = Result.ok (.Ok row) →
      ∃ T, RawTermDenotes (arenaCell input.t.scope.nodes) row.ty T)
    {T : RawTerm} (type : RawTermDenotes (arenaCell input.t.scope.nodes) d.ty T) :
    ArenaExtends input.t.scope.nodes output.t.scope.nodes ∧ StoreOK output.t.u.levels output.t.scope ∧
      LevelArenaWF output.t.u.levels ∧ InstOK output.t := by
  obtain ⟨start, s, ps, base, stage, checked, l, -, -, -, -, -, store6, levels6, inst6, nodes6, -, -, sorted, hout⟩ :=
    quotient_primitive_sort_entry run store levels inst rows type
  obtain ⟨nodes7, s7, l7, i7⟩ := infer_sort_nodes sorted store6 levels6 inst6
  rw [hout]
  exact ⟨nodes6.trans nodes7, s7, l7, i7⟩

/-! ### Marks across a growing store -/

theorem DepClosed.present {a : parse.Input} (h : DepClosed a) {u : U32} (hm : DepMarked a u) :
    ∃ x, arenaCell a.t.scope.nodes u.val = some x := by
  unfold DepClosed at h
  unfold DepMarked at hm
  cases hr : a.recording_deps
  · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h hm
    exact (h.present u hm).resolve_left List.not_mem_nil
  · simp only [hr, ↓reduceIte] at h hm
    exact h.1.2 u hm

theorem nodeBelow_back {a b : verified_arena.Arena expr_ast.Node} {root e : U32}
    (growth : ArenaExtends a b) {raw : RawTerm} (decoded : RawTermDenotes (arenaCell a) root raw)
    (below : NodeBelow (arenaCell b) root e) :
    NodeBelow (arenaCell a) root e ∧ ∃ x, arenaCell a e.val = some x := by
  suffices NodeBelow (arenaCell a) root e ∧ ∃ r, RawTermDenotes (arenaCell a) e r by
    obtain ⟨path, _, denotes⟩ := this
    exact ⟨path, rawTermDenotes_cell denotes⟩
  induction below with
  | root => exact ⟨.root, _, decoded⟩
  | child _ cell child ih =>
    obtain ⟨path, _, parent⟩ := ih
    obtain ⟨x, old⟩ := rawTermDenotes_cell parent
    have eq := Option.some.inj ((growth _ _ old).symm.trans cell)
    subst x
    exact ⟨.child path old child, decode_child parent old child⟩

/-- Literal admission across a step that grows the store, keeps the marks and the string flag, and keeps every
spelling. -/
theorem LiteralAdmission.grow_cells {a b : parse.Input} (hok : StoreOK a.t.u.levels a.t.scope) (hdc : DepClosed a)
    (hlit : LiteralAdmission a) (hx : ArenaExtends a.t.scope.nodes b.t.scope.nodes)
    (hmark : ∀ u, DepMarked b u → DepMarked a u) (hflag : b.string_package = a.string_package)
    (hsp : ∀ nm ∈ strLitNames, Spelled a.env nm → Spelled b.env nm) : LiteralAdmission b := by
  refine ⟨fun hf nm mem => hsp nm mem (hlit.cached (hflag ▸ hf) nm mem), fun u nm hm hl => ?_⟩
  have hma := hmark u hm
  obtain ⟨y, hy⟩ := hdc.present hma
  obtain ⟨raw, hraw⟩ := hok.terms.decodes u (arenaCell_some_lt hok.terms.nodesWF hy)
  obtain ⟨e, below, needs⟩ := hl
  obtain ⟨below', x, hx'⟩ := nodeBelow_back hx hraw below
  have hcell : ∀ z, arenaCell b.t.scope.nodes e.val = some z → arenaCell a.t.scope.nodes e.val = some z :=
    fun z hz => by rw [hx' , Option.some.inj ((hx _ _ hx').symm.trans hz)]
  have needs' : ((∃ k, arenaCell a.t.scope.nodes e.val = some (.Nat k)) ∧ nm ∈ natLitNames) ∨
      ((∃ s, arenaCell a.t.scope.nodes e.val = some (.Str s)) ∧ nm ∈ strLitNames) := by
    rcases needs with ⟨⟨k, cell⟩, mem⟩ | ⟨⟨s, cell⟩, mem⟩
    · exact .inl ⟨⟨k, hcell _ cell⟩, mem⟩
    · exact .inr ⟨⟨s, hcell _ cell⟩, mem⟩
  have hnm : nm ∈ strLitNames := by
    rcases needs with ⟨-, mem⟩ | ⟨-, mem⟩
    · exact natLit_strLit _ mem
    · exact mem
  exact hsp nm hnm (hlit.memo u nm hma ⟨e, below', needs'⟩)

/-! ### `quotient.declare` -/

/-- `quotient::declare` (`quotient.rs:44-77`) keeps the declarations closed, the dependency marks closed and their
literal support: the primitive's type is the canonical signature, which names only the declared prerequisites and has
no literal; the interned prerequisite names keep every spelling; and the checks only grow the store. -/
theorem quotient_declsClosed {inp out : parse.Input} {d : env.Decl} {kind : Str} {k : String}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hnt : NameTablesOK inp.env) (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (henv : EnvOK inp.t inp.env ctx rows)
    (hdc : DeclsClosed inp.t inp.env) (hdep : DepClosed inp) (hlit : LiteralAdmission inp)
    (hroot : inp.root = false) (hk : d.kind = .Quot k) (hks : ∃ x, StdModel.strOfString k = Result.ok x)
    (h : quotient.declare inp d kind = Result.ok (.Ok (), out)) :
    DeclsClosed out.t out.env ∧ DepClosed out ∧ LiteralAdmission out := by
  have hELive := envOK_live_of_nameTablesOK henv hnt
  obtain ⟨quot', mk', eq', u, v, -, -, -, -, -, -, -, -, -, hname, -, -, -, hsig, hDq, hDm, ⟨eqi, -, -, -, -, hEqRow, -⟩, -, hpart, hEnv',
    hfresh, -⟩ := quotient_declare_sound hok hlw hinst hELive hk hks hroot h
  obtain ⟨spelling, quot, mk, eq, ctor, eA, eB, eC, checked, t, envOut, -, -, -, pick, foundMk, foundEq, -, -, -, -, -,
    primitive, -, validate, inserted, returned⟩ := quotient_declare_nonroot_calls hroot h
  -- the interned names
  have stepA : NameStep inp.env eA := by
    rcases pick with ⟨-, -, rfl⟩ | ⟨-, found⟩
    · exact NameStep.refl hnt
    · exact env_name_step hnt found
  have stepB := stepA.trans (env_name_step stepA.2.2.1 foundMk)
  have stepC := stepB.trans (env_name_step stepB.2.2.1 foundEq)
  have hrowsC : EnvRows eC rows := henv.table.kept stepC.1
  -- the store across the primitive check and the validation
  obtain ⟨xP, okP, lwP, instP⟩ := check_primitive_grows (input := { inp with env := eC }) primitive hok hlw hinst
    (fun key row hget => by
      obtain ⟨raw, hraw, -⟩ := henv.tyClosed key row ((env_get_rows hrowsC key row).mp hget)
      exact ⟨raw, hraw⟩) hsig
  obtain ⟨-, -, -, xV, -⟩ := builtinsValidateFrame _ _ _ _ _ _ validate okP lwP instP
  subst returned
  have hx : ArenaExtends inp.t.scope.nodes t.scope.nodes := xP.trans xV
  -- the inserted row
  have hcP := quotient_primitive_frame primitive
  have hvw : checked.views = inp.views := by rw [hcP]
  have hflag : checked.string_package = inp.string_package := by rw [hcP]
  have hcEnv : checked.env = eC := by rw [hcP]
  rw [hcEnv] at inserted
  obtain ⟨-, outRows, -, map, keys, -⟩ := env_insert_rows hrowsC inserted
  have hdcC : DeclsClosed inp.t eC :=
    DeclsClosed.intern hdc hnt stepC.2.2.1 stepC.1.1 stepC.2.2.2.1 stepC.2.2.2.2 stepC.2.1
  have hroots : ∀ root ∈ declRoots d, root = d.ty := by
    intro root mem
    simpa [declRoots, hk] using mem
  have hkindStr : kind = toStr "type" ∨ kind = toStr "ctor" ∨ kind = toStr "lift" ∨ kind = toStr "ind" := by
    rcases hname with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl h1))
    · exact .inr (.inr (.inr h1))
  have hdcOut : DeclsClosed inp.t envOut := by
    refine DeclsClosed.insert_row hdcC hrowsC outRows hfresh map keys (fun hp => by rw [hpart] at hp; cases hp)
      (by simp [declMeta, hk]) (fun root mem n hn => ?_) (fun root mem nm hl => ?_)
    · rw [hroots root mem] at hn
      rcases quotSig_consts hkindStr (raw_reach hsig hn) with ⟨hne, hnq⟩ | ⟨hli, hnm⟩ | hne
      · obtain ⟨dq, hq, -⟩ := hDq hne
        rw [hnq]
        exact .inl ⟨dq, hq⟩
      · obtain ⟨dm, hm, -⟩ := hDm hli
        rw [hnm]
        exact .inl ⟨dm, hm⟩
      · rw [hne]
        exact .inl ⟨eqi, hEqRow⟩
    · rw [hroots root mem] at hl
      have := raw_literal hsig hl
      rw [quotSig_noLit] at this
      cases this
  have hdk := quotient_declare_depKeep h
  have hdecl : ∀ n, Declared inp n → Declared { checked with t, env := envOut } n := by
    intro n hn
    obtain ⟨x, hxr⟩ := declared_rows henv.table hn
    refine declared_of_rows (b := { checked with t, env := envOut }) outRows hvw hn ⟨x, ?_⟩
    have hne : n ≠ d.name := by rintro rfl; rw [hfresh] at hxr; cases hxr
    rw [Function.update_of_ne hne]
    exact hxr
  refine ⟨DeclsClosed.grow hdcOut hEnv' hx, DepClosed.grow hdep hok hx hdecl hdk.1 hdk.2.2 hdk.2.1, ?_⟩
  refine LiteralAdmission.grow_cells hok hdep hlit hx (fun u hu => ?_) hflag
    (fun nm hnm sp => spelled_insert hrowsC inserted (stepC.spelled hnt hnm sp))
  unfold DepMarked at hu ⊢
  rw [hcP] at hu
  exact hu

/-! ### The unpacked name map -/

theorem env_str_name_flat {ev ev' : env.Environment} {pre n : U32} {part : Str} (hnt : NameTablesOK ev)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) : ev'.name_map.flat = ev.name_map.flat := by
  unfold env.Environment.str_name at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact (intern_name_callFrame hnt h).1

theorem name_loop_flat (s : Str) (bytes : Slice U8) :
    ∀ (ev : env.Environment) (n : U32) (start i : Usize) (out : U32 × env.Environment),
      NameTablesOK ev → env.Environment.name_loop s ev bytes n start i = Result.ok out →
      out.2.name_map.flat = ev.name_map.flat := by
  partial_induct env.Environment.name_loop
  intro loop ih ev n start i out hnt h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; rfl)
    | exact ih _ _ _ _ _ hnt h
    | exact (ih _ _ _ _ _ (NameStep.of_str hnt ‹env.Environment.str_name _ _ _ = Result.ok _›).2.2.1 h).trans
        (env_str_name_flat hnt ‹env.Environment.str_name _ _ _ = Result.ok _›)

theorem env_name_flat {ev ev' : env.Environment} {s : Str} {n : U32} (hnt : NameTablesOK ev)
    (h : env.Environment.name ev s = Result.ok (n, ev')) : ev'.name_map.flat = ev.name_map.flat := by
  unfold env.Environment.name at h
  unwind h
  · exact name_loop_flat s _ ev 0#u32 0#usize 0#usize (n, ev') hnt h
  · cases Result.ok_injective h; rfl

/-- `quotient::declare` on a session input keeps the name map's flat table: the prerequisites' names are interned
into the local table, and the checks and the insertion leave the map. -/
theorem quotient_nameMapFlat {inp out : parse.Input} {d : env.Decl} {kind : Str} (hnt : NameTablesOK inp.env)
    (hroot : inp.root = false) (h : quotient.declare inp d kind = Result.ok (.Ok (), out)) :
    out.env.name_map.flat = inp.env.name_map.flat := by
  obtain ⟨spelling, quot, mk, eq, ctor, eA, eB, eC, checked, t, envOut, -, -, -, pick, foundMk, foundEq, -, -, -, -, -,
    primitive, -, -, inserted, returned⟩ := quotient_declare_nonroot_calls hroot h
  have stepA : NameStep inp.env eA ∧ eA.name_map.flat = inp.env.name_map.flat := by
    rcases pick with ⟨-, -, rfl⟩ | ⟨-, found⟩
    · exact ⟨NameStep.refl hnt, rfl⟩
    · exact ⟨env_name_step hnt found, env_name_flat hnt found⟩
  have fB := env_name_flat stepA.1.2.2.1 foundMk
  have stepB := stepA.1.trans (env_name_step stepA.1.2.2.1 foundMk)
  have fC := env_name_flat stepB.2.2.1 foundEq
  have hcEnv : checked.env = eC := by rw [quotient_primitive_frame primitive]
  rw [hcEnv] at inserted
  have map : envOut.name_map = eC.name_map := insert_nameMap inserted
  subst returned
  rw [map, fC, fB, stepA.2]

end Layered.Check
