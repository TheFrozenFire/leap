import Layered.Stateful.Marks
import Layered.Stateful.HostBridge
import Layered.Check.QueryRead
import Layered.Check.QueryRetry
import Layered.Check.Instantiate
import Layered.Check.PooledVerdicts
import Layered.Check.RawReaders
import Layered.Stateful.CallFrames
import Layered.Session.ValidateMap

/-!
# Milestone 3 simulation blueprint: queries and inspections (`parse/query.rs`, `parse.rs`)

Decomposes the three query entry points (`whnf_under`, `infer_under`, `is_def_eq_under`) and the
read-only inspections (`get_decl`, `get_level`, `get_node`) into routine lemmas over `Rep`,
`RepFailed`, `Model.Step`, and `Model.Answers`:
- `check_string_literals` preservation of `Rep` (including `LiteralAdmission` when `string_package`
  flips from `false` to `true`);
- `live_known` + `pooled_verdicts` establishing `HolderOK` and `KnownNamesIn` for the query store;
- `parse.query.open` opening `n` λ/let binders and preserving `EnginePhysOK` + `TermsPrefix`;
- `parse.query.check_levels` guaranteeing universe-parameter membership;
- `parse.query.answer` physical frame (on `Ok` and `Err`) and soundness (`Model.Answers` on `Ok`);
- `parse.query.Input.query_loop0_loop0` on-demand native-verdict loop (combining `answer` with
  `native_authorized_phys_frame` and `rep_phys_after_refused_query`);
- `get_decl`, `get_level`, and `get_node`.

The entry points `whnf_under`, `infer_under` and `is_def_eq_under` run `flush` first; their
simulation theorems are in `Layered.Stateful.Flush`. `query` refuses invalid or duplicate parameters
and free locals (`parse/query.rs`) before `check_string_literals`, which gives `ps.Nodup`, the
parameter denotations and closedness on the `Ok` path.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check Layered.Sim Layered.Stateful.HostBridge

namespace Layered.Stateful

/-! ### Query pre-checks and store setup -/

section

open Layered.Session

private theorem exprFp_string_flag {s : parse.Input} {flag : Bool} {e : U32} {h : U128}
    (fp : ExprFp s e h) : ExprFp { s with string_package := flag } e h := by
  induction fp with
  | bound cell hash => exact .bound cell hash
  | free cell hash => exact .free cell hash
  | sort cell level hash => exact .sort cell level hash
  | const cell args fp hash folded => exact .const cell args fp hash folded
  | app cell _ _ hash ihF ihA => exact .app cell ihF ihA hash
  | lam cell _ _ hash ihD ihB => exact .lam cell ihD ihB hash
  | pi cell _ _ hash ihD ihB => exact .pi cell ihD ihB hash
  | letE cell _ _ _ hash ihT ihV ihB => exact .letE cell ihT ihV ihB hash
  | proj cell owner _ hash ih => exact .proj cell owner ih hash
  | nat cell hash => exact .nat cell hash
  | str cell hash => exact .str cell hash

private theorem string_support_receipt {s s' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (tables : NameTablesOK s.env)
    (cached : s.string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm)
    (h : parse.Input.string_literal_support s = .ok (r, s')) :
    s' = { s with string_package := s'.string_package } ∧
      (s'.string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm) ∧
      (r = .Ok () → s'.string_package = true) := by
  have ⟨same, status⟩ : s' = { s with string_package := s'.string_package } ∧
      (r = .Ok () ↔ s'.string_package = true) := by
    have hr := h
    unfold parse.Input.string_literal_support at hr
    unwind hr
    all_goals
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hr)
      refine ⟨rfl, ?_⟩
      constructor <;> intro hx <;> first | assumption | rfl | contradiction
  refine ⟨same, fun hflag => ?_, status.mp⟩
  cases status.mpr hflag
  exact string_support_spelled tables cached h

private theorem check_string_walk (s : parse.Input) (tables : NameTablesOK s.env)
    (cached : s.string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm) :
    ∀ (todo : alloc.vec.Vec U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (out : Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.check_string_literals_loop todo s seen = .ok out →
        litOut out = { s with string_package := (litOut out).string_package } ∧
          ((litOut out).string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm) ∧
          (match out with
          | .inl _ => True
          | .inr (r, out) => r = .Ok () → out.string_package = true) := by
  partial_induct parse.Input.check_string_literals_loop
  intro loop ih todo seen out h
  have receipt {r out} (hr : parse.Input.string_literal_support s = .ok (r, out)) :=
    string_support_receipt tables cached hr
  unwind h using [receipt]
  all_goals first
    | exact ih _ _ _ h
    | (cases Result.ok_injective h; exact ⟨rfl, cached, trivial⟩)
    | (cases Result.ok_injective h; assumption)

private theorem rep_string_flag {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (flag : Bool) (hrep : Rep s k g ctr) (cached : flag = true → ∀ nm ∈ strLitNames, Spelled s.env nm) :
    Rep { s with string_package := flag } k g ctr := by
  let out := { s with string_package := flag }
  have hx : ArenasExtend s out := ArenasExtend.refl s
  have fp : FingerprintsAgree s out := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun n d h => by rw [declaration_identity_congr n rfl rfl rfl rfl]; exact h⟩
  obtain ⟨hfalse, kfalse, phys, rows, marks, caches, jobs⟩ := hrep
  refine ⟨hfalse, kfalse, ?_, ?_, ?_, ?_, ?_⟩
  · reframe_rep phys with [hx, fp]
  · reframe_rep rows with [hx, fp]
  · reframe_rep marks with [hx, fp]
  · have lit : LiteralAdmission out := ⟨cached, caches.literals.memo⟩
    have fp' : FingerprintsValidFor out out.fingerprints :=
      ⟨caches.fingerprints.1, caches.fingerprints.2.1, caches.fingerprints.2.2.1,
        fun e h hit => exprFp_string_flag (caches.fingerprints.2.2.2 e h hit)⟩
    reframe_rep caches with [hx, lit, fp']
  · reframe_rep jobs with [hx, fp]

private theorem closedClean_no_string {N : Nat → Option expr_ast.Node} {F : U32 → Prop}
    (closed : ClosedClean N (NodeClean [] True False) F) {e : U32}
    (hasStr : TermHasStr (fun u => N u.val) e) : ¬ F e := by
  have atNode {u : U32} {nd : expr_ast.Node} (found : N u.val = some nd) (hu : F u) :
      NodeClean [] True False nd ∧ ∀ c ∈ nodeChildren nd, F c := by
    obtain ⟨other, cell, clean, children⟩ := closed u hu
    cases Option.some.inj (cell.symm.trans found)
    exact ⟨clean, children⟩
  induction hasStr <;> intro hx
  all_goals
    obtain ⟨clean, children⟩ := atNode (by assumption) hx
    first
    | exact clean
    | exact ‹¬ F _› (children _ (by simp [nodeChildren]))

private theorem check_string_walk_clean {s : parse.Input} {out : parse.Input}
    (hw : TermStoreOK s.t.u.levels s.t.scope) :
    ∀ (todo : alloc.vec.Vec U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
      parse.Input.check_string_literals_loop todo s seen = .ok (.inl out) →
      WalkOK (termCell s.t.scope) (NodeClean [] True False) seen todo.val →
      ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧
        ClosedClean (termCell s.t.scope) (NodeClean [] True False) F := by
  partial_induct parse.Input.check_string_literals_loop
  intro loop ih todo seen h inv
  peel h as ⟨popped, hpop⟩
  obtain ⟨head, rest⟩ := popped
  rcases vec_pop_spec hpop with ⟨rfl, htodo⟩ | ⟨expr, rfl, htodo⟩
  · refine ⟨SetMem seen, fun _ hx => hx, by simp [htodo], ?_⟩
    intro x hx
    obtain ⟨nd, hc, hgood, children⟩ := inv x hx
    exact ⟨nd, hc, hgood, fun c hc => (children c hc).resolve_right (by simp [htodo])⟩
  · simp only [Aeneas.Std.uncurry_apply_pair] at h
    peel h as ⟨inserted, hins⟩
    obtain ⟨fresh, seen1⟩ := inserted
    have hm := hashset_insert_mem _ _ _ lawfulEq_u32 hins
    have advance {next : alloc.vec.Vec U32}
        (restPending : ∀ x ∈ rest.val, x ∈ next.val)
        (newNode : ∃ nd, termCell s.t.scope expr.val = some nd ∧ NodeClean [] True False nd ∧
          ∀ c ∈ nodeChildren nd, SetMem seen1 c ∨ c ∈ next.val)
        (step : loop next seen1 = .ok (.inl out)) :
        ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧
          ClosedClean (termCell s.t.scope) (NodeClean [] True False) F := by
      have oldSeen (x : U32) (hx : SetMem seen x) : SetMem seen1 x := (hm.2.2 x).2 (.inr hx)
      have oldPending (x : U32) (hx : x ∈ todo.val) : SetMem seen1 x ∨ x ∈ next.val := by
        rw [htodo, List.mem_append, List.mem_singleton] at hx
        exact hx.elim (fun h => .inr (restPending x h)) (fun h => .inl ((hm.2.2 x).2 (.inl h)))
      have inv' : WalkOK (termCell s.t.scope) (NodeClean [] True False) seen1 next.val := by
        intro x hx
        rcases (hm.2.2 x).1 hx with rfl | hx
        · exact newNode
        · obtain ⟨nd, hc, hg, kids⟩ := inv x hx
          exact ⟨nd, hc, hg, fun c hc => (kids c hc).elim (fun hs => .inl (oldSeen c hs)) (oldPending c)⟩
      obtain ⟨F, visited, pending, closed⟩ := ih _ _ step inv'
      exact ⟨F, fun x hx => visited x (oldSeen x hx),
        fun x hx => (oldPending x hx).elim (visited x) (pending x), closed⟩
    cases fresh
    · apply advance (fun _ hx => hx) _ h
      obtain ⟨nd, hc, hg, kids⟩ := inv expr (hm.2.1 rfl)
      refine ⟨nd, hc, hg, fun c hc => ?_⟩
      rcases kids c hc with hs | hp
      · exact .inl ((hm.2.2 c).2 (.inr hs))
      · rw [htodo, List.mem_append, List.mem_singleton] at hp
        exact hp.elim Or.inr (fun hc => .inl ((hm.2.2 c).2 (.inl hc)))
    · simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
      obtain ⟨view, hv, h⟩ := bind_eq_ok h
      have hex : ∃ nd, termCell s.t.scope expr.val = some nd := by
        unfold scope_backend.Storage.view_node at hv
        simp only [lift, bind_ok] at hv
        obtain ⟨p, hp, _⟩ := bind_eq_ok hv
        have hcell := arenaCell_of_index (α := scope_backend.PackedNode) hp
        rw [Layered.Terms.cast_usize_val] at hcell
        obtain ⟨raw, hraw⟩ := hw.decodes expr (hw.store.packed.some_lt hcell)
        exact rawTermDenotes_cell hraw
      obtain ⟨nd, hcell⟩ := hex
      have viewOK := view_node_cell hv hcell
      have visit {next : alloc.vec.Vec U32} (clean : NodeClean [] True False nd)
          (hnext : next.val = rest.val ++ nodeChildren nd)
          (step : loop next seen1 = .ok (.inl out)) :=
        advance (fun x hx => hnext ▸ List.mem_append_left _ hx)
          ⟨nd, hcell, clean, fun c hc => .inr (hnext ▸ List.mem_append_right _ hc)⟩ step
      cases view <;> simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at viewOK h
      case App | Lam | Pi =>
        subst nd
        peel h as ⟨v1, hv1⟩
        peel h as ⟨v2, hv2⟩
        exact visit trivial (by rw [Layered.Check.vec_push_val hv2, Layered.Check.vec_push_val hv1]; simp [nodeChildren, List.append_assoc]) h
      case Let =>
        subst nd
        peel h as ⟨v1, hv1⟩
        peel h as ⟨v2, hv2⟩
        peel h as ⟨v3, hv3⟩
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        exact visit trivial (by rw [Layered.Check.vec_push_val hv3, Layered.Check.vec_push_val hv2, Layered.Check.vec_push_val hv1]; simp [nodeChildren, List.append_assoc]) h
      case Proj =>
        subst nd
        peel h as ⟨v1, hv1⟩
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        exact visit (by simp [NodeClean]) (by rw [Layered.Check.vec_push_val hv1]; simp [nodeChildren]) h
      case Bound | Free | «Sort» =>
        subst nd
        exact visit trivial (by simp [nodeChildren]) h
      case Const =>
        obtain ⟨_, _, _, _, _, _, rfl, _⟩ := viewOK
        exact visit (by simp [NodeClean]) (by simp [nodeChildren]) h
      case Nat =>
        obtain ⟨_, rfl⟩ := viewOK
        exact visit trivial (by simp [nodeChildren]) h
      case Str =>
        peel h as ⟨p, hp⟩
        obtain ⟨r, input⟩ := p
        simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at h
        cases Result.ok_injective h

/-- `check_string_literals` mutates at most `s.string_package` (flipping `false → true` only when
the string literal package is admitted in `s.env`), preserving full `Rep`, leaving `t`/`env`
unchanged on both `Ok` and `Err`, and on `.Ok ()` ensuring any string literal in `e` implies
`s'.string_package = true`. -/
theorem check_string_literals_rep_frame {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (he : e.val < termLen s.t.scope)
    (hcall : parse.Input.check_string_literals s e = .ok (r, s')) :
    Rep s' k g ctr ∧ s'.t = s.t ∧ s'.env = s.env ∧
    (r = .Ok () → HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) e →
      s'.string_package = true) := by
  clear he
  have ⟨_, _, phys, _, _, caches, _⟩ := hrep
  unfold parse.Input.check_string_literals at hcall
  by_cases hs : s.string_package = true
  · simp only [hs, ↓reduceIte] at hcall
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨hrep, rfl, rfl, fun _ _ => hs⟩
  · simp only [ite_eq_right hs, lift, bind_ok] at hcall
    obtain ⟨seen, hseen, hcall⟩ := bind_eq_ok hcall
    obtain ⟨out, hout, hcall⟩ := bind_eq_ok hcall
    obtain ⟨same, ready, accepted⟩ := check_string_walk s phys.core.keys.tables caches.literals.cached _ _ _ hout
    cases out with
    | inl input =>
      simp only [litOut] at same ready
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      have ht := congrArg parse.Input.t same
      have henv := congrArg parse.Input.env same
      refine ⟨same.symm ▸ rep_string_flag _ hrep ready, ht, henv, fun _ hasStr => ?_⟩
      have empty : ∀ x, ¬ SetMem seen x := by
        simp only [std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
          std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hseen
        unwind hseen
        all_goals (cases Result.ok_injective hseen; simp [SetMem, KernelModel.FiniteMap.empty])
      obtain ⟨F, _, pending, closed⟩ := check_string_walk_clean phys.core.terms.store.terms _ _ hout
        (fun x hx => absurd hx (empty x))
      exact (closedClean_no_string closed hasStr (pending e (by change e ∈ [e]; simp))).elim
    | inr result =>
      obtain ⟨verdict, input⟩ := result
      simp only [litOut] at same ready
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      have ht := congrArg parse.Input.t same
      have henv := congrArg parse.Input.env same
      refine ⟨same.symm ▸ rep_string_flag _ hrep ready, ht, henv, fun hr _ => ?_⟩
      exact accepted hr

end

/-- `scope_backend.Storage.has_free_at` is preserved across any `TermArenasExtend` onto a
well-formed packed arena (transports the original-operand no-free guard across query retries). -/
theorem has_free_at_of_extends {s₁ s₂ : scope_backend.Storage} {e : U32} {b : Bool}
    (hw₂ : ArenaWF s₂.packed) (hx : TermArenasExtend s₁ s₂)
    (h : scope_backend.Storage.has_free_at s₁ e = .ok b) :
    scope_backend.Storage.has_free_at s₂ e = .ok b := by
  unfold scope_backend.Storage.has_free_at at h ⊢
  simp only [lift, bind_ok] at h ⊢
  obtain ⟨pn, hpn, hf⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  have hcell : arenaCell s₂.packed (UScalar.cast .Usize e).val = some pn :=
    hx.packed _ _ (arenaCell_of_index hpn)
  rw [show verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s₂.packed (UScalar.cast UScalarTy.Usize e) = .ok pn
      from Layered.Terms.arena_index_of_cell hw₂ hcell, bind_ok]
  exact hf

/-- `live_known` and `pooled_verdicts` produce a `Store` satisfying `StorePhysOK`, `HolderOK`,
and `KnownNamesIn` against `s.env` at `Context::LIVE`. -/
theorem query_store_setup {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {known : nbe.Known}
    {vs : std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global}
    {st : nbe.Store}
    (hrep : Rep s k g ctr)
    (hknown : parse.Input.live_known s = .ok known)
    (hpool : parse.Input.pooled_verdicts s known = .ok vs)
    (hst : nbe.Store.with_verdicts known vs = .ok st) :
    StorePhysOK st s.t.scope s.env.names ∧
    HolderOK s.t s.env st.verdict_known st.native ∧
    KnownNamesIn known s.env.names := by
  obtain ⟨_, _, phys, _, _, caches, _⟩ := hrep
  obtain ⟨_, _, holder⟩ := query_store_verdicts caches.baseHolder
    (fun st hm => (caches.pool st hm).holder) hknown hpool hst
  refine ⟨storePhysOK_with_verdicts hst, holder, ?_⟩
  have resolutions := knownResolutions_of_live_known hknown
  have bound (n : U32) (hm : some n ∈ knownOptions known) : n.val < arenaLen s.env.names := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    have bound : i < (knownTexts.map toStr).length := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      simpa [knownOptions, knownTexts] using this
    obtain ⟨txt, htxt⟩ : ∃ txt, (knownTexts.map toStr)[i]? = some txt :=
      ⟨_, List.getElem?_eq_getElem bound⟩
    have read := resolutions i txt (some n) htxt hi
    rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE])] at read
    obtain ⟨_, lookup, ret⟩ := bind_eq_ok read
    cases Result.ok_injective ret
    exact phys.core.keys.tables.1.some_lt (phys.core.keys.tables.2.2.2.2.2.1 _ _ lookup)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro n h <;> exact bound n (by simp [knownOptions, h])

/-! ### `open`, `check_levels`, `answer`, and the query retry loop (`query_loop0_loop0`) -/

private theorem query_local_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {ty out : U32} {value : Option U32}
    (phys : EnginePhysOK rows ck.en) (hTy : ty.val < termLen ck.en.t.scope)
    (hVal : ∀ v, value = some v → v.val < termLen ck.en.t.scope)
    (run : check.Checker.local ck ty value none = .ok (out, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ out.val < termLen ck'.en.t.scope := by
  obtain ⟨after, hPrefix, _, bound⟩ := checker_local_terms_phys_frame phys.terms hTy hVal run
  refine ⟨⟨after, ?_⟩, hPrefix, bound⟩
  unfold check.Checker.local at run
  peel run as ⟨pushed, hPush⟩
  obtain ⟨id, en⟩ := pushed
  unfold nbe.Engine.push_local at hPush
  peel hPush as ⟨step, hStep⟩
  peel hPush as ⟨step, hStep⟩
  peel hPush as ⟨step, hStep⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hPush)
  peel run as ⟨node, hNode⟩
  obtain ⟨v, t⟩ := node
  have hNames := (terms_node_phys_frame (nd := .Free _) phys.terms.terms phys.names.tNames trivial hNode).2.1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨hNames, phys.names.storeNames, phys.names.envRows, phys.names.envNames, phys.names.keys,
    phys.names.known, phys.names.ctxNames, phys.names.params, phys.names.failureNames⟩

private theorem query_subst_frame {rows : U32 → Option env.Decl} {ck : check.Checker} {t : term.Terms}
    {e out : U32} {locals : alloc.vec.Vec U32}
    (phys : EnginePhysOK rows ck.en) (he : e.val < termLen ck.en.t.scope)
    (hl : ∀ x ∈ locals.val, x.val < termLen ck.en.t.scope)
    (run : term.Terms.subst_many ck.en.t e (alloc.vec.Vec.deref locals) = .ok (out, t)) :
    EnginePhysOK rows { ck.en with t := t } ∧ TermsPrefix ck.en.t t ∧ out.val < termLen t.scope := by
  obtain ⟨ht, hn, hpre, hbound⟩ := terms_subst_many_phys_frame phys.terms.terms phys.names.tNames he
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hl) run
  exact ⟨⟨phys.terms.withTerms ht hpre, phys.names.withTerms hn⟩, hpre, hbound⟩

private theorem query_prefix_bound {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (hp : EnginePhysOK rows en) (hp' : EnginePhysOK rows en') (hx : TermsPrefix en.t en'.t)
    {e : U32} (he : e.val < termLen en.t.scope) : e.val < termLen en'.t.scope :=
  Nat.lt_of_lt_of_le he (termLen_le_of_prefix hp.terms.terms.store.terms.store hp'.terms.terms.store.terms.store hx)

private theorem query_view_child_bound {L : verified_arena.Arena level_ast.Univ}
    {sc : scope_backend.Storage} {e : U32} {node : expr_ast.Node}
    (hok : TermStoreOK L sc) (he : e.val < termLen sc) (hc : termCell sc e.val = some node)
    {child : U32} (hm : child ∈ nodeChildren node) : child.val < termLen sc := by
  obtain ⟨_, raw⟩ := hok.decodes e he
  obtain ⟨_, hchild⟩ := Layered.Check.RawTermDenotes.child_raw raw hc hm
  obtain ⟨_, hit⟩ := rawTermDenotes_cell hchild
  exact termCell_some_lt hok.store.packed hit

set_option maxHeartbeats 1500000 in
private theorem query_open_inner_frame {rows : U32 → Option env.Decl} (n q : Usize) :
    ∀ (ck : check.Checker) (locals : alloc.vec.Vec U32) (e : U32) (i : Usize) out,
      parse.query.open_loop0_loop0 ck n locals q e i = .ok out →
      EnginePhysOK rows ck.en →
      e.val < termLen ck.en.t.scope →
      (∀ x ∈ locals.val, x.val < termLen ck.en.t.scope) →
      match out with
      | .inl (_, after) => EnginePhysOK rows after.en ∧ TermsPrefix ck.en.t after.en.t
      | .inr (after, vars, body) =>
        EnginePhysOK rows after.en ∧ TermsPrefix ck.en.t after.en.t ∧
        vars.val.length = locals.val.length + (if q = 0#usize then n.val - i.val else 0) ∧
        (∀ x ∈ vars.val, x.val < termLen after.en.t.scope) ∧ body.val < termLen after.en.t.scope := by
  partial_induct parse.query.open_loop0_loop0
  intro loop ih ck locals e i out h hp he hl
  by_cases hlt : i < n
  · simp only [hlt, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
    obtain ⟨view, hv, h⟩ := bind_eq_ok h
    obtain ⟨step, hstep, h⟩ := bind_eq_ok h
    have result :
        match step with
        | .inr (_, after) => after = ck
        | .inl (after, vars, body) =>
          EnginePhysOK rows after.en ∧ TermsPrefix ck.en.t after.en.t ∧
          vars.val.length = locals.val.length + (if q = 0#usize then 1 else 0) ∧
          (∀ x ∈ vars.val, x.val < termLen after.en.t.scope) ∧ body.val < termLen after.en.t.scope := by
      have childBound {nd : expr_ast.Node} (hc : termCell ck.en.t.scope e.val = some nd)
          {child : U32} (hm : child ∈ nodeChildren nd) : child.val < termLen ck.en.t.scope :=
        query_view_child_bound hp.terms.terms.store.terms he hc hm
      have viewOK := view_node_spec hv
      have first {after : check.Checker} {vars : alloc.vec.Vec U32} {x body : U32}
          (hq : q = 0#usize) (hp' : EnginePhysOK rows after.en)
          (hx : TermsPrefix ck.en.t after.en.t) (hbody : body.val < termLen ck.en.t.scope)
          (hNew : x.val < termLen after.en.t.scope) (hPush : alloc.vec.Vec.push locals x = .ok vars) :
          EnginePhysOK rows after.en ∧ TermsPrefix ck.en.t after.en.t ∧
          vars.val.length = locals.val.length + (if q = 0#usize then 1 else 0) ∧
          (∀ x ∈ vars.val, x.val < termLen after.en.t.scope) ∧ body.val < termLen after.en.t.scope := by
        refine ⟨hp', hx, by simp [Leap.Refinement.Models.vec_push_val hPush, hq], ?_, query_prefix_bound hp hp' hx hbody⟩
        intro y hy
        rw [Leap.Refinement.Models.vec_push_val hPush, List.mem_append, List.mem_singleton] at hy
        exact hy.elim (fun h => query_prefix_bound hp hp' hx (hl y h)) (fun eq => eq ▸ hNew)
      cases view
      case Lam ty body =>
        have ht := childBound viewOK (child := ty) (by simp [nodeChildren])
        have hb := childBound viewOK (child := body) (by simp [nodeChildren])
        by_cases hq : q = 0#usize
        · simp only [hq, ↓reduceIte] at hstep
          peel hstep as ⟨sub, hSub⟩
          obtain ⟨ty', t⟩ := sub
          peel hstep as ⟨loc, hLoc⟩
          obtain ⟨x, after⟩ := loc
          peel hstep as ⟨vars, hPush⟩
          cases Result.ok_injective hstep
          obtain ⟨hs, pre, bound⟩ := query_subst_frame hp ht hl hSub
          obtain ⟨hAfter, pre', hNew⟩ := query_local_frame hs bound (by simp) hLoc
          exact first hq hAfter (pre.trans pre') hb hNew hPush
        · simp only [hq, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at hstep
          cases Result.ok_injective hstep
          exact ⟨hp, TermsPrefix.refl _, by simp [hq], hl, hb⟩
      case Let ty value body =>
        have ht := childBound viewOK (child := ty) (by simp [nodeChildren])
        have hv := childBound viewOK (child := value) (by simp [nodeChildren])
        have hb := childBound viewOK (child := body) (by simp [nodeChildren])
        by_cases hq : q = 0#usize
        · simp only [hq, ↓reduceIte] at hstep
          peel hstep as ⟨subTy, hSubTy⟩
          obtain ⟨ty', t⟩ := subTy
          peel hstep as ⟨subVal, hSubVal⟩
          obtain ⟨v', t'⟩ := subVal
          peel hstep as ⟨loc, hLoc⟩
          obtain ⟨x, after⟩ := loc
          peel hstep as ⟨vars, hPush⟩
          cases Result.ok_injective hstep
          obtain ⟨p1, pre1, ht'⟩ := query_subst_frame hp ht hl hSubTy
          obtain ⟨p2, pre2, hv'⟩ := query_subst_frame (ck := { ck with en := { ck.en with t := t } }) p1
            (query_prefix_bound hp p1 pre1 hv)
            (fun v hm => query_prefix_bound hp p1 pre1 (hl v hm)) hSubVal
          obtain ⟨hAfter, pre3, hNew⟩ := query_local_frame p2 (query_prefix_bound p1 p2 pre2 ht')
            (fun v h => Option.some.inj h ▸ hv') hLoc
          exact first hq hAfter ((pre1.trans pre2).trans pre3) hb hNew hPush
        · simp only [hq, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at hstep
          cases Result.ok_injective hstep
          exact ⟨hp, TermsPrefix.refl _, by simp [hq], hl, hb⟩
      all_goals
        iterate 6 peel hstep as ⟨discard, hDiscard⟩
        cases Result.ok_injective hstep
        rfl
    cases step with
    | inr err =>
      obtain ⟨msg, after⟩ := err
      change after = ck at result
      subst after
      cases Result.ok_injective h
      exact ⟨hp, TermsPrefix.refl _⟩
    | inl success =>
      obtain ⟨after, vars, body⟩ := success
      obtain ⟨hp', hx, hlen, hl', hb⟩ := result
      have hi := Leap.Refinement.Models.usize_wrapping_succ_val i (show i.val < n.val from hlt) (by scalar_tac)
      have recur := ih _ _ _ _ _ h hp' hb hl'
      cases out with
      | inl err => exact ⟨recur.1, hx.trans recur.2⟩
      | inr success =>
        obtain ⟨post, postVars, postBody⟩ := success
        refine ⟨recur.1, hx.trans recur.2.1, ?_, recur.2.2.2⟩
        rw [recur.2.2.1, hlen]
        by_cases hq : q = 0#usize
        · simp only [hq, ↓reduceIte, hi]
          have hi_lt : i.val < n.val := hlt
          omega
        · simp [hq]
  · simp only [hlt, ↓reduceIte] at h
    cases Result.ok_injective h
    have hge : n.val ≤ i.val := Nat.le_of_not_gt hlt
    exact ⟨hp, TermsPrefix.refl _, by simp [Nat.sub_eq_zero_of_le hge], hl, he⟩


private theorem query_open_outer_frame {rows : U32 → Option env.Decl} (n : Usize) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)) (ck : check.Checker)
      (locals bodies : alloc.vec.Vec U32) out,
      parse.query.open_loop0 iter ck n locals bodies = .ok out →
      EnginePhysOK rows ck.en →
      (∀ e ∈ iter.iter.slice.val.drop iter.iter.i, e.val < termLen ck.en.t.scope) →
      (∀ x ∈ locals.val, x.val < termLen ck.en.t.scope) →
      (∀ x ∈ bodies.val, x.val < termLen ck.en.t.scope) →
      EnginePhysOK rows out.2.en ∧ TermsPrefix ck.en.t out.2.en.t ∧
      (∀ vars es, out.1 = .Ok (vars, es) →
        vars.val.length = locals.val.length +
          (if iter.count = 0#usize ∧ iter.iter.i < iter.iter.slice.val.length then n.val else 0) ∧
        es.val.length = bodies.val.length + (iter.iter.slice.val.length - iter.iter.i) ∧
        (∀ x ∈ vars.val, x.val < termLen out.2.en.t.scope) ∧
        (∀ x ∈ es.val, x.val < termLen out.2.en.t.scope)) := by
  partial_induct parse.query.open_loop0
  intro loop ih iter ck locals bodies out h hp hes hl hb
  peel h as ⟨step, hStep⟩
  obtain ⟨head, next⟩ := step
  rcases enumerate_next_cases' hStep with ⟨hend, rfl⟩ | ⟨hi, rfl, hslice, hindex, hcount⟩
  · cases Result.ok_injective h
    refine ⟨hp, TermsPrefix.refl _, ?_⟩
    intro vars es heq
    cases heq
    have hn : ¬ iter.iter.i < iter.iter.slice.val.length := by omega
    exact ⟨by simp [hn], by simp [Nat.sub_eq_zero_of_le hend], hl, hb⟩
  · simp only [Aeneas.Std.uncurry_apply_pair] at h
    peel h as ⟨opened, hop⟩
    have hd := List.drop_eq_getElem_cons hi
    have he := hes _ (by rw [hd]; exact List.mem_cons_self ..)
    have frame := query_open_inner_frame n iter.count _ _ _ _ _ hop hp he hl
    cases opened with
    | inl err =>
      obtain ⟨msg, after⟩ := err
      cases Result.ok_injective h
      exact ⟨frame.1, frame.2, fun _ _ heq => by cases heq⟩
    | inr success =>
      obtain ⟨after, vars, body⟩ := success
      obtain ⟨hp', hx, hlen, hl', hbody⟩ := frame
      peel h as ⟨sub, hSub⟩
      obtain ⟨outBody, t⟩ := sub
      obtain ⟨hp'', hx', hOutBody⟩ := query_subst_frame hp' hbody hl' hSub
      peel h as ⟨bodies', hPush⟩
      have hpre := hx.trans hx'
      have hes' : ∀ e ∈ next.iter.slice.val.drop next.iter.i, e.val < termLen t.scope := by
        intro e hm
        rw [hslice, hindex] at hm
        exact query_prefix_bound hp hp'' hpre (hes e (by rw [hd]; exact List.mem_cons_of_mem _ hm))
      have hNewBodies : ∀ e ∈ bodies'.val, e.val < termLen t.scope := by
        intro e hm
        rw [Leap.Refinement.Models.vec_push_val hPush, List.mem_append, List.mem_singleton] at hm
        exact hm.elim (fun h => query_prefix_bound hp hp'' hpre (hb e h)) (fun eq => eq ▸ hOutBody)
      obtain ⟨hpOut, hxOut, hOut⟩ := ih _ _ _ _ _ h hp'' hes'
        (fun x hx => query_prefix_bound hp' hp'' hx' (hl' x hx)) hNewBodies
      refine ⟨hpOut, hpre.trans hxOut, fun xs es rr => ?_⟩
      obtain ⟨hvars, hbs, hxVars, hxBodies⟩ := hOut xs es rr
      have hNotZero : next.count ≠ 0#usize := by
        intro eq
        rw [eq] at hcount
        have hZero : (0#usize : Usize).val = 0 := rfl
        omega
      refine ⟨?_, ?_, hxVars, hxBodies⟩
      · rw [hvars, hlen]
        have hZero : (0#usize : Usize).val = 0 := rfl
        simp [hNotZero, hi, hZero]
      · rw [hbs, Leap.Refinement.Models.vec_push_val hPush, hslice, hindex]
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
        omega

/-- `parse.query.open` opens `n` λ/let binders from `es` into `ck`, preserving `EnginePhysOK` and
`TermsPrefix` on both `Ok` and `Err`, with all returned locals and bodies in range of `ck'.en.t`. On an empty `es`
nothing is opened, whatever `n`. -/
theorem query_open_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {es : Slice U32} {n : Usize}
    {r : core.result.Result ((alloc.vec.Vec U32) × (alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hes : ∀ e ∈ es.val, e.val < termLen ck.en.t.scope)
    (hcall : parse.query.open ck es n = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ locals bodies, r = .Ok (locals, bodies) →
      locals.val.length = (if es.val.isEmpty then 0 else n.val) ∧ bodies.val.length = es.val.length ∧
      (∀ v ∈ locals.val, v.val < termLen ck'.en.t.scope) ∧
      (∀ b ∈ bodies.val, b.val < termLen ck'.en.t.scope)) := by
  unfold parse.query.open at hcall
  peel hcall as ⟨it, hit⟩
  peel hcall as ⟨en, hen⟩
  unfold core.slice.Slice.iter at hit
  cases Result.ok_injective hit
  unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at hen
  cases Result.ok_injective hen
  have he := query_open_outer_frame n _ _ _ _ _ hcall hp (by simpa using hes) (by simp [alloc.vec.Vec.new])
    (by simp [alloc.vec.Vec.new])
  refine ⟨he.1, he.2.1, fun locals bodies eq => ?_⟩
  obtain ⟨hl, hb, hvb, hbb⟩ := he.2.2 locals bodies eq
  refine ⟨?_, ?_, hvb, hbb⟩
  · cases eh : es.val <;> simpa [alloc.vec.Vec.new, eh] using hl
  · simpa [alloc.vec.Vec.new] using hb

private noncomputable def queryDecodeName (s : parse.Input) (n : U32) : Option Model.Name := by
  classical
  exact if h : ∃ nm, DenotesName s n nm then some (Classical.choose h) else none

private theorem queryDecodeName_of {s : parse.Input} {n : U32} {nm : Model.Name}
    (h : DenotesName s n nm) : queryDecodeName s n = some nm := by
  classical
  unfold queryDecodeName
  split
  · rename_i hex
    exact congrArg some ((Classical.choose_spec hex).functional h)
  · rename_i hn
    exact (hn ⟨nm, h⟩).elim

private theorem queryLevelTree {s : parse.Input} {en : nbe.Engine} (ht : en.t = s.t)
    {l : U32} {u : Model.ULevel} (h : DenotesLevel s l u) :
    PhysLevelTree (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s) l u := by
  have cell {p : U32} {raw : level_ast.Univ} (hc : arenaCell s.t.u.levels p.val = some raw) :
      srcLevelsOfWorld (engineWorld en) p.val = some raw := by
    rw [srcLevelsOfWorld_u32]
    change arenaCell en.t.u.levels p.val = some raw
    rwa [ht]
  induction h with
  | zero hc => exact .zero (cell hc)
  | param hc hn => exact .param (cell hc) (queryDecodeName_of hn)
  | succ hc _ ih => exact .succ (cell hc) ih
  | max hc _ _ ih1 ih2 => exact .max (cell hc) ih1 ih2
  | imax hc _ _ ih1 ih2 => exact .imax (cell hc) ih1 ih2

private theorem queryTermTree {s : parse.Input} {en : nbe.Engine} (ht : en.t = s.t)
    {e : U32} {tm : Model.Term} (h : DenotesTerm s e tm) :
    PhysTermTree (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s) e tm := by
  have cell {p : U32} {raw : expr_ast.Node} (hc : termCell s.t.scope p.val = some raw) :
      nodesOfWorld (engineWorld en) p.val = some raw := by
    rw [nodesOfWorld_u32]
    change termCell en.t.scope p.val = some raw
    rwa [ht]
  induction h with
  | bound hc => exact .bound (cell hc)
  | free hc => exact .free (cell hc)
  | sort hc hl => exact .sort (cell hc) (queryLevelTree ht hl)
  | const hc hn hls => exact .const (cell hc) (queryDecodeName_of hn) (hls.imp fun _ _ h => queryLevelTree ht h)
  | app hc _ _ ih1 ih2 => exact .app (cell hc) ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam (cell hc) ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi (cell hc) ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE (cell hc) ih1 ih2 ih3
  | proj hc hn _ ih => exact .proj (cell hc) (queryDecodeName_of hn) ih
  | natLit hc => exact .natLit (cell hc)
  | strLit hc => exact .strLit (cell hc)

/-- `parse.query.check_levels` succeeds only when every universe parameter occurring in the denoted
term `tm` of `root` belongs to the query's parameter list `ps`. Route: `Check.check_levels_sound`, whose
`StoreOK`/`LevelArenaWF` premises come from `htp`. -/
theorem query_check_levels_sound {s : parse.Input} {ck : check.Checker} {root : U32}
    {ps : List Model.Name} {tm : Model.Term}
    (hckT : ck.en.t = s.t) (hckE : ck.en.env = s.env) (htp : TermsPhysOK s.t)
    (hps : List.Forall₂ (DenotesName s) ck.en.params.val ps)
    (hroot : DenotesTerm s root tm)
    (hcall : parse.query.check_levels ck root = .ok (.Ok ())) :
    tm.LevelsIn ps := by
  have scope := check_levels_sound (by rw [hckT]; exact htp.store) (by rw [hckT]; exact htp.levels) hcall
  exact physTermTree_levelsIn (hps.imp fun _ _ h => queryDecodeName_of h) (queryTermTree hckT hroot) scope

/-- `parse.query.answer` preserves `EnginePhysOK` and `TermsPrefix` on both `Ok` and `Err`, and
returns an in-range expression handle on `.Ok (.Term res)`. -/
theorem query_answer_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {q : parse.query.Query} {n : Usize}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hq : match q with
      | .Whnf e | .Infer e => e.val < termLen ck.en.t.scope
      | .DefEq a b => a.val < termLen ck.en.t.scope ∧ b.val < termLen ck.en.t.scope)
    (hcall : parse.query.answer ck q n = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ res, r = .Ok (.Term res) → res.val < termLen ck'.en.t.scope) := by
  have ofIndex {v : alloc.vec.Vec U32} {i : Usize} {x : U32}
      (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i = .ok x) :
      x ∈ v.val := List.mem_of_getElem? (vec_index_usize_val read)
  cases q <;> simp only [parse.query.answer, lift, bind_ok] at hcall
  case DefEq a b =>
    peel hcall as ⟨opened, openRun⟩
    obtain ⟨opened, ck1⟩ := opened
    obtain ⟨hp1, pre1, bounds⟩ := query_open_phys_frame hp
      (by
        intro x mem
        change x ∈ [a, b] at mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact hq.1
        · cases List.mem_singleton.mp mem
          exact hq.2) openRun
    cases opened with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨hp1, pre1, (fun _ eq => by cases eq)⟩
    | Ok value =>
      obtain ⟨locals, bodies⟩ := value
      have bodiesIn := (bounds locals bodies rfl).2.2.2
      peel hcall as ⟨a', readA⟩
      peel hcall as ⟨b', readB⟩
      peel hcall as ⟨answer, defeq⟩
      obtain ⟨answer, ck2⟩ := answer
      obtain ⟨hp2, pre2, _⟩ :=
        checker_defeq_phys_frame hp1 (bodiesIn _ (ofIndex readA)) (bodiesIn _ (ofIndex readB)) defeq
      cases answer <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall) <;>
        exact ⟨hp2, pre1.trans pre2, (fun _ eq => by cases eq)⟩
  all_goals
    peel hcall as ⟨opened, openRun⟩
    obtain ⟨opened, ck1⟩ := opened
    obtain ⟨hp1, pre1, bounds⟩ := query_open_phys_frame hp
      (by
        intro x mem
        change x ∈ [_] at mem
        cases List.mem_singleton.mp mem
        exact hq) openRun
    cases opened with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨hp1, pre1, (fun _ eq => by cases eq)⟩
    | Ok value =>
      obtain ⟨locals, bodies⟩ := value
      obtain ⟨_, _, localsIn, bodiesIn⟩ := bounds locals bodies rfl
      peel hcall as ⟨body, readBody⟩
      peel hcall as ⟨answer, answerRun⟩
      obtain ⟨answer, ck2⟩ := answer
      have bodyIn := bodiesIn _ (ofIndex readBody)
      have framed := by
        first
        | exact checker_reduce_phys_frame hp1 bodyIn answerRun
        | exact checker_infer_phys_frame hp1 bodyIn answerRun
      obtain ⟨hp2, pre2, answerIn, _⟩ := framed
      have pre12 := pre1.trans pre2
      cases answer with
      | Err _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨hp2, pre12, (fun _ eq => by cases eq)⟩
      | Ok v =>
        peel hcall as ⟨levels, checkLevels⟩
        cases levels with
        | Err _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨hp2, pre12, (fun _ eq => by cases eq)⟩
        | Ok _ =>
          peel hcall as ⟨empty, isEmpty⟩
          split at hcall
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨hp2, pre12, (fun _ eq => by cases eq; exact answerIn _ rfl)⟩
          · peel hcall as ⟨out, bind⟩
            obtain ⟨result, ck3⟩ := out
            obtain ⟨hp3, pre3, inRange⟩ := checker_bind_phys_frame (vars := alloc.vec.Vec.deref locals) hp2
              (fun u mem => lt_of_lt_of_le (localsIn u (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using mem))
                (termLen_le_of_prefix hp1.terms.terms.store.terms.store hp2.terms.terms.store.terms.store pre2))
              (answerIn v rfl) bind
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨hp3, pre12.trans pre3, (fun _ eq => by cases eq; exact inRange)⟩

/-- Per-arm soundness of `parse.query.answer` on `.Whnf e`: `open` + `Checker.reduce` + `bind`
establishes `Model.Answers k.entries (.whnf ps eTm n) (.term ansTm)`. Proof route: `Check.whnf_under_sound`
(`Check/QueryRead`) in the world `HostBridge.query_worldAgreesC_of_pred` gives. -/
theorem query_answer_whnf_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {t : term.Terms} {st : nbe.Store} {kn : nbe.Known}
    {ck ck' : check.Checker} {e ansE : U32} {n : Usize}
    {ps : List Model.Name} {eTm ansTm : Model.Term}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k) (hquiesc : s.jobs.val = [])
    (hps : List.Forall₂ (DenotesName s) params.val ps) (hnd : ps.Nodup)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hstate : QueryState g.rows s.env kn t st)
    (hext : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels) (hdenE : DenotesTerm s e eTm)
    (hnoFree : scope_backend.Storage.has_free_at s.t.scope e = .ok false)
    (hlit : HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) e → s.string_package = true)
    (hpass : QueryPass s.env params (.Whnf e) n t st ck (.Ok (.Term ansE)) ck' none)
    (hdenAns : DenotesTerm { s with t := ck'.en.t } ansE ansTm) :
    Model.Answers k.entries (.whnf ps eTm n.val) (.term ansTm) := by
  sorry

/-- Per-arm soundness of `parse.query.answer` on `.Infer e`: given the public query's original-operand
no-free check and string-literal admission guard, `open` + `Checker.infer` + `bind` establishes
`Model.Answers k.entries (.infer ps eTm n) (.term ansTm)`. Proof route: `Check.infer_under_sound`
(`Check/QueryRead`) in the world `HostBridge.query_worldAgreesC_of_pred` gives. -/
theorem query_answer_infer_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {t : term.Terms} {st : nbe.Store} {kn : nbe.Known}
    {ck ck' : check.Checker} {e ansE : U32} {n : Usize}
    {ps : List Model.Name} {eTm ansTm : Model.Term}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k) (hquiesc : s.jobs.val = [])
    (hps : List.Forall₂ (DenotesName s) params.val ps) (hnd : ps.Nodup)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hstate : QueryState g.rows s.env kn t st)
    (hext : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels) (hdenE : DenotesTerm s e eTm)
    (hnoFree : scope_backend.Storage.has_free_at s.t.scope e = .ok false)
    (hlit : HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) e → s.string_package = true)
    (hpass : QueryPass s.env params (.Infer e) n t st ck (.Ok (.Term ansE)) ck' none)
    (hdenAns : DenotesTerm { s with t := ck'.en.t } ansE ansTm) :
    Model.Answers k.entries (.infer ps eTm n.val) (.term ansTm) := by
  sorry

/-- Per-arm soundness of `parse.query.answer` on `.DefEq a b`: `open` + `Checker.defeq`
establishes `Model.Answers k.entries (.defEq ps aTm bTm n) (.flag b)`. Proof route: `Check.is_def_eq_under_sound`
(`Check/Query`) in the world `HostBridge.query_worldAgreesC_of_pred` gives. -/
theorem query_answer_defeq_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {t : term.Terms} {st : nbe.Store} {kn : nbe.Known}
    {ck ck' : check.Checker} {a b : U32} {n : Usize} {res : Bool}
    {ps : List Model.Name} {aTm bTm : Model.Term}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k) (hquiesc : s.jobs.val = [])
    (hps : List.Forall₂ (DenotesName s) params.val ps) (hnd : ps.Nodup)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hstate : QueryState g.rows s.env kn t st)
    (hext : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels)
    (hdenA : DenotesTerm s a aTm) (hdenB : DenotesTerm s b bTm)
    (hnoFreeA : scope_backend.Storage.has_free_at s.t.scope a = .ok false)
    (hnoFreeB : scope_backend.Storage.has_free_at s.t.scope b = .ok false)
    (hlit : (HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) a ∨
      HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) b) → s.string_package = true)
    (hpass : QueryPass s.env params (.DefEq a b) n t st ck (.Ok (.DefEq res)) ck' none) :
    Model.Answers k.entries (.defEq ps aTm bTm n.val) (.flag res) := by
  sorry

private theorem queryAnswerKind {ck ck' : check.Checker} {q : parse.query.Query}
    {n : Usize} {ans : parse.query.Answer}
    (run : parse.query.answer ck q n = .ok (.Ok ans, ck')) :
    match q, ans with
    | .Whnf _, .Term _ | .Infer _, .Term _ | .DefEq _ _, .DefEq _ => True
    | _, _ => False := by
  cases q <;> simp only [parse.query.answer, lift, bind_ok] at run <;> unwind run
  all_goals
    obtain ⟨eq, _⟩ := Prod.mk.inj (Result.ok_injective run)
    cases eq <;> trivial

/-- Soundness of `parse.query.answer` on `.Ok ans` when `wanted = none`: 3-arm dispatch to
`query_answer_{whnf,infer,defeq}_sound`. -/
theorem query_answer_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {t : term.Terms} {st : nbe.Store} {kn : nbe.Known}
    {ck ck' : check.Checker} {q : parse.query.Query} {n : Usize}
    {mq : Model.Query} {ans : parse.query.Answer} {mans : Model.QueryAnswer}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k) (hquiesc : s.jobs.val = [])
    (hps : List.Forall₂ (DenotesName s) params.val mq.params) (hnd : mq.params.Nodup)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hstate : QueryState g.rows s.env kn t st)
    (hext : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels)
    (hq : match q, mq with
      | .Whnf e, .whnf _ tm m => DenotesTerm s e tm ∧ m = n.val
      | .Infer e, .infer _ tm m => DenotesTerm s e tm ∧ m = n.val
      | .DefEq a b, .defEq _ ta tb m => DenotesTerm s a ta ∧ DenotesTerm s b tb ∧ m = n.val
      | _, _ => False)
    (hnoFree : match q with
      | .Whnf e | .Infer e => scope_backend.Storage.has_free_at s.t.scope e = .ok false
      | .DefEq a b =>
          scope_backend.Storage.has_free_at s.t.scope a = .ok false ∧
          scope_backend.Storage.has_free_at s.t.scope b = .ok false)
    (hlit : match q with
      | .Whnf e | .Infer e =>
          HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) e → s.string_package = true
      | .DefEq a b =>
          (HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) a ∨
           HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) b) → s.string_package = true)
    (hpass : QueryPass s.env params q n t st ck (.Ok ans) ck' none)
    (hdenAns : match ans, mans with
      | .Term e, .term tm => DenotesTerm { s with t := ck'.en.t } e tm
      | .DefEq b, .flag b' => b = b'
      | _, _ => False) :
    Model.Answers k.entries mq mans := by
  have kind := queryAnswerKind hpass.2.1
  cases q <;> cases mq <;> cases ans <;> cases mans <;> try contradiction
  case Whnf.whnf.Term.term =>
    obtain ⟨den, rfl⟩ := hq
    exact query_answer_whnf_sound hrep hinv hquiesc hps hnd hkn hstate hext den hnoFree hlit hpass hdenAns
  case Infer.infer.Term.term =>
    obtain ⟨den, rfl⟩ := hq
    exact query_answer_infer_sound hrep hinv hquiesc hps hnd hkn hstate hext den hnoFree hlit hpass hdenAns
  case DefEq.defEq.DefEq.flag =>
    obtain ⟨da, db, rfl⟩ := hq
    obtain ⟨fa, fb⟩ := hnoFree
    cases hdenAns
    exact query_answer_defeq_sound hrep hinv hquiesc hps hnd hkn hstate hext da db fa fb hlit hpass

section QueryBacking

local macro "query_key_return " h:ident : tactic => `(tactic| (
  subst_pairs
  cases Result.ok_injective $h:ident
  simp_all only [NamesKey.of, NamesKey.mk.injEq, and_self]))

private theorem queryReduceKey {ck ck' : check.Checker} {e : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (run : check.Checker.reduce ck e = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.reduce at run
  wind_using run [engine_eval_term_keeps_key, engine_weak_head_keeps_key, engine_read_back_keeps_key]
  all_goals query_key_return run

private theorem queryInferKey {ck ck' : check.Checker} {e : U32} {checked : Bool}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (run : check.Checker.infer ck e checked = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.infer at run
  wind_using run [engine_infer_term_keeps_key, engine_read_back_keeps_key]
  all_goals query_key_return run

private theorem queryDefEqKey {ck ck' : check.Checker} {a b : U32}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (run : check.Checker.defeq ck a b = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.defeq at run
  wind_using run [engine_eval_term_keeps_key, engine_types_agree_keeps_key]
  all_goals query_key_return run

private theorem queryCheckerLocalKey {ck ck' : check.Checker} {ty e : U32} {value binder : Option U32}
    (run : check.Checker.local ck ty value binder = .ok (e, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.local nbe.Engine.push_local at run
  wind_using run []
  all_goals query_key_return run

private def queryOpenInnerChecker :
    (error_ast.Error error.Diagnostic × check.Checker) ⊕ (check.Checker × alloc.vec.Vec U32 × U32) →
      check.Checker
  | .inl out => out.2
  | .inr out => out.1

private theorem queryOpenInnerKey (n q : Usize) :
    ∀ (ck : check.Checker) (locals : alloc.vec.Vec U32) (e : U32) (i : Usize) (out),
      parse.query.open_loop0_loop0 ck n locals q e i = .ok out →
        NamesKey.of (queryOpenInnerChecker out).en = NamesKey.of ck.en := by
  partial_induct parse.query.open_loop0_loop0
  intro loop ih ck locals e i out h
  by_cases inRange : i < n
  · simp only [inRange, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
    obtain ⟨node, readNode, h⟩ := bind_eq_ok h
    obtain ⟨step, call, h⟩ := bind_eq_ok h
    have backing : (match step with | .inl out => NamesKey.of out.1.en | .inr out => NamesKey.of out.2.en) =
        NamesKey.of ck.en := by
      cases node
      case Lam ty body =>
        by_cases first : q = 0#usize
        · simp only [first, ↓reduceIte] at call
          peel call as ⟨sub, substType⟩
          obtain ⟨dom, t⟩ := sub
          peel call as ⟨added, addLocal⟩
          obtain ⟨f, ck2⟩ := added
          peel call as ⟨ls, _ignored⟩
          cases Result.ok_injective call
          have kept := queryCheckerLocalKey addLocal
          exact kept
        · simp only [first, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at call
          cases Result.ok_injective call
          rfl
      case Let ty rhs body =>
        by_cases first : q = 0#usize
        · simp only [first, ↓reduceIte] at call
          peel call as ⟨sub, substType⟩
          obtain ⟨dom, t⟩ := sub
          peel call as ⟨sub, substValue⟩
          obtain ⟨value, t1⟩ := sub
          peel call as ⟨added, addLocal⟩
          obtain ⟨f, ck2⟩ := added
          peel call as ⟨ls, _ignored⟩
          cases Result.ok_injective call
          have kept := queryCheckerLocalKey addLocal
          exact kept
        · simp only [first, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at call
          cases Result.ok_injective call
          rfl
      all_goals
        iterate 6 peel call as ⟨discard, _ignored⟩
        cases Result.ok_injective call
        rfl
    cases step with
    | inl state =>
      obtain ⟨ck1, ls, body⟩ := state
      exact (ih ck1 ls body _ out h).trans backing
    | inr err =>
      cases Result.ok_injective h
      exact backing
  · simp only [inRange, ↓reduceIte] at h
    cases Result.ok_injective h
    rfl

private theorem queryOpenKey {ck ck' : check.Checker} {args : Slice U32} {n : Usize} {r}
    (run : parse.query.open ck args n = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  have outer (n : Usize) :
      ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)) (ck : check.Checker)
        (locals bodies : alloc.vec.Vec U32) (out),
        parse.query.open_loop0 iter ck n locals bodies = .ok out → NamesKey.of out.2.en = NamesKey.of ck.en := by
    partial_induct parse.query.open_loop0
    intro loop ih iter ck locals bodies out h
    peel h as ⟨read, _ignored⟩
    obtain ⟨next, iter'⟩ := read
    cases next with
    | none =>
      cases Result.ok_injective h
      rfl
    | some index =>
      obtain ⟨q, id⟩ := index
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      peel h as ⟨step, inner⟩
      have innerBacking := queryOpenInnerKey n q ck locals id _ step inner
      cases step with
      | inl err =>
        obtain ⟨_, _⟩ := err
        cases Result.ok_injective h
        exact innerBacking
      | inr state =>
        obtain ⟨ck1, ls, t⟩ := state
        peel h as ⟨built, subst⟩
        obtain ⟨e, terms⟩ := built
        peel h as ⟨bs, _ignored⟩
        exact (ih iter' { ck1 with en := { ck1.en with t := terms } } ls bs out h).trans innerBacking
  unfold parse.query.open at run
  peel run as ⟨i, _ignored⟩
  peel run as ⟨it, _ignored⟩
  exact outer n it ck _ _ _ run

private theorem queryBindKey {ck ck' : check.Checker} {args : Slice U32} {b w : U32} {useLam : Bool}
    (run : check.Checker.bind ck args b useLam = .ok (w, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.bind at run
  wind_using run []
  all_goals query_key_return run

private theorem queryAnswerKey {ck ck' : check.Checker} {q : parse.query.Query} {n : Usize} {r}
    (run : parse.query.answer ck q n = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  cases q <;> simp only [parse.query.answer, lift, bind_ok] at run <;>
    wind_using run [queryOpenKey, queryReduceKey, queryInferKey, queryDefEqKey, queryBindKey]
  all_goals query_key_return run

private theorem queryBackingRefl (t : term.Terms) : TermsBackingKept t t := by
  simp [TermsBackingKept]

/-! Universe substitution and rebinding update term caches and append to the arenas. -/

private def UniverseBacking (a : verified_arena.Arena level_ast.Univ)
    (h : verified_interner.Interner level_ast.Univ U32) (b : verified_arena.Arena level_ast.Univ)
    (k : verified_interner.Interner level_ast.Univ U32) : Prop :=
  b.leases = a.leases ∧ b.base = a.base ∧ k.leases = h.leases ∧ k.base.flat.isNone = h.base.flat.isNone

private theorem UniverseBacking.refl (a : verified_arena.Arena level_ast.Univ)
    (h : verified_interner.Interner level_ast.Univ U32) : UniverseBacking a h a h :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem UniverseBacking.trans {a b c : verified_arena.Arena level_ast.Univ}
    {h j k : verified_interner.Interner level_ast.Univ U32}
    (ab : UniverseBacking a h b j) (bc : UniverseBacking b j c k) : UniverseBacking a h c k := by
  obtain ⟨a1, a2, a3, a4⟩ := ab
  obtain ⟨b1, b2, b3, b4⟩ := bc
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4⟩

private theorem terms_backing_of_universes {t t' : term.Terms}
    (keep : UniverseBacking t.u.levels t.u.map t'.u.levels t'.u.map)
    (scope : t'.scope = t.scope) : TermsBackingKept t t' := by
  obtain ⟨levelLease, levelBase, mapLease, mapFlat⟩ := keep
  unfold TermsBackingKept
  simp only [scope, levelLease, levelBase, mapLease, mapFlat, and_self]

private theorem backing_of_store_eq {a b : term.Terms}
    (scope : b.scope = a.scope) (levels : b.u = a.u) : TermsBackingKept a b := by
  simp [TermsBackingKept, scope, levels]

open Lean Elab Tactic Meta in
local elab "chain_term_backing" : tactic => withMainContext do
  let goal ← getMainGoal
  let type := (← instantiateMVars (← goal.getType)).consumeMData
  unless type.isAppOfArity ``TermsBackingKept 2 do
    throwError "expected a term backing goal, got {type}"
  let #[src, dst] := type.getAppArgs | throwError "expected endpoints"
  let mut facts := #[]
  for d in ← getLCtx do
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.isAppOfArity ``TermsBackingKept 2 then
      let args := ty.getAppArgs
      facts := facts.push (args[0]!, args[1]!, d.toExpr)
  let bridge (a b : Expr) : MetaM (Option Expr) := do
    let ascope ← mkAppM ``term.Terms.scope #[a]
    let bscope ← mkAppM ``term.Terms.scope #[b]
    let au ← mkAppM ``term.Terms.u #[a]
    let bu ← mkAppM ``term.Terms.u #[b]
    let sameScope ← withReducible (isDefEq ascope bscope)
    let sameUniverses ← withReducible (isDefEq au bu)
    if sameScope && sameUniverses then
      return some (← mkAppOptM ``backing_of_store_eq #[some a, some b,
        some (← mkEqRefl ascope), some (← mkEqRefl au)])
    return none
  let rec search (src : Expr) (used : Array Expr) (fuel : Nat) : MetaM (Option Expr) := do
    if let some proof ← bridge src dst then return some proof
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      for (a, b, step) in facts do
        if !used.contains step then
          if let some head ← bridge src a then
            if let some tail ← search b (used.push step) fuel then
              let middle ← mkAppM ``TermsBackingKept.trans #[head, step]
              return some (← mkAppM ``TermsBackingKept.trans #[middle, tail])
      return none
  let some proof ← search src #[] facts.size | throwError "the recorded calls do not connect {src} to {dst}"
  goal.assign proof
  replaceMainGoal []

local macro "term_backing_return " h:ident : tactic => `(tactic| (
  subst_pairs
  cases Result.ok_injective $h:ident
  chain_term_backing))

private theorem max_level_backing {a h x y o b k} (call : verified_level_store.make_max a h x y = Result.ok (o, b, k)) :
    UniverseBacking a h b k := by
  unfold verified_level_store.make_max at call
  repeat' split at call
  all_goals first | exact level_intern_backing call | cases Result.ok_injective call; exact UniverseBacking.refl _ _

private theorem imax_level_backing {a h x y o b k} (call : verified_level_store.make_imax a h x y = Result.ok (o, b, k)) :
    UniverseBacking a h b k := by
  unfold verified_level_store.make_imax at call
  repeat' split at call
  all_goals try (cases Result.ok_injective call; exact UniverseBacking.refl _ _)
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · exact max_level_backing call
  · exact level_intern_backing call

private theorem level_substitute_backing (ps us : Slice U32) : ∀ a h i out,
    verified_level_subst.substitute a h i ps us = Result.ok out → UniverseBacking a h out.2.1 out.2.2 := by
  partial_induct verified_level_subst.substitute
  intro sub ih a h i out call
  rcases out with ⟨o, b, k⟩
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨node, _, call⟩ := bind_eq_ok call
  obtain ⟨path, choose, call⟩ := bind_eq_ok call
  cases node with
  | Zero => cases Result.ok_injective choose; cases Result.ok_injective call; exact UniverseBacking.refl _ _
  | Param n =>
    obtain ⟨v, _, choose⟩ := bind_eq_ok choose
    cases v <;> cases Result.ok_injective choose <;> cases Result.ok_injective call <;> exact UniverseBacking.refl _ _
  | Succ j =>
    obtain ⟨⟨idx, a1, h1⟩, left, choose⟩ := bind_eq_ok choose
    cases idx with
    | none => cases Result.ok_injective choose; cases Result.ok_injective call; exact ih _ _ _ _ left
    | some v =>
      obtain ⟨⟨_, _, _⟩, intern, choose⟩ := bind_eq_ok choose
      cases Result.ok_injective choose
      cases Result.ok_injective call
      exact (ih _ _ _ _ left).trans (level_intern_backing intern)
  | Max x y | IMax x y =>
    cases Result.ok_injective choose
    obtain ⟨⟨v, a1, h1⟩, left, call⟩ := bind_eq_ok call
    have first := ih _ _ _ _ left
    cases v with
    | none => cases Result.ok_injective call; exact first
    | some u =>
      obtain ⟨⟨w, a2, h2⟩, right, call⟩ := bind_eq_ok call
      have both := first.trans (ih _ _ _ _ right)
      cases w with
      | none => cases Result.ok_injective call; exact both
      | some v => first | exact both.trans (max_level_backing call) | exact both.trans (imax_level_backing call)

private theorem subst_level_backing {t b e ps us i} (call : term.Terms.subst_level t e ps us = Result.ok (i, b)) :
    TermsBackingKept t b := by
  unfold term.Terms.subst_level at call
  obtain ⟨⟨_, _⟩, sub, call⟩ := bind_eq_ok call
  unfold term.Universes.subst_level at sub
  dsimp only at sub
  split at sub
  · obtain ⟨⟨_, _, _⟩, run, sub⟩ := bind_eq_ok sub
    obtain ⟨_, _, sub⟩ := bind_eq_ok sub
    cases Result.ok_injective sub
    cases Result.ok_injective call
    exact terms_backing_of_universes (level_substitute_backing _ _ _ _ _ _ run) rfl
  · obtain ⟨_, _, sub⟩ := bind_eq_ok sub
    exact (fail_not_ok sub).elim

private theorem subst_level_backing' {t : term.Terms} {e : U32} {ps us : Slice U32} {r : U32 × term.Terms}
    (call : term.Terms.subst_level t e ps us = Result.ok r) : TermsBackingKept t r.2 :=
  subst_level_backing (i := r.1) call

private theorem subst_levels_loop_backing (ps us : Slice U32) :
    ∀ iter t v (out : term.Terms × alloc.vec.Vec U32),
      term.Terms.instantiate_levels.subst_levels_loop ps us iter t v = Result.ok out →
      TermsBackingKept t out.1 := by
  partial_induct term.Terms.instantiate_levels.subst_levels_loop
  intro loop ih iter t v out call
  obtain ⟨⟨arg, next⟩, _, call⟩ := bind_eq_ok call
  cases arg with
  | none => cases Result.ok_injective call; exact queryBackingRefl _
  | some l =>
    obtain ⟨⟨i, t'⟩, sub, call⟩ := bind_eq_ok call
    obtain ⟨v', _, call⟩ := bind_eq_ok call
    exact (subst_level_backing sub).trans (ih next t' v' out call)

private theorem subst_levels_backing {t : term.Terms} {ls ps us : Slice U32}
    {r : expr_ast.universe_args.UniverseArgs × term.Terms}
    (call : term.Terms.instantiate_levels.subst_levels t ls ps us = Result.ok r) : TermsBackingKept t r.2 := by
  unfold term.Terms.instantiate_levels.subst_levels at call
  obtain ⟨iter, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨t1, v1⟩, loop, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact subst_levels_loop_backing ps us iter t _ (t1, v1) loop

private theorem term_node_arena_backing' {t : term.Terms} {nd : expr_ast.Node} {r : U32 × term.Terms}
    (call : term.Terms.node t nd = Result.ok r) : TermsBackingKept t r.2 :=
  (terms_node_backing (e := r.1) call).2

private theorem instantiate_go_backing (ps us : Slice U32) :
    ∀ t e cache (out : U32 × term.Terms × InstMap),
      term.Terms.instantiate_levels.go t e ps us cache = Result.ok out →
      TermsBackingKept t out.2.1 := by
  partial_induct term.Terms.instantiate_levels.go
  intro go ih t e cache out h
  unwind h using [subst_level_backing', subst_levels_backing, term_node_arena_backing']
  all_goals steps_with (ih _ _ _ _)
  all_goals term_backing_return h

private theorem instantiate_go_backing' {t : term.Terms} {e : U32} {ps us : Slice U32} {cache : InstMap}
    {out : U32 × term.Terms × InstMap}
    (call : term.Terms.instantiate_levels.go t e ps us cache = Result.ok out) : TermsBackingKept t out.2.1 :=
  instantiate_go_backing ps us t e cache out call

private theorem terms_instantiate_levels_backing {a b : term.Terms} {e i : U32} {ps us : Slice U32}
    (call : term.Terms.instantiate_levels a e ps us = Result.ok (i, b)) :
    TermsBackingKept a b := by
  unfold term.Terms.instantiate_levels at call
  wind_using call [instantiate_go_backing']
  all_goals term_backing_return call



private theorem bind_loop0_backing {self : check.Checker} {e : env.Environment}
    {c : synthetic.Context} {s : nbe.Store} {v : alloc.vec.Vec U32}
    {v1 : alloc.vec.Vec (U32 × Option U32)} {v2 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool}
    {k : nbe.Known} {o : Option Bool} {b1 : Bool} {n : nbe.Native} {o1 : Option U32}
    {i2 i3 i4 : U32} {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool} {i5 : U32}
    {v4 : alloc.vec.Vec nbe.reduction.Evaluation} {o2 : Option U32} {b4 : Bool}
    {o3 : Option nbe.Failure} {o4 : Option inductive.Gadgets} {lambda : Bool}
    {first last first1 last1 lo : U32} :
    ∀ {iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)} {t : term.Terms} {body : U32}
      {out : term.Terms × U32},
      (check.Checker.bind_loop0 self iter t e c s v v1 v2 t1 t2 v3 i b k o b1 n o1 i2 i3 i4 b2 a b3
        i5 v4 o2 b4 o3 o4 body lambda first last first1 last1 lo = Result.ok out) →
      TermsBackingKept t out.1 := by
  partial_induct check.Checker.bind_loop0
  intro loop ih iter t body out h
  obtain ⟨⟨next, iter'⟩, _, h⟩ := bind_eq_ok h
  cases next with
  | none =>
    cases Result.ok_injective h
    exact queryBackingRefl _
  | some i =>
    obtain ⟨locals, read, h⟩ := bind_eq_ok h
    unfold nbe.Engine.impl.locals at read
    cases Result.ok_injective read
    simp only [lift, bind_ok] at h
    obtain ⟨⟨ty, val⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨t1, ty'⟩, openDomain, h⟩ := bind_eq_ok h
    have domainBacking : TermsBackingKept t t1 := by
      split at openDomain
      · obtain ⟨⟨e, terms⟩, abstract, openDomain⟩ := bind_eq_ok openDomain
        cases Result.ok_injective openDomain
        exact terms_abstract_range_backing abstract
      · cases Result.ok_injective openDomain
        exact queryBackingRefl _
    obtain ⟨nd, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨e, t2⟩, built, h⟩ := bind_eq_ok h
    exact domainBacking.trans ((terms_node_backing built).2.trans (ih h))

private theorem bind_loop1_backing {self : check.Checker} {e : env.Environment}
    {c : synthetic.Context} {s : nbe.Store} {v : alloc.vec.Vec U32}
    {v1 : alloc.vec.Vec (U32 × Option U32)} {v2 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool}
    {k : nbe.Known} {o : Option Bool} {b1 : Bool} {n : nbe.Native} {o1 : Option U32}
    {i2 i3 i4 : U32} {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool} {i5 : U32}
    {v4 : alloc.vec.Vec nbe.reduction.Evaluation} {o2 : Option U32} {b4 : Bool}
    {o3 : Option nbe.Failure} {lambda : Bool} :
    ∀ {iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)} {t : term.Terms} {body : U32}
      {out : term.Terms × U32},
      (check.Checker.bind_loop1 self iter t e c s v v1 v2 t1 t2 v3 i b k o b1 n o1 i2 i3 i4 b2 a b3
        i5 v4 o2 b4 o3 body lambda = Result.ok out) →
      TermsBackingKept t out.1 := by
  partial_induct check.Checker.bind_loop1
  intro loop ih iter t body out h
  obtain ⟨⟨next, iter'⟩, _, h⟩ := bind_eq_ok h
  cases next with
  | none =>
    cases Result.ok_injective h
    exact queryBackingRefl _
  | some var =>
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
    obtain ⟨nv, _, h⟩ := bind_eq_ok h
    cases nv with
    | Free index =>
      obtain ⟨⟨abstracted, t1⟩, abstract, h⟩ := bind_eq_ok h
      have opened : term.Terms.abstract_free t body index 0#u32 = .ok (abstracted, t1) := by
        unfold term.Terms.abstract_free
        exact abstract
      simp only [nbe.Engine.impl.locals, lift, bind_ok] at h
      obtain ⟨⟨ty, val⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨nd, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨e, t2⟩, built, h⟩ := bind_eq_ok h
      exact (terms_abstract_free_backing opened).trans ((terms_node_backing built).2.trans (ih h))
    | _ => simp at h

private theorem checker_bind_backing {ck ck' : check.Checker}
    {vars : Slice U32} {body res : U32} {lam : Bool}
    (h : check.Checker.bind ck vars body lam = .ok (res, ck')) : TermsBackingKept ck.en.t ck'.en.t := by
  unfold check.Checker.bind at h
  simp only [lift, bind_ok] at h
  unwind h
  all_goals steps_with bind_loop0_backing
  all_goals steps_with bind_loop1_backing
  all_goals steps_with (fun h => terms_abstract_range_backing h)
  all_goals term_backing_return h

private theorem queryExportLevelBacking :
    ∀ (e : nbe.Engine) (l : U32) (out : U32 × nbe.Engine),
      nbe.Engine.export_level e l = .ok out → TermsBackingKept e.t out.2.t := by
  partial_induct nbe.Engine.export_level
  intro go ih e l out run
  peel run as ⟨u, _ignored⟩
  cases u with
  | Zero | Param _ =>
    peel run as ⟨out', step⟩
    obtain ⟨l', t⟩ := out'
    cases Result.ok_injective run
    exact (terms_level_backing step).2
  | Succ _ =>
    peel run as ⟨out', recurse⟩
    obtain ⟨l', en⟩ := out'
    peel run as ⟨done, step⟩
    obtain ⟨l'', t⟩ := done
    cases Result.ok_injective run
    exact (ih _ _ _ recurse).trans (terms_level_backing step).2
  | Max _ _ | IMax _ _ =>
    peel run as ⟨out', left⟩
    obtain ⟨l', en⟩ := out'
    peel run as ⟨out'', right⟩
    obtain ⟨l'', en'⟩ := out''
    peel run as ⟨done, step⟩
    obtain ⟨l''', t⟩ := done
    cases Result.ok_injective run
    exact ((ih _ _ _ left).trans (ih _ _ _ right)).trans (terms_level_backing step).2

private theorem queryQuoteExportLevelsBacking (v : nbe.V) (head : nbe.Head) (sp n : U32)
    (l : nbe.List) (c : nbe.Class) (sp1 n1 : U32) (l1 : nbe.List)
    (env : env.Environment) (ctx : synthetic.Context) :
    ∀ (iter : core.ops.range.Range Usize) (en : nbe.Engine) (levels : alloc.vec.Vec U32)
      (out : nbe.Engine × alloc.vec.Vec U32),
      nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
        iter v en head sp n l c sp1 n1 l1 levels env ctx = .ok out → TermsBackingKept en.t out.1.t := by
  partial_induct nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
  intro loop ih iter en levels out h
  peel h as ⟨next, _ignored⟩
  obtain ⟨o, iter'⟩ := next
  cases o with
  | none =>
    cases Result.ok_injective h
    exact queryBackingRefl _
  | some i =>
    peel h as ⟨level, _ignored⟩
    peel h as ⟨exported, hexport⟩
    obtain ⟨l', en'⟩ := exported
    peel h as ⟨entry, _ignored⟩
    obtain ⟨_, back⟩ := entry
    exact (queryExportLevelBacking _ _ _ hexport).trans (ih iter' en' (back l') out h)
private theorem queryBackingOfEqual {a b : term.Terms} (eq : b = a) : TermsBackingKept a b := by
  subst b
  simp [TermsBackingKept]

private theorem queryLamDomainTerms {en out : nbe.Engine} {v : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (call : nbe.Engine.lam_domain en v = .ok (r, out)) : out.t = en.t := by
  rw [← Proof.Core.lam_domain.eq_functions] at call
  terms_from_core call

private theorem queryApplyTerms {en out : nbe.Engine} {f x : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (call : nbe.Engine.apply en f x = .ok (r, out)) : out.t = en.t := by
  rw [← Proof.Core.apply.eq_functions] at call
  terms_from_core call

private theorem queryInstantiateTerms {en out : nbe.Engine} {f x : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (call : nbe.Engine.instantiate en f x = .ok (r, out)) : out.t = en.t := by
  rw [← Proof.Core.instantiate.eq_functions] at call
  terms_from_core call

private theorem queryPushTerms {en out : nbe.Engine} {v : nbe.Val} {idx : nbe.V}
    (call : nbe.Engine.push en v = .ok (idx, out)) : out.t = en.t := by
  unfold nbe.Engine.push at call
  unwind call
  all_goals cases Result.ok_injective call <;> rfl

private theorem queryFreshTerms {en out : nbe.Engine} {level : U32} {ty idx : nbe.V}
    (call : nbe.Engine.fresh en level ty = .ok (idx, out)) : out.t = en.t := by
  unfold nbe.Engine.fresh at call
  wind_using call [queryPushTerms]
  all_goals
    cases Result.ok_injective call
    first | assumption | rfl

private theorem queryFailStrTerms {en out : nbe.Engine} {msg : Str} {f : nbe.Fail}
    (call : nbe.Engine.fail_str en msg = .ok (f, out)) : out.t = en.t := by
  unfold nbe.Engine.fail_str at call
  unwind call
  cases Result.ok_injective call
  rfl

private theorem queryFailDepthTerms {en out : nbe.Engine} {f : nbe.Fail}
    (call : nbe.Engine.fail_depth_limit en = .ok (f, out)) : out.t = en.t := by
  unfold nbe.Engine.fail_depth_limit at call
  unwind call
  cases Result.ok_injective call
  rfl

private theorem queryBinderFailureTerms {en out : nbe.Engine} {d : nbe.V} {f : nbe.Fail}
    (call : nbe.diagnostic.Engine.binder_failure en d = .ok (f, out)) : out.t = en.t := by
  unfold nbe.diagnostic.Engine.binder_failure at call
  unwind call
  all_goals cases Result.ok_injective call <;> rfl

open Leap.Refinement.Fixpoint

private abbrev QuoteBackingResult := core.result.Result U32 nbe.Fail × nbe.Engine

private def quoteSpineOutput : (nbe.Engine × U32) ⊕ QuoteBackingResult → nbe.Engine
  | .inl out => out.1
  | .inr out => out.2

set_option maxHeartbeats 3000000 in
-- The mutual frame unfolds each readback branch and the spine loop.
private theorem quote_terms_backing :
    ∀ en v out, nbe.Engine.quote en v = .ok out → TermsBackingKept en.t out.2.t := by
  let Q : (nbe.Engine → nbe.V → Result QuoteBackingResult) → Prop :=
    fun f => ∀ en v out, f en v = .ok out → TermsBackingKept en.t out.2.t
  let C : (nbe.Engine.quote.closure → nbe.Engine → Result QuoteBackingResult) → Prop :=
    fun f => ∀ v en out, f v en = .ok out → TermsBackingKept en.t out.2.t
  let B : (nbe.Engine → nbe.V → nbe.V → Result QuoteBackingResult) → Prop :=
    fun f => ∀ en v x out, f en v x = .ok out → TermsBackingKept en.t out.2.t
  let L : (core.ops.range.Range Usize → nbe.Engine → U32 → U32 →
      Result ((nbe.Engine × U32) ⊕ QuoteBackingResult)) → Prop :=
    fun f => ∀ iter en e start out, f iter en e start = .ok out → TermsBackingKept en.t (quoteSpineOutput out).t
  refine nbe.Engine.quote.fixpoint_induct Q C B L
    (by unfold Q; admissible_call_eq_ok) (by unfold C; admissible_call_eq_ok)
    (by unfold B; admissible_call_eq_ok) (by unfold L; admissible_call_eq_ok) ?_ ?_ ?_ ?_
  · intro call ih en v out h
    unfold nbe.Engine.guarded at h
    simp only [lift, bind_ok] at h
    split at h
    · peel h as ⟨failure, hfail⟩
      obtain ⟨f, en'⟩ := failure
      cases Result.ok_injective h
      have kept := queryFailDepthTerms hfail
      exact queryBackingOfEqual kept
    · peel h as ⟨called, hcall⟩
      obtain ⟨r, en'⟩ := called
      cases Result.ok_injective h
      have kept := ih v _ (r, en') hcall
      exact kept
  · intro quote body loop ihQuote ihBody ihLoop v en out h
    peel h as ⟨view, _ignored⟩
    peel h as ⟨val, _ignored⟩
    cases val with
    | Neutral head sp =>
      obtain ⟨step, hstep, h⟩ := bind_eq_ok h
      have stepBacking : match step with
          | .inl (en', _, _, _) => TermsBackingKept en.t en'.t
          | .inr pair => TermsBackingKept en.t pair.2.t := by
        cases head with
        | Var level ty =>
          simp only at hstep
          peel hstep as ⟨branch, hbranch⟩
          · peel hstep as ⟨failed, hfail⟩
            obtain ⟨f, en'⟩ := failed
            cases Result.ok_injective hstep
            exact queryBackingOfEqual (queryFailStrTerms hfail)
          · peel hstep as ⟨built, hnode⟩
            obtain ⟨e, t⟩ := built
            cases Result.ok_injective hstep
            exact (terms_node_backing hnode).2
        | Local id =>
          peel hstep as ⟨li, _ignored⟩
          peel hstep as ⟨built, hnode⟩
          obtain ⟨e, t⟩ := built
          cases Result.ok_injective hstep
          exact (terms_node_backing hnode).2
        | Proj n i base =>
          peel hstep as ⟨quoted, hquote⟩
          obtain ⟨r, en'⟩ := quoted
          have hq := ihQuote en base (r, en') hquote
          cases r with
          | Err _ =>
            cases Result.ok_injective hstep
            exact hq
          | Ok e =>
            peel hstep as ⟨built, hnode⟩
            obtain ⟨e', t⟩ := built
            cases Result.ok_injective hstep
            exact hq.trans (terms_node_backing hnode).2
        | Const n ls cls =>
          peel hstep as ⟨view', _ignored⟩
          peel hstep as ⟨slice, _ignored⟩
          peel hstep as ⟨levels, _ignored⟩
          peel hstep as ⟨exported, hexport⟩
          obtain ⟨en', levels'⟩ := exported
          have backing := queryQuoteExportLevelsBacking _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hexport
          peel hstep as ⟨built, hconst⟩
          obtain ⟨e, t⟩ := built
          cases Result.ok_injective hstep
          unfold term.Terms.constant at hconst
          peel hconst as ⟨args, _ignored⟩
          exact backing.trans (terms_node_backing hconst).2
      cases step with
      | inr pair =>
        cases Result.ok_injective h
        exact stepBacking
      | inl state =>
        obtain ⟨en', head', sp', e⟩ := state
        peel h as ⟨spine, _ignored⟩
        peel h as ⟨result, hloop⟩
        have hresult := ihLoop _ en' e spine.start result hloop
        cases result with
        | inl finished =>
          obtain ⟨en'', e'⟩ := finished
          cases Result.ok_injective h
          exact stepBacking.trans hresult
        | inr pair =>
          cases Result.ok_injective h
          exact stepBacking.trans hresult
    | «Sort» l =>
      peel h as ⟨exported, hexport⟩
      obtain ⟨l', en'⟩ := exported
      peel h as ⟨built, hnode⟩
      obtain ⟨e, t⟩ := built
      cases Result.ok_injective h
      exact (queryExportLevelBacking _ _ _ hexport).trans (terms_node_backing hnode).2
    | Nat n =>
      peel h as ⟨a, _ignored⟩
      peel h as ⟨built, hnode⟩
      obtain ⟨e, t⟩ := built
      cases Result.ok_injective h
      exact (terms_node_backing hnode).2
    | Str e =>
      cases Result.ok_injective h
      exact queryBackingOfEqual rfl
    | Unused =>
      peel h as ⟨failed, hfail⟩
      obtain ⟨f, en'⟩ := failed
      cases Result.ok_injective h
      exact queryBackingOfEqual (queryFailStrTerms hfail)
    | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ =>
      peel h as ⟨domain, hdomain⟩
      obtain ⟨r, en1⟩ := domain
      have dBack := queryBackingOfEqual (queryLamDomainTerms hdomain)
      cases r with
      | Err _ =>
        cases Result.ok_injective h
        exact dBack
      | Ok dom =>
        peel h as ⟨quoted, hquote⟩
        obtain ⟨r, en2⟩ := quoted
        have qBack := dBack.trans (ihQuote en1 dom (r, en2) hquote)
        cases r with
        | Err _ =>
          cases Result.ok_injective h
          exact qBack
        | Ok domExpr =>
          peel h as ⟨fresh, hfresh⟩
          obtain ⟨x, en3⟩ := fresh
          peel h as ⟨quotedBody, hbody⟩
          obtain ⟨r, en4⟩ := quotedBody
          have bodyBack := ihBody _ v x (r, en4) hbody
          have bBack := (qBack.trans (queryBackingOfEqual (queryFreshTerms hfresh))).trans bodyBack
          cases r with
          | Err _ =>
            peel h as ⟨failed, hfail⟩
            obtain ⟨f, en5⟩ := failed
            cases Result.ok_injective h
            have kept := queryBinderFailureTerms hfail
            exact bBack.trans (queryBackingOfEqual kept)
          | Ok bodyExpr =>
            peel h as ⟨view', _ignored⟩
            peel h as ⟨val', _ignored⟩
            cases val' <;>
              (simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h
               peel h as ⟨built, hnode⟩
               obtain ⟨e, t⟩ := built
               cases Result.ok_injective h
               exact bBack.trans (terms_node_backing hnode).2)
  · intro quote ih en v x out h
    peel h as ⟨view, _ignored⟩
    peel h as ⟨val, _ignored⟩
    cases val <;>
      (simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h
       peel h as ⟨called, hcall⟩
       obtain ⟨r, en'⟩ := called
       have kept : en'.t = en.t := by first | exact queryApplyTerms hcall | exact queryInstantiateTerms hcall
       cases r with
       | Err _ =>
         cases Result.ok_injective h
         exact queryBackingOfEqual kept
       | Ok v' => exact (queryBackingOfEqual kept).trans (ih en' v' out h))
  · intro quote loop ihQuote ihLoop iter en e start out h
    peel h as ⟨next, _ignored⟩
    obtain ⟨o, iter'⟩ := next
    cases o with
    | none =>
      cases Result.ok_injective h
      exact queryBackingOfEqual rfl
    | some i =>
      peel h as ⟨arg, _ignored⟩
      peel h as ⟨quoted, hquote⟩
      obtain ⟨r, en'⟩ := quoted
      have hq := ihQuote en arg (r, en') hquote
      cases r with
      | Err _ =>
        cases Result.ok_injective h
        exact hq
      | Ok a =>
        peel h as ⟨built, happ⟩
        obtain ⟨e', t⟩ := built
        exact (hq.trans (terms_node_backing happ).2).trans (ihLoop iter' _ e' start out h)

private theorem queryPushLocalTerms {en en' : nbe.Engine} {ty i : U32} {value : Option U32}
    (call : nbe.Engine.push_local en ty value = .ok (i, en')) :
    en'.t = en.t := by
  unfold nbe.Engine.push_local at call
  unwind call
  cases Result.ok_injective call
  rfl

private theorem queryCheckerLocalBacking {ck ck' : check.Checker} {ty e : U32} {value binder : Option U32}
    (run : check.Checker.local ck ty value binder = .ok (e, ck')) : TermsBackingKept ck.en.t ck'.en.t := by
  unfold check.Checker.local at run
  peel run as ⟨step, pushed⟩
  obtain ⟨i, en⟩ := step
  have eq := queryPushLocalTerms pushed
  cases binder
  · peel run as ⟨built, node⟩
    obtain ⟨e, t⟩ := built
    cases Result.ok_injective run
    exact eq ▸ (terms_node_backing node).2
  · peel run as ⟨locals, _ignored⟩
    peel run as ⟨built, node⟩
    obtain ⟨e, t⟩ := built
    cases Result.ok_injective run
    exact eq ▸ (terms_node_backing node).2

private theorem queryOpenInnerBacking (n q : Usize) :
    ∀ (ck : check.Checker) (locals : alloc.vec.Vec U32) (e : U32) (i : Usize) (out),
      parse.query.open_loop0_loop0 ck n locals q e i = .ok out →
        TermsBackingKept ck.en.t (queryOpenInnerChecker out).en.t := by
  partial_induct parse.query.open_loop0_loop0
  intro loop ih ck locals e i out h
  by_cases inRange : i < n
  · simp only [inRange, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
    obtain ⟨node, readNode, h⟩ := bind_eq_ok h
    obtain ⟨step, call, h⟩ := bind_eq_ok h
    have backing : TermsBackingKept ck.en.t (match step with | .inl out => out.1.en.t | .inr out => out.2.en.t) := by
      cases node
      case Lam ty body =>
        by_cases first : q = 0#usize
        · simp only [first, ↓reduceIte] at call
          peel call as ⟨sub, substType⟩
          obtain ⟨dom, t⟩ := sub
          peel call as ⟨added, addLocal⟩
          obtain ⟨f, ck2⟩ := added
          peel call as ⟨ls, _ignored⟩
          cases Result.ok_injective call
          exact (terms_subst_many_backing substType).trans (queryCheckerLocalBacking addLocal)
        · simp only [first, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at call
          cases Result.ok_injective call
          exact queryBackingRefl _
      case Let ty rhs body =>
        by_cases first : q = 0#usize
        · simp only [first, ↓reduceIte] at call
          peel call as ⟨sub, substType⟩
          obtain ⟨dom, t⟩ := sub
          peel call as ⟨sub, substValue⟩
          obtain ⟨value, t1⟩ := sub
          peel call as ⟨added, addLocal⟩
          obtain ⟨f, ck2⟩ := added
          peel call as ⟨ls, _ignored⟩
          cases Result.ok_injective call
          exact ((terms_subst_many_backing substType).trans (terms_subst_many_backing substValue)).trans
            (queryCheckerLocalBacking addLocal)
        · simp only [first, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at call
          cases Result.ok_injective call
          exact queryBackingRefl _
      all_goals
        iterate 6 peel call as ⟨discard, _ignored⟩
        cases Result.ok_injective call
        exact queryBackingRefl _
    cases step with
    | inl state =>
      obtain ⟨ck1, ls, body⟩ := state
      exact backing.trans (ih ck1 ls body _ out h)
    | inr err =>
      cases Result.ok_injective h
      exact backing
  · simp only [inRange, ↓reduceIte] at h
    cases Result.ok_injective h
    exact queryBackingRefl _

private theorem queryOpenBacking {ck ck' : check.Checker} {args : Slice U32} {n : Usize} {r}
    (run : parse.query.open ck args n = .ok (r, ck')) : TermsBackingKept ck.en.t ck'.en.t := by
  have outer (n : Usize) :
      ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)) (ck : check.Checker)
        (locals bodies : alloc.vec.Vec U32) (out),
        parse.query.open_loop0 iter ck n locals bodies = .ok out → TermsBackingKept ck.en.t out.2.en.t := by
    partial_induct parse.query.open_loop0
    intro loop ih iter ck locals bodies out h
    peel h as ⟨read, _ignored⟩
    obtain ⟨next, iter'⟩ := read
    cases next with
    | none =>
      cases Result.ok_injective h
      exact queryBackingRefl _
    | some index =>
      obtain ⟨q, id⟩ := index
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      peel h as ⟨step, inner⟩
      have innerBacking := queryOpenInnerBacking n q ck locals id _ step inner
      cases step with
      | inl err =>
        obtain ⟨_, _⟩ := err
        cases Result.ok_injective h
        exact innerBacking
      | inr state =>
        obtain ⟨ck1, ls, t⟩ := state
        peel h as ⟨built, subst⟩
        obtain ⟨e, terms⟩ := built
        peel h as ⟨bs, _ignored⟩
        exact (innerBacking.trans (terms_subst_many_backing subst)).trans
          (ih iter' { ck1 with en := { ck1.en with t := terms } } ls bs out h)
  unfold parse.query.open at run
  peel run as ⟨i, _ignored⟩
  peel run as ⟨it, _ignored⟩
  exact outer n it ck _ _ _ run

private theorem queryLookupTerms {en en' : nbe.Engine} {envId : nbe.EnvId} {i : U32}
    {r : core.result.Result nbe.V nbe.Fail}
    (h : nbe.Engine.lookup en envId i = .ok (r, en')) : en'.t = en.t :=
  (nbe.Engine.lookup.terms_kept _ _ _ _ h).2

private theorem queryExactVarsTerms {en en' : nbe.Engine} {envId : nbe.EnvId}
    (h : nbe.Engine.exact_vars en envId = .ok en') : en'.t = en.t :=
  (nbe.Engine.exact_vars.terms_kept _ _ _ h)

private abbrev QueryLevelIter := core.slice.iter.IterMut U32

private theorem queryDiagnosticExport (i e len : U32) (vars : alloc.vec.Vec U32)
    (mentioned : Usize) (values : alloc.vec.Vec U32) (subst : U32)
    (params : alloc.sync.Arc (Slice U32)) (i1 : U32)
    (packed : Slice scope_backend.PackedNode) (extra : Slice (Array U32 2#usize))
    (declMeta : Slice env.DeclMeta) (ev : env.Environment) (ctx : synthetic.Context)
    (packed' : Slice scope_backend.PackedNode) (extra' : Slice (Array U32 2#usize))
    (declMeta' : Slice env.DeclMeta) (ev' : env.Environment) (ctx' : synthetic.Context) :
    ∀ (it : QueryLevelIter) back en out,
      nbe.diagnostic.diagnostic_expr_loop0_loop0 it back en i e len vars mentioned values
        subst params i1 packed extra declMeta ev ctx packed' extra' declMeta' ev' ctx' = .ok out →
      TermsBackingKept en.t out.1.t := by
  partial_induct nbe.diagnostic.diagnostic_expr_loop0_loop0
  intro loop ih it back en out h
  peel h as ⟨step, stepRun⟩
  unfold core.slice.iter.IteratorIterMut.next at stepRun
  split at stepRun
  · cases Result.ok_injective stepRun
    peel h as ⟨exported, exportRun⟩
    obtain ⟨_, en'⟩ := exported
    exact (queryExportLevelBacking _ _ _ exportRun).trans (ih _ _ en' out h)
  · cases Result.ok_injective stepRun
    cases Result.ok_injective h
    exact queryBackingRefl _

private def queryDiagExprOutput :
    (U32 × nbe.Engine) ⊕ (core.result.Result U32 nbe.Fail × nbe.Engine ×
      core.iter.adapters.rev.Rev (core.ops.range.Range U32) ×
      (core.iter.adapters.rev.Rev (core.ops.range.Range U32) →
        core.iter.adapters.rev.Rev (core.ops.range.Range U32))) → nbe.Engine
  | .inl out => out.2
  | .inr out => out.2.1

private theorem queryDiagnosticExprLoop (envId e len : U32) (vars : alloc.vec.Vec U32)
    (packed : Slice scope_backend.PackedNode) (extra : Slice (Array U32 2#usize))
    (declMeta : Slice env.DeclMeta) (ev : env.Environment) (ctx : synthetic.Context) :
    ∀ iter en mentioned values out,
      nbe.diagnostic.diagnostic_expr_loop0 iter en envId e len vars mentioned values
        packed extra declMeta ev ctx = .ok out → TermsBackingKept en.t (queryDiagExprOutput out).t := by
  partial_induct nbe.diagnostic.diagnostic_expr_loop0
  intro loop ih iter en mentioned values out h
  peel h as ⟨step, _ignored⟩
  obtain ⟨o, iter'⟩ := step
  cases o with
  | none =>
    peel h as ⟨envNode, _ignored⟩
    obtain ⟨⟨en1, e1⟩, subst, h⟩ := bind_eq_ok h
    have backing : TermsBackingKept en.t en1.t := by
      peel subst as ⟨branch, _ignored⟩
      · cases Result.ok_injective subst
        exact queryBackingRefl _
      · iterate 5 peel subst as ⟨unused, _ignored⟩
        peel subst as ⟨iterator, iteratorRun⟩
        obtain ⟨it, set⟩ := iterator
        unfold MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
          core.slice.Slice.iter_mut at iteratorRun
        simp only [bind_ok] at iteratorRun
        cases Result.ok_injective iteratorRun
        peel subst as ⟨exported, exportedRun⟩
        obtain ⟨en2, it', set⟩ := exported
        have back := queryDiagnosticExport envId e len vars mentioned values envNode.subst _
          nbe.NONE packed extra declMeta ev ctx en.packed en.extra en.decl_meta en.env en.context
          _ _ _ _ exportedRun
        peel subst as ⟨inst, instRun⟩
        obtain ⟨e2, t⟩ := inst
        cases Result.ok_injective subst
        exact back.trans (terms_instantiate_levels_backing instRun)
    peel h as ⟨sub, subRun⟩
    obtain ⟨e2, t⟩ := sub
    cases Result.ok_injective h
    exact backing.trans (terms_subst_many_backing subRun)
  | some i =>
    obtain ⟨step, stepRun, h⟩ := bind_eq_ok h
    have backing : match step with
        | .inl _ => True
        | .inr (.inl (en', _, _, _)) => TermsBackingKept en.t en'.t
        | .inr (.inr (r, en', _, _)) => TermsBackingKept en.t en'.t := by
      peel stepRun as ⟨branch, _ignored⟩
      · peel stepRun as ⟨var, _ignored⟩
        peel stepRun as ⟨branch, _ignored⟩
        · peel stepRun as ⟨found, findRun⟩
          obtain ⟨r, en'⟩ := found
          have kept := queryLookupTerms findRun
          cases r with
          | Err _ =>
            cases Result.ok_injective stepRun
            exact queryBackingOfEqual kept
          | Ok v =>
            peel stepRun as ⟨quoted, quoteRun⟩
            obtain ⟨r, en''⟩ := quoted
            have back := (queryBackingOfEqual kept).trans (quote_terms_backing _ _ _ quoteRun)
            cases r <;> (cases Result.ok_injective stepRun; exact back)
        · cases Result.ok_injective stepRun
          trivial
      · cases Result.ok_injective stepRun
        trivial
    obtain ⟨next, nextRun, h⟩ := bind_eq_ok h
    have back : match next with
        | .inl (en', _, _, _) => TermsBackingKept en.t en'.t
        | .inr (_, en', _, _) => TermsBackingKept en.t en'.t := by
      cases step with
      | inl iter'' =>
        peel nextRun as ⟨node, nodeRun⟩
        obtain ⟨id, t⟩ := node
        cases Result.ok_injective nextRun
        exact (terms_node_backing nodeRun).2
      | inr step =>
        cases Result.ok_injective nextRun
        cases next <;> exact backing
    cases next with
    | inr refused =>
      obtain ⟨r, en', rest, put⟩ := refused
      cases Result.ok_injective h
      exact back
    | inl state =>
      obtain ⟨en', mentioned', iter'', term⟩ := state
      peel h as ⟨values', _ignored⟩
      exact back.trans (ih iter'' en' mentioned' values' out h)

private theorem queryFailTerms {en en' : nbe.Engine} {T : Type} {convert : core.convert.Into T nbe.Failure} {f : T} {r : nbe.Fail}
    (h : nbe.Engine.fail convert en f = .ok (r, en')) : en'.t = en.t :=
  (nbe.Engine.fail.terms_kept convert _ _ _ h).2

private theorem queryDiagnosticExprBacking {en : nbe.Engine} {envId : nbe.EnvId} {e : U32}
    {out : core.result.Result U32 nbe.Fail × nbe.Engine}
    (h : nbe.diagnostic.diagnostic_expr en envId e = .ok out) :
    TermsBackingKept en.t out.2.t := by
  unfold nbe.diagnostic.diagnostic_expr at h
  peel h as ⟨env, _ignored⟩
  peel h as ⟨en1, varsRun⟩
  have kept := queryExactVarsTerms varsRun
  iterate 4 peel h as ⟨unused, _ignored⟩
  peel h as ⟨branch, _ignored⟩
  · peel h as ⟨failed, failRun⟩
    obtain ⟨f, out⟩ := failed
    cases Result.ok_injective h
    exact queryBackingOfEqual ((queryFailTerms failRun).trans kept)
  · peel h as ⟨iter, _ignored⟩
    peel h as ⟨step, stepRun⟩
    have back := (queryBackingOfEqual kept).trans (queryDiagnosticExprLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ stepRun)
    cases step with
    | inl pair =>
      obtain ⟨e', en'⟩ := pair
      cases Result.ok_injective h
      exact back
    | inr pair =>
      obtain ⟨r, en', _, _⟩ := pair
      cases Result.ok_injective h
      exact back

private theorem queryQuoteBacking' {en : nbe.Engine} {v : nbe.V}
    {out : core.result.Result U32 nbe.Fail × nbe.Engine}
    (h : nbe.Engine.quote en v = .ok out) : TermsBackingKept en.t out.2.t :=
  quote_terms_backing _ _ _ h

private theorem queryNodeBacking {t : term.Terms} {node : expr_ast.Node}
    {out : U32 × term.Terms} (h : term.Terms.node t node = .ok out) :
    TermsBackingKept t out.2 :=
  (terms_node_backing (e := out.1) h).2

private theorem queryAppBacking {t : term.Terms} {f a : U32}
    {out : U32 × term.Terms} (h : term.Terms.app t f a = .ok out) :
    TermsBackingKept t out.2 := by
  unfold term.Terms.app at h
  exact queryNodeBacking h

local macro "query_backing_return " h:ident : tactic => `(tactic| (
  subst_pairs
  cases Result.ok_injective $h:ident
  first
  | exact queryBackingRefl _
  | chain_term_backing))

private theorem queryDiagnosticTermBacking {en : nbe.Engine} {expr : nbe.diagnostic.DiagnosticExpr}
    {out : core.result.Result U32 nbe.Fail × nbe.Engine}
    (h : nbe.diagnostic.diagnostic_term en expr = .ok out) : TermsBackingKept en.t out.2.t := by
  unfold nbe.diagnostic.diagnostic_term at h
  cases expr <;> simp only at h
  all_goals
    first
    | exact queryQuoteBacking' h
    | exact queryDiagnosticExprBacking h
    | (unwind h using [queryQuoteBacking', queryAppBacking, queryNodeBacking]
       all_goals query_backing_return h)

private theorem queryTyValueTerms {en en' : nbe.Engine} {ty : nbe.Ty}
    {r : core.result.Result nbe.V nbe.Fail}
    (h : nbe.Engine.ty_value en ty = .ok (r, en')) : en'.t = en.t := by
  rw [nbe.Engine.ty_value.eq_def] at h
  cases ty with
  | Value _ =>
    cases Result.ok_injective h
    rfl
  | Term _ _ => exact engine_eval_terms_frame h

private theorem queryTyValueBacking {en : nbe.Engine} {ty : nbe.Ty}
    {out : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (h : nbe.Engine.ty_value en ty = .ok out) : TermsBackingKept en.t out.2.t :=
  queryBackingOfEqual (queryTyValueTerms (r := out.1) h)

private abbrev QueryDiagnosticResult := core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail

private theorem queryBuildDiagnosticBacking {en : nbe.Engine} {kind : nbe.diagnostic.DiagnosticKind}
    {out : QueryDiagnosticResult × nbe.Engine}
    (h : nbe.diagnostic.build_diagnostic en kind = .ok out) :
    TermsBackingKept en.t out.2.t := by
  unfold nbe.diagnostic.build_diagnostic at h
  cases kind <;> simp only at h <;>
    unwind h using [queryQuoteBacking', queryTyValueBacking, queryDiagnosticExprBacking, queryDiagnosticTermBacking]
  all_goals query_backing_return h

private theorem queryRestoreDiagnosticTerms {en en' : nbe.Engine} {state : nbe.diagnostic.DiagnosticState}
    (h : nbe.diagnostic.Engine.restore_diagnostic_state en state = .ok en') : en'.t = en.t := by
  unfold nbe.diagnostic.Engine.restore_diagnostic_state at h
  cases Result.ok_injective h
  rfl

private theorem querySourceBinderTerms {en en' : nbe.Engine} {source : U32} {r : nbe.Fail}
    (h : nbe.diagnostic.Engine.source_binder en source = .ok (r, en')) : en'.t = en.t :=
  (nbe.diagnostic.Engine.source_binder.terms_kept _ _ _ h).2

private theorem queryBinderFailureBacking {en : nbe.Engine} {d : nbe.V}
    {out : nbe.Fail × nbe.Engine} (h : nbe.diagnostic.Engine.binder_failure en d = .ok out) :
    TermsBackingKept en.t out.2.t :=
  queryBackingOfEqual (queryBinderFailureTerms (f := out.1) h)

private theorem querySourceBinderBacking {en : nbe.Engine} {source : U32}
    {out : nbe.Fail × nbe.Engine} (h : nbe.diagnostic.Engine.source_binder en source = .ok out) :
    TermsBackingKept en.t out.2.t :=
  queryBackingOfEqual (querySourceBinderTerms (r := out.1) h)

private theorem queryExceptionBindersBacking (ds saved : nbe.diagnostic.DiagnosticState)
    (ev : env.Environment) (ctx : synthetic.Context)
    (packed : Slice scope_backend.PackedNode) (extra : Slice (Array U32 2#usize))
    (declMeta : Slice env.DeclMeta) (ev1 : env.Environment) (ctx1 : synthetic.Context)
    (packed' : Slice scope_backend.PackedNode) (extra' : Slice (Array U32 2#usize))
    (declMeta' : Slice env.DeclMeta) (ev2 : env.Environment) (ctx2 : synthetic.Context) :
    ∀ iter en r out,
      nbe.diagnostic.exception_loop0_loop0 iter en ds saved r ev ctx packed extra declMeta ev1 ctx1
        packed' extra' declMeta' ev2 ctx2 = .ok out → TermsBackingKept en.t out.1.t := by
  partial_induct nbe.diagnostic.exception_loop0_loop0
  intro loop ih iter en r out h
  peel h as ⟨step, _ignored⟩
  obtain ⟨o, iter'⟩ := step
  cases o with
  | none =>
    cases Result.ok_injective h
    exact queryBackingRefl _
  | some binder =>
    obtain ⟨state, domain, source⟩ := binder
    peel h as ⟨en1, restore⟩
    obtain ⟨⟨en2, r2⟩, stepRun, h⟩ := bind_eq_ok h
    have back : TermsBackingKept en1.t en2.t := by
      cases r <;> simp only at stepRun <;>
        unwind stepRun using [queryQuoteBacking', queryBinderFailureBacking, querySourceBinderBacking]
      all_goals query_backing_return stepRun
    exact (queryBackingOfEqual (queryRestoreDiagnosticTerms restore)).trans
      (back.trans (ih iter' en2 r2 out h))

private theorem queryTakeFailureTerms {en en' : nbe.Engine} {f : nbe.Failure}
    (h : nbe.Engine.take_failure en = .ok (f, en')) : en'.t = en.t :=
  (nbe.Engine.take_failure.terms_kept _ _ h).2

private theorem queryExceptionLoopBacking (ev : env.Environment) (ctx : synthetic.Context) :
    ∀ en f out, nbe.diagnostic.exception_loop0 en f ev ctx = .ok out →
      TermsBackingKept en.t out.2.t := by
  partial_induct nbe.diagnostic.exception_loop0
  intro loop ih en f out h
  cases f with
  | Error err =>
    simp only [bind_ok] at h
    cases Result.ok_injective h
    exact queryBackingRefl _
  | Diagnostic pending =>
    peel h as ⟨saved, _ignored⟩
    peel h as ⟨en1, restore⟩
    peel h as ⟨built, buildRun⟩
    obtain ⟨r, en2⟩ := built
    peel h as ⟨iter, _ignored⟩
    peel h as ⟨bound, bindRun⟩
    obtain ⟨en3, r'⟩ := bound
    peel h as ⟨en4, restoreSaved⟩
    have back := (queryBackingOfEqual (queryRestoreDiagnosticTerms restore)).trans
      ((queryBuildDiagnosticBacking buildRun).trans
        ((queryExceptionBindersBacking _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bindRun).trans
          (queryBackingOfEqual (queryRestoreDiagnosticTerms restoreSaved))))
    cases r' with
    | Ok err =>
      simp only [bind_ok] at h
      cases Result.ok_injective h
      exact back
    | Err _ =>
      peel h as ⟨failed, failRun⟩
      obtain ⟨f', en5⟩ := failed
      unwind h
      exact back.trans ((queryBackingOfEqual (queryTakeFailureTerms failRun)).trans (ih en5 f' out h))

private theorem queryExceptionBacking {en : nbe.Engine} {f : nbe.Failure}
    {out : error_ast.Error error.Diagnostic × nbe.Engine}
    (h : nbe.diagnostic.exception en f = .ok out) : TermsBackingKept en.t out.2.t :=
  queryExceptionLoopBacking en.env en.context en f out h

private theorem queryTakeFailureBacking {en : nbe.Engine} {out : nbe.Failure × nbe.Engine}
    (h : nbe.Engine.take_failure en = .ok out) : TermsBackingKept en.t out.2.t :=
  queryBackingOfEqual (queryTakeFailureTerms (f := out.1) h)

private theorem queryVerdictBacking {T : Type} {en : nbe.Engine} {r : core.result.Result T nbe.Fail}
    {out : core.result.Result T (error_ast.Error error.Diagnostic) × nbe.Engine}
    (h : nbe.diagnostic.verdict en r = .ok out) : TermsBackingKept en.t out.2.t := by
  unfold nbe.diagnostic.verdict at h
  cases r <;> simp only at h <;> unwind h using [queryTakeFailureBacking, queryExceptionBacking]
  all_goals query_backing_return h

private theorem queryEvalTermsBacking {en : nbe.Engine} {id : nbe.EnvId} {e : U32}
    {out : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (h : nbe.Engine.eval en id e = .ok out) : TermsBackingKept en.t out.2.t :=
  queryBackingOfEqual (engine_eval_terms_frame (r := out.1) h)

private theorem queryInferTermsBacking {en : nbe.Engine} {checked : Bool} {id : nbe.EnvId} {e : U32}
    {out : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (h : nbe.Engine.infer en checked id e = .ok out) : TermsBackingKept en.t out.2.t :=
  queryBackingOfEqual (Layered.Check.engine_infer_terms_frame (result := out.1) h)

private theorem queryWhnfTermsBacking {en : nbe.Engine} {v : nbe.V}
    {out : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (h : nbe.Engine.whnf en v = .ok out) : TermsBackingKept en.t out.2.t :=
  queryBackingOfEqual (Layered.Check.engine_whnf_terms_frame (result := out.1) h)

private theorem queryConvTypesBacking {en : nbe.Engine} {x y : nbe.V}
    {out : core.result.Result Bool nbe.Fail × nbe.Engine}
    (h : nbe.Engine.conv_types en x y = .ok out) : TermsBackingKept en.t out.2.t :=
  queryBackingOfEqual (engine_conv_types_terms_frame (r := out.1) h)

private theorem queryEvalTermBacking {en : nbe.Engine} {e : U32}
    {out : core.result.Result nbe.V (error_ast.Error error.Diagnostic) × nbe.Engine}
    (h : nbe.Engine.eval_term en e = .ok out) : TermsBackingKept en.t out.2.t := by
  unfold nbe.Engine.eval_term at h
  obtain ⟨step, call, h⟩ := bind_eq_ok h
  exact (queryEvalTermsBacking call).trans (queryVerdictBacking h)

private theorem queryInferTermBacking {en : nbe.Engine} {e : U32} {checked : Bool}
    {out : core.result.Result nbe.V (error_ast.Error error.Diagnostic) × nbe.Engine}
    (h : nbe.Engine.infer_term en checked e = .ok out) : TermsBackingKept en.t out.2.t := by
  unfold nbe.Engine.infer_term at h
  obtain ⟨step, call, h⟩ := bind_eq_ok h
  exact (queryInferTermsBacking call).trans (queryVerdictBacking h)

private theorem queryWeakHeadBacking {en : nbe.Engine} {v : nbe.V}
    {out : core.result.Result nbe.V (error_ast.Error error.Diagnostic) × nbe.Engine}
    (h : nbe.Engine.weak_head en v = .ok out) : TermsBackingKept en.t out.2.t := by
  unfold nbe.Engine.weak_head at h
  obtain ⟨step, call, h⟩ := bind_eq_ok h
  exact (queryWhnfTermsBacking call).trans (queryVerdictBacking h)

private theorem queryTypesAgreeBacking {en : nbe.Engine} {x y : nbe.V}
    {out : core.result.Result Bool (error_ast.Error error.Diagnostic) × nbe.Engine}
    (h : nbe.Engine.types_agree en x y = .ok out) : TermsBackingKept en.t out.2.t := by
  unfold nbe.Engine.types_agree at h
  obtain ⟨step, call, h⟩ := bind_eq_ok h
  exact (queryConvTypesBacking call).trans (queryVerdictBacking h)

private theorem queryReadBackBacking {en : nbe.Engine} {v : nbe.V}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × nbe.Engine}
    (h : nbe.Engine.read_back en v = .ok out) : TermsBackingKept en.t out.2.t := by
  unfold nbe.Engine.read_back at h
  obtain ⟨step, call, h⟩ := bind_eq_ok h
  exact (queryQuoteBacking' call).trans (queryVerdictBacking h)

private theorem queryCheckerReduceBacking {ck : check.Checker} {e : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.reduce ck e = .ok out) : TermsBackingKept ck.en.t out.2.en.t := by
  unfold check.Checker.reduce at h
  unwind h using [queryEvalTermBacking, queryWeakHeadBacking, queryReadBackBacking]
  all_goals query_backing_return h

private theorem queryCheckerInferBacking {ck : check.Checker} {e : U32} {checked : Bool}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.infer ck e checked = .ok out) : TermsBackingKept ck.en.t out.2.en.t := by
  unfold check.Checker.infer at h
  unwind h using [queryInferTermBacking, queryReadBackBacking]
  all_goals query_backing_return h

private theorem queryCheckerDefeqBacking {ck : check.Checker} {a b : U32}
    {out : core.result.Result Bool (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.defeq ck a b = .ok out) : TermsBackingKept ck.en.t out.2.en.t := by
  unfold check.Checker.defeq at h
  unwind h using [queryEvalTermBacking, queryTypesAgreeBacking]
  all_goals query_backing_return h

private theorem queryOpenBacking' {ck : check.Checker} {args : Slice U32} {n : Usize}
    {out : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic) × check.Checker}
    (h : parse.query.open ck args n = .ok out) : TermsBackingKept ck.en.t out.2.en.t :=
  queryOpenBacking (r := out.1) h

private theorem queryBindBacking {ck : check.Checker} {vars : Slice U32} {body : U32} {lam : Bool}
    {out : U32 × check.Checker}
    (h : check.Checker.bind ck vars body lam = .ok out) : TermsBackingKept ck.en.t out.2.en.t :=
  checker_bind_backing (res := out.1) h

private theorem queryAnswerBacking {ck ck' : check.Checker} {q : parse.query.Query} {n : Usize} {r}
    (h : parse.query.answer ck q n = .ok (r, ck')) : TermsBackingKept ck.en.t ck'.en.t := by
  cases q <;> simp only [parse.query.answer, lift, bind_ok] at h <;>
    unwind h using [queryOpenBacking', queryCheckerReduceBacking, queryCheckerInferBacking,
      queryCheckerDefeqBacking, queryBindBacking]
  all_goals query_backing_return h

private theorem queryAnswerKeeps {ck ck' : check.Checker} {q : parse.query.Query} {n : Usize} {r}
    (run : parse.query.answer ck q n = .ok (r, ck')) :
    ck'.en.env = ck.en.env ∧ TermsBackingKept ck.en.t ck'.en.t :=
  ⟨congrArg NamesKey.env (queryAnswerKey run), queryAnswerBacking run⟩

/-! The verifier's builders keep the arenas and their leases. The generated proofs follow each
call and compose the backing relation at the returning verifier. -/

section VerifierBacking

-- Some schema loops capture the parameters of all preceding checks.
set_option maxRecDepth 8192
-- Unwinding the largest schema checks traverses many dependent matches.
set_option maxHeartbeats 3000000

private theorem verifierConstBacking {t : term.Terms} {nm : U32} {levels : Slice U32}
    {out : U32 × term.Terms} (h : term.Terms.constant t nm levels = .ok out) :
    TermsBackingKept t out.2 := by
  unfold term.Terms.constant at h
  peel h as ⟨unused, _ignored⟩
  exact queryNodeBacking h

private theorem verifierAppsBacking {t : term.Terms} {fn : U32} {args : Slice U32}
    {out : U32 × term.Terms} (h : term.Terms.apps t fn args = .ok out) :
    TermsBackingKept t out.2 := by
  have apps : ∀ it src f out, term.Terms.apps_loop it src f = .ok out →
      TermsBackingKept src out.2 := by
    partial_induct term.Terms.apps_loop
    intro loop ih it src f out h
    obtain ⟨⟨arg, it'⟩, _, h⟩ := bind_eq_ok h
    cases arg with
    | none => cases Result.ok_injective h; exact queryBackingRefl _
    | some a =>
      obtain ⟨⟨f', src'⟩, step, h⟩ := bind_eq_ok h
      exact (queryAppBacking step).trans (ih it' src' f' out h)
  unfold term.Terms.apps at h
  peel h as ⟨it, _ignored⟩
  exact apps it _ _ _ h

private theorem verifierAbstractBacking {t : term.Terms} {e v d : U32}
    {out : U32 × term.Terms} (h : term.Terms.abstract_free t e v d = .ok out) :
    TermsBackingKept t out.2 :=
  terms_abstract_free_backing (r := out.1) h

private theorem verifierDeclTypeBacking {en : nbe.Engine} {ty : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × nbe.Engine}
    (h : nbe.Engine.check_decl_type en ty = .ok out) : TermsBackingKept en.t out.2.t := by
  unfold nbe.Engine.check_decl_type at h
  obtain ⟨⟨r, en'⟩, call, h⟩ := bind_eq_ok h
  exact (queryBackingOfEqual (engine_check_telescope_terms_frame call)).trans (queryVerdictBacking h)

private theorem verifierDeclValueBacking {en : nbe.Engine} {e ty : U32}
    {out : core.result.Result Bool (error_ast.Error error.Diagnostic) × nbe.Engine}
    (h : nbe.Engine.check_decl_value en e ty = .ok out) : TermsBackingKept en.t out.2.t := by
  unfold nbe.Engine.check_decl_value at h
  obtain ⟨⟨r, en'⟩, call, h⟩ := bind_eq_ok h
  exact (queryBackingOfEqual (engine_check_value_terms_frame call)).trans (queryVerdictBacking h)

private abbrev verifierLoopOutput : (Option Unit × native.Verifier) ⊕ native.Verifier → native.Verifier
  | .inl out => out.2
  | .inr out => out

section
open Lean Elab Tactic Meta Command

private def verifierBackingName (n : Name) : Name :=
  Name.mkSimple ("verifier_" ++ n.getString!.replace "." "_" ++
    (if n.getPrefix.getString! == "impl" then "_impl_backing" else "_backing"))

private partial def verifierOutputExpr (out : Expr) : MetaM (Option Expr) := do
  let ty ← whnf (← inferType out)
  if ty.isConstOf ``native.Verifier then
    return some out
  if ty.isAppOfArity ``Sum 2 then
    let x ← mkAppM ``verifierLoopOutput #[out]
    return some x
  if ty.isAppOfArity ``Prod 2 then
    if let some v ← verifierOutputExpr (← mkAppM ``Prod.snd #[out]) then
      return some v
    verifierOutputExpr (← mkAppM ``Prod.fst #[out])
  else
    return none

private def verifierTermsExpr (v : Expr) : MetaM Expr := do
  mkAppM ``nbe.Engine.t #[← mkAppM ``native.Verifier.en #[v]]

private def verifierFixedParameters (fn : Name) : MetaM (Array Name) := do
  let induct := fn ++ `fixpoint_induct
  executeReservedNameAction induct
  forallTelescope (← inferType (← mkConstWithFreshMVarLevels induct)) fun xs _ => do
    (xs.extract 0 (xs.size - 3)).mapM fun x => return (← x.fvarId!.getDecl).userName

private def verifierBackingType (fn : Name) (fixed : Array Name) : TermElabM Expr := do
  let f ← mkConstWithFreshMVarLevels fn
  forallTelescope (← inferType f) fun xs resultType => do
    let fvs ← xs.mapM fun x => x.fvarId!.getDecl
    let some input := fvs.find? (fun x => x.type.isConstOf ``native.Verifier)
      | throwError "expected a verifier argument"
    let outTy := resultType.appArg!
    withLocalDecl `out .implicit outTy fun out => do
      let some result ← verifierOutputExpr out | throwError "expected a returning verifier"
      let premise ← mkEq (mkAppN f xs) (← mkAppM ``Result.ok #[out])
      let target ← mkAppM ``TermsBackingKept #[← verifierTermsExpr input.toExpr, ← verifierTermsExpr result]
      let flags := fvs.map fun x => fixed.contains x.userName
      let fixedArgs := (xs.zip flags).filterMap fun (x, keep) => if keep then some x else none
      let rest := (xs.zip flags).filterMap fun (x, keep) => if keep then none else some x
      let ty ← mkForallFVars (fixedArgs ++ rest ++ #[out]) (← mkArrow premise target)
      let rec implicitize (n : Nat) (type : Expr) : Expr :=
        match n, type with
        | n + 1, .forallE nm domain body _ =>
          .forallE nm domain (implicitize n body) .implicit
        | _, t => t
      let ty := implicitize (xs.size + 1) ty
      pure ty

private def verifierBackingSteps (call : Ident) (routineLemmas : Array Ident) : TacticM Unit := do
  let action ← `(tactic| unwind_step $call:ident $routineLemmas:ident*)
  evalTactic (← `(tactic| repeat' ($action:tactic)))
  let goals ← getGoals
  let mut remaining := []
  for goal in goals do
    setGoals [goal]
    withMainContext do
      let h ← getLocalDeclFromUserName call.getId
      let some (_, lhs, _) := (← instantiateMVars h.type).eq? | return
      let head := lhs.consumeMData.getAppFn.constName?
      for frame in routineLemmas do
        if head.isSome && (← unwindLemmaHead frame.getId) == head then
          evalTactic (← `(tactic| have := $frame $call))
    remaining := remaining ++ (← getGoals)
  setGoals remaining

private def verifierFrameLemmas (fn : Name) : TacticM (Array Ident) := do
  let some info := (← getEnv).find? fn | throwError "missing verifier function"
  let equation := fn ++ `eq_def
  executeReservedNameAction equation
  let body := ((← getEnv).find? equation).map (·.type) |>.getD (info.value?.getD info.type)
  let names := body.getUsedConstants
  let env ← getEnv
  let methods := names.filterMap fun callee =>
    if (``native.Verifier).isPrefixOf callee then
      let frame := mkPrivateName env (`Layered.Stateful ++ verifierBackingName callee)
      if env.contains frame then some (mkIdent frame) else none
    else none
  let primitives := #[mkIdent ``queryNodeBacking, mkIdent ``verifierConstBacking,
    mkIdent ``verifierAppsBacking, mkIdent ``verifierAbstractBacking, mkIdent ``verifierDeclTypeBacking,
    mkIdent ``verifierDeclValueBacking, mkIdent ``queryEvalTermBacking, mkIdent ``queryTypesAgreeBacking]
  pure (methods ++ primitives)

local elab "walk_verifier_backing " call:ident " for " fn:ident : tactic => withMainContext do
  let fnName ← realizeGlobalConstNoOverloadWithInfo fn
  verifierBackingSteps call (← verifierFrameLemmas fnName)

local elab "intro_verifier_fixed " count:num : tactic => do
  let (_, g) ← (← getMainGoal).introN count.getNat
  replaceMainGoal [g]

elab "derive_verifier_backing " fn:ident : command => do
  let (fnName, sig, fixedCount, isLoop) ← liftTermElabM do
    let callee ← realizeGlobalConstNoOverloadWithInfo fn
    let isLoop := (PartialFixpoint.eqnInfoExt.find? (← getEnv) callee).isSome
    let fixed ← if isLoop then verifierFixedParameters callee else pure #[]
    return (callee, ← verifierBackingType callee fixed, fixed.size, isLoop)
  let frameName := mkPrivateName (← getEnv) (`Layered.Stateful ++ verifierBackingName fnName ++ `Spec)
  liftTermElabM do
    addDecl (.defnDecl {
      «name» := frameName
      levelParams := []
      type := mkSort .zero
      value := sig
      hints := .regular 0
      safety := .safe })
  let spec := mkIdent frameName
  let theoremName := mkIdent (verifierBackingName fnName)
  let fixedCount := Syntax.mkNumLit (toString fixedCount)
  if isLoop then
    elabCommand (← `(command| private theorem $theoremName:ident : $spec := by
      unfold $spec
      intro_verifier_fixed $fixedCount:num
      partial_induct $fn
      intro loop ih
      intros
      name_last h
      walk_verifier_backing h for $fn
      all_goals
        first
        | (steps_with ih; query_backing_return h)
        | (have := ih h; subst_pairs; chain_term_backing)
        | (subst_pairs; chain_term_backing)))
  else
    elabCommand (← `(command| private theorem $theoremName:ident : $spec := by
      unfold $spec
      intros
      name_last h
      unfold $fn at h
      walk_verifier_backing h for $fn
      all_goals first | query_backing_return h | (subst_pairs; chain_term_backing)))

end

derive_verifier_backing native.Verifier.arrow
derive_verifier_backing native.Verifier.c
derive_verifier_backing native.Verifier.bool_arrow2
derive_verifier_backing native.Verifier.app
derive_verifier_backing native.Verifier.c1
derive_verifier_backing native.Verifier.eq
derive_verifier_backing native.Verifier.impl.nat
derive_verifier_backing native.Verifier.eq_nat
derive_verifier_backing native.Verifier.pi
derive_verifier_backing native.Verifier.lam
derive_verifier_backing native.Verifier.holds_loop
derive_verifier_backing native.Verifier.holds
derive_verifier_backing native.Verifier.typed
derive_verifier_backing native.Verifier.app2
derive_verifier_backing native.Verifier.hole
derive_verifier_backing native.Verifier.congruence
derive_verifier_backing native.Verifier.bool_lit
derive_verifier_backing native.Verifier.bits_function_schemas_loop
derive_verifier_backing native.Verifier.bits_function_schemas
derive_verifier_backing native.Verifier.konst
derive_verifier_backing native.Verifier.family
derive_verifier_backing native.Verifier.sig
derive_verifier_backing native.Verifier.measure
derive_verifier_backing native.Verifier.mu
derive_verifier_backing native.Verifier.le
derive_verifier_backing native.Verifier.impl.succ
derive_verifier_backing native.Verifier.lt
derive_verifier_backing native.Verifier.rec_ty
derive_verifier_backing native.Verifier.pair
derive_verifier_backing native.Verifier.step_context
derive_verifier_backing native.Verifier.bits_context
derive_verifier_backing native.Verifier.lit
derive_verifier_backing native.Verifier.odd
derive_verifier_backing native.Verifier.dite
derive_verifier_backing native.Verifier.not
derive_verifier_backing native.Verifier.cdite
derive_verifier_backing native.Verifier.if_true
derive_verifier_backing native.Verifier.bits_step
derive_verifier_backing native.Verifier.bits_right
derive_verifier_backing native.Verifier.bits_on_false
derive_verifier_backing native.Verifier.bits_body
derive_verifier_backing native.Verifier.step_abstraction
derive_verifier_backing native.Verifier.bits_lam
derive_verifier_backing native.Verifier.bits_schemas
derive_verifier_backing native.Verifier.eager
derive_verifier_backing native.Verifier.start
derive_verifier_backing native.Verifier.fix_go
derive_verifier_backing native.Verifier.go_lam
derive_verifier_backing native.Verifier.fuel_ty
derive_verifier_backing native.Verifier.step_ty
derive_verifier_backing native.Verifier.step_lam
derive_verifier_backing native.Verifier.fun_ty
derive_verifier_backing native.Verifier.fix_step_schemas
derive_verifier_backing native.Verifier.decidable
derive_verifier_backing native.Verifier.prop
derive_verifier_backing native.Verifier.fix_logic_schemas
derive_verifier_backing native.Verifier.fix_measure_schemas
derive_verifier_backing native.Verifier.fix_context
derive_verifier_backing native.Verifier.descent
derive_verifier_backing native.Verifier.recursion
derive_verifier_backing native.Verifier.fix_recursion_schemas
derive_verifier_backing native.Verifier.fix_schemas
derive_verifier_backing native.Verifier.fuel_lemma
derive_verifier_backing native.Verifier.lt_succ_self
derive_verifier_backing native.Verifier.fuel_schemas
derive_verifier_backing native.Verifier.reflects_decide
derive_verifier_backing native.Verifier.reflects
derive_verifier_backing native.Verifier.intro
derive_verifier_backing native.Verifier.decides_bool_loop0_loop0
derive_verifier_backing native.Verifier.decides_bool_loop0
derive_verifier_backing native.Verifier.decides_bool
derive_verifier_backing native.Verifier.relation
derive_verifier_backing native.Verifier.decides
derive_verifier_backing native.Verifier.dite_schemas_loop
derive_verifier_backing native.Verifier.dite_schemas
derive_verifier_backing native.Verifier.fix_common
derive_verifier_backing native.Verifier.op_lam
derive_verifier_backing native.Verifier.unfolds_to_fix
derive_verifier_backing native.Verifier.bitwise
derive_verifier_backing native.Verifier.euclid_call
derive_verifier_backing native.Verifier.euclid_on_false
derive_verifier_backing native.Verifier.euclid_body
derive_verifier_backing native.Verifier.euclid_lam
derive_verifier_backing native.Verifier.euclid_schemas
derive_verifier_backing native.Verifier.gcd
derive_verifier_backing native.Verifier.mod_short
derive_verifier_backing native.Verifier.mod_fits
derive_verifier_backing native.Verifier.mod_branch_schemas
derive_verifier_backing native.Verifier.mod_branch
derive_verifier_backing native.Verifier.impl.zero
derive_verifier_backing native.Verifier.mod_unfold_schemas
derive_verifier_backing native.Verifier.fuel_context
derive_verifier_backing native.Verifier.base_case
derive_verifier_backing native.Verifier.on_short
derive_verifier_backing native.Verifier.step
derive_verifier_backing native.Verifier.go
derive_verifier_backing native.Verifier.on_fits
derive_verifier_backing native.Verifier.fuel_step_branch_schemas
derive_verifier_backing native.Verifier.fuel_step_schemas
derive_verifier_backing native.Verifier.on_zero
derive_verifier_backing native.Verifier.on_positive
derive_verifier_backing native.Verifier.fuel_entry_branch_schemas
derive_verifier_backing native.Verifier.fuel_entry_schemas
derive_verifier_backing native.Verifier.decides_le
derive_verifier_backing native.Verifier.fuel_recursion
derive_verifier_backing native.Verifier.modulo
derive_verifier_backing native.Verifier.succ_succ
derive_verifier_backing native.Verifier.ble
derive_verifier_backing native.Verifier.beq
derive_verifier_backing native.Verifier.base
derive_verifier_backing native.Verifier.shift_right
derive_verifier_backing native.Verifier.shift_left
derive_verifier_backing native.Verifier.power
derive_verifier_backing native.Verifier.sub
derive_verifier_backing native.Verifier.add
derive_verifier_backing native.Verifier.op

end VerifierBacking

private theorem verifierSuccBacking {t t' : term.Terms} {l out : U32}
    (h : term.Terms.succ t l = .ok (out, t')) : TermsBackingKept t t' := by
  unfold term.Terms.succ term.Universes.succ at h
  obtain ⟨step, call, h⟩ := bind_eq_ok h
  obtain ⟨i, u⟩ := step
  have leveled : term.Terms.level t (.Succ l) = .ok (i, { t with u }) := by
    simp only [term.Terms.level, call, bind_ok, Aeneas.Std.uncurry_apply_pair]
  have kept := (terms_level_backing leveled).2
  cases Result.ok_injective h
  exact kept

private theorem validation_named_const_backing {ck : check.Checker} {nm : Str} {us : Slice U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.named_const ck nm us = .ok out) : TermsBackingKept ck.en.t out.2.en.t := by
  unfold check.Checker.named_const at h
  unwind h using [verifierConstBacking]
  all_goals query_backing_return h

private theorem validation_local_backing {ck : check.Checker} {ty : U32} {value binder : Option U32}
    {out : U32 × check.Checker} (h : check.Checker.local ck ty value binder = .ok out) :
    TermsBackingKept ck.en.t out.2.en.t := queryCheckerLocalBacking (e := out.1) h

private theorem validation_succ_backing {t : term.Terms} {l : U32} {out : U32 × term.Terms}
    (h : term.Terms.succ t l = .ok out) : TermsBackingKept t out.2 :=
  verifierSuccBacking (out := out.1) h

set_option maxHeartbeats 3000000 in
-- The expected type branches on every reserved name.
private theorem validation_expected_type_backing {ck : check.Checker} {nm : Str} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (h : builtins.expected_type ck nm u = .ok out) : TermsBackingKept ck.en.t out.2.en.t := by
  unfold builtins.expected_type at h
  repeat' (first
    | ite_split h
    | unwind_step h validation_succ_backing queryNodeBacking validation_named_const_backing
        validation_local_backing queryBindBacking verifierAppsBacking queryAppBacking verifierConstBacking)
  all_goals first
    | query_backing_return h
    | (have := validation_named_const_backing h; chain_term_backing)

private theorem validation_check_signature_backing {ck : check.Checker} {nm : Str} {u ty : U32}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker}
    (h : builtins.check_signature ck nm u ty = .ok out) : TermsBackingKept ck.en.t out.2.en.t := by
  unfold builtins.check_signature at h
  unwind h using [validation_expected_type_backing]
  all_goals query_backing_return h

private theorem validate_level_backing {t : term.Terms} {u : level_ast.Univ} {out : U32 × term.Terms}
    (h : term.Terms.level t u = .ok out) : TermsBackingKept t out.2 :=
  (terms_level_backing (l := out.1) h).2

private theorem validate_checker_backing {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s : nbe.Store} {ps : alloc.vec.Vec U32} {ck : check.Checker}
    (h : check.Checker.new t ev ctx s ps = .ok ck) : TermsBackingKept t ck.en.t :=
  queryBackingOfEqual (checker_new_terms h)

private theorem validate_into_parts_backing {ck : check.Checker} {out : term.Terms × nbe.Store}
    (h : check.Checker.into_parts ck = .ok out) : TermsBackingKept ck.en.t out.1 :=
  queryBackingOfEqual (Layered.Session.into_parts_terms (s := out.2) h)

private theorem validate_take_backing {t : term.Terms} {out : term.Terms × term.Terms}
    (h : core.mem.take term.Terms.Insts.CoreDefaultDefault t = .ok out) : TermsBackingKept t out.1 :=
  queryBackingOfEqual (Layered.Session.mem_take_terms (z := out.2) h)

set_option maxHeartbeats 3000000 in
-- The validator branches on the declaration kind and reserved shape.
/-- Built-in signature validation preserves the leases and backing of the caller's term store. -/
theorem builtins_validate_backing {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {d : env.Decl} {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × term.Terms}
    (h : builtins.validate t ev ctx d = .ok out) : TermsBackingKept t out.2 := by
  unfold builtins.validate at h
  repeat' (first
    | ite_split h
    | unwind_step h validate_level_backing validation_check_signature_backing validate_checker_backing
        validate_into_parts_backing validate_take_backing)
  all_goals query_backing_return h

private theorem verifierStartTerms {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {budget : U64} {depth : U32} {en : nbe.Engine}
    (h : nbe.Engine.without_native t ev ctx budget depth = .ok en) : en.t = t := by
  unfold nbe.Engine.without_native at h
  peel h as ⟨st, _ignored⟩
  peel h as ⟨en1, newRun⟩
  peel h as ⟨limits, _ignored⟩
  cases Result.ok_injective h
  exact (Layered.Check.engine_new_fields newRun).1

private theorem queryHintLeases {t t' : term.Terms} (backing : TermsBackingKept t t')
    (unleased : t.scope.hints.heads.leases = 0#usize ∧ t.scope.hints.previous.leases = 0#usize) :
    t'.scope.hints.heads.leases = 0#usize ∧ t'.scope.hints.previous.leases = 0#usize := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, heads, previous, _, _, _, _, _, _⟩ := backing
  exact ⟨heads.trans unleased.1, previous.trans unleased.2⟩

private abbrev QueryNativeResult := Bool × term.Terms × NativeVerdicts
private abbrev QueryVerifyLoopResult := (term.Terms × NativeVerdicts) ⊕ QueryNativeResult

private def queryVerifyLoopTerms : QueryVerifyLoopResult → term.Terms
  | .inl out => out.1
  | .inr out => out.2.1

private def QueryAuthorizationBacking (f : term.Terms → NativeVerdicts → U32 → Result QueryNativeResult) : Prop :=
  ∀ t vs n out, f t vs n = .ok out →
    (t.scope.hints.heads.leases = 0#usize ∧ t.scope.hints.previous.leases = 0#usize) →
    TermsBackingKept t out.2.1

private def QueryVerifyLoopBacking (f : term.Terms → NativeVerdicts → U32 → native.Op →
    native.Closure → Slice native.Op → Usize → Result QueryVerifyLoopResult) : Prop :=
  ∀ t vs n op closure deps i out, f t vs n op closure deps i = .ok out →
    (t.scope.hints.heads.leases = 0#usize ∧ t.scope.hints.previous.leases = 0#usize) →
    TermsBackingKept t (queryVerifyLoopTerms out)

private theorem queryVerifierRunBacking {t out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {vs after : NativeVerdicts} {n : U32} {op : native.Op} {closure : native.Closure}
    {deps : Slice native.Op} {i : Usize} {answer : Bool}
    (hints : t.scope.hints.heads.leases = 0#usize ∧ t.scope.hints.previous.leases = 0#usize)
    (done_ : ¬ i < Slice.len deps)
    (call : native.verify_loop t ev ctx vs n op closure deps i = .ok (.inr (answer, out, after))) :
    TermsBackingKept t out := by
  obtain ⟨kn, nat, zero, succ, mark, hb, en, one, built, boolean, r, v, hknew, -, -, -, hcp, _,
    newRun, succRun, -, opRun, _, rewindRun, _⟩ := verify_loop_op_calls done_ call
  have keepStart := verifierStartTerms newRun
  have keepSucc := verifierSuccBacking succRun
  have keepOp := verifier_op_backing opRun
  have beforeRewind : TermsBackingKept t v.en.t :=
    (queryBackingOfEqual keepStart).trans (keepSucc.trans keepOp)
  have h := queryHintLeases beforeRewind hints
  exact beforeRewind.trans (terms_rewind_backing_kept h.1 h.2 rewindRun)

private theorem queryAuthorizedBacking (ev : env.Environment) (ctx : synthetic.Context) :
    QueryAuthorizationBacking (fun t vs n => native.authorized t ev ctx vs n) := by
  refine native.authorized.fixpoint_induct ev ctx QueryAuthorizationBacking QueryAuthorizationBacking
    QueryVerifyLoopBacking (by unfold QueryAuthorizationBacking; admissible_call_eq_ok)
    (by unfold QueryAuthorizationBacking; admissible_call_eq_ok)
    (by unfold QueryVerifyLoopBacking; admissible_call_eq_ok) ?_ ?_ ?_
  · intro verify ih t vs n out h hints
    dsimp only at h
    obtain ⟨o, -, h⟩ := bind_eq_ok h
    cases o with
    | none =>
      obtain ⟨⟨b, t1, vs1⟩, call, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, vs2⟩, -, h⟩ := bind_eq_ok h
      have keep := ih t vs n (b, t1, vs1) call hints
      cases Result.ok_injective h
      exact keep
    | some verdict =>
      cases Result.ok_injective h
      exact queryBackingRefl _
  · intro verifyLoop ih t vs n out h hints
    dsimp only at h
    unwind h
    all_goals steps_with (fun run => ih _ _ _ _ _ _ _ _ run hints)
    all_goals
      subst_vars
      subst_pairs
      cases Result.ok_injective h
      first
      | exact queryBackingRefl _
      | (simp only [queryVerifyLoopTerms] at *; assumption)
  · intro auth verifyLoop authIH loopIH t vs n op closure deps i out h hints
    dsimp only at h
    by_cases inRange : i < Slice.len deps
    · simp only [inRange, ↓reduceIte] at h
      iterate 2 peel h as ⟨discard, _ignored⟩
      peel h as ⟨res, _ignored⟩
      cases res with
      | none =>
        cases Result.ok_injective h
        exact queryBackingRefl _
      | some dep =>
        peel h as ⟨step, call⟩
        obtain ⟨b, t1, vs1⟩ := step
        have keep := authIH t vs dep _ call hints
        change (if b then verifyLoop t1 vs1 n op closure deps (i.wrapping_add 1#usize)
          else .ok (.inl (t1, vs1))) = .ok out at h
        by_cases yes : b = true
        · rw [ite_eq_left yes] at h
          exact keep.trans (loopIH _ _ _ _ _ _ _ _ h (queryHintLeases keep hints))
        · rw [ite_eq_right yes] at h
          cases Result.ok_injective h
          exact keep
    · simp only [inRange, ↓reduceIte] at h
      cases out with
      | inl out =>
        unwind h
        all_goals cases Result.ok_injective h <;> exact queryBackingRefl _
      | inr out =>
        obtain ⟨answer, t', after⟩ := out
        change TermsBackingKept t t'
        apply queryVerifierRunBacking hints inRange
        rw [native.verify_loop.eq_def]
        simpa only [inRange, ↓reduceIte] using h

private theorem queryLiveContextNames (a : verified_arena.Arena (alloc.sync.Arc Str)) :
    ContextNamesIn synthetic.Context.LIVE a := by
  simp [ContextNamesIn, synthetic.Context.LIVE, KnownNamesIn, nbe.Known.NONE, Array.repeat]

private theorem queryCheckerPhysical {ev : env.Environment} {rows : U32 → Option env.Decl}
    {t : term.Terms} {st : nbe.Store} {params : alloc.vec.Vec U32} {ck : check.Checker}
    (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names) (hrows : EnvRows ev rows)
    (he : EnvNamesIn rows (arenaLen ev.names)) (keys : NameKeysOK ev)
    (hs : StorePhysOK st t.scope ev.names) (ps : ∀ p ∈ params.val, p.val < arenaLen ev.names)
    (checker : QueryChecker ev params t st ck) :
    EnginePhysOK rows ck.en ∧ ck.en.t = t ∧ ck.en.env = ev := by
  obtain ⟨cloned, ck0, clone, new, rfl⟩ := checker
  have same : cloned.val = params.val := by
    unfold alloc.vec.CloneVec.clone at clone
    obtain ⟨slice, call, clone⟩ := bind_eq_ok clone
    cases Result.ok_injective clone
    have spec := Slice.clone_spec (s := params.slice) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
    rw [call, WP.spec_ok] at spec
    exact (congrArg Slice.val spec).symm
  unfold check.Checker.new check.Checker.with_safety at new
  peel new as ⟨st1, localRun⟩
  peel new as ⟨en, engineRun⟩
  cases Result.ok_injective new
  have store1 : StorePhysOK st1 t.scope ev.names := by
    unfold nbe.Store.new_local_context at localRun
    unwind localRun
    cases Result.ok_injective localRun
    exact ⟨⟨hs.termsIn.1, hs.termsIn.2⟩, ⟨hs.names.lvlNames, hs.names.valNames⟩⟩
  have hp := engine_new_phys_ok ht hn hrows he keys (queryLiveContextNames ev.names) store1
    (by simpa only [same] using ps) (fun fz impossible => by cases impossible) engineRun
  obtain ⟨hT, hE, _⟩ := Layered.Check.engine_new_fields engineRun
  exact ⟨⟨⟨hp.terms.terms, hp.terms.storeTerms, hp.terms.locals, hp.terms.frozen, hp.terms.failureExpr⟩,
    ⟨hp.names.tNames, hp.names.storeNames, hp.names.envRows, hp.names.envNames, hp.names.keys, hp.names.known,
      hp.names.ctxNames, hp.names.params, hp.names.failureNames⟩⟩, hT, hE⟩

private theorem queryParameterBounds {s : parse.Input} {params : List U32} {ps : List Model.Name}
    (keys : NameKeysOK s.env) (denotes : List.Forall₂ (DenotesName s) params ps) :
    ∀ p ∈ params, p.val < arenaLen s.env.names := by
  intro p mem
  obtain ⟨nm, _, den⟩ := HostBridge.forall₂_mem_right denotes.flip mem
  have cell : ∃ key, arenaCell s.env.name_keys p.val = some key := by
    cases den <;> exact ⟨_, ‹_›⟩
  obtain ⟨key, read⟩ := cell
  rw [keys.tables.2.2.1]
  exact keys.tables.2.1.some_lt read

private theorem queryOperandsBounds {t : term.Terms} {q : parse.query.Query} :
    (match q with
    | .Whnf e | .Infer e => e.val < termLen t.scope
    | .DefEq a b => a.val < termLen t.scope ∧ b.val < termLen t.scope) ↔
    ∀ e ∈ queryOperands q, e.val < termLen t.scope := by
  cases q <;> simp [queryOperands]

private theorem queryStorePhysGrow {rows : U32 → Option env.Decl} {ev : env.Environment}
    {t2 : term.Terms} {ck' : check.Checker} {hm : NativeVerdicts}
    (hp : EnginePhysOK rows ck'.en)
    (envEq : ck'.en.env = ev) (ht : TermsPhysOK t2)
    (pre : TermsPrefix ck'.en.t t2) :
    StorePhysOK { ck'.en.s with native := hm } t2.scope ev.names := by
  have bound := termLen_le_of_prefix hp.terms.terms.store.terms.store ht.store.terms.store pre
  rw [← envEq]
  exact ⟨hp.terms.storeTerms.mono bound, ⟨hp.names.storeNames.lvlNames, hp.names.storeNames.valNames⟩⟩

private theorem queryPrefixLen {t t' : term.Terms} (ht : TermsPhysOK t) (ht' : TermsPhysOK t')
    (pre : TermsPrefix t t') : termLen t.scope ≤ termLen t'.scope :=
  termLen_le_of_prefix ht.store.terms.store ht'.store.terms.store pre

private theorem queryAuthPhysical {ev : env.Environment} {rows : U32 → Option env.Decl} {kn : nbe.Known}
    {t t₂ : term.Terms} {vs vs' : NativeVerdicts} {op : U32} {b : Bool}
    (ht : TermsPhysOK t) (names : TermNamesIn t ev.names)
    (envOK : EnvOK t ev synthetic.Context.LIVE rows)
    (hkn : nbe.Known.new ev synthetic.Context.LIVE = .ok kn)
    (hkr : KnownResolutions ev synthetic.Context.LIVE kn)
    (run : native.authorized t ev synthetic.Context.LIVE vs op = .ok (b, t₂, vs')) :
    TermsPhysOK t₂ ∧ TermNamesIn t₂ ev.names ∧ TermsPrefix t t₂ := by
  obtain ⟨ht2, hn2, eq, levels⟩ := native_authorized_phys_frame ht names envOK hkn hkr run
  exact ⟨ht2, hn2, TermsPrefix.of_arenasEq (TermsPrefix.refl _) eq levels⟩

private theorem queryArenaGrowth {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α}
    (hwa : ArenaWF a) (hwb : ArenaWF b) (hp : arenaVals a <+: arenaVals b) :
    ArenaExtends a b := by
  intro k v hv
  rw [arenaCell_eq_vals hwa] at hv
  rw [arenaCell_eq_vals hwb]
  have hlt : k < (arenaVals a).length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hv; cases hv
  obtain ⟨t, ht⟩ := hp
  rw [← ht, List.getElem?_append_left hlt]; exact hv

private theorem queryPrefixGrowth {t t' : term.Terms} (ht : TermsPhysOK t) (ht' : TermsPhysOK t')
    (pre : TermsPrefix t t') : TermArenasExtend t.scope t'.scope ∧ ArenaExtends t.u.levels t'.u.levels := by
  let a := ht.store.terms.store
  let b := ht'.store.terms.store
  exact ⟨⟨queryArenaGrowth a.packed b.packed pre.packed, queryArenaGrowth a.extra b.extra pre.extra,
    queryArenaGrowth a.level_args b.level_args pre.level_args, queryArenaGrowth a.wide_masks b.wide_masks pre.wide_masks,
    queryArenaGrowth a.nats b.nats pre.nats, queryArenaGrowth a.strs b.strs pre.strs⟩,
    queryArenaGrowth ht.levels.mem ht'.levels.mem pre.levels⟩

private theorem queryPassesPhysical {rows : U32 → Option env.Decl} {ev : env.Environment} {kn : nbe.Known}
    {params : alloc.vec.Vec U32} {q : parse.query.Query} {n : Usize}
    {t : term.Terms} {st : nbe.Store} {out : term.Terms × nbe.Store}
    (hkr : KnownResolutions ev synthetic.Context.LIVE kn)
    (hkn : nbe.Known.new ev synthetic.Context.LIVE = .ok kn)
    (keys : NameKeysOK ev) (table : EnvRows ev rows)
    (envNames : EnvNamesIn rows (arenaLen ev.names)) (ps : ∀ p ∈ params.val, p.val < arenaLen ev.names)
    (passes : QueryPasses ev params q n t st out) :
    QueryState rows ev kn t st → TermsPhysOK t → TermNamesIn t ev.names →
    StorePhysOK st t.scope ev.names →
    (t.scope.hints.heads.leases = 0#usize ∧ t.scope.hints.previous.leases = 0#usize) →
    (∀ e ∈ queryOperands q, e.val < termLen t.scope) →
    QueryState rows ev kn out.1 out.2 ∧ TermsPhysOK out.1 ∧ TermNamesIn out.1 ev.names ∧ StorePhysOK out.2 out.1.scope ev.names ∧
      TermsPrefix t out.1 ∧ TermsBackingKept t out.1 := by
  induction passes with
  | done =>
    intro state ht names store _ _
    exact ⟨state, ht, names, store, .refl _, queryBackingRefl _⟩
  | @retry t st ck r ck' op b t2 vs out pass authorize rest ih =>
    intro state ht names hs hints operands
    obtain ⟨hp, htEq, heEq⟩ := queryCheckerPhysical ht names table envNames keys hs ps pass.1
    have answerBounds := (queryOperandsBounds (t := ck.en.t) (q := q)).mpr (by simpa only [htEq] using operands)
    obtain ⟨hp', pre₁, _⟩ := query_answer_phys_frame hp answerBounds pass.2.1
    obtain ⟨keepEnv, keepTerms⟩ := queryAnswerKeeps pass.2.1
    have ev' := keepEnv.trans heEq
    have pre : TermsPrefix t ck'.en.t := htEq ▸ pre₁
    obtain ⟨grow, lvls⟩ := queryPrefixGrowth ht hp'.terms.terms pre
    have envOK := state.env.grow grow ht.levels.mem hp'.terms.terms.levels.mem lvls
    obtain ⟨ht₂, hn₂, pre₂⟩ := queryAuthPhysical hp'.terms.terms (ev' ▸ hp'.names.tNames) envOK hkn hkr authorize
    have hs₂ := queryStorePhysGrow (hm := vs) hp' ev' ht₂ pre₂
    have state₂ := (query_retry_step nativeAuthorizedFrame (verifierFrame_of_base arcGetMutLaw.base)
      authorizedNatReserved hkn hkr state operands pass authorize).1
    have keep₁ : TermsBackingKept t ck'.en.t := htEq ▸ keepTerms
    have answerHints := queryHintLeases keep₁ hints
    have keep₂ := queryAuthorizedBacking ev synthetic.Context.LIVE _ _ _ _ authorize answerHints
    have keep₁₂ := keep₁.trans keep₂
    have pre₁₂ := pre.trans pre₂
    have hlen := queryPrefixLen ht ht₂ pre₁₂
    obtain ⟨state₃, ht₂₃, hn₂₃, hs₂₃, pre₂₃, keep₂₃⟩ :=
      ih state₂ ht₂ hn₂ hs₂ (queryHintLeases keep₁₂ hints) fun e mem => Nat.lt_of_lt_of_le (operands e mem) hlen
    exact ⟨state₃, ht₂₃, hn₂₃, hs₂₃, pre₁₂.trans pre₂₃, keep₁₂.trans keep₂₃⟩

end QueryBacking

/-- `parse.query.Input.query_loop0_loop0` preserves full `Rep` (never poisoning, even on `Err`, via
`EngineFrame` + `native_authorized_phys_frame` + `rep_phys_after_refused_query`), grows `s.t`
monotonically (`TermsPrefix`), leaves `s.env` unchanged, and on `.Ok ans` establishes
`Model.Answers k.entries`. Proof route: the authorization rounds by `Check.query_last_pass_state`
(`Check/QueryRetry`), the answer by the three `query_answer_*_sound`. -/
theorem query_loop_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {q : parse.query.Query} {n : Usize} {st : nbe.Store}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    {ps : List Model.Name}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hquiesc : s.jobs.val = [])
    (hps : List.Forall₂ (DenotesName s) params.val ps) (hnd : ps.Nodup)
    (hst : StorePhysOK st s.t.scope s.env.names)
    (hhold : HolderOK s.t s.env st.verdict_known st.native)
    {kn : nbe.Known} (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hkr : KnownResolutions s.env synthetic.Context.LIVE kn)
    (hstate : QueryState g.rows s.env kn s.t st)
    (hq : match q with
      | .Whnf e | .Infer e => e.val < termLen s.t.scope
      | .DefEq a b => a.val < termLen s.t.scope ∧ b.val < termLen s.t.scope)
    (hnoFree : match q with
      | .Whnf e | .Infer e => scope_backend.Storage.has_free_at s.t.scope e = .ok false
      | .DefEq a b =>
          scope_backend.Storage.has_free_at s.t.scope a = .ok false ∧
          scope_backend.Storage.has_free_at s.t.scope b = .ok false)
    (hlit : match q with
      | .Whnf e | .Infer e =>
          HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) e → s.string_package = true
      | .DefEq a b =>
          (HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) a ∨
           HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) b) → s.string_package = true)
    (hcall : parse.query.Input.query_loop0_loop0 s params q n st = .ok (r, s')) :
    Rep s' k g ctr ∧ ArenasExtend s s' ∧ s'.env = s.env ∧
    (∀ res, r = .Ok (.Term res) → res.val < termLen s'.t.scope) ∧
    (∀ ans, r = .Ok ans → ∀ (mq : Model.Query) (mans : Model.QueryAnswer),
      (match q, mq with
        | .Whnf e, .whnf ps' tm m => ps' = ps ∧ DenotesTerm s e tm ∧ m = n.val
        | .Infer e, .infer ps' tm m => ps' = ps ∧ DenotesTerm s e tm ∧ m = n.val
        | .DefEq a b, .defEq ps' ta tb m =>
            ps' = ps ∧ DenotesTerm s a ta ∧ DenotesTerm s b tb ∧ m = n.val
        | _, _ => False) →
      (match ans, mans with
        | .Term e, .term tm => DenotesTerm s' e tm
        | .DefEq b, .flag b' => b = b'
        | _, _ => False) →
      Model.Answers k.entries mq mans) := by
  obtain ⟨notFailed, modelOK, phys, rows, marks, caches, jobs⟩ := hrep
  obtain ⟨t, store, ck, ck', passes, pass, rfl⟩ := query_loop_passes params q n s st r s' hcall
  have operands := (queryOperandsBounds (t := s.t) (q := q)).mp hq
  have paramBounds := queryParameterBounds phys.core.keys hps
  have hintLeases : s.t.scope.hints.heads.leases = 0#usize ∧ s.t.scope.hints.previous.leases = 0#usize := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hh, hp, _, _, _⟩ := phys.core.unleased
    exact ⟨hh, hp⟩
  obtain ⟨state, ht, names, storePhys, pre, backing⟩ :=
    queryPassesPhysical hkr hkn phys.core.keys phys.core.envRows phys.core.envNames paramBounds
      passes hstate phys.core.terms phys.core.termNames hst hintLeases operands
  obtain ⟨chkPhys, chkTerms, chkEnv⟩ :=
    queryCheckerPhysical ht names phys.core.envRows phys.core.envNames phys.core.keys storePhys paramBounds pass.1
  have bounds : ∀ e ∈ queryOperands q, e.val < termLen ck.en.t.scope := by
    intro e mem
    rw [chkTerms]
    exact Nat.lt_of_lt_of_le (operands e mem) (queryPrefixLen phys.core.terms ht pre)
  obtain ⟨outPhys, outPre, outBound⟩ := query_answer_phys_frame chkPhys (queryOperandsBounds.mpr bounds) pass.2.1
  obtain ⟨outEnv, outBacking⟩ := queryAnswerKeeps pass.2.1
  have envEq := outEnv.trans chkEnv
  have finalBacking : TermsBackingKept s.t ck'.en.t := backing.trans (chkTerms ▸ outBacking)
  have finalPre : TermsPrefix s.t ck'.en.t := pre.trans (chkTerms ▸ outPre)
  have envBacking : EnvBackingKept s.env s.env := by simp [EnvBackingKept]
  have unpacked : InputUnpacked { s with t := ck'.en.t } := InputUnpacked.of_backing phys.core.unpacked envBacking finalBacking
  have unleased : Unleased { s with t := ck'.en.t } := Unleased.of_backing phys.core.unleased envBacking finalBacking
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hint, base, _, _, _, _⟩ := finalBacking
  obtain ⟨outPhys', marks', caches', jobs'⟩ := rep_phys_after_refused_query phys marks caches jobs outPhys.terms.terms
    (envEq ▸ outPhys.names.tNames) finalPre unpacked
    ⟨hint.trans phys.core.freshBase.1, base.trans phys.core.freshBase.2⟩ unleased
  have extension := arenasExtend_of_prefix_wf phys.core outPhys'.core finalPre ⟨List.prefix_refl _, List.prefix_refl _⟩
  have original : Rep s k g ctr := ⟨notFailed, modelOK, phys, rows, marks, caches, jobs⟩
  have output : Rep { s with t := ck'.en.t } k g ctr :=
    ⟨notFailed, modelOK, outPhys', rows.of_arenasExtend extension rows.envRows, marks', caches', jobs'⟩
  refine ⟨output, extension, rfl, outBound, ?_⟩
  intro ans eq mq mans hQuery hAns
  subst r
  have grow := queryPrefixGrowth phys.core.terms ht pre
  cases q <;> cases mq <;> cases ans <;> cases mans <;> try contradiction
  all_goals
    obtain ⟨eq, operands⟩ := hQuery
    cases eq
    exact query_answer_sound original hinv hquiesc hps hnd hkn state grow operands hnoFree hlit pass hAns

/-! ### Read-only inspections (`get_decl`, `name_key`, `get_level`, `get_node`) -/

/-- `get_decl` on an unpoisoned input (`Rep`) returns an installed row whose handle `n` denotes
`nm` and which denotes an entry in `allRows k.entries` matching `nm`. -/
theorem get_decl_rep_sim {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {n : U32} {raw : env.Decl}
    (hrep : Rep s k g ctr)
    (hcall : parse.Input.get_decl s n = .ok (.Ok raw)) :
    ∃ nm, DenotesName s n nm ∧
      ∃ row ∈ Model.allRows k.entries, DenotesRow s raw row ∧ row.name = nm := by
  obtain ⟨_, _, _, rows, _⟩ := hrep
  have hit := (env_get_rows rows.envRows n raw).mp hcall
  obtain ⟨row, mem, den⟩ := rows.sound n raw hit
  exact ⟨row.name, rows.envRows.names n raw hit ▸ den.name, row, mem, den, rfl⟩

/-- `get_decl` on a failed input (`RepFailed`, co-signed Flag 2a-4): returns an installed row whose
handle `n` denotes `nm`, denoting some `row : Model.Row` with `row.name = nm` that agrees with
every accepted row `r ∈ allRows k.entries` sharing `nm`. -/
theorem get_decl_failed_sim {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {n : U32} {raw : env.Decl}
    (hfail : RepFailed s k g ctr)
    (hcall : parse.Input.get_decl s n = .ok (.Ok raw)) :
    ∃ nm row, DenotesName s n nm ∧ DenotesRow s raw row ∧ row.name = nm ∧
      ∀ r ∈ Model.allRows k.entries, r.name = nm → DenotesRow s raw r := by
  obtain ⟨_, _, phys, rows, _⟩ := hfail
  have hit := (env_get_rows phys.envRows n raw).mp hcall
  obtain ⟨row, den⟩ := denotesRow_total_of_wf phys hit
  have dn : DenotesName s n row.name := phys.envRows.names n raw hit ▸ den.name
  refine ⟨row.name, row, dn, den, rfl, ?_⟩
  intro r mem ename
  obtain ⟨handle, other, hother, dr⟩ := rows r mem
  have dh : DenotesName s handle row.name := by
    rw [← ename, ← phys.envRows.names handle other hother]
    exact dr.name
  rw [DenotesName.inj phys.keys dh dn, hit] at hother
  rw [Option.some.inj hother]
  exact dr

/-- `name_key` returns the exact cell in `s.env.name_keys` at `n` (forcing `n` in-range). -/
theorem name_key_phys_sim {s : parse.Input} {rows : U32 → Option env.Decl}
    {n : U32} {nk : env.NameKey}
    (hp : RepPhysFailed s rows)
    (hcall : parse.Input.name_key s n = .ok nk) :
    arenaCell s.env.name_keys n.val = some nk ∧ n.val < arenaLen s.env.name_keys := by
  unfold parse.Input.name_key env.Environment.name_key at hcall
  simp only [lift, bind_ok] at hcall
  have hcell := arenaCell_of_index (α := env.NameKey) hcall
  rw [Layered.Terms.cast_usize_val] at hcell
  exact ⟨hcell, hp.keys.tables.2.1.some_lt hcell⟩

/-- `get_level` returns the exact cell in `s.t.u.levels` at `l`. -/
theorem get_level_phys_sim {s : parse.Input} {rows : U32 → Option env.Decl}
    {l : U32} {u : level_ast.Univ}
    (hp : RepPhysFailed s rows)
    (hcall : parse.Input.get_level s l = .ok u) :
    arenaCell s.t.u.levels l.val = some u ∧ UnivNamesIn (arenaLen s.env.names) u := by
  unfold parse.Input.get_level at hcall
  simp only [lift, bind_ok] at hcall
  have hcell := arenaCell_of_index (α := level_ast.Univ) hcall
  rw [Layered.Terms.cast_usize_val] at hcell
  exact ⟨hcell, hp.termNames.levels _ _ hcell⟩

private theorem getElem?_of_index_usize {α : Type} {n : Usize} {a : Array α n} {i : Usize} {x : α}
    (h : a.index_usize i = Result.ok x) : a.val[i.val]? = some x := by
  unfold Array.index_usize at h
  split at h
  · exact (vis_not_ok h).elim
  · rename_i y hy
    cases Result.ok_injective h
    simpa using hy

private theorem query_unpack_cell {sc : scope_backend.Storage} {e : U32}
    {n : expr_ast.Node} {L : verified_arena.Arena level_ast.Univ} (hw : TermStoreOK L sc) (h : scope_backend.Storage.unpack sc e = Result.ok n) : termCell sc e.val = some n := by
  unfold scope_backend.Storage.unpack at h
  simp only [lift, bind_ok] at h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  have hcell : arenaCell sc.packed e.val = some p := by
    have := arenaCell_of_index (α := scope_backend.PackedNode) hp
    rwa [Layered.Terms.cast_usize_val] at this
  obtain ⟨raw, hraw⟩ := hw.decodes e (hw.store.packed.some_lt hcell)
  obtain ⟨nd, hnd⟩ := rawTermDenotes_cell hraw
  rw [termCell_eq, hcell, Option.bind_some] at hnd ⊢
  unfold packedTerm at hnd ⊢
  unfold scope_backend.Storage.unpack_packed scope_backend.PackedNode.decode_view at h
  cases hk : p.kind <;> simp only [hk, bind_ok] at h hnd ⊢
  case Bound | Free | «Sort» | App | Lam | Pi => cases Result.ok_injective h; rfl
  case Const =>
    obtain ⟨us, hus, h⟩ := bind_eq_ok h
    obtain ⟨levels, hl, _⟩ := Option.bind_eq_some_iff.mp hnd
    have hl' := const_universe_args_spec hw.store.level_args hw.store.levelArgsBound hl hus
    rw [hl, ← hl']
    simp only [smallvec.SmallVec.into_vec, bind_ok] at h
    unfold expr_ast.universe_args.UniverseArgs.new at h
    simp only [alloc.vec.Vec.is_empty, bind_ok, lift] at h
    unfold universeArgsOfList
    by_cases he : us.data.val = []
    · simp only [he, List.isEmpty_nil, ↓reduceIte, bind_ok] at h ⊢
      cases Result.ok_injective h
      simp
    · have hne : us.data.val.isEmpty = false := by simpa using he
      simp only [hne, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
      cases Result.ok_injective h
      simp only [Option.bind_eq_bind, Option.bind_some, he, ↓reduceIte, dite_eq_left (alloc.vec.Vec.property us.data)]
      congr
      exact Slice.ext _ _ (by rw [Slice.from_val]; rfl)
  case Let | Proj =>
    obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
    obtain ⟨a, ha, hnv⟩ := bind_eq_ok hnv
    obtain ⟨v, hv, hnv⟩ := bind_eq_ok hnv
    obtain ⟨b, hb, hnv⟩ := bind_eq_ok hnv
    cases Result.ok_injective hnv
    dsimp only at h
    cases Result.ok_injective h
    unfold scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once at ha
    simp only [lift, bind_ok] at ha
    have hx := arenaCell_of_index (a := sc.extra) ha
    rw [Layered.Terms.cast_usize_val] at hx
    have h0 := getElem?_of_index_usize hv
    have h1 := getElem?_of_index_usize hb
    have hz0 : (0#usize).val = 0 := rfl
    have hz1 : (1#usize).val = 1 := rfl
    rw [hz0] at h0
    rw [hz1] at h1
    simp only [hx, Option.bind_eq_bind, Option.bind_some, h0, h1]
  case Nat =>
    simp only [lift, bind_ok] at h
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    simp only [alloc.sync.Arc.clone] at h
    cases Result.ok_injective h
    have hx := arenaCell_of_index (a := sc.nats) ha
    rw [Layered.Terms.cast_usize_val] at hx
    simp [hx]
  case Str =>
    simp only [lift, bind_ok] at h
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    simp only [alloc.sync.Arc.clone] at h
    cases Result.ok_injective h
    have hx := arenaCell_of_index (a := sc.strs) ha
    rw [Layered.Terms.cast_usize_val] at hx
    simp [hx]

/-- `get_node` returns the node `s.t.scope` decodes at `e`. -/
theorem get_node_phys_sim {s : parse.Input} {rows : U32 → Option env.Decl}
    {e : U32} {nd : expr_ast.Node}
    (hp : RepPhysFailed s rows)
    (hcall : parse.Input.get_node s e = .ok nd) :
    termCell s.t.scope e.val = some nd ∧ NodeNamesIn (arenaLen s.env.names) nd := by
  simp only [parse.Input.get_node, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at hcall
  have hc := query_unpack_cell hp.terms.store.terms hcall
  exact ⟨hc, hp.termNames.nodes _ _ hc⟩

end Layered.Stateful
