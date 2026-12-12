import Layered.Stateful.Inductive

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.Host Leap.Host.Transfer
open Layered.Check Layered.Sim
open Leap.EndStatement Leap.Refinement.Terms

namespace Layered.Stateful

/-- S0 uses the resolved logical spellings at entry, before any block row is staged. -/
private def blockEntrySpellings (k : Model.K) : List Model.Name :=
  Model.spelledNames.filter fun n => (Model.logical k.entries).any (·.name == n)

/-- A path in the pre-block rows, checked or pending. Each row, including both endpoints,
has both flags clear. Unfolding a definition uses `Kind.refs (.definition v _) = v.mentions`. -/
private inductive BlockConePath (before : List Model.Entry) (seeds : List Model.Name) :
    Model.Row → Prop where
  | seed {r : Model.Row} :
      r ∈ Model.allRows before → r.unsafeFlag = false → r.partialFlag = false →
      r.name ∈ seeds → BlockConePath before seeds r
  | step {r next : Model.Row} :
      BlockConePath before seeds r →
      next.name ∈ r.refs ∨ next.name ∈ Model.indBlockSiblings before r.name →
      next ∈ Model.allRows before → next.unsafeFlag = false → next.partialFlag = false →
      BlockConePath before seeds next

/-- Each row of the pre-block cone has a path from the submitted mentions or S0 spellings.
`coneStep` expands rows in `logical before`, whose flag filter supplies both facts for each step. -/
private def ConeMemberHasBlockPath : Prop :=
  ∀ (sp : List Model.Name) (before : List Model.Entry) (d : Model.Decl)
    (r : Model.Row), r ∈ Model.cone sp before d List.nil →
      BlockConePath before (d.mentions ++ sp) r

/-- Correspondence for the fresh public rows of this result. The public raw list consists of
the final formers, constructors and generated or restored recursors, in stage order.
The metadata installation and final validation transport its row denotation to `s'`. -/
private def InstalledBlockRows (s' : parse.Input) (k : Model.K)
    (rs : List Model.Row) (g g' : RepGhost) : Prop :=
  ∃ publicRows : List env.Decl,
    List.Forall₂ (DenotesRow s') publicRows rs ∧
    (publicRows.map (·.«name»)).Nodup ∧
    (∀ raw ∈ publicRows, g.rows raw.«name» = none) ∧
    (∀ r ∈ rs, Model.FreshName k.entries r.name) ∧
    EnvRows s'.env g'.rows ∧
    g'.rows = rowsAfter g.rows publicRows

/-- The safe check-mode walk covers every explicit constant and projection owner in the
installed types (including the recursor motives and minors) and stored rule RHSs. Former domains
are checked in `type_former_telescope`; reopened domains are checked by `checked_local`.
`check_ctor` and `minor_premise` check fields and assembled minor premises.
`recursor_rules_preserve_types` checks the final type, and `RecursorApp.check_rule` checks
an application of each stored RHS. Checking the application must cover the stored function
subterm. The nested route also checks the restored syntax in `restored_types`.
`Engine::infer(true, ...)` and `checked_type` reach `check_constant` and
`projection_type(..., true)`, which test both flags. A constant-inference hit is checked only when its stamp matches
`self.scope`; a mismatch reruns the test (nbe.rs:5338–5358). Engine construction interns
`(params, unsafe_, partial)` as the scope stamp (1894–1910). `StoreInv.constInfer` carries
`ConstInferOK`, including `info.unsafe_ = false → d.Safe`; `ScopeStoreOK.lastScopeValid`
ties the last stamp to its parameters and flags. Compound and value inference use
`InferEvidence` and `ScopedEvidence`, with `ANY_SCOPE` selected only for closed monomorphic
safe source inference. -/
private def BlockInstalledSyntaxSafeRefs : Prop :=
  ∀ {reply : env.Environment → DeclMapReply} {s s' : parse.Input}
    {k : Model.K} {g g' : RepGhost} {ctr : Nat}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : Model.BlockDecl} {rs : List Model.Row}
    {rows : U32 → Option env.Decl} {taken checked : parse.Input} {checks checks' : nbe.Store},
    Rep s k g ctr →
    Model.Inv k →
    BlockInputsWF s inds.val ctors.val →
    BlockHeaderWF s header →
    (∀ c ∈ ctors.val, c.d.identity = none) →
    CtorsFamilyMajor inds.val ctors.val →
    DenotesBlockInputs s inds.val ctors.val header b →
    (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
    PackageStoreSplit s k g ctr rows s taken checks →
    (∀ ev, ArcReplyOK ev.decls (reply ev)) →
    checkBlockWithStoreReply reply taken checks inds ctors header .Generated = .ok (.Ok (), checked, checks') →
    parse.Input.return_package_verdicts checked checks' = .ok s' →
    InstalledBlockRows s' k rs g g' →
    ∀ r ∈ rs, ∀ e ∈ r.type :: (match r.kind with
      | .recursor _ _ _ _ rules _ _ => rules.map (·.rhs)
      | _ => List.nil),
      ∀ n ∈ e.mentions, ∃ h raw, g'.rows h = some raw ∧ DenotesName s' h n ∧
        raw.unsafe_ = false ∧ raw.«partial» = false

/-- The public footprint at the accepted call. Unfolding `RefsInCone` quantifies over each
`r ∈ rs` and name in `r.refs`, with alternatives `rs.map (·.name)`, submitted mentions,
S0 spellings, and a row in `cone sp k.entries d []`. Carry provenance through generation
and restoration, using contributing row reads in addition to the physical reachability
from the recursor dependency walk. Use `BlockConePath` to express the logical path.

The edge cases for generation are:
* β, ζ, universe instantiation, binder abstraction and read-back preserve names in the term
  and substituted inputs. The checker does not directly quote an inferred type into an
  installed row. The former, motive and minor constructions take the opened source domains
  and their WHNF expressions; sorting and conversion return levels or verdicts.
* δ takes the safe definition's value edge. An unfolded-value cache hit precedes the
  fresh flag test in `Engine::definition`; `CacheOK.unfolded` carries the safe defining
  row and evaluation of that body's value.
* ι takes `Row.kind.refs` from the recursor to its rule RHS's mentions, including other
  recursor heads and the rule constructor. `RulesOK` retains evaluation of the keyed RHS.
  The selection in the current recursor supplies rule membership independently of that
  evaluation. K and structure η reach their constructor and projection owner via the
  recursor-to-former and former-to-constructor edges. Their constructed major may copy
  parameters from the reduced type of the original major. If those parameters survive
  through a rule, trace them through the type computation: a local has its staged type,
  and a predecessor constant contributing a signature must lie on the logical path, with
  `Row.type` supplying the signature edge. The evaluator's ι dispatch and rule lookup do
  not test both flags, so establish provenance for the contributing predecessor rows
  independently of the flag check on surviving syntax.
* A projection selects an existing constructor argument or retains its owner and subject.
  Projection typing can read the owner's constructor types through the former-to-constructor
  and constructor type edges.
* Literal expansion and native arithmetic use the resolved spelling slots. A quotient step
  applies the existing eliminator function to the representative from the major premise and
  to the trailing arguments. Its quotient rows reference the package family and equality;
  matching the constructor introduces no name in the returned term.

A checked name in the final syntax does not certify the rows traversed to reach it. Transport
the path across staging and restoration, excluding private heads from the public result. -/
private def BlockInstalledRefsInCone : Prop :=
  ∀ {reply : env.Environment → DeclMapReply} {s s' : parse.Input}
    {k : Model.K} {g g' : RepGhost} {ctr : Nat}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : Model.BlockDecl} {rs : List Model.Row}
    {rows : U32 → Option env.Decl} {taken checked : parse.Input} {checks checks' : nbe.Store},
    Rep s k g ctr →
    Model.Inv k →
    BlockInputsWF s inds.val ctors.val →
    BlockHeaderWF s header →
    (∀ c ∈ ctors.val, c.d.identity = none) →
    CtorsFamilyMajor inds.val ctors.val →
    DenotesBlockInputs s inds.val ctors.val header b →
    (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
    PackageStoreSplit s k g ctr rows s taken checks →
    (∀ ev, ArcReplyOK ev.decls (reply ev)) →
    checkBlockWithStoreReply reply taken checks inds ctors header .Generated = .ok (.Ok (), checked, checks') →
    parse.Input.return_package_verdicts checked checks' = .ok s' →
    InstalledBlockRows s' k rs g g' →
    let d := Model.Decl.inductive b.params b.types
    let sp := blockEntrySpellings k
    Model.RefsInCone sp k.entries d rs

end Layered.Stateful

namespace Layered.Stateful

private theorem logicalRowFacts {before : List Model.Entry} {r : Model.Row}
    (member : r ∈ Model.logical before) :
    r ∈ Model.allRows before ∧ r.unsafeFlag = false ∧ r.partialFlag = false := by
  simpa [Model.logical, Model.allRows, List.mem_filter, Bool.and_eq_true] using member

theorem cone_member_has_block_path : ConeMemberHasBlockPath := by
  intro sp before d r member
  let seeds := d.mentions ++ sp
  have iterPaths (remaining : Nat) (cur : List Model.Name)
      (paths : ∀ row ∈ Model.logical before, row.name ∈ cur →
        BlockConePath before seeds row) :
      ∀ row ∈ Model.logical before,
        row.name ∈ Model.coneIter before (Model.logical before) remaining cur →
        BlockConePath before seeds row := by
    induction remaining generalizing cur with
    | zero => exact paths
    | succ remaining ih =>
      apply ih (Model.coneStep before (Model.logical before) cur)
      intro row inLogical reachable
      rw [Model.coneStep, List.mem_append] at reachable
      rcases reachable with present | expanded
      · exact paths row inLogical present
      · obtain ⟨parent, parentLogical, edge⟩ := List.mem_flatMap.mp expanded
        split at edge
        · rename_i present
          obtain ⟨installed, safe, total⟩ := logicalRowFacts inLogical
          exact .step (paths parent parentLogical (by simpa using present))
            (List.mem_append.mp edge) installed safe total
        · simp at edge
  have filtered : r ∈ (Model.logical before).filter (fun row =>
      (Model.coneIter before (Model.logical before) (Model.logical before).length seeds).contains row.name) := by
    simpa [Model.cone, seeds] using member
  obtain ⟨inLogical, reached⟩ := List.mem_filter.mp filtered
  exact iterPaths _ seeds (fun row rowLogical present => by
    obtain ⟨installed, safe, total⟩ := logicalRowFacts rowLogical
    exact .seed installed safe total present) r inLogical (by simpa using reached)

/-! ### Rows, names and mentions at the installed block -/

theorem EnvRows.unique {ev : env.Environment} {r₁ r₂ : U32 → Option env.Decl}
    (h₁ : EnvRows ev r₁) (h₂ : EnvRows ev r₂) : r₁ = r₂ :=
  funext fun n => Result.ok_injective ((h₁.map n).symm.trans (h₂.map n))

theorem rowsAfter_some {rows : U32 → Option env.Decl} :
    ∀ (L : List env.Decl) {n : U32} {d : env.Decl}, rowsAfter rows L n = some d →
      rows n = some d ∨ (d ∈ L ∧ d.«name» = n) := by
  intro L
  induction L generalizing rows with
  | nil => intro n d h; exact .inl h
  | cons x L ih =>
    intro n d h
    rcases ih (rows := Function.update rows x.«name» (some x)) h with h | ⟨hm, hn⟩
    · by_cases hx : n = x.«name»
      · subst hx
        have same : x = d := by simpa using h
        subst same
        exact .inr ⟨List.mem_cons_self, rfl⟩
      · rw [Function.update_of_ne hx] at h
        exact .inl h
    · exact .inr ⟨List.mem_cons_of_mem _ hm, hn⟩

theorem rowsAfter_not_mem {rows : U32 → Option env.Decl} :
    ∀ (L : List env.Decl) {n : U32}, n ∉ L.map (·.«name») → rowsAfter rows L n = rows n := by
  intro L
  induction L generalizing rows with
  | nil => intro n _; rfl
  | cons x L ih =>
    intro n hn
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    exact (ih (rows := Function.update rows x.«name» (some x)) hn.2).trans
      (Function.update_of_ne hn.1 _ _)

theorem rowsAfter_of_mem {rows : U32 → Option env.Decl} :
    ∀ (L : List env.Decl), (L.map (·.«name»)).Nodup → ∀ d ∈ L, rowsAfter rows L d.«name» = some d := by
  intro L
  induction L generalizing rows with
  | nil => intro _ d hd; cases hd
  | cons x L ih =>
    intro hnd d hd
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact (rowsAfter_not_mem (rows := Function.update rows d.«name» (some d)) L hnd.1).trans (by simp)
    · exact ih (rows := Function.update rows x.«name» (some x)) hnd.2 d hd

/-- Each name a denoted model term mentions is denoted by a name handle mentioned below the handle. -/
theorem denotesTerm_mentions_handle {s : parse.Input} {e : U32} {tm : Model.Term} (hden : DenotesTerm s e tm) :
    ∀ nm ∈ tm.mentions, ∃ h, MentionsName s.t e h ∧ DenotesName s h nm := by
  induction hden with
  | bound _ | free _ | sort _ _ | natLit _ | strLit _ =>
    intro nm hm; simp [Model.Term.mentions] at hm
  | const cell named _ =>
    intro nm hm
    simp only [Model.Term.mentions, List.mem_singleton] at hm
    subst hm
    exact ⟨_, .const cell, named⟩
  | app cell _ _ ihf iha =>
    intro nm hm
    simp only [Model.Term.mentions, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨h, m, d⟩ := ihf nm hm; exact ⟨h, .appL cell m, d⟩
    · obtain ⟨h, m, d⟩ := iha nm hm; exact ⟨h, .appR cell m, d⟩
  | lam cell _ _ iht ihb =>
    intro nm hm
    simp only [Model.Term.mentions, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨h, m, d⟩ := iht nm hm; exact ⟨h, .lamT cell m, d⟩
    · obtain ⟨h, m, d⟩ := ihb nm hm; exact ⟨h, .lamB cell m, d⟩
  | pi cell _ _ iht ihb =>
    intro nm hm
    simp only [Model.Term.mentions, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨h, m, d⟩ := iht nm hm; exact ⟨h, .piT cell m, d⟩
    · obtain ⟨h, m, d⟩ := ihb nm hm; exact ⟨h, .piB cell m, d⟩
  | letE cell _ _ _ iht ihv ihb =>
    intro nm hm
    simp only [Model.Term.mentions, List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · obtain ⟨h, m, d⟩ := iht nm hm; exact ⟨h, .letT cell m, d⟩
    · obtain ⟨h, m, d⟩ := ihv nm hm; exact ⟨h, .letV cell m, d⟩
    · obtain ⟨h, m, d⟩ := ihb nm hm; exact ⟨h, .letB cell m, d⟩
  | proj cell named _ iha =>
    intro nm hm
    simp only [Model.Term.mentions, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact ⟨_, .projOwner cell, named⟩
    · obtain ⟨h, m, d⟩ := iha nm hm; exact ⟨h, .projArg cell m, d⟩

/-- A name mentioned below a handle in a grown term store is mentioned there in the store the handle
already decodes in. -/
theorem mentionsName_shrink {t t' : term.Terms}
    (hx : ∀ i x, termCell t.scope i = some x → termCell t'.scope i = some x) {e m : U32}
    (hm : MentionsName t' e m) : ∀ {raw : RawTerm}, RawTermDenotes (termCell t.scope) e raw → MentionsName t e m := by
  induction hm with
  | const hcell =>
    intro raw hd
    cases hd <;> (have h2 := hx _ _ ‹termCell t.scope _ = some _›; rw [h2] at hcell; cases hcell)
    exact .const ‹_›
  | projOwner hcell =>
    intro raw hd
    cases hd <;> (have h2 := hx _ _ ‹termCell t.scope _ = some _›; rw [h2] at hcell; cases hcell)
    exact .projOwner ‹_›
  | projArg hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hx _ _ ‹termCell t.scope _ = some _›; rw [h2] at hcell; cases hcell)
    exact .projArg ‹_› (ih (by assumption))
  | appL hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hx _ _ ‹termCell t.scope _ = some _›; rw [h2] at hcell; cases hcell)
    exact .appL ‹_› (ih (by assumption))
  | appR hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hx _ _ ‹termCell t.scope _ = some _›; rw [h2] at hcell; cases hcell)
    exact .appR ‹_› (ih (by assumption))
  | lamT hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hx _ _ ‹termCell t.scope _ = some _›; rw [h2] at hcell; cases hcell)
    exact .lamT ‹_› (ih (by assumption))
  | lamB hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hx _ _ ‹termCell t.scope _ = some _›; rw [h2] at hcell; cases hcell)
    exact .lamB ‹_› (ih (by assumption))
  | piT hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hx _ _ ‹termCell t.scope _ = some _›; rw [h2] at hcell; cases hcell)
    exact .piT ‹_› (ih (by assumption))
  | piB hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hx _ _ ‹termCell t.scope _ = some _›; rw [h2] at hcell; cases hcell)
    exact .piB ‹_› (ih (by assumption))
  | letT hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hx _ _ ‹termCell t.scope _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letT ‹_› (ih (by assumption))
  | letV hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hx _ _ ‹termCell t.scope _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letV ‹_› (ih (by assumption))
  | letB hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hx _ _ ‹termCell t.scope _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letB ‹_› (ih (by assumption))

theorem forall₂_exists_left {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, R a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hab rest, b, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, r⟩ := forall₂_exists_left rest b h
      exact ⟨a, List.mem_cons_of_mem _ ha, r⟩

theorem forall₂_exists_right {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, R a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hab rest, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, r⟩ := forall₂_exists_right rest a h
      exact ⟨b, List.mem_cons_of_mem _ hb, r⟩

theorem zip_mem_of_mem_left {α β : Type} {l₁ : List α} {l₂ : List β} (hlen : l₂.length = l₁.length)
    {a : α} (ha : a ∈ l₁) : ∃ b, (a, b) ∈ l₁.zip l₂ := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have hz : j < (l₁.zip l₂).length := by simp; omega
  exact ⟨l₂[j]'(by omega), by simpa [List.getElem_zip] using List.getElem_mem hz⟩

theorem rowsAfter_isSome {rows : U32 → Option env.Decl} :
    ∀ (L : List env.Decl) {n : U32}, (rows n).isSome → (rowsAfter rows L n).isSome := by
  intro L
  induction L generalizing rows with
  | nil => intro n h; exact h
  | cons x L ih =>
    intro n h
    refine ih (rows := Function.update rows x.«name» (some x)) ?_
    by_cases hx : n = x.«name»
    · subst hx; simp
    · rw [Function.update_of_ne hx]; exact h

theorem denotesTerm_raw {s : parse.Input} {e : U32} {tm : Model.Term} (h : DenotesTerm s e tm) :
    ∃ raw, RawTermDenotes (termCell s.t.scope) e raw := by
  induction h with
  | bound c => exact ⟨_, .bound c⟩
  | free c => exact ⟨_, .free c⟩
  | sort c _ => exact ⟨_, .sort c⟩
  | const c _ _ => exact ⟨_, .const c⟩
  | app c _ _ ihf iha =>
    obtain ⟨_, f⟩ := ihf; obtain ⟨_, a⟩ := iha; exact ⟨_, .app c f a⟩
  | lam c _ _ iht ihb =>
    obtain ⟨_, t⟩ := iht; obtain ⟨_, b⟩ := ihb; exact ⟨_, .lam c t b⟩
  | pi c _ _ iht ihb =>
    obtain ⟨_, t⟩ := iht; obtain ⟨_, b⟩ := ihb; exact ⟨_, .pi c t b⟩
  | letE c _ _ _ iht ihv ihb =>
    obtain ⟨_, t⟩ := iht; obtain ⟨_, v⟩ := ihv; obtain ⟨_, b⟩ := ihb; exact ⟨_, .letE c t v b⟩
  | proj c _ _ iha =>
    obtain ⟨_, a⟩ := iha; exact ⟨_, .proj c a⟩
  | natLit c => exact ⟨_, .natLit c⟩
  | strLit c => exact ⟨_, .strLit c⟩

/-- The handles of a raw row's type and rule right-hand sides. -/
def rowTermHandles (raw : env.Decl) : List U32 :=
  raw.ty :: (match raw.kind with
    | .Recursor _ _ _ _ rules _ _ => rules.val.map (·.rhs)
    | _ => List.nil)

/-- A model row's type or rule right-hand side is denoted by one of the raw row's handles. -/
theorem row_term_handles {s : parse.Input} {raw : env.Decl} {r : Model.Row} (h : DenotesRow s raw r)
    {e : Model.Term} (he : e ∈ r.type :: (match r.kind with
      | .recursor _ _ _ _ rules _ _ => rules.map (·.rhs)
      | _ => List.nil)) :
    ∃ eh ∈ rowTermHandles raw, DenotesTerm s eh e := by
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨raw.ty, List.mem_cons_self, h.type⟩
  · have hk := h.kind
    cases hrk : r.kind with
    | recursor np ni nm nmin rules kf ind =>
      rw [hrk] at hk he
      obtain ⟨rl, hrl, rfl⟩ := List.mem_map.mp he
      unfold rowTermHandles
      cases hrr : raw.kind with
      | Recursor np' ni' nm' nmin' rules' kf' ind' =>
        rw [hrr] at hk
        obtain ⟨-, -, -, -, hrules, -, -⟩ := hk
        obtain ⟨rlRaw, hmem, hden⟩ := forall₂_exists_left hrules rl hrl
        exact ⟨rlRaw.rhs, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨rlRaw, hmem, rfl⟩), hden.2.2⟩
      | _ => rw [hrr] at hk; simp [DenotesKind] at hk
    | _ => rw [hrk] at he; simp at he

/-- Each handle of a denoted raw row's type and rule right-hand sides denotes a term. -/
theorem row_handles_denote {s : parse.Input} {raw : env.Decl} {r : Model.Row} (h : DenotesRow s raw r)
    {eh : U32} (he : eh ∈ rowTermHandles raw) : ∃ tm, DenotesTerm s eh tm := by
  unfold rowTermHandles at he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨_, h.type⟩
  · have hk := h.kind
    cases hrr : raw.kind with
    | Recursor np ni nm nmin rules kf ind =>
      rw [hrr] at he hk
      obtain ⟨rlRaw, hmem, rfl⟩ := List.mem_map.mp he
      cases hrk : r.kind with
      | recursor np' ni' nm' nmin' rules' kf' ind' =>
        rw [hrk] at hk
        obtain ⟨-, -, -, -, hrules, -, -⟩ := hk
        obtain ⟨rl, -, hden⟩ := forall₂_exists_right hrules rlRaw hmem
        exact ⟨_, hden.2.2⟩
      | _ => rw [hrk] at hk; simp [DenotesKind] at hk
    | _ => rw [hrr] at he; simp at he

theorem block_installed_syntax_safe_refs : BlockInstalledSyntaxSafeRefs := by
  intro reply s s' k g g' ctr inds ctors header b rs rows taken checked checks checks' hrep hinv hwf hhdr hidC hord hden
    hsafe hsplit hreply hcheck hreturn hinst
  obtain ⟨first, recStage, recursive, reflexive, nested, result, idx, generated, cur, cur', out, store, rsR,
    hindsSafe, hidx, hres, hmid, hrowsR, hrefs, hrecRefs, hinstall, ⟨used', hvalid⟩, rfl⟩ :=
    check_block_split_safe_route hrep hinv hwf hhdr hden hidC hord hsafe hsplit hreply hcheck hreturn
  obtain ⟨publicRows, hpub, hnodup, hfreshG, -, hEnvG', hg'⟩ := hinst
  -- The rows at the route's output and after S7.
  let R := rowsAfter g.rows (blockFormerRows first (alloc.vec.Vec.deref inds) header.names recStage result idx ++
    blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val)
  have formerMem : ∀ i ∈ (alloc.vec.Vec.deref inds).val, ∀ index, (i, index) ∈ (alloc.vec.Vec.deref inds).val.zip idx.val →
      blockFormerRow first i header.names recStage result index ∈
        blockFormerRows first (alloc.vec.Vec.deref inds) header.names recStage result idx := by
    intro i _ index hz
    exact List.mem_map.mpr ⟨(i, index), hz, rfl⟩
  have hfs : ∀ i ∈ (alloc.vec.Vec.deref inds).val, DeclFacts cur.t cur.env i.d := by
    intro i hi
    obtain ⟨index, hz⟩ := zip_mem_of_mem_left (by simpa only [vec_deref_val] using hidx) hi
    have facts := hmid.stageFacts (blockFormerRow first i header.names recStage result index)
      (List.mem_append_left _ (List.mem_append_left _ (formerMem i hi index hz)))
    exact facts
  obtain ⟨hcur', hnames', -, -, -, ds, hds, hEnv'⟩ :=
    install_inductive_metadata_ok hinstall hmid.stageLive hres hfs
  have hEnvCur' : EnvRows cur'.env (rowsAfter R ds) := hEnv'.table
  have hwfNames : ArenaWF cur'.env.names := by rw [hnames']; exact hmid.phys.keys.tables.1
  obtain ⟨hout, -, hchain, -, -⟩ := validate_all_safe hvalid hEnvCur' hwfNames
  have hEnvOut : EnvRows out.env (rowsAfter R ds) := by rw [hout]; exact hEnvCur'
  have hrowsEq : g'.rows = rowsAfter R ds := EnvRows.unique hEnvG' hEnvOut
  have hcurT : cur'.t = cur.t := by rw [hcur']
  have hgrow := ValidateChain.grow builtinsValidateFrame hchain
  rw [hcurT] at hgrow
  obtain ⟨-, -, -, hxN, -⟩ := hgrow hmid.phys.terms.store hmid.phys.terms.levels hmid.phys.terms.inst
  -- The flags of a row after S7 at a name the route reads as a safe row.
  have finalSafe : ∀ h d', R h = some d' → d'.unsafe_ = false → d'.«partial» = false →
      ∃ x, g'.rows h = some x ∧ x.unsafe_ = false ∧ x.«partial» = false := by
    intro h d' hd' hu hp
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (rowsAfter_isSome ds (by rw [hd']; rfl) : (rowsAfter R ds h).isSome)
    refine ⟨x, by rw [hrowsEq]; exact hx, ?_⟩
    rcases rowsAfter_some ds hx with hR | ⟨hxds, -⟩
    · rw [hd'] at hR; cases hR; exact ⟨hu, hp⟩
    · obtain ⟨⟨i, index⟩, hz, ident, rfl⟩ := forall₂_exists_left hds x hxds
      exact hindsSafe i (by simpa only [vec_deref_val] using (List.of_mem_zip hz).1)
  -- The safe rows the route gives for a final former's type.
  have formerRefs : ∀ i index, (i, index) ∈ (alloc.vec.Vec.deref inds).val.zip (alloc.vec.Vec.deref idx).val →
      (∀ m, MentionsName cur.t i.d.ty m → ∃ d', R m = some d' ∧ d'.unsafe_ = false ∧ d'.«partial» = false) ∧
        ∃ tm, DenotesTerm cur i.d.ty tm := by
    intro i index hz
    have hF : blockFinalFormerRow i recursive reflexive nested result index ∈
        blockFinalFormerRows inds.val recursive reflexive nested result idx.val :=
      List.mem_map.mpr ⟨(i, index), by simpa only [vec_deref_val] using hz, rfl⟩
    have hF' := List.mem_append_left (blockCtorRows first (alloc.vec.Vec.deref ctors)) hF
    obtain ⟨rR, -, hrow⟩ := forall₂_exists_right hrowsR _ (List.mem_append_left _ hF')
    exact ⟨fun m hm => hrefs _ hF' m hm, _, hrow.type⟩
  intro r hr e he n hn
  obtain ⟨raw, hrawMem, hrawDen⟩ := forall₂_exists_left hpub r hr
  obtain ⟨eh, hehMem, hehDen⟩ := row_term_handles hrawDen he
  obtain ⟨h, hmen, hdn⟩ := denotesTerm_mentions_handle hehDen n hn
  have hrawRow : rowsAfter R ds raw.«name» = some raw := by
    rw [← hrowsEq, hg']; exact rowsAfter_of_mem publicRows hnodup raw hrawMem
  -- The route's safe row for the mentioned name.
  have hroute : ∃ d', R h = some d' ∧ d'.unsafe_ = false ∧ d'.«partial» = false := by
    have viaCur : (∃ tm, DenotesTerm cur eh tm) →
        (MentionsName cur.t eh h → ∃ d', R h = some d' ∧ d'.unsafe_ = false ∧ d'.«partial» = false) →
        ∃ d', R h = some d' ∧ d'.unsafe_ = false ∧ d'.«partial» = false := by
      intro ⟨tm, htm⟩ refs
      obtain ⟨rawT, hrawT⟩ := denotesTerm_raw htm
      exact refs (mentionsName_shrink hxN.cells hmen hrawT)
    have formerCase : ∀ i index, (i, index) ∈ (alloc.vec.Vec.deref inds).val.zip (alloc.vec.Vec.deref idx).val →
        eh = i.d.ty → ∃ d', R h = some d' ∧ d'.unsafe_ = false ∧ d'.«partial» = false := by
      intro i index hz rfl
      obtain ⟨refs, den⟩ := formerRefs i index hz
      exact viaCur den (refs h)
    rcases rowsAfter_some ds hrawRow with hR | ⟨hds', -⟩
    · rcases rowsAfter_some _ hR with hG | ⟨hstage, -⟩
      · rw [hfreshG raw hrawMem] at hG; cases hG
      · rcases List.mem_append.mp hstage with hstage | hgen
        · rcases List.mem_append.mp hstage with hformer | hctor
          · obtain ⟨⟨i, index⟩, hz, rfl⟩ := List.mem_map.mp hformer
            refine formerCase i index (by simpa only [vec_deref_val] using hz) ?_
            simpa [rowTermHandles, blockFormerRow] using hehMem
          · have hF' : raw ∈ blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
                blockCtorRows first (alloc.vec.Vec.deref ctors) := List.mem_append_right _ hctor
            obtain ⟨rR, -, hrow⟩ := forall₂_exists_right hrowsR _ (List.mem_append_left _ hF')
            obtain ⟨c, -, rfl⟩ := List.mem_map.mp hctor
            have heq : eh = (blockCtorRow first.params c).ty := by
              simpa [rowTermHandles, blockCtorRow] using hehMem
            subst heq
            exact viaCur ⟨_, hrow.type⟩ (hrefs _ hF' h)
        · obtain ⟨rR, -, hrow⟩ := forall₂_exists_right hrowsR _ (List.mem_append_right _ hgen)
          exact viaCur (row_handles_denote hrow hehMem) (hrecRefs raw hgen eh hehMem h)
    · obtain ⟨⟨i, index⟩, hz, ident, rfl⟩ := forall₂_exists_left hds raw hds'
      refine formerCase i index hz ?_
      simpa [rowTermHandles] using hehMem
  obtain ⟨d', hd', hu, hp⟩ := hroute
  obtain ⟨x, hx, hxu, hxp⟩ := finalSafe h d' hd' hu hp
  exact ⟨h, x, hx, hdn, hxu, hxp⟩

theorem block_installed_refs_in_cone : BlockInstalledRefsInCone := by
  sorry

section RunForms

open Leap.Host.PureRun Leap.Statement

/-- m3-inductive §1.7, run form of `BlockInstalledSyntaxSafeRefs`: the generated `check_block` run on a legal
cursor in place of the split and the continuation's equation. -/
private def BlockInstalledSyntaxSafeRefsRun : Prop :=
  ∀ {s s' : parse.Input} {k : Model.K} {g g' : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : Model.BlockDecl} {rs : List Model.Row},
    Rep s k g ctr →
    Model.Inv k →
    BlockInputsWF s inds.val ctors.val →
    BlockHeaderWF s header →
    (∀ c ∈ ctors.val, c.d.identity = none) →
    CtorsFamilyMajor inds.val ctors.val →
    DenotesBlockInputs s inds.val ctors.val header b →
    (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
    AllReplies (LegalReply pureClosures o) q →
    bodyAt (Twin.Body.Kernel.inductive.check_block s inds ctors header .Generated) q = .ok (.Ok (), s') →
    InstalledBlockRows s' k rs g g' →
    ∀ r ∈ rs, ∀ e ∈ r.type :: (match r.kind with
      | .recursor _ _ _ _ rules _ _ => rules.map (·.rhs)
      | _ => List.nil),
      ∀ n ∈ e.mentions, ∃ h raw, g'.rows h = some raw ∧ DenotesName s' h n ∧
        raw.unsafe_ = false ∧ raw.«partial» = false

/-- m3-inductive §1.7, run form of `BlockInstalledRefsInCone`. -/
private def BlockInstalledRefsInConeRun : Prop :=
  ∀ {s s' : parse.Input} {k : Model.K} {g g' : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : Model.BlockDecl} {rs : List Model.Row},
    Rep s k g ctr →
    Model.Inv k →
    BlockInputsWF s inds.val ctors.val →
    BlockHeaderWF s header →
    (∀ c ∈ ctors.val, c.d.identity = none) →
    CtorsFamilyMajor inds.val ctors.val →
    DenotesBlockInputs s inds.val ctors.val header b →
    (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
    AllReplies (LegalReply pureClosures o) q →
    bodyAt (Twin.Body.Kernel.inductive.check_block s inds ctors header .Generated) q = .ok (.Ok (), s') →
    InstalledBlockRows s' k rs g g' →
    let d := Model.Decl.inductive b.params b.types
    let sp := blockEntrySpellings k
    Model.RefsInCone sp k.entries d rs

/-- m3-inductive §1.7, part A on the generated run. It is composed from `package_store_split_runP`, the
continuation bridge from the actual `check_block_with_store` run at the recorded store to the continuation's
equation, and `block_installed_syntax_safe_refs`; the bridge is stated against the locked false-poll simulation
header. -/
theorem block_installed_syntax_safe_refs_runP : BlockInstalledSyntaxSafeRefsRun := by
  sorry

/-- m3-inductive §1.7, part B on the generated run, composed from `package_store_split_runP`, the continuation
bridge and `block_installed_refs_in_cone`. -/
theorem block_installed_refs_in_cone_runP : BlockInstalledRefsInConeRun := by
  sorry

end RunForms

end Layered.Stateful
