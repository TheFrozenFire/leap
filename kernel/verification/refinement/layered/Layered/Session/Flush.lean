import Layered.Session.Transactions
import Layered.Session.Import
import Layered.Check.FlushFrames

/-!
# The physical core across a flush

A flush settles the pending batch, dispatches the queued jobs and settles them again. Settling and dispatching retire, freeze and fork the term arenas without changing a cell, check against a snapshot of the environment that is retired with the batch, and write only the terms, the environment's snapshot leases, the queues, the store pool and the poison bit: the views, the root flag and the fingerprint caches are untouched. The verdict's diagnostic is then imported into the settled terms, which keeps the core as well.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-! ### Terms -/

/-- New terms with every node and level cell of the input's terms and the same level-interner base keep the core. -/
theorem InputCore.terms {inp : parse.Input} {rows : U32 → Option env.Decl} {k : Nat} {t' : term.Terms}
    (hc : InputCore inp rows k) (hok : StoreOK t'.u.levels t'.scope) (hlw : LevelArenaWF t'.u.levels)
    (hinst : InstOK t') (hcN : ∀ i, arenaCell t'.scope.nodes i = arenaCell inp.t.scope.nodes i)
    (hcL : ∀ i, arenaCell t'.u.levels i = arenaCell inp.t.u.levels i)
    (hmap : t'.u.map.base.flat = inp.t.u.map.base.flat) :
    InputCore { inp with t := t' } rows k := by
  have hlL : arenaLen t'.u.levels = arenaLen inp.t.u.levels := by
    rw [← arenaVals_length hlw.mem, ← arenaVals_length hc.levels.mem,
      arenaVals_eq_of_cells hc.levels.mem hlw.mem hcL]
  have hcl : InputCellsLe inp { inp with t := t' } :=
    ⟨fun i y hy => by change arenaCell t'.scope.nodes i = _; rw [hcN]; exact hy,
      fun i y hy => by change arenaCell t'.u.levels i = _; rw [hcL]; exact hy, fun _ _ h => h,
      fun _ d hd => ⟨d, hd⟩⟩
  obtain ⟨-, -, -, -, u5, u6, u7, u8, u9⟩ := hc.unpacked
  refine
    { rows := hc.rows
      partialShape := hc.partialShape
      keys := hc.keys
      store := hok
      levels := hlw
      inst := hinst
      unpacked := ⟨hok.terms.nodesWF.unpacked, hok.terms.metasWF.unpacked, hlw.mem.unpacked,
        by change t'.u.map.base.flat = none; rw [hmap]; exact hc.unpacked.2.2.2.1,
        u5, u6, u7, u8, u9⟩
      views := hc.views.congr rfl rfl
      fingerprints := hc.fingerprintsTo hcl rfl (hc.views.congr rfl rfl) hok hlw hc.keys.tables.2.1 }

theorem terms_retire_map_flat {t t' : term.Terms} {lease : term.TermsLease}
    (h : term.Terms.retire t lease = Result.ok t') : t'.u.map.base.flat = t.u.map.base.flat := by
  unfold term.Terms.retire at h
  obtain ⟨s, _, h⟩ := bind_eq_ok h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold term.Universes.retire at hu
  obtain ⟨a, _, hu⟩ := bind_eq_ok hu
  obtain ⟨i, hi, hu⟩ := bind_eq_ok hu
  cases Result.ok_injective hu
  unfold verified_interner.Interner.retire at hi
  obtain ⟨_, _, hi⟩ := bind_eq_ok hi
  obtain ⟨_, _, hi⟩ := bind_eq_ok hi
  cases Result.ok_injective hi
  rfl

theorem terms_fork_leased_map_flat {t child parent' : term.Terms} {lease : term.TermsLease}
    (h : term.Terms.fork_leased t = Result.ok ((child, lease), parent')) :
    parent'.u.map.base.flat = t.u.map.base.flat := by
  unfold term.Terms.fork_leased at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨u, lv, mp⟩, u1⟩, hu, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases (Prod.mk.inj (Result.ok_injective h)).2
  unfold term.Universes.fork_leased at hu
  obtain ⟨_, _, hu⟩ := bind_eq_ok hu
  obtain ⟨⟨⟨m, ml⟩, i⟩, hi, hu⟩ := bind_eq_ok hu
  cases (Prod.mk.inj (Result.ok_injective hu)).2
  unfold verified_interner.Interner.fork_leased at hi
  iterate 7 (obtain ⟨_, _, hi⟩ := bind_eq_ok hi)
  cases (Prod.mk.inj (Result.ok_injective hi)).2
  rfl

/-! ### The settlement loop -/

/-- Every returned run of the settlement loop retires leases only: the terms keep every cell, their well-formedness and the level-interner base, whatever the workers returned. -/
theorem settle_loop_terms (batch : Option parse.PendingBatch) :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (t : term.Terms)
      (b : Bool) (v : alloc.vec.Vec nbe.Store) (seen : alloc.vec.Vec Bool)
      (earliest panic1 : Option (Usize × (error_ast.Error error.Diagnostic)))
      (t' : term.Terms) (b' : Bool) (v' : alloc.vec.Vec nbe.Store) (seen' : alloc.vec.Vec Bool)
      (earliest' panic' : Option (Usize × (error_ast.Error error.Diagnostic))),
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
      parse.Input.settle_batch_loop iter t b v batch seen earliest panic1 =
        Result.ok (t', b', v', seen', earliest', panic') →
      StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      (∀ k, arenaCell t'.scope.nodes k = arenaCell t.scope.nodes k) ∧
      (∀ k, arenaCell t'.u.levels k = arenaCell t.u.levels k) ∧
      t'.u.map.base.flat = t.u.map.base.flat ∧
      (∀ k, arenaCell t'.scope.meta k = arenaCell t.scope.meta k) := by
  partial_induct parse.Input.settle_batch_loop
  intro loop ih iter t b v seen earliest panic1 t' b' v' seen' earliest' panic' hok hlw hinst h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases intoIter_next_cases hnext with ⟨rfl, -⟩ | ⟨d, rfl, -⟩
  · simp only at h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨rfl, -, -, -, -, -⟩ := hinj
    exact ⟨hok, hlw, hinst, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl⟩
  · simp only at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    obtain ⟨⟨failure, maybe_store, lr, lost, covered⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨v1, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨earliest1, panic2⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.deref, alloc.vec.Vec.deref_mut,
      Aeneas.Std.uncurry_apply_pair, bind_ok] at h
    obtain ⟨⟨b1, s3⟩, _, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases b1 with
    | false => simp [massert] at h
    | true =>
      simp only [massert, ↓reduceIte, bind_ok] at h
      obtain ⟨hok1, hlw1, hinst1, -, -, hcn1, hcm1, hcl1⟩ := terms_retire_ok hok hlw hinst ht1
      obtain ⟨hok', hlw', hinst', hcn', hcl', hm', hcm'⟩ :=
        ih iter1 t1 _ v1 { slice := s3 } earliest1 panic2 t' b' v' seen' earliest' panic' hok1 hlw1 hinst1 h
      exact ⟨hok', hlw', hinst', fun k => (hcn' k).trans (hcn1 k), fun k => (hcl' k).trans (hcl1 k),
        hm'.trans (terms_retire_map_flat ht1), fun k => (hcm' k).trans (hcm1 k)⟩

/-! ### Steps of a settlement -/

/-- `b` keeps what the core reads of `a`: the views, root flag and fingerprint caches, every term cell with the terms' well-formedness and level-interner base, and an agreeing environment with the same checking cache and in-memory name arenas. -/
structure SettleFrame (a b : parse.Input) : Prop where
  views : b.views = a.views
  root : b.root = a.root
  fingerprints : b.fingerprints = a.fingerprints
  store : StoreOK b.t.u.levels b.t.scope
  levels : LevelArenaWF b.t.u.levels
  inst : InstOK b.t
  nodes : ∀ k, arenaCell b.t.scope.nodes k = arenaCell a.t.scope.nodes k
  levelCells : ∀ k, arenaCell b.t.u.levels k = arenaCell a.t.u.levels k
  map : b.t.u.map.base.flat = a.t.u.map.base.flat
  env : EnvAgrees b.env a.env
  cache : b.env.checking_cache = a.env.checking_cache
  namesWF : InMemoryArenaWF b.env.names
  keysWF : InMemoryArenaWF b.env.name_keys
  metaCells : ∀ k, arenaCell b.t.scope.meta k = arenaCell a.t.scope.meta k

theorem SettleFrame.trans {a b c : parse.Input} (h₁ : SettleFrame a b) (h₂ : SettleFrame b c) : SettleFrame a c where
  views := h₂.views.trans h₁.views
  root := h₂.root.trans h₁.root
  fingerprints := h₂.fingerprints.trans h₁.fingerprints
  store := h₂.store
  levels := h₂.levels
  inst := h₂.inst
  nodes k := (h₂.nodes k).trans (h₁.nodes k)
  levelCells k := (h₂.levelCells k).trans (h₁.levelCells k)
  map := h₂.map.trans h₁.map
  env := h₂.env.trans h₁.env
  cache := h₂.cache.trans h₁.cache
  namesWF := h₂.namesWF
  keysWF := h₂.keysWF
  metaCells k := (h₂.metaCells k).trans (h₁.metaCells k)

/-- The core moves along a settlement frame. -/
theorem InputCore.settle {a b : parse.Input} {rows : U32 → Option env.Decl} {k : Nat}
    (hc : InputCore a rows k) (hf : SettleFrame a b) : InputCore b rows k := by
  have h1 := hc.envAgree hf.env (.inr hf.cache) hf.namesWF hf.keysWF
  have h2 := h1.terms (t' := b.t) hf.store hf.levels hf.inst hf.nodes hf.levelCells hf.map
  exact h2.congr rfl rfl hf.views hf.root hf.fingerprints

/-- A settlement step that rewrites only terms with the same cells and well-formedness, or fields the core does not read. -/
theorem SettleFrame.ofTerms {a : parse.Input} (hnt : FlushNameTablesOK a.env) {b : parse.Input}
    (hv : b.views = a.views) (hr : b.root = a.root) (hfp : b.fingerprints = a.fingerprints) (he : b.env = a.env)
    (hok' : StoreOK b.t.u.levels b.t.scope) (hlw' : LevelArenaWF b.t.u.levels) (hinst' : InstOK b.t)
    (hcN : ∀ k, arenaCell b.t.scope.nodes k = arenaCell a.t.scope.nodes k)
    (hcL : ∀ k, arenaCell b.t.u.levels k = arenaCell a.t.u.levels k)
    (hm : b.t.u.map.base.flat = a.t.u.map.base.flat)
    (hcM : ∀ k, arenaCell b.t.scope.meta k = arenaCell a.t.scope.meta k) : SettleFrame a b :=
  ⟨hv, hr, hfp, hok', hlw', hinst', hcN, hcL, hm, he ▸ EnvAgrees.refl _, by rw [he], he ▸ hnt.1, he ▸ hnt.2.1, hcM⟩

/-- Retiring the batch's environment snapshot is a settlement step. -/
theorem release_batch_frame {a b : parse.Input} {batch : parse.PendingBatch}
    (hok : StoreOK a.t.u.levels a.t.scope) (hlw : LevelArenaWF a.t.u.levels) (hinst : InstOK a.t)
    (hnt : FlushNameTablesOK a.env) (h : parse.Input.release_batch a batch = Result.ok b) :
    SettleFrame a b ∧ FlushNameTablesOK b.env := by
  unfold parse.Input.release_batch at h
  simp only [core.mem.drop, bind_ok] at h
  obtain ⟨e, he, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hdecls, hnm, hni, hcc, hnb, hkb, hlnE, hlkE, hcnE, hckE⟩ := retire_snapshot_framing he
  have hwn : InMemoryArenaWF e.names :=
    ⟨by rw [hnb]; exact hnt.1.unpacked, by rw [hnb]; exact hnt.1.baseLen, by rw [hlnE]; exact hnt.1.bounded⟩
  have hwk : InMemoryArenaWF e.name_keys :=
    ⟨by rw [hkb]; exact hnt.2.1.unpacked, by rw [hkb]; exact hnt.2.1.baseLen, by rw [hlkE]; exact hnt.2.1.bounded⟩
  refine ⟨⟨rfl, rfl, rfl, hok, hlw, hinst, fun _ => rfl, fun _ => rfl, rfl, ?_, hcc, hwn, hwk, fun _ => rfl⟩,
    flushNameTablesOK_of_cells_eq hnt hnm hwn hwk hlnE hlkE hcnE hckE⟩
  exact ⟨by rw [hdecls], by rw [hdecls], by rw [hnm], by rw [hnm], by rw [hni], by rw [hni],
    arenaVals_eq_of_cells hnt.1 hwn hcnE, arenaVals_eq_of_cells hnt.2.1 hwk hckE⟩

/-- Rechecking a reordered batch on a forked copy of the frozen terms is a settlement step. -/
theorem recheck_frame (hArc : ArcGetMutLaw) {a b : parse.Input} {batch : parse.PendingBatch} {seen : Slice Bool}
    {before : Usize} {o : Option (error_ast.Error error.Diagnostic)}
    (hok : StoreOK a.t.u.levels a.t.scope) (hlw : LevelArenaWF a.t.u.levels) (hinst : InstOK a.t)
    (hnt : FlushNameTablesOK a.env) (h : parse.Input.recheck a batch seen before = Result.ok (o, b)) :
    SettleFrame a b ∧ b.env = a.env := by
  unfold parse.Input.recheck at h
  obtain ⟨tf, htf, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨terms, lease⟩, t1⟩, hfk, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨store, self1⟩, hps, h⟩ := bind_eq_ok h
  obtain ⟨⟨r, progress⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨hokF, hlwF, hinstF, hcNF, hcMF, hcLF, -⟩ :=
    terms_freeze_ok hok hlw hinst (fun x o back hx => hArc x o back hx) htf
  obtain ⟨-, -, -, hokP, hlwP, hinstP, -, -, -, hcNP, hcMP, hcLP, -⟩ := terms_fork_leased_ok hokF hlwF hinstF hfk
  obtain ⟨hrest, -, -⟩ := pooled_store_frame hps
  have ht1 : self1.t = t1 := by rw [hrest]
  have he1 : self1.env = a.env := by rw [hrest]
  have hv1 : self1.views = a.views := by rw [hrest]
  have hr1 : self1.root = a.root := by rw [hrest]
  have hf1 : self1.fingerprints = a.fingerprints := by rw [hrest]
  have hmapP : t1.u.map.base.flat = a.t.u.map.base.flat :=
    (terms_fork_leased_map_flat hfk).trans (terms_freeze_map_flat hArc htf)
  have fin : ∀ t2, term.Terms.retire self1.t lease = Result.ok t2 → ∀ c : parse.Input,
      c.views = self1.views → c.root = self1.root → c.fingerprints = self1.fingerprints → c.env = self1.env →
      c.t = t2 → SettleFrame a c ∧ c.env = a.env := by
    intro t2 hrt c hv hr hfp he htc
    rw [ht1] at hrt
    obtain ⟨hokR, hlwR, hinstR, -, -, hcNR, hcMR, hcLR⟩ := terms_retire_ok hokP hlwP hinstP hrt
    subst htc
    exact ⟨SettleFrame.ofTerms hnt (hv.trans hv1) (hr.trans hr1) (hfp.trans hf1) (he.trans he1)
      hokR hlwR hinstR (fun k => ((hcNR k).trans (hcNP k)).trans (hcNF k))
      (fun k => ((hcLR k).trans (hcLP k)).trans (hcLF k))
      ((terms_retire_map_flat hrt).trans hmapP) (fun k => ((hcMR k).trans (hcMP k)).trans (hcMF k)),
      he.trans he1⟩
  cases r with
  | Ok p =>
    obtain ⟨found, store1⟩ := p
    obtain ⟨v, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨t2, hrt, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).2
    exact fin t2 hrt _ rfl rfl rfl rfl rfl
  | Err _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨t2, hrt, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).2
    exact fin t2 hrt _ rfl rfl rfl rfl rfl

/-- Every returned settlement is a settlement step followed by the import of its verdict's diagnostic into the settled terms. -/
theorem settle_batch_pre (hArc : ArcGetMutLaw) {a out : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hok : StoreOK a.t.u.levels a.t.scope) (hlw : LevelArenaWF a.t.u.levels) (hinst : InstOK a.t)
    (hnt : FlushNameTablesOK a.env) (h : parse.Input.settle_batch a = Result.ok (r, out)) :
    ∃ (mid : parse.Input) (verdict : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      SettleFrame a mid ∧ FlushNameTablesOK mid.env ∧
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure verdict mid.t =
        Result.ok (r, out.t) ∧
      out = { mid with t := out.t } := by
  unfold parse.Input.settle_batch at h
  simp only [core.option.Option.take, Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨v, v1⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨iter, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨t1, b1, v2, seen1, earliest, panic1⟩, hloop, h⟩ := bind_eq_ok h
  obtain ⟨⟨self1, batch1, verdict⟩, hmatch, h⟩ := bind_eq_ok h
  obtain ⟨hokL, hlwL, hinstL, hcNL, hcLL, hmL, hcML⟩ :=
    settle_loop_terms _ iter a.t a.large_checking_release a.stores _ none none t1 b1 v2 seen1 earliest panic1
      hok hlw hinst hloop
  have h0 : SettleFrame a
      { a with t := t1, pending := v1, pending_batch := none, large_checking_release := b1, stores := v2 } :=
    SettleFrame.ofTerms hnt rfl rfl rfl rfl hokL hlwL hinstL hcNL hcLL hmL hcML
  have hS1 : SettleFrame a self1 ∧ FlushNameTablesOK self1.env := by
    rcases panic1 with _ | ⟨pi, pe⟩
    · rcases earliest with _ | ⟨ei, er⟩
      · simp only at hmatch
        obtain ⟨_, _, hmatch⟩ := bind_eq_ok hmatch
        obtain ⟨⟨ball, _⟩, _, hmatch⟩ := bind_eq_ok hmatch
        cases ball with
        | false => simp [massert] at hmatch
        | true =>
          simp only [Aeneas.Std.uncurry_apply_pair, massert, ↓reduceIte, bind_ok] at hmatch
          obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hmatch)
          exact ⟨h0, hnt⟩
      · simp only at hmatch
        obtain ⟨⟨self2, batch2, e⟩, hinner, hmatch⟩ := bind_eq_ok hmatch
        obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hmatch)
        split at hinner
        · obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hinner)
          exact ⟨h0, hnt⟩
        · split at hinner
          · split at hinner
            · obtain ⟨⟨o2, self3⟩, hrc, hinner⟩ := bind_eq_ok hinner
              obtain ⟨_, _, hinner⟩ := bind_eq_ok hinner
              obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hinner)
              obtain ⟨hR, hRe⟩ := recheck_frame hArc h0.store h0.levels h0.inst hnt hrc
              exact ⟨h0.trans hR, by rw [hRe]; exact hnt⟩
            · obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hinner)
              exact ⟨h0, hnt⟩
          · obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hinner)
            exact ⟨h0, hnt⟩
    · simp only at hmatch
      obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hmatch)
      exact ⟨h0, hnt⟩
  cases batch1 with
  | none =>
    obtain ⟨⟨r0, c⟩, hme, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨self1, verdict, hS1.1, hS1.2, hme, rfl⟩
  | some b2 =>
    obtain ⟨self2, hrel, h⟩ := bind_eq_ok h
    obtain ⟨⟨r0, c⟩, hme, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hR, hntR⟩ := release_batch_frame hS1.1.store hS1.1.levels hS1.1.inst hS1.2 hrel
    exact ⟨self2, verdict, hS1.1.trans hR, hntR, hme, rfl⟩

theorem FlushNameTablesOK.agree {ev ev' : env.Environment} (h : FlushNameTablesOK ev) (hE : EnvAgrees ev' ev)
    (hwN' : InMemoryArenaWF ev'.names) (hwK' : InMemoryArenaWF ev'.name_keys) : FlushNameTablesOK ev' := by
  obtain ⟨hwN, hwK, hlen, hk0, hn0, hname, hdisp⟩ := h
  have hcN := arenaCell_agree hwN hwN' hE.2.2.2.2.2.2.1
  have hcK := arenaCell_agree hwK hwK' hE.2.2.2.2.2.2.2
  refine ⟨hwN', hwK', ?_, ?_, ?_, fun q n hq => ?_, fun i k hi hk => ?_⟩
  · rw [arenaLen_agree hwN hwN' hE.2.2.2.2.2.2.1, arenaLen_agree hwK hwK' hE.2.2.2.2.2.2.2, hlen]
  · rw [hcK]; exact hk0
  · rw [hcN]; exact hn0
  · rw [nameGet_agree hE] at hq; rw [hcN]; exact hname q n hq
  · rw [hcK] at hk
    obtain ⟨d, hd, hc⟩ := hdisp i k hi hk
    exact ⟨d, by rw [keyDisplay_agree hwN hwN' hE.2.2.2.2.2.2.1]; exact hd, by rw [hcN]; exact hc⟩

/-! ### Dispatch -/

/-- Joining the workers of an abandoned dispatch retires their leases only. -/
theorem join_abandoned_loop_frame :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (a b : parse.Input),
      StoreOK a.t.u.levels a.t.scope → LevelArenaWF a.t.u.levels → InstOK a.t → FlushNameTablesOK a.env →
      parse.Input.join_abandoned_loop iter a = Result.ok b → SettleFrame a b := by
  partial_induct parse.Input.join_abandoned_loop
  intro loop ih iter a b hok hlw hinst hnt h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases intoIter_next_cases hnext with ⟨rfl, -⟩ | ⟨d, rfl, -⟩
  · cases Result.ok_injective h
    exact SettleFrame.ofTerms hnt rfl rfl rfl rfl hok hlw hinst (fun _ => rfl) (fun _ => rfl) rfl (fun _ => rfl)
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, store, lr, _, _⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨hok1, hlw1, hinst1, -, -, hcn1, hcm1, hcl1⟩ := terms_retire_ok hok hlw hinst ht1
    have hm1 := terms_retire_map_flat ht1
    cases store with
    | none =>
      exact (SettleFrame.ofTerms hnt
        (b := { a with t := t1, large_checking_release := a.large_checking_release || lr })
        rfl rfl rfl rfl hok1 hlw1 hinst1 hcn1 hcl1 hm1 hcm1).trans (ih iter1 _ b hok1 hlw1 hinst1 hnt h)
    | some st =>
      obtain ⟨v, _, h⟩ := bind_eq_ok h
      exact (SettleFrame.ofTerms hnt
        (b := { a with t := t1, large_checking_release := a.large_checking_release || lr, stores := v })
        rfl rfl rfl rfl hok1 hlw1 hinst1 hcn1 hcl1 hm1 hcm1).trans (ih iter1 _ b hok1 hlw1 hinst1 hnt h)

/-- Dispatching workers forks the terms for each one and, when a spawn fails, joins those already running: on either verdict a settlement step. -/
theorem dispatch_loop_frame {W T1 : Type}
    (iO : core.ops.function.FnOnce W Unit
      (((core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)) ×
        nbe.Store × Bool × Bool × alloc.vec.Vec (Usize × Usize)) × Bool))
    (iM : core.ops.function.FnMut T1 (Usize × term.Terms × nbe.Store) W) :
    ∀ (it : core.ops.range.Range Usize) (a b : parse.Input) (wk : T1) (d : alloc.vec.Vec parse.Dispatched)
      (r : core.result.Result (alloc.vec.Vec parse.Dispatched) String),
      StoreOK a.t.u.levels a.t.scope → LevelArenaWF a.t.u.levels → InstOK a.t → FlushNameTablesOK a.env →
      parse.Input.dispatch_loop iO iM it a wk d = Result.ok (r, b) → SettleFrame a b := by
  partial_induct parse.Input.dispatch_loop
  intro loop ih it a b wk d r hok hlw hinst hnt hd
  beta_reduce at hd
  obtain ⟨⟨o, it1⟩, _, hd⟩ := bind_eq_ok hd
  cases o with
  | none =>
    cases (Prod.mk.inj (Result.ok_injective hd)).2
    exact SettleFrame.ofTerms hnt rfl rfl rfl rfl hok hlw hinst (fun _ => rfl) (fun _ => rfl) rfl (fun _ => rfl)
  | some _ =>
    obtain ⟨⟨⟨_, lease⟩, t'⟩, hfork, hd⟩ := bind_eq_ok hd
    obtain ⟨_, _, _, hokP, hlwP, hinstP, _, _, _, hcnP, hcmP, hclP, _⟩ := terms_fork_leased_ok hok hlw hinst hfork
    have hmP := terms_fork_leased_map_flat hfork
    obtain ⟨⟨_, self1⟩, hps, hd⟩ := bind_eq_ok hd
    have hself1 := (pooled_store_frame hps).1
    have h1 : SettleFrame a self1 := by
      rw [hself1]
      exact SettleFrame.ofTerms hnt rfl rfl rfl rfl hokP hlwP hinstP hcnP hclP hmP hcmP
    have hnt1 : FlushNameTablesOK self1.env := by rw [hself1]; exact hnt
    obtain ⟨⟨_, wk1⟩, _, hd⟩ := bind_eq_ok hd
    obtain ⟨rR, _, hd⟩ := bind_eq_ok hd
    cases rR with
    | Err _ =>
      obtain ⟨t2, ht2, hd⟩ := bind_eq_ok hd
      obtain ⟨self2, hj, hd⟩ := bind_eq_ok hd
      obtain ⟨_, _, hd⟩ := bind_eq_ok hd
      cases (Prod.mk.inj (Result.ok_injective hd)).2
      obtain ⟨hokR, hlwR, hinstR, -, -, hcnR, hcmR, hclR⟩ := terms_retire_ok h1.store h1.levels h1.inst ht2
      have h2 : SettleFrame self1 { self1 with t := t2 } :=
        SettleFrame.ofTerms hnt1 rfl rfl rfl rfl hokR hlwR hinstR hcnR hclR
          (terms_retire_map_flat ht2) hcmR
      unfold parse.Input.join_abandoned at hj
      obtain ⟨iter, _, hj⟩ := bind_eq_ok hj
      exact (h1.trans h2).trans (join_abandoned_loop_frame iter _ _ hokR hlwR hinstR hnt1 hj)
    | Ok _ =>
      obtain ⟨d1, _, hd⟩ := bind_eq_ok hd
      exact h1.trans (ih it1 self1 b wk1 d1 r h1.store h1.levels h1.inst hnt1 hd)

/-- Dispatching the queued jobs is a settlement step on either verdict. -/
theorem submit_jobs_frame (hArc : ArcGetMutLaw) {a b : parse.Input} {sb : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hok : StoreOK a.t.u.levels a.t.scope) (hlw : LevelArenaWF a.t.u.levels) (hinst : InstOK a.t)
    (hnt : FlushNameTablesOK a.env) (h : parse.Input.submit_jobs a sb = Result.ok (r, b)) :
    SettleFrame a b ∧ FlushNameTablesOK b.env := by
  unfold parse.Input.submit_jobs at h
  obtain ⟨tFrz, htFrz, h⟩ := bind_eq_ok h
  obtain ⟨hokF, hlwF, hinstF, hcnF, hcmF, hclF, _, _, _, _, _⟩ :=
    terms_freeze_ok hok hlw hinst (fun x o back hx => hArc x o back hx) htFrz
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, alloc.sync.Arc.clone, bind_ok] at h
  obtain ⟨⟨_, dg⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, dg1, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨_, _⟩, eSnap⟩, hSnap, h⟩ := bind_eq_ok h
  obtain ⟨hdS, hnmS, hniS, hccS, hwnS, hwkS, hlnS, hlkS, hcnES, hckES, _⟩ :=
    snapshot_for_checking_framing hnt.1 hnt.2.1 (fun x o back hx => hArc x o back hx) hSnap
  have hntS := flushNameTablesOK_of_cells_eq hnt hnmS hwnS hwkS hlnS hlkS hcnES hckES
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨self1, dispRes⟩, hD, h⟩ := bind_eq_ok h
  have h0 : ∀ jb, SettleFrame a { a with t := tFrz, env := eSnap, jobs := jb, dep_graph := dg1 } := fun _ =>
    ⟨rfl, rfl, rfl, hokF, hlwF, hinstF, hcnF, hclF, terms_freeze_map_flat hArc htFrz,
      ⟨by rw [hdS], by rw [hdS], by rw [hnmS], by rw [hnmS], by rw [hniS], by rw [hniS],
        arenaVals_eq_of_cells hnt.1 hwnS hcnES, arenaVals_eq_of_cells hnt.2.1 hwkS hckES⟩, hccS, hwnS, hwkS, hcmF⟩
  have hS1 : SettleFrame a self1 := by
    split at hD
    · obtain ⟨⟨_, self2⟩, hD1, hD2⟩ := bind_eq_ok hD
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hD2)
      unfold parse.Input.dispatch at hD1
      exact (h0 _).trans (dispatch_loop_frame _ _ _ _ _ _ _ _ hokF hlwF hinstF hntS hD1)
    · obtain ⟨_, _, hD⟩ := bind_eq_ok hD
      obtain ⟨_, _, hD⟩ := bind_eq_ok hD
      obtain ⟨⟨_, self2⟩, hD1, hD2⟩ := bind_eq_ok hD
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hD2)
      unfold parse.Input.dispatch at hD1
      exact (h0 _).trans (dispatch_loop_frame _ _ _ _ _ _ _ _ hokF hlwF hinstF hntS hD1)
  have hntS1 : FlushNameTablesOK self1.env := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hE, -, hwN, hwK, _⟩ := hS1
    exact FlushNameTablesOK.agree hnt hE hwN hwK
  cases dispRes with
  | Err _ =>
    obtain ⟨self2, hrel, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).2
    obtain ⟨hR, hntR⟩ := release_batch_frame hS1.store hS1.levels hS1.inst hntS1 hrel
    exact ⟨hS1.trans hR, hntR⟩
  | Ok _ =>
    cases (Prod.mk.inj (Result.ok_injective h)).2
    exact ⟨⟨hS1.views, hS1.root, hS1.fingerprints, hS1.store, hS1.levels, hS1.inst, hS1.nodes, hS1.levelCells,
      hS1.map, hS1.env, hS1.cache, hS1.namesWF, hS1.keysWF, hS1.metaCells⟩, hntS1⟩

/-! ### Finish, submit and flush -/

/-- Every returned `finish` is a settlement step followed by the import of its verdict's diagnostic, with the poison bit restored. -/
theorem finish_pre (hArc : ArcGetMutLaw) {a out : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hok : StoreOK a.t.u.levels a.t.scope) (hlw : LevelArenaWF a.t.u.levels) (hinst : InstOK a.t)
    (hnt : FlushNameTablesOK a.env) (h : parse.Input.finish a = Result.ok (r, out)) :
    ∃ (mid : parse.Input) (verdict : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      SettleFrame a mid ∧ FlushNameTablesOK mid.env ∧
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure verdict mid.t =
        Result.ok (r, out.t) ∧
      out.env = mid.env ∧ out.views = mid.views ∧ out.root = mid.root ∧ out.fingerprints = mid.fingerprints := by
  unfold parse.Input.finish at h
  simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨r1, self1⟩, hset, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨mid, verdict, hf, hnt', hme, heq⟩ :=
    settle_batch_pre hArc (a := { a with transaction_failed := true }) hok hlw hinst hnt hset
  refine ⟨mid, verdict, ⟨hf.views, hf.root, hf.fingerprints, hf.store, hf.levels, hf.inst, hf.nodes,
    hf.levelCells, hf.map, hf.env, hf.cache, hf.namesWF, hf.keysWF, hf.metaCells⟩, hnt', hme, ?_⟩
  exact ⟨by change self1.env = _; rw [heq], by change self1.views = _; rw [heq], by change self1.root = _; rw [heq],
    by change self1.fingerprints = _; rw [heq]⟩

/-- The core after every returned `finish`, given the two equations of the settlement's `map_err` specialization: an `Ok` verdict keeps the terms, an `Err` verdict imports its diagnostic. -/
theorem InputCore.finish (hArc : ArcGetMutLaw)
    (hOk : ∀ (x : Unit) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (.Ok x) t = Result.ok (.Ok x, t))
    (hErr : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (T0 := Unit) (.Err e) t = (do
        let (e', t') ← error.ErrorDiagnostic.import e t
        Result.ok (.Err e', t')))
    {a out : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} {k : Nat} (hc : InputCore a rows k)
    (h : parse.Input.finish a = Result.ok (r, out)) : InputCore out rows k := by
  obtain ⟨mid, verdict, hf, -, hme, he, hv, hr, hfp⟩ :=
    finish_pre hArc hc.store hc.levels hc.inst hc.keys.tables.flush h
  have hm := hc.settle hf
  cases verdict with
  | Ok x =>
    rw [hOk] at hme
    exact hm.congr he (Prod.mk.inj (Result.ok_injective hme)).2.symm hv hr hfp
  | Err e =>
    rw [hErr] at hme
    obtain ⟨⟨e', t'⟩, himp, hme⟩ := bind_eq_ok hme
    have ht : out.t = t' := (Prod.mk.inj (Result.ok_injective hme)).2.symm
    exact (hm.importDiag hArc himp).1.congr he ht hv hr hfp

theorem input_submit_preserves (P : parse.Input → Prop)
    (finish : ∀ {a b verdict}, P a → parse.Input.finish a = Result.ok (verdict, b) → P b)
    (jobs : ∀ {a b budget verdict}, P a → parse.Input.submit_jobs a budget = Result.ok (verdict, b) → P b)
    (poison : ∀ {a}, P a → ∀ value, P { a with transaction_failed := value })
    {a out : parse.Input} {budget : Usize} {verdict : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hc : P a) (h : parse.Input.submit a budget = Result.ok (verdict, out)) : P out := by
  unfold parse.Input.submit at h
  obtain ⟨⟨r0, self1⟩, hfin, h⟩ := bind_eq_ok h
  have h1 := finish hc hfin
  cases r0 with
  | Err _ =>
    cases (Prod.mk.inj (Result.ok_injective h)).2
    exact h1
  | Ok _ =>
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    split at h
    · cases (Prod.mk.inj (Result.ok_injective h)).2
      exact h1
    · simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨⟨r1, self2⟩, hsj, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).2
      exact poison (jobs (poison h1 true) hsj) self1.transaction_failed

theorem input_flush_preserves (P : parse.Input → Prop)
    (finish : ∀ {a b verdict}, P a → parse.Input.finish a = Result.ok (verdict, b) → P b)
    (submit : ∀ {a b budget verdict}, P a → parse.Input.submit a budget = Result.ok (verdict, b) → P b)
    (poison : ∀ {a}, P a → ∀ value, P { a with transaction_failed := value })
    {a out : parse.Input} {verdict : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hc : P a) (h : parse.Input.flush a = Result.ok (verdict, out)) : P out := by
  unfold parse.Input.flush at h
  obtain ⟨rdy, _, h⟩ := bind_eq_ok h
  cases rdy with
  | Err _ =>
    cases (Prod.mk.inj (Result.ok_injective h)).2
    exact hc
  | Ok _ =>
    obtain ⟨sb, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, self1⟩, hsub, h⟩ := bind_eq_ok h
    have h1 := submit hc hsub
    obtain ⟨⟨r2, c⟩, hthen, h⟩ := bind_eq_ok h
    have h2 : P c := by
      unfold core.result.Result.and_thenTupleErrorDiagnosticTupleflushclosure at hthen
      obtain ⟨⟨r3, b, back⟩, hm, hthen⟩ := bind_eq_ok hthen
      have hback : back = c := by
        cases b <;> exact (Prod.mk.inj (Result.ok_injective hthen)).2
      subst hback
      split at hm
      · obtain ⟨⟨r4, c4⟩, hcall, hm⟩ := bind_eq_ok hm
        cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hm)).2).2
        unfold parse.Input.flush.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at hcall
        obtain ⟨⟨r5, i5⟩, hfin, hcall⟩ := bind_eq_ok hcall
        cases (Prod.mk.inj (Result.ok_injective hcall)).2
        exact finish h1 hfin
      · cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hm)).2).2
        exact h1
    obtain ⟨result, _, h⟩ := bind_eq_ok h
    unfold parse.transaction.Input.transaction_result at h
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    split at h
    · cases (Prod.mk.inj (Result.ok_injective h)).2
      exact poison h2 true
    · cases (Prod.mk.inj (Result.ok_injective h)).2
      exact h2

/-- The core after every returned `submit`. -/
theorem InputCore.submit (hArc : ArcGetMutLaw)
    (hOk : ∀ (x : Unit) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (.Ok x) t = Result.ok (.Ok x, t))
    (hErr : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (T0 := Unit) (.Err e) t = (do
        let (e', t') ← error.ErrorDiagnostic.import e t
        Result.ok (.Err e', t')))
    {a out : parse.Input} {sb : Usize} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} {k : Nat} (hc : InputCore a rows k)
    (h : parse.Input.submit a sb = Result.ok (r, out)) : InputCore out rows k := by
  apply input_submit_preserves (P := fun input => InputCore input rows k) _ _ _ hc h
  · intro _ _ _ ready call
    exact ready.finish hArc hOk hErr call
  · intro _ _ _ _ ready call
    obtain ⟨frame, _⟩ := submit_jobs_frame hArc ready.store ready.levels ready.inst ready.keys.tables.flush call
    exact ready.settle frame
  · intro _ ready _
    exact ready.congr rfl rfl rfl rfl rfl

/-- The core after every returned flush. -/
theorem InputCore.flush (hArc : ArcGetMutLaw)
    (hOk : ∀ (x : Unit) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (.Ok x) t = Result.ok (.Ok x, t))
    (hErr : ∀ (e : error_ast.Error error.Diagnostic) (t : term.Terms),
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure (T0 := Unit) (.Err e) t = (do
        let (e', t') ← error.ErrorDiagnostic.import e t
        Result.ok (.Err e', t')))
    {a out : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} {k : Nat} (hc : InputCore a rows k)
    (h : parse.Input.flush a = Result.ok (r, out)) : InputCore out rows k := by
  apply input_flush_preserves (P := fun input => InputCore input rows k) _ _ _ hc h
  · intro _ _ _ ready call
    exact ready.finish hArc hOk hErr call
  · intro _ _ _ _ ready call
    exact ready.submit hArc hOk hErr call
  · intro _ ready _
    exact ready.congr rfl rfl rfl rfl rfl

end Layered.Session
