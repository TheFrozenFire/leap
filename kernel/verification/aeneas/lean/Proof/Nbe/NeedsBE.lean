import Proof.Nbe.Contracts
import Proof.Terms.IndexBound
import Proof.Nbe.ReductionSpines

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Nbe.NeedsBE

/-- World coverage gives an exact reading for every occupied source universe handle. -/
theorem world_level_of_occupied {W names en j node}
    (hm : StructuralWorldMatches W names en)
    (hn : (Spec.arenaData en.t.u.levels)[j.val]? = some node) :
    ∃ u, Spec.LevelReads names en.t.u.levels j u ∧
      W.level j = some (fun φ => ConLeche.Level.eval φ u) := by
  obtain ⟨u, hu, hW⟩ := hm.levelsComplete j node hn
  exact ⟨u, hm.nameKeys.symm ▸ hu, hW⟩

open Classical in
/-- The source universe arena interpreted at every assignment. -/
noncomputable def sourceLevels (en : nbe.Engine) (j : U32) : Option Lvl :=
  if h : ∃ u, Spec.LevelReads en.env.name_keys en.t.u.levels j u then
    some (fun φ => ConLeche.Level.eval φ h.choose)
  else none

/-- The universe package's world-construction obligation: the world's source
level map is the interpretation of the engine's source universe arena. -/
def WorldLevelConstruction (W : World) (en : nbe.Engine) : Prop :=
  W.level = sourceLevels en

/-- World construction from source readings establishes level coverage. -/
theorem levelsComplete_of_construction {W en}
    (hw : Levels.UniversesWF en.env.name_keys en.t.u)
    (hc : WorldLevelConstruction W en) : LevelsComplete W en := by
  intro j node hn
  obtain ⟨u, hu⟩ := hw.reads j node hn
  refine ⟨u, hu, ?_⟩
  rw [hc]
  have hex : ∃ u, Spec.LevelReads en.env.name_keys en.t.u.levels j u := ⟨u, hu⟩
  simp only [sourceLevels, dite_eq_left hex]
  rw [hu.functional hex.choose_spec]

/-- Store construction obligation for interning a natural literal. -/
def NatSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self n v self', nbe.Engine.nat self n = ok (v, self') → ∀ G Δ,
    Inv W G Δ names self → EnginePost W names G Δ self (.Ok v, self')
      (fun _ G' R r => ReadsVal R r (.nat n.val) ∧ G'.handles.val r = .independent)

/-- Store construction obligation for extending a neutral by an elimination. -/
def NeutralAppSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self f elim v self', nbe.Engine.neutral_app self f elim = ok (v, self') →
    ∀ G Δ h es ce o, Inv W G Δ names self →
      ReadsVal (Rd.ofEngine names self) f (.neutral h es) →
      Reads (Rd.ofEngine names self) .elim elim ce → o.Allows Δ →
      (G.handles.val f).Refines o →
      (∀ a, elim = .App a → (G.handles.val a).Refines o) →
      EnginePost W names G Δ self (.Ok v, self')
        (fun _ G' R r => ReadsVal R r (.neutral h (es ++ [ce])) ∧ (G'.handles.val r).Refines o)

/-- Spine storage obligation: metadata and argument enumeration agree with the represented spine. -/
structure SpineViewSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop where
  projections : ∀ {G Δ self view sp es b}, Inv W G Δ names self →
    nbe.Engine.view self = ok view → Reads (Rd.ofEngine names self) .spine sp es →
    nbe.View.has_projections view sp = ok b → (b = false ↔ NoProj es)
  length : ∀ {G Δ self view sp es len}, Inv W G Δ names self →
    nbe.Engine.view self = ok view → Reads (Rd.ofEngine names self) .spine sp es →
    nbe.View.spine_len view sp = ok len → len.val = es.length
  args : ∀ {G Δ self view sp es args}, Inv W G Δ names self →
    nbe.Engine.view self = ok view → Reads (Rd.ofEngine names self) .spine sp es →
    nbe.View.args view sp = ok args → ∃ xs, es = appElims xs ∧
      List.Forall₂ (ReadsVal (Rd.ofEngine names self)) args.data.val xs ∧
      (∀ v ∈ args.data.val, (G.handles.val v).Refines (G.handles.spine sp))

/-- Reader obligation: every parsed term is free of term-level locals. -/
def ReaderTermsScoped (W : World) (parsed : List U32) : Prop :=
  ∀ e ∈ parsed, ¬ HasFree W e

/-- Parsed terms satisfy the evaluator's scoping input in every frame. -/
theorem reader_term_scoped {W parsed count e} (h : ReaderTermsScoped W parsed)
    (he : e ∈ parsed) : TermScoped W count e :=
  TermScoped.of_no_free (h e he)

/-- Installer obligation: checker-built terms use only its own local declarations. -/
def InstallerTermsScoped (W : World) (locals : List (U32 × Option U32))
    (built : List U32) : Prop :=
  ∀ e ∈ built, TermScoped W locals.length e

/-- Terms-package obligation: the free-local metadata detects exactly the world's free nodes. -/
def FreeMetadataSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ {G Δ self view e count}, Inv W G Δ names self →
    nbe.Engine.view self = ok view → nbe.View.free view e = ok count →
    (0 < count.val ↔ HasFree W e)

/-- Environment-pruning obligation: the key preserves exactly what its term observes. -/
def KeyEnvSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self env e out, nbe.Engine.key_env self env e = ok out → ∀ G Δ σ,
    Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
    σ.Below Δ.depth → G.UsableEnv Δ env →
    EnginePost W names G Δ self out (fun _ G' R key =>
      ∃ τ, EnvRep R key τ ∧ (∀ k, σ.Below k → τ.Below k) ∧
        (G'.handles.env key).Refines (G.handles.env env) ∧ Agree W e τ σ)

/-- Store construction obligation for named constants at represented universe arguments. -/
def NamedSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self n (levels : Slice U32) v self', nbe.Engine.named self n levels = ok (v, self') →
    ∀ G Δ us, Inv W G Δ names self → (∃ nm, Spec.CNameReads self.env n nm) →
      List.Forall₂ (Rd.ofEngine names self).LvlReads levels.val us →
      EnginePost W names G Δ self (.Ok v, self') (fun _ G' R r =>
        ∃ a, ReadsVal R r a ∧ Closed a ∧ G'.handles.val r = .independent ∧ W.Named n us a)

/-- Universe-store obligation: the reserved zero level denotes zero. -/
def ZeroLevelSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ {G Δ self}, Inv W G Δ names self → (Rd.ofEngine names self).LvlReads 0#u32 Lvl.zero

/-- The store's canonical zero level reads as zero. -/
theorem zeroLevel_spec (W : World) (names : verified_arena.Arena env.NameKey) : ZeroLevelSpec W names :=
  fun hi => ⟨.zero, hi.store.universes.zero_reads, rfl⟩

/-- String-model obligation: the initialized reverse iterator enumerates Unicode scalar values. -/
def StringIteratorSpec : Prop :=
  ∀ (text : alloc.sync.Arc String) str string chars iter,
    lift (alloc.sync.Arc.deref text) = ok string →
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref string = ok str →
    core.str.Str.chars str = ok chars →
    core.iter.traits.iterator.Iterator.rev.trait_default
      core.iter.traits.iterator.IteratorChars
      core.str.iter.Chars.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorChar chars = ok iter →
    RevCharsRead iter (alloc.sync.Arc.deref text).toList.reverse

/-- Environment pruning changes no locals, preserves prefix evidence, and drops only captured cells. -/
def KeyEnvPrefixSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self env e out, nbe.Engine.key_env self env e = ok out → ∀ G Δ σ,
    Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
    σ.Below Δ.depth → G.UsableEnv Δ env →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → σ.LocalPrefix W n →
      LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2) ∧
      ∀ key, out.1 = .Ok key → PrefixEnvReads W n (Rd.ofEngine names out.2) key

/-- Reader and installer entry points establish prefix evidence for stored locals and evaluation memos. -/
def EntryPrefixSpec (W : World) (names : verified_arena.Arena env.NameKey)
    (self : nbe.Engine) : Prop := StorePrefixInv W (Rd.ofEngine names self)

/-- The term-store index bound on the evaluator world's node reading. -/
abbrev TermIndexBelowMax (W : World) : Prop := Terms.TermIndexBelowMax W.node

/-- Reachable source storage supplies the leaf-cache handle bound for its world reading. -/
theorem termIndexBelowMax_of_reachable {W : World} {env locals t}
    (hr : Terms.StoreReachable env locals t)
    (hn : W.node = fun e => (Spec.arenaData t.scope.nodes)[e.val]?) :
    TermIndexBelowMax W := by
  simpa only [TermIndexBelowMax, hn] using hr.termIndexBelowMax

/-- A frozen view of reachable storage supplies the leaf-cache handle bound. -/
theorem termIndexBelowMax_of_frozen {W : World} {env locals t frozen}
    (hr : Terms.StoreReachable env locals t) (hf : term.Terms.frozen t = ok frozen)
    (hn : W.node = fun e => (Spec.baseData (alloc.sync.Arc.deref frozen.nodes))[e.val]?) :
    TermIndexBelowMax W := by
  simpa only [TermIndexBelowMax, hn] using hr.frozen_termIndexBelowMax hf

/-- A store primitive preserves the engine invariant and creates no term-level locals. -/
def StoreOpPost (W : World) (names : verified_arena.Arena env.NameKey) (G : Ghost) (Δ : Ctx)
    (self : nbe.Engine) {α : Type} (v : α) (self' : nbe.Engine)
    (Q : Ctx → Ghost → Rd → α → Prop) : Prop :=
  EnginePost W names G Δ self (.Ok v, self') Q ∧ LocalFootprint 0 self self'

/-- Universe import reads a source sort level in the frozen world. -/
def ImportLevelSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self j l self', nbe.Engine.import_level self j = ok (l, self') → ∀ G Δ e,
    Inv W G Δ names self → W.node e = some (.Sort j) →
    StoreOpPost W names G Δ self l self' (fun _ _ R l =>
      ∃ u, W.level j = some u ∧ R.LvlReads l u)

/-- Universe substitution applies the environment's assignment substitution. -/
def SubstLevelSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self env l l' self', nbe.Engine.subst_level self env l = ok (l', self') → ∀ G Δ σ u,
    Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
    (Rd.ofEngine names self).LvlReads l u →
    StoreOpPost W names G Δ self l' self' (fun _ _ R l' => R.LvlReads l' (u.under σ))

/-- Sort interning returns an independent value at its represented universe. -/
def SortSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self l v self', nbe.Engine.sort self l = ok (v, self') → ∀ G Δ u,
    Inv W G Δ names self → (Rd.ofEngine names self).LvlReads l u →
    StoreOpPost W names G Δ self v self' (fun _ G' R v =>
      ReadsVal R v (.sort u) ∧ G'.handles.val v = .independent)

/-- Constant argument import reads the source constant's universe argument list. -/
def ConstLevelsSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self e l self', nbe.Engine.const_levels self e = ok (l, self') → ∀ G Δ n args,
    Inv W G Δ names self → W.node e = some (.Const n args) →
    StoreOpPost W names G Δ self l self' (fun _ _ R l =>
      ∃ us, W.args args = some us ∧ R.LvlsReads l us)

/-- Universe-list substitution applies the environment's assignment substitution levelwise. -/
def SubstListSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self env l l' self', nbe.Engine.subst_list self env l = ok (l', self') → ∀ G Δ σ us,
    Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
    (Rd.ofEngine names self).LvlsReads l us →
    StoreOpPost W names G Δ self l' self' (fun _ _ R l' => R.LvlsReads l' (us.map (·.under σ)))

/-- Constant interning returns an independent neutral with a class fitting the world. -/
def ConstantSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self n l v self', nbe.Engine.constant self n l = ok (v, self') → ∀ G Δ us,
    Inv W G Δ names self → (∃ nm, Spec.CNameReads self.env n nm) →
    (Rd.ofEngine names self).LvlsReads l us →
    StoreOpPost W names G Δ self v self' (fun _ G' R v =>
      ∃ c, W.ClassFits n c ∧ ReadsVal R v (.neutral (.const n us c) []) ∧
        G'.handles.val v = .independent)

/-- Literal interning returns an independent, rigid-closed literal under every environment. -/
def LiteralSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self e v self', nbe.Engine.literal self e = ok (v, self') → ∀ G Δ,
    Inv W G Δ names self → (∃ b, W.node e = some (.Nat b)) ∨ (∃ s, W.node e = some (.Str s)) →
    StoreOpPost W names G Δ self v self' (fun _ G' R v =>
      ∃ a, ReadsVal R v a ∧ Closed a ∧ G'.handles.val v = .independent ∧
        ∀ σ, Evidence W G'.locals .independent (.eval σ e a))

/-- The invariant supplies the generated spine readers and their argument origins. -/
theorem spineView_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    SpineViewSpec W names := by
  constructor
  · intro G Δ self view sp es b hi hv hr hb
    cases Result.ok_injective hv
    exact has_projections_spec hi.store.spines hr hb
  · intro G Δ self view sp es len hi hv hr hl
    cases Result.ok_injective hv
    exact spine_len_spec hi.store.spines hr hl
  · intro G Δ self view sp es args hi hv hr ha
    cases Result.ok_injective hv
    obtain ⟨xs, he, hs⟩ := args_spec hr ha
    exact ⟨xs, he, hs, args_origins hi.handles hr (.refl _) ha⟩

/-- The invariant's occupied-node bound reserves the largest source-term index. -/
theorem termIndexBelowMax_of_inv {W G Δ names en} (hi : Inv W G Δ names en) :
    TermIndexBelowMax W := by
  intro e node hn
  obtain ⟨locals, wf, _, _, source, bound⟩ := hi.termStore
  exact lt_of_lt_of_le (List.getElem?_eq_some_iff.mp (source e node hn)).1 bound

end Kernel.Proof.Nbe.NeedsBE
