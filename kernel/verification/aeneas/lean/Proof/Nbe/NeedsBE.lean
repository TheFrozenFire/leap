import Proof.Nbe.Contracts

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Nbe.NeedsBE

/-- World coverage gives an exact reading for every occupied source universe handle. -/
theorem world_level_of_occupied {W names en j node}
    (hm : WorldMatches W names en)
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
        (G'.handles.env key).Refines (G.handles.env env) ∧ Agree W e τ σ ∧
        key.val < U32.max)

/-- Store construction obligation for named constants at represented universe arguments. -/
def NamedSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self n (levels : Slice U32) v self', nbe.Engine.named self n levels = ok (v, self') →
    ∀ G Δ us, Inv W G Δ names self →
      List.Forall₂ (Rd.ofEngine names self).LvlReads levels.val us →
      EnginePost W names G Δ self (.Ok v, self') (fun _ G' R r =>
        ∃ a, ReadsVal R r a ∧ Closed a ∧ G'.handles.val r = .independent ∧ W.Named n us a)

/-- Universe-store obligation: the reserved zero level denotes zero. -/
def ZeroLevelSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ {G Δ self}, Inv W G Δ names self → (Rd.ofEngine names self).LvlReads 0#u32 Lvl.zero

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

end Kernel.Proof.Nbe.NeedsBE
