import Proof.Nbe.Contracts

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Nbe

/-! # World phases and reset boundaries

A store's evidence is relative to one declaration world. Within a phase the
world only grows (`WorldExtends`), and evidence replays (`CacheOK.replay`).
Temporary installation, replacement and rollback start a new phase: the world
of the new phase need not extend the old one, so no evidence carries over
except through a reset boundary, where the store's caches are emptied and the
ghost state restarts. The kernel has three:

- `inductive::add` and `inductive::generate_nested` (after restoring
  `input.env.decls` to the saved declarations) assign `Store::default()`;
- `quotient::add` and `builtins` start from `Store::default()`;
- the declaration loop calls `Store::clear` when the store outgrows its budget,
  then rewinds the scratch terms to the frozen base. `clear` keeps the native
  gate and the signatures, whose certificates depend only on declarations that
  survive the phase change.

Scratch terms and levels are store dependencies: a store whose values or
cache keys mention a term or level identity reads it through the world, so a
rewind that reclaims identities is a phase change. The kernel rewinds only
right after `clear`, when no store entry mentions a scratch identity. -/

/-- The caches a reset empties: every table and memo a reader returns from,
except the native gate and the signatures. -/
structure CachesEmpty (R : Rd) : Prop where
  types : ∀ v, Kernel.Model.FiniteMap.lookup R.s.types.contents v = none
  infer : ∀ k x, ¬ TableHas R.s.infer k x
  eval : ∀ k x, ¬ TableHas R.s.eval k x
  memos : ∀ (v : nbe.V) slot, R.s.vals.val[v.val]? = some slot →
    slot.dom = nbe.NONE ∧ slot.whnf = nbe.NONE ∧ slot.red = nbe.NONE
  equal : ∀ (i : Nat) (hi : i < 2) k, ¬ TableHas (R.s.equal.val[i]'(by simpa using hi)) k ()
  checked : ∀ k x, ¬ TableHas R.s.checked k x
  props : ∀ v, Kernel.Model.FiniteMap.lookup R.s.props.contents v = none
  constTypes : ∀ k, Kernel.Model.FiniteMap.lookup R.s.const_types.contents k = none
  unfolded : ∀ k, Kernel.Model.FiniteMap.lookup R.s.unfolded.contents k = none
  rules : ∀ k, Kernel.Model.FiniteMap.lookup R.s.rules.contents k = none
  consts : ∀ k x, ¬ TableHas R.s.consts k x
  literals : ∀ e, Kernel.Model.FiniteMap.lookup R.s.literals.contents e = none
  constInfer : ∀ k x, ¬ TableHas R.s.const_infer k x
  stringTypes : ∀ k, Kernel.Model.FiniteMap.lookup R.s.string_types.contents k = none
  levelEqs : ∀ k b, (k, b) ∉ R.s.level_eqs.contents.entries
  scopes : ∀ k, Kernel.Model.FiniteMap.lookup R.s.scopes.contents k = none
  sorts : ∀ l, Kernel.Model.FiniteMap.lookup R.s.sorts.contents l = none
  natIds : ∀ b, Kernel.Model.FiniteMap.lookup R.s.nat_ids.contents b = none
  vars : ∀ k x, ¬ TableHas R.s.vars k x
  heads : ∀ k x, ¬ TableHas R.s.heads k x
  apps : ∀ k x, ¬ TableHas R.s.apps k x
  projApps : ∀ k, Kernel.Model.FiniteMap.lookup R.s.proj_apps.contents k = none
  extended : ∀ k x, ¬ TableHas R.s.extended k x
  frameIds : ∀ k x, ¬ TableHas R.s.frame_ids k x
  pruned : ∀ (e : nbe.EnvId) node, R.s.envs.val[e.val]? = some node → node.pruned = nbe.ROOT
  substIds : ∀ k, Kernel.Model.FiniteMap.lookup R.s.subst_ids.contents k = none
  substLevels : ∀ k, Kernel.Model.FiniteMap.lookup R.s.subst_levels.contents k = none
  substLists : ∀ k, Kernel.Model.FiniteMap.lookup R.s.subst_lists.contents k = none
  imported : ∀ l, Kernel.Model.FiniteMap.lookup R.s.imported.contents l = none
  constLists : ∀ e, Kernel.Model.FiniteMap.lookup R.s.const_lists.contents e = none
  listIds : ∀ b l, Kernel.Model.FiniteMap.lookup R.s.list_ids.contents b = some l →
    R.s.lists.val[l.val]? = some b
  localIds : ∀ k, Kernel.Model.FiniteMap.lookup R.s.local_ids.contents k = none

/-- The certificates that survive `Store::clear`: the native gate and the
signatures, valid in the world of the new phase. -/
structure SurvivorsOK (W : World) (T : LocalTable) (R : Rd) : Prop where
  native : ∀ n, Kernel.Model.FiniteMap.lookup R.s.native.contents n = some true → W.authorized n
  signatures : ∀ n (sig : nbe.Signature) (i : Nat),
    Kernel.Model.FiniteMap.lookup R.s.signatures.contents n = some sig → i < 64 →
    (sig.argument_props.val.testBit i = true → Evidence W T .independent (.sigArg n i)) ∧
    (sig.absent.val.testBit i = true → AbsentArg W n i)

/-- **The local reset theorem.** A store whose caches are empty holds valid
cache evidence in every world in which its surviving certificates hold, for
every ghost state: nothing else is carried across the boundary. -/
theorem CacheOK.of_reset {W : World} {G : Ghost} {R : Rd} (he : CachesEmpty R)
    (hs : SurvivorsOK W G.locals R) : CacheOK W G R where
  types v t ht := by rw [he.types v] at ht; cases ht
  infer k t stamp ht := absurd ht (he.infer k _)
  eval k v ht := absurd ht (he.eval k _)
  domains v slot hs' hd := absurd (he.memos v slot hs').1 hd
  whnf v slot r hs' hm := by simp [Memo, (he.memos v slot hs').2.1] at hm
  red v slot r hs' hm := by simp [Memo, (he.memos v slot hs').2.2] at hm
  equal i hi k hk := absurd hk (he.equal i hi k)
  checked k t hk := absurd hk (he.checked k _)
  props v b hp := by rw [he.props v] at hp; cases hp
  constTypes n l t ht := by rw [he.constTypes _] at ht; cases ht
  unfolded n l t ht := by rw [he.unfolded _] at ht; cases ht
  rules recursor rhs l t ht := by rw [he.rules _] at ht; cases ht
  native := hs.native
  signatures := hs.signatures
  consts k v hk := absurd hk (he.consts k _)
  literals e v hl := by rw [he.literals e] at hl; cases hl
  constInfer k t l c hk := absurd hk (he.constInfer k _)
  stringTypes e sc t hst := by rw [he.stringTypes _] at hst; cases hst
  levelEqs := fun key answer hk => absurd hk (he.levelEqs key answer)
  scopes ps u p s hsc := by rw [he.scopes _] at hsc; cases hsc
  sorts l v hl := by rw [he.sorts l] at hl; cases hl
  natIds b v hb := by rw [he.natIds b] at hb; cases hb
  vars k v hk := absurd hk (he.vars k _)
  heads k v hk := absurd hk (he.heads k _)
  apps k v hk := absurd hk (he.apps k _)
  projApps f el v hp := by rw [he.projApps _] at hp; cases hp
  extended k e hk := absurd hk (he.extended k _)
  frameIds h f hk := absurd hk (he.frameIds h _)
  pruned e node hn hp := absurd (he.pruned e node hn) hp
  substIds n l s hsi := by rw [he.substIds _] at hsi; cases hsi
  substLevels s l r hl := by rw [he.substLevels _] at hl; cases hl
  substLists s l r hl := by rw [he.substLists _] at hl; cases hl
  imported l r hl := by rw [he.imported l] at hl; cases hl
  constLists e l hl := by rw [he.constLists e] at hl; cases hl
  listIds := he.listIds
  localIds c i ty value v hl := by rw [he.localIds _] at hl; cases hl

/-- Surviving certificates replay in a later world. -/
theorem SurvivorsOK.replay {W W' T R} (hx : WorldExtends W W') (hc : W.Closed)
    (h : SurvivorsOK W T R) : SurvivorsOK W' T R :=
  ⟨fun n hn => hx.authorized n (h.native n hn),
    fun n sig i hs hi => ⟨fun hb => ((h.signatures n sig i hs hi).1 hb).replay hx hc,
      fun hb => hx.absentArg ((h.signatures n sig i hs hi).2 hb)⟩⟩

/-- The certificates the next phase's world must support for `Store::clear`'s
survivors: the native gate holds where it held, and every recorded signature
bit's declaration evidence holds. A declaration whose package and type are the
same in both worlds supports them; the native package and the signature
package discharge this for the declaration loop's phase change. -/
def ClearCarries (W W' : World) : Prop :=
  (∀ n, W.authorized n → W'.authorized n) ∧
  (∀ T n i, Evidence W T .independent (.sigArg n i) → Evidence W' T .independent (.sigArg n i)) ∧
  (∀ n i, AbsentArg W n i → AbsentArg W' n i)

/-- Native and signature certificates carry through an append-only world change. -/
theorem ClearCarries.of_worldExtends {W W' : World} (hx : WorldExtends W W') (hc : W.Closed) :
    ClearCarries W W' :=
  ⟨hx.authorized, fun _ _ _ h => h.replay hx hc, fun _ _ h => hx.absentArg h⟩

/-- A reset in the same declaration world retains its surviving certificates. -/
theorem ClearCarries.refl (W : World) : ClearCarries W W :=
  ⟨fun _ h => h, fun _ _ _ h => h, fun _ _ h => h⟩

/-- Surviving certificates carry across successive phase boundaries. -/
theorem ClearCarries.trans {W W' W'' : World} (h : ClearCarries W W') (h' : ClearCarries W' W'') :
    ClearCarries W W'' :=
  ⟨fun n hn => h'.1 n (h.1 n hn), fun T n i hi => h'.2.1 T n i (h.2.1 T n i hi),
    fun n i hi => h'.2.2 n i (h.2.2 n i hi)⟩

theorem SurvivorsOK.carry {W W' T R} (hc : ClearCarries W W') (h : SurvivorsOK W T R) :
    SurvivorsOK W' T R :=
  ⟨fun n hn => hc.1 n (h.native n hn),
    fun n sig i hs hi => ⟨fun hb => hc.2.1 T n i ((h.signatures n sig i hs hi).1 hb),
      fun hb => hc.2.2 n i ((h.signatures n sig i hs hi).2 hb)⟩⟩

/-! ## The reset theorems of the installer packages

Stated here, proved by the packages that own the generated functions. -/

/-- `Store::default()` has empty caches and survivors, and its initial entries
(the unused value, the empty spine, the root environment and the empty level
list) are coherent with the all-independent handle origins. -/
def DefaultStoreSpec : Prop :=
  ∀ s, nbe.Store.Insts.CoreDefaultDefault.default = ok s → ∀ (names : verified_arena.Arena env.NameKey)
    (environment : env.Environment) (W : World), CachesEmpty ⟨names, s, environment⟩ ∧ (∀ n, Kernel.Model.FiniteMap.lookup s.native.contents n = none) ∧
      (∀ n, Kernel.Model.FiniteMap.lookup s.signatures.contents n = none) ∧ s.context = 0#u32 ∧
      HandlesOK W ⟨fun _ => .independent, fun _ => .independent, fun _ => .independent⟩ ⟨names, s, environment⟩ ∧
      ExtendedOK ⟨names, s, environment⟩

/-- A zero-length table has no occupied slot, so skipping its clear is sound. -/
def TableClearable {α : Type} (t : table.Table α) : Prop :=
  t.len = 0#usize → ∀ k x, ¬ TableHas t k x

/-- The table consistency used by the store reset. Hash maps and vectors are cleared unconditionally. -/
structure StoreClearable (s : nbe.Store) : Prop where
  infer : TableClearable s.infer
  eval : TableClearable s.eval
  equal : ∀ (i : Nat) (hi : i < 2), TableClearable (s.equal.val[i]'(by simpa using hi))
  checked : TableClearable s.checked
  consts : TableClearable s.consts
  constInfer : TableClearable s.const_infer
  vars : TableClearable s.vars
  heads : TableClearable s.heads
  apps : TableClearable s.apps
  extended : TableClearable s.extended
  frameIds : TableClearable s.frame_ids

/-- Empty caches satisfy the table consistency required by a later reset. -/
theorem CachesEmpty.clearable {R : Rd} (h : CachesEmpty R) : StoreClearable R.s :=
  ⟨fun _ => h.infer, fun _ => h.eval, fun i hi _ k x => by cases x; exact h.equal i hi k,
    fun _ => h.checked, fun _ => h.consts, fun _ => h.constInfer,
    fun _ => h.vars, fun _ => h.heads, fun _ => h.apps,
    fun _ => h.extended, fun _ => h.frameIds⟩

/-- `Store::clear` empties the caches and keeps the native gate and the
signatures exactly, for source tables whose zero lengths exclude occupied slots. -/
def StoreClearSpec : Prop :=
  ∀ s s', StoreClearable s → nbe.Store.clear s = ok s' → ∀ (names : verified_arena.Arena env.NameKey) (environment : env.Environment) (W : World),
    CachesEmpty ⟨names, s', environment⟩ ∧ s'.native = s.native ∧ s'.signatures = s.signatures ∧
      s'.context = 0#u32 ∧
      HandlesOK W ⟨fun _ => .independent, fun _ => .independent, fun _ => .independent⟩ ⟨names, s', environment⟩ ∧
      ExtendedOK ⟨names, s', environment⟩

/-- **Reset at `generate_nested`.** After restoring the saved declarations and
assigning `Store::default()`, every engine the restored block's redeclaration
creates starts from the invariant in the restored world: the nested phase's
evidence is discarded, not replayed. With `DefaultStoreSpec` this reduces to
establishing `WorldMatches` for the restored environment. -/
def GenerateNestedReset : Prop :=
  DefaultStoreSpec →
    ∀ (W : World) (names : verified_arena.Arena env.NameKey) (environment : env.Environment) (s : nbe.Store),
      nbe.Store.Insts.CoreDefaultDefault.default = ok s →
      ∀ G : Ghost, G.handles = ⟨fun _ => .independent, fun _ => .independent, fun _ => .independent⟩ →
        CacheOK W G ⟨names, s, environment⟩ ∧ HandlesOK W G.handles ⟨names, s, environment⟩

/-- The local half of `GenerateNestedReset`: given `DefaultStoreSpec`, the
default store's evidence holds in every world for the initial ghost handles. -/
theorem generateNested_reset : GenerateNestedReset := by
  intro hdef W names environment s hs G hG
  obtain ⟨he, hn, hsig, -, hh, -⟩ := hdef s hs names environment W
  refine ⟨CacheOK.of_reset he ⟨fun n h => ?_, fun n sig i h => ?_⟩, hG ▸ hh⟩
  · rw [hn n] at h; cases h
  · rw [hsig n] at h; cases h

/-- **Rewind after clear.** The declaration loop's scratch rewind follows
`Store::clear`; the cleared store's evidence holds in the rewound world given
the survivors' carried certificates, since a cleared store holds no entry that
reads a scratch term or level. -/
theorem clear_then_rewind {W W' : World} {G : Ghost} {names environment s s'} (hclear : StoreClearSpec)
    (hready : StoreClearable s) (h : nbe.Store.clear s = ok s') (hsurv : SurvivorsOK W G.locals ⟨names, s, environment⟩)
    (hcarry : ClearCarries W W') : CacheOK W' G ⟨names, s', environment⟩ := by
  obtain ⟨he, hnat, hsig, -, -, -⟩ := hclear s s' hready h names environment W'
  refine CacheOK.of_reset he (SurvivorsOK.carry hcarry ?_)
  exact ⟨fun n hn => hsurv.native n (by simpa [hnat] using hn),
    fun n sig i hs hi => hsurv.signatures n sig i (by simpa [hsig] using hs) hi⟩

end Kernel.Proof.Nbe
