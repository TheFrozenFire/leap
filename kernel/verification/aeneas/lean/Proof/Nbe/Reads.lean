import Proof.Nbe.Code
import Proof.Nbe.Judgments

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

open Kernel.Proof.Spec

/-- The name arena, store and declaration environment whose contents are read. -/
structure Rd where
  names : verified_arena.Arena env.NameKey
  s : nbe.Store
  environment : env.Environment

namespace Rd

/-- The value of slot `v`, without its memo fields. -/
def slotVal (R : Rd) (v : nbe.V) : Option nbe.Val := (R.s.vals.val[v.val]?).map (·.val)

/-- The fields of an environment node that lookup reads; its pruning memo is not one. -/
structure EnvCore where
  parent : nbe.EnvId
  value : nbe.V
  len : Std.U32
  subst : Std.U32
  frame : Std.U32

def envAt (R : Rd) (e : nbe.EnvId) : Option EnvCore :=
  (R.s.envs.val[e.val]?).map fun n => ⟨n.parent, n.value, n.len, n.subst, n.frame⟩

/-- A store level reads as its value at every assignment. -/
def LvlReads (R : Rd) (l : Std.U32) (u : Lvl) : Prop :=
  ∃ u', LevelReads R.names R.s.u.levels l u' ∧ u = fun φ => ConLeche.Level.eval φ u'

/-- An interned level list reads levelwise. -/
def LvlsReads (R : Rd) (l : nbe.List) (us : List Lvl) : Prop :=
  ∃ ls, R.s.lists.val[l.val]? = some ls ∧ List.Forall₂ R.LvlReads ls.val us

/-- A universe substitution record reads as the assignment it induces; a
substitution of mismatched arity is the identity, as `subst_level` makes it. -/
def SubstReads (R : Rd) (subst : Std.U32) (f : Assign → Assign) : Prop :=
  (subst = nbe.NONE ∧ f = id) ∨
  (subst ≠ nbe.NONE ∧ ∃ sb ps us, R.s.substs.val[subst.val]? = some sb ∧
    List.Forall₂ (fun p n => ∃ ln, NameReads R.names p ln ∧ n = ConLeche.Name.ofLeanName ln)
      (alloc.sync.Arc.deref sb.params).val ps ∧
    R.LvlsReads sb.levels us ∧
    f = if ps.length = us.length then substOf ps us else id)

/-- Literal `i` of the store's natural numbers reads as `n`. -/
def NatAt (R : Rd) (i : Std.U32) (n : Nat) : Prop :=
  ∃ b, R.s.nats.val[i.val]? = some b ∧ NatReads (alloc.sync.Arc.deref b) n

end Rd

/-- The number of set bits of `m` below bit `i`: a pruned frame's offset for variable `i`. -/
def bitsBelow (m i : Nat) : Nat := ((List.range i).filter (m.testBit ·)).length

/-- The value a pruned frame stores for variable `i`. -/
def frameValue (s : nbe.Store) (fr : nbe.Frame) (i : Nat) : Option nbe.V :=
  s.frame_values.val[fr.start.val + bitsBelow fr.mask.val i]?

/-- The kinds of store data that read as codes. -/
inductive RKind where
  | val | head | elim | spine | env

@[reducible] def RKind.Handle : RKind → Type
  | .val => nbe.V
  | .head => nbe.Head
  | .elim => nbe.Elim
  | .spine => Std.U32
  | .env => nbe.EnvId

@[reducible] def RKind.Code : RKind → Type
  | .val => CVal
  | .head => CHead
  | .elim => CElim
  | .spine => List CElim
  | .env => CEnv

/-- Ghost provenance indexed by runtime identities. It records the local
context of dependent readings without identifying equal structural codes
allocated in different contexts. -/
abbrev Origins := (k : RKind) → k.Handle → LocalOrigin

/-- Store data reads as codes, following values, captured environments and
spines, and ignoring memo fields. An environment reads as exactly the cells
lookup finds: a node's own value before its parent's cells, or a pruned
frame's values at the positions of its mask. -/
inductive Reads (R : Rd) : (k : RKind) → k.Handle → k.Code → Prop
  | neutral {v h sp ch es} : R.slotVal v = some (.Neutral h sp) →
      Reads R .head h ch → Reads R .spine sp es → Reads R .val v (.neutral ch es)
  | lam {v d env b σ} : R.slotVal v = some (.Lam d env b) →
      Reads R .env env σ → Reads R .val v (.lam d σ b)
  | pi {v d env b σ} : R.slotVal v = some (.Pi d env b) →
      Reads R .env env σ → Reads R .val v (.pi d σ b)
  | lamType {v dv env b d σ} : R.slotVal v = some (.LamType dv env b) →
      Reads R .val dv d → Reads R .env env σ → Reads R .val v (.lamType d σ b)
  | sort {v l u} : R.slotVal v = some (.Sort l) → R.LvlReads l u → Reads R .val v (.sort u)
  | nat {v i n} : R.slotVal v = some (.Nat i) → R.NatAt i n → Reads R .val v (.nat n)
  | str {v e} : R.slotVal v = some (.Str e) → Reads R .val v (.str e)
  | unused {v} : R.slotVal v = some .Unused → Reads R .val v .unused
  | rigid {k ty τ} : Reads R .val ty τ → Reads R .head (.Var k ty) (.rigid k.val τ)
  | loc {i info τ} : R.s.locals.val[i.val]? = some info → Reads R .val info.ty τ →
      Reads R .head (.Local i) (.loc i.val info.index.val τ info.value)
  | const {n l c us} : (∃ nm, CNameReads R.environment n nm) → R.LvlsReads l us → Reads R .head (.Const n l c) (.const n us c)
  | app {a ca} : Reads R .val a ca → Reads R .elim (.App a) (.app ca)
  | proj {n i} : (∃ nm, CNameReads R.environment n nm) → Reads R .elim (.Proj n i) (.proj n i.val)
  | nil : Reads R .spine 0#u32 []
  | snoc {sp node es e} : sp ≠ 0#u32 → R.s.spines.val[sp.val]? = some node →
      Reads R .spine node.prev es → Reads R .elim node.elim e → Reads R .spine sp (es ++ [e])
  | root {env node f} : R.envAt env = some node → node.frame = nbe.NONE →
      node.len = 0#u32 → R.SubstReads node.subst f → Reads R .env env (.mk f [])
  | cons {env node f g a cells} : R.envAt env = some node → node.frame = nbe.NONE →
      node.len.val = cells.length + 1 → R.SubstReads node.subst f →
      Reads R .val node.value a → Reads R .env node.parent (.mk g cells) →
      Reads R .env env (.mk f (some a :: cells))
  | frame {env node fr f cells} : R.envAt env = some node → node.frame ≠ nbe.NONE →
      R.s.frames.val[node.frame.val]? = some fr → fr.mask.val < 2 ^ node.len.val →
      R.SubstReads node.subst f → cells.length = node.len.val →
      (∀ i, i < cells.length → (cells[i]? = some none ↔ fr.mask.val.testBit i = false)) →
      (∀ i a, cells[i]? = some (some a) → (frameValue R.s fr i).isSome) →
      (∀ i a, cells[i]? = some (some a) → ∀ v, frameValue R.s fr i = some v → Reads R .val v a) →
      Reads R .env env (.mk f cells)

/-- A store value reads as code `a`. -/
abbrev ReadsVal (R : Rd) (v : nbe.V) (a : CVal) : Prop := Reads R .val v a

/-- A runtime environment represents a captured environment. -/
abbrev EnvRep (R : Rd) (env : nbe.EnvId) (σ : CEnv) : Prop := Reads R .env env σ

namespace Rd

theorem LvlReads.functional {R : Rd} {l u u'} (h : R.LvlReads l u) (h' : R.LvlReads l u') :
    u = u' := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  rw [LevelReads.functional ha hb]

theorem LvlsReads.functional {R : Rd} {l us us'} (h : R.LvlsReads l us)
    (h' : R.LvlsReads l us') : us = us' := by
  obtain ⟨ls, hl, hs⟩ := h
  obtain ⟨ls', hl', hs'⟩ := h'
  rw [hl] at hl'
  cases hl'
  exact forall₂_functional (r := R.LvlReads) (fun h h' => LvlReads.functional h h') hs hs'

theorem SubstReads.functional {R : Rd} {s f f'} (h : R.SubstReads s f)
    (h' : R.SubstReads s f') : f = f' := by
  rcases h with ⟨hs, rfl⟩ | ⟨hs, sb, ps, us, hsb, hps, hus, rfl⟩ <;>
    rcases h' with ⟨hs', rfl⟩ | ⟨hs', sb', ps', us', hsb', hps', hus', rfl⟩
  · rfl
  · exact absurd hs hs'
  · exact absurd hs' hs
  · rw [hsb] at hsb'
    cases hsb'
    have hp : ps = ps' := forall₂_functional (fun {a b c} h h' => by
      obtain ⟨n, hn, rfl⟩ := h
      obtain ⟨n', hn', rfl⟩ := h'
      rw [NameReads.functional hn hn']) hps hps'
    rw [hp, LvlsReads.functional hus hus']

theorem NatAt.functional {R : Rd} {i n n'} (h : R.NatAt i n) (h' : R.NatAt i n') : n = n' := by
  obtain ⟨b, hb, hn⟩ := h
  obtain ⟨b', hb', hn'⟩ := h'
  rw [hb] at hb'
  cases hb'
  exact NatReads.functional hn hn'

end Rd

/-- Two cell lists agreeing in length, in their absent positions and in their
present values are equal. -/
theorem cells_ext {cells cells' : List (Option CVal)} (hl : cells.length = cells'.length)
    (hn : ∀ i : Nat, i < cells.length → (cells[i]? = some none ↔ cells'[i]? = some none))
    (hv : ∀ (i : Nat) (a b : CVal), cells[i]? = some (some a) → cells'[i]? = some (some b) → a = b) :
    cells = cells' := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < cells.length
  · have hi' : i < cells'.length := hl ▸ hi
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi']
    rcases hc : cells[i] with _ | a <;> rcases hc' : cells'[i] with _ | b
    · rfl
    · have := (hn i hi).mp (by rw [List.getElem?_eq_getElem hi, hc])
      rw [List.getElem?_eq_getElem hi', hc'] at this
      cases this
    · have := (hn i hi).mpr (by rw [List.getElem?_eq_getElem hi', hc'])
      rw [List.getElem?_eq_getElem hi, hc] at this
      cases this
    · rw [hv i a b (by rw [List.getElem?_eq_getElem hi, hc]) (by rw [List.getElem?_eq_getElem hi', hc'])]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- A store handle reads as at most one code. -/
theorem Reads.functional {R : Rd} {k h a b} (ha : Reads R k h a) (hb : Reads R k h b) :
    a = b := by
  induction ha with
  | neutral hv _ _ ihh ihs =>
    cases hb with
    | neutral hv' hh hs =>
      rw [hv] at hv'; cases hv'; rw [ihh hh, ihs hs]
    | _ => simp_all
  | lam hv _ ih =>
    cases hb with
    | lam hv' he => rw [hv] at hv'; cases hv'; rw [ih he]
    | _ => simp_all
  | pi hv _ ih =>
    cases hb with
    | pi hv' he => rw [hv] at hv'; cases hv'; rw [ih he]
    | _ => simp_all
  | lamType hv _ _ ihd ihe =>
    cases hb with
    | lamType hv' hd he => rw [hv] at hv'; cases hv'; rw [ihd hd, ihe he]
    | _ => simp_all
  | sort hv hl =>
    cases hb with
    | sort hv' hl' => rw [hv] at hv'; cases hv'; rw [Rd.LvlReads.functional hl hl']
    | _ => simp_all
  | nat hv hn =>
    cases hb with
    | nat hv' hn' => rw [hv] at hv'; cases hv'; rw [Rd.NatAt.functional hn hn']
    | _ => simp_all
  | str hv =>
    cases hb with
    | str hv' => rw [hv] at hv'; cases hv'; rfl
    | _ => simp_all
  | unused hv =>
    cases hb with
    | unused hv' => rfl
    | _ => simp_all
  | rigid _ ih => cases hb with | rigid h => rw [ih h]
  | loc hi _ ih =>
    cases hb with
    | loc hi' h => rw [hi] at hi'; cases hi'; rw [ih h]
  | const _ hl => cases hb with | const _ hl' => rw [Rd.LvlsReads.functional hl hl']
  | app _ ih => cases hb with | app h => rw [ih h]
  | proj _ => cases hb; rfl
  | nil =>
    cases hb with
    | nil => rfl
    | snoc hsp => exact absurd rfl hsp
  | snoc hsp hn _ _ ihs ihe =>
    cases hb with
    | nil => exact absurd rfl hsp
    | snoc _ hn' hs he =>
      rw [hn] at hn'; cases hn'; rw [ihs hs, ihe he]
  | root he hf hl hs =>
    cases hb with
    | root he' _ _ hs' =>
      rw [he] at he'; cases he'; rw [Rd.SubstReads.functional hs hs']
    | cons he' _ hl' =>
      rw [he] at he'; cases he'; simp_all
    | frame he' hf' => rw [he] at he'; cases he'; exact absurd hf hf'
  | cons he hf hl hs _ _ iha ihp =>
    cases hb with
    | root he' _ hl' => rw [he] at he'; cases he'; simp_all
    | cons he' _ hl' hs' ha' hp' =>
      rw [he] at he'; cases he'
      have := ihp hp'
      simp only [CEnv.mk.injEq] at this
      rw [Rd.SubstReads.functional hs hs', iha ha', this.2]
    | frame he' hf' => rw [he] at he'; cases he'; exact absurd hf hf'
  | frame he hf hfr _ hs hl hn hsome _ ih =>
    cases hb with
    | root he' hf' => rw [he] at he'; cases he'; exact absurd hf' hf
    | cons he' hf' => rw [he] at he'; cases he'; exact absurd hf' hf
    | frame he' _ hfr' _ hs' hl' hn' _ hv' =>
      rw [he] at he'; cases he'
      rw [hfr] at hfr'; cases hfr'
      rw [Rd.SubstReads.functional hs hs']
      congr 1
      apply cells_ext (by rw [hl, hl'])
      · intro i hi
        rw [hn i hi, hn' i (by omega)]
      · intro i a b ha hb
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsome i a ha)
        exact ih i a ha v hv (hv' i b hb v hv)

/-- Append-only growth of the data a reading follows; memo fields may change. -/
structure StoreExtends (R R' : Rd) : Prop where
  names : ArenaExtends R.names R'.names
  levels : ArenaExtends R.s.u.levels R'.s.u.levels
  vals : ∀ v x, R.slotVal v = some x → R'.slotVal v = some x
  envs : ∀ e x, R.envAt e = some x → R'.envAt e = some x
  spines : ∀ (i : Nat) x, R.s.spines.val[i]? = some x → R'.s.spines.val[i]? = some x
  frames : ∀ (i : Nat) x, R.s.frames.val[i]? = some x → R'.s.frames.val[i]? = some x
  frame_values : ∀ (i : Nat) x, R.s.frame_values.val[i]? = some x →
    R'.s.frame_values.val[i]? = some x
  lists : ∀ (i : Nat) x, R.s.lists.val[i]? = some x → R'.s.lists.val[i]? = some x
  nats : ∀ (i : Nat) x, R.s.nats.val[i]? = some x → R'.s.nats.val[i]? = some x
  substs : ∀ (i : Nat) x, R.s.substs.val[i]? = some x → R'.s.substs.val[i]? = some x
  locals : ∀ (i : Nat) x, R.s.locals.val[i]? = some x → R'.s.locals.val[i]? = some x
  environmentNames : ArenaExtends R.environment.name_keys R'.environment.name_keys

theorem StoreExtends.refl (R : Rd) : StoreExtends R R :=
  ⟨ArenaExtends.refl _, ArenaExtends.refl _, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, .refl _⟩

theorem StoreExtends.trans {R R' R'' : Rd} (h : StoreExtends R R') (h' : StoreExtends R' R'') :
    StoreExtends R R'' :=
  ⟨h.names.trans h'.names, h.levels.trans h'.levels, fun _ _ x => h'.vals _ _ (h.vals _ _ x),
    fun _ _ x => h'.envs _ _ (h.envs _ _ x), fun _ _ x => h'.spines _ _ (h.spines _ _ x),
    fun _ _ x => h'.frames _ _ (h.frames _ _ x),
    fun _ _ x => h'.frame_values _ _ (h.frame_values _ _ x),
    fun _ _ x => h'.lists _ _ (h.lists _ _ x), fun _ _ x => h'.nats _ _ (h.nats _ _ x),
    fun _ _ x => h'.substs _ _ (h.substs _ _ x), fun _ _ x => h'.locals _ _ (h.locals _ _ x), h.environmentNames.trans h'.environmentNames⟩

theorem StoreExtends.lvl {R R' : Rd} (hx : StoreExtends R R') {l u} (h : R.LvlReads l u) :
    R'.LvlReads l u := by
  obtain ⟨u', hu, rfl⟩ := h
  exact ⟨u', hu.mono hx.names hx.levels, rfl⟩

theorem StoreExtends.lvls {R R' : Rd} (hx : StoreExtends R R') {l us} (h : R.LvlsReads l us) :
    R'.LvlsReads l us := by
  obtain ⟨ls, hl, hs⟩ := h
  exact ⟨ls, hx.lists _ _ hl, hs.imp fun _ _ h => hx.lvl h⟩

theorem StoreExtends.subst {R R' : Rd} (hx : StoreExtends R R') {s f} (h : R.SubstReads s f) :
    R'.SubstReads s f := by
  rcases h with h | ⟨hs, sb, ps, us, hsb, hps, hus, hf⟩
  · exact Or.inl h
  · refine Or.inr ⟨hs, sb, ps, us, hx.substs _ _ hsb, hps.imp ?_, hx.lvls hus, hf⟩
    rintro p n ⟨ln, hn, rfl⟩
    exact ⟨ln, hn.mono hx.names, rfl⟩

theorem StoreExtends.frameValue {R R' : Rd} (hx : StoreExtends R R') {fr i v}
    (h : frameValue R.s fr i = some v) : frameValue R'.s fr i = some v :=
  hx.frame_values _ _ h

/-- Structural names persist under reading-context growth. -/
theorem StoreExtends.cname {R R' : Rd} (hx : StoreExtends R R') {n nm}
    (h : CNameReads R.environment n nm) : CNameReads R'.environment n nm := by
  obtain ⟨ln, hn, rfl⟩ := h
  exact ⟨ln, hn.mono hx.environmentNames, rfl⟩

/-- Readings survive append-only growth and memo updates of the store. -/
theorem Reads.mono {R R' : Rd} (hx : StoreExtends R R') {k h a} (ha : Reads R k h a) :
    Reads R' k h a := by
  induction ha with
  | neutral hv _ _ ihh ihs => exact .neutral (hx.vals _ _ hv) ihh ihs
  | lam hv _ ih => exact .lam (hx.vals _ _ hv) ih
  | pi hv _ ih => exact .pi (hx.vals _ _ hv) ih
  | lamType hv _ _ ihd ihe => exact .lamType (hx.vals _ _ hv) ihd ihe
  | sort hv hl => exact .sort (hx.vals _ _ hv) (hx.lvl hl)
  | nat hv hn =>
    obtain ⟨b, hb, hn⟩ := hn
    exact .nat (hx.vals _ _ hv) ⟨b, hx.nats _ _ hb, hn⟩
  | str hv => exact .str (hx.vals _ _ hv)
  | unused hv => exact .unused (hx.vals _ _ hv)
  | rigid _ ih => exact .rigid ih
  | loc hi _ ih => exact .loc (hx.locals _ _ hi) ih
  | const hnm hl => exact .const (hnm.imp fun _ h => hx.cname h) (hx.lvls hl)
  | app _ ih => exact .app ih
  | proj hnm => exact .proj (hnm.imp fun _ h => hx.cname h)
  | nil => exact .nil
  | snoc hsp hn _ _ ihs ihe => exact .snoc hsp (hx.spines _ _ hn) ihs ihe
  | root he hf hl hs => exact .root (hx.envs _ _ he) hf hl (hx.subst hs)
  | cons he hf hl hs _ _ iha ihp => exact .cons (hx.envs _ _ he) hf hl (hx.subst hs) iha ihp
  | frame he hf hfr hm hs hl hn hsome _ ih =>
    refine .frame (hx.envs _ _ he) hf (hx.frames _ _ hfr) hm (hx.subst hs) hl hn ?_ ?_
    · intro i a ha
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsome i a ha)
      rw [hx.frameValue hv]; rfl
    · intro i a ha v hv
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome i a ha)
      rw [hx.frameValue hw] at hv
      cases hv
      exact ih i a ha _ hw

end Kernel.Proof.Nbe
