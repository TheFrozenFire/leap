import Proof.Inductive.WorldClosure

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

mutual
/-- A code's expression handles denote occupied nodes of its world. -/
 def CVal.TermRoots (W : World) : CVal → Prop
  | .neutral h es => h.TermRoots W ∧ CElim.TermRootsAll W es
  | .lam d σ b | .pi d σ b => (W.node d).isSome ∧ σ.TermRoots W ∧ (W.node b).isSome
  | .lamType d σ b => d.TermRoots W ∧ σ.TermRoots W ∧ (W.node b).isSome
  | .str e => (W.node e).isSome
  | _ => True
 def CHead.TermRoots (W : World) : CHead → Prop
  | .rigid _ ty => ty.TermRoots W
  | .loc _ _ ty value => ty.TermRoots W ∧ ∀ e, value = some e → (W.node e).isSome
  | .const .. => True
 def CElim.TermRootsAll (W : World) : List CElim → Prop
  | [] => True
  | .app a :: es => a.TermRoots W ∧ CElim.TermRootsAll W es
  | .proj .. :: es => CElim.TermRootsAll W es
 def CEnv.TermRoots (W : World) : CEnv → Prop
  | .mk _ cells => CEnv.TermRootsCells W cells
 def CEnv.TermRootsCells (W : World) : List (Option CVal) → Prop
  | [] => True
  | none :: cs => CEnv.TermRootsCells W cs
  | some a :: cs => a.TermRoots W ∧ CEnv.TermRootsCells W cs
end

/-- A world's occupied terms retain their free-local occurrences under extension. -/
theorem WorldExtends.freeIn_back {W W'} (growth : WorldExtends W W') (closed : W.Closed)
    {e i} (read : FreeIn W' e i) (root : (W.node e).isSome) : FreeIn W e i := by
  induction read with
  | here node =>
    obtain ⟨n, old⟩ := Option.isSome_iff_exists.mp root
    rw [growth.node _ _ old] at node
    cases node
    exact .here old
  | sub node child sub ih =>
    obtain ⟨n, old⟩ := Option.isSome_iff_exists.mp root
    rw [growth.node _ _ old] at node
    cases node
    exact .sub old child (ih (closed _ _ old _ child))

/-- Free-local occurrences persist under world extension. -/
theorem WorldExtends.freeIn {W W'} (growth : WorldExtends W W') {e i}
    (read : FreeIn W e i) : FreeIn W' e i := by
  induction read with
  | here node => exact .here (growth.node _ _ node)
  | sub node child sub ih => exact .sub (growth.node _ _ node) child ih

/-- Local scoping of an occupied term survives appending syntax. -/
theorem TermScoped.replay {W W' n e} (bound : TermScoped W n e)
    (growth : WorldExtends W W') (closed : W.Closed) (root : (W.node e).isSome) :
    TermScoped W' n e := fun i occurs => bound i (growth.freeIn_back closed occurs root)

/-- A bound on a term in an extended world also bounds its source-world occurrences. -/
theorem TermScoped.source {W W' n e} (bound : TermScoped W' n e)
    (growth : WorldExtends W W') : TermScoped W n e :=
  fun i occurs => bound i (growth.freeIn occurs)

/-- A free-local dependency of an occupied term comes from its source world. -/
theorem WorldExtends.hasFree_back {W W'} (growth : WorldExtends W W') (closed : W.Closed)
    {e} (read : HasFree W' e) (root : (W.node e).isSome) : HasFree W e := by
  induction read with
  | free node =>
    obtain ⟨n, old⟩ := Option.isSome_iff_exists.mp root
    rw [growth.node _ _ old] at node
    cases node
    exact .free old
  | sub node child sub ih =>
    obtain ⟨n, old⟩ := Option.isSome_iff_exists.mp root
    rw [growth.node _ _ old] at node
    cases node
    exact .sub old child (ih (closed _ _ old _ child))

mutual
/-- Codes whose expression handles are occupied retain their local-prefix bound when syntax is appended. -/
theorem CVal.LocalPrefix.replay {W W' n} (growth : WorldExtends W W') (closed : W.Closed) :
    ∀ {a : CVal}, a.LocalPrefix W n → a.TermRoots W → a.LocalPrefix W' n
  | .neutral _ _, ⟨hh, hs⟩, ⟨rh, rs⟩ =>
    ⟨CHead.LocalPrefix.replay growth closed hh rh, CElim.LocalPrefixAll.replay growth closed hs rs⟩
  | .lam _ _ _, ⟨hd, hσ, hb⟩, ⟨rd, rσ, rb⟩ | .pi _ _ _, ⟨hd, hσ, hb⟩, ⟨rd, rσ, rb⟩ =>
    ⟨hd.replay growth closed rd, CEnv.LocalPrefix.replay growth closed hσ rσ, hb.replay growth closed rb⟩
  | .lamType _ _ _, ⟨hd, hσ, hb⟩, ⟨rd, rσ, rb⟩ =>
    ⟨CVal.LocalPrefix.replay growth closed hd rd, CEnv.LocalPrefix.replay growth closed hσ rσ,
      hb.replay growth closed rb⟩
  | .sort _, _, _ | .nat _, _, _ | .str _, _, _ | .unused, _, _ => trivial
 theorem CHead.LocalPrefix.replay {W W' n} (growth : WorldExtends W W') (closed : W.Closed) :
    ∀ {h : CHead}, h.LocalPrefix W n → h.TermRoots W → h.LocalPrefix W' n
  | .rigid _ _, h, r => CVal.LocalPrefix.replay growth closed h r
  | .loc _ _ _ _, ⟨hi, ht, hv⟩, ⟨rt, rv⟩ =>
    ⟨hi, CVal.LocalPrefix.replay growth closed ht rt, fun e he => (hv e he).replay growth closed (rv e he)⟩
  | .const .., _, _ => trivial
 theorem CElim.LocalPrefixAll.replay {W W' n} (growth : WorldExtends W W') (closed : W.Closed) :
    ∀ {es : List CElim}, CElim.LocalPrefixAll W n es → CElim.TermRootsAll W es → CElim.LocalPrefixAll W' n es
  | [], _, _ => trivial
  | .app _ :: _, ⟨ha, hs⟩, ⟨ra, rs⟩ =>
    ⟨CVal.LocalPrefix.replay growth closed ha ra, CElim.LocalPrefixAll.replay growth closed hs rs⟩
  | .proj .. :: es, hs, rs => CElim.LocalPrefixAll.replay (es := es) growth closed hs rs
 theorem CEnv.LocalPrefix.replay {W W' n} (growth : WorldExtends W W') (closed : W.Closed) :
    ∀ {σ : CEnv}, σ.LocalPrefix W n → σ.TermRoots W → σ.LocalPrefix W' n
  | .mk _ _, h, r => CEnv.LocalPrefixCells.replay growth closed h r
 theorem CEnv.LocalPrefixCells.replay {W W' n} (growth : WorldExtends W W') (closed : W.Closed) :
    ∀ {cells : List (Option CVal)}, CEnv.LocalPrefixCells W n cells → CEnv.TermRootsCells W cells →
      CEnv.LocalPrefixCells W' n cells
  | [], _, _ => trivial
  | none :: cs, h, r => CEnv.LocalPrefixCells.replay (cells := cs) growth closed h r
  | some _ :: _, ⟨ha, hs⟩, ⟨ra, rs⟩ =>
    ⟨CVal.LocalPrefix.replay growth closed ha ra, CEnv.LocalPrefixCells.replay growth closed hs rs⟩
end

/-- The expression handles directly stored in a value slot. -/
def SlotTermRoots (W : World) : nbe.Val → Prop
  | .Lam d _ b | .Pi d _ b => (W.node d).isSome ∧ (W.node b).isSome
  | .LamType _ _ b | .Str b => (W.node b).isSome
  | _ => True

/-- Store and frame expression references occupy source-world nodes. -/
structure TermRoots (W : World) (R : Rd) (Δ : Ctx) : Prop where
  slots : ∀ (v : nbe.V) (val : nbe.Val), R.slotVal v = some val → SlotTermRoots W val
  locals : ∀ (i : Nat) (info : nbe.LocalInfo), R.s.locals.val[i]? = some info →
    ∀ e, info.value = some e → (W.node e).isSome
  declarations : ∀ (i : Nat) (ty : U32) (value : Option U32), Δ.termLocals[i]? = some (ty, value) →
    (W.node ty).isSome ∧ ∀ e, value = some e → (W.node e).isSome

/-- Term-root occupancy of an elimination. -/
def CElim.TermRoots (W : World) : CElim → Prop
  | .app a => a.TermRoots W
  | .proj .. => True

/-- Root occupancy indexed by the representation being read. -/
def CodeTermRoots (W : World) : (k : RKind) → k.Code → Prop
  | .val => CVal.TermRoots W
  | .head => CHead.TermRoots W
  | .elim => CElim.TermRoots W
  | .spine => CElim.TermRootsAll W
  | .env => CEnv.TermRoots W

private theorem elim_roots_append {W} {es : List CElim} {e}
    (head : CElim.TermRootsAll W es) (last : e.TermRoots W) : CElim.TermRootsAll W (es ++ [e]) := by
  induction es with
  | nil => cases e with
    | app a => exact ⟨last, trivial⟩
    | proj n i => trivial
  | cons x xs ih => cases x <;> first | exact ⟨head.1, ih head.2⟩ | exact ih head

private theorem cells_roots_of_get {W} {cells : List (Option CVal)}
    (h : ∀ (i : Nat) (a : CVal), cells[i]? = some (some a) → a.TermRoots W) : CEnv.TermRootsCells W cells := by
  induction cells with
  | nil => trivial
  | cons c cs ih =>
    cases c with
    | none => exact ih (fun i a hi => h (i+1) a (by simpa only [List.getElem?_cons_succ] using hi))
    | some a => exact ⟨h 0 a rfl, ih (fun i a hi => h (i+1) a (by simpa only [List.getElem?_cons_succ] using hi))⟩

/-- Every represented code has occupied expression references when its store does. -/
theorem Reads.termRoots {W R Δ k handle code} (read : Reads R k handle code)
    (roots : TermRoots W R Δ) : CodeTermRoots W k code := by
  induction read with
  | neutral slot head spine ihh ihs => exact ⟨ihh, ihs⟩
  | lam slot env ih | pi slot env ih =>
    have raw := roots.slots _ _ slot
    exact ⟨raw.1, ih, raw.2⟩
  | lamType slot dom env ihd ihe => exact ⟨ihd, ihe, roots.slots _ _ slot⟩
  | sort => trivial
  | nat => trivial
  | unused => trivial
  | const => trivial
  | proj => trivial
  | nil => trivial
  | root => trivial
  | str slot => exact roots.slots _ _ slot
  | rigid read ih => exact ih
  | loc raw ty ih => exact ⟨ih, roots.locals _ _ raw⟩
  | app read ih => exact ih
  | snoc nz raw spine elim ihs ihe => exact elim_roots_append ihs ihe
  | cons raw frame len subst val env ihv ihe => exact ⟨ihv, ihe⟩
  | frame raw frame fr mask subst len holes available cells ih =>
    apply cells_roots_of_get
    intro i a hi
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (available i a hi)
    exact ih i a hi v hv

mutual
/-- Local-bounded bounds in an extended world bound the source occurrences too. -/
theorem CVal.LocalPrefix.source {W W' n} (growth : WorldExtends W W') :
    ∀ {a : CVal}, a.LocalPrefix W' n → a.LocalPrefix W n
  | .neutral _ _, ⟨hh, hs⟩ => ⟨CHead.LocalPrefix.source growth hh, CElim.LocalPrefixAll.source growth hs⟩
  | .lam _ _ _, ⟨hd, hσ, hb⟩ | .pi _ _ _, ⟨hd, hσ, hb⟩ =>
    ⟨hd.source growth, CEnv.LocalPrefix.source growth hσ, hb.source growth⟩
  | .lamType _ _ _, ⟨hd, hσ, hb⟩ =>
    ⟨CVal.LocalPrefix.source growth hd, CEnv.LocalPrefix.source growth hσ, hb.source growth⟩
  | .sort _, _ | .nat _, _ | .str _, _ | .unused, _ => trivial
 theorem CHead.LocalPrefix.source {W W' n} (growth : WorldExtends W W') :
    ∀ {h : CHead}, h.LocalPrefix W' n → h.LocalPrefix W n
  | .rigid _ _, h => CVal.LocalPrefix.source growth h
  | .loc _ _ _ _, ⟨hi, ht, hv⟩ =>
    ⟨hi, CVal.LocalPrefix.source growth ht, fun e he => (hv e he).source growth⟩
  | .const .., _ => trivial
 theorem CElim.LocalPrefixAll.source {W W' n} (growth : WorldExtends W W') :
    ∀ {es : List CElim}, CElim.LocalPrefixAll W' n es → CElim.LocalPrefixAll W n es
  | [], _ => trivial
  | .app _ :: _, ⟨ha, hs⟩ => ⟨CVal.LocalPrefix.source growth ha, CElim.LocalPrefixAll.source growth hs⟩
  | .proj .. :: es, hs => CElim.LocalPrefixAll.source (es := es) growth hs
 theorem CEnv.LocalPrefix.source {W W' n} (growth : WorldExtends W W') :
    ∀ {σ : CEnv}, σ.LocalPrefix W' n → σ.LocalPrefix W n
  | .mk _ _, h => CEnv.LocalPrefixCells.source growth h
 theorem CEnv.LocalPrefixCells.source {W W' n} (growth : WorldExtends W W') :
    ∀ {cells : List (Option CVal)}, CEnv.LocalPrefixCells W' n cells → CEnv.LocalPrefixCells W n cells
  | [], _ => trivial
  | none :: cs, h => CEnv.LocalPrefixCells.source (cells := cs) growth h
  | some _ :: _, ⟨ha, hs⟩ => ⟨CVal.LocalPrefix.source growth ha, CEnv.LocalPrefixCells.source growth hs⟩
end

/-- Occupied closure roots retain their local-origin constraints when syntax is appended. -/
theorem SlotOrigins.replay {W W' H R v val} (h : SlotOrigins W H R v val)
    (growth : WorldExtends W W') (closed : W.Closed) (roots : SlotTermRoots W val) :
    SlotOrigins W' H R v val := by
  cases val with
  | Lam d env b | Pi d env b =>
    exact ⟨h.1, h.2.1, fun hf => h.2.2 (hf.imp
      (fun hd => growth.hasFree_back closed hd roots.1)
      (fun hb => growth.hasFree_back closed hb roots.2))⟩
  | LamType d env b =>
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      fun hf => h.2.2.2.2 (growth.hasFree_back closed hf roots)⟩
  | _ => exact h

/-- Closure scoping at occupied roots persists in an extended world. -/
theorem SlotTermScoped.replay {W W' n val} (h : SlotTermScoped W n val)
    (growth : WorldExtends W W') (closed : W.Closed) (roots : SlotTermRoots W val) :
    SlotTermScoped W' n val := by
  cases val with
  | Lam d env b | Pi d env b => exact ⟨TermScoped.replay h.1 growth closed roots.1, TermScoped.replay h.2 growth closed roots.2⟩
  | LamType d env b => exact TermScoped.replay h growth closed roots
  | _ => trivial

/-- Occupied stored roots preserve coherent handle origins under appended syntax. -/
theorem HandlesOK.replay {W W' R Δ} {G : Ghost} (h : HandlesOK W G.handles R)
    (growth : WorldExtends W W') (closed : W.Closed) (roots : TermRoots W R Δ) :
    HandlesOK W' G.handles R := by
  refine ⟨?_, h.envs, h.spines, h.root, h.empty, h.localHeads⟩
  intro v slot raw
  apply (h.slots v slot raw).replay growth closed
  exact roots.slots _ _ (Option.map_eq_some_iff.mpr ⟨slot, raw, rfl⟩)

/-- Occupied frame declarations and closure roots preserve their term-local scoping. -/
theorem FrameTermScopes.replay {W W' R G Δ} (h : FrameTermScopes W G Δ R)
    (growth : WorldExtends W W') (closed : W.Closed) (roots : TermRoots W R Δ) :
    FrameTermScopes W' G Δ R := by
  refine ⟨?_, ?_, h.localHeads⟩
  · intro i ty value raw
    obtain ⟨ht, hv⟩ := h.declarations i ty value raw
    obtain ⟨rt, rv⟩ := roots.declarations i ty value raw
    exact ⟨ht.replay growth closed rt, fun e he => (hv e he).replay growth closed (rv e he)⟩
  · intro v val raw usable
    exact (h.closures v val raw usable).replay growth closed (roots.slots _ _ raw)

/-- Stored local-prefix evidence persists when all referenced expression roots are occupied. -/
theorem StorePrefixInv.replay {W W' R Δ} (h : StorePrefixInv W R)
    (growth : WorldExtends W W') (closed : W.Closed) (roots : TermRoots W R Δ) :
    StorePrefixInv W' R := by
  refine ⟨?_, ?_⟩
  · intro i info raw
    obtain ⟨a, read, bound, bounded, value⟩ := h.locals i info raw
    exact ⟨a, read, bound, bounded.replay growth closed (read.termRoots roots),
      fun e he => (value e he).replay growth closed (roots.locals i info raw e he)⟩
  · intro key v cached
    obtain ⟨env, e, σ, a, hk, hσ, ha, bounded⟩ := h.eval key v cached
    exact ⟨env, e, σ, a, hk, hσ, ha, fun n he hs =>
      (bounded n (he.source growth) (hs.source growth)).replay growth closed (ha.termRoots roots)⟩

/-- Occupied expression references persist when their world extends. -/
theorem TermRoots.replay {W W' R Δ} (roots : TermRoots W R Δ) (growth : WorldExtends W W') :
    TermRoots W' R Δ := by
  have keep : ∀ e, (W.node e).isSome → (W'.node e).isSome := by
    intro e he
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp he
    rw [growth.node _ _ hn]
    rfl
  refine ⟨?_, fun i info hi e he => keep e (roots.locals i info hi e he), ?_⟩
  · intro v val raw
    have h := roots.slots v val raw
    cases val with
    | Lam d env b | Pi d env b => exact ⟨keep d h.1, keep b h.2⟩
    | LamType d env b | Str b => exact keep b h
    | _ => trivial
  · intro i ty value hi
    obtain ⟨ht, hv⟩ := roots.declarations i ty value hi
    exact ⟨keep ty ht, fun e he => keep e (hv e he)⟩

/-- Store mutations preserve root occupancy when retained slots keep their value and every new reference has occupied syntax. -/
theorem TermRoots.transfer {W : World} {R R' : Rd} {Δ Δ' : Ctx} (roots : TermRoots W R Δ)
    (slots : ∀ (v : nbe.V) (val : nbe.Val), R'.slotVal v = some val → R.slotVal v = some val ∨ SlotTermRoots W val)
    (locals : ∀ (i : Nat) (info : nbe.LocalInfo), R'.s.locals.val[i]? = some info →
      (∃ j : Nat, R.s.locals.val[j]? = some info) ∨ ∀ e, info.value = some e → (W.node e).isSome)
    (declarations : ∀ (i : Nat) (ty : U32) (value : Option U32), Δ'.termLocals[i]? = some (ty, value) →
      (∃ j : Nat, Δ.termLocals[j]? = some (ty, value)) ∨
      (W.node ty).isSome ∧ ∀ e, value = some e → (W.node e).isSome) : TermRoots W R' Δ' := by
  refine ⟨?_, ?_, ?_⟩
  · intro v val raw
    rcases slots v val raw with old | fresh
    · exact roots.slots v val old
    · exact fresh
  · intro i info raw e value
    rcases locals i info raw with ⟨j, old⟩ | fresh
    · exact roots.locals j info old e value
    · exact fresh e value
  · intro i ty value raw
    rcases declarations i ty value raw with ⟨j, old⟩ | fresh
    · exact roots.declarations j ty value old
    · exact fresh

/-- A missing root satisfies every local bound vacuously. -/
theorem termScoped_of_missing {W e count} (absent : W.node e = none) : TermScoped W count e := by
  intro i occurs
  cases occurs <;> simp_all

/-- A free-local node violates the empty local prefix. -/
theorem not_termScoped_zero_of_free {W e i} (node : W.node e = some (.Free i)) :
    ¬ TermScoped W 0 e := by
  intro bounded
  have := bounded i (.here node)
  omega

end Kernel.Proof.Nbe
