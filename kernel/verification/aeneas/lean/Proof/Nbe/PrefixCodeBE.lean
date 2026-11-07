import Proof.Nbe.TermScope

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Nbe

mutual
/-- Every term-level local reachable from a value belongs to the indicated declaration prefix. -/
def CVal.LocalPrefix (W : World) (n : Nat) : CVal → Prop
  | .neutral h es => h.LocalPrefix W n ∧ CElim.LocalPrefixAll W n es
  | .lam d σ b | .pi d σ b => TermScoped W n d ∧ σ.LocalPrefix W n ∧ TermScoped W n b
  | .lamType d σ b => d.LocalPrefix W n ∧ σ.LocalPrefix W n ∧ TermScoped W n b
  | .sort _ | .nat _ | .str _ | .unused => True

def CHead.LocalPrefix (W : World) (n : Nat) : CHead → Prop
  | .rigid _ ty => ty.LocalPrefix W n
  | .loc _ i ty value => i < n ∧ ty.LocalPrefix W n ∧ ∀ e, value = some e → TermScoped W n e
  | .const .. => True

def CElim.LocalPrefixAll (W : World) (n : Nat) : List CElim → Prop
  | [] => True
  | .app a :: es => a.LocalPrefix W n ∧ CElim.LocalPrefixAll W n es
  | .proj .. :: es => CElim.LocalPrefixAll W n es

def CEnv.LocalPrefix (W : World) (n : Nat) : CEnv → Prop
  | .mk _ cells => CEnv.LocalPrefixCells W n cells

def CEnv.LocalPrefixCells (W : World) (n : Nat) : List (Option CVal) → Prop
  | [] => True
  | none :: cells => CEnv.LocalPrefixCells W n cells
  | some a :: cells => a.LocalPrefix W n ∧ CEnv.LocalPrefixCells W n cells
end

mutual
/-- Enlarging the local declaration prefix preserves value scoping. -/
theorem CVal.LocalPrefix.mono {W n m} (hn : n ≤ m) : ∀ {a : CVal}, a.LocalPrefix W n → a.LocalPrefix W m
  | .neutral _ _, ⟨hh, hs⟩ => ⟨CHead.LocalPrefix.mono hn hh, CElim.LocalPrefixAll.mono hn hs⟩
  | .lam _ _ _, ⟨hd, hσ, hb⟩ => ⟨hd.mono hn, CEnv.LocalPrefix.mono hn hσ, hb.mono hn⟩
  | .pi _ _ _, ⟨hd, hσ, hb⟩ => ⟨hd.mono hn, CEnv.LocalPrefix.mono hn hσ, hb.mono hn⟩
  | .lamType _ _ _, ⟨hd, hσ, hb⟩ => ⟨CVal.LocalPrefix.mono hn hd, CEnv.LocalPrefix.mono hn hσ, hb.mono hn⟩
  | .sort _, _ | .nat _, _ | .str _, _ | .unused, _ => trivial

theorem CHead.LocalPrefix.mono {W n m} (hn : n ≤ m) : ∀ {h : CHead}, h.LocalPrefix W n → h.LocalPrefix W m
  | .rigid _ _, h => CVal.LocalPrefix.mono hn h
  | .loc _ _ _ _, ⟨hi, ht, hv⟩ => ⟨Nat.lt_of_lt_of_le hi hn, CVal.LocalPrefix.mono hn ht,
      fun e he => (hv e he).mono hn⟩
  | .const .., _ => trivial

theorem CElim.LocalPrefixAll.mono {W n m} (hn : n ≤ m) : ∀ {es : List CElim},
    CElim.LocalPrefixAll W n es → CElim.LocalPrefixAll W m es
  | [], _ => trivial
  | .app _ :: _, ⟨ha, hs⟩ => ⟨CVal.LocalPrefix.mono hn ha, CElim.LocalPrefixAll.mono hn hs⟩
  | .proj .. :: es, h => CElim.LocalPrefixAll.mono (es := es) hn h

theorem CEnv.LocalPrefix.mono {W n m} (hn : n ≤ m) : ∀ {σ : CEnv}, σ.LocalPrefix W n → σ.LocalPrefix W m
  | .mk _ _, h => CEnv.LocalPrefixCells.mono hn h

theorem CEnv.LocalPrefixCells.mono {W n m} (hn : n ≤ m) : ∀ {cells : List (Option CVal)},
    CEnv.LocalPrefixCells W n cells → CEnv.LocalPrefixCells W m cells
  | [], _ => trivial
  | none :: cs, h => CEnv.LocalPrefixCells.mono (cells := cs) hn h
  | some _ :: _, ⟨ha, hs⟩ => ⟨CVal.LocalPrefix.mono hn ha, CEnv.LocalPrefixCells.mono hn hs⟩
end

/-- Extending an environment preserves the common local prefix. -/
theorem CEnv.LocalPrefix.push {W : World} {n : Nat} {σ : CEnv} {a : CVal} (hσ : σ.LocalPrefix W n) (ha : a.LocalPrefix W n) :
    (σ.push a).LocalPrefix W n := by cases σ; exact ⟨ha, hσ⟩

/-- A captured cell lies in its environment's local prefix. -/
theorem CEnv.LocalPrefix.cell {W : World} {n i : Nat} {σ : CEnv} {a : CVal} (hσ : σ.LocalPrefix W n)
    (hc : σ.cell i = some a) : a.LocalPrefix W n := by
  cases σ with
  | mk f cells =>
    have hcell : cells[i]? = some (some a) := Option.join_eq_some_iff.mp hc
    clear hc
    induction cells generalizing i with
    | nil => simp at hcell
    | cons x xs ih =>
      cases i with
      | zero => cases hcell; exact hσ.1
      | succ i =>
        cases x with
        | none => exact ih hσ hcell
        | some x => exact ih hσ.2 hcell

/-- The raw store creates no local outside the permitted prefix, in any local context. -/
def LocalFootprint (n : Nat) (before after : nbe.Engine) : Prop :=
  ∀ c i ty value, n ≤ i.val →
    Kernel.Model.FiniteMap.lookup after.s.local_ids.contents (c, i, ty, value) =
      Kernel.Model.FiniteMap.lookup before.s.local_ids.contents (c, i, ty, value)

/-- A value handle has a reading whose captured terms and local heads are in the prefix. -/
def PrefixValReads (W : World) (n : Nat) (R : Rd) (v : nbe.V) : Prop :=
  ∃ a, ReadsVal R v a ∧ a.LocalPrefix W n

/-- An environment handle captures only values in the prefix. -/
def PrefixEnvReads (W : World) (n : Nat) (R : Rd) (env : nbe.EnvId) : Prop :=
  ∃ σ, EnvRep R env σ ∧ σ.LocalPrefix W n

/-- Local types and evaluation memo results preserve the local prefix of their roots. -/
structure StorePrefixInv (W : World) (R : Rd) : Prop where
  locals : ∀ (id : Nat) (info : nbe.LocalInfo), R.s.locals.val[id]? = some info →
    ∃ (a : CVal), ReadsVal R info.ty a ∧ Closed a ∧ a.LocalPrefix W info.index.val ∧
      ∀ e, info.value = some e → TermScoped W info.index.val e
  eval : ∀ key v, TableHas R.s.eval key v →
    ∃ (env e : U32) (σ : CEnv) (a : CVal), key.val = env.val * 2^32 + e.val ∧
      EnvRep R env σ ∧ ReadsVal R v a ∧
      ∀ n, TermScoped W n e → σ.LocalPrefix W n → a.LocalPrefix W n

/-- Footprints compose across successive calls. -/
theorem LocalFootprint.trans {n self self1 self2} (h1 : LocalFootprint n self self1)
    (h2 : LocalFootprint n self1 self2) : LocalFootprint n self self2 :=
  fun c i ty value hi => (h2 c i ty value hi).trans (h1 c i ty value hi)

/-- An unchanged local table has an empty creation footprint. -/
theorem LocalFootprint.refl (n : Nat) (self : nbe.Engine) : LocalFootprint n self self :=
  fun _ _ _ _ _ => rfl

/-- Store growth preserves prefix evidence when it preserves the local and evaluation tables. -/
theorem StorePrefixInv.transfer {W R R'} (h : StorePrefixInv W R)
    (hx : StoreExtends R R') (hl : R'.s.locals = R.s.locals) (he : R'.s.eval = R.s.eval) :
    StorePrefixInv W R' where
  locals := fun id info hi => by
    rw [hl] at hi
    obtain ⟨a, ha, hc, hp, hv⟩ := h.locals id info hi
    exact ⟨a, ha.mono hx, hc, hp, hv⟩
  eval := fun key v hv => by
    rw [he] at hv
    obtain ⟨env, e, σ, a, hk, hσ, ha, hp⟩ := h.eval key v hv
    exact ⟨env, e, σ, a, hk, hσ.mono hx, ha.mono hx, hp⟩


end Kernel.Proof.Nbe
