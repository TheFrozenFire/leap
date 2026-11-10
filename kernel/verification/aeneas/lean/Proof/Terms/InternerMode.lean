import Proof.Terms.HintEffects

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- A fork with a nonempty committed prefix inserts into its private hint segment. -/
def InternerOwned (s : scope_backend.Storage) : Prop := s.base_len = 0#usize ∨ s.hints.private = true

/-- Construction retains the interner's routing and ownership mode. -/
theorem storage_node_mode {s node leaf hints out}
    (h : scope_backend.Storage.node s node leaf hints = ok out) :
    out.2.base_len = s.base_len ∧ out.2.hints.private = s.hints.private := by
  unfold scope_backend.Storage.node at h
  split at h
  · have hf := free_variable_hint_frame h
    exact ⟨hf.base, congrArg verified_interner.Interner.private hf.hints⟩
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨fits, _, h⟩ := bind_eq_ok h
    cases fits with
    | false => cases Result.ok_injective h; exact ⟨rfl, rfl⟩
    | true =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨choice, hc, h⟩ := bind_eq_ok h
      cases choice with
      | inr pair =>
        cases Result.ok_injective h
        cases hints with
        | false => simp at hc
        | true =>
          obtain ⟨includeBase, _, hc⟩ := bind_eq_ok hc
          obtain ⟨cached, _, hc⟩ := bind_eq_ok hc
          cases cached with
          | some i => cases Result.ok_injective hc; exact ⟨rfl, rfl⟩
          | none =>
            cases includeBase with
            | false => simp at hc
            | true =>
              obtain ⟨cached, _, hc⟩ := bind_eq_ok hc
              cases cached with
              | none => simp at hc
              | some i => cases Result.ok_injective hc; exact ⟨rfl, rfl⟩
      | inl ignored =>
        obtain ⟨converted, _, h⟩ := bind_eq_ok h
        cases converted with
        | none =>
          cases Result.ok_injective h
          exact ⟨rfl, rfl⟩
        | some i =>
          obtain ⟨metadata, _, h⟩ := bind_eq_ok h
          cases metadata with
          | none => cases Result.ok_injective h; exact ⟨rfl, rfl⟩
          | some metadata =>
            obtain ⟨hint, _, h⟩ := bind_eq_ok h
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            cases hint with
            | none => cases Result.ok_injective h; exact ⟨rfl, rfl⟩
            | some bucket =>
              obtain ⟨_, hi, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              exact ⟨rfl, (interner_insert_segments u64_eq_spec hi).1⟩

/-- Construction preserves ownership independently of expression readings or memo invariants. -/
theorem InternerOwned.storage_node {s node leaf hints out} (hw : InternerOwned s)
    (h : scope_backend.Storage.node s node leaf hints = ok out) : InternerOwned out.2 := by
  obtain ⟨hb, hp⟩ := storage_node_mode h
  simpa [InternerOwned, hb, hp] using hw

instance ownedRequestInvariant : RequestInvariant InternerOwned where
  node := fun hw h => hw.storage_node h
  frame := fun hw hf _ => by simpa [InternerOwned, hf.base, hf.hints] using hw

private theorem interner_freeze_private {K V : Type} {hash : core.hash.Hash K} {eq : core.cmp.Eq K}
    {stable : storage.StableHash K}
    {copy : core.marker.Copy K} {clone : core.clone.Clone V} {m m'} {flag}
    (h : verified_interner.Interner.freeze hash eq stable copy clone m = ok (flag, m')) : m'.private = m.private := by
  unfold verified_interner.Interner.freeze at h
  obtain ⟨empty, _, h⟩ := bind_eq_ok h
  cases empty with
  | true => cases Result.ok_injective h; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases Result.ok_injective h; rfl
    · obtain ⟨⟨borrowed, back⟩, _, h⟩ := bind_eq_ok h
      cases borrowed with
      | none => cases Result.ok_injective h; rfl
      | some base =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        rfl

private theorem interner_remove_private {K V : Type} {hash : core.hash.Hash K} {eq : core.cmp.Eq K}
    {stable : storage.StableHash K} {clone : core.clone.Clone K}
    {m m' : verified_interner.Interner K V} {key flag}
    (h : verified_interner.Interner.remove hash eq stable clone m key = ok (flag, m')) : m'.private = m.private := by
  unfold verified_interner.Interner.remove at h
  obtain ⟨⟨old, tail⟩, _, h⟩ := bind_eq_ok h
  cases old with
  | some value =>
    change ok (true, {m with tail := tail}) = ok (flag, m') at h
    cases Result.ok_injective h
    rfl
  | none =>
    change (if m.private then ok (false, {m with tail := tail}) else _) = ok (flag, m') at h
    split at h
    · cases Result.ok_injective h; rfl
    · obtain ⟨⟨borrowed, back⟩, _, h⟩ := bind_eq_ok h
      cases borrowed with
      | none => cases Result.ok_injective h; rfl
      | some base =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        rfl

private theorem interner_clear_private {K V : Type} {hash : core.hash.Hash K} {eq : core.cmp.Eq K}
    {stable : storage.StableHash K} {clone : core.clone.Clone K}
    {m m' : verified_interner.Interner K V}
    (h : verified_interner.Interner.clear_local hash eq stable clone m = ok m') : m'.private = m.private := by
  unfold verified_interner.Interner.clear_local at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h <;> obtain ⟨_, _, h⟩ := bind_eq_ok h
  all_goals cases Result.ok_injective h; rfl

/-- Commit preserves ownership regardless of which Arc mutation branch Rust takes. -/
theorem InternerOwned.freeze {s s' flag} (hw : InternerOwned s)
    (h : scope_backend.Storage.freeze s = ok (flag, s')) : InternerOwned s' := by
  unfold scope_backend.Storage.freeze at h
  obtain ⟨⟨flag, _⟩, _, h⟩ := bind_eq_ok h
  cases flag with
  | false => cases Result.ok_injective h; exact hw
  | true =>
    obtain ⟨⟨flag, _⟩, _, h⟩ := bind_eq_ok h
    cases flag with
    | false => cases Result.ok_injective h; exact hw
    | true =>
      obtain ⟨⟨_, _⟩, hi, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      simpa [InternerOwned, interner_freeze_private hi] using hw

/-- Fork explicitly selects private interning, including an empty committed prefix. -/
theorem interner_owned_fork {s s'} (h : scope_backend.Storage.fork s = ok s') : InternerOwned s' := by
  unfold scope_backend.Storage.fork at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, hi, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold verified_interner.Interner.fork at hi
  obtain ⟨_, _, hi⟩ := bind_eq_ok hi
  obtain ⟨_, _, hi⟩ := bind_eq_ok hi
  obtain ⟨_, _, hi⟩ := bind_eq_ok hi
  obtain ⟨_, _, hi⟩ := bind_eq_ok hi
  cases Result.ok_injective hi
  exact .inr rfl

private theorem rewind_loop_mode (length : Usize) : ∀ removed s s',
    scope_backend.Storage.rewind_loop removed s length = ok s' → InternerOwned s → InternerOwned s' := by
  partial_induct scope_backend.Storage.rewind_loop
  intro rec ih removed s s' h hw
  dsimp only at h
  obtain ⟨⟨item, rest⟩, _, h⟩ := bind_eq_ok h
  cases item with
  | none => cases Result.ok_injective h; exact hw
  | some node =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨kept, _, h⟩ := bind_eq_ok h
    cases kept with
    | none =>
      obtain ⟨⟨_, hints⟩, hi, h⟩ := bind_eq_ok h
      apply ih rest {s with hints := hints} s' h
      simpa [InternerOwned, interner_remove_private hi] using hw
    | some bucket =>
      obtain ⟨hints, hi, h⟩ := bind_eq_ok h
      apply ih rest {s with hints := hints} s' h
      simpa [InternerOwned, (interner_insert_segments u64_eq_spec hi).1] using hw

/-- Rewind preserves the routing mode while pruning hints for reclaimed nodes. -/
theorem InternerOwned.rewind {s s' length} (hw : InternerOwned s)
    (h : scope_backend.Storage.rewind s length = ok (true, s')) : InternerOwned s' := by
  unfold scope_backend.Storage.rewind at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨choice, hc, h⟩ := bind_eq_ok h
  cases choice with
  | inl _ =>
    obtain ⟨⟨removed, _⟩, _, h⟩ := bind_eq_ok h
    cases removed with
    | none => simp at h
    | some removed =>
      obtain ⟨⟨answer, _⟩, _, h⟩ := bind_eq_ok h
      cases answer with
      | false => simp at h
      | true =>
        obtain ⟨out, ho, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact rewind_loop_mode length _ _ _ ho hw
  | inr pair =>
    cases Result.ok_injective h
    split at hc <;> (try split at hc)
    all_goals try simp at hc
    obtain ⟨⟨answer, _⟩, _, hc⟩ := bind_eq_ok hc
    cases answer with
    | false => simp at hc
    | true =>
      obtain ⟨⟨answer, _⟩, _, hc⟩ := bind_eq_ok hc
      cases answer with
      | false => simp at hc
      | true =>
        obtain ⟨_, hi, hc⟩ := bind_eq_ok hc
        cases Result.ok_injective hc
        simpa [InternerOwned, interner_clear_private hi] using hw

/-- Initial term storage owns its entire construction domain. -/
theorem interner_owned_initial {t} (h : term.Terms.new = ok t) : InternerOwned t.scope := by
  unfold term.Terms.new term.Terms.Insts.CoreDefaultDefault.default at h
  obtain ⟨scope, hs, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold scope_backend.Storage.Insts.CoreDefaultDefault.default at hs
  obtain ⟨_, _, hs⟩ := bind_eq_ok hs
  obtain ⟨_, _, hs⟩ := bind_eq_ok hs
  obtain ⟨_, _, hs⟩ := bind_eq_ok hs
  obtain ⟨_, _, hs⟩ := bind_eq_ok hs
  cases Result.ok_injective hs
  exact .inl rfl

/-- Every reachable store uses the hint lookup/insertion mode required for canonical construction sharing. -/
theorem StoreReachable.interner_owned {env locals t} (hr : StoreReachable env locals t) : InternerOwned t.scope := by
  induction hr with
  | initial h => exact interner_owned_initial h
  | node _ _ h ih => exact request_node ih h
  | import_node _ _ h ih => exact request_import_node ih h
  | append _ _ _ _ _ h ih =>
    have hf := append_hint_frame h
    simpa [InternerOwned, hf.base, hf.hints] using ih
  | shift _ _ h ih => exact request_shift ih h
  | subst _ _ _ h ih => exact request_subst ih h
  | set_arguments _ _ h ih => exact request_set_arguments ih h
  | block _ _ _ h ih => exact request_block ih h
  | many _ _ _ h ih => exact request_many ih h
  | close _ _ _ h ih => exact request_close ih h
  | subst_at _ _ _ h ih => exact request_subst_at ih h
  | subst_many _ _ _ h ih => exact request_subst_many ih h
  | abstract_free _ _ _ h ih => exact request_abstract_free ih h
  | abstract_range _ _ h ih => exact (abstract_range_effect (R := fun t t' => InternerOwned t.scope → InternerOwned t'.scope) h).holds ih
  | instantiate_levels _ _ _ _ _ h ih => exact instantiate_levels_scope_effect (R := fun s s' => InternerOwned s → InternerOwned s') h ih
  | apps _ _ _ h ih => exact (apps_effect (R := fun t t' => InternerOwned t.scope → InternerOwned t'.scope) h).holds ih
  | levels _ _ _ ih => exact ih
  | reserve _ h ih =>
    unfold term.Terms.reserve at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ih
  | freeze _ h ih =>
    unfold term.Terms.freeze at h
    obtain ⟨⟨flag, next⟩, hs, h⟩ := bind_eq_ok h
    cases flag with
    | false => simp [massert] at h
    | true =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ih.freeze hs
  | fork _ h ih =>
    unfold term.Terms.fork at h
    obtain ⟨_, hs, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact interner_owned_fork hs
  | rewind _ _ _ _ _ _ h ih ih' =>
    unfold term.Terms.rewind at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨flag, next⟩, hs, h⟩ := bind_eq_ok h
    cases flag with
    | false => simp [massert] at h
    | true =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ih'.rewind hs

/-- Reachable construction, cache, snapshot and rewind states have valid physical syntax arenas. -/
theorem StoreReachable.nodes_wf {env locals t} (hr : StoreReachable env locals t) : ArenaWF t.scope.nodes := by
  induction hr with
  | initial h => exact (terms_default_wf (env := env) (locals := locals) h).nodes
  | node _ _ h ih => exact request_node (P := fun s => ArenaWF s.nodes) ih h
  | import_node _ _ h ih => exact request_import_node (P := fun s => ArenaWF s.nodes) ih h
  | append _ _ _ _ _ h ih =>
    exact append_node_arena_wf ih h
  | shift _ _ h ih => exact request_shift (P := fun s => ArenaWF s.nodes) ih h
  | subst _ _ _ h ih => exact request_subst (P := fun s => ArenaWF s.nodes) ih h
  | set_arguments _ _ h ih => exact request_set_arguments (P := fun s => ArenaWF s.nodes) ih h
  | block _ _ _ h ih => exact request_block (P := fun s => ArenaWF s.nodes) ih h
  | many _ _ _ h ih => exact request_many (P := fun s => ArenaWF s.nodes) ih h
  | close _ _ _ h ih => exact request_close (P := fun s => ArenaWF s.nodes) ih h
  | subst_at _ _ _ h ih => exact request_subst_at (P := fun s => ArenaWF s.nodes) ih h
  | subst_many _ _ _ h ih => exact request_subst_many (P := fun s => ArenaWF s.nodes) ih h
  | abstract_free _ _ _ h ih => exact request_abstract_free (P := fun s => ArenaWF s.nodes) ih h
  | abstract_range _ _ h ih => exact (abstract_range_effect (R := fun t t' => ArenaWF t.scope.nodes → ArenaWF t'.scope.nodes) h).holds ih
  | instantiate_levels _ _ _ _ _ h ih => exact instantiate_levels_scope_effect (R := fun s s' => ArenaWF s.nodes → ArenaWF s'.nodes) h ih
  | apps _ _ _ h ih => exact (apps_effect (R := fun t t' => ArenaWF t.scope.nodes → ArenaWF t'.scope.nodes) h).holds ih
  | levels _ _ _ ih => exact ih
  | reserve _ h ih =>
    unfold term.Terms.reserve at h
    obtain ⟨nodes, nodeCall, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    simpa only [arena_reserve_eq nodeCall] using ih
  | freeze _ h ih =>
    unfold term.Terms.freeze at h
    obtain ⟨⟨flag, next⟩, hs, h⟩ := bind_eq_ok h
    cases flag with
    | false => simp [massert] at h
    | true =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact storage_freeze_node_wf ih hs
  | fork _ h ih =>
    unfold term.Terms.fork at h
    obtain ⟨_, hs, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact storage_fork_node_wf ih hs
  | rewind _ _ _ _ _ _ h ih ih' =>
    unfold term.Terms.rewind at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨flag, next⟩, hs, h⟩ := bind_eq_ok h
    cases flag with
    | false => simp [massert] at h
    | true =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact storage_rewind_node_wf ih' hs

/-- Equal consecutive requests in any reachable store share unconditionally. -/
theorem node_repeated_reachable {t next final env locals node first second}
    (hr : StoreReachable env locals t) (hn : ScopeNode node)
    (hfirst : term.Terms.node t node = ok (first, next))
    (hsecond : term.Terms.node next node = ok (second, final)) : second = first ∧ final = next :=
  node_repeated hr.nodes_wf hn hr.interner_owned hfirst hsecond

end Kernel.Proof.Terms
