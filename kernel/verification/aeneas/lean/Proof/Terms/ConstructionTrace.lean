import Proof.Terms.InternerMode
import Proof.Terms.ImportCompound

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- Successful construction, import, and scope requests within a storage lifetime. The trace has no interner-completeness, cache-soundness, or handle-injectivity premises. -/
inductive ConstructionTrace : term.Terms → term.Terms → Prop
  | refl (t) : ConstructionTrace t t
  | trans {t u v} : ConstructionTrace t u → ConstructionTrace u v → ConstructionTrace t v
  | node {t t' node result} : term.Terms.node t node = ok (result, t') → ConstructionTrace t t'
  | import_node {t t' node result} : term.Terms.import_node t node = ok (result, t') → ConstructionTrace t t'
  | append {t node metadata result next} : scope_backend.Storage.append t.scope node metadata = ok (result, next) →
      ConstructionTrace t {t with scope := next}
  | shift {t amount e depth out} :
      verified_scope_engine.shift scope_backend.Storage.Insts.Leap_kernelScope_storeStore t.scope e depth amount = ok out →
      ConstructionTrace t {t with scope := out.2}
  | subst {t e value depth out} :
      verified_scope_engine.subst scope_backend.Storage.Insts.Leap_kernelScope_storeStore t.scope e value depth = ok out →
      ConstructionTrace t {t with scope := out.2}
  | close {t e target depth out} :
      verified_scope_engine.close_atom scope_backend.Storage.Insts.Leap_kernelScope_storeStore t.scope e target depth = ok out →
      ConstructionTrace t {t with scope := out.2}
  | block {t e depth out} :
      verified_scope_engine.block scope_backend.Storage.Insts.Leap_kernelScope_storeStore t.scope e depth = ok out →
      ConstructionTrace t {t with scope := out.2}
  | set_arguments {t values next} : scope_backend.Storage.set_arguments t.scope values = ok next →
      ConstructionTrace t {t with scope := next}
  | many {t e values out} : scope_backend.Storage.many t.scope e values = ok out →
      ConstructionTrace t {t with scope := out.2}
  | subst_at {t t' e value depth result} : term.Terms.subst_at t e value depth = ok (result, t') → ConstructionTrace t t'
  | subst_many {t t' e values result} : term.Terms.subst_many t e values = ok (result, t') → ConstructionTrace t t'
  | abstract_free {t t' e var depth result} : term.Terms.abstract_free t e var depth = ok (result, t') → ConstructionTrace t t'
  | abstract_range {t t' e lo hi result} : term.Terms.abstract_range t e lo hi = ok (result, t') → ConstructionTrace t t'
  | instantiate_levels {t t' e ps us result} : term.Terms.instantiate_levels t e ps us = ok (result, t') → ConstructionTrace t t'
  | apps {t t' f args result} : term.Terms.apps t f args = ok (result, t') → ConstructionTrace t t'
  | levels {t u} : ConstructionTrace t {t with u := u}
  | reserve {t t' n} : term.Terms.reserve t n = ok t' → ConstructionTrace t t'

/-- Every request in a construction trace preserves canonical representatives, including collision-chain positions and imports of equal syntax. -/
theorem ConstructionTrace.canonical {t t' node index} (ht : ConstructionTrace t t')
    (hc : CanonicalRepresentative t.scope node index) : CanonicalRepresentative t'.scope node index := by
  induction ht with
  | refl => exact hc
  | trans _ _ ih ih' => exact ih' (ih hc)
  | node h => exact request_node (P := fun s => CanonicalRepresentative s node index) hc h
  | import_node h => exact request_import_node (P := fun s => CanonicalRepresentative s node index) hc h
  | append h => exact hc.hint_frame (append_hint_frame h) (append_node_arena_wf hc.storage h)
  | shift h => exact request_shift (P := fun s => CanonicalRepresentative s node index) hc h
  | subst h => exact request_subst (P := fun s => CanonicalRepresentative s node index) hc h
  | close h => exact request_close (P := fun s => CanonicalRepresentative s node index) hc h
  | block h => exact request_block (P := fun s => CanonicalRepresentative s node index) hc h
  | set_arguments h => exact request_set_arguments (P := fun s => CanonicalRepresentative s node index) hc h
  | many h => exact request_many (P := fun s => CanonicalRepresentative s node index) hc h
  | subst_at h => exact request_subst_at (P := fun s => CanonicalRepresentative s node index) hc h
  | subst_many h => exact request_subst_many (P := fun s => CanonicalRepresentative s node index) hc h
  | abstract_free h => exact request_abstract_free (P := fun s => CanonicalRepresentative s node index) hc h
  | abstract_range h => exact (abstract_range_effect
      (R := fun t t' => CanonicalRepresentative t.scope node index → CanonicalRepresentative t'.scope node index) h).holds hc
  | instantiate_levels h => exact instantiate_levels_scope_effect (R := fun s s' => CanonicalRepresentative s node index → CanonicalRepresentative s' node index) h hc
  | apps h => exact (apps_effect
      (R := fun t t' => CanonicalRepresentative t.scope node index → CanonicalRepresentative t'.scope node index) h).holds hc
  | levels => exact hc
  | reserve h =>
    unfold term.Terms.reserve at h
    obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact hc.hint_frame ⟨fun _ _ hi => by simpa only [arena_reserve hn] using hi, rfl, rfl⟩
      (by simpa only [arena_reserve_eq hn] using hc.storage)

/-- A public construction request in reachable storage either reuses its existing state or installs a canonical representative. Ownership follows from reachability. -/
theorem node_canonical_or_retained {t t' env locals node result}
    (hr : StoreReachable env locals t) (hn : ScopeNode node)
    (h : term.Terms.node t node = ok (result, t')) :
    t' = t ∨ CanonicalRepresentative t'.scope node result := by
  obtain ⟨hs, ht⟩ := scope_node_request hn h
  rcases storage_node_canonical_or_retained hr.nodes_wf hn hr.interner_owned hs with he | hc
  · left
    rw [ht, he]
  · exact .inr hc

/-- Construction sharing for a canonical representative after arbitrarily many intervening requests. The result has no premise about the generated hint lookup's answer. -/
theorem canonical_request_shares {t t' final node index result}
    (hc : CanonicalRepresentative t.scope node index) (ht : ConstructionTrace t t')
    (h : term.Terms.node t' node = ok (result, final)) : result = index ∧ final = t' := by
  have hc' := ht.canonical hc
  obtain ⟨hs, hf⟩ := scope_node_request hc'.scope h
  obtain ⟨he, hscope⟩ := hc'.reuses hs
  exact ⟨he, by rw [hf, hscope]⟩

/-- A newly allocated canonical compound is shared by every later equal construction request in the trace, even when imported duplicates intervene. -/
theorem allocated_request_shares {t next later final env locals node first second}
    (hr : StoreReachable env locals t) (hn : ScopeNode node)
    (hfirst : term.Terms.node t node = ok (first, next)) (hnew : next ≠ t)
    (ht : ConstructionTrace next later) (hsecond : term.Terms.node later node = ok (second, final)) :
    second = first ∧ final = later := by
  have hc := (node_canonical_or_retained hr hn hfirst).resolve_left hnew
  exact canonical_request_shares hc ht hsecond

end Kernel.Proof.Terms
