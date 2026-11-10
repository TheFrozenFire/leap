import Proof.Nbe.Use
import Proof.Nbe.Extend

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- A value, captured environment, or elimination spine with a ghost origin. -/
inductive OriginHandle where
  | val (v : nbe.V)
  | env (e : nbe.EnvId)
  | spine (sp : Std.U32)

def OriginHandle.origin (H : Handles) : OriginHandle → LocalOrigin
  | .val v => H.val v
  | .env e => H.env e
  | .spine sp => H.spine sp

/-- One captured part of a store reading. -/
inductive OriginPart (R : Rd) : OriginHandle → OriginHandle → Prop
  | neutral {v h sp} : R.slotVal v = some (.Neutral h sp) → OriginPart R (.val v) (.spine sp)
  | rigid {v k ty sp} : R.slotVal v = some (.Neutral (.Var k ty) sp) →
      OriginPart R (.val v) (.val ty)
  | localType {v i sp info} : R.slotVal v = some (.Neutral (.Local i) sp) →
      R.s.locals.val[i.val]? = some info → OriginPart R (.val v) (.val info.ty)
  | lam {v d e b} : R.slotVal v = some (.Lam d e b) → OriginPart R (.val v) (.env e)
  | pi {v d e b} : R.slotVal v = some (.Pi d e b) → OriginPart R (.val v) (.env e)
  | lamTypeEnv {v d e b} : R.slotVal v = some (.LamType d e b) → OriginPart R (.val v) (.env e)
  | lamTypeDom {v d e b} : R.slotVal v = some (.LamType d e b) → OriginPart R (.val v) (.val d)
  | parent {e node} : R.s.envs.val[e.val]? = some node → node.frame = nbe.NONE →
      node.len ≠ 0#u32 → OriginPart R (.env e) (.env node.parent)
  | cell {e node} : R.s.envs.val[e.val]? = some node → node.frame = nbe.NONE →
      node.len ≠ 0#u32 → OriginPart R (.env e) (.val node.value)
  | frame {e node fr i v} : R.s.envs.val[e.val]? = some node → node.frame ≠ nbe.NONE →
      R.s.frames.val[node.frame.val]? = some fr → fr.mask.val.testBit i →
      frameValue R.s fr i = some v → OriginPart R (.env e) (.val v)
  | prev {sp node} : sp ≠ 0#u32 → R.s.spines.val[sp.val]? = some node →
      OriginPart R (.spine sp) (.spine node.prev)
  | app {sp node a} : sp ≠ 0#u32 → R.s.spines.val[sp.val]? = some node → node.elim = .App a →
      OriginPart R (.spine sp) (.val a)

/-- Captured parts are usable wherever their enclosing handle is. -/
theorem HandlesOK.part {W H R} (h : HandlesOK W H R) {a b} (hp : OriginPart R a b) :
    (b.origin H).Refines (a.origin H) := by
  have slot : ∀ v x, R.slotVal v = some x → SlotOrigins W H R v x := by
    intro v x hs
    obtain ⟨s, hs, he⟩ := Option.map_eq_some_iff.mp hs
    exact he ▸ h.slots v s hs
  cases hp with
  | neutral hs => exact (slot _ _ hs).2.1
  | rigid hs => exact (slot _ _ hs).2.2.2
  | localType hs hi =>
    obtain ⟨info, hi', _, ho⟩ := (slot _ _ hs).2.2
    rw [hi] at hi'; cases hi'; exact ho.1
  | lam hs => exact (slot _ _ hs).2.1
  | pi hs => exact (slot _ _ hs).2.1
  | lamTypeEnv hs => exact (slot _ _ hs).2.2.2.1
  | lamTypeDom hs => exact (slot _ _ hs).2.1
  | parent hn hf hl => exact ((h.envs _ _ hn).1 hf hl).2.2.1
  | cell hn hf hl => exact ((h.envs _ _ hn).1 hf hl).2.2.2
  | frame hn hf hfr hb hv => exact ((h.envs _ _ hn).2 hf _ hfr _ _ hb hv).2
  | prev hne hn => exact (h.spines _ _ hne hn).2.1
  | app hne hn he => exact ((h.spines _ _ hne hn).2.2 _ he).2

/-- A context-dependent component, including any handle capturing one. -/
inductive ContextDependent (W : World) (R : Rd) : OriginHandle → Prop
  | local {v i sp} : R.slotVal v = some (.Neutral (.Local i) sp) → ContextDependent W R (.val v)
  | lam {v d e b} : R.slotVal v = some (.Lam d e b) → (HasFree W d ∨ HasFree W b) →
      ContextDependent W R (.val v)
  | pi {v d e b} : R.slotVal v = some (.Pi d e b) → (HasFree W d ∨ HasFree W b) →
      ContextDependent W R (.val v)
  | lamType {v d e b} : R.slotVal v = some (.LamType d e b) → HasFree W b →
      ContextDependent W R (.val v)
  | captures {a b} : OriginPart R a b → ContextDependent W R b → ContextDependent W R a

theorem LocalOrigin.Refines.eq_independent {a : LocalOrigin} (h : a.Refines .independent) :
    a = .independent := by
  cases a with
  | independent => rfl
  | dependent c =>
    have he := h ⟨0, [], 0, fun _ => none, c + 1, []⟩ trivial
    change c + 1 = c at he
    omega

/-- Every handle reaching a context-dependent component has a dependent origin. -/
theorem HandlesOK.contextDependent {W H R} (h : HandlesOK W H R) {a}
    (hd : ContextDependent W R a) : a.origin H ≠ .independent := by
  have slot : ∀ v x, R.slotVal v = some x → SlotOrigins W H R v x := by
    intro v x hs
    obtain ⟨s, hs, he⟩ := Option.map_eq_some_iff.mp hs
    exact he ▸ h.slots v s hs
  induction hd with
  | «local» hs => exact h.localHeads _ _ _ hs
  | lam hs hf => exact (slot _ _ hs).2.2 hf
  | pi hs hf => exact (slot _ _ hs).2.2 hf
  | lamType hs hf => exact (slot _ _ hs).2.2.2.2 hf
  | captures hp _ ih =>
    intro he
    have hr := h.part hp
    rw [he] at hr
    exact ih hr.eq_independent

/-- A usable dependent handle is tagged with the context in which it is used. -/
theorem HandlesOK.creatingContext {W H R} (h : HandlesOK W H R) {a Δ}
    (hd : ContextDependent W R a) (hu : (a.origin H).Allows Δ) :
    a.origin H = .dependent Δ.context := by
  have hn := h.contextDependent hd
  cases he : a.origin H with
  | independent => exact absurd he hn
  | dependent c =>
    rw [he] at hu
    have hc : Δ.context = c := hu
    rw [hc]

/-- Allocating a value preserves local-head tags when a new local takes a dependent origin.
Interning hits keep their existing handle and origin. -/
theorem push_localHeads {names} {self self' : nbe.Engine} {x : nbe.Val} {v : nbe.V}
    {H : Handles} {o : LocalOrigin} (hm : LocalHeads H ⟨names, self.s, self.env⟩)
    (ho : ∀ i sp, x = .Neutral (.Local i) sp → o ≠ .independent)
    (h : nbe.Engine.push self x = ok (v, self')) :
    LocalHeads { H with val := Function.update H.val v o } ⟨names, self'.s, self'.env⟩ := by
  unfold nbe.Engine.push at h
  obtain ⟨v', hv', h⟩ := bind_eq_ok h
  have hid := id_val hv'
  simp only [nbe.Slot.new, bind_ok] at h
  obtain ⟨vals, hvals, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hlen : v.val = self.s.vals.val.length := hid
  have hv := vec_push hvals
  intro w i sp hs
  change Function.update H.val v o w ≠ .independent
  by_cases he : w = v
  · subst w
    simp only [Rd.slotVal, hv, hlen, List.getElem?_concat_length, Option.map_some] at hs
    rw [Function.update_self]
    exact ho i sp (Option.some.inj hs)
  · have hb : w.val < self.s.vals.val.length := by
      obtain ⟨slot, hslot, _⟩ := Option.map_eq_some_iff.mp hs
      have hs' := (List.getElem?_eq_some_iff.mp hslot).1
      rw [hv] at hs'
      have hne : w.val ≠ v.val := fun h => he (UScalar.eq_of_val_eq h)
      simp only [List.length_append, List.length_singleton] at hs'
      omega
    simp only [Rd.slotVal, hv, List.getElem?_append_left hb] at hs
    rw [Function.update_of_ne he]
    exact hm w i sp hs

end Kernel.Proof.Nbe
