import Proof.Nbe.Extend

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The projection contribution of one stored elimination. -/
def elimProjections : nbe.Elim → Nat
  | .App _ => 0
  | .Proj _ _ => 1

/-- Spine metadata counts the eliminations along the predecessor chain. The
empty spine has zero counts; every nonempty spine extends a stored predecessor
by its last elimination. -/
def SpineMetadata (nodes : alloc.vec.Vec nbe.SpineNode) : Prop :=
  ∀ i node, nodes.val[i]? = some node →
    if i = 0 then node.len.val = 0 ∧ node.projections.val = 0
    else ∃ parent, nodes.val[node.prev.val]? = some parent ∧
      node.len.val = parent.len.val + 1 ∧
      node.projections.val = parent.projections.val + elimProjections node.elim

/-- Appending one spine node with computed counts preserves all spine metadata. -/
theorem SpineMetadata.push {nodes nodes' : alloc.vec.Vec nbe.SpineNode}
    (h : SpineMetadata nodes) {node parent : nbe.SpineNode}
    (hp : nodes.val[node.prev.val]? = some parent)
    (hl : node.len.val = parent.len.val + 1)
    (hproj : node.projections.val = parent.projections.val + elimProjections node.elim)
    (hpush : alloc.vec.Vec.push nodes node = ok nodes') : SpineMetadata nodes' := by
  have hv := vec_push hpush
  have hpbound := (List.getElem?_eq_some_iff.mp hp).1
  have hold : ∀ (i : Nat) (x : nbe.SpineNode), nodes.val[i]? = some x → nodes'.val[i]? = some x := by
    intro i x hx
    rw [hv, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]
    exact hx
  intro i x hx
  by_cases hi : i < nodes.val.length
  · rw [hv, List.getElem?_append_left hi] at hx
    have hx' := h i x hx
    by_cases hz : i = 0
    · simpa only [hz, ite_true] using hx'
    · simp only [hz, ite_false] at hx' ⊢
      obtain ⟨p, hp, hl, hpr⟩ := hx'
      exact ⟨p, hold _ _ hp, hl, hpr⟩
  · have heq : i = nodes.val.length ∧ x = node := by
      rw [hv, List.getElem?_append_right (by omega)] at hx
      have hi' : i - nodes.val.length = 0 := by
        by_contra hn
        have hpos : 0 < i - nodes.val.length := by omega
        simp [Nat.ne_zero_iff_zero_lt.mpr hpos] at hx
      simp [hi'] at hx
      exact ⟨by omega, hx.symm⟩
    obtain ⟨rfl, rfl⟩ := heq
    simp only [show nodes.val.length ≠ 0 by omega, ite_false]
    exact ⟨parent, hold _ _ hp, hl, hproj⟩

theorem elimProjections_reads {R : Rd} {e : nbe.Elim} {ce : CElim}
    (h : Reads R .elim e ce) : elimProjections e =
      (if (match ce with | .app _ => false | .proj _ _ => true) then 1 else 0) := by
  cases h <;> rfl

/-- Metadata agrees with every code reading of a stored spine. -/
theorem SpineMetadata.reads {R : Rd} (h : SpineMetadata R.s.spines)
    {sp : Std.U32} {node : nbe.SpineNode} {es : List CElim}
    (hn : R.s.spines.val[sp.val]? = some node) (hr : Reads R .spine sp es) :
    node.len.val = es.length ∧ node.projections.val =
      (es.countP fun e => match e with | .app _ => false | .proj _ _ => true) := by
  cases hr with
  | nil => simpa [SpineMetadata] using h 0 node hn
  | @snoc _ _ _ e hne hn' hr he =>
    obtain rfl := Option.some.inj (hn.symm.trans hn')
    have hsp : sp.val ≠ 0 := fun hz => hne (UScalar.eq_of_val_eq hz)
    obtain ⟨parent, hp, hl, hpr⟩ := by simpa [hsp] using h sp.val _ hn
    have ih := h.reads hp hr
    have heq := elimProjections_reads he
    constructor
    · simpa only [List.length_append, List.length_singleton] using
        hl.trans (congrArg (· + 1) ih.1)
    · simp only [List.countP_append, List.countP_cons, List.countP_nil, Nat.zero_add]
      rw [hpr, ih.2, heq]

termination_by node.len.val

/-- Allocating a value leaves the spine arena unchanged. -/
theorem push_spines {self self' : nbe.Engine} {val : nbe.Val} {v : nbe.V}
    (h : nbe.Engine.push self val = ok (v, self')) : self'.s.spines = self.s.spines := by
  unfold nbe.Engine.push at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  simp only [nbe.Slot.new, bind_ok] at h
  obtain ⟨vals, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

/-- Interning or extending a neutral spine preserves its metadata. -/
theorem neutral_app_spineMetadata {self self' : nbe.Engine} {f v : nbe.V} {elim : nbe.Elim}
    (hm : SpineMetadata self.s.spines)
    (h : nbe.Engine.neutral_app self f elim = ok (v, self')) : SpineMetadata self'.s.spines := by
  unfold nbe.Engine.neutral_app at h
  obtain ⟨choice, hc, h⟩ := bind_eq_ok h
  have hmeta : match choice with
      | .inl (_, s, _, _, _) => SpineMetadata s.spines
      | .inr (_, en) => SpineMetadata en.s.spines := by
    cases elim with
    | App a =>
      obtain ⟨k, -, hc⟩ := bind_eq_ok hc
      obtain ⟨⟨p, t⟩, -, hc⟩ := bind_eq_ok hc
      cases p <;> dsimp! at hc <;> cases Result.ok_injective hc <;> exact hm
    | Proj n i =>
      obtain ⟨o, -, hc⟩ := bind_eq_ok hc
      cases o <;> dsimp! at hc <;> cases Result.ok_injective hc <;> exact hm
  cases choice with
  | inr p =>
    dsimp! at h
    cases Result.ok_injective h
    exact hmeta
  | inl p =>
    obtain ⟨env, s, f, el, slot⟩ := p
    dsimp! at h hmeta
    obtain ⟨view, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨head, prev⟩, -, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨parent, hp, h⟩ := bind_eq_ok h
    have hp' := vec_index hp
    rw [U32.cast_Usize_val_eq] at hp'
    obtain ⟨sp, -, h⟩ := bind_eq_ok h
    obtain ⟨len, hlen, h⟩ := bind_eq_ok h
    have hlen' : len.val = parent.len.val + 1 := by
      have he := UScalar.add_equiv parent.len 1#u32
      rw [hlen] at he
      simpa using he.2.1
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    have hb' : (if b then 1 else 0) = elimProjections el := by
      cases el <;> dsimp! at hb <;> cases Result.ok_injective hb <;> rfl
    simp only [core.convert.num.FromU32Bool.from] at h
    obtain ⟨projections, hpr, h⟩ := bind_eq_ok h
    have hpr' : projections.val = parent.projections.val + elimProjections el := by
      have he := UScalar.add_equiv parent.projections (if b then 1#u32 else 0#u32)
      rw [hpr] at he
      have hbval : (if b then 1#u32 else 0#u32 : Std.U32).val = elimProjections el := by
        cases b <;> simpa using hb'
      simpa only [hbval] using he.2.1
    obtain ⟨nodes, hnodes, h⟩ := bind_eq_ok h
    have hm' := hmeta.push hp' hlen' hpr' hnodes
    obtain ⟨⟨w, en⟩, hpush, h⟩ := bind_eq_ok h
    have hmen : SpineMetadata en.s.spines := by rw [push_spines hpush]; exact hm'
    cases slot with
    | none =>
      dsimp! at h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact hmen
    | some i =>
      cases el <;> dsimp! at h
      · obtain ⟨k, -, h⟩ := bind_eq_ok h
        obtain ⟨t, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact hmen
      · obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact hmen

/-- Initializing an empty spine arena installs the zero-length root. -/
theorem store_init_spineMetadata {s s' : nbe.Store} (hempty : s.spines.val = [])
    (h : nbe.Store.init s = ok s') : SpineMetadata s'.spines := by
  unfold nbe.Store.init at h
  simp only [nbe.Slot.new, bind_ok] at h
  obtain ⟨vals, -, h⟩ := bind_eq_ok h
  obtain ⟨nodes, hnodes, h⟩ := bind_eq_ok h
  obtain ⟨envs, -, h⟩ := bind_eq_ok h
  obtain ⟨empty, -, h⟩ := bind_eq_ok h
  obtain ⟨lists, -, h⟩ := bind_eq_ok h
  obtain ⟨empty', -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, ids⟩, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hv := vec_push hnodes
  rw [hempty, List.nil_append] at hv
  intro i node hn
  rw [hv] at hn
  cases i with
  | zero => simp at hn; subst node; exact ⟨rfl, rfl⟩
  | succ i => simp at hn

/-- The generated length reader returns the length of the spine's code. -/
theorem spine_len_spec {view : nbe.View} {names} {sp : Std.U32} {es : List CElim}
    (hm : SpineMetadata view.s.spines) (hr : Reads ⟨names, view.s, view.env⟩ .spine sp es)
    {len : Std.U32} (h : nbe.View.spine_len view sp = ok len) : len.val = es.length := by
  unfold nbe.View.spine_len at h
  simp only [lift, bind_ok] at h
  obtain ⟨node, hn, h⟩ := bind_eq_ok h
  have hn' := vec_index hn
  rw [U32.cast_Usize_val_eq] at hn'
  cases Result.ok_injective h
  exact (hm.reads hn' hr).1

/-- The generated projection test is false exactly for application-only spines. -/
theorem has_projections_spec {view : nbe.View} {names} {sp : Std.U32} {es : List CElim}
    (hm : SpineMetadata view.s.spines) (hr : Reads ⟨names, view.s, view.env⟩ .spine sp es)
    {b : Bool} (h : nbe.View.has_projections view sp = ok b) :
    b = false ↔ ∀ e ∈ es, ∃ a, e = .app a := by
  unfold nbe.View.has_projections at h
  simp only [lift, bind_ok] at h
  obtain ⟨node, hn, h⟩ := bind_eq_ok h
  have hn' := vec_index hn
  rw [U32.cast_Usize_val_eq] at hn'
  cases Result.ok_injective h
  have hp := (hm.reads hn' hr).2
  simp only [decide_eq_false_iff_not, not_lt, UScalar.le_equiv, show (0#u32 : Std.U32).val = 0 by rfl]
  rw [hp]
  constructor
  · intro hz e he
    have hzero : es.countP (fun e => match e with | .app _ => false | .proj _ _ => true) = 0 := by omega
    have he' := (List.countP_eq_zero.mp hzero) e he
    cases e with
    | app a => exact ⟨a, rfl⟩
    | proj n i => simp at he'
  · intro ha
    have hz : es.countP (fun e => match e with | .app _ => false | .proj _ _ => true) = 0 := by
      apply List.countP_eq_zero.mpr
      intro e he
      obtain ⟨a, rfl⟩ := ha e he
      simp
    omega

end Kernel.Proof.Nbe
