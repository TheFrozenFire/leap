import Proof.Nbe.EvaluationCodeBE
import Proof.Levels.Polynomial

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A term's application spine, with arguments in outermost-first order. -/
inductive Peeled (W : World) (root : U32) : List U32 → U32 → Prop where
  | done : Peeled W root [] root
  | next {args head f a} : Peeled W root args head → W.node head = some (.App f a) →
      Peeled W root (args ++ [a]) f

/-- A peeled head and its arguments mention only locals of the original term. -/
theorem Peeled.free {W root args head} (h : Peeled W root args head) :
    (HasFree W head → HasFree W root) ∧ (∀ e ∈ args, HasFree W e → HasFree W root) := by
  induction h with
  | done => exact ⟨id, by simp⟩
  | next h hn ih =>
    refine ⟨fun hf => ih.1 (.sub hn (by simp [nodeChildren]) hf), ?_⟩
    intro e he hf
    rcases List.mem_append.mp he with he | he
    · exact ih.2 e he hf
    · have he : e = _ := List.mem_singleton.mp he
      subst e
      exact ih.1 (.sub hn (by simp [nodeChildren]) hf)

/-- Application peeling preserves scoping of both the head and every argument. -/
theorem Peeled.scoped {W root args head count} (h : Peeled W root args head)
    (hs : TermScoped W count root) : TermScoped W count head ∧
      ∀ e ∈ args, TermScoped W count e := by
  induction h with
  | done => exact ⟨hs, by simp⟩
  | next _ hn ih =>
    refine ⟨ih.1.sub hn (by simp [nodeChildren]), ?_⟩
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact ih.2 e he
    · obtain rfl := List.mem_singleton.mp he
      exact ih.1.sub hn (by simp [nodeChildren])

/-- Application evidence depends only on the inspected argument prefix. -/
theorem AppTermsD.args_congr {W Δ σ args i f r} (h : AppTermsD W Δ σ args i f r)
    {args' : List U32} (heq : ∀ j < i, args'[j]? = args[j]?) :
    AppTermsD W Δ σ args' i f r := by
  induction h with
  | done => exact .done
  | next hi he ha _ ih =>
    exact .next ((heq _ (by omega)).trans hi) he ha (ih (fun j hj => heq j (by omega)))

/-- Evaluating the peeled head and applying all its arguments evaluates the original term. -/
theorem Peeled.eval {W root args head} (h : Peeled W root args head) {Δ σ f r}
    (hf : EvalD W Δ σ head f) (hr : AppTermsD W Δ σ args args.length f r) :
    EvalD W Δ σ root r := by
  induction h generalizing f with
  | done => cases hr; exact hf
  | @next args head g a h hn ih =>
    simp only [List.length_append, List.length_singleton] at hr
    cases hr with
    | next ht he ha hr =>
      have ht' : (args ++ [a])[args.length]? = some a := by simp
      rw [ht'] at ht
      cases ht
      exact ih (.app hn hf he ha) (hr.args_congr fun j hj => by
        simp [List.getElem?_append_left hj])

/-- Peeling into the spill vector appends the remaining application arguments. -/
theorem peel_apps_spill_spec (W : World) (root : U32)
    (self : nbe.View) (t : term.Terms) (s : nbe.Store) (en : env.Environment) (known : nbe.Known) :
    ∀ e spill out,
    nbe.View.peel_apps_loop0_loop0 self e t s en known spill = ok out →
    (∀ e n, nbe.View.node { self with t, s, env := en, known } e = ok n →
      W.node e = some n) →
    Peeled W root spill.val e → Peeled W root out.2.val out.1 := by
  partial_induct nbe.View.peel_apps_loop0_loop0
  intro loop ih e spill out h hn hp
  obtain ⟨node, hv, h⟩ := bind_eq_ok h
  have hw := hn e node hv
  cases node with
  | App f a =>
    obtain ⟨spill1, hpush, h⟩ := bind_eq_ok h
    apply ih f spill1 out h hn
    rw [Levels.vec_push_val hpush]
    exact hp.next hw
  | _ => cases Result.ok_injective h; exact hp

/-- Extending an empty vector with a slice copies its handles in order. -/
theorem extend_empty_u32 {empty result : alloc.vec.Vec U32} {args : Slice U32}
    (hempty : empty.val = [])
    (he : alloc.vec.Vec.extend_from_slice core.clone.CloneU32 empty args = ok result) :
    result.val = args.val := by
  unfold alloc.vec.Vec.extend_from_slice at he
  split at he
  · obtain ⟨copied, hcopy, he⟩ := bind_eq_ok he
    have hs := List.clone_spec (clone := core.clone.CloneU32.clone) (l := args.val)
      (by intros; rfl)
    rw [hcopy, WP.spec_ok] at hs
    cases Result.ok_injective he
    simpa [hempty] using hs.1
  · simp at he

/-- Updating the next inline cell extends the recorded argument prefix. -/
theorem array_update_prefix {buf buf' : Array U32 16#usize} {n : Usize} {a : U32}
    (hn : n.val < 16) (h : Array.update buf n a = ok buf') :
    buf'.val.take (n.val + 1) = buf.val.take n.val ++ [a] := by
  unfold Array.update at h
  split at h
  · simp at h
  · cases Result.ok_injective h
    have hlen : buf.val.length = 16 := buf.property
    simp [List.take_add_one, List.take_set, hn, hlen,
      List.set_eq_of_length_le]

/-- Inline peeling and spilling preserve the complete ordered application spine. -/
theorem peel_apps_inline_spec (W : World) (root : U32)
    (self : nbe.View) (t : term.Terms) (s : nbe.Store) (en : env.Environment) (known : nbe.Known)
    (spill : alloc.vec.Vec U32) (hempty : spill.val = [])
    (hnodes : ∀ e n, nbe.View.node { self with t, s, env := en, known } e = ok n →
      W.node e = some n) :
    ∀ e buf n out,
    nbe.View.peel_apps_loop0 self e t s en known buf spill n = ok out →
    n.val ≤ 16 → Peeled W root (buf.val.take n.val) e → Peeled W root out.2.1.val out.1 := by
  partial_induct nbe.View.peel_apps_loop0
  intro loop ih e buf n out h hle hp
  obtain ⟨node, hn, h⟩ := bind_eq_ok h
  have hw := hnodes e node hn
  have hsp : nbe.SPINE.val = 16 := by unfold nbe.SPINE; rfl
  cases node with
  | App f a =>
    simp only at h
    split at h
    · rename_i hn16
      have hn16 : n.val = 16 := by
        exact (congrArg (fun (x : Usize) => x.val) hn16).trans hsp
      obtain ⟨slice, hs, h⟩ := bind_eq_ok h
      simp only [lift] at hs
      cases Result.ok_injective hs
      obtain ⟨spill1, hcopy, h⟩ := bind_eq_ok h
      obtain ⟨⟨head, spill2⟩, hpeel, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hp1 : Peeled W root spill1.val e := by
        rw [extend_empty_u32 hempty hcopy]
        have hlen : buf.val.length = 16 := buf.property
        rw [hn16, List.take_of_length_le (show buf.val.length ≤ 16 by omega)] at hp
        simpa [Array.to_slice] using hp
      simpa [alloc.vec.Vec.deref] using
        peel_apps_spill_spec W root self t s en known e spill1 (head, spill2) hpeel hnodes hp1
    · rename_i hn16
      have hnlt : n.val < 16 := by
        have hne : n.val ≠ 16 := by
          intro heq
          apply hn16
          apply UScalar.eq_of_val_eq
          exact heq.trans hsp.symm
        omega
      obtain ⟨buf1, hupdate, h⟩ := bind_eq_ok h
      obtain ⟨n1, hadd, h⟩ := bind_eq_ok h
      have hn1 : n1.val = n.val + 1 := by
        have hs := UScalar.add_equiv n 1#usize
        rw [hadd] at hs
        exact hs.2.1
      apply ih f buf1 n1 out h (by omega)
      rw [hn1, array_update_prefix hnlt hupdate]
      exact hp.next hw
  | _ =>
    obtain ⟨slice, hs, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hs' := core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      (core.ops.range.RangeTo.mk n) buf.to_slice (by
        simpa [Array.to_slice, Array.length] using hle)
    rw [← Array.index_SliceIndexRangeToUsizeSlice, hs, WP.spec_ok] at hs'
    simpa [hs'.1, List.slice] using hp

/-- The generated spine peeler returns the original term's head and every argument in order. -/
theorem peel_apps_spec {W : World} {view : nbe.View} {e buf spill out}
    (hnodes : ∀ e n, nbe.View.node view e = ok n → W.node e = some n)
    (hempty : spill.val = []) (h : nbe.View.peel_apps view e buf spill = ok out) :
    Peeled W e out.1.2.val out.1.1 := by
  unfold nbe.View.peel_apps at h
  obtain ⟨⟨head, args, buf1, spill1⟩, hp, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  apply peel_apps_inline_spec W e view view.t view.s view.env view.known spill hempty
    (by simpa using hnodes) e buf 0#usize (head, args, buf1, spill1) hp (by decide)
  simpa using (Peeled.done (W := W) (root := e))

end Kernel.Proof.Nbe
