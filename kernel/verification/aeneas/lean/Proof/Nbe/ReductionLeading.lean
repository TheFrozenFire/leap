import Proof.Nbe.ReductionDefinition
import Proof.Nbe.ReductionK
import Proof.Levels.Positive

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The leading-argument reader preserves the codes and origins on both sides of its split. -/
def NeedsBR.LeadingArgsSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ (view : nbe.View) G sp es key o args rest, HandlesOK W G.handles ⟨names, view.s, view.env⟩ →
    Reads ⟨names, view.s, view.env⟩ .spine sp es → (G.handles.spine sp).Refines o →
    (∀ k, key k → CElim.BelowAll k es) → nbe.View.leading_args view sp = ok (args, rest) →
    ArgsIn ⟨names, view.s, view.env⟩ G key o args.data.val (leadingArgs es).1 ∧
    List.Forall₂ (Reads ⟨names, view.s, view.env⟩ .elim) rest.data.val (leadingArgs es).2 ∧
    ElimsOrigins G.handles o rest.data.val ∧ (∀ k, key k → CElim.BelowAll k (leadingArgs es).2)

/-- Stored elimination origins persist when their readings survive store growth. -/
theorem ElimsOrigins.grow {R R' G G' o els es}
    (ho : ElimsOrigins G.handles o els) (hr : List.Forall₂ (Reads R .elim) els es)
    (hx : StoreExtends R R') (hg : GhostExtends G G' R) : ElimsOrigins G'.handles o els := by
  induction hr with
  | nil => intro v hv; cases hv
  | @cons el ce els es he ht ih =>
    intro v hv
    rcases List.mem_cons.mp hv with hv | hv
    · subst el
      cases he with
      | app hr => rw [hg.val_read hr]; exact ho v (by simp)
    · exact ih (fun v hv => ho v (List.mem_cons_of_mem _ hv)) v hv

/-- A successful argument index gives the corresponding code, scope and origin. -/
theorem ArgsIn.index {R G key o vs codes v} {i : Nat} (ha : ArgsIn R G key o vs codes)
    (hv : vs[i]? = some v) : ∃ a, codes[i]? = some a ∧ ReadsVal R v a ∧ ScopedBy key a ∧
      (G.handles.val v).Refines o := by
  induction ha generalizing i with
  | nil => simp at hv
  | @cons x a xs args hx hxs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero] at hv
      cases hv
      exact ⟨a, rfl, hx⟩
    | succ i => exact ih (by simpa using hv)

/-- A successful small-vector index is its list index. -/
theorem smallvec_index {args : smallvec.SmallVec (Array nbe.V 8#usize) nbe.V} {i : Std.Usize} {v}
    (h : smallvec.SmallVec.Insts.CoreOpsIndexIndex.index
      (ArrayT8.Insts.SmallvecArray nbe.V) (core.slice.index.SliceIndexUsizeSlice nbe.V) args i = ok v) :
    args.data.val[i.val]? = some v := by
  simp only [smallvec.SmallVec.Insts.CoreOpsIndexIndex.index,
    smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref, Slice.index_usize,
    Slice.getElem?_Usize_eq] at h
  split at h
  · simp at h
  · cases Result.ok_injective h
    assumption

/-- A successful suffix slice contains exactly the remaining arguments. -/
theorem smallvec_suffix {args : smallvec.SmallVec (Array nbe.V 8#usize) nbe.V}
    {n : Std.Usize} {tail : Slice nbe.V}
    (h : smallvec.SmallVec.Insts.CoreOpsIndexIndex.index
      (ArrayT8.Insts.SmallvecArray nbe.V) (core.slice.index.SliceIndexRangeFromUsizeSlice nbe.V)
      args ⟨n⟩ = ok tail) : n.val ≤ args.data.val.length ∧ tail.val = args.data.val.drop n.val := by
  simp only [smallvec.SmallVec.Insts.CoreOpsIndexIndex.index,
    smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref, core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h
  split at h
  · rename_i hb
    cases Result.ok_injective h
    exact ⟨by simpa [alloc.vec.Vec.val] using hb, by simp [List.slice, alloc.vec.Vec.val]⟩
  · simp at h

/-- A positive stored universe is positive at every valuation of its reading. -/
theorem Rd.LvlReads.positive {R : Rd} {i : Std.U32} {u : Lvl} (hr : R.LvlReads i u)
    (storage : Spec.ArenaWF R.s.u.levels)
    (h : term.Universes.positive R.s.u i = ok true) : u.Positive := by
  obtain ⟨l, hl, rfl⟩ := hr
  exact Levels.definitely_positive_sound storage hl h

private theorem as_str_bytes {s : String} {raw : Str}
    (h : alloc.string.String.as_str s = ok raw) :
    raw.val.map (fun b => UInt8.ofNat b.val) = s.toByteArray.toList := by
  unfold alloc.string.String.as_str StdModel.strOfString at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    simp [List.map_map, Function.comp_def]
  · simp_all

private theorem byte_list_loop (bytes : ByteArray) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop bytes i acc = acc.reverse ++ bytes.data.toList.drop i := by
  rw [ByteArray.toList.loop]
  split
  · next hi =>
    rw [byte_list_loop bytes (i + 1)]
    have hd : bytes.data.toList.drop i = bytes.get! i :: bytes.data.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (show i < bytes.data.toList.length by simpa using hi)]
      simp [ByteArray.get!, hi]
    simp [List.reverse_cons, List.append_assoc, hd]
  · next hi =>
    have he : bytes.data.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt hi)
    simp [he]
termination_by bytes.size - i

private theorem byte_list_eq (bytes : ByteArray) : bytes.toList = bytes.data.toList := by
  simpa [ByteArray.toList] using byte_list_loop bytes 0 []

theorem string_as_str_injective {a b : String} {x y : Str}
    (ha : alloc.string.String.as_str a = ok x)
    (hb : alloc.string.String.as_str b = ok y) (he : x = y) : a = b := by
  have hh := (as_str_bytes ha).symm.trans (he ▸ as_str_bytes hb)
  exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (by simpa only [byte_list_eq] using hh)))

private theorem as_str_toStr (s : String) (hb : s.toByteArray.size ≤ U32.max) :
    alloc.string.String.as_str s = ok (toStr s) := by
  have hb' : s.toByteArray.size ≤ Usize.max := hb.trans (by scalar_tac)
  unfold alloc.string.String.as_str StdModel.strOfString
  dsimp only
  simp only [List.length_map, ByteArray.length_toList, dite_eq_left hb']
  rw [toStr_eq s hb]
  rfl

/-- The class reader agrees with the world's declaration lookup. -/
theorem StructuralWorldMatches.classRead {W names en n cls} (hw : StructuralWorldMatches W names en)
    (h : nbe.View.class ⟨en.t, en.s, en.nodes, en.meta, en.env, en.locals.deref, en.known⟩ n = ok cls) :
    cls = W.cls n := by
  unfold nbe.View.class at h
  simp only [alloc.sync.Arc.deref, lift, bind_ok] at h
  obtain ⟨decl, hd, h⟩ := bind_eq_ok h
  change Spec.lookupDecl en.env n = ok decl at hd
  rcases hw.decls n with ⟨d, di, hd', hdi, hread⟩ | ⟨hd', hdi⟩
  · rw [hd'] at hd
    cases Result.ok_injective hd
    simp [core.option.Option.map,
      nbe.View.class.closure.Insts.CoreOpsFunctionFnOnceTupleShared2ArcDeclShared3Kind.call_once,
      alloc.sync.Arc.deref, lift, bind_ok] at h
    rw [World.cls, hdi, classOf, hread.kind]
    cases hk : d.kind <;> simp only [hk] at h ⊢
    all_goals repeat' (first | dsimp! at h | simp only [bind_ok] at h)
    all_goals try exact (Result.ok_injective h).symm
    all_goals try exact h.symm
    rename_i kind
    obtain ⟨text, htext, h⟩ := bind_eq_ok h
    have liftEq : text = toStr "lift" ↔ kind = "lift" := by
      constructor
      · exact fun he => string_as_str_injective htext (as_str_toStr "lift" (by rw [U32.max_eq]; decide +kernel)) he
      · intro he; subst kind; exact Result.ok_injective (htext.symm.trans (as_str_toStr "lift" (by rw [U32.max_eq]; decide +kernel)))
    have indEq : text = toStr "ind" ↔ kind = "ind" := by
      constructor
      · exact fun he => string_as_str_injective htext (as_str_toStr "ind" (by rw [U32.max_eq]; decide +kernel)) he
      · intro he; subst kind; exact Result.ok_injective (htext.symm.trans (as_str_toStr "ind" (by rw [U32.max_eq]; decide +kernel)))
    have ctorEq : text = toStr "ctor" ↔ kind = "ctor" := by
      constructor
      · exact fun he => string_as_str_injective htext (as_str_toStr "ctor" (by rw [U32.max_eq]; decide +kernel)) he
      · intro he; subst kind; exact Result.ok_injective (htext.symm.trans (as_str_toStr "ctor" (by rw [U32.max_eq]; decide +kernel)))
    simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok, decide_eq_true_eq, liftEq, indEq, ctorEq] at h
    split at h <;> simp_all
    all_goals (repeat' (first | split at h | simp_all))
  · rw [hd'] at hd
    cases Result.ok_injective hd
    simp only [core.option.Option.map, bind_ok] at h
    cases Result.ok_injective h
    simp [World.cls, hdi, classOf]

end Kernel.Proof.Nbe
