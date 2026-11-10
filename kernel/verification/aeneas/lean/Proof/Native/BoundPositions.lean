import Proof.Native.Positions
import Proof.Native.Parameters

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.Native

/-- Coherent structural names turn raw first-parameter positions into first
positions among the declaration's bound mathematical universe names. -/
theorem parameter_position_reads {e : env.Environment} {raw : List U32} {params : List Name}
    (hinj : ∀ a b nm, Spec.CNameReads e a nm → Spec.CNameReads e b nm → a = b)
    (hr : List.Forall₂ (Spec.CNameReads e) raw params) {a : U32} {nm : Name}
    (hn : Spec.CNameReads e a nm) :
    raw.findIdx? (fun p => decide (p = a)) = params.findIdx? (fun p => decide (p = nm)) := by
  induction hr with
  | nil => rfl
  | @cons p headName raw params hp hr ih =>
    have he : p = a ↔ headName = nm :=
      ⟨fun h => by subst p; exact hp.functional hn,
        fun h => hinj p a nm (h ▸ hp) hn⟩
    simp only [List.findIdx?_cons, decide_eq_true_eq, he, ih]

private theorem subst_param_none (params : List Name) (us : List Level) (nm : Name)
    (h : params.findIdx? (fun p => decide (p = nm)) = none) :
    Level.subst params us (.param nm) = .param nm := by
  induction params generalizing us with
  | nil => rfl
  | cons p ps ih =>
    cases us with
    | nil => rfl
    | cons u us =>
      by_cases he : p = nm
      · simp [List.findIdx?_cons, he] at h
      · have ht : ps.findIdx? (fun p => decide (p = nm)) = none := by
          simpa only [List.findIdx?_cons, he, decide_false, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff] using h
        simpa only [Level.subst, Level.subst.go, he, ↓reduceIte] using ih us ht

private theorem subst_param_some (params : List Name) (us : List Level) (nm : Name) (i : Nat)
    (h : params.findIdx? (fun p => decide (p = nm)) = some i) {u : Level}
    (hu : us[i]? = some u) : Level.subst params us (.param nm) = u := by
  induction params generalizing us i with
  | nil => simp at h
  | cons p ps ih =>
    cases us with
    | nil => simp at hu
    | cons v us =>
      by_cases he : p = nm
      · simp only [List.findIdx?_cons, he, decide_true, ↓reduceIte, Option.some.injEq] at h
        subst i
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
        subst u
        simp [Level.subst, Level.subst.go, he]
      · simp only [List.findIdx?_cons, he, decide_false, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨j, hj, rfl⟩ := h
        simpa only [Level.subst, Level.subst.go, he, ↓reduceIte] using ih us j hj hu

/-- The matcher's parameter test: bound parameters compare by first position;
unbound parameters compare by structural name. Mixed binding status fails. -/
def ParameterAlignment (m : native.Match) (a b : U32) : Prop :=
  match m.params.val.findIdx? (fun p => decide (p = a)),
      m.reference_params.val.findIdx? (fun p => decide (p = b)) with
  | some i, some j => i = j
  | none, none => native.Match.name m a b = ok true
  | _, _ => False

/-- The result relation of the two generated parameter-position scans. -/
def ScannedParameterAlignment (m : native.Match) (a b : U32)
    (pa pb : Option Usize) : Prop :=
  match pa, pb with
  | some i, some j => i = j
  | none, none => native.Match.name m a b = ok true
  | _, _ => False

/-- Successful raw position scans establish the matcher's mathematical
parameter alignment without inspecting either declaration's bound names. -/
theorem parameterAlignment_of_scans {m : native.Match} {a b : U32}
    {pa pb : Option Usize × core.slice.iter.Iter U32}
    (ha : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
      native.Match.level.closure.Insts.CoreOpsFunctionFnMutTupleShared2U32Bool
      ⟨m.params, 0⟩ a = ok pa)
    (hb : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
      native.Match.level.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2U32Bool
      ⟨m.reference_params, 0⟩ b = ok pb)
    (hs : ScannedParameterAlignment m a b pa.1 pb.1) : ParameterAlignment m a b := by
  unfold ParameterAlignment
  rw [← actual_position_eq ha, ← reference_position_eq hb]
  cases hpa : pa.1 <;> cases hpb : pb.1 <;>
    simp_all only [ScannedParameterAlignment, Option.map_none, Option.map_some]

/-- Positional parameter matching preserves the exact instantiated level
syntax. The two declarations bind their universe names independently; their
common universe arguments are substituted at the corresponding positions. -/
theorem parameterAlignment_subst {m : native.Match} {a b : U32} {A B : Name}
    {ps qs : List Name}
    (hw : Spec.ArenaWF m.env.name_keys) (hw' : Spec.ArenaWF m.reference.input.env.name_keys)
    (hia : ∀ a b nm, Spec.CNameReads m.env a nm → Spec.CNameReads m.env b nm → a = b)
    (hib : ∀ a b nm, Spec.CNameReads m.reference.input.env a nm →
      Spec.CNameReads m.reference.input.env b nm → a = b)
    (hp : List.Forall₂ (Spec.CNameReads m.env) m.params.val ps)
    (hq : List.Forall₂ (Spec.CNameReads m.reference.input.env) m.reference_params.val qs)
    (ha : Spec.CNameReads m.env a A) (hb : Spec.CNameReads m.reference.input.env b B)
    (hm : ParameterAlignment m a b) (us : List Level) (hu : us.length = ps.length) :
    Level.subst ps us (.param A) = Level.subst qs us (.param B) := by
  unfold ParameterAlignment at hm
  rw [parameter_position_reads hia hp ha, parameter_position_reads hib hq hb] at hm
  cases hpa : ps.findIdx? (fun p => decide (p = A)) with
  | none =>
    cases hpb : qs.findIdx? (fun p => decide (p = B)) with
    | none =>
      simp only [hpa, hpb] at hm
      obtain rfl := match_name_reads hw hw' ha hb hm
      rw [subst_param_none ps us A hpa, subst_param_none qs us A hpb]
    | some j => simp only [hpa, hpb] at hm
  | some i =>
    cases hpb : qs.findIdx? (fun p => decide (p = B)) with
    | none => simp only [hpa, hpb] at hm
    | some j =>
      simp only [hpa, hpb] at hm
      subst j
      have hilt := (List.findIdx?_eq_some_iff_getElem.mp hpa).choose
      have hil : i < us.length := by omega
      rw [subst_param_some ps us A i hpa (List.getElem?_eq_getElem hil),
        subst_param_some qs us B i hpb (List.getElem?_eq_getElem hil)]

end Kernel.Proof.Native
