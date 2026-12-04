module

public import LeapRefinement.Session.ShapeCalls

/-!
# T2: one growing diagram realizes every observation of a reachable prefix

The session keeps a single diagram. It starts with the private seed at every fresh cut. A call
whose opening flush settles an input's queue extends the diagram along the queue, one submission
at a time, each by the open settlement obligation of the submission's kind; no other call adds a
cut. Every world, once added, stays, so every earlier observation stays exact. Any selection of
observations is realized by this diagram.
-/

@[expose] public section

open Aeneas Aeneas.Std Metalean Metalean.Checker.Value

namespace Leap.EndStatement

/-! ### Open semantic obligations -/

/-- The kind of a queued submission, which decides who owes its settlement. -/
inductive RecordKind where
  | constant
  | quotient
  | inductive
  | flagged
  deriving DecidableEq

/-- Safe axioms, definitions, theorems and opaques are constants; unsafe and partial submissions,
mutual blocks included, are flagged. -/
def recordKind (q : SubmittedRecord) : RecordKind :=
  if q.captured.submittedSafe then
    match q.captured.decl with
    | .Quotient _ _ => .quotient
    | .Inductive _ => .inductive
    | _ => .constant
  else .flagged

/-- Settlement of one queued submission of kind `k`: when a call's opening flush settles the
queue `pre ++ q :: rest` of a live input, and the diagram so far realizes every cut it has with
the cut before `q` among them, a world at the cut after `q` realizes that cut. -/
def SettleObligation (fullInd : Bool) (A : Call → Prop) (k : RecordKind) : Prop :=
  ∀ (p : RustPrefix) (ev : CallEvent) (iid : InputId) (ij : InputJournal)
    (pre rest : List SubmittedRecord) (q : SubmittedRecord) (D : Diagram)
    (hh : D.inDom (ij.H.appendSubmitted pre)),
    Reachable A (p ++ [ev]) → SessionInv p → (journal p).inputs iid = some ij →
    ij.Q = pre ++ q :: rest → SettlesQueue iid ev → recordKind q = k →
    (∀ h (hh' : D.inDom h), CutOKCore fullInd D h hh') →
    ¬ D.inDom (.snoc (ij.H.appendSubmitted pre) q) →
    ∃ W, CutOKCore fullInd (D.extend (.snoc (ij.H.appendSubmitted pre) q) W hh)
      (.snoc (ij.H.appendSubmitted pre) q) (D.extend_self _ _ _)

/-- A successful query's semantic postcondition in the world of its settled cut. -/
def QueryObligation (fullInd : Bool) (A : Call → Prop) : Prop :=
  ∀ (p : RustPrefix) (ev : CallEvent) (iid : InputId) (ij : InputJournal) (kind : QueryKind)
    (params : List U32) (a1 : U32) (a2 : Option U32) (n : Usize) (res : QueryResultVal)
    (pa qa : CapturedArenas) (D : Diagram) (hh : D.inDom (ij.H.appendSubmitted ij.Q)),
    Reachable A (p ++ [ev]) → SessionInv p → (journal p).inputs iid = some ij →
    Obs.queryObs p.length iid (ij.H.appendSubmitted ij.Q) kind params a1 a2 n res pa qa ∈
      (advance (journal p) ev).2 →
    (∀ h (hh' : D.inDom h), CutOKCore fullInd D h hh') →
    QueryPost (D.world _ hh) iid p.length kind params a1 a2 n res pa qa

/-- Open semantic obligations for the M1–M3 alphabet `A`; `fullInd` selects the full inductive
correspondence or the named positional judgment. -/
structure SemanticObligations (fullInd : Bool) (A : Call → Prop) : Prop where
  settleConstant : SettleObligation fullInd A .constant
  settleQuotient : SettleObligation fullInd A .quotient
  settleInductive : SettleObligation fullInd A .inductive
  settleFlagged : SettleObligation fullInd A .flagged
  query : QueryObligation fullInd A

theorem SemanticObligations.settle {fullInd : Bool} {A : Call → Prop}
    (obl : SemanticObligations fullInd A) (k : RecordKind) : SettleObligation fullInd A k := by
  cases k
  · exact obl.settleConstant
  · exact obl.settleQuotient
  · exact obl.settleInductive
  · exact obl.settleFlagged

/-! ### The session diagram -/

/-- The private seed at every fresh cut. -/
noncomputable def seedDiagram : Diagram where
  inDom h := ∃ i, h = .fresh i
  closed h hh := by obtain ⟨i, rfl⟩ := hh; trivial
  world _ _ := freshWorld

/-- The semantic session invariant: the diagram realizes every cut it has, every observation so
far, every live settled cut and frame, and every fresh cut. -/
structure SemInv (fullInd : Bool) (p : RustPrefix) (D : Diagram) : Prop where
  cutOK : ∀ h (hh : D.inDom h), CutOKCore fullInd D h hh
  obs : ∀ o ∈ observations p, ExactIn fullInd D o
  live : ∀ iid ij, (journal p).inputs iid = some ij → D.inDom ij.H ∧ ∀ fr ∈ ij.frames, D.inDom fr.cut
  fresh : ∀ i, D.inDom (.fresh i)

theorem SemInv.nil (fullInd : Bool) : SemInv fullInd ([] : RustPrefix) seedDiagram where
  cutOK h hh := by
    obtain ⟨i, rfl⟩ := hh
    exact cutOK_fresh fullInd _ i _ rfl
  obs o ho := by simp [observations_nil] at ho
  live iid ij h := by simp [journal_nil, Journal.empty] at h
  fresh i := ⟨i, rfl⟩

theorem appendSubmitted_snoc (h : HistoryCut) (pre : List SubmittedRecord) (q : SubmittedRecord) :
    h.appendSubmitted (pre ++ [q]) = .snoc (h.appendSubmitted pre) q := by
  simp [HistoryCut.appendSubmitted, List.foldl_append]

/-- Settling a queue extends the diagram along it, one submission at a time. -/
theorem settle_chain {fullInd : Bool} {A : Call → Prop} (obl : SemanticObligations fullInd A)
    {p : RustPrefix} {ev : CallEvent} {iid : InputId} {ij : InputJournal}
    (hR : Reachable A (p ++ [ev])) (hI : SessionInv p) (hj : (journal p).inputs iid = some ij)
    (hq : SettlesQueue iid ev) :
    ∀ (pre : List SubmittedRecord), (∃ rest, ij.Q = pre ++ rest) → ∀ D : Diagram,
      (∀ h (hh : D.inDom h), CutOKCore fullInd D h hh) → D.inDom ij.H →
      ∃ D', D.Le D' ∧ (∀ h (hh : D'.inDom h), CutOKCore fullInd D' h hh) ∧
        D'.inDom (ij.H.appendSubmitted pre) := by
  intro pre
  induction pre using List.reverseRecOn with
  | nil => intro _ D hD hH; exact ⟨D, .refl D, hD, hH⟩
  | append_singleton pre q ih =>
    rintro ⟨rest, hrest⟩ D hD hH
    obtain ⟨D₁, hle₁, hD₁, hin₁⟩ := ih ⟨q :: rest, by simp [hrest]⟩ D hD hH
    rw [appendSubmitted_snoc]
    by_cases hnew : D₁.inDom (.snoc (ij.H.appendSubmitted pre) q)
    · exact ⟨D₁, hle₁, hD₁, hnew⟩
    · obtain ⟨W, hW⟩ := obl.settle (recordKind q) p ev iid ij pre rest q D₁ hin₁ hR hI hj
        (by simp [hrest]) hq rfl hD₁ hnew
      let h' : HistoryCut := .snoc (ij.H.appendSubmitted pre) q
      refine ⟨D₁.extend h' W hin₁, hle₁.trans (D₁.extend_le h' W hin₁), ?_,
        D₁.extend_self h' W hin₁⟩
      intro h hh
      rcases hh with hold | rfl
      · exact (hD₁ h hold).mono (D₁.extend_le h' W hin₁)
      · exact hW

theorem SettlesQueue.unique {a b : InputId} {ev : CallEvent} (ha : SettlesQueue a ev)
    (hb : SettlesQueue b ev) : a = b := by
  rcases ev with ⟨c, pre, ret, post, obs⟩
  cases c <;> cases ret <;> simp only [SettlesQueue] at ha hb <;>
    first
    | exact ha.symm.trans hb
    | exact ha.1.symm.trans hb.1

theorem erased_some {s0 : Journal} {dropped : List InputId} {iid : InputId} {ij : InputJournal}
    (h : (erasedJournal s0 dropped).inputs iid = some ij) : s0.inputs iid = some ij := by
  rw [erasedJournal_inputs] at h
  split at h
  · simp at h
  · exact h

/-- One call preserves the semantic invariant, growing the diagram. -/
theorem step_sem {fullInd : Bool} {A : Call → Prop} (obl : SemanticObligations fullInd A)
    {p : RustPrefix} {ev : CallEvent} {D : Diagram} (hR : Reachable A (p ++ [ev]))
    (hI : SessionInv p) (hT1 : ∀ o ∈ observations (p ++ [ev]), PhysicalAt (p ++ [ev]) o)
    (hS : SemInv fullInd p D) : ∃ D', D.Le D' ∧ SemInv fullInd (p ++ [ev]) D' := by
  -- The settled cut, if the call settles a queue.
  have hset : ∃ D₁ : Diagram, D.Le D₁ ∧ (∀ h (hh : D₁.inDom h), CutOKCore fullInd D₁ h hh) ∧
      ∀ iid ij, SettlesQueue iid ev → (journal p).inputs iid = some ij →
        D₁.inDom (ij.H.appendSubmitted ij.Q) := by
    by_cases hx : ∃ iid ij, SettlesQueue iid ev ∧ (journal p).inputs iid = some ij
    · obtain ⟨iid, ij, hq, hj⟩ := hx
      obtain ⟨D₁, hle, hD₁, hin⟩ := settle_chain obl hR hI hj hq ij.Q ⟨[], by simp⟩ D hS.cutOK
        (hS.live iid ij hj).1
      refine ⟨D₁, hle, hD₁, fun iid' ij' hq' hj' => ?_⟩
      obtain rfl := SettlesQueue.unique hq hq'
      rw [hj] at hj'
      cases hj'
      exact hin
    · push Not at hx
      exact ⟨D, .refl D, hS.cutOK, fun iid ij hq hj => absurd hj (hx iid ij hq)⟩
  obtain ⟨D₁, hle, hD₁, hsettled⟩ := hset
  have inD : ∀ {h}, D.inDom h → D₁.inDom h := fun hh => (hle _ hh).1
  have hlive := hS.live
  have cut : ∀ {h}, D₁.inDom h → ∃ hh : D₁.inDom h, CutOKCore fullInd D₁ h hh :=
    fun hh => ⟨hh, hD₁ _ hh⟩
  have hshape := shapeAt (erasedJournal (journal p) ev.hostObs.droppedInputs) (journal p).nextEvent ev
  unfold ShapeAt at hshape
  rw [← advance_eq, journal_nextEvent] at hshape
  obtain ⟨hentries, hobs⟩ := hshape
  -- Live cuts after the call.
  have hlive' : ∀ iid ij, (journal (p ++ [ev])).inputs iid = some ij →
      D₁.inDom ij.H ∧ ∀ fr ∈ ij.frames, D₁.inDom fr.cut := by
    intro iid' ij' h'
    rw [journal_snoc] at h'
    rcases hentries iid' ij' h' with ⟨ij, hs, hm⟩ | ⟨hfresh, hfr⟩
    · have hj := erased_some hs
      obtain ⟨hH, hF⟩ := hlive iid' ij hj
      rcases hm with ⟨hH', hF'⟩ | ⟨hq, hH', hF'⟩ | ⟨fr, hfr, hH', hF'⟩
      · exact ⟨hH' ▸ inD hH, fun f hf => inD (hF f (hF' ▸ hf))⟩
      · refine ⟨hH' ▸ hsettled iid' ij hq hj, fun f hf => ?_⟩
        rcases hF' f hf with hf | hf
        · exact inD (hF f hf)
        · exact hf ▸ hH' ▸ hsettled iid' ij hq hj
      · exact ⟨hH' ▸ inD (hF fr hfr), fun f hf => inD (hF f (hF' f hf))⟩
    · exact ⟨hfresh ▸ inD (hS.fresh iid'), by simp [hfr]⟩
  refine ⟨D₁, hle, ⟨hD₁, ?_, hlive', fun i => inD (hS.fresh i)⟩⟩
  intro o ho
  rw [observations_snoc] at ho
  rcases List.mem_append.mp ho with ho | ho
  · exact (hS.obs o ho).mono hle
  have hoT1 : PhysicalAt (p ++ [ev]) o := hT1 o (by rw [observations_snoc]; exact List.mem_append_right _ ho)
  simp only [stepObs, List.mem_append, List.mem_singleton] at ho
  rcases ho with (rfl | ho) | ho
  · trivial
  · -- The call's own observations.
    rcases hobs o ho with ⟨r, rfl⟩ | ⟨iid, ij, hs, hk⟩
    · exact absurd hoT1 id
    have hj := erased_some hs
    obtain ⟨hH, hF⟩ := hlive iid ij hj
    rcases hk with ⟨pred, sub, rfl⟩ | ⟨Q, d, a, ex, δ, rfl⟩ | ⟨a, rfl⟩ | ⟨a, hq, rfl⟩ |
        ⟨fr, hfr, a, rfl⟩ | ⟨k, ps, a1, a2, n, res, pa, qa, hq, rfl⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, hx, _⟩ := hoT1
      exact ⟨cut (inD hH), hx.trivFp⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, hdup, hr, hrm⟩ := hoT1
      exact ⟨cut (inD hH), hdup.trivFp, hr, hrm⟩
    · exact cut (inD hH)
    · exact cut (hsettled iid ij hq hj)
    · exact cut (inD (hF fr hfr))
    · have hin := hsettled iid ij hq hj
      exact ⟨hin, hD₁ _ hin, obl.query p ev iid ij k ps a1 a2 n res pa qa D₁ hin hR hI hj ho hD₁⟩
  · -- Current-state observations of every live input.
    obtain ⟨iid, ij, hij, ho⟩ := mem_current ho
    rw [← journal_snoc] at hij
    obtain ⟨hH, hF⟩ := hlive' iid ij hij
    rcases ho with rfl | ⟨fr, hfr, rfl⟩
    · exact cut hH
    · exact cut (hF fr hfr)

/-- T2 core: on every reachable prefix one diagram realizes every observation. -/
theorem session_semantic {fullInd : Bool} {A : Call → Prop} (pobl : PhysicalObligations A)
    (sobl : SemanticObligations fullInd A) (p : RustPrefix) (hR : Reachable A p) :
    ∃ D, SemInv fullInd p D := by
  induction p using List.reverseRecOn with
  | nil => exact ⟨seedDiagram, SemInv.nil fullInd⟩
  | append_singleton p ev ih =>
    obtain ⟨D, hD⟩ := ih hR.of_snoc.1
    obtain ⟨hI, -⟩ := session_physical pobl p hR.of_snoc.1
    obtain ⟨D', -, hD'⟩ := step_sem sobl hR hI (session_physical pobl _ hR).2 hD
    exact ⟨D', hD'⟩

/-- The world family a session diagram gives any selection. -/
def SemInv.family {fullInd : Bool} {p : RustPrefix} {D : Diagram} (hS : SemInv fullInd p D)
    (J : Selection p) : WorldFamily p J where
  diagram := D
  coversReq h hh := by
    obtain ⟨j, -, hRoot, hmem, hpred⟩ := hh
    exact Diagram.inDom_of_cutPred hpred
      ((hS.obs _ (List.getElem_mem j.isLt)).support hRoot hmem)

theorem SemInv.familyOK {fullInd : Bool} {p : RustPrefix} {D : Diagram} (hS : SemInv fullInd p D)
    (J : Selection p) : FamilyOKCore fullInd (hS.family J) := by
  refine ⟨?_, fun h hh => hS.cutOK h _, fun j _ => ?_⟩
  · intro h hh
    obtain ⟨_, _, hcat, _⟩ := hS.cutOK h hh
    exact ⟨hcat.1, hcat.2.1, hcat.2.2.1⟩
  · rw [exactAtCore_iff]
    exact hS.obs _ (List.getElem_mem j.isLt)

/-! ### The conditional composition -/

/-- Every open obligation of the M1–M3 session theorem for alphabet `A`. -/
structure OpenObligations (fullInd : Bool) (A : Call → Prop) : Prop where
  physical : PhysicalObligations A
  semantic : SemanticObligations fullInd A
  witnesses : M1Witnesses

theorem kernel_sound_core_of_obligations {fullInd : Bool} {A : Call → Prop}
    (obl : OpenObligations fullInd A) :
    M1Witnesses ∧ ∀ p : RustPrefix, (∀ ev ∈ p, A ev.call) → ExecPinnedSlice p → Live p →
      (∀ o ∈ observations p, PhysicalAt p o) ∧
      ∀ (J : Selection p), ∃ D : WorldFamily p J, FamilyOKCore fullInd D := by
  refine ⟨obl.witnesses, fun p hA hE hL => ⟨kernel_physical obl.physical p hA hE hL, fun J => ?_⟩⟩
  obtain ⟨D, hD⟩ := session_semantic obl.physical obl.semantic p ⟨hA, hE, hL⟩
  exact ⟨hD.family J, hD.familyOK J⟩

/-- The conditional session theorem: `KernelSound A` for an M1–M3 alphabet from the open
obligations. This is an integration theorem, not a result: its hypotheses are the open fields. -/
theorem kernel_sound_of_obligations {A : Call → Prop} (obl : OpenObligations true A) :
    KernelSound A :=
  kernel_sound_core_of_obligations obl

/-- The named positional variant from the open obligations with the positional inductive arm. -/
theorem positional_sound_of_obligations {A : Call → Prop} (obl : OpenObligations false A) :
    PositionalInductiveOnlySound A :=
  kernel_sound_core_of_obligations obl

end Leap.EndStatement
