import Proof.Levels.Constructors
import Proof.Levels.Scope

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Levels

/-- The first matching universe parameter determines its replacement. -/
def selected : List U32 → List U32 → U32 → Option U32
  | p :: ps, a :: args, n => if p = n then some a else selected ps args n
  | _, _, _ => none

private theorem drop_of_get {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : xs.drop i = x :: xs.drop (i + 1) := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hi, hx]

private theorem slice_index {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h <;> simp_all

/-- The generated lookup loop selects the first matching parameter in its remaining suffix. -/
theorem lookup_loop_spec (ps args : Slice U32) (n : U32)
    (hlen : ps.val.length = args.val.length) :
    ∀ i out, verified_level_subst.lookup_loop ps args n i = ok out →
      out = selected (ps.val.drop i.val) (args.val.drop i.val) n := by
  partial_induct verified_level_subst.lookup_loop
  intro loop ih i out h
  dsimp only at h
  split at h
  · obtain ⟨p, hp, h⟩ := bind_eq_ok h
    have hp' := slice_index hp
    split at h
    · obtain ⟨a, ha, h⟩ := bind_eq_ok h
      have ha' := slice_index ha
      cases Result.ok_injective h
      rw [drop_of_get hp', drop_of_get ha', selected]
      simp_all
    · obtain ⟨j, hj, h⟩ := bind_eq_ok h
      have hs := UScalar.add_equiv i 1#usize
      rw [hj] at hs
      simp only [Result.match.ok] at hs
      have hi := ih j out h
      have hai : i.val < args.val.length := by scalar_tac
      rw [drop_of_get hp', List.drop_eq_getElem_cons hai, selected]
      split
      · simp_all
      · simpa [hs.2.1] using hi
  · cases Result.ok_injective h
    have hi : ps.val.length ≤ i.val := by scalar_tac
    have hi' : args.val.length ≤ i.val := by omega
    simp [List.drop_eq_nil_iff.mpr hi, List.drop_eq_nil_iff.mpr hi', selected]

theorem lookup_spec {ps args n out}
    (hlen : ps.val.length = args.val.length)
    (h : verified_level_subst.lookup ps args n = ok out) :
    out = selected ps.val args.val n := by
  simpa using lookup_loop_spec ps args n hlen 0#usize out h

/-- Canonical name handles: equal structural names have equal handles. This is a name-arena invariant, independent of universe interning. -/
def NamesInjective (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ p q n m, NameReads names p n → NameReads names q m →
    ConLeche.Name.ofLeanName n = ConLeche.Name.ofLeanName m → p = q

/-- First-match selection agrees with con-leche's structural parameter substitution. -/
theorem selected_subst {names source ps ks args vs p ln}
    (hinj : NamesInjective names) (hp : ParamsRead names ps ks)
    (ha : List.Forall₂ (LevelReads names source) args vs)
    (hlen : ps.length = args.length) (hn : NameReads names p ln) :
    match selected ps args p with
    | none => ConLeche.Level.subst.go ks vs (ConLeche.Name.ofLeanName ln) =
        .param (ConLeche.Name.ofLeanName ln)
    | some i => LevelReads names source i
        (ConLeche.Level.subst.go ks vs (ConLeche.Name.ofLeanName ln)) := by
  induction hp generalizing args vs with
  | nil => simp [selected, ConLeche.Level.subst.go]
  | @cons q k ps ks hq hps ih =>
    cases ha with
    | nil => simp at hlen
    | @cons a v args vs hv hvs =>
      obtain ⟨nm, hnm, rfl⟩ := hq
      by_cases he : q = p
      · subst q
        have hnm' := hn.functional hnm
        subst nm
        simpa [selected, ConLeche.Level.subst.go] using hv
      · have hne : ConLeche.Name.ofLeanName nm ≠ ConLeche.Name.ofLeanName ln := by
          intro h
          exact he (hinj q p nm ln hnm hn h)
        simpa [selected, he, ConLeche.Level.subst.go, hne] using
          ih hvs (by simpa using hlen)

/-- The universe substitution postcondition also covers a representation-exhaustion return. -/
def SubstPost (names : verified_arena.Arena env.NameKey)
    (source : verified_arena.Arena level_ast.Univ) (ks : List ConLeche.Name)
    (vs : List ConLeche.Level) (u : ConLeche.Level)
    (out : Option U32 × verified_arena.Arena level_ast.Univ ×
      verified_interner.Interner level_ast.Univ U32) : Prop :=
  LevelArenaWF names out.2.1 ∧ ArenaExtends source out.2.1 ∧
    ∀ i, out.1 = some i → EvalReads names out.2.1 i (ConLeche.Level.subst ks vs u)

/-- The generated substitution preserves existing readings and implements con-leche substitution at every natural valuation. -/
theorem substitute_spec {names ps args ks vs}
    (hinj : NamesInjective names) (hp : ParamsRead names ps.val ks)
    (hlen : ps.val.length = args.val.length) :
    ∀ u source hints index out,
      LevelArenaWF names source → LevelReads names source index u →
      List.Forall₂ (LevelReads names source) args.val vs →
      verified_level_subst.substitute source hints index ps args = ok out →
      SubstPost names source ks vs u out := by
  intro u
  induction u with
  | zero =>
    intro source hints index out hw hr hargs h
    cases hr with
    | zero hi =>
      rw [verified_level_subst.substitute.eq_def] at h
      simp only [lift, bind_ok] at h
      obtain ⟨node, hget, h⟩ := bind_eq_ok h
      have hn := arena_get hget hw.storage
      simp only [U32.cast_Usize_val_eq, hi, Option.some.injEq] at hn
      subst node
      simp only [bind_ok] at h
      cases Result.ok_injective h
      refine ⟨hw, .refl _, ?_⟩
      intro i hi
      cases Option.some.inj hi
      exact .of_reads hw.zero_reads
  | param n =>
    intro source hints index out hw hr hargs h
    cases hr with
    | param hi hn =>
      rw [verified_level_subst.substitute.eq_def] at h
      simp only [lift, bind_ok] at h
      obtain ⟨node, hget, h⟩ := bind_eq_ok h
      have hnode := arena_get hget hw.storage
      simp only [U32.cast_Usize_val_eq, hi, Option.some.injEq] at hnode
      subst node
      simp only [Aeneas.Std.bind_assoc] at h
      obtain ⟨r, hlookup, h⟩ := bind_eq_ok h
      have hsel := selected_subst hinj hp hargs hlen hn
      rw [← lookup_spec hlen hlookup] at hsel
      cases r with
      | none =>
        simp only [bind_ok] at h
        cases Result.ok_injective h
        refine ⟨hw, .refl _, ?_⟩
        intro i hi'
        cases Option.some.inj hi'
        rw [ConLeche.Level.subst, hsel]
        exact .of_reads (.param hi hn)
      | some j =>
        simp only [bind_ok] at h
        cases Result.ok_injective h
        refine ⟨hw, .refl _, ?_⟩
        intro i hi'
        cases Option.some.inj hi'
        exact .of_reads hsel
  | succ u ih =>
    intro source hints index out hw hr hargs h
    cases hr with
    | succ hi hu =>
      rw [verified_level_subst.substitute.eq_def] at h
      simp only [lift, bind_ok] at h
      obtain ⟨node, hget, h⟩ := bind_eq_ok h
      have hnode := arena_get hget hw.storage
      simp only [U32.cast_Usize_val_eq, hi, Option.some.injEq] at hnode
      subst node
      simp only [Aeneas.Std.bind_assoc] at h
      obtain ⟨⟨r, middle, hints'⟩, hs, h⟩ := bind_eq_ok h
      have hs' := ih source hints _ _ hw hu hargs hs
      cases r with
      | none =>
        change Aeneas.Std.bind (ok (Sum.inr (none, middle, hints'))) _ = ok out at h
        simp only [bind_ok] at h
        cases Result.ok_injective h
        exact ⟨hs'.1, hs'.2.1, fun _ hi => by cases hi⟩
      | some j =>
        obtain ⟨w, hw', hew⟩ := hs'.2.2 j rfl
        change Aeneas.Std.bind (do
          let result ← verified_level_store.intern middle hints' (.Succ j)
          ok (Sum.inr result)) _ = ok out at h
        simp only [Aeneas.Std.bind_assoc, bind_ok] at h
        obtain ⟨⟨r, final, hints''⟩, ht, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have ht' := intern_spec hs'.1.storage (.succ hw') ht
        refine ⟨intern_wf hs'.1 (.succ hw') ht, hs'.2.1.trans ht'.1, ?_⟩
        intro i hi'
        refine ⟨.succ w, ht'.2.1 i hi', ?_⟩
        intro φ
        simp only [ConLeche.Level.subst, ConLeche.Level.eval, hew]
  | max u v ihu ihv =>
    intro source hints index out hw hr hargs h
    cases hr with
    | max hi hu hv =>
      rw [verified_level_subst.substitute.eq_def] at h
      simp only [lift, bind_ok] at h
      obtain ⟨node, hget, h⟩ := bind_eq_ok h
      have hnode := arena_get hget hw.storage
      simp only [U32.cast_Usize_val_eq, hi, Option.some.injEq] at hnode
      subst node
      simp only [bind_ok] at h
      change (do
        let (o, source1, hints1) ← verified_level_subst.substitute source hints _ ps args
        match o with
        | none => ok (none, source1, hints1)
        | some a => do
          let (o1, source2, hints2) ← verified_level_subst.substitute source1 hints1 _ ps args
          match o1 with
          | none => ok (none, source2, hints2)
          | some b => verified_level_store.make_max source2 hints2 a b) = ok out at h
      obtain ⟨⟨r, middle, hints'⟩, hs, h⟩ := bind_eq_ok h
      have hs' := ihu source hints _ _ hw hu hargs hs
      cases r with
      | none =>
        cases Result.ok_injective h
        exact ⟨hs'.1, hs'.2.1, fun _ hi => by cases hi⟩
      | some a =>
        obtain ⟨w, hw', hew⟩ := hs'.2.2 a rfl
        obtain ⟨⟨r, middle', hints''⟩, ht, h⟩ := bind_eq_ok h
        have ht' := ihv middle hints' _ _ hs'.1
          (hv.mono (.refl _) hs'.2.1) (hargs.imp fun _ _ h => h.mono (.refl _) hs'.2.1) ht
        cases r with
        | none =>
          cases Result.ok_injective h
          exact ⟨ht'.1, hs'.2.1.trans ht'.2.1, fun _ hi => by cases hi⟩
        | some b =>
          obtain ⟨z, hz, hez⟩ := ht'.2.2 b rfl
          have hw'' := hw'.mono (.refl _) ht'.2.1
          have hc := make_max_spec ht'.1.storage ht'.1.zero_reads hw'' hz h
          refine ⟨make_max_wf ht'.1 hw'' hz h,
            hs'.2.1.trans (ht'.2.1.trans hc.1), ?_⟩
          intro i hi'
          obtain ⟨result, hr, he⟩ := hc.2 i hi'
          refine ⟨result, hr, ?_⟩
          intro φ
          rw [he]
          simp only [ConLeche.Level.subst, ConLeche.Level.eval, hew, hez]
  | imax u v ihu ihv =>
    intro source hints index out hw hr hargs h
    cases hr with
    | imax hi hu hv =>
      rw [verified_level_subst.substitute.eq_def] at h
      simp only [lift, bind_ok] at h
      obtain ⟨node, hget, h⟩ := bind_eq_ok h
      have hnode := arena_get hget hw.storage
      simp only [U32.cast_Usize_val_eq, hi, Option.some.injEq] at hnode
      subst node
      simp only [bind_ok] at h
      change (do
        let (o, source1, hints1) ← verified_level_subst.substitute source hints _ ps args
        match o with
        | none => ok (none, source1, hints1)
        | some a => do
          let (o1, source2, hints2) ← verified_level_subst.substitute source1 hints1 _ ps args
          match o1 with
          | none => ok (none, source2, hints2)
          | some b => verified_level_store.make_imax source2 hints2 a b) = ok out at h
      obtain ⟨⟨r, middle, hints'⟩, hs, h⟩ := bind_eq_ok h
      have hs' := ihu source hints _ _ hw hu hargs hs
      cases r with
      | none =>
        cases Result.ok_injective h
        exact ⟨hs'.1, hs'.2.1, fun _ hi => by cases hi⟩
      | some a =>
        obtain ⟨w, hw', hew⟩ := hs'.2.2 a rfl
        obtain ⟨⟨r, middle', hints''⟩, ht, h⟩ := bind_eq_ok h
        have ht' := ihv middle hints' _ _ hs'.1
          (hv.mono (.refl _) hs'.2.1) (hargs.imp fun _ _ h => h.mono (.refl _) hs'.2.1) ht
        cases r with
        | none =>
          cases Result.ok_injective h
          exact ⟨ht'.1, hs'.2.1.trans ht'.2.1, fun _ hi => by cases hi⟩
        | some b =>
          obtain ⟨z, hz, hez⟩ := ht'.2.2 b rfl
          have hw'' := hw'.mono (.refl _) ht'.2.1
          have hc := make_imax_spec ht'.1.storage ht'.1.zero_reads hw'' hz h
          refine ⟨make_imax_wf ht'.1 hw'' hz h,
            hs'.2.1.trans (ht'.2.1.trans hc.1), ?_⟩
          intro i hi'
          obtain ⟨result, hr, he⟩ := hc.2 i hi'
          refine ⟨result, hr, ?_⟩
          intro φ
          rw [he]
          simp only [ConLeche.Level.subst, ConLeche.Level.eval, hew, hez]

/-- Public universe instantiation preserves the store and substitutes the declared parameters. -/
theorem subst_level_spec {names self index u ps args ks vs i self'}
    (hinj : NamesInjective names) (hw : UniversesWF names self)
    (hr : LevelReads names self.levels index u) (hp : ParamsRead names ps.val ks)
    (ha : List.Forall₂ (LevelReads names self.levels) args.val vs)
    (h : term.Universes.subst_level self index ps args = ok (i, self')) :
    UniversesWF names self' ∧ ArenaExtends self.levels self'.levels ∧
      EvalReads names self'.levels i (ConLeche.Level.subst ks vs u) := by
  unfold term.Universes.subst_level at h
  dsimp +zeta +iota +proj +zetaDelta only at h
  split at h
  · next hlen =>
    have hlen' : ps.val.length = args.val.length := by simpa using congrArg UScalar.val hlen
    obtain ⟨⟨o, source', hints'⟩, hs, h⟩ := bind_eq_ok h
    have hp' := substitute_spec hinj hp hlen' u self.levels self.map index _ hw hr ha hs
    cases o with
    | none => simp [core.option.Option.expect] at h
    | some j =>
      change (do let x ← Result.ofOption (some j) Error.panic
                 ok (x, { levels := source', map := hints' })) = ok (i, self') at h
      simp only [Result.ofOption, bind_ok] at h
      cases Result.ok_injective h
      exact ⟨hp'.1, hp'.2.1, hp'.2.2 _ rfl⟩
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h

/-- The result of public universe instantiation is evaluated at con-leche's substituted assignment. -/
theorem subst_level_eval {names self index u ps args ks vs i self'}
    (hinj : NamesInjective names) (hw : UniversesWF names self)
    (hr : LevelReads names self.levels index u) (hp : ParamsRead names ps.val ks)
    (ha : List.Forall₂ (LevelReads names self.levels) args.val vs)
    (h : term.Universes.subst_level self index ps args = ok (i, self')) :
    ∃ v, LevelReads names self'.levels i v ∧
      ∀ φ, ConLeche.Level.eval φ v = ConLeche.Level.eval (ConLeche.Level.substFn φ ks vs) u := by
  obtain ⟨v, hv, he⟩ := (subst_level_spec hinj hw hr hp ha h).2.2
  exact ⟨v, hv, fun φ => (he φ).trans (ConLeche.Level.eval_subst φ ks vs u)⟩

end Kernel.Proof.Levels
