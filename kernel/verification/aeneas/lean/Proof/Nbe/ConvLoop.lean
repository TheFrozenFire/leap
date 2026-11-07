import Proof.Nbe.Conv

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

abbrev ConvTrace := smallvec.SmallVec (Std.Array U64 4#usize) U64
abbrev ConvLoopResult := (nbe.Engine × nbe.V × nbe.V × ConvTrace × Bool) ⊕
  (core.result.Result Bool error_ast.Error × nbe.Engine)

/-- A traversal result certifies the current pair and all visited cache keys. -/
def ConvLoopPost (W : World) (o : LocalOrigin) (a b : CVal) (out : ConvLoopResult)
    (Δ : Ctx) (G : Ghost) (R : Rd) (result : Bool) : Prop :=
  (result = true → AtOrigin G o Δ fun Δ'' => ConvD W Δ'' a b) ∧
    ∀ en u v keys verdict, out = .inl (en, u, v, keys, verdict) → verdict = true →
      ConversionBatch W G R keys.data.val

/-- A pair's origin is fixed when both input handles already exist. -/
theorem GhostExtends.pairOrigin {G G' R x y a b} (h : GhostExtends G G' R)
    (hx : ReadsVal R x a) (hy : ReadsVal R y b) : G'.pairOrigin x y = G.pairOrigin x y := by
  obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp (Reads.isSome hx)
  obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp (Reads.isSome hy)
  simp only [Ghost.pairOrigin, h.vals x xs hxs, h.vals y ys hys]

/-- Pending comparison evidence persists through evaluator growth. -/
theorem PendingConversions.grow {W G G' R R' o a b keys}
    (h : PendingConversions W G R o a b keys) (hg : GhostExtends G G' R) (hs : StoreExtends R R') :
    PendingConversions W G' R' o a b keys := by
  intro G'' R'' hg' hs' hev
  exact h G'' R'' (hg.trans hg' hs) (hs.trans hs') hev

/-- Appending the current pair to a trace preserves its pending certificate. -/
theorem PendingConversions.push {W G R x y a b keys key}
    (h : PendingConversions W G R (G.pairOrigin x y) a b keys)
    (hx : ReadsVal R x a) (hy : ReadsVal R y b) (hk : NeedsBC.PairKey key x y) :
    PendingConversions W G R (G.pairOrigin x y) a b (keys ++ [key]) := by
  intro G' R' hg hs hev k hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h G' R' hg hs hev k hm
  · have hkey : k = key := by simpa using hm
    subst k
    refine ⟨x, y, a, b, hk, hx.mono hs, hy.mono hs, ?_⟩
    rw [hg.pairOrigin hx hy]
    exact hev

/-- Returning a final verdict preserves the engine and certifies every visited key. -/
theorem convLoop_return {W names self G Δ x y a b visited verdict}
    (hi : Inv W G Δ names self)
    (hp : PendingConversions W G (Rd.ofEngine names self) (G.pairOrigin x y) a b visited.data.val)
    (hv : verdict = true → Evidence W G.locals (G.pairOrigin x y) (.conv a b)) :
    EnginePost W names G Δ self (.Ok verdict, self)
      (ConvLoopPost W (G.pairOrigin x y) a b (.inl (self, x, y, visited, verdict))) := by
  refine ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, StoreExtends.refl _, fun v hr => ?_⟩
  cases hr
  refine ⟨fun ht Δ' hc ho _ _ => hv ht Δ' hc ho, ?_⟩
  intro en u v keys b heq ht
  cases heq
  exact hp G _ (GhostExtends.refl G _) (StoreExtends.refl _) (hv ht)

/-- The cache lookup and guarded continuation phase of conversion traversal. -/
noncomputable def convVisit (fs : Proof.Core.Functions) (self : nbe.Engine) (x y x1 y1 : nbe.V)
    (visited : ConvTrace) (eager : Usize) (e : env.Environment) : Result ConvLoopResult := do
  let b := false
  let s : nbe.Engine ⊕ ((nbe.Engine × nbe.V × nbe.V × nbe.V × nbe.V × ConvTrace × Usize × env.Environment) ⊕
      ((nbe.Engine × nbe.V × nbe.V × ConvTrace × Bool) ⊕ (core.result.Result Bool error_ast.Error × nbe.Engine))) ←
    if b
    then ok (Sum.inl self)
    else
      do
      let r : core.result.Result Bool error_ast.Error := .Ok false
      let self1 := self
      match r with
      | core.result.Result.Ok val =>
        if val
        then ok (Sum.inl self1)
        else
          let s1 : (Slice expr_ast.Node × Slice scope_backend.Meta × env.Environment × Option U32) ⊕
              (nbe.Engine × nbe.V × nbe.V × ConvTrace × Bool) ←
            ok (Sum.inl (self1.nodes, self1.meta, self1.env, self1.probe))
          match s1 with
          | Sum.inl t =>
            let (s2, s3, e1, o) := t
            let b1 ←
              core.cmp.PartialOrd.lt.trait_default
                nbe.V.Insts.CoreCmpPartialOrdV x1 y1
            let key ← if b1
                      then table.pack x1 y1
                      else table.pack y1 x1
            let t1 ← Array.index_usize self1.s.equal eager
            let o1 ←
              table.Table.get (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault
                t1 key
            let b2 := core.option.Option.is_some o1
            let s4 : (nbe.Engine × ConvTrace × Bool) ⊕
                ((nbe.Engine × nbe.V × nbe.V × nbe.V × nbe.V × ConvTrace × Usize × env.Environment) ⊕
                  (core.result.Result Bool error_ast.Error × nbe.Engine)) ←
              if b2
              then
                ok (Sum.inl
                  ({
                     self1
                       with
                       nodes := s2, «meta» := s3, env := e1, probe := o
                   }, visited, true))
              else
                do
                let t2 ← Array.index_usize self1.s.unequal eager
                let o2 ←
                  table.Table.get (BuiltinCopy Unit)
                    Tuple.Insts.CoreDefaultDefault t2 key
                let b3 := core.option.Option.is_some o2
                if b3
                then
                  ok (Sum.inl
                    ({
                       self1
                         with
                         nodes := s2, «meta» := s3, env := e1, probe := o
                     }, visited, false))
                else
                  let visited1 ←
                    smallvec.SmallVec.push (ArrayT4.Insts.SmallvecArray
                      Std.U64) visited key
                  let (r1, self2) ←
                    nbe.Engine.guarded
                      ({
                        call_once :=
                          Proof.Core.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepError.call_once fs
                        } :
                        core.ops.function.FnOnce
                        nbe.Engine.conv.closure
                        nbe.Engine
                        ((core.result.Result
                        nbe.Step
                        error_ast.Error)
                        ×
                        nbe.Engine))
                      {
                        self1
                          with
                          nodes := s2, «meta» := s3, env := e1, probe := o
                      } (x1, y1)
                  match r1 with
                  | core.result.Result.Ok val1 =>
                    match val1 with
                    | nbe.Step.Done r2 => ok (Sum.inl (self2, visited1, r2))
                    | nbe.Step.Next a b4 =>
                      ok (Sum.inr (Sum.inl (self2, x, y, a, b4, visited1,
                        eager, e)))
                  | core.result.Result.Err e2 =>
                    ok (Sum.inr (Sum.inr (core.result.Result.Err e2, self2)))
            match s4 with
            | Sum.inl t2 =>
              let (self2, visited1, verdict) := t2
              ok (Sum.inr (Sum.inr (Sum.inl (self2, x1, y1, visited1,
                verdict))))
            | Sum.inr s5 =>
              match s5 with
              | Sum.inl t2 => ok (Sum.inr (Sum.inl t2))
              | Sum.inr p => ok (Sum.inr (Sum.inr (Sum.inr p)))
          | Sum.inr t => ok (Sum.inr (Sum.inr (Sum.inl t)))
      | core.result.Result.Err _ => ok (Sum.inr (Sum.inr (Sum.inr (r, self1))))
  let s1 ←
    match s with
    | Sum.inl self1 => ok (Sum.inl (self1, x1, y1, visited, true))
    | Sum.inr s2 =>
      match s2 with
      | Sum.inl t => ok (Sum.inr (Sum.inl t))
      | Sum.inr s3 =>
        match s3 with
        | Sum.inl t => ok (Sum.inl t)
        | Sum.inr p => ok (Sum.inr (Sum.inr p))
  match s1 with
  | Sum.inl t => ok (Sum.inl t)
  | Sum.inr s2 =>
    match s2 with
    | Sum.inl t =>
      let (e1, v, v1, v2, v3, sv, i, e2) := t
      Proof.Core.conv_loop0 fs e1 v v1 v2 v3 sv i e2
    | Sum.inr p => ok (Sum.inr p)

/-- Cache lookup and guarded transitions preserve the traversal's pending
 conversion evidence, including the current key when it is visited. -/
theorem convVisit_spec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hReplay : NeedsBC.EqualCacheReplaySpec W names)
    (hGuard : NeedsBC.GuardedConvSpec W names fs)
    {self x y curX curY visited eager env out}
    (h : convVisit fs self x y curX curY visited eager env = ok out)
    {G Δ a b} (hi : Inv W G Δ names self)
    (hx : ReadsVal (Rd.ofEngine names self) curX a) (hy : ReadsVal (Rd.ofEngine names self) curY b)
    (hba : a.Below Δ.depth) (hbb : b.Below Δ.depth)
    (hux : G.UsableVal Δ curX) (huy : G.UsableVal Δ curY)
    (hpending : PendingConversions W G (Rd.ofEngine names self) (G.pairOrigin curX curY) a b visited.data.val) :
    EnginePost W names G Δ self
      (match out with | .inl t => (.Ok t.2.2.2.2, t.1) | .inr p => p)
      (ConvLoopPost W (G.pairOrigin curX curY) a b out) := by
  unfold convVisit at h
  repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
  obtain ⟨lt, hlt, h⟩ := bind_eq_ok h
  obtain ⟨key, hkey, h⟩ := bind_eq_ok h
  have hk : NeedsBC.PairKey key curX curY := by
    split at hkey
    · exact .inl (pack_val hkey)
    · exact .inr (pack_val hkey)
  obtain ⟨tab, htab, h⟩ := bind_eq_ok h
  obtain ⟨hit, hhit, h⟩ := bind_eq_ok h
  split at h
  · rename_i hhitSome
    repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
    cases Result.ok_injective h
    exact convLoop_return hi hpending (fun _ =>
      (hReplay self curX curY eager key tab hit htab hhit hhitSome hk G Δ a b hi hx hy).evidence trivial)
  · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
    obtain ⟨tab1, htab1, h⟩ := bind_eq_ok h
    obtain ⟨hit1, hhit1, h⟩ := bind_eq_ok h
    split at h
    · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      cases Result.ok_injective h
      exact convLoop_return hi hpending (fun ht => by cases ht)
    · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      obtain ⟨visited1, hpush, h⟩ := bind_eq_ok h
      have hvisited : visited1.data.val = visited.data.val ++ [key] := by
        unfold smallvec.SmallVec.push at hpush
        obtain ⟨data, hdata, hpush⟩ := bind_eq_ok hpush
        cases Result.ok_injective hpush
        exact vec_push hdata
      have hpushed : PendingConversions W G (Rd.ofEngine names self)
          (G.pairOrigin curX curY) a b visited1.data.val := by
        rw [hvisited]
        exact hpending.push hx hy hk
      obtain ⟨⟨step, en1⟩, hstep, h⟩ := bind_eq_ok h
      obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
        hGuard ih.conv_closure_call_once self curX curY _ hstep G Δ a b hi hx hy hba hbb hux huy
      cases step with
      | Err err =>
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        cases Result.ok_injective h
        exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
      | Ok step =>
        cases step with
        | Done verdict =>
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          cases Result.ok_injective h
          refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun v hr => ?_⟩
          cases hr
          refine ⟨hq1 (.Done verdict) rfl, ?_⟩
          intro en u v keys b heq ht
          cases heq
          exact hpushed G1 _ hg1 hs1 ((hq1 (.Done verdict) rfl ht).evidence trivial)
        | Next newX newY =>
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          obtain ⟨a', b', hx', hy', hba', hbb', hux', huy', htransfer⟩ := hq1 (.Next newX newY) rfl
          have href : (G1.pairOrigin newX newY).Refines (G.pairOrigin curX curY) :=
            LocalOrigin.Refines.join hux' huy'
          have hnextPending : PendingConversions W G1 (Rd.ofEngine names en1)
              (G1.pairOrigin newX newY) a' b' visited1.data.val := by
            intro G2 R2 hg2 hs2 hev
            have hold : Evidence W G2.locals (G.pairOrigin curX curY) (.conv a b) := by
              intro Δ' hc ho
              exact htransfer G2.locals hg2.locals Δ' hc ho (hev Δ' hc (href _ ho))
            exact hpushed G2 R2 (hg1.trans hg2 hs1) (hs1.trans hs2) hold
          have hcurrent : (G.pairOrigin curX curY).Allows Δ1 := hf1.allows _ (LocalOrigin.join_allows hux huy)
          obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ :=
            ih.conv_loop0 en1 x y newX newY visited1 eager env out h G1 Δ1 a' b' hi1 hx' hy'
              (hba' _ (by rw [hf1.depth]; exact ⟨hba, hbb⟩))
              (hbb' _ (by rw [hf1.depth]; exact ⟨hba, hbb⟩))
              (hux' _ hcurrent) (huy' _ hcurrent) hnextPending
          refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun v hr => ?_⟩
          refine ⟨?_, (hq2 v hr).2⟩
          intro ht Δ' hc ho _ _
          have hev := ((hq2 v hr).1 ht).evidence trivial
          exact htransfer G2.locals hg2.locals Δ' hc ho (hev Δ' hc (href _ ho))

/-- The conversion traversal tests identity and closure equality, manages its
 probe budget, and propagates certified guarded successor comparisons. -/
theorem conv_loop0_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hSame : NeedsBC.SameClosureSpec W names)
    (hReplay : NeedsBC.EqualCacheReplaySpec W names)
    (hGuard : NeedsBC.GuardedConvSpec W names fs) :
    Contract.conv_loop0 W names (Proof.Core.body fs) := by
  intro self x y curX curY visited eager env out h G Δ a b hi hx hy hba hbb hux huy hpending
  dsimp only [Proof.Core.conv_loop0, Proof.Core.body] at h
  have grow : ∀ G1 Δ1 en1, GhostExtends G G1 (Rd.ofEngine names self) → FrameGrows Δ Δ1 →
      StoreExtends (Rd.ofEngine names self) (Rd.ofEngine names en1) →
      EnginePost W names G1 Δ1 en1
        (match out with | .inl t => (.Ok t.2.2.2.2, t.1) | .inr p => p)
        (ConvLoopPost W (G1.pairOrigin curX curY) a b out) →
      EnginePost W names G Δ self
        (match out with | .inl t => (.Ok t.2.2.2.2, t.1) | .inr p => p)
        (ConvLoopPost W (G.pairOrigin curX curY) a b out) := by
    intro G1 Δ1 en1 hg1 hf1 hs1 hpost
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := hpost
    refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, ?_⟩
    simpa only [hg1.pairOrigin hx hy] using hq2
  simp only [nbe.V.Insts.CoreCmpPartialEqV.eq, bind_ok] at h
  split at h
  · rename_i heq
    have hxy : curX = curY := of_decide_eq_true heq
    subst curY
    have hab := Reads.functional hx hy
    subst b
    repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
    cases Result.ok_injective h
    exact convLoop_return hi hpending (fun _ _ _ _ => .convRefl)
  · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
    obtain ⟨⟨same, en1⟩, hsame, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
      hSame self curX curY _ hsame G Δ a b hi hx hy hba hbb hux huy
    have hpair := hg1.pairOrigin hx hy
    have hpending1 : PendingConversions W G1 (Rd.ofEngine names en1) (G1.pairOrigin curX curY)
        a b visited.data.val := by
      rw [hpair]
      exact hpending.grow hg1 hs1
    cases same with
    | Err err =>
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
    | Ok same =>
      cases same with
      | true =>
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        cases Result.ok_injective h
        apply grow G1 Δ1 en1 hg1 hf1 hs1
        apply convLoop_return hi1 hpending1
        intro _
        rw [hpair]
        exact (hq1 true rfl rfl).evidence trivial
      | false =>
        have visit : ∀ (probe : Option U32),
            convVisit fs {en1 with probe} x y curX curY visited eager env = ok out →
            EnginePost W names G Δ self
              (match out with | .inl t => (.Ok t.2.2.2.2, t.1) | .inr p => p)
              (ConvLoopPost W (G.pairOrigin curX curY) a b out) := by
          intro probe hvisit
          apply grow G1 Δ1 {en1 with probe} hg1 hf1 hs1
          exact convVisit_spec W names fs ih hReplay hGuard hvisit
            (hi1.probeControls probe en1.exhausted) (hx.mono hs1) (hy.mono hs1)
            (by rw [hf1.depth]; exact hba) (by rw [hf1.depth]; exact hbb)
            (hg1.usableVal hf1 hx hux) (hg1.usableVal hf1 hy huy) hpending1
        cases hprobe : en1.probe with
        | none =>
          repeat' (first | dsimp! at h | simp only [hprobe, bind_ok, Aeneas.Std.bind_assoc] at h)
          apply visit none
          unfold convVisit
          repeat' (first | dsimp! | simp only [bind_ok, Aeneas.Std.bind_assoc])
          exact h
        | some left =>
          repeat' (first | dsimp! at h | simp only [hprobe, bind_ok, Aeneas.Std.bind_assoc] at h)
          split at h
          · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
            cases Result.ok_injective h
            apply grow G1 Δ1 {en1 with probe := some left, exhausted := true} hg1 hf1 hs1
            exact convLoop_return (verdict := false) (hi1.probeControls (some left) true) hpending1 (fun ht => by cases ht)
          · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
            obtain ⟨left', hleft, h⟩ := bind_eq_ok h
            repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
            apply visit (some left')
            unfold convVisit
            repeat' (first | dsimp! | simp only [bind_ok, Aeneas.Std.bind_assoc])
            exact h

end Kernel.Proof.Nbe
