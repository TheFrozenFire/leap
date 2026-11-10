import Proof.Nbe.ReductionFamilyBody
import Proof.Nbe.LevelListFootprint
import Proof.Nbe.SortFootprintBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A binary test preserves the local prefix common to both operands. -/
def Scalar2FootprintContract {α : Type} (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.V → Result (core.result.Result α nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self v w out, f self v w = ok out → ∀ G Δ a b,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a →
    ReadsVal (Rd.ofEngine names self) w b → a.Below Δ.depth → b.Below Δ.depth →
    G.UsableVal Δ v → G.UsableVal Δ w → ∀ n,
    StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n → b.LocalPrefix W n →
    LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2)

/-- Pairwise family comparison preserves the common prefix of its remaining arguments. -/
def FamilyLoopFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : core.iter.adapters.zip.Zip (core.slice.iter.Iter nbe.V) (core.slice.iter.Iter nbe.V) →
      nbe.Engine → nbe.V → nbe.V → nbe.V → nbe.V →
      Std.U32 → nbe.List → Std.U32 → Std.U32 → nbe.List → Std.U32 →
      smallvec.SmallVec (Array nbe.V 8#usize) nbe.V →
      smallvec.SmallVec (Array nbe.V 8#usize) nbe.V → Slice nbe.V → Slice nbe.V →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment →
      Result (Sum nbe.Engine (core.result.Result Bool nbe.Failure × nbe.Engine))) : Prop :=
  ∀ iter self actual expected actual1 expected1 an al asp en el esp aa ea s s1 s2 s3 e s4 s5 e1 s6 s7 e2 out, f iter self actual expected actual1 expected1 an al asp en el esp aa ea s s1 s2 s3 e s4 s5 e1 s6 s7 e2 = ok out →
    ∀ G Δ xs ys key o, Inv W G Δ names self → key Δ.depth → o.Allows Δ →
      ArgsIn (Rd.ofEngine names self) G key o (iter.fst.slice.val.drop iter.fst.i) xs →
      ArgsIn (Rd.ofEngine names self) G key o (iter.snd.slice.val.drop iter.snd.i) ys →
      xs.length = ys.length →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) →
        (∀ a ∈ xs, a.LocalPrefix W n) → (∀ a ∈ ys, a.LocalPrefix W n) →
        LocalFootprint n self (match out with | .inl en => en | .inr p => p.2) ∧
          StorePrefixInv W (Rd.ofEngine names (match out with | .inl en => en | .inr p => p.2))

/-- Application-spine prefix bounds are precisely the bounds of all arguments. -/
theorem CElim.localPrefix_appElims {W n args} :
    CElim.LocalPrefixAll W n (appElims args) ↔ ∀ a ∈ args, a.LocalPrefix W n := by
  induction args with
  | nil => simp [appElims, CElim.LocalPrefixAll]
  | cons a args ih =>
    change (a.LocalPrefix W n ∧ CElim.LocalPrefixAll W n (appElims args)) ↔ _
    rw [ih]
    simp

/-- The family-comparison loop composes the state footprints of its argument comparisons. -/
theorem same_family_instance_loop_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (conv : Scalar2FootprintContract W names (Proof.Core.conv_types fs))
    (loop : FamilyLoopFootprintContract W names (Proof.Core.same_family_instance_loop fs)) :
    FamilyLoopFootprintContract W names (Proof.Core.same_family_instance_loop (Proof.Core.body fs)) := by
  intro iter self actual expected actual1 expected1 an al asp en el esp aa ea s s1 s2 s3 e
    s4 s5 e1 s6 s7 e2 out call G Δ xs ys key o inv hk hu hxs hys hlen n prefixes bx bys
  dsimp only [Proof.Core.same_family_instance_loop, Proof.Core.body] at call
  obtain ⟨⟨arg, iter'⟩, next, call⟩ := bind_eq_ok call
  have remaining := zip_next_remaining next
  cases arg with
  | none =>
    dsimp! at call
    cases Result.ok_injective call
    exact ⟨.refl _ _, prefixes⟩
  | some pair =>
    obtain ⟨a, b⟩ := pair
    obtain ⟨rx, ry⟩ := remaining
    rw [rx] at hxs
    rw [ry] at hys
    cases hxs with
    | @cons _ A _ restA hA hx =>
      cases hys with
      | @cons _ B _ restB hB hy =>
        obtain ⟨hA, bA, uA⟩ := hA
        obtain ⟨hB, bB, uB⟩ := hB
        dsimp! at call
        obtain ⟨⟨r, en1⟩, compared, call⟩ := bind_eq_ok call
        obtain ⟨foot1, prefixes1⟩ := conv self a b _ compared G Δ A B inv hA hB
          (bA _ hk) (bB _ hk) (uA _ hu) (uB _ hu) n prefixes (bx A (by simp)) (bys B (by simp))
        cases r with
        | Err err =>
          repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
          cases Result.ok_injective call
          exact ⟨foot1, prefixes1⟩
        | Ok verdict =>
          repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
          split at call
          · obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, _⟩ :=
              ih.conv_types self a b _ compared G Δ A B inv hA hB (bA _ hk) (bB _ hk) (uA _ hu) (uB _ hu)
            repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
            obtain ⟨foot2, prefixes2⟩ := loop iter' en1 actual expected actual1 expected1 an al asp
              en el esp aa ea s s1 s2 s3 e s4 s5 e1 s6 s7 e2 out call G1 Δ1 restA restB key o inv1
              (frame1.depth ▸ hk) (frame1.usable hu) (ArgsIn.grow hx growth1 ghost1)
              (ArgsIn.grow hy growth1 ghost1) (by simpa using hlen) n prefixes1
              (fun a ha => bx a (by simp [ha])) (fun b hb => bys b (by simp [hb]))
            exact ⟨foot1.trans foot2, prefixes2⟩
          · repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
            cases Result.ok_injective call
            exact ⟨foot1, prefixes1⟩

/-- The same-family body checks equal heads, universes and every argument. -/
theorem same_family_instance_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs))
    (loop : FamilyLoopFootprintContract W names (Proof.Core.same_family_instance_loop fs)) :
    Scalar2FootprintContract W names (Proof.Core.same_family_instance (Proof.Core.body fs)) := by
  intro self actual expected out h G Δ A E hinv hA hE hbA hbE huA huE n prefixes withinA withinE
  have hoA := LocalOrigin.Refines.join_left (G.handles.val actual) (G.handles.val expected)
  have hoE := LocalOrigin.Refines.join_right huA huE
  have ho := LocalOrigin.join_allows huA huE
  dsimp only [Proof.Core.same_family_instance, Proof.Core.body] at h
  obtain ⟨⟨ra, en1⟩, hwa, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
    ih.whnf self actual _ hwa G Δ A hinv hA hbA huA
  obtain ⟨foot1, prefixes1, bounded1⟩ := whnf self actual _ hwa G Δ A hinv hA hbA huA n prefixes withinA
  cases ra with
  | Err err =>
    dsimp! at h
    cases Result.ok_injective h
    exact ⟨foot1, prefixes1⟩
  | Ok a =>
    obtain ⟨CA, hrA, hscA, husA, hatA⟩ := hq1 a rfl
    obtain ⟨CA', hrA', bCA⟩ := bounded1 a rfl
    cases Reads.functional hrA' hrA
    dsimp! at h
    obtain ⟨⟨re, en2⟩, hwe, h⟩ := bind_eq_ok h
    obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ :=
      ih.whnf en1 expected _ hwe G1 Δ1 E hinv1 (hE.mono hx1)
        (by rw [hfg1.depth]; exact hbE) (by unfold Ghost.UsableVal; rw [hg1.val_read hE]; exact hfg1.usable huE)
    obtain ⟨foot2, prefixes2, bounded2⟩ := whnf en1 expected _ hwe G1 Δ1 E hinv1 (hE.mono hx1)
      (hfg1.depth ▸ hbE) (by unfold Ghost.UsableVal; rw [hg1.val_read hE]; exact hfg1.usable huE)
      n prefixes1 withinE
    have hg12 := hg1.trans hg2 hx1
    have hfg12 := hfg1.trans hfg2
    have hx12 := hx1.trans hx2
    cases re with
    | Err err =>
      dsimp! at h
      cases Result.ok_injective h
      exact ⟨foot1.trans foot2, prefixes2⟩
    | Ok e =>
      obtain ⟨CE, hrE, hscE, husE, hatE⟩ := hq2 e rfl
      obtain ⟨CE', hrE', bCE⟩ := bounded2 e rfl
      cases Reads.functional hrE' hrE
      dsimp! at h
      obtain ⟨xA, hslotA⟩ := Option.isSome_iff_exists.mp hrA.isSome
      obtain ⟨xE, hslotE⟩ := Option.isSome_iff_exists.mp hrE.isSome
      obtain ⟨view, hv, h⟩ := bind_eq_ok h
      cases Result.ok_injective hv
      obtain ⟨viewA, hva, hvA⟩ := engine_view_val (hx2.vals a _ hslotA)
      cases Result.ok_injective hva
      obtain ⟨viewE, hve, hvE⟩ := engine_view_val hslotE
      cases Result.ok_injective hve
      simp only [hvA, hvE, bind_ok] at h
      cases hxA : xA <;> try simp only [hxA] at h
      all_goals try
        cases Result.ok_injective h
        exact ⟨foot1.trans foot2, prefixes2⟩
      rename_i headA asp
      cases hxE : xE <;> try simp only [hxE] at h
      all_goals try
        cases Result.ok_injective h
        exact ⟨foot1.trans foot2, prefixes2⟩
      rename_i headE esp
      cases hhA : headA <;> try simp only [hhA] at h
      all_goals try
        cases Result.ok_injective h
        exact ⟨foot1.trans foot2, prefixes2⟩
      rename_i an al ac
      cases hhE : headE <;> try simp only [hhE] at h
      all_goals try
        cases Result.ok_injective h
        exact ⟨foot1.trans foot2, prefixes2⟩
      rename_i en el ec
      have hsa : (Rd.ofEngine names en1).slotVal a = some (.Neutral (.Const an al ac) asp) := by
        rw [hslotA, hxA, hhA]
      have hse : (Rd.ofEngine names en2).slotVal e = some (.Neutral (.Const en el ec) esp) := by
        rw [hslotE, hxE, hhE]
      obtain ⟨_, aes, heqa, hha, hspa⟩ := reads_neutral hsa hrA
      obtain rfl := heqa
      obtain ⟨_, ees, heqe, hhe, hspe⟩ := reads_neutral hse hrE
      obtain rfl := heqe
      cases hha with
      | const hnm hla =>
        cases hhe with
        | const hnm hle =>
          split at h
          · cases Result.ok_injective h
            exact ⟨foot1.trans foot2, prefixes2⟩
          · rename_i hname
            have hname : an = en := UScalar.eq_of_val_eq (by simpa using hname)
            subst en
            obtain ⟨ba, hpa, h⟩ := bind_eq_ok h
            split at h
            · cases Result.ok_injective h
              exact ⟨foot1.trans foot2, prefixes2⟩
            · obtain ⟨be, hpe, h⟩ := bind_eq_ok h
              split at h
              · cases Result.ok_injective h
                exact ⟨foot1.trans foot2, prefixes2⟩
              · obtain ⟨la, hlenA, h⟩ := bind_eq_ok h
                obtain ⟨le, hlenE, h⟩ := bind_eq_ok h
                have hlaLen := spine_len_spec hinv2.store.spines (hspa.mono hx2.toStoreExtends) hlenA
                have hleLen := spine_len_spec hinv2.store.spines hspe hlenE
                split at h
                · cases Result.ok_injective h
                  exact ⟨foot1.trans foot2, prefixes2⟩
                · rename_i hlen
                  have hlen : la = le := UScalar.eq_of_val_eq (by simpa using hlen)
                  obtain ⟨⟨ble, en3⟩, hlv, h⟩ := bind_eq_ok h
                  obtain ⟨G3, Δ3, hg3, hfg3, hinv3, hx3, hq3⟩ :=
                    NeedsBR.levelsEq_spec W names en2 al el _ hlv G2 Δ2 _ _ hinv2 (hx2.lvls hla) hle
                  have foot3 : LocalFootprint n en2 en3 :=
                    .of_eq (congrArg (·.contents) (levels_eq_prefix_state hlv).1)
                  dsimp! at h
                  split at h
                  · rename_i htrue
                    have hus := hq3 ble rfl htrue
                    cases hus
                    obtain ⟨view3, hv3, h⟩ := bind_eq_ok h
                    cases Result.ok_injective hv3
                    obtain ⟨aa, haa, h⟩ := bind_eq_ok h
                    obtain ⟨ea, hea, h⟩ := bind_eq_ok h
                    have hsoa : (G3.handles.spine asp).Refines (G.pairOrigin actual expected) := by
                      apply ((hinv3.handles.slotVal ((hx2.trans hx3).vals a _ hsa)).2.1).trans
                      rw [hg3.val_read (hrA.mono hx2), hg2.val_read hrA]
                      exact husA.trans hoA
                    obtain ⟨codesA, hesA, hargsA⟩ := args_in_spec (key := fun k => A.Below k ∧ E.Below k) hinv3.handles
                      (hspa.mono (hx2.trans hx3)) hsoa (fun k hk => (hscA k hk.1).2) haa
                    have hsoe : (G3.handles.spine esp).Refines (G.pairOrigin actual expected) := by
                      apply ((hinv3.handles.slotVal (hx3.vals e _ hse)).2.1).trans
                      rw [hg3.val_read hrE]
                      apply husE.trans
                      rw [hg1.val_read hE]
                      exact hoE
                    obtain ⟨codesE, hesE, hargsE⟩ := args_in_spec (key := fun k => A.Below k ∧ E.Below k) hinv3.handles (hspe.mono hx3)
                      hsoe (fun k hk => (hscE k hk.2).2) hea
                    simp only [smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref,
                      core.slice.Slice.iter, core.iter.traits.iterator.Iterator.zip.trait_default,
                      core.iter.traits.iterator.Iterator.zip.default,
                      core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at h
                    obtain ⟨tail, htail, h⟩ := bind_eq_ok h
                    have hcodeslen : codesA.length = codesE.length := by
                      have haLen : aes.length = codesA.length := by rw [hesA]; simp [appElims]
                      have heLen : ees.length = codesE.length := by rw [hesE]; simp [appElims]
                      have := congrArg UScalar.val hlen
                      omega
                    obtain ⟨foot4, prefixes4⟩ := loop _ en3 actual expected a e an al asp an el esp aa ea
                      aa.data.slice ea.data.slice en1.nodes en1.meta en1.env en2.nodes en2.meta en2.env
                      en3.nodes en3.meta en3.env tail htail G3 Δ3 codesA codesE
                      (fun k => A.Below k ∧ E.Below k) (G.pairOrigin actual expected) hinv3
                      (by rw [hfg3.depth, hfg12.depth]; exact ⟨hbA, hbE⟩)
                      (hfg3.usable (hfg12.usable ho)) hargsA hargsE hcodeslen n hinv3.prefixes
                      (CElim.localPrefix_appElims.mp (hesA ▸ bCA.2))
                      (CElim.localPrefix_appElims.mp (hesE ▸ bCE.2))
                    cases tail <;> dsimp! at h <;> cases Result.ok_injective h
                    all_goals exact ⟨((foot1.trans foot2).trans foot3).trans foot4, prefixes4⟩
                  · cases Result.ok_injective h
                    exact ⟨(foot1.trans foot2).trans foot3, hinv3.prefixes⟩

end Kernel.Proof.Nbe
