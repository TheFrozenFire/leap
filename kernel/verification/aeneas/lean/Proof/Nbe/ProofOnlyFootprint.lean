import Proof.Nbe.FieldsFootprint
import Proof.Nbe.ReductionProofOnly
import Proof.Nbe.PrefixOrigin
import Proof.Nbe.ConstantFootprintBT
import Proof.Nbe.QuotFootprint

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Testing a structure's fields preserves the common prefix of its supplied parameters. -/
def ProofOnlyFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → Std.U32 → nbe.List → Std.U32 →
      Result (core.result.Result Bool nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self induct levels sp out, f self induct levels sp = ok out →
    ∀ G Δ us es (key : Nat → Prop) (o : LocalOrigin), Inv W G Δ names self →
      (Rd.ofEngine names self).LvlsReads levels us → Reads (Rd.ofEngine names self) .spine sp es →
      (∀ k, key k → CElim.BelowAll k es) → (G.handles.spine sp).Refines o →
      key Δ.depth → o.Allows Δ →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → CElim.LocalPrefixAll W n es →
        LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2)

/-- Instantiating a constructor's parameters and testing its remaining fields. -/
def ProofOnlyLoopFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : core.slice.iter.Iter nbe.V → nbe.Engine → Std.U32 → nbe.List → Std.U32 →
      Std.Usize → alloc.vec.Vec Std.U32 → Std.U32 → alloc.vec.Vec Std.U32 → Std.U32 →
      Std.Usize → Std.Usize → Bool → Bool → Std.Usize → alloc.vec.Vec Std.U32 → Bool → Bool → Option (alloc.sync.Arc env.Identity) → nbe.V →
      smallvec.SmallVec (Array nbe.V 8#usize) nbe.V → Slice nbe.V →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment → env.Environment →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment →
      Result (Sum (core.result.Result Bool nbe.Failure × nbe.Engine)
        (core.result.Result Bool nbe.Failure × nbe.Engine))) : Prop :=
  ∀ iter self induct ls sp params ctors i v i1 params1 i2 b reflexive nested v1 b1 b2 identity ty type_args s s1 s2 e e1 s3 s4 e2 out,
    f iter self induct ls sp params ctors i v i1 params1 i2 b reflexive nested v1 b1 b2 identity ty type_args s s1 s2 e e1 s3 s4 e2 = ok out →
    ∀ G Δ T args key o, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) ty T →
      ScopedBy key T → UsableBy o (G.handles.val ty) → key Δ.depth → o.Allows Δ →
      ArgsIn (Rd.ofEngine names self) G key o (iter.slice.val.drop iter.i) args →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → T.LocalPrefix W n →
        (∀ a ∈ args, a.LocalPrefix W n) →
        LocalFootprint n self (match out with | .inl p | .inr p => p.2) ∧
          StorePrefixInv W (Rd.ofEngine names (match out with | .inl p | .inr p => p.2))

/-- The proof-only structure loop derives every parameter instantiation before testing fields. -/
theorem proof_only_structure_loop_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs))
    (instantiate : Val2FootprintContract W names (Proof.Core.instantiate fs))
    (fields : ScalarFootprintContract W names (Proof.Core.fields_are_proofs fs))
    (loop : ProofOnlyLoopFootprintContract W names (Proof.Core.proof_only_structure_loop fs)) :
    ProofOnlyLoopFootprintContract W names (Proof.Core.proof_only_structure_loop (Proof.Core.body fs)) := by
  intro iter self induct ls sp params ctors i v i1 params1 i2 b reflexive nested v1 b1 b2 identity ty type_args s
    s1 s2 e e1 s3 s4 e2 out h G Δ T args key o hinv hr hb hus hk hu hargs n prefixes within argsWithin
  dsimp only [Proof.Core.proof_only_structure_loop, Proof.Core.body] at h
  obtain ⟨⟨arg, iter'⟩, hi, h⟩ := bind_eq_ok h
  have hit := slice_next_remaining hi
  cases arg with
  | none =>
    rw [hit] at hargs
    cases hargs
    dsimp! at h
    obtain ⟨⟨r, en⟩, hf, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact fields self ty _ hf G Δ T hinv hr (hb _ hk) (hus _ hu) n prefixes within
  | some arg =>
    rw [hit] at hargs
    cases hargs with
    | @cons _ ca _ rest har hars =>
      obtain ⟨har, hbar, huar⟩ := har
      dsimp! at h
      obtain ⟨⟨r, en⟩, hw, h⟩ := bind_eq_ok h
      obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
        ih.whnf self ty _ hw G Δ T hinv hr (hb _ hk) (hus _ hu)
      obtain ⟨foot1, prefixes1, bounded1⟩ := whnf self ty _ hw G Δ T hinv hr (hb _ hk) (hus _ hu)
        n prefixes within
      cases r with
      | Err err =>
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        cases Result.ok_injective h
        exact ⟨foot1, prefixes1⟩
      | Ok val =>
        obtain ⟨P, hp, hsc, hup, hatp⟩ := hq1 val rfl
        obtain ⟨P', hp', withinP⟩ := bounded1 val rfl
        cases Reads.functional hp' hp
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        obtain ⟨view, hv, h⟩ := bind_eq_ok h
        cases Result.ok_injective hv
        obtain ⟨pi, hpi, h⟩ := bind_eq_ok h
        split at h
        · rename_i htrue
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          obtain ⟨⟨r2, en2⟩, hinst, h⟩ := bind_eq_ok h
          obtain ⟨x, hs⟩ : ∃ x, (Rd.ofEngine names self).slotVal arg = some x := by
            cases har <;> exact ⟨_, by assumption⟩
          have huar' : UsableBy o (G1.handles.val arg) := by rw [hg1.vals arg x hs]; exact huar
          obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ :=
            ih.instantiate en val arg _ hinst G1 Δ1 P ca hinv1 hp (har.mono hx1)
              (by rw [hfg1.depth]; exact hsc _ (hb _ hk))
              (by rw [hfg1.depth]; exact hbar _ hk)
              (hup _ (hfg1.usable (hus _ hu))) (huar' _ (hfg1.usable hu))
          obtain ⟨foot2, prefixes2, bounded2⟩ := instantiate en val arg _ hinst G1 Δ1 P ca hinv1 hp (har.mono hx1)
            (hfg1.depth ▸ hsc _ (hb _ hk)) (hfg1.depth ▸ hbar _ hk)
            (hup _ (hfg1.usable (hus _ hu))) (huar' _ (hfg1.usable hu)) n prefixes1 withinP (argsWithin ca (by simp))
          cases r2 with
          | Err err =>
            repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
            cases Result.ok_injective h
            exact ⟨foot1.trans foot2, prefixes2⟩
          | Ok next =>
            obtain ⟨B, hB, hscB, huB, hatB⟩ := hq2 next rfl
            obtain ⟨B', hB', withinB⟩ := bounded2 next rfl
            cases Reads.functional hB' hB
            repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
            have hj : (G1.pairOrigin val arg).Refines o :=
              LocalOrigin.Refines.join (hup.trans hus) huar'
            have hscB' : ScopedBy key B := fun k hk => hscB _ ⟨hsc _ (hb _ hk), hbar _ hk⟩
            obtain ⟨foot3, prefixes3⟩ :=
              loop iter' en2 induct ls sp params ctors i v i1 params1 i2
                b reflexive nested v1 b1 b2 identity next type_args s s1 s2 e e1 s3 s4 e2 out h G2 Δ2 B rest key o
                hinv2 hB hscB' (huB.trans hj) (by rw [hfg2.depth, hfg1.depth]; exact hk)
                (hfg2.usable (hfg1.usable hu)) ((ArgsIn.grow hars hx1 hg1).grow hx2 hg2)
                n prefixes2 withinB (fun a ha => argsWithin a (by simp [ha]))
            exact ⟨(foot1.trans foot2).trans foot3, prefixes3⟩
        · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          cases Result.ok_injective h
          exact ⟨foot1, prefixes1⟩


/-- The proof-only structure test instantiates the constructor's parameters and checks all fields. -/
theorem proof_only_structure_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (constType : ConstTypeFootprintContract W names (Proof.Core.const_type fs))
    (loop : ProofOnlyLoopFootprintContract W names (Proof.Core.proof_only_structure_loop fs)) :
    ProofOnlyFootprintContract W names (Proof.Core.proof_only_structure (Proof.Core.body fs)) := by
  intro self induct ls sp out h G Δ us es key o hinv hus hsp hb ho hk hu n prefixes bounded
  dsimp only [Proof.Core.proof_only_structure, Proof.Core.body] at h
  obtain ⟨view, hview, h⟩ := bind_eq_ok h
  cases Result.ok_injective hview
  obtain ⟨decl, hdecl, h⟩ := bind_eq_ok h
  cases decl with
  | Err err =>
    dsimp! at h
    cases Result.ok_injective h
    exact ⟨.refl _ _, prefixes⟩
  | Ok decl =>
    obtain ⟨di, hdi, hread⟩ := hinv.world.declRead hdecl
    cases hkind : decl.kind <;> simp only [hkind] at h
    all_goals try
      cases Result.ok_injective h
      exact ⟨.refl _ _, prefixes⟩
    rename_i params indices ctors recursive reflexive nested all
    obtain ⟨ctor, hctor, h⟩ := bind_eq_ok h
    have hctor' := vec_index hctor
    have hctor0 : ctors.val[0]? = some ctor := by simpa using hctor'
    obtain ⟨⟨r, en1⟩, ht, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
      ih.const_type self ctor ls _ ht G Δ us hinv hus
    obtain ⟨foot1, prefixes1, bounded1⟩ := constType self ctor ls _ ht G Δ us hinv hus n prefixes
    cases r with
    | Err err =>
      dsimp! at h
      cases Result.ok_injective h
      exact ⟨foot1, prefixes1⟩
    | Ok ty =>
      obtain ⟨T, hT, hscT, huT, hatT⟩ := hq1 ty rfl
      obtain ⟨T', hT', withinT⟩ := bounded1 ty rfl
      cases Reads.functional hT' hT
      dsimp! at h
      obtain ⟨view1, hv1, h⟩ := bind_eq_ok h
      cases Result.ok_injective hv1
      obtain ⟨args, hargs, h⟩ := bind_eq_ok h
      have ho1 : (G1.handles.spine sp).Refines o := by
        cases hsp with
        | nil => rw [hinv1.handles.empty]; exact LocalOrigin.Refines.independent o
        | snoc hne hn hp he => rw [hg1.spines _ _ hn]; exact ho
      obtain ⟨codes, hes, hai⟩ := args_in_spec hinv1.handles (hsp.mono hx1) ho1 hb hargs
      obtain ⟨pre, hpre, h⟩ := bind_eq_ok h
      obtain ⟨hbound, hpreeq⟩ := smallvec_prefix hpre
      have hlen := hai.length_eq
      have hpref : ArgsIn (Rd.ofEngine names en1) G1 key o pre.val (codes.take params.val) := by
        rw [hpreeq]
        exact List.forall₂_take _ hai
      simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
        core.slice.Slice.iter, bind_ok] at h
      obtain ⟨tail, htail, h⟩ := bind_eq_ok h
      obtain ⟨foot2, prefixes2⟩ :=
        loop ⟨pre, 0⟩ en1 induct ls sp params ctors decl.name decl.params
          decl.ty params indices recursive reflexive nested all decl.unsafe_ decl.partial decl.identity ty args pre
          self.nodes self.meta self.env self.env en1.nodes en1.meta en1.env tail htail
          G1 Δ1 T (codes.take params.val) key o hinv1 hT (fun k _ => hscT k trivial)
          (huT.trans (LocalOrigin.Refines.independent o)) (by rw [hfg1.depth]; exact hk)
          (hfg1.usable hu) hpref
          n prefixes1 withinT (fun a member => by
            have mem : a ∈ codes := List.mem_of_mem_take member
            exact CElim.localPrefix_appElims.mp (hes ▸ bounded) a mem)
      cases tail <;> dsimp! at h <;> cases Result.ok_injective h
      all_goals exact ⟨foot1.trans foot2, prefixes2⟩

end Kernel.Proof.Nbe
