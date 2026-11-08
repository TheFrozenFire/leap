import Proof.Nbe.LocalIdBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxHeartbeats 2000000

/-- The ghost table with one newly created local in its own context. -/
def Ghost.withLocal (G : Ghost) (context index : Nat) (l : LocalCode) : Ghost :=
  { G with locals := Function.update G.locals context (Function.update (G.locals context) index (some l)) }

/-- A frame with one newly created local. -/
def Ctx.withLocal (Δ : Ctx) (index : Nat) (l : LocalCode) : Ctx :=
  { Δ with locals := Function.update Δ.locals index (some l) }

/-- Creating an absent local extends the frame without changing its raw declarations. -/
theorem FrameGrows.withLocal {Δ i l} (hn : Δ.locals i = none) : FrameGrows Δ (Δ.withLocal i l) := by
  refine ⟨rfl, rfl, rfl, ⟨rfl, ?_⟩, rfl⟩
  intro j old hj
  by_cases hji : j = i
  · subst j; rw [hn] at hj; cases hj
  · simpa [Ctx.withLocal, Function.update_of_ne hji] using hj

/-- Creating an absent local extends the current ghost table. -/
theorem Ghost.withLocal_grows {G : Ghost} {Δ : Ctx} {i : Nat} {l : LocalCode} (hc : Δ.Current G.locals) (hn : Δ.locals i = none) :
    LocalTable.Grows G.locals (G.withLocal Δ.context i l).locals := by
  intro c j old hj
  by_cases hc' : c = Δ.context
  · subst c
    by_cases hji : j = i
    · subst j; rw [← hc, hn] at hj; cases hj
    · simpa [Ghost.withLocal, Function.update_of_ne hji] using hj
  · simpa [Ghost.withLocal, Function.update_of_ne hc'] using hj

/-- Registering a freshly allocated local records its lazy identity in the frame and ghost table. -/
theorem Inv.registerLocal {W G Δ names self} (h : Inv W G Δ names self)
    (i ty : U32) (value : Option U32) (l : LocalCode) (v : nbe.V)
    (table : std.collections.hash.map.HashMap (U32 × U32 × U32 × Option U32) nbe.V
      rustc_hash.FxBuildHasher alloc.alloc.Global)
    (hput : table.contents = self.s.local_ids.contents.put (self.s.context, i, ty, value) v)
    (hn : Δ.locals i.val = none)
    (ht : self.locals.val[i.val]? = some (ty, value))
    (hi : ∃ info, self.s.locals.val[l.id]? = some info ∧ info.index = i ∧ info.value = value ∧
      ReadsVal (Rd.ofEngine names self) info.ty l.ty)
    (hlval : l.value = value)
    (heval : EvalD W Δ (.mk id []) ty l.ty)
    (hclosed : l.ty.Below 0)
    (hv : ReadsVal (Rd.ofEngine names self) v (l.code i.val))
    (ho : G.handles.val v = .dependent Δ.context) :
    Inv W (G.withLocal Δ.context i.val l) (Δ.withLocal i.val l) names
      { self with s := { self.s with local_ids := table } } := by
  classical
  have hf := FrameGrows.withLocal (l := l) hn
  have hg := Ghost.withLocal_grows (l := l) h.current hn
  have hlook : ∀ c j rawTy rawValue w,
      Model.FiniteMap.lookup table.contents (c, j, rawTy, rawValue) = some w →
      ((c, j, rawTy, rawValue) = (self.s.context, i, ty, value) ∧ w = v) ∨
      Model.FiniteMap.lookup self.s.local_ids.contents (c, j, rawTy, rawValue) = some w := by
    intro c j rawTy rawValue w hw
    by_cases heq : (c, j, rawTy, rawValue) = (self.s.context, i, ty, value)
    · rw [hput, heq, Model.FiniteMap.lookup_put_same] at hw
      exact Or.inl ⟨heq, (Option.some.inj hw).symm⟩
    · exact Or.inr (by simpa [hput, Model.FiniteMap.lookup_put_other _ _ _ _ heq] using hw)
  have hx := StoreExtends.localIdTable (Rd.ofEngine names self) table
  have hcache := h.cache.grow (G' := G.withLocal Δ.context i.val l) rfl hg (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨?_, ?_, h.scope, ?_, ⟨h.store.extended, h.store.classes, h.store.emptySpine, h.store.rootEnv.mono hx, (by first | exact h.store.emptyLevels | exact hx.lvls h.store.emptyLevels), h.store.spines, h.store.universes, h.store.strings, ⟨h.store.bounds.vals, h.store.bounds.envs, h.store.bounds.spines, h.store.bounds.lists⟩, h.store.frameStorage⟩,
    hcache.setLocalId hput hv.isSome ?_,
    ⟨h.handles.slots, h.handles.envs, h.handles.spines, h.handles.root, h.handles.empty, h.handles.localHeads, h.handles.unused, h.handles.substRoots⟩,
    ⟨h.termScopes.declarations, fun w val hw hu => h.termScopes.closures w val hw (by
      cases horig : G.handles.val w <;>
        simpa [Ghost.UsableVal, Ghost.withLocal, Ctx.withLocal, LocalOrigin.Allows, horig] using hu), fun w lid sp hw hu => h.termScopes.localHeads w lid sp hw (by
      cases horig : G.handles.val w <;>
        simpa [Ghost.UsableVal, Ghost.withLocal, Ctx.withLocal, LocalOrigin.Allows, horig] using hu)⟩, h.prefixes.transfer hx rfl rfl, h.termStore, h.termRoots.congr rfl rfl rfl rfl, { h.clearable with }, (by first | exact h.memoPrefixes | exact h.memoPrefixes.of_eq (by assumption) rfl rfl rfl rfl), ?_⟩
  · refine ⟨h.frame.depth, h.frame.scope, h.frame.params, h.frame.context, ?_, ?_, ?_, h.frame.termLocals, ?_⟩
    · intro j old hj
      by_cases hji : j = i.val
      · subst j
        have hold : old = l := by simpa [Ctx.withLocal] using hj.symm
        subst old
        obtain ⟨info, hinfo, hidx, hvalue, hty⟩ := hi
        exact ⟨info, ty, by simpa [hlval] using ht, hinfo, congrArg UScalar.val hidx,
          hvalue.trans hlval.symm, hty.mono hx, heval.locals_mono hf.extends_⟩
      · have hj' : Δ.locals j = some old := by simpa [Ctx.withLocal, Function.update_of_ne hji] using hj
        obtain ⟨info, term, ht, hi, hidx, hv, hr, he⟩ := h.frame.locals j old hj'
        exact ⟨info, term, ht, hi, hidx, hv, hr.mono hx, he.locals_mono hf.extends_⟩
    · intro j old hj
      by_cases hji : j = i.val
      · subst j
        have hold : old = l := by simpa [Ctx.withLocal] using hj.symm
        subst old
        exact hclosed
      · exact h.frame.rigidFree j old (by
          simpa [Ctx.withLocal, Function.update_of_ne hji] using hj)
    · intro j rawTy rawVal w hw
      rcases hlook _ _ _ _ _ hw with ⟨heq, rfl⟩ | hold
      · obtain ⟨_, heq⟩ := Prod.mk.inj heq
        obtain ⟨rfl, _⟩ := Prod.mk.inj heq
        exact ⟨l, by simp [Ctx.withLocal], hv.mono hx⟩
      · obtain ⟨old, hj, hr⟩ := h.frame.created j rawTy rawVal w hold
        exact ⟨old, hf.extends_.locals _ _ hj, hr.mono hx⟩
    · intro j old hj
      by_cases hji : j = i
      · subst j
        have hold : old = l := by simpa [Ctx.withLocal] using hj.symm
        subst old
        exact ⟨ty, v, by simpa [hlval] using ht, by simp [hlval, hput]⟩
      · have hjval : j.val ≠ i.val := fun heq => hji (UScalar.eq_of_val_eq heq)
        have hj' : Δ.locals j.val = some old := by
          simpa [Ctx.withLocal, Function.update_of_ne hjval] using hj
        obtain ⟨rawTy, w, hdecl, hrec⟩ := h.frame.recorded j old hj'
        refine ⟨rawTy, w, hdecl, ?_⟩
        rw [hput, Model.FiniteMap.lookup_put_other]
        · exact hrec
        · intro heq; exact hji (Prod.mk.inj (Prod.mk.inj heq).2).1
  · unfold Ctx.Current Ctx.withLocal Ghost.withLocal
    simpa using congrArg (fun f => Function.update f i.val (some l)) h.current
  · refine { h.world with terms := ?_ }
    intro view e node hview hnode
    cases Result.ok_injective hview
    exact h.world.terms _ e node rfl hnode
  · simpa [Ghost.withLocal, h.frame.context] using ho
  · intro c j old hj
    by_cases hc : c = Δ.context
    · subst c
      by_cases hji : j = i.val
      · subst j
        have same : old = l := by simpa [Ghost.withLocal] using hj.symm
        subst old
        exact hclosed
      · exact h.localFresh _ _ _ (by simpa [Ghost.withLocal, Function.update_of_ne hji] using hj)
    · exact h.localFresh _ _ _ (by simpa [Ghost.withLocal, Function.update_of_ne hc] using hj)

end Kernel.Proof.Nbe
