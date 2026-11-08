import Proof.Nbe.Extend

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- The distinguished environment reads as the identity substitution with no cells. -/
def RootEnv (R : Rd) : Prop := EnvRep R nbe.ROOT (.mk id [])

/-- Every append-only store operation preserves the identity root reading. -/
theorem RootEnv.mono {R R' : Rd} (h : RootEnv R) (hx : StoreExtends R R') : RootEnv R' :=
  Reads.mono hx h

/-- Store initialization installs the required identity root in an empty environment arena. -/
theorem store_init_root {s s' : nbe.Store} {names : verified_arena.Arena env.NameKey} {environment : env.Environment}
    (he : s.envs.val = []) (h : nbe.Store.init s = ok s') :
    EnvRep ⟨names, s', environment⟩ nbe.ROOT (.mk id []) := by
  unfold nbe.Store.init at h
  simp only [nbe.Slot.new, bind_ok] at h
  obtain ⟨vals, -, h⟩ := bind_eq_ok h
  obtain ⟨nodes, -, h⟩ := bind_eq_ok h
  obtain ⟨envs, henvs, h⟩ := bind_eq_ok h
  obtain ⟨empty, -, h⟩ := bind_eq_ok h
  obtain ⟨lists, -, h⟩ := bind_eq_ok h
  obtain ⟨empty', -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, ids⟩, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hv := vec_push henvs
  rw [he, List.nil_append] at hv
  refine Reads.root (node := ⟨nbe.ROOT, 0#u32, 0#u32, nbe.NONE, nbe.NONE⟩)
    ?_ rfl rfl (Or.inl ⟨rfl, rfl⟩)
  simp [Rd.envAt, nbe.ROOT, hv]


/-- A newly allocated store has the identity root environment. -/
theorem store_default_root {s : nbe.Store} {names environment}
    (h : nbe.Store.Insts.CoreDefaultDefault.default = ok s) : RootEnv ⟨names, s, environment⟩ := by
  unfold nbe.Store.Insts.CoreDefaultDefault.default at h
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, alloc.vec.Vec.new, bind_ok] at h
  repeat' (first | exact store_init_root rfl h | obtain ⟨x, hx, h⟩ := bind_eq_ok h)

/-- Clearing a store reinstalls the identity root environment. -/
theorem store_clear_root {s s' : nbe.Store} {names environment}
    (h : nbe.Store.clear s = ok s') : RootEnv ⟨names, s', environment⟩ := by
  unfold nbe.Store.clear at h
  simp only [alloc.vec.Vec.clear, bind_ok] at h
  repeat' (first | exact store_init_root rfl h | obtain ⟨x, hx, h⟩ := bind_eq_ok h)

end Kernel.Proof.Nbe
