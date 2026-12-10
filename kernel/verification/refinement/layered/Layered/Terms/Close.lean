import Layered.Terms.CellNames

/-!
# Abstracting a Free Variable (`verified_scope_engine::close_atom`, `Terms::abstract_free`)

On a store satisfying `StoreOK`, `close_atom e target d` with `target` the cell of free variable
`v` returns a handle decoding to `raw.close v d`, keeping the invariant.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

variable {L : verified_arena.Arena level_ast.Univ}

local notation "SI" => scope_backend.Storage.Insts.Leap_kernelScope_storeStore

theorem RawTerm.close_of_freeBound_le {v : U32} :
    ∀ {t : RawTerm} (d : Nat), t.freeBound ≤ v.val → t.close v d = t
  | .free w, _, h => by
    simp only [RawTerm.freeBound] at h
    have : w ≠ v := fun hw => by subst hw; omega
    simp [RawTerm.close, this]
  | .app f a, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.close, close_of_freeBound_le d (by omega : f.freeBound ≤ v.val),
      close_of_freeBound_le d (by omega : a.freeBound ≤ v.val)]
  | .lam f a, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.close, close_of_freeBound_le d (by omega : f.freeBound ≤ v.val),
      close_of_freeBound_le (d + 1) (by omega : a.freeBound ≤ v.val)]
  | .pi f a, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.close, close_of_freeBound_le d (by omega : f.freeBound ≤ v.val),
      close_of_freeBound_le (d + 1) (by omega : a.freeBound ≤ v.val)]
  | .letE f x a, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.close, close_of_freeBound_le d (by omega : f.freeBound ≤ v.val),
      close_of_freeBound_le d (by omega : x.freeBound ≤ v.val),
      close_of_freeBound_le (d + 1) (by omega : a.freeBound ≤ v.val)]
  | .proj n i s, d, h => by
    simp only [RawTerm.freeBound] at h
    simp only [RawTerm.close, close_of_freeBound_le d h]
  | .bound _, _, _ => rfl
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .natLit _, _, _ => rfl
  | .strLit _, _, _ => rfl

private theorem free_cell_packed {s : scope_backend.Storage} {e : Nat} {var : U32}
    (h : termCell s e = some (.Free var)) :
    ∃ p, arenaCell s.packed e = some p ∧ p.kind = .Free ∧ p.a = var := by
  rw [termCell_eq] at h
  cases hp : arenaCell s.packed e with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp, Option.bind_some] at h
    refine ⟨p, rfl, ?_⟩
    unfold packedTerm at h
    cases hk : p.kind <;> simp only [hk] at h
    case Free => cases h; exact ⟨rfl, rfl⟩
    all_goals simp [Option.bind_eq_some_iff] at h

private theorem packedKind_self {k : scope_backend.PackedKind} {b : Bool}
    (h : scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq k k = ok b) : b = true := by
  unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at h
  simpa using (Result.ok_injective h).symm

/-- `may_contain_atom` answers `false` only when the packed free bound of `e` shows the variable of
`target` does not occur, so closing over it changes nothing. -/
theorem may_contain_false {s : scope_backend.Storage} {e target v : U32} (hok : StoreOK L s)
    (ht : termCell s target.val = some (.Free v))
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.may_contain_atom s e target =
      ok false) (d : Nat) :
    ∀ raw, RawTermDenotes (termCell s) e raw → raw.close v d = raw := by
  sorry

theorem cached_abstract_some {s : scope_backend.Storage} {e target d r v : U32} (hok : StoreOK L s)
    (ht : termCell s target.val = some (.Free v))
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.cached_abstract s e target d =
      ok (some r)) :
    ∀ raw, RawTermDenotes (termCell s) e raw →
      RawTermDenotes (termCell s) r (raw.close v d.val) := by
  intro raw hraw
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.cached_abstract at h
  obtain ⟨v', raw', h1, h2, h3⟩ := hok.abstracts e target d r (cache_get_some h)
  rw [ht] at h1
  cases h1
  rw [hraw.functional h2]
  exact h3

theorem save_abstract_ok {s s' : scope_backend.Storage} {e target d r v : U32} {raw : RawTerm}
    (hok : StoreOK L s) (ht : termCell s target.val = some (.Free v))
    (he : RawTermDenotes (termCell s) e raw)
    (hr : RawTermDenotes (termCell s) r (raw.close v d.val))
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract s e target d r =
      ok s') : StoreOK L s' ∧ termCell s' = termCell s ∧ TermArenasExtend s s' := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  refine ⟨⟨hok.terms.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    ⟨hok.freeNames.sound, hok.freeNames.complete⟩, ?_, hok.substs, hok.blocks, hok.values⟩, rfl,
    ⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _⟩⟩
  intro e' t' d' r' hh
  rcases cache_insert_has hc hh with ⟨rfl, rfl, rfl, rfl⟩ | hold
  · exact ⟨v, raw, ht, he, hr⟩
  · exact hok.abstracts e' t' d' r' hold

/-- `intern` of a non-rigid shape builds the node through `Storage::node`. -/
theorem make_node_levels {sh : scope_store.Shape} {node : expr_ast.Node} {P : U32 → Prop}
    (h : scope_backend.make_node sh = ok (some node)) : NodeLevelsOK P node := by
  unfold scope_backend.make_node at h
  split at h <;> (try split at h) <;> cases Result.ok_injective h <;> trivial

/-- `Storage::node` returning no handle leaves the store alone. -/
theorem storage_node_none {s s' : scope_backend.Storage} {node : expr_ast.Node} {leaf uh : Bool}
    (hwf : TermStoreWF s) (h : scope_backend.Storage.node s node leaf uh = ok (none, s')) : s' = s :=
  storage_node_spec hwf h

/-- The packed kinds `Store::shape` reports as rigid. -/
def LeafKind (k : scope_backend.PackedKind) : Prop :=
  k = .Free ∨ k = .«Sort» ∨ k = .Const ∨ k = .Nat ∨ k = .Str

/-- What `Store::shape` reports about the cell of `e`. -/
def ShapeAt (s : scope_backend.Storage) (e : U32) : scope_store.Shape → Prop
  | .Bound i => termCell s e.val = some (.Bound i)
  | .Rigid k => k = e ∧ ∃ p, arenaCell s.packed e.val = some p ∧ LeafKind p.kind
  | .App a b => termCell s e.val = some (.App a b)
  | .Bind k a b => termCell s e.val = some (if k then .Lam a b else .Pi a b)
  | .Let a x b => termCell s e.val = some (.Let a x b)
  | .Proj x y a => termCell s e.val = some (.Proj x y a)

/-- `Store::shape` reads the packed cell of `e`. -/
theorem shape_at {s : scope_backend.Storage} {e : U32} {sh : scope_store.Shape}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.shape s e = ok sh) :
    (∃ p, arenaCell s.packed e.val = some p) ∧ ShapeAt s e sh := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.shape
    scope_backend.Storage.view_packed scope_backend.PackedNode.decode_view at h
  simp only [lift, bind_ok] at h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  have hcell : arenaCell s.packed e.val = some p := by
    have := arenaCell_of_index (α := scope_backend.PackedNode) hp
    rwa [cast_usize_val] at this
  refine ⟨⟨p, hcell⟩, ?_⟩
  cases hk : p.kind <;> simp only [hk, bind_ok] at h
  case Bound | App | Lam | Pi =>
    cases Result.ok_injective h
    simp only [ShapeAt, termCell_eq, hcell, Option.bind_some, packedTerm, hk, ↓reduceIte,
      Bool.false_eq_true]
  case Free | «Sort» | Const | Nat | Str =>
    cases Result.ok_injective h
    exact ⟨rfl, p, hcell, by simp [LeafKind, hk]⟩
  case Let | Proj =>
    obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
    obtain ⟨arr, harr, hnv⟩ := bind_eq_ok hnv
    obtain ⟨v, hv, hnv⟩ := bind_eq_ok hnv
    obtain ⟨w, hw, hnv⟩ := bind_eq_ok hnv
    cases Result.ok_injective hnv
    cases Result.ok_injective h
    unfold scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
      at harr
    simp only [lift, bind_ok] at harr
    have hx := arenaCell_of_index (a := s.extra) harr
    rw [cast_usize_val] at hx
    have hv' := array_index_usize_getElem? hv
    have hw' := array_index_usize_getElem? hw
    simp only [ShapeAt, termCell_eq, hcell, Option.bind_some, packedTerm, hk, hx, Option.bind_eq_bind]
    simp only [show (0#usize : Usize).val = 0 from rfl, show (1#usize : Usize).val = 1 from rfl]
      at hv' hw'
    simp only [hv', hw', Option.bind_some]

/-- A cell `shape` reports as rigid holds a leaf; abstracting a variable other than its own keeps it. -/
theorem rigid_close {s : scope_backend.Storage} {e v : U32} {p : scope_backend.PackedNode}
    {raw : RawTerm} (d : Nat) (hp : arenaCell s.packed e.val = some p) (hk : LeafKind p.kind)
    (hraw : RawTermDenotes (termCell s) e raw) (hne : termCell s e.val ≠ some (.Free v)) :
    raw.close v d = raw := by
  obtain ⟨n, hn⟩ := rawTermDenotes_cell hraw
  have hr := raw_inv hn hraw
  have hn' := hn
  rw [termCell_eq, hp, Option.bind_some] at hn'
  cases n <;> simp only [RawOfNode] at hr
  all_goals first
    | (exfalso
       rcases hk with hk | hk | hk | hk | hk <;> simp [packedTerm, hk, Option.bind_eq_some_iff] at hn'
       done)
    | (subst hr; rfl)
    | (rename_i w
       subst hr
       have : w ≠ v := fun hw => hne (by rw [hn, hw])
       simp [RawTerm.close, this])

/-- What the rebuild step of `close_atom` establishes for its outcome. -/
@[reducible] def CloseStep (L : verified_arena.Arena level_ast.Univ) (v depth : U32) (store : scope_backend.Storage) (e : U32) :
    _root_.Sum (scope_backend.Storage × scope_store.Shape) (Option U32 × scope_backend.Storage) →
      Prop
  | .inr p => StoreOK L p.2 ∧ TermArenasExtend store p.2 ∧
      (∀ N, AllCellNames N store → AllCellNames N p.2) ∧
      ∀ r, p.1 = some r → ∀ raw, RawTermDenotes (termCell store) e raw →
        RawTermDenotes (termCell p.2) r (raw.close v depth.val)
  | .inl p => StoreOK L p.1 ∧ TermArenasExtend store p.1 ∧
      (∀ N, AllCellNames N store → AllCellNames N p.1) ∧
      ∀ raw, RawTermDenotes (termCell store) e raw → ∃ node,
        scope_backend.make_node p.2 = ok (some node) ∧
        RawOfNode (termCell p.1) node (raw.close v depth.val)

theorem close_atom_ok (target v : U32) :
    ∀ (store : scope_backend.Storage) (e depth : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.close_atom SI store e target depth = ok out →
      StoreOK L store → termCell store target.val = some (.Free v) →
      StoreOK L out.2 ∧ TermArenasExtend store out.2 ∧
        (∀ N, AllCellNames N store → AllCellNames N out.2) ∧
        ∀ r, out.1 = some r → ∀ raw, RawTermDenotes (termCell store) e raw →
          RawTermDenotes (termCell out.2) r (raw.close v depth.val) := by
  sorry

#print axioms close_atom_ok

end Layered.Terms
