module

public import LeapRefinement.Host.Twin.Aliases
public import LeapRefinement.Host.Twin.Program
public import LeapRefinement.Host.PureRun
public import LeapRefinement.Terms.ArenaWF

/-! Accessor transfers: a returning pure run of a page-reading accessor on a legal cursor is the source accessor's
result, for a base whose pages read the image's records (`FlatBaseOK`). -/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Generated (PageRecordKind)

@[expose] public section

namespace Leap.Host.Accessors

/-- A legal `pagesGet` reply is the record decoded from the image at its index. -/
theorem pagesGet_decode {o : Option InputId} {k : PageRecordKind} {p : storage.page_cache.Pages k.Elem} {i : Usize}
    {v : k.Elem} {t : Nat}
    (h : LegalReply pureClosures o ⟨.pagesGet k, (p, i), v, t⟩) : k.record.decode p.cache.image i = ok v := by
  obtain ⟨σ, σ', hr⟩ := h
  cases hr with
  | pagesGet _ hdec =>
    have hrun : (pureDecodeUncached k p i).core _ = ok (v, []) := hdec
    cases k <;>
    · simp only [pureDecodeUncached, BodyImplementation.implementation] at hrun
      obtain ⟨hv, -⟩ := body_lift_ok hrun
      try simp only [storage.page_cache.Pages.decode_uncached, storage.page_cache.Cache.decode_uncached] at hv
      simpa [lift, alloc.sync.Arc.deref, PageRecordKind.record] using hv

theorem as_ref_ok {T : Type} {x : Option T} {y : Option T} (h : core.option.Option.as_ref x = ok y) : x = y := by
  simpa [core.option.Option.as_ref] using h

/-- The twin's `Base::get_packed` core at each page record kind. -/
noncomputable def twinGetPacked : (k : PageRecordKind) → storage.Base k.Elem → Usize → Body pureSignature (Option k.Elem)
  | .ArrayU322 => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Array_U32_ofNat_Nat_instOfNatNat__proof_3_ArrayU322
  | .PairArcStrU32 => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_Arc_Str_U32_PairArcStrU32
  | .PairNameKeyU32 => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_NameKey_U32_PairNameKeyU32
  | .PairU32ArcDecl => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_Arc_Decl_PairU32ArcDecl
  | .PairU32ArcInstalled => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_Arc_Installed_PairU32ArcInstalled
  | .PairU32ArcStr => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_Arc_Str_PairU32ArcStr
  | .PairU32U32 => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_PairU32U32
  | .PairU32VecU32 => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_Vec_PairU32VecU32
  | .PairUnivU32 => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_Univ_U32_PairUnivU32
  | .U32 => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.U32
  | .U64 => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.U64
  | .ArcBigUint => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Arc_BigUint_ArcBigUint
  | .ArcStr => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Arc_Str_ArcStr
  | .ArcString => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Arc_String_ArcString
  | .VecU32 => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Vec_U32_VecU32
  | .VecU64 => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Vec_U64_VecU64
  | .OptionArcStr => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Option_Arc_Str_OptionArcStr
  | .NameKey => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.NameKey
  | .Univ => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Univ
  | .PackedNode => Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.PackedNode

/-- The page record kinds whose `Base::get` the kernel calls. -/
inductive GetKind where
  | PairArcStrU32
  | PairNameKeyU32
  | PairU32ArcDecl
  | PairU32ArcInstalled
  | PairU32ArcStr
  | PairU32U32
  | PairU32VecU32
  | PairUnivU32
  | U32
  | ArcStr
  | VecU32
  | VecU64
  | OptionArcStr

/-- The page record kind of a `GetKind`. -/
abbrev GetKind.kind : GetKind → PageRecordKind
  | .PairArcStrU32 => .PairArcStrU32
  | .PairNameKeyU32 => .PairNameKeyU32
  | .PairU32ArcDecl => .PairU32ArcDecl
  | .PairU32ArcInstalled => .PairU32ArcInstalled
  | .PairU32ArcStr => .PairU32ArcStr
  | .PairU32U32 => .PairU32U32
  | .PairU32VecU32 => .PairU32VecU32
  | .PairUnivU32 => .PairUnivU32
  | .U32 => .U32
  | .ArcStr => .ArcStr
  | .VecU32 => .VecU32
  | .VecU64 => .VecU64
  | .OptionArcStr => .OptionArcStr

/-- The twin's `Base::get` core at each kind it is called at. -/
noncomputable def twinGet : (g : GetKind) → storage.Base g.kind.Elem → Usize → Body pureSignature (Option g.kind.Elem)
  | .PairArcStrU32 => Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_Arc_Str_U32_PairArcStrU32
  | .PairNameKeyU32 => Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_NameKey_U32_PairNameKeyU32
  | .PairU32ArcDecl => Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Arc_Decl_PairU32ArcDecl
  | .PairU32ArcInstalled => Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Arc_Installed_PairU32ArcInstalled
  | .PairU32ArcStr => Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Arc_Str_PairU32ArcStr
  | .PairU32U32 => Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_PairU32U32
  | .PairU32VecU32 => Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Vec_PairU32VecU32
  | .PairUnivU32 => Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_Univ_U32_PairUnivU32
  | .U32 => Leap.Host.Twin.Body.Kernel.storage.Base.get.U32
  | .ArcStr => Leap.Host.Twin.Body.Kernel.storage.Base.get.Arc_Str_ArcStr
  | .VecU32 => Leap.Host.Twin.Body.Kernel.storage.Base.get.Vec_U32_VecU32
  | .VecU64 => Leap.Host.Twin.Body.Kernel.storage.Base.get.Vec_U64_VecU64
  | .OptionArcStr => Leap.Host.Twin.Body.Kernel.storage.Base.get.Option_Arc_Str_OptionArcStr

/-- A returning pure run of `Base::get_packed` on a cursor of legal replies reads what the source reads, for a
well-formed flat base. -/
theorem get_packed_transfer (k : PageRecordKind) {b : storage.Base k.Elem} {i : Usize} {own : Option InputId}
    {q rest : Cursor pureSignature} {o : Option k.Elem}
    (hb : FlatBaseOK k.record b)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (twinGetPacked k b i).eval (twinGetPacked k b i).entry q = ok (o, rest)) :
    storage.Base.get_packed k.record b i = ok o := by
  cases k <;> simp only [twinGetPacked] at h <;> (first | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Array_U32_ofNat_Nat_instOfNatNat__proof_3_ArrayU322.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_Arc_Str_U32_PairArcStrU32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_NameKey_U32_PairNameKeyU32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_Arc_Decl_PairU32ArcDecl.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_Arc_Installed_PairU32ArcInstalled.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_Arc_Str_PairU32ArcStr.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_PairU32U32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_Vec_PairU32VecU32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_Univ_U32_PairUnivU32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.U32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.U64.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Arc_BigUint_ArcBigUint.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Arc_Str_ArcStr.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Arc_String_ArcString.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Vec_U32_VecU32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Vec_U64_VecU64.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Option_Arc_Str_OptionArcStr.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.NameKey.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Univ.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.PackedNode.eq_body] at h) <;>
  · obtain ⟨fo, hfo, h⟩ := body_bind_lift_ok h
    have hfl := as_ref_ok hfo
    unfold storage.Base.get_packed
    rw [hfo, bind_ok]
    cases fo with
    | none => exact (body_lift_ok h).1
    | some fl =>
      dsimp only at h ⊢
      by_cases hs : i ≥ fl.sealed_len
      · replace h := (body_dite_pos hs).symm.trans h
        simp only [hs, ↓reduceIte]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hs).symm.trans h
        simp only [hs, ↓reduceIte]
        by_cases hp : i < fl.prefix_len
        · replace h := (body_dite_pos hp).symm.trans h
          simp only [hp, ↓reduceIte]
          obtain ⟨po, hpo, h⟩ := body_bind_lift_ok h
          rw [hpo, bind_ok]
          cases po with
          | none => exact (body_lift_ok h).1
          | some pg =>
            dsimp only at h ⊢
            obtain ⟨v, mid, hr, h⟩ := body_bind_ok h
            obtain ⟨t, hqe⟩ := body_read_ok hr
            have hv := (body_lift_ok h).1
            have hdec := pagesGet_decode (hq _ (by rw [hqe]; exact List.mem_cons_self ..))
            obtain ⟨-, -, -, -, -, hpages, -⟩ := hb.flatOK fl hfl
            obtain ⟨hcl, hread⟩ := hpages pg (as_ref_ok hpo)
            obtain ⟨v', hv', hget⟩ := hread.get (show i.val < pg.cache.len.val by rw [hcl]; exact hp)
            cases Result.ok_injective (hdec.symm.trans hv')
            rw [hget, bind_ok]
            exact hv
        · replace h := (body_dite_neg hp).symm.trans h
          simp only [hp, ↓reduceIte]
          exact (body_lift_ok h).1

/-- A returning pure run of `Base::get` on a cursor of legal replies reads what the source reads, for a well-formed
flat base. -/
theorem get_transfer (g : GetKind) {b : storage.Base g.kind.Elem} {i : Usize} {own : Option InputId}
    {q rest : Cursor pureSignature} {o : Option g.kind.Elem}
    (hb : FlatBaseOK g.kind.record b)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (twinGet g b i).eval (twinGet g b i).entry q = ok (o, rest)) :
    storage.Base.get g.kind.record b i = ok o := by
  cases g <;> simp only [twinGet] at h <;> (first | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_Arc_Str_U32_PairArcStrU32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_NameKey_U32_PairNameKeyU32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Arc_Decl_PairU32ArcDecl.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Arc_Installed_PairU32ArcInstalled.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Arc_Str_PairU32ArcStr.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_PairU32U32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Vec_PairU32VecU32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_Univ_U32_PairUnivU32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.U32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Arc_Str_ArcStr.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Vec_U32_VecU32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Vec_U64_VecU64.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Option_Arc_Str_OptionArcStr.eq_body] at h) <;>
  · obtain ⟨vo, hvo, h⟩ := body_bind_lift_ok h
    unfold storage.Base.get
    dsimp only
    rw [hvo, bind_ok]
    cases vo with
    | none =>
      dsimp only at h ⊢
      by_cases hn : core.option.Option.is_none b.flat = true
      · replace h := (body_dite_pos hn).symm.trans h
        simp only [hn, ↓reduceIte]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hn).symm.trans h
        simp only [hn, ↓reduceIte, Bool.false_eq_true]
        exact get_packed_transfer _ hb hq h
    | some v =>
      dsimp only at h ⊢
      exact (body_lift_ok h).1

/-- The page record kinds whose `Base::get_with_tail` (through `Arena::get`, `Arena::index`, `Arena::try_get`) the kernel
calls. -/
inductive TailKind where
  | ArcBigUint
  | ArcStr
  | ArcString
  | ArrayU322
  | NameKey
  | PackedNode
  | U32
  | U64
  | Univ

/-- The page record kind of a `TailKind`. -/
abbrev TailKind.kind : TailKind → PageRecordKind
  | .ArcBigUint => .ArcBigUint
  | .ArcStr => .ArcStr
  | .ArcString => .ArcString
  | .ArrayU322 => .ArrayU322
  | .NameKey => .NameKey
  | .PackedNode => .PackedNode
  | .U32 => .U32
  | .U64 => .U64
  | .Univ => .Univ

/-- The kinds whose `Arena::try_get` the kernel calls. -/
inductive TryKind where
  | ArcStr
  | NameKey
  | PackedNode
  | Univ

/-- The `TailKind` of a `TryKind`. -/
abbrev TryKind.tail : TryKind → TailKind
  | .ArcStr => .ArcStr
  | .NameKey => .NameKey
  | .PackedNode => .PackedNode
  | .Univ => .Univ

/-- The twin's `storage.Base.get_with_tail` core at each kind. -/
noncomputable def twinGetWithTail : (t : TailKind) → storage.Base t.kind.Elem → Usize → Slice t.kind.Elem → Body pureSignature (Option t.kind.Elem)
  | .ArcBigUint => Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.Arc_BigUint_ArcBigUint
  | .ArcStr => Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.Arc_Str_ArcStr
  | .ArcString => Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.Arc_String_ArcString
  | .ArrayU322 => Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.Array_U32_ofNat_Nat_instOfNatNat__proof_3_ArrayU322
  | .NameKey => Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.NameKey
  | .PackedNode => Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.PackedNode
  | .U32 => Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.U32
  | .U64 => Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.U64
  | .Univ => Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.Univ

/-- The twin's `verified_arena.Arena.get` core at each kind. -/
noncomputable def twinArenaGet : (t : TailKind) → verified_arena.Arena t.kind.Elem → Usize → Body pureSignature t.kind.Elem
  | .ArcBigUint => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.Arc_BigUint_ArcBigUint
  | .ArcStr => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.Arc_Str_ArcStr
  | .ArcString => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.Arc_String_ArcString
  | .ArrayU322 => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.Array_U32_ofNat_Nat_instOfNatNat__proof_3_ArrayU322
  | .NameKey => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.NameKey
  | .PackedNode => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.PackedNode
  | .U32 => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.U32
  | .U64 => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.U64
  | .Univ => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.Univ

/-- The twin's `verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index` core at each kind. -/
noncomputable def twinArenaIndex : (t : TailKind) → verified_arena.Arena t.kind.Elem → Usize → Body pureSignature t.kind.Elem
  | .ArcBigUint => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.Arc_BigUint_ArcBigUint
  | .ArcStr => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.Arc_Str_ArcStr
  | .ArcString => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.Arc_String_ArcString
  | .ArrayU322 => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.Array_U32_ofNat_Nat_instOfNatNat__proof_3_ArrayU322
  | .NameKey => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.NameKey
  | .PackedNode => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.PackedNode
  | .U32 => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.U32
  | .U64 => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.U64
  | .Univ => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.Univ

/-- The twin's `Arena::try_get` core at each kind. -/
noncomputable def twinArenaTryGet : (t : TryKind) → verified_arena.Arena t.tail.kind.Elem → Usize → Body pureSignature (Option t.tail.kind.Elem)
  | .ArcStr => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.try_get.Arc_Str_ArcStr
  | .NameKey => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.try_get.NameKey
  | .PackedNode => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.try_get.PackedNode
  | .Univ => Leap.Host.Twin.Body.Kernel.verified_arena.Arena.try_get.Univ

/-- The shared payloads whose `arc_exclusive_mut` the kernel calls. -/
inductive ExclKind where
  | natsBase
  | nameBase
  | strsBase
  | pairBase
  | nameKeyBase
  | packedBase
  | levelArgsBase
  | wideMasksBase
  | levelBase
  | nameMap
  | hintMap
  | declMap
  | levelInterner

/-- The `PureArcKind` of an `ExclKind`. -/
abbrev ExclKind.arc : ExclKind → PureArcKind
  | .natsBase => .natsBase
  | .nameBase => .nameBase
  | .strsBase => .strsBase
  | .pairBase => .pairBase
  | .nameKeyBase => .nameKeyBase
  | .packedBase => .packedBase
  | .levelArgsBase => .levelArgsBase
  | .wideMasksBase => .wideMasksBase
  | .levelBase => .levelBase
  | .nameMap => .nameMap
  | .hintMap => .hintMap
  | .declMap => .declMap
  | .levelInterner => .levelInterner

/-- The twin's `arc_exclusive_mut` core at each payload. -/
noncomputable def twinArcExclusiveMut : (x : ExclKind) → alloc.sync.Arc x.arc.Val → Body pureSignature (x.arc.Val × (x.arc.Val → alloc.sync.Arc x.arc.Val))
  | .natsBase => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_Arc_BigUint
  | .nameBase => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_Arc_Str
  | .strsBase => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_Arc_String
  | .pairBase => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_Array_U32_ofNat_Nat_instOfNatNat__proof_1
  | .nameKeyBase => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_NameKey
  | .packedBase => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_PackedNode
  | .levelArgsBase => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_U32
  | .wideMasksBase => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_U64
  | .levelBase => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_Univ
  | .nameMap => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Map_Arc_Str_U32
  | .hintMap => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Map_U32
  | .declMap => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Map_U32_Arc_Decl
  | .levelInterner => Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Map_Univ_U32

/-- A returning pure run of `Base::get_with_tail` on a cursor of legal replies reads what the source reads, for a
well-formed flat base. -/
theorem get_with_tail_transfer (t : TailKind) {b : storage.Base t.kind.Elem} {i : Usize} {tail : Slice t.kind.Elem}
    {own : Option InputId} {q rest : Cursor pureSignature} {o : Option t.kind.Elem}
    (hb : FlatBaseOK t.kind.record b)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (twinGetWithTail t b i tail).eval (twinGetWithTail t b i tail).entry q = ok (o, rest)) :
    storage.Base.get_with_tail t.kind.record b i tail = ok o := by
  cases t <;> simp only [twinGetWithTail] at h <;> (first | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.Arc_BigUint_ArcBigUint.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.Arc_Str_ArcStr.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.Arc_String_ArcString.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.Array_U32_ofNat_Nat_instOfNatNat__proof_3_ArrayU322.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.NameKey.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.PackedNode.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.U32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.U64.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.storage.Base.get_with_tail.Univ.eq_body] at h) <;>
  · obtain ⟨vo, hvo, h⟩ := body_bind_lift_ok h
    unfold storage.Base.get_with_tail
    dsimp only
    rw [hvo, bind_ok]
    cases vo with
    | none =>
      dsimp only at h ⊢
      obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
      rw [hi1, bind_ok]
      obtain ⟨o1, ho1, h⟩ := body_bind_lift_ok h
      rw [ho1, bind_ok]
      cases o1 with
      | none => exact get_packed_transfer _ hb hq h
      | some v => exact (body_lift_ok h).1
    | some v => exact (body_lift_ok h).1

/-- A returning pure run of `Arena::get` on a cursor of legal replies reads what the source reads, for an arena whose
base is a well-formed flat base. -/
theorem arena_get_transfer (t : TailKind) {a : verified_arena.Arena t.kind.Elem} {i : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature} {v : t.kind.Elem}
    (hb : FlatBaseOK t.kind.record a.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (twinArenaGet t a i).eval (twinArenaGet t a i).entry q = ok (v, rest)) :
    verified_arena.Arena.get t.kind.record a i = ok v := by
  cases t <;> simp only [twinArenaGet] at h <;> (first | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.Arc_BigUint_ArcBigUint.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.Arc_Str_ArcStr.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.Arc_String_ArcString.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.Array_U32_ofNat_Nat_instOfNatNat__proof_3_ArrayU322.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.NameKey.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.PackedNode.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.U32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.U64.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.Univ.eq_body] at h) <;>
  · obtain ⟨b, hb', h⟩ := body_bind_lift_ok h
    obtain ⟨o, mid, h1, h2⟩ := body_bind_ok h
    cases Result.ok_injective hb'
    unfold verified_arena.Arena.get
    rw [hb', bind_ok]
    dsimp only
    rw [get_with_tail_transfer _ (b := a.base.deref) hb hq h1, bind_ok]
    exact (body_lift_ok h2).1

/-- `Arena::index` is `Arena::get`. -/
theorem arena_index_transfer (t : TailKind) {a : verified_arena.Arena t.kind.Elem} {i : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature} {v : t.kind.Elem}
    (hb : FlatBaseOK t.kind.record a.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (twinArenaIndex t a i).eval (twinArenaIndex t a i).entry q = ok (v, rest)) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t.kind.record a i = ok v := by
  unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
  cases t <;> simp only [twinArenaIndex] at h <;> (first | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.Arc_BigUint_ArcBigUint.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.Arc_Str_ArcStr.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.Arc_String_ArcString.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.Array_U32_ofNat_Nat_instOfNatNat__proof_3_ArrayU322.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.NameKey.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.PackedNode.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.U32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.U64.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.Univ.eq_body] at h) <;>
  exact arena_get_transfer _ hb hq h

/-- A returning pure run of `Arena::try_get` on a cursor of legal replies reads what the source reads, for an arena
whose base is a well-formed flat base. -/
theorem arena_try_get_transfer (t : TryKind) {a : verified_arena.Arena t.tail.kind.Elem} {i : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature} {o : Option t.tail.kind.Elem}
    (hb : FlatBaseOK t.tail.kind.record a.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (twinArenaTryGet t a i).eval (twinArenaTryGet t a i).entry q = ok (o, rest)) :
    verified_arena.Arena.try_get t.tail.kind.record a i = ok o := by
  cases t <;> simp only [twinArenaTryGet] at h <;> (first | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.try_get.Arc_Str_ArcStr.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.try_get.NameKey.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.try_get.PackedNode.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.try_get.Univ.eq_body] at h) <;>
  · obtain ⟨b, hb', h⟩ := body_bind_lift_ok h
    cases Result.ok_injective hb'
    unfold verified_arena.Arena.try_get
    rw [hb', bind_ok]
    exact get_with_tail_transfer _ hb hq h

/-- A returning pure run of `arc_exclusive_mut` on a cursor of legal replies returns what the source returns: a legal
`Arc::get_mut` reply that lets the run return hands out the payload with the identity write-back. -/
theorem arc_exclusive_mut_transfer (x : ExclKind) {a : alloc.sync.Arc x.arc.Val} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : x.arc.Val × (x.arc.Val → alloc.sync.Arc x.arc.Val)}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (twinArcExclusiveMut x a).eval (twinArcExclusiveMut x a).entry q = ok (r, rest)) :
    verified_exclusive.arc_exclusive_mut a = ok r := by
  cases x <;> simp only [twinArcExclusiveMut] at h <;> (first | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_Arc_BigUint.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_Arc_Str.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_Arc_String.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_Array_U32_ofNat_Nat_instOfNatNat__proof_1.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_NameKey.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_PackedNode.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_U32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_U64.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Base_Univ.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Map_Arc_Str_U32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Map_U32.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Map_U32_Arc_Decl.eq_body] at h | rw [Leap.Host.Twin.Body.Kernel.verified_exclusive.arc_exclusive_mut.Map_Univ_U32.eq_body] at h) <;>
  · obtain ⟨⟨ro, back⟩, mid, hr, h⟩ := body_bind_ok h
    obtain ⟨tk, hqe⟩ := body_read_ok hr
    obtain ⟨σ, σ', hok⟩ := hq _ (by rw [hqe]; exact List.mem_cons_self ..)
    have hv := (body_lift_ok h).1
    unfold verified_exclusive.arc_exclusive_mut
    rw [alloc.sync.Arc.get_mut.eq_source]
    unfold alloc.sync.Arc.get_mut.source
    cases hok with
    | arcGetMut hsome hnone =>
      cases ro with
      | none => simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hv
      | some y =>
        obtain ⟨rfl, hback⟩ := hsome y rfl
        simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hv ⊢
        rw [← hv]
        congr 1
        funext t1
        exact (hback t1).symm

end Leap.Host.Accessors
