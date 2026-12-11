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

end Leap.Host.Accessors
