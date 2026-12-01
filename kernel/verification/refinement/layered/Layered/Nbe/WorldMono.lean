import Layered.Nbe.Judgments

/-!
# Judgments under World Extension

A world `W'` extends `W` when it keeps every node, source level, level, declaration, native
operation and authorization of `W` and has the same known constants. Every world predicate used by
`Derives` is monotone under extension, and so is `Derives`: a derivation over a term store and
environment stays valid once the store and environment grow.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel

namespace Layered.Nbe

/-- `W'` keeps everything `W` knows. -/
structure WorldExtends (W W' : World) : Prop where
  node : ∀ e n, W.node e = some n → W'.node e = some n
  srcLevel : ∀ l u, W.srcLevel l = some u → W'.srcLevel l = some u
  level : ∀ l u, W.level l = some u → W'.level l = some u
  decl : ∀ n d, W.decl n = some d → W'.decl n = some d
  known : W'.known = W.known
  natOp : ∀ n op, W.natOp n = some op → W'.natOp n = some op
  authorized : ∀ n, W.authorized n → W'.authorized n

namespace WorldExtends

variable {W W' W'' : World}

theorem refl (W : World) : WorldExtends W W :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, rfl, fun _ _ h => h, fun _ h => h⟩

theorem trans (h₁ : WorldExtends W W') (h₂ : WorldExtends W' W'') : WorldExtends W W'' :=
  ⟨fun e n h => h₂.node e n (h₁.node e n h), fun l u h => h₂.srcLevel l u (h₁.srcLevel l u h),
    fun l u h => h₂.level l u (h₁.level l u h), fun n d h => h₂.decl n d (h₁.decl n d h),
    h₂.known.trans h₁.known, fun n op h => h₂.natOp n op (h₁.natOp n op h),
    fun n h => h₂.authorized n (h₁.authorized n h)⟩

/-- A non-opaque class names a declared row, which the extension keeps. -/
theorem cls (hX : WorldExtends W W') {n : Std.U32} {c : nbe.Class} (h : W.cls n = c)
    (hc : c ≠ .Opaque) : W'.cls n = c := by
  unfold World.cls at h ⊢
  cases hd : W.decl n with
  | none => rw [hd] at h; exact absurd h.symm hc
  | some d => rw [hX.decl _ _ hd, ← h, hd]

end WorldExtends

variable {W W' : World}

theorem mapM_option_mono {α β : Type} {f g : α → Option β} (hfg : ∀ x y, f x = some y → g x = some y) :
    ∀ (l : List α) (ls : List β), l.mapM f = some ls → l.mapM g = some ls
  | [], ls, h => by simpa using h
  | x :: xs, ls, h => by
    rw [List.mapM_cons] at h ⊢
    cases hfx : f x with
    | none => simp [hfx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hfx, hxs] at h
      | some ys =>
        simp only [hfx, hxs, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        simp [hfg x y hfx, mapM_option_mono hfg xs ys hxs]

theorem World.args_mono (hX : WorldExtends W W') {us : expr_ast.universe_args.UniverseArgs}
    {ls : List Lvl} (h : W.args us = some ls) : W'.args us = some ls :=
  mapM_option_mono hX.level _ _ h

namespace World

theorem LevelUsesOnly.mono_world (hX : WorldExtends W W') {l : Std.U32} {ps : List Std.U32}
    (h : W.LevelUsesOnly l ps) : W'.LevelUsesOnly l ps := by
  induction h with
  | zero h1 => exact .zero (hX.srcLevel _ _ h1)
  | param h1 h2 => exact .param (hX.srcLevel _ _ h1) h2
  | succ h1 _ ih => exact .succ (hX.srcLevel _ _ h1) ih
  | max h1 _ _ iha ihb => exact .max (hX.srcLevel _ _ h1) iha ihb
  | imax h1 _ _ iha ihb => exact .imax (hX.srcLevel _ _ h1) iha ihb

theorem ClassIs.mono_world (hX : WorldExtends W W') {n : Std.U32} {c : nbe.Class}
    (h : W.ClassIs n c) : W'.ClassIs n c :=
  ⟨hX.cls h.1 h.2, h.2⟩

theorem ClassFits.mono_world (hX : WorldExtends W W') {n : Std.U32} {c : nbe.Class}
    (h : W.ClassFits n c) : W'.ClassFits n c := by
  rcases h with h | h
  · by_cases hc : c = .Opaque
    · exact .inr hc
    · exact .inl (hX.cls h.symm hc).symm
  · exact .inr h

theorem Known.mono_world (hX : WorldExtends W W') {k : Option Std.U32} {n : Std.U32}
    (h : W.Known k n) : W'.Known k n := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h.2
  exact ⟨h.1, by rw [hX.decl _ _ hd]; rfl⟩

theorem ReservedSafe.mono_world (hX : WorldExtends W W') {k : Option Std.U32} {n : Std.U32}
    (h : W.ReservedSafe k n) : W'.ReservedSafe k n := by
  obtain ⟨hk, d, hd, hs⟩ := h
  exact ⟨hk, d, hX.decl _ _ hd, hs⟩

theorem Named.mono_world (hX : WorldExtends W W') {n : Std.U32} {us : List Lvl} {v : CVal}
    (h : W.Named n us v) : W'.Named n us v := by
  obtain ⟨c, hc, hv⟩ := h
  exact ⟨c, hc.mono_world hX, hv⟩

theorem SchemaTypeOne.mono_world (hX : WorldExtends W W') {d : DeclInfo} (h : W.SchemaTypeOne d) :
    W'.SchemaTypeOne d := by
  obtain ⟨hp, l, hn, hl⟩ := h
  exact ⟨hp, l, hX.node _ _ hn, hX.level _ _ hl⟩

theorem SchemaDomain.mono_world (hX : WorldExtends W W') {e u : Std.U32} (h : W.SchemaDomain e u) :
    W'.SchemaDomain e u := by
  obtain ⟨l, hn, hl⟩ := h
  exact ⟨l, hX.node _ _ hn, hX.level _ _ hl⟩

theorem SchemaListType.mono_world (hX : WorldExtends W W') {c e u : Std.U32} {i : Nat}
    (h : W.SchemaListType c e u i) : W'.SchemaListType c e u i := by
  obtain ⟨f, a, us, l, bi, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨f, a, us, l, bi, hX.node _ _ h1, hX.node _ _ h2, World.args_mono hX h3, h4, hX.node _ _ h5, h6⟩

theorem StringTypeSchema.mono_world (hX : WorldExtends W W') {e : Std.U32} (h : W.StringTypeSchema e) :
    W'.StringTypeSchema e := by
  obtain ⟨⟨s, hs⟩, nStr, nOfList, nChar, nOfNat, nList, nNil, nCons, nNat, nZero, nSucc,
    dStr, dOfList, dChar, dOfNat, dList, dNil, dCons, dNat, dZero, dSucc,
    k1, d1, s1, k2, d2, s2, k3, d3, s3, k4, d4, s4, k5, d5, s5, k6, d6, s6, k7, d7, s7,
    k8, d8, s8, k9, d9, s9, k10, d10, s10, c1, c2, c3, c4, c5, c6, c7⟩ := h
  obtain ⟨p2, a, b, f, ch, usList, usCh, usStr, e1, e2, e3, e4, e5, e6, e7, e8⟩ := c2
  obtain ⟨p4, a', b', usNat, usCh', f1, f2, f3, f4, f5⟩ := c4
  obtain ⟨u, p5, a5, b5, g1, g2, g3⟩ := c5
  obtain ⟨u6, p6, a6, b6, g4, g5, g6⟩ := c6
  obtain ⟨u7, p7, a71, b71, a72, b72, a73, b73, g7, g8, g9, g10, g11, g12, g13⟩ := c7
  rw [← hX.known] at k1 k2 k3 k4 k5 k6 k7 k8 k9 k10
  exact ⟨⟨s, hX.node _ _ hs⟩, nStr, nOfList, nChar, nOfNat, nList, nNil, nCons, nNat, nZero, nSucc,
    dStr, dOfList, dChar, dOfNat, dList, dNil, dCons, dNat, dZero, dSucc,
    k1, hX.decl _ _ d1, s1, k2, hX.decl _ _ d2, s2, k3, hX.decl _ _ d3, s3, k4, hX.decl _ _ d4, s4,
    k5, hX.decl _ _ d5, s5, k6, hX.decl _ _ d6, s6, k7, hX.decl _ _ d7, s7, k8, hX.decl _ _ d8, s8,
    k9, hX.decl _ _ d9, s9, k10, hX.decl _ _ d10, s10, c1.mono_world hX,
    ⟨p2, a, b, f, ch, usList, usCh, usStr, hX.node _ _ e1, hX.node _ _ e2, hX.node _ _ e3,
      World.args_mono hX e4, hX.node _ _ e5, World.args_mono hX e6, hX.node _ _ e7, World.args_mono hX e8⟩,
    c3.mono_world hX,
    ⟨p4, a', b', usNat, usCh', hX.node _ _ f1, hX.node _ _ f2, World.args_mono hX f3, hX.node _ _ f4,
      World.args_mono hX f5⟩,
    ⟨u, p5, a5, b5, hX.node _ _ g1, g2.mono_world hX, g3.mono_world hX⟩,
    ⟨u6, p6, a6, b6, hX.node _ _ g4, g5.mono_world hX, g6.mono_world hX⟩,
    ⟨u7, p7, a71, b71, a72, b72, a73, b73, hX.node _ _ g7, g8.mono_world hX, hX.node _ _ g9,
      hX.node _ _ g10, hX.node _ _ g11, g12.mono_world hX, g13.mono_world hX⟩⟩

theorem StringWrapper.mono_world (hX : WorldExtends W W') {ol : Std.U32} (h : W.StringWrapper ol) :
    W'.StringWrapper ol := by
  obtain ⟨hk, d, value, hints, dom, body, hd, hkind, hs, hn⟩ := h
  exact ⟨by rw [hX.known]; exact hk, d, value, hints, dom, body, hX.decl _ _ hd, hkind, hs, hX.node _ _ hn⟩

end World

theorem Avoids.mono_world (hX : WorldExtends W W') {e : Std.U32} {i : Nat} (h : Avoids W e i) :
    Avoids W' e i := by
  induction h with
  | bound h1 h2 => exact .bound (hX.node _ _ h1) h2
  | free h1 => exact .free (hX.node _ _ h1)
  | sort h1 => exact .sort (hX.node _ _ h1)
  | const h1 => exact .const (hX.node _ _ h1)
  | nat h1 => exact .nat (hX.node _ _ h1)
  | str h1 => exact .str (hX.node _ _ h1)
  | app h1 _ _ ihf iha => exact .app (hX.node _ _ h1) ihf iha
  | lam h1 _ _ ihd ihb => exact .lam (hX.node _ _ h1) ihd ihb
  | pi h1 _ _ ihd ihb => exact .pi (hX.node _ _ h1) ihd ihb
  | letE h1 _ _ _ iht ihv ihb => exact .letE (hX.node _ _ h1) iht ihv ihb
  | proj h1 _ ihs => exact .proj (hX.node _ _ h1) ihs

theorem PiAvoids.mono_world (hX : WorldExtends W W') {v : CVal} (h : PiAvoids W v) : PiAvoids W' v := by
  cases v <;> simp only [PiAvoids] at h ⊢ <;> exact h.mono_world hX

theorem LamsTo.mono_world (hX : WorldExtends W W') {e b : Std.U32} {k : Nat} (h : LamsTo W e k b) :
    LamsTo W' e k b := by
  induction h with
  | zero => exact .zero
  | succ h1 _ ih => exact .succ (hX.node _ _ h1) ih

theorem PisTo.mono_world (hX : WorldExtends W W') {e b : Std.U32} {k : Nat} (h : PisTo W e k b) :
    PisTo W' e k b := by
  induction h with
  | zero => exact .zero
  | succ h1 _ ih => exact .succ (hX.node _ _ h1) ih

theorem AbsentArg.mono_world (hX : WorldExtends W W') {n : Std.U32} {i : Nat} (h : AbsentArg W n i) :
    AbsentArg W' n i := by
  obtain ⟨d, value, hints, k, body, t, dom, rest, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨d, value, hints, k, body, t, dom, rest, hX.decl _ _ h1, h2, h3, h4.mono_world hX, h5,
    h6.mono_world hX, h7.mono_world hX, hX.node _ _ h8, h9.mono_world hX⟩

theorem Agree.mono_world (hX : WorldExtends W W') {e : Std.U32} {σ σ' : CEnv} (h : Agree W e σ σ') :
    Agree W' e σ σ' :=
  ⟨h.1, fun i hi => h.2 i (fun ha => hi (ha.mono_world hX))⟩

theorem SameClosure.mono_world (hX : WorldExtends W W') {a b : CVal} (h : SameClosure W a b) :
    SameClosure W' a b := by
  cases a <;> cases b <;> simp only [SameClosure] at h ⊢
  all_goals
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨h1, h2, fun i hi => h3 i (fun ha => hi (ha.mono_world hX)),
      fun i hi => h4 i (fun ha => hi (ha.mono_world hX)), h5⟩

theorem SameHead.mono_world (hX : WorldExtends W W') {a b : CHead} (h : SameHead W a b) :
    SameHead W' a b := by
  cases a <;> cases b <;> simp only [SameHead] at h ⊢
  all_goals first
    | exact h
    | (obtain ⟨h1, h2, h3, h4⟩ := h
       exact ⟨h1, h2, h3.mono_world hX, h4.mono_world hX⟩)

theorem NonrecStructure.mono_world (hX : WorldExtends W W') {n : Std.U32} (h : NonrecStructure W n) :
    NonrecStructure W' n := by
  obtain ⟨d, params, ctors, refl, nst, all, res, idx, h1, h2, h3⟩ := h
  exact ⟨d, params, ctors, refl, nst, all, res, idx, hX.decl _ _ h1, h2, h3⟩

theorem NeverZeroOwner.mono_world (hX : WorldExtends W W') {n : Std.U32} (h : NeverZeroOwner W n) :
    NeverZeroOwner W' n := by
  obtain ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u, h1, h2, h3, h4⟩ := h
  exact ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u, hX.decl _ _ h1, h2, hX.level _ _ h3, h4⟩

theorem ProjectionOwnerSort.mono_world (hX : WorldExtends W W') {n : Std.U32} {b : Bool}
    (h : ProjectionOwnerSort W n b) : ProjectionOwnerSort W' n b := by
  obtain ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u, h1, h2, h3, h4⟩ := h
  exact ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u, hX.decl _ _ h1, h2, hX.level _ _ h3, h4⟩

theorem NatCtor.mono_world (hX : WorldExtends W W') {k : Nat} {c : CVal} (h : NatCtor W k c) :
    NatCtor W' k c := by
  cases k with
  | zero =>
    obtain ⟨z, h1, h2⟩ := h
    exact ⟨z, by rw [hX.known]; exact h1.mono_world hX, h2.mono_world hX⟩
  | succ k =>
    obtain ⟨s, h1, cls, h2, h3⟩ := h
    exact ⟨s, by rw [hX.known]; exact h1.mono_world hX, cls, h2.mono_world hX, h3⟩

theorem NatZeroV.mono_world (hX : WorldExtends W W') {v : CVal} (h : NatZeroV W v) : NatZeroV W' v := by
  unfold NatZeroV at h ⊢
  split at h <;> (try rw [hX.known]) <;> exact h

theorem NatPredV.mono_world (hX : WorldExtends W W') {v r : CVal} (h : NatPredV W v r) :
    NatPredV W' v r := by
  unfold NatPredV at h ⊢
  split at h <;> (try rw [hX.known]) <;> exact h

theorem SuccLit.world_iff (hX : WorldExtends W W') {h : CHead} {args : List CVal} {a : CVal} :
    SuccLit W' h args a ↔ SuccLit W h args a := by
  unfold SuccLit; rw [hX.known]

theorem NeutralApplication.mono_world (hX : WorldExtends W W') {h : CHead} {args : List CVal} {a : CVal}
    (hn : NeutralApplication W h args a) : NeutralApplication W' h args a :=
  ⟨fun hs => hn.1 ((SuccLit.world_iff hX).mp hs),
    fun n us k h1 h2 h3 => (hn.2 n us k h1 h2 h3).mono_world hX⟩

theorem ProjStuck.mono_world (hX : WorldExtends W W') {s : CVal} {n : Std.U32} {i : Nat}
    (h : ProjStuck W s n i) : ProjStuck W' s n i := by
  unfold ProjStuck at h ⊢
  split at h
  · obtain ⟨d, h1, h2⟩ := h
    exact ⟨d, hX.decl _ _ h1, h2⟩
  all_goals exact h

theorem NativeResult.mono_world (hX : WorldExtends W W') {op : nbe.NatOp} {x y : Nat} {r : CVal}
    (h : NativeResult W op x y r) : NativeResult W' op x y r := by
  cases op <;> simp only [NativeResult] at h ⊢ <;> try exact h
  all_goals
    split at h <;> simp only [*, ↓reduceIte] <;>
      (obtain ⟨b, h1, h2⟩ := h; exact ⟨b, by rw [hX.known]; exact h1.mono_world hX, h2.mono_world hX⟩)

theorem TagRel.mono {fits fits' : Std.U32 → nbe.Class → Prop} (hf : ∀ n c, fits n c → fits' n c)
    {k : TagKind} {a b : k.Code} (h : TagRel fits k a b) : TagRel fits' k a b := by
  induction h with
  | neutral _ _ ih1 ih2 => exact .neutral ih1 ih2
  | lam _ ih => exact .lam ih
  | pi _ ih => exact .pi ih
  | lamType _ _ ih1 ih2 => exact .lamType ih1 ih2
  | sort => exact .sort
  | nat => exact .nat
  | str => exact .str
  | unused => exact .unused
  | rigid _ ih => exact .rigid ih
  | loc _ ih => exact .loc ih
  | const h1 h2 => exact .const (hf _ _ h1) (hf _ _ h2)
  | proj _ ih => exact .proj ih
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2
  | env _ ih => exact .env ih
  | cellsNil => exact .cellsNil
  | none _ ih => exact .none ih
  | some _ _ ih1 ih2 => exact .some ih1 ih2

theorem TagRel.mono_world (hX : WorldExtends W W') {k : TagKind} {a b : k.Code}
    (h : TagRel W.ClassFits k a b) : TagRel W'.ClassFits k a b :=
  h.mono (fun _ _ hc => hc.mono_world hX)

end Layered.Nbe
