import Proof.Nbe.ProvenanceCases

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Literals as constructor applications

The kernel turns a string literal into its constructor application (`strCtor`,
`strList`) and a natural literal into `Nat.zero` or `Nat.succ` of a literal
(`NatCtor`). Two such conversions of one literal build the same tree of named
constants, possibly recorded with different fitting classes, so their results
are linked by `tag` links with no evidence (`strList_link`, `strCtor_link`).
A projection from a string literal takes the character list, unless a
recorded class keeps it stuck at an inert head (`str_field_link`). -/

theorem appElims_cons (x : CVal) (xs : List CVal) : appElims (x :: xs) = .app x :: appElims xs := rfl

theorem appElims_getElem? (xs : List CVal) (j : Nat) : (appElims xs)[j]? = xs[j]?.map .app := by
  simp [appElims]

theorem World.Known.unique {W : World} {k : Option Std.U32} {a b} (ha : W.Known k a)
    (hb : W.Known k b) : a = b := by
  have := ha.1.symm.trans hb.1; simpa using this

/-- One constant at one universe list, recorded with two fitting classes and
applied to argument lists linked without evidence, is linked without
evidence. -/
theorem Prov.tag_apps {W : World} {Δ arg n us c c'} {xs xs' : List CVal}
    (hc : W.ClassFits n c) (hc' : W.ClassFits n c') (hlen : xs.length = xs'.length)
    (hl : ∀ (j : Nat) a a', xs[j]? = some a → xs'[j]? = some a' → Prov W Δ arg a a' 0) :
    Prov W Δ arg (.neutral (.const n us c) (appElims xs)) (.neutral (.const n us c') (appElims xs')) 0 := by
  refine .tag (sz := fun _ => 0) hc hc' (by simpa [appElims] using hlen) (fun j e e' he he' => ?_)
    (fun j a a' ha ha' => ?_) (fun _ => Nat.le_refl _)
  · rw [appElims_getElem?] at he he'
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.1 he
    obtain ⟨a', _, rfl⟩ := Option.map_eq_some_iff.1 he'
    exact Or.inr ⟨a, a', rfl, rfl⟩
  · rw [appElims_getElem?] at ha ha'
    obtain ⟨_, hx, he⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨_, hx', he'⟩ := Option.map_eq_some_iff.1 ha'
    cases he; cases he'
    exact hl j _ _ hx hx'

/-- Applying a neutral to an argument that is no literal extends its spine. -/
theorem DerivesS.apply_neutral {W : World} {Δ h es a r s}
    (hd : DerivesS W Δ (.apply (.neutral h es) a r) s) (ha : ∀ k, a ≠ .nat k) :
    r = .neutral h (es ++ [.app a]) := by
  cases hd with
  | succLit => exact absurd rfl (ha _)
  | neutralApp => rfl

/-- Applying a neutral with a nonempty spine extends its spine. -/
theorem DerivesS.apply_neutral_ne {W : World} {Δ h es a r s}
    (hd : DerivesS W Δ (.apply (.neutral h es) a r) s) (hes : es ≠ []) :
    r = .neutral h (es ++ [.app a]) := by
  cases hd with
  | succLit => exact absurd rfl hes
  | neutralApp => rfl

/-- **Two conversions of one character list** build one tree of named
constants; the results are neutral and linked without evidence. -/
theorem strList_link {W : World} {Δ arg} (hwf : ReductionWF W) :
    ∀ {chars : List Char} {b b' L L' s s'}, DerivesS W Δ (.strList b chars L) s →
    DerivesS W Δ (.strList b' chars L') s' → (∃ h es, L = .neutral h es) ∧ Prov W Δ arg L L' 0
  | [], b, b', L, L', s, s', h₁, h₂ => by
    cases h₁ with
    | strNil hch hni _ _ _ hchN hniN happ =>
      cases h₂ with
      | strNil hch' hni' _ _ _ hchN' hniN' happ' =>
        cases hch.unique hch'; cases hni.unique hni'
        obtain ⟨ccl, hccl, rfl⟩ := hchN; obtain ⟨ccl', hccl', rfl⟩ := hchN'
        obtain ⟨ncl, hncl, rfl⟩ := hniN; obtain ⟨ncl', hncl', rfl⟩ := hniN'
        rw [happ.apply_neutral (by simp)]; rw [happ'.apply_neutral (by simp)]
        refine ⟨⟨_, _, rfl⟩, ?_⟩
        exact Prov.tag_apps (xs := [_]) (xs' := [_]) hncl hncl' rfl
          (fun j a a' ha ha' => by
            cases j with
            | zero =>
              simp at ha ha'; subst ha ha'
              exact Prov.tag_apps (xs := []) (xs' := []) hccl hccl' rfl (by simp)
            | succ j => simp at ha)
  | c :: cs, b, b', L, L', s, s', h₁, h₂ => by
    cases h₁ with
    | strCons hL hch hco hcn hchN hcoN hcnN h1 h2 h3 h4 =>
      cases h₂ with
      | strCons hL' hch' hco' hcn' hchN' hcoN' hcnN' h1' h2' h3' h4' =>
        cases hch.unique hch'; cases hco.unique hco'; cases hcn.unique hcn'
        obtain ⟨⟨hl, hesl, rfl⟩, hLL⟩ := strList_link (arg := arg) hwf hL hL'
        obtain ⟨hl', hesl', rfl⟩ := (strList_link (arg := arg) hwf hL' hL').1
        obtain ⟨ccl, hccl, rfl⟩ := hchN; obtain ⟨ccl', hccl', rfl⟩ := hchN'
        obtain ⟨ocl, hocl, rfl⟩ := hcoN; obtain ⟨ocl', hocl', rfl⟩ := hcoN'
        obtain ⟨ncl, hncl, rfl⟩ := hcnN; obtain ⟨ncl', hncl', rfl⟩ := hcnN'
        have hnat : ∀ {k ncl r s}, W.Known W.known.char_of_nat k →
            DerivesS W Δ (.apply (.neutral (.const k [] ncl) []) (.nat c.toNat) r) s →
            r = .neutral (.const k [] ncl) [.app (.nat c.toNat)] := by
          intro k ncl r s hk h
          cases h with
          | succLit hs => exact absurd hs (hwf.charNotSucc _ hk)
          | neutralApp => rfl
        rw [h1.apply_neutral (by simp)] at h3; rw [h1'.apply_neutral (by simp)] at h3'
        rw [hnat hcn h2] at h3; rw [hnat hcn h2'] at h3'
        rw [h3.apply_neutral_ne (by simp)] at h4; rw [h3'.apply_neutral_ne (by simp)] at h4'
        rw [h4.apply_neutral_ne (by simp)]; rw [h4'.apply_neutral_ne (by simp)]
        refine ⟨⟨_, _, rfl⟩, ?_⟩
        exact Prov.tag_apps (xs := [_, _, _]) (xs' := [_, _, _]) hocl hocl' rfl
          (fun j a a' ha ha' => by
            match j with
            | 0 =>
              simp at ha ha'; subst ha ha'
              exact Prov.tag_apps (xs := []) (xs' := []) hccl hccl' rfl (by simp)
            | 1 =>
              simp at ha ha'; subst ha ha'
              exact Prov.tag_apps (xs := [_]) (xs' := [_]) hncl hncl' rfl (fun j a a' ha ha' => by
                cases j with
                | zero => simp at ha ha'; subst ha ha'; exact .refl (fun _ _ _ _ => by simp [CVal.Fresh])
                | succ j => simp at ha)
            | 2 => simp at ha ha'; subst ha ha'; exact hLL
            | _ + 3 => simp at ha)

/-- A neutral whose head constant is recorded with a class that does not
reduce. -/
def Inert (v : CVal) : Prop :=
  ∃ k us cl es, v = .neutral (.const k us cl) es ∧ (cl = .Constructor ∨ cl = .Opaque)

/-- An inert neutral does not reduce. -/
theorem Inert.whnf {W : World} {Δ v r s} (hv : Inert v) (h : DerivesS W Δ (.whnf v r) s) : r = v := by
  obtain ⟨k, us, cl, es, rfl, hcl⟩ := hv
  cases h with
  | whnfRefl => rfl
  | whnfStep hs =>
    cases hs <;> rcases hcl with h | h <;> cases h <;> simp_all

/-- The string constructor's recorded classes are inert. -/
theorem stringCtor_inert {W : World} (hwf : ReductionWF W) {k cl} (hk : W.Known W.known.string_of_list k)
    (hcl : W.ClassFits k cl) : cl = .Constructor ∨ cl = .Opaque := by
  rcases hcl with rfl | rfl
  · exact Or.inl (hwf.stringCtor k hk)
  · exact Or.inr rfl

/-- **Two conversions of one string literal** are the string constructor,
recorded with inert classes, applied to linked character lists. -/
theorem strCtor_link {W : World} {Δ arg} (hwf : ReductionWF W) {e c c' s s'}
    (h₁ : DerivesS W Δ (.strCtor (.str e) c) s) (h₂ : DerivesS W Δ (.strCtor (.str e) c') s') :
    ∃ ol cl cl' L L', c = .neutral (.const ol [] cl) [.app L] ∧
      c' = .neutral (.const ol [] cl') [.app L'] ∧ (cl = .Constructor ∨ cl = .Opaque) ∧
      (cl' = .Constructor ∨ cl' = .Opaque) ∧ Prov W Δ arg L L' 0 := by
  cases h₁ with
  | strCtor hn hL hol holN happ =>
    cases h₂ with
    | strCtor hn' hL' hol' holN' happ' =>
      rw [hn] at hn'; cases hn'
      cases hol.unique hol'
      obtain ⟨⟨_, _, rfl⟩, hLL⟩ := strList_link (arg := arg) hwf hL hL'
      obtain ⟨⟨_, _, rfl⟩, -⟩ := strList_link (arg := arg) hwf hL' hL'
      obtain ⟨cl, hcl, rfl⟩ := holN; obtain ⟨cl', hcl', rfl⟩ := holN'
      rw [happ.apply_neutral (by simp)]; rw [happ'.apply_neutral (by simp)]
      exact ⟨_, cl, cl', _, _, rfl, rfl, stringCtor_inert hwf hol hcl, stringCtor_inert hwf hol hcl', hLL⟩

/-- A projection of the string constructor applied to a character list takes
the list, or is stuck at the inert head. -/
theorem str_ctor_field {W : World} {Δ ol cl L n i F s} (hcl : cl = .Constructor ∨ cl = .Opaque)
    (hp : DerivesS W Δ (.project (.neutral (.const ol [] cl) [.app L]) n i F) s) : F = L ∨ Inert F := by
  rcases hp.project_inv with
    ⟨_, _, _, _, _, _, p, _, _, he, rfl, rfl, rfl, rfl, _, _, _, hix⟩ | ⟨_, _, _, _, he, rfl, rfl, rfl, rfl, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, he, _⟩
  · cases he
    have key : ∀ k : Nat, [CElim.app L][k]? = some (CElim.app F) → F = L := by
      intro k hk; cases k <;> simp at hk; exact hk.symm
    exact Or.inl (key _ hix)
  · cases he; exact Or.inr ⟨_, _, _, _, rfl, hcl⟩
  · cases he

/-- **Two projections of one string literal** take linked character lists,
unless a recorded class leaves one stuck at an inert head. -/
theorem str_field_link {W : World} {Δ arg} (hwf : ReductionWF W) {e n i F F' s s'}
    (h₁ : DerivesS W Δ (.project (.str e) n i F) s) (h₂ : DerivesS W Δ (.project (.str e) n i F') s') :
    Prov W Δ arg F F' 0 ∨ Inert F ∨ Inert F' := by
  cases h₁ with
  | strProj hc hw hp =>
    cases h₂ with
    | strProj hc' hw' hp' =>
      obtain ⟨ol, cl, cl', L, L', rfl, rfl, hcl, hcl', hLL⟩ := strCtor_link (arg := arg) hwf hc hc'
      rw [Inert.whnf ⟨_, _, _, _, rfl, hcl⟩ hw] at hp
      rw [Inert.whnf ⟨_, _, _, _, rfl, hcl'⟩ hw'] at hp'
      rcases str_ctor_field hcl hp with rfl | hi
      · rcases str_ctor_field hcl' hp' with rfl | hi'
        · exact Or.inl hLL
        · exact Or.inr (Or.inr hi')
      · exact Or.inr (Or.inl hi)

end Kernel.Proof.Nbe
