import Proof.Spec.BlockRuleBody

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify
open Kernel.Proof.Inductive (Local Checking Opens FullTelescope FamilyApp IndependentPositive ReachesFamily
  renameLocals GeneratedPackage Constructor ConstructorView Former arguments recursiveLocals)

/-! ## Openings of recursive fields -/

/-- The levels after placing `xs` from `d` on top of `pairs`, innermost first. -/
def pushLocals : List Local → Nat → List (Nat × Nat) → List (Nat × Nat)
  | [], _, pairs => pairs
  | x :: xs, d, pairs => pushLocals xs (d + 1) ((x.id, d) :: pairs)

variable {J : Checking} {names : List Name} {nindices : Name → Nat} {levels : List Level}
  {params : List ConLeche.Expr} {avoid : List Nat} {acval : Name → (Name → Nat) → Term} {E : Env}
  {φ : Name → Nat} {holeLevel : Name → Nat}

/-- A hole reading is an independent positivity derivation. -/
theorem HoleRead.independent {pairs : List (Nat × Nat)} {d : Nat} {Γ : List Local} {e : ConLeche.Expr}
    {rec : Bool} {T : Term}
    (h : HoleRead J names nindices levels params avoid acval E φ holeLevel pairs d Γ e rec T) :
    IndependentPositive J names nindices levels params avoid Γ e rec := by
  induction h with
  | absent hw hocc hav _ => exact .absent hw hocc hav
  | function hw hocc hav hx hfresh _ _ ih => exact .function hw hocc hav hx hfresh ih
  | family hw hfam hav _ => exact .family hw hfam hav

/-- **A recursive hole reading opens its field type to a family application**: its Π domains read the opened locals' types at their pushed levels, and its body is the family's hole applied to the readings of the family's indices. -/
theorem HoleRead.recursive {pairs : List (Nat × Nat)} {d : Nat} {Γ : List Local} {e : ConLeche.Expr}
    {rec : Bool} {T : Term}
    (h : HoleRead J names nindices levels params avoid acval E φ holeLevel pairs d Γ e rec T) (hrec : rec = true) :
    ∃ (xs : List Local) (w : ConLeche.Expr) (n : Name) (is : List ConLeche.Expr) (As ts : List Term),
      Opening J Γ e xs w ∧ FamilyApp names nindices levels params w n is ∧
      ReachesFamily J names nindices levels params Γ e n ∧ As.length = xs.length ∧
      (∀ i x A, xs[i]? = some x → As[i]? = some A →
        denote acval E φ (d + i) (renameLocals (levelOf (pushLocals (xs.take i) d pairs)) x.type) = some A) ∧
      List.Forall₂ (fun i t => denote acval E φ (d + xs.length)
        (renameLocals (levelOf (pushLocals xs d pairs)) i) = some t) is ts ∧
      T = mkPisAV As (Term.mkAppN (.bvar (d + xs.length - 1 - holeLevel n)) ts) := by
  induction h with
  | absent => exact nomatch hrec
  | @function pairs d Γ e a b x recursive A B hw _ _ hx hfresh hA _ ih =>
    obtain ⟨xs, w, n, is, As, ts, hop, hfam, hreach, hlen, hAs, hts, rfl⟩ := ih hrec
    refine ⟨x :: xs, w, n, is, A :: As, ts, .bind hw (Or.inl hx) hfresh hop, hfam,
      .function hw hx hfresh hreach, by simp [hlen], fun i y A' hy hA' => ?_, ?_, ?_⟩
    · cases i with
      | zero => cases hy; cases hA'; simpa [pushLocals, hx] using hA
      | succ i => simpa [pushLocals, Nat.add_assoc, Nat.add_comm 1] using hAs i y A' hy hA'
    · simpa [pushLocals, Nat.add_assoc, Nat.add_comm 1] using hts
    · simp only [mkPisAV, List.length_cons, show d + 1 + xs.length = d + (xs.length + 1) by omega]
  | @family pairs d Γ e w n is ts hw hfam _ hts =>
    exact ⟨[], w, n, is, [], ts, .done hw, hfam, .family hw hfam, rfl, fun _ _ _ h _ => by simp at h,
      by simpa [pushLocals] using hts, rfl⟩

/-- A full telescope is an opening. -/
theorem Opens.opening : ∀ {Γ : List Local} {e : ConLeche.Expr} {xs : List Local} {tail rest : ConLeche.Expr},
    Opens J Γ e xs tail → J.whnf (Γ ++ xs) tail rest → Opening J Γ e xs rest
  | _, _, _, _, _, .nil, hw => .done (by simpa using hw)
  | Γ, _, x :: xs, _, _, .cons hw hdef hfresh rest, hw' =>
    .bind hw (Or.inr hdef) hfresh (Opens.opening rest (by simpa using hw'))

theorem FullTelescope.opening {Γ : List Local} {e : ConLeche.Expr} {xs : List Local} {rest : ConLeche.Expr}
    (h : FullTelescope J Γ e xs rest) : Opening J Γ e xs rest := by
  obtain ⟨tail, hop, hw, -⟩ := h
  exact Opens.opening hop hw

/-! ## Field shapes of a package reading -/

universe v

/-- The index readings of a member have its former's index count. -/
theorem BlockReadsPackage.indices_length {b : GeneratedPackage} {acval : Name → (Name → Nat) → Term} {env : Env}
    {r : BlockReading} (reading : BlockReadsPackage b acval env r) {t : Nat} (ht : t < (Pkg.names b).length)
    {i : Former} (hi : b.block.formers[t]? = some i) (ψ : Name → Nat) :
    (r.indices t ψ).length = b.block.indexCount i.signature.name := by
  have hnamesNodup : (b.block.formers.map (·.signature.name)).Nodup :=
    (List.nodup_append.mp b.generation.checked.shape.2.1).1
  obtain ⟨i', tail, idx, u, hi', -, -, hlen, -, hread⟩ := reading.indexReadings t ht
  rw [hi] at hi'
  cases hi'
  rw [hread ψ, readTele_length, hlen, indexCount_of_getElem? hnamesNodup hi]

/-- **A hole reading has its field's positive shape**: with the classification `kinds`, a recursive field's hole reading has the positive hole shape and any other field's reads no hole, neither reading an earlier recursive field. -/
theorem BlockReadsPackage.fieldShape {b : GeneratedPackage} {acval : Name → (Name → Nat) → Term} {env : Env}
    {r : BlockReading} (reading : BlockReadsPackage b acval env r) (hcl : ∀ n ψ, Term.Closed (acval n ψ))
    {c j : Nat} {ctor : Constructor} {view : ConstructorView} (h : (Pkg.ctorsOf b c)[j]? = some (ctor, view))
    {kinds : List Bool} {ψ : Name → Nat} {i : Nat} {field : Local} {T : Term}
    (hread : HoleRead (Pkg.withFormers b) (Pkg.names b) b.block.indexCount b.block.levels
      (arguments (Pkg.params b)) (recursiveLocals (view.fields.take i) kinds) acval env ψ (Pkg.holeLevel b)
      (Pkg.holeLayout b view) ((Pkg.params b).length + (Pkg.names b).length + i)
      (Pkg.params b ++ view.fields.take i) field.type (kinds.getD i false) T) :
    FieldShape r.names.length (r.memberHoles ψ) kinds i T := by
  obtain ⟨-, -, hmem⟩ := Pkg.ctorsOf_facts h
  obtain ⟨-, -, ⟨tail, hop, tail', hop', -, -⟩, -, -, -⟩ := forall₂_zip_mem b.generation.checked.constructors hmem
  have nd : ((Pkg.params b ++ view.fields).map Local.id).Nodup :=
    (Opens.support hop' (by simpa using (Opens.support hop (by simp)).1)).1
  obtain ⟨hlook, havoid⟩ := holeLayout_facts (k := (Pkg.names b).length) (i := i) (kinds := kinds) nd
  rw [reading.memberNames]
  have hshape := hread.shape hcl (S := fun lv =>
      ((Pkg.params b).length ≤ lv ∧ lv < (Pkg.params b).length + (Pkg.names b).length) ∨
      (∃ i', i' < i ∧ lv = (Pkg.params b).length + (Pkg.names b).length + i' ∧ kinds.getD i' false = true))
    hlook havoid (fun lv hlv => by rcases hlv with ⟨-, h⟩ | ⟨i', hi', rfl, -⟩ <;> omega)
    (P := unreadAt (Pkg.names b).length kinds i) (fun p hp => by
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
      · exact ⟨by omega, Or.inr ⟨i - 1 - p, by omega, by omega, h2⟩⟩)
    (Q := shiftQs i (r.memberHoles ψ)) (fun n hn => by
      have ht : (Pkg.names b).idxOf n < (Pkg.names b).length := List.idxOf_lt_length_of_mem hn
      refine ⟨by simp only [Pkg.holeLevel]; omega, ?_⟩
      rw [show (Pkg.params b).length + (Pkg.names b).length + i - 1 - Pkg.holeLevel b n
          = i + ((Pkg.names b).length - 1 - (Pkg.names b).idxOf n) by simp only [Pkg.holeLevel]; omega,
        shiftQs_add]
      refine ⟨(Pkg.names b).idxOf n, by rw [reading.memberNames]; exact ht, by rw [reading.memberNames], ?_⟩
      have ht' : (Pkg.names b).idxOf n < b.block.formers.length := by
        simpa [Pkg.names, Kernel.Proof.Inductive.Block.names] using ht
      have h1 : (Pkg.names b)[(Pkg.names b).idxOf n]? = some n :=
        by rw [List.getElem?_eq_getElem ht, List.getElem_idxOf]
      generalize (Pkg.names b).idxOf n = t at ht ht' h1 ⊢
      obtain ⟨f, hf⟩ : ∃ f, b.block.formers[t]? = some f := ⟨_, List.getElem?_eq_getElem ht'⟩
      have hfn : f.signature.name = n := by
        rw [show Pkg.names b = b.block.formers.map (·.signature.name) from rfl, List.getElem?_map, hf] at h1
        exact Option.some.inj h1
      rw [reading.indices_length ht hf ψ, hfn])
  unfold FieldShape
  cases hk : kinds.getD i false
  · exact hshape.2 hk
  · exact hshape.1 hk

end Kernel.Proof.ModelConstruction
