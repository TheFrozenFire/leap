import JS.Types.Semantics

namespace JS.Types

theorem WorldExtends.refl (W : StoreTy) : W ≼ W :=
  ⟨fun _ _ h => h, fun _ bs h => ⟨bs, h, fun _ hb => hb⟩⟩

theorem WorldExtends.trans {W₁ W₂ W₃ : StoreTy} (h₁ : W₁ ≼ W₂) (h₂ : W₂ ≼ W₃) : W₁ ≼ W₃ := by
  refine ⟨fun l d h => h₂.1 l d (h₁.1 l d h), fun l bs h => ?_⟩
  obtain ⟨bs₂, h₂', hsub₂⟩ := h₁.2 l bs h
  obtain ⟨bs₃, h₃, hsub₃⟩ := h₂.2 l bs₂ h₂'
  exact ⟨bs₃, h₃, fun b hb => hsub₃ b (hsub₂ b hb)⟩

mutual

/-- Value typing is stable under store typing extension: allocation does not change the types
of existing values. -/
theorem ValueHasType.mono {W W' : StoreTy} (hw : W ≼ W') {v : Value} :
    (t : Ty) → ValueHasType W v t → ValueHasType W' v t
  | .never, h | .var _, h => by simp [ValueHasType] at h
  | .unknown, _ => by simp [ValueHasType]
  | .undefined, h | .null, h | .boolean, h | .number, h | .nat, h | .string, h => by
    simpa [ValueHasType] using h
  | .lit (.bool _), h | .lit (.num _), h | .lit (.str _), h => by simpa [ValueHasType] using h
  | .union ms, h => by
    simp only [ValueHasType] at h ⊢
    exact AnyHasType.mono hw ms h
  | .array .., h | .tuple .., h | .object _, h | .fn .., h => by
    simp only [ValueHasType] at h ⊢
    obtain ⟨l, d, hv, hd, hs⟩ := h
    exact ⟨l, d, hv, hw.1 l d hd, hs⟩

theorem AnyHasType.mono {W W' : StoreTy} (hw : W ≼ W') {v : Value} :
    (ts : List Ty) → AnyHasType W v ts → AnyHasType W' v ts
  | [], h => by simp [AnyHasType] at h
  | t :: ts, h => by
    simp only [AnyHasType] at h ⊢
    rcases h with h | h
    · exact Or.inl (ValueHasType.mono hw t h)
    · exact Or.inr (AnyHasType.mono hw ts h)

end

theorem ArgsHaveTypes.mono {W W' : StoreTy} (hw : W ≼ W') :
    (args : List Value) → (ps : List Ty) → (rest : Option Ty) →
    ArgsHaveTypes W args ps rest → ArgsHaveTypes W' args ps rest
  | [], ps, _, h => by
    simp only [ArgsHaveTypes] at h ⊢
    exact fun p hp => ValueHasType.mono hw p (h p hp)
  | v :: vs, p :: ps, rest, h => by
    simp only [ArgsHaveTypes] at h ⊢
    exact ⟨ValueHasType.mono hw p h.1, ArgsHaveTypes.mono hw vs ps rest h.2⟩
  | v :: vs, [], some r, h => by
    simp only [ArgsHaveTypes] at h ⊢
    exact ⟨ValueHasType.mono hw r h.1, ArgsHaveTypes.mono hw vs [] (some r) h.2⟩
  | _ :: vs, [], none, h => by
    simp only [ArgsHaveTypes] at h ⊢
    exact ArgsHaveTypes.mono hw vs [] none h

end JS.Types
