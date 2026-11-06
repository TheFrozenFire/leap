import JS.Types.Safety.Grow

/-!
# The library across steps

The library contracts hold in later worlds, and the library objects are unchanged by typed
steps, so `LibraryOK` survives them.
-/

namespace JS.Types

theorem CallOK.mono {W W' : StoreTy} {f : Value} {F : Ty} (h : CallOK W f F) (hw : W ≼ W') :
    CallOK W' f F := by
  intro tps recv ps rest res σ hF hσ W'' s k thisV args hw' hs ht ha
  exact h tps recv ps rest res σ hF hσ W'' s k thisV args (hw.trans hw') hs ht ha

theorem MethodAt.step {W : StoreTy} {s s' : State} {proto : Loc} {name : String} {f : Loc}
    (h : MethodAt s proto name f) (hp : Preserves W s s')
    (hns : ∀ d, W.objs proto = some d → d.storage = false) : MethodAt s' proto name f := by
  obtain ⟨o, w, e, c, ho, hown, hu⟩ := h
  rcases hp.objs proto o ho with ⟨d, hd, hst⟩ | ho'
  · rw [hns d hd] at hst; cases hst
  · exact ⟨o, w, e, c, ho', hown, hu⟩

theorem LibraryOK.step {W W' : StoreTy} {s s' : State} {env : EnvLoc} {sm : Summary}
    {inits : List String} (h : LibraryOK W s) (hs : StoreOK W s)
    (hst : Step W s W' s' env sm inits) : LibraryOK W' s' := by
  obtain ⟨hgt, hgs, hgb, hbuiltin, harr, hstr, hobj, harrp, hstrp, hstorage, hprotos⟩ := h
  have hp := hst.preserves
  have hi := hp.intrinsics
  have hg := hp.globalEnv
  have unchanged : ∀ l ∈ libraryObjects s, ∀ o, s.obj? l = some o → s'.obj? l = some o := by
    intro l hl o ho
    rcases hp.objs l o ho with ⟨d, hd, hs⟩ | ho'
    · rw [hstorage l hl d hd] at hs; cases hs
    · exact ho'
  have hlib : libraryObjects s' = libraryObjects s := by simp [libraryObjects, hi]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hg]; exact (hst.ext.2 _ _ hgt).1
  · rw [hg, (hst.ext.2 _ _ hgt).2]; exact hgs
  · intro x vt hx
    obtain ⟨b, hb, hv⟩ := hgb x vt hx
    obtain ⟨b', hb', _, hv'⟩ := hp.binding hb
    rw [hg]
    exact ⟨b', hb', hv' hv⟩
  · intro l F o name hl ho hk
    cases hw : W.objs l with
    | none =>
      obtain ⟨_, o', ho', hk'⟩ := hst.newObjs l _ hl hw
      rw [ho] at ho'
      cases ho'
      exact absurd hk (hk' name)
    | some d =>
      have hd := hst.ext.1 l d hw
      rw [hl] at hd
      cases hd
      obtain ⟨o₀, ho₀, _⟩ := hs.objs l _ hw
      rcases hp.objs l o₀ ho₀ with ⟨d', hd', hs'⟩ | ho₀'
      · rw [hw] at hd'; cases hd'; cases hs'
      · rw [ho] at ho₀'
        cases ho₀'
        exact (hbuiltin l F o name hw ho₀ hk).mono hst.ext
  · intro t ro m F hm
    obtain ⟨f, hf, hc⟩ := harr t ro m F hm
    refine ⟨f, ?_, hc.mono hst.ext⟩
    rw [hi]
    exact hf.step hp (hstorage _ (by simp [libraryObjects]))
  · intro m F hm
    obtain ⟨f, hf, hc⟩ := hstr m F hm
    refine ⟨f, ?_, hc.mono hst.ext⟩
    rw [hi]
    exact hf.step hp (hstorage _ (by simp [libraryObjects]))
  · obtain ⟨o, ho, hp', hn⟩ := hobj
    exact ⟨o, by rw [hi]; exact unchanged _ (by simp [libraryObjects]) o ho, hp', hn⟩
  · obtain ⟨o, ho, hp', hn⟩ := harrp
    exact ⟨o, by rw [hi]; exact unchanged _ (by simp [libraryObjects]) o ho, by rw [hi]; exact hp', hn⟩
  · obtain ⟨o, ho, hp', hn⟩ := hstrp
    exact ⟨o, by rw [hi]; exact unchanged _ (by simp [libraryObjects]) o ho, by rw [hi]; exact hp', hn⟩
  · intro l hl d hd
    rw [hlib] at hl
    cases hw : W.objs l with
    | none =>
      obtain ⟨hge, _⟩ := hst.newObjs l d hd hw
      exfalso
      simp only [libraryObjects, List.mem_cons, List.not_mem_nil, or_false] at hl
      obtain ⟨o, ho, _⟩ := hobj
      obtain ⟨oa, hoa, _⟩ := harrp
      obtain ⟨os, hos, _⟩ := hstrp
      rcases hl with rfl | rfl | rfl
      · exact absurd (obj?_lt ho) (Nat.not_lt.mpr hge)
      · exact absurd (obj?_lt hoa) (Nat.not_lt.mpr hge)
      · exact absurd (obj?_lt hos) (Nat.not_lt.mpr hge)
    | some d₀ =>
      have hd' := hst.ext.1 l d₀ hw
      rw [hd] at hd'
      exact Option.some.inj hd' ▸ hstorage l hl d₀ hw
  · intro l hl
    rw [hi] at hl
    exact Nat.lt_of_lt_of_le (hprotos l hl) hp.objs_size

end JS.Types
