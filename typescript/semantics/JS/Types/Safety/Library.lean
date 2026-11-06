import JS.Types.Safety.Grow

/-!
# The library across steps

The library contracts hold in later worlds, and the library objects are unchanged by typed
steps, so `LibraryOK` survives them.
-/

namespace JS.Types

theorem CallOK.mono {W W' : StoreTy} {f : Value} {F : Ty} (h : CallOK W f F) (hw : W ≼ W') :
    CallOK W' f F := by
  intro tps recv ps rest res σ hF hσ hcl W'' s k thisV args hw' hs hl ht htv ha hav
  exact h tps recv ps rest res σ hF hσ hcl W'' s k thisV args (hw.trans hw') hs hl ht htv ha hav

theorem MethodAtKey.step {W W' : StoreTy} {s s' : State} {proto : Loc} {key : PropertyKey} {b : String}
    (h : MethodAtKey W s proto key b) (hp : Preserves W s s') (hw : W ≼ W')
    (hnew : ∀ l d, W'.objs l = some d → W.objs l = none → s.objs.size ≤ l)
    (hns : ∀ d, W.objs proto = some d → d.storage = false) : MethodAtKey W' s' proto key b := by
  obtain ⟨o, w, e, c, f, fo, ho, hown, hu, hf, hk, hfs⟩ := h
  have keep : ∀ {l o}, s.obj? l = some o → (∀ d, W.objs l = some d → d.storage = false) →
      s'.obj? l = some o := by
    intro l o hl hs
    rcases hp.objs l o hl with ⟨d, hd, hst⟩ | hl'
    · rw [hs d hd] at hst; cases hst
    · exact hl'
  refine ⟨o, w, e, c, f, fo, keep ho hns, hown, hu, keep hf hfs, hk, fun d hd => ?_⟩
  cases hw0 : W.objs f with
  | none => exact absurd (obj?_lt hf) (Nat.not_lt.mpr (hnew f d hd hw0))
  | some d₀ =>
    have := hw.1 f d₀ hw0
    rw [hd] at this
    exact Option.some.inj this ▸ hfs d₀ hw0

theorem LibraryOK.step {W W' : StoreTy} {s s' : State} {env : EnvLoc} {sm : Summary}
    {inits : List String} (h : LibraryOK W s) (hst : Step W s W' s' env sm inits) :
    LibraryOK W' s' := by
  obtain ⟨hgt, hgs, hgb, hbuiltin, harr, hstr, hobj, harrp, hstrp, hstorage, hprotos, hres,
    hvalues, hnext, haip, hip, hsvalues, hsnext, hsip⟩ := h
  have hp := hst.preserves
  have hi := hp.intrinsics
  have hg := hp.globalEnv
  have unchanged : ∀ l ∈ libraryObjects s, ∀ o, s.obj? l = some o → s'.obj? l = some o := by
    intro l hl o ho
    rcases hp.objs l o ho with ⟨d, hd, hs⟩ | ho'
    · rw [hstorage l hl d hd] at hs; cases hs
    · exact ho'
  have hlib : libraryObjects s' = libraryObjects s := by simp [libraryObjects, hi]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hg]; exact (hst.ext.2 _ _ hgt).1
  · rw [hg, (hst.ext.2 _ _ hgt).2]; exact hgs
  · intro x vt hx
    obtain ⟨b, hb, hv⟩ := hgb x vt hx
    obtain ⟨b', hb', _, hv'⟩ := hp.binding hb
    rw [hg]
    exact ⟨b', hb', hv' hv⟩
  · intro l name F hl
    cases hw : W.objs l with
    | none => exact absurd rfl ((hst.newObjs l _ hl hw).2 name F)
    | some d =>
      have hd := hst.ext.1 l d hw
      rw [hl] at hd
      cases hd
      exact hbuiltin l name F hw
  · intro t ro m F hm
    obtain ⟨b, hf, hc⟩ := harr t ro m F hm
    refine ⟨b, ?_, hc⟩
    rw [hi]
    exact MethodAtKey.step hf hp hst.ext (fun l d h h' => (hst.newObjs l d h h').1)
      (hstorage _ (by simp [libraryObjects]))
  · intro m F hm
    obtain ⟨b, hf, hc⟩ := hstr m F hm
    refine ⟨b, ?_, hc⟩
    rw [hi]
    exact MethodAtKey.step hf hp hst.ext (fun l d h h' => (hst.newObjs l d h h').1)
      (hstorage _ (by simp [libraryObjects]))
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
      obtain ⟨oi, hoi, _⟩ := haip
      obtain ⟨oj, hoj, _⟩ := hip
      obtain ⟨osi, hosi, _⟩ := hsip
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (obj?_lt ho) (Nat.not_lt.mpr hge)
      · exact absurd (obj?_lt hoa) (Nat.not_lt.mpr hge)
      · exact absurd (obj?_lt hos) (Nat.not_lt.mpr hge)
      · exact absurd (obj?_lt hoi) (Nat.not_lt.mpr hge)
      · exact absurd (obj?_lt hoj) (Nat.not_lt.mpr hge)
      · exact absurd (obj?_lt hosi) (Nat.not_lt.mpr hge)
    | some d₀ =>
      have hd' := hst.ext.1 l d₀ hw
      rw [hd] at hd'
      exact Option.some.inj hd' ▸ hstorage l hl d₀ hw
  · intro l hl
    rw [hi] at hl
    exact Nat.lt_of_lt_of_le (hprotos l hl) hp.objs_size
  · obtain ⟨o, ho, hn⟩ := hres
    exact ⟨o, by rw [hi]; exact unchanged _ (by simp [libraryObjects]) o ho, hn⟩
  · rw [hi]
    exact MethodAtKey.step hvalues hp hst.ext (fun l d h h' => (hst.newObjs l d h h').1)
      (hstorage _ (by simp [libraryObjects]))
  · rw [hi]
    exact MethodAtKey.step hnext hp hst.ext (fun l d h h' => (hst.newObjs l d h h').1)
      (hstorage _ (by simp [libraryObjects]))
  · obtain ⟨o, ho, hp', hn⟩ := haip
    exact ⟨o, by rw [hi]; exact unchanged _ (by simp [libraryObjects]) o ho, by rw [hi]; exact hp', hn⟩
  · obtain ⟨o, ho, hp', hn⟩ := hip
    exact ⟨o, by rw [hi]; exact unchanged _ (by simp [libraryObjects]) o ho, by rw [hi]; exact hp', hn⟩
  · rw [hi]
    exact MethodAtKey.step hsvalues hp hst.ext (fun l d h h' => (hst.newObjs l d h h').1)
      (hstorage _ (by simp [libraryObjects]))
  · rw [hi]
    exact MethodAtKey.step hsnext hp hst.ext (fun l d h h' => (hst.newObjs l d h h').1)
      (hstorage _ (by simp [libraryObjects]))
  · obtain ⟨o, ho, hp', hn⟩ := hsip
    exact ⟨o, by rw [hi]; exact unchanged _ (by simp [libraryObjects]) o ho, by rw [hi]; exact hp', hn⟩

end JS.Types
