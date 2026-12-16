import Layered.Stateful.Inductive
import Layered.Stateful.EvalPollSimInductive
import LeapRefinement.Host.Accessors
import LeapRefinement.Transfer.Twin.ParseViewsLoops

open Aeneas Aeneas.Std Result Kernel
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer Leap.Host.Accessors
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Layered.Stateful.EvalPollSim

namespace Layered.Stateful

/-- The actual reply consumed by the declaration-save run gives the same
saved token and environment in the reply model. -/
theorem save_decls_reply_of_twin {ev ev' : env.Environment} {saved : env.SavedDecls}
    {own : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : bodyAt (Twin.Body.Kernel.env.Environment.save_decls ev) q = .ok (saved, ev')) :
    ∃ reply, ArcReplyOK ev.decls reply ∧ saveDeclsReply ev reply = .ok (saved, ev') := by
  obtain ⟨_, run⟩ := of_bodyAt run
  rw [Twin.Body.Kernel.env.Environment.save_decls.eq_body] at run
  obtain ⟨reply, _, read, tail⟩ := body_bind_ok run
  obtain ⟨ticket, cursor⟩ := body_read_ok read
  refine ⟨reply, ?_, (body_lift_ok tail).1⟩
  obtain ⟨_, _, h⟩ := legal ⟨.arcGetMut .declMap, ev.decls, reply, ticket⟩
    (by rw [cursor]; exact List.mem_cons_self ..)
  cases h with
  | arcGetMut hSome hNone => exact ⟨hSome, hNone⟩

/-- Bridge from an enclosing twin `with_saved_decls` run (`generate_nested` auxiliary save) to the
single-reply model `withSavedDeclsGenAuxReply`, given the auxiliary callback replay and the flat-base
reads for the post-restore context refresh. -/
theorem with_saved_decls_gen_aux_of_twin {s s' : parse.Input}
    {cap cap' : inductive.generate_nested.closure_1}
    {r : core.result.Result (Bool × Bool × U32 × alloc.vec.Vec U32 × alloc.vec.Vec env.Decl)
      (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1
      s cap).eval
      (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1
      s cap).entry q = .ok ((r, s', cap'), rest))
    (haux : ∀ saved ev reply q₁ mid r₁ s₁ checks₁,
      ArcReplyOK s.env.decls reply →
      saveDeclsReply s.env reply = .ok (saved, ev) →
      AllReplies (LegalReply pureClosures own) q₁ →
      (Twin.Body.Kernel.inductive.generate_auxiliary
        { s with env := ev, transaction_failed := true } cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
        (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).eval
        (Twin.Body.Kernel.inductive.generate_auxiliary
        { s with env := ev, transaction_failed := true } cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
        (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2)).entry q₁ =
        .ok ((r₁, s₁, checks₁), mid) →
      r₁ = r →
      inductive.generate_auxiliary
        { s with env := ev, transaction_failed := true } cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1
        (alloc.vec.Vec.deref cap.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2) =
        .ok (r₁, s₁, checks₁) ∧
      (∀ val, r₁ = .Ok val →
        ∀ restored, env.Environment.restore_decls s₁.env saved = .ok restored →
          (∀ m, env.Environment.impl.name_map restored = .ok m → ∀ fm, m.flat = some fm →
            FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
          (∀ len, storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
            U32.Insts.Leap_kernelStorageStableHash s₁.views.«local» = .ok len → len ≠ 0#usize →
            ∀ fm, s₁.views.«local».flat = some fm →
              FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
          (∀ m, env.Environment.impl.decls restored = .ok m → ∀ fm, m.flat = some fm →
            FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
          (∀ current, s₁.views.current = some current →
            FlatBaseOK GetKind.VecU64.kind.record s₁.views.closures))) :
    ∃ reply, ArcReplyOK s.env.decls reply ∧ withSavedDeclsGenAuxReply reply s cap = .ok (r, s', cap') := by
  rw [Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1.eq_body] at run
  dsimp only at run
  obtain ⟨⟨saved, ev⟩, q₁, saveRun, run⟩ := body_bind_ok run
  obtain ⟨reply, hreply, hsave⟩ := save_decls_reply_of_twin legal (bodyAt_of saveRun)
  obtain ⟨_, preSave⟩ := body_prefix _ _ saveRun
  have legal₁ := allReplies_suffix (preSave ▸ legal)
  obtain ⟨⟨r₁, self₁, c₁⟩, q₂, guardRun, run⟩ := body_bind_ok run
  obtain ⟨_, preGuard⟩ := body_prefix _ _ guardRun
  have legal₂ := allReplies_suffix (preGuard ▸ legal₁)
  rw [Twin.Body.Kernel.parse.Input.guarded0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1.eq_body] at guardRun
  dsimp only [core.mem.replace] at guardRun
  obtain ⟨⟨r₂, c₂, inner₁⟩, _, callRun, guardTail⟩ := body_bind_ok guardRun
  obtain ⟨guardRet, _⟩ := body_lift_ok guardTail
  cases Result.ok_injective guardRet
  rw [Twin.Body.Kernel.inductive.generate_nested.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6InputResultTupleBoolBoolU32VecU32VecDeclErrorDiagnostic.call_once.eq_body] at callRun
  obtain ⟨checks, nst, inds, ctors, auxrecnames, recmap⟩ := cap
  dsimp only at callRun
  obtain ⟨⟨r₃, mid, checks₁⟩, qAux, auxRun, callTail⟩ := body_bind_ok callRun
  obtain ⟨callRet, _⟩ := body_lift_ok callTail
  cases Result.ok_injective callRet
  dsimp only at run
  cases r₁ with
  | Ok val =>
    obtain ⟨restored, hrestore, run⟩ := body_bind_lift_ok run
    obtain ⟨out, _, refreshRun, run⟩ := body_bind_ok run
    obtain ⟨retEq, _⟩ := body_lift_ok run
    cases Result.ok_injective retEq
    obtain ⟨hgen, hreads⟩ := haux saved ev reply q₁ qAux (.Ok val) inner₁ checks₁ hreply hsave legal₁ auxRun rfl
    obtain ⟨hN, hL, hD, hC⟩ := hreads val rfl restored hrestore
    have hrefresh := parse.views.Input.refresh_context_src
      (self := { inner₁ with transaction_failed := s.transaction_failed, env := restored })
      hN hL hD hC legal₂ refreshRun
    refine ⟨reply, hreply, ?_⟩
    simp only [withSavedDeclsGenAuxReply, hsave, hgen, hrestore, hrefresh, bind_ok, Aeneas.Std.uncurry_apply_pair]
  | Err err =>
    obtain ⟨errEq, _⟩ := body_lift_ok run
    obtain ⟨discarded, hdiscard, retEq⟩ := Leap.Refinement.Fixpoint.bind_eq_ok errEq
    cases Result.ok_injective retEq
    obtain ⟨hgen, _⟩ := haux saved ev reply q₁ qAux (.Err err) inner₁ checks₁ hreply hsave legal₁ auxRun rfl
    refine ⟨reply, hreply, ?_⟩
    simp only [withSavedDeclsGenAuxReply, hsave, hgen, hdiscard, bind_ok, Aeneas.Std.uncurry_apply_pair]

private theorem save_decls_reply_backing {ev ev' : env.Environment} {reply : DeclMapReply}
    {saved : env.SavedDecls} (hreply : ArcReplyOK ev.decls reply)
    (hsave : saveDeclsReply ev reply = .ok (saved, ev')) :
    ev'.names = ev.names ∧ ev'.name_keys = ev.name_keys ∧ ev'.name_intern = ev.name_intern ∧
      ev'.name_map = ev.name_map ∧
      (alloc.sync.Arc.deref ev'.decls).flat = (alloc.sync.Arc.deref ev.decls).flat ∧
      (saved.map = none ∨ saved.map = some ev.decls) := by
  obtain ⟨o, back⟩ := reply
  cases o with
  | none =>
    have hb : back none = ev.decls := hreply.2 rfl
    unfold saveDeclsReply at hsave
    obtain ⟨⟨label, ledger⟩, _, hsave⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsave
    simp only [hb, lift, alloc.sync.Arc.clone, bind_ok] at hsave
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsave)
    exact ⟨rfl, rfl, rfl, rfl, rfl, .inr rfl⟩
  | some decls =>
    obtain ⟨heq, hb⟩ := hreply.1 decls rfl
    change ∀ y, back (some y) = y at hb
    subst decls
    unfold saveDeclsReply at hsave
    obtain ⟨begun, hbegin, hsave⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsave
    simp only [hb, lift, bind_ok] at hsave
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsave)
    exact ⟨rfl, rfl, rfl, rfl, Leap.Image.map_begin_flat hbegin, .inl rfl⟩

private theorem restore_decls_backing {ev restored : env.Environment} {saved : env.SavedDecls}
    {origDecls : alloc.sync.Arc (storage.Map U32 (alloc.sync.Arc env.Decl))}
    (hsaved : saved.map = none ∨ saved.map = some origDecls)
    (hrestore : env.Environment.restore_decls ev saved = .ok restored) :
    restored.name_map = ev.name_map ∧
      ((alloc.sync.Arc.deref restored.decls).flat = (alloc.sync.Arc.deref ev.decls).flat ∨
        restored.decls = origDecls) := by
  unfold env.Environment.restore_decls at hrestore
  cases hmap : saved.map with
  | none =>
    rw [hmap] at hrestore
    simp only [lift, alloc.sync.Arc.make_mut, bind_ok] at hrestore
    obtain ⟨_, _, hrestore⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrestore
    obtain ⟨rolled, hroll, hrestore⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrestore
    cases Result.ok_injective hrestore
    exact ⟨rfl, .inl (Leap.Image.map_rollback_flat hroll)⟩
  | some map =>
    rw [hmap] at hrestore hsaved
    obtain ⟨_, _, hrestore⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrestore
    cases Result.ok_injective hrestore
    rcases hsaved with h | h
    · cases h
    · exact ⟨rfl, .inr (Option.some.inj h)⟩

/-- Callback-free composite bridge from an accepted twin `with_saved_decls` run (`generate_nested` auxiliary save)
to the single-reply model `withSavedDeclsGenAuxReply`, discharging the auxiliary replay internally via
`inductive_generate_auxiliary_accepted`. -/
theorem with_saved_decls_gen_aux_accepted_of_twin {s s' : parse.Input}
    {cap cap' : inductive.generate_nested.closure_1}
    {val : Bool × Bool × U32 × alloc.vec.Vec U32 × alloc.vec.Vec env.Decl}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (terms : TermsFlatWF s.t) (levelMap : Layered.Nbe.LevelMapFlatOK s.t.u)
    (names : ArenaWF s.env.names)
    (nameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord s.env.name_keys.base)
    (nameIntern : ∀ fm, s.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (decls : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK s.env)
    (localMap : ∀ len, storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.«local» = .ok len → len ≠ 0#usize →
      ∀ fm, s.views.«local».flat = some fm →
        FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK Leap.Host.Accessors.GetKind.VecU64.kind.record s.views.closures)
    (storeLevels : ArenaWF cap.1.u.levels) (storeMap : Layered.Nbe.LevelMapFlatOK cap.1.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1
      s cap).eval
      (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1
      s cap).entry q = .ok ((.Ok val, s', cap'), rest)) :
    ∃ reply, ArcReplyOK s.env.decls reply ∧ withSavedDeclsGenAuxReply reply s cap = .ok (.Ok val, s', cap') := by
  refine with_saved_decls_gen_aux_of_twin legal run fun saved ev reply q₁ mid r₁ s₁ checks₁ hreply hsave legal₁ auxRun hr₁ => ?_
  subst hr₁
  obtain ⟨hnames, hkeys, hintern, hnm, hdecls, hsaved⟩ := save_decls_reply_backing hreply hsave
  obtain ⟨hgen, hviews1, hnm1, hdecls1⟩ := inductive_generate_auxiliary_accepted
    (input := { s with env := ev, transaction_failed := true })
    terms levelMap (by rw [hnames]; exact names) (by rw [hkeys]; exact nameKeys)
    (fun fm hfm => nameIntern fm (by rw [← hintern]; exact hfm))
    (fun fm hfm => decls fm (by rw [← hdecls]; exact hfm))
    (fun fm hfm => nameMap fm (by rw [← hnm]; exact hfm))
    localMap closures storeLevels storeMap legal₁ auxRun
  dsimp only at hviews1 hnm1 hdecls1
  change (alloc.sync.Arc.deref s₁.env.name_map).flat = (alloc.sync.Arc.deref ev.name_map).flat at hnm1
  refine ⟨hgen, fun _ _ restored hrestore => ?_⟩
  obtain ⟨hnmR, hdeclsR⟩ := restore_decls_backing hsaved hrestore
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm fm hfm
    have hmEq : m = alloc.sync.Arc.deref restored.name_map := (Result.ok_injective hm).symm
    rw [hmEq, hnmR] at hfm
    exact nameMap fm (by rw [← hnm, ← hnm1]; exact hfm)
  · intro len hlen hne fm hfm
    rw [hviews1] at hlen hfm
    exact localMap len hlen hne fm hfm
  · intro m hm fm hfm
    have hmEq : m = alloc.sync.Arc.deref restored.decls := (Result.ok_injective hm).symm
    rw [hmEq] at hfm
    rcases hdeclsR with hflat | horig
    · exact decls fm (by rw [← hdecls, ← hdecls1, ← hflat]; exact hfm)
    · rw [horig] at hfm
      exact decls fm hfm
  · intro current hcur
    rw [hviews1] at hcur ⊢
    exact closures current hcur

end Layered.Stateful
