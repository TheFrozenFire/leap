import Proof.Reader.JsonContainerSpans

open Aeneas Aeneas.Std Result WP Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

/-- A value contract with the input byte slice fixed for mutual induction. -/
def JsonBareValueContract (text : Str) (bytes : Slice U8)
    (f : json.Document → Usize → Usize →
      Result ((core.result.Result U32 error_ast.Error) × json.Document × Usize)) : Prop :=
  ∀ before start depth id after stop,
    f before start depth = ok (.Ok id,after,stop) →
    JsonBudget before start.val → start.val ≤ bytes.val.length →
    JsonValueResult text bytes before start.val after stop.val id

/-- The mutually recursive generated value parser refines the complete JSON grammar. -/
theorem json_value_contract {text : Str} {line : String} {bytes : Slice U8}
    (htext : StrReads text line) (hbytes : bytes.val = text.val)
    (hsize : bytes.val.length < U32.max) (hcapacity : text.val.length ≤ Isize.max.toNat)
    (hnewline : 10#u8 ∉ bytes.val) : JsonValueContract text bytes json.Document.value := by
  change JsonBareValueContract text bytes (fun d c dep => json.Document.value d bytes c dep)
  apply json.Document.value.fixpoint_induct bytes
    (motive_1 := JsonBareValueContract text bytes)
    (motive_2 := JsonContainerContract text bytes 91#u8)
    (motive_3 := JsonLoopContract (JsonArrayLoopResult text bytes) bytes)
    (motive_4 := JsonContainerContract text bytes 123#u8)
    (motive_5 := JsonLoopContract (JsonObjectLoopResult text bytes) bytes)
  · unfold JsonBareValueContract; admissible_ok_imp
  · unfold JsonContainerContract; admissible_ok_imp
  · unfold JsonLoopContract; admissible_ok_imp
  · unfold JsonContainerContract; admissible_ok_imp
  · unfold JsonLoopContract; admissible_ok_imp
  · intro array object ha ho before cursor depth id after stop h hb hc
    dsimp only at h
    obtain ⟨pos,hw,h⟩ := bind_eq_ok h
    dsimp! only [uncurry] at h
    have hws := json_whitespace_span hw hc hnewline
    obtain ⟨hl,hr,ws,hspan,hwg⟩ := hws
    have hbpos : JsonBudget before pos.val := ⟨by have := hb.1; omega,hb.2⟩
    apply json_value_prepend hl hspan hwg
    simp only [core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,bind_ok] at h
    cases hx : bytes.val[pos.val]? with
    | none => simp only [hx] at h; obtain ⟨_,_,h⟩ := bind_eq_ok h; simp at h
    | some b =>
      simp only [hx] at h
      split at h
      all_goals try simp only [uncurry,Std.bind_assoc,bind_ok] at h
      · obtain ⟨⟨r,doc',out⟩,hp,h⟩ := bind_eq_ok h
        simp only at h
        cases Result.ok_injective h
        exact ho _ _ _ _ _ _ hp hbpos hx
      · obtain ⟨⟨r,doc',out⟩,hp,h⟩ := bind_eq_ok h
        simp only at h
        cases Result.ok_injective h
        exact ha _ _ _ _ _ _ hp hbpos hx
      · obtain ⟨⟨r,out⟩,hs,h⟩ := bind_eq_ok h
        cases r with
        | Err e => simp at h
        | Ok triple =>
          obtain ⟨a,z,escaped⟩ := triple
          dsimp! only [uncurry] at h
          simp only [uncurry,Std.bind_assoc,bind_ok] at h
          obtain ⟨⟨index,doc'⟩,hp,h⟩ := bind_eq_ok h
          dsimp! only [uncurry] at h
          cases Result.ok_injective h
          exact json_string_value_result htext hbytes hsize hcapacity hbpos hx hs hp
      · simp only [lift,bind_ok] at h
        obtain ⟨⟨r,doc',out⟩,hp,h⟩ := bind_eq_ok h
        dsimp! only [uncurry] at h
        cases Result.ok_injective h
        refine json_literal_value_result hsize hbpos hr ?_ (.inr ⟨true,rfl,rfl⟩) ?_ ?_ hp
        · decide
        · exact .bool true
        · intro b hb; simp at hb; rcases hb with rfl|rfl|rfl|rfl <;> decide
      · simp only [lift,bind_ok] at h
        obtain ⟨⟨r,doc',out⟩,hp,h⟩ := bind_eq_ok h
        dsimp! only [uncurry] at h
        cases Result.ok_injective h
        refine json_literal_value_result hsize hbpos hr ?_ (.inr ⟨false,rfl,rfl⟩) ?_ ?_ hp
        · decide
        · exact .bool false
        · intro b hb; simp at hb; rcases hb with rfl|rfl|rfl|rfl|rfl <;> decide
      · simp only [lift,bind_ok] at h
        obtain ⟨⟨r,doc',out⟩,hp,h⟩ := bind_eq_ok h
        dsimp! only [uncurry] at h
        cases Result.ok_injective h
        refine json_literal_value_result hsize hbpos hr ?_ (.inl ⟨rfl,rfl⟩) ?_ ?_ hp
        · decide
        · exact .null
        · intro b hb; simp at hb; rcases hb with rfl|rfl|rfl|rfl <;> decide
      ·
        obtain ⟨⟨r,out⟩,hs,h⟩ := bind_eq_ok h
        dsimp! only [uncurry] at h
        cases r with
        | Err e => simp at h
        | Ok pair =>
          obtain ⟨a,z⟩ := pair
          obtain ⟨⟨index,doc'⟩,hp,h⟩ := bind_eq_ok h
          dsimp! only [uncurry] at h
          cases Result.ok_injective h
          exact json_number_value_result hbytes hsize hbpos hr hs hp
      · split at h
        · split at h
          · simp only [bind_ok] at h
            obtain ⟨⟨r,out⟩,hs,h⟩ := bind_eq_ok h
            dsimp! only [uncurry] at h
            cases r with
            | Err e => simp at h
            | Ok pair =>
              obtain ⟨a,z⟩ := pair
              obtain ⟨⟨index,doc'⟩,hp,h⟩ := bind_eq_ok h
              dsimp! only [uncurry] at h
              cases Result.ok_injective h
              exact json_number_value_result hbytes hsize hbpos hr hs hp
          · simp only [Std.bind_assoc,bind_ok] at h
            obtain ⟨_,_,h⟩ := bind_eq_ok h
            simp at h
        · simp only [Std.bind_assoc,bind_ok] at h
          obtain ⟨_,_,h⟩ := bind_eq_ok h
          simp at h
  · intro loop ih before cursor depth id after stop h hb hquote
    dsimp only at h
    split at h
    · obtain ⟨_,_,h⟩ := bind_eq_ok h
      simp at h
    · obtain ⟨next,hi,h⟩ := bind_eq_ok h
      dsimp! only [uncurry] at h
      obtain ⟨pos,hw,h⟩ := bind_eq_ok h
      simp only [core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,
        json_option_eq,bind_ok,decide_eq_true_eq] at h
      have hadd := UScalar.add_equiv cursor 1#usize
      rw [hi] at hadd
      simp only [Result.match.ok] at hadd
      have hn : next.val = cursor.val+1 := by scalar_tac
      have hcursor := (List.getElem?_eq_some_iff.mp hquote).1
      obtain ⟨hwl,hwr,ws,hws,hwg⟩ := json_whitespace_span hw (by omega) hnewline
      have hbpos : JsonBudget before pos.val := ⟨by have := hb.1; omega,hb.2⟩
      split at h
      · rename_i hclosebyte
        obtain ⟨out,ha,h⟩ := bind_eq_ok h
        obtain ⟨⟨⟨first,len⟩,closed⟩,hclose,h⟩ := bind_eq_ok h
        dsimp! only [uncurry] at h
        obtain ⟨⟨index,doc'⟩,hpush,h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have ha' := UScalar.add_equiv pos 1#usize
        rw [ha] at ha'
        simp only [Result.match.ok] at ha'
        have hout : stop.val = pos.val+1 := by scalar_tac
        have hpos := (List.getElem?_eq_some_iff.mp hclosebyte).1
        apply json_array_result (ids := []) (js := []) hsize (by omega) (by omega) (by have := hb.1; omega)
          ⟨by have := hb.1; omega,hb.2⟩ (.refl before) (by omega)
          (by simp) (by simp) (List.Forall₂.nil) hclose hpush
        exact json_container_span (cs := []) hquote hn hwl (by omega) hws
          (by
            have he : jsonUtf8 [']'] = [93#u8] := rfl
            simp only [List.nil_append,he,hout]
            exact json_byte_interval hclosebyte)
          rfl (.array (by simpa using JsonElements.nil hwg))
      · obtain ⟨result,hs,h⟩ := bind_eq_ok h
        have ht := ih _ _ _ _ _ _ _ hs hbpos hwr
        rcases result with ⟨r,doc',out⟩ | ⟨pending,out⟩
        · cases r with
          | Err e => simp at h
          | Ok index => exact False.elim ht
        · dsimp! only [uncurry] at h
          obtain ⟨⟨⟨first,len⟩,closed⟩,hclose,h⟩ := bind_eq_ok h
          dsimp! only [uncurry] at h
          obtain ⟨⟨index,doc'⟩,hpush,h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          obtain ⟨hl,hr,hi,hbudget,he,hbal,ids,js,cs,hstack,hchildren,_,hcs,hg⟩ := ht
          apply json_array_result hsize (by omega) hr hi hbudget he hbal
            (by simp) hstack hchildren hclose hpush
          exact json_container_span hquote hn hwl (by omega) hws hcs rfl
            (.array (json_elements_prepend hwg hg))
  · intro value loop hv ih before start depth base token limit result h hb hc
    dsimp only at h
    obtain ⟨dep,hd,h⟩ := bind_eq_ok h
    dsimp! only [uncurry] at h
    obtain ⟨⟨r,parsed,mid⟩,hvalue,h⟩ := bind_eq_ok h
    dsimp! only [uncurry] at h
    cases r with
    | Err e =>
      simp only [bind_ok] at h
      cases Result.ok_injective h
      trivial
    | Ok id =>
      simp only [Std.bind_assoc] at h
      obtain ⟨stack,hpush,h⟩ := bind_eq_ok h
      obtain ⟨pos,hw,h⟩ := bind_eq_ok h
      simp only [core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,bind_ok] at h
      have hv' := hv _ _ _ _ _ _ hvalue hb hc
      obtain ⟨hbudget,_,_,_⟩ := json_pending_value hb hv' hpush
      have hws := json_whitespace_span hw hv'.2.1 hnewline
      cases hx : bytes.val[pos.val]? with
      | none =>
        simp only [hx,Std.bind_assoc,bind_ok] at h
        obtain ⟨_,_,h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        trivial
      | some b =>
        simp only [hx] at h
        split at h
        · simp only [Std.bind_assoc,bind_ok] at h
          obtain ⟨stop,ha,h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          have hadd := UScalar.add_equiv pos 1#usize
          rw [ha] at hadd
          simp only [Result.match.ok] at hadd
          exact json_array_loop_one hb hv' hpush hw hnewline hx (by scalar_tac)
        · simp only [Std.bind_assoc,bind_ok] at h
          obtain ⟨next,ha,h⟩ := bind_eq_ok h
          have hadd := UScalar.add_equiv pos 1#usize
          rw [ha] at hadd
          simp only [Result.match.ok] at hadd
          have hn : next.val = pos.val+1 := by scalar_tac
          have hnext : next.val ≤ bytes.val.length := by
            have := (List.getElem?_eq_some_iff.mp hx).1
            omega
          have hbnext : JsonBudget {parsed with stack := stack} next.val :=
            ⟨by have := hbudget.1; have := hws.1; omega,hbudget.2⟩
          have ht := ih _ _ _ _ _ _ _ h hbnext hnext
          rcases result with ⟨r,doc',out⟩ | ⟨doc',out⟩
          · cases r with
            | Err e => trivial
            | Ok i => exact ht
          · exact json_array_loop_more hb hv' hpush hw hnewline hx hn ht
        · simp only [Std.bind_assoc,bind_ok] at h
          obtain ⟨_,_,h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          trivial
  · intro loop ih before cursor depth id after stop h hb hquote
    dsimp only at h
    split at h
    · obtain ⟨_,_,h⟩ := bind_eq_ok h
      simp at h
    · obtain ⟨next,hi,h⟩ := bind_eq_ok h
      dsimp! only [uncurry] at h
      obtain ⟨pos,hw,h⟩ := bind_eq_ok h
      simp only [core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,
        json_option_eq,bind_ok,decide_eq_true_eq] at h
      have hadd := UScalar.add_equiv cursor 1#usize
      rw [hi] at hadd
      simp only [Result.match.ok] at hadd
      have hn : next.val = cursor.val+1 := by scalar_tac
      have hcursor := (List.getElem?_eq_some_iff.mp hquote).1
      obtain ⟨hwl,hwr,ws,hws,hwg⟩ := json_whitespace_span hw (by omega) hnewline
      have hbpos : JsonBudget before pos.val := ⟨by have := hb.1; omega,hb.2⟩
      split at h
      · rename_i hclosebyte
        simp only [Std.bind_assoc,bind_ok] at h
        obtain ⟨out,ha,h⟩ := bind_eq_ok h
        obtain ⟨r,hcheck,h⟩ := bind_eq_ok h
        cases r with
        | Err e => simp at h
        | Ok checked =>
          dsimp! only [uncurry] at h
          obtain ⟨⟨⟨first,len⟩,closed⟩,hclose,h⟩ := bind_eq_ok h
          dsimp! only [uncurry] at h
          obtain ⟨count,hcount,h⟩ := bind_eq_ok h
          obtain ⟨⟨index,doc'⟩,hpush,h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          have ha' := UScalar.add_equiv pos 1#usize
          rw [ha] at ha'
          simp only [Result.match.ok] at ha'
          have hout : stop.val = pos.val+1 := by scalar_tac
          have hpos := (List.getElem?_eq_some_iff.mp hclosebyte).1
          obtain ⟨q,hq,hdiv⟩ := UScalar.div_spec len (y := 2#u32) (by decide)
          rw [hcount] at hq
          cases Result.ok_injective hq
          apply json_object_result (ids := []) (fs := []) hsize (by omega) (by omega)
            (by have := hb.1; omega) ⟨by have := hb.1; omega,hb.2⟩
            (.refl before) (by omega) (by simp) (by simp) JsonFields.nil hclose
            (by scalar_tac) hpush
          exact json_container_span (cs := []) hquote hn hwl (by omega) hws
            (by
              have he : jsonUtf8 ['}'] = [125#u8] := rfl
              simp only [List.nil_append,he,hout]
              exact json_byte_interval hclosebyte)
            rfl (.object (by simpa using JsonMembers.nil hwg))
      · simp only [Std.bind_assoc] at h
        obtain ⟨result,hs,h⟩ := bind_eq_ok h
        have ht := ih _ _ _ _ _ _ _ hs hbpos hwr
        rcases result with ⟨r,doc',out⟩ | ⟨pending,out⟩
        · cases r with
          | Err e => simp at h
          | Ok index => exact False.elim ht
        · simp only [bind_ok] at h
          obtain ⟨r,hcheck,h⟩ := bind_eq_ok h
          cases r with
          | Err e => simp at h
          | Ok checked =>
            dsimp! only [uncurry] at h
            obtain ⟨⟨⟨first,len⟩,closed⟩,hclose,h⟩ := bind_eq_ok h
            dsimp! only [uncurry] at h
            obtain ⟨count,hcount,h⟩ := bind_eq_ok h
            obtain ⟨⟨index,doc'⟩,hpush,h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            obtain ⟨q,hq,hdiv⟩ := UScalar.div_spec len (y := 2#u32) (by decide)
            rw [hcount] at hq
            cases Result.ok_injective hq
            obtain ⟨hl,hr,hi,hbudget,he,hbal,ids,fs,cs,hstack,hfields,_,hcs,hg⟩ := ht
            apply json_object_result hsize (by omega) hr hi hbudget he hbal
              (by simp) hstack hfields hclose (by scalar_tac) hpush
            exact json_container_span hquote hn hwl (by omega) hws hcs rfl
              (.object (json_members_prepend hwg hg))
  · intro value loop hv ih before start depth base token limit result h hb hc
    dsimp only at h
    obtain ⟨pos,hwkey,h⟩ := bind_eq_ok h
    simp only [uncurry,core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,
      json_option_ne,bind_ok,decide_eq_true_eq] at h
    obtain ⟨hwl,hwr,ws,hws,hwg⟩ := json_whitespace_span hwkey hc hnewline
    have hbpos : JsonBudget before pos.val := ⟨by have := hb.1; omega,hb.2⟩
    split at h
    · simp only [Std.bind_assoc,bind_ok] at h
      obtain ⟨_,_,h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      trivial
    · rename_i hquote
      have hquote' : bytes.val[pos.val]? = some 34#u8 := by simpa using hquote
      simp only [uncurry,Std.bind_assoc] at h
      obtain ⟨⟨r,keyend⟩,hscan,h⟩ := bind_eq_ok h
      dsimp! only [uncurry] at h
      cases r with
      | Err e =>
        simp only [bind_ok] at h
        cases Result.ok_injective h
        trivial
      | Ok triple =>
        obtain ⟨a,z,escaped⟩ := triple
        simp only [uncurry,Std.bind_assoc] at h
        obtain ⟨⟨key,keys⟩,hkeypush,h⟩ := bind_eq_ok h
        dsimp! only [uncurry] at h
        obtain ⟨colon,hwcolon,h⟩ := bind_eq_ok h
        have hkpos := json_string_value_result htext hbytes hsize hcapacity hbpos hquote' hscan hkeypush
        have hk := json_value_prepend hwl hws hwg hkpos
        have hib : before.items.val.length < U32.max := by have := hbpos.1; omega
        obtain ⟨hitems,_,_,hindex⟩ := json_push_result hib hkeypush
        obtain ⟨k,hkeyread,_⟩ := json_string_result_shape (a := a) (z := z) (escaped := escaped) hk
          (item_eq (by simp [ItemAt,hitems,hindex]))
        obtain ⟨hcl,hcr,cws,hcws,hcwg⟩ := json_whitespace_span hwcolon hkpos.2.1 hnewline
        split at h
        · simp only [Std.bind_assoc,bind_ok] at h
          obtain ⟨_,_,h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          trivial
        · rename_i hcolon
          have hcolon' : bytes.val[colon.val]? = some 58#u8 := by simpa using hcolon
          simp only [uncurry,Std.bind_assoc] at h
          obtain ⟨next,hinc,h⟩ := bind_eq_ok h
          obtain ⟨dep,hdep,h⟩ := bind_eq_ok h
          obtain ⟨⟨r,parsed,mid⟩,hvalue,h⟩ := bind_eq_ok h
          dsimp! only [uncurry] at h
          cases r with
          | Err e =>
            simp only [bind_ok] at h
            cases Result.ok_injective h
            trivial
          | Ok id =>
            simp only [Std.bind_assoc] at h
            obtain ⟨stack1,hp1,h⟩ := bind_eq_ok h
            obtain ⟨stack2,hp2,h⟩ := bind_eq_ok h
            obtain ⟨sep,hwsep,h⟩ := bind_eq_ok h
            have hadd := UScalar.add_equiv colon 1#usize
            rw [hinc] at hadd
            simp only [Result.match.ok] at hadd
            have hnext : next.val = colon.val+1 := by scalar_tac
            have hnlen : next.val ≤ bytes.val.length := by
              have := (List.getElem?_eq_some_iff.mp hcolon').1
              omega
            have hbnext : JsonBudget keys next.val :=
              ⟨by have := hkpos.2.2.1.1; omega,hkpos.2.2.1.2⟩
            have hv' := hv _ _ _ _ _ _ hvalue hbnext hnlen
            have hf := json_field_result hb hk hkeyread hwcolon hnewline hcolon' hnext hv' hp1 hp2
            have hws' := json_whitespace_span hwsep hv'.2.1 hnewline
            cases hx : bytes.val[sep.val]? with
            | none =>
              simp only [hx,Std.bind_assoc,bind_ok] at h
              obtain ⟨_,_,h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              trivial
            | some b =>
              simp only [hx] at h
              split at h
              · simp only [Std.bind_assoc,bind_ok] at h
                obtain ⟨out,hinc,h⟩ := bind_eq_ok h
                cases Result.ok_injective h
                have hadd := UScalar.add_equiv sep 1#usize
                rw [hinc] at hadd
                simp only [Result.match.ok] at hadd
                exact json_object_loop_one hf hwsep hnewline hx (by scalar_tac)
              · simp only [Std.bind_assoc,bind_ok] at h
                obtain ⟨next',hinc,h⟩ := bind_eq_ok h
                have hadd := UScalar.add_equiv sep 1#usize
                rw [hinc] at hadd
                simp only [Result.match.ok] at hadd
                have hn : next'.val = sep.val+1 := by scalar_tac
                have hnlen : next'.val ≤ bytes.val.length := by
                  have := (List.getElem?_eq_some_iff.mp hx).1
                  omega
                have hbnext : JsonBudget {parsed with stack := stack2} next'.val :=
                  ⟨by have := hf.2.2.1.1; have := hws'.1; omega,hf.2.2.1.2⟩
                have ht := ih _ _ _ _ _ _ _ h hbnext hnlen
                rcases result with ⟨r,doc',out⟩ | ⟨doc',out⟩
                · cases r with
                  | Err e => trivial
                  | Ok i => exact ht
                · exact json_object_loop_more hf hwsep hnewline hx hn ht
              · simp only [Std.bind_assoc,bind_ok] at h
                obtain ⟨_,_,h⟩ := bind_eq_ok h
                cases Result.ok_injective h
                trivial

end
end Kernel.Proof.Reader
