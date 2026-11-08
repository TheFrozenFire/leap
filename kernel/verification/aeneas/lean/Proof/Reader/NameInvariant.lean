import Proof.Reader.RenderingRecords

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Reader
open Spec

/-- A name invariant preserved by frames and the generated name operations.
Reader lifecycle proofs apply uniformly to structural coherence and exact
rendering, including name generation inside inductive packages. -/
class NameInvariant (P : env.Environment → Prop) : Prop where
  coherent : ∀ {e}, P e → NamesCoherent e
  frame : ∀ {before after}, P before →
    arenaData after.name_keys = arenaData before.name_keys →
    arenaData after.names = arenaData before.names →
    (∀ key, after.name_intern.contents.lookup key = before.name_intern.contents.lookup key) →
    (∀ text, after.name_map.contents.lookup text = before.name_map.contents.lookup text) → P after
  strName : ∀ {before after pre id part text}, P before → StrReads part text →
    (h : env.Environment.str_name before pre part = ok (id, after)) → P after
  numName : ∀ {before after pre id number}, P before →
    (h : env.Environment.num_name before pre number = ok (id, after)) → P after
  initial : ∀ {threads input}, parse.Input.new threads = ok input → P input.env
  commitTerm : ∀ {before after : parse.Input} {record value}, P before.env →
    (∀ ix arg part, record = .Name ix arg part → NamePartReadable part) →
    parse.Input.commit_term before record = ok (.Ok value, after) → P after.env

instance : NameInvariant NamesCoherent where
  coherent h := h
  frame := NamesCoherent.congr
  strName := str_name_names_coherent
  numName := num_name_names_coherent
  initial := input_new_names_coherent
  commitTerm := commit_term_names_coherent

/-- The reader's structural interner and its exact display rendering. The
rendering property is retained even when escaped displays collide. -/
structure RenderedNames (e : env.Environment) : Prop where
  coherent : NamesCoherent e
  rendered : NamesRendered e

instance : NameInvariant RenderedNames where
  coherent h := h.coherent
  frame h hk hn hi hd := by
    refine ⟨h.coherent.congr hk hn hi hd, ?_⟩
    intro id text slot
    obtain ⟨nm, display, hr, hs, he⟩ := h.rendered id text (hn ▸ slot)
    exact ⟨nm, display, hr.mono (fun _ _ hg => hk ▸ hg), hs, he⟩
  strName h hs hi := ⟨str_name_names_coherent h.coherent hs hi,
    str_name_rendered h.coherent h.rendered hs hi⟩
  numName h hi := ⟨num_name_names_coherent h.coherent hi,
    num_name_rendered h.coherent h.rendered hi⟩
  initial hi := ⟨input_new_names_coherent hi, input_new_names_rendered hi⟩
  commitTerm h hp hc := ⟨commit_term_names_coherent h.coherent hp hc,
    commit_term_names_rendered h.coherent h.rendered hp hc⟩

end Kernel.Proof.Reader
