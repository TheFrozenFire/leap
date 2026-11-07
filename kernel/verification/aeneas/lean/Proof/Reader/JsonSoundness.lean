import Proof.Reader.JsonMutual
import Proof.Reader.JsonRoot

open Aeneas Aeneas.Std Result WP
namespace Kernel.Proof.Reader
open Spec
noncomputable section

/-- A successful generated document parser reads exactly one complete declarative JSON value. The caller supplies valid UTF-8 (`StrReads line decoded`), absence of LF bytes, and the Rust string-size bound; the statement applies to both supported pointer widths. -/
theorem json_parse_sound {doc after : json.Document} {line : Str} {decoded : String} {root : json.Value}
    (hutf8 : StrReads line decoded) (hnewline : 10#u8 ∉ line.val)
    (hcapacity : line.val.length ≤ Isize.max.toNat)
    (h : json.Document.parse doc line = ok (.Ok root,after)) :
    root.text = line ∧ root.doc = after ∧ ∃ j, JsonValueReads root j ∧ JsonText decoded.toList j := by
  apply json_root_assembly hutf8 hnewline ?_ h
  intro bytes hbytes hsize
  exact json_value_contract hutf8 hbytes hsize hcapacity (by simpa only [hbytes] using hnewline)

end
end Kernel.Proof.Reader
