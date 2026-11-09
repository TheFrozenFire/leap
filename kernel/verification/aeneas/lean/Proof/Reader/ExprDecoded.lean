import Proof.Reader.ExpressionArraySource
import Proof.Reader.RecordResolution

open Aeneas Aeneas.Std Result WP Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section

/-- A decoded index field retains its mathematical source number. -/
def IndexFieldReads (source : RecordJson) (key : String) (index : ingest.Index) : Prop :=
  ∃ number, source.num key = some number ∧ IndexValue index number

/-- Every decoded expression retains its original constructor fields, including erased names and metadata. -/
inductive ExprRecordDecoded : String → RecordJson → ingest.ExprRecord → Prop
  | bvar {part index} : part.nat = some index.val → ExprRecordDecoded "bvar" part (.BVar index)
  | sort {part arg} : JsonIndexReads arg part → ExprRecordDecoded "sort" part (.Sort arg)
  | const {part nm args sources} : part.exact ["name", "us"] = some () →
      IndexFieldReads part "name" nm → (part.field "us" >>= RecordJson.elements) = some sources →
      List.Forall₂ JsonIndexReads args.val sources → ExprRecordDecoded "const" part (.Const nm args)
  | app {part f a} : part.exact ["fn", "arg"] = some () →
      IndexFieldReads part "fn" f → IndexFieldReads part "arg" a →
      ExprRecordDecoded "app" part (.App f a)
  | binder {part nm lambda d b info} : part.exact ["name", "type", "body", "binderInfo"] = some () →
      IndexFieldReads part "name" nm → IndexFieldReads part "type" d → IndexFieldReads part "body" b →
      part.text "binderInfo" = some info → info ∈ ["default", "implicit", "strictImplicit", "instImplicit"] →
      ExprRecordDecoded (if lambda then "lam" else "forallE") part (.Binder nm lambda d b)
  | letE {part nm d v b flag} : part.exact ["name", "type", "value", "body", "nondep"] = some () →
      IndexFieldReads part "name" nm → IndexFieldReads part "type" d → IndexFieldReads part "value" v →
      IndexFieldReads part "body" b → part.flag "nondep" = some flag →
      ExprRecordDecoded "letE" part (.Let nm d v b)
  | proj {part nm field arg} : part.exact ["typeName", "idx", "struct"] = some () →
      IndexFieldReads part "typeName" nm → part.num "idx" = some field.val → IndexFieldReads part "struct" arg →
      ExprRecordDecoded "proj" part (.Proj nm field arg)
  | nat {text number} :
      text.toList.all (fun c => '0' ≤ c && c ≤ '9') = true → text.toNat? = some number.val →
      ExprRecordDecoded "natVal" (.string text) (.Nat number)
  | str {text bytes} : StrReads bytes text → ExprRecordDecoded "strVal" (.string text) (.Str bytes)
  | mdata {part arg} : part.exact ["expr", "data"] = some () →
      IndexFieldReads part "expr" arg → ExprRecordDecoded "mdata" part (.MData arg)

end
end Kernel.Proof.Reader
