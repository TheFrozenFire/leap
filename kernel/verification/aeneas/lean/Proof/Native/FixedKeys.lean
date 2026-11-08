import Proof.Native.FixedMaps

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native.FixedEval

deriving instance DecidableEq for env.NameKey
deriving instance DecidableEq for ingest.Index

def u32KeyEq (a b : U32) : Bool := decide (a = b)
def strKeyEq (a b : Str) : Bool := decide (a = b)
def nameKeyEq (a b : env.NameKey) : Bool := decide (a = b)
def indexKeyEq (a b : ingest.Index) : Bool := decide (a = b)

theorem u32KeyEq_lawful (a b : U32) : u32KeyEq a b = true ↔ a = b := by simp [u32KeyEq]
theorem strKeyEq_lawful (a b : Str) : strKeyEq a b = true ↔ a = b := by simp [strKeyEq]
theorem nameKeyEq_lawful (a b : env.NameKey) : nameKeyEq a b = true ↔ a = b := by simp [nameKeyEq]
theorem indexKeyEq_lawful (a b : ingest.Index) : indexKeyEq a b = true ↔ a = b := by simp [indexKeyEq]

@[cbv_eval] theorem put_u32 {V : Type} (m : Model.FiniteMap U32 V) (k : U32) (v : V) :
    (m.put k v).entries = (k, v) :: m.entries.filter (fun p => !u32KeyEq p.1 k) :=
  put_entries_eq _ u32KeyEq_lawful _ _ _
@[cbv_eval] theorem put_str {V : Type} (m : Model.FiniteMap Str V) (k : Str) (v : V) :
    (m.put k v).entries = (k, v) :: m.entries.filter (fun p => !strKeyEq p.1 k) :=
  put_entries_eq _ strKeyEq_lawful _ _ _
@[cbv_eval] theorem put_name {V : Type} (m : Model.FiniteMap env.NameKey V) (k : env.NameKey) (v : V) :
    (m.put k v).entries = (k, v) :: m.entries.filter (fun p => !nameKeyEq p.1 k) :=
  put_entries_eq _ nameKeyEq_lawful _ _ _
@[cbv_eval] theorem put_index {V : Type} (m : Model.FiniteMap ingest.Index V) (k : ingest.Index) (v : V) :
    (m.put k v).entries = (k, v) :: m.entries.filter (fun p => !indexKeyEq p.1 k) :=
  put_entries_eq _ indexKeyEq_lawful _ _ _

@[cbv_eval] theorem erase_u32 {V : Type} (m : Model.FiniteMap U32 V) (k : U32) :
    (m.erase k).entries = m.entries.filter (fun p => !u32KeyEq p.1 k) :=
  erase_entries_eq _ u32KeyEq_lawful _ _
@[cbv_eval] theorem erase_index {V : Type} (m : Model.FiniteMap ingest.Index V) (k : ingest.Index) :
    (m.erase k).entries = m.entries.filter (fun p => !indexKeyEq p.1 k) :=
  erase_entries_eq _ indexKeyEq_lawful _ _

@[cbv_eval] theorem lookup_u32 {V : Type} (m : Model.FiniteMap U32 V) (k : U32) :
    m.lookup k = (m.entries.find? (fun p => u32KeyEq p.1 k)).map Prod.snd :=
  lookup_eq _ u32KeyEq_lawful _ _
@[cbv_eval] theorem lookup_str {V : Type} (m : Model.FiniteMap Str V) (k : Str) :
    m.lookup k = (m.entries.find? (fun p => strKeyEq p.1 k)).map Prod.snd :=
  lookup_eq _ strKeyEq_lawful _ _
@[cbv_eval] theorem lookup_name {V : Type} (m : Model.FiniteMap env.NameKey V) (k : env.NameKey) :
    m.lookup k = (m.entries.find? (fun p => nameKeyEq p.1 k)).map Prod.snd :=
  lookup_eq _ nameKeyEq_lawful _ _
@[cbv_eval] theorem lookup_index {V : Type} (m : Model.FiniteMap ingest.Index V) (k : ingest.Index) :
    m.lookup k = (m.entries.find? (fun p => indexKeyEq p.1 k)).map Prod.snd :=
  lookup_eq _ indexKeyEq_lawful _ _

attribute [cbv_opaque] Model.FiniteMap.put Model.FiniteMap.erase Model.FiniteMap.lookup

end Kernel.Proof.Native.FixedEval
