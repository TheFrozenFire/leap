module

/-! The module-system import leap builds: an importer that is a `module` sees its IR as bodiless externs. -/

public section

structure Box (α : Type) where
  val : List α

/-- Two type parameters unused at run time: its compiled code is a wrapper of `boxMap._redArg`. -/
def boxMap {α β : Type} (f : α → β) (s : Box α) : Box β := ⟨s.val.map f⟩

end
