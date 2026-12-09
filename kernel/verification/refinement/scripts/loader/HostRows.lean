namespace LoaderHostRows

theorem mappedClone (backing : flat.Mapped) :
    flat.Mapped.Insts.CoreCloneClone.clone backing = ok backing := rfl
#check_case_reference LoaderHostRows.mappedClone flat.Mapped.Insts.CoreCloneClone.clone

theorem mappedBytes (backing : flat.Mapped) (bytes : Slice U8) (aligned : Bool)
    (observed : flat.observe backing = ok (bytes, aligned)) :
    flat.mapped_bytes backing = ok bytes := by simp [flat.mapped_bytes, observed]
#check_case_reference LoaderHostRows.mappedBytes flat.mapped_bytes

theorem mappedNew (backing : alloc.sync.Arc (Dyn (fun t => core.convert.AsRef t (Slice U8)))) :
    flat.Mapped.new backing = ok (flat.packBacking backing) := rfl
#check_case_reference LoaderHostRows.mappedNew flat.Mapped.new

theorem bad (message : Str) :
    flat.bad message = ok (flat.invalidDataError message) := rfl
#check_case_reference LoaderHostRows.bad flat.bad

theorem refused (message : Str) :
    snapshot.thaw.refused message = ok (snapshot.thaw.otherError message) := rfl
#check_case_reference LoaderHostRows.refused snapshot.thaw.refused

theorem sectionHash (bytes : Slice U8) :
    parse.artifact.io.section_hash bytes = ok (parse.artifact.io.blake3Digest bytes) := rfl
#check_case_reference LoaderHostRows.sectionHash parse.artifact.io.section_hash

end LoaderHostRows
