//! Temporary files and directories as libuv makes them (`mkostemp`, `mkdtemp`): a new name from a template.
use crate::stdio::errno;
use std::ffi::CString;

/// A new file from `template` (ending in `XXXXXX`), open for reading and writing, close-on-exec: its descriptor and
/// path, or `errno`.
pub fn temp_file(template: CString) -> Result<(i32, CString), i32> {
    let mut buf = template.into_bytes_with_nul();
    // SAFETY: `mkostemp` rewrites the template's trailing `X`s in place, preserving length and NUL termination.
    let fd = unsafe { libc::mkostemp(buf.as_mut_ptr().cast(), libc::O_CLOEXEC) };
    if fd < 0 { return Err(errno()); }
    let path = CString::from_vec_with_nul(buf).expect("mkostemp preserves NUL termination");
    Ok((fd, path))
}

/// A new directory from `template` (ending in `XXXXXX`): its path, or `errno`.
pub fn temp_dir(template: CString) -> Result<CString, i32> {
    let mut buf = template.into_bytes_with_nul();
    // SAFETY: `mkdtemp` rewrites the template's trailing `X`s in place, preserving length and NUL termination.
    let r = unsafe { libc::mkdtemp(buf.as_mut_ptr().cast()) };
    if r.is_null() { return Err(errno()); }
    Ok(CString::from_vec_with_nul(buf).expect("mkdtemp preserves NUL termination"))
}
