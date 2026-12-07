//! Temporary files and directories as libuv makes them (`mkostemp`, `mkdtemp`): a new name from a template.
use crate::stdio::errno;
use std::ffi::CString;

/// A new file from `template` (ending in `XXXXXX`), open for reading and writing, close-on-exec: its descriptor and
/// path, or `errno`.
pub fn temp_file(template: CString) -> Result<(i32, CString), i32> {
    let t = template.into_raw();
    // SAFETY: `mkostemp` rewrites the template's `X`s in place, within its length.
    let fd = unsafe { libc::mkostemp(t, libc::O_CLOEXEC) };
    // SAFETY: the string `into_raw` gave, taken back once.
    let path = unsafe { CString::from_raw(t) };
    if fd < 0 { Err(errno()) } else { Ok((fd, path)) }
}

/// A new directory from `template` (ending in `XXXXXX`): its path, or `errno`.
pub fn temp_dir(template: CString) -> Result<CString, i32> {
    let t = template.into_raw();
    // SAFETY: `mkdtemp` rewrites the template's `X`s in place, within its length.
    let r = unsafe { libc::mkdtemp(t) };
    // SAFETY: the string `into_raw` gave, taken back once.
    let path = unsafe { CString::from_raw(t) };
    if r.is_null() { Err(errno()) } else { Ok(path) }
}
