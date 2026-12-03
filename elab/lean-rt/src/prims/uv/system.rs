//! `Std.Internal.UV.System`: Lean's `runtime/uv/system.cpp`, the process's and the machine's facts through libuv.
use super::ffi::*;
use super::{alloc_req, except_error, except_ok, in_callback, ok_value, set_req_data, take_req_data, uv_error, uv_fail, uv_loop, uv_status};
use crate::containers::ByteArray;
use crate::interp::{Host, R};
use crate::obj::*;
use crate::prims::array::mk_array;
use crate::prims::io::{ok, some, unit};
use crate::prims::string::mk_string_from_bytes;
use crate::tasks::{Promise, new_promise, resolve};
use crate::typed::Erased;
use libc::c_char;
use std::ffi::{CStr, CString};

/// A `UInt64` boxed.
fn box_u64(x: u64) -> O {
    unsafe {
        let o = alloc_ctor(0, 0, 8);
        *(ctor_scalar(o, 0, 0) as *mut u64) = x;
        o
    }
}
fn c_string(p: *const c_char) -> O {
    mk_string_from_bytes(unsafe { CStr::from_ptr(p) }.to_bytes())
}
/// A path or name libuv writes into a buffer: the string, or the error.
fn buffered(f: unsafe extern "C" fn(*mut c_char, *mut usize) -> i32, capacity: usize) -> R<Obj> {
    let mut buf = vec![0 as c_char; capacity];
    let mut size = buf.len();
    let r = unsafe { f(buf.as_mut_ptr(), &mut size) };
    if r < 0 {
        return uv_fail(r);
    }
    ok(c_string(buf.as_ptr()))
}
/// `s` as a C string, or the error a string with a NUL byte gives.
fn c_str(s: Ref) -> Result<CString, R<Obj>> {
    CString::new(unsafe { str_bytes(s.raw()) }).map_err(|_| crate::prims::io::fail(crate::prims::io::embedded_nul_error(s)))
}
macro_rules! c_str {
    ($s:expr) => {
        match c_str($s) {
            Ok(c) => c,
            Err(e) => return e,
        }
    };
}

crate::prim! {
    pub(crate) fn get_process_title(rt, _w: Erased) -> Obj {
        let mut buf = [0 as c_char; 512];
        let r = unsafe { uv_get_process_title(buf.as_mut_ptr(), buf.len()) };
        if r < 0 { uv_fail(r) } else { ok(c_string(buf.as_ptr())) }
    }
}
crate::prim! {
    pub(crate) fn set_process_title(rt, title: Ref, _w: Erased) -> Obj {
        let t = c_str!(title);
        let r = unsafe { uv_set_process_title(t.as_ptr()) };
        if r < 0 { uv_fail(r) } else { unit() }
    }
}
crate::prim! {
    /// `System.uptime`: whole seconds.
    pub(crate) fn uptime(rt, _w: Erased) -> Obj {
        let mut t = 0.0;
        let r = unsafe { uv_uptime(&mut t) };
        if r < 0 { uv_fail(r) } else { ok(box_u64(t as u64)) }
    }
}
crate::prim! {
    pub(crate) fn os_getpid(rt, _w: Erased) -> Obj {
        ok(box_u64(unsafe { uv_os_getpid() } as u64))
    }
}
crate::prim! {
    pub(crate) fn os_getppid(rt, _w: Erased) -> Obj {
        ok(box_u64(unsafe { uv_os_getppid() } as u64))
    }
}
crate::prim! {
    /// `System.cpuInfo`: `CPUInfo` { model, times : CPUTimes { user nice sys idle irq : UInt64 }; speed : UInt64 }.
    pub(crate) fn cpu_info(rt, _w: Erased) -> Obj {
        let mut infos: *mut uv_cpu_info_t = std::ptr::null_mut();
        let mut count = 0;
        let r = unsafe { uv_cpu_info(&mut infos, &mut count) };
        if r < 0 {
            return uv_fail(r);
        }
        let mut out = Vec::new();
        for i in 0..count as usize {
            unsafe {
                let c = &*infos.add(i);
                let times = alloc_ctor(0, 0, 40);
                for (k, v) in [c.cpu_times.user, c.cpu_times.nice, c.cpu_times.sys, c.cpu_times.idle, c.cpu_times.irq].into_iter().enumerate() {
                    *(ctor_scalar(times, 0, 8 * k) as *mut u64) = v;
                }
                let info = alloc_ctor(0, 2, 8);
                ctor_set(info, 0, c_string(c.model));
                ctor_set(info, 1, times);
                *(ctor_scalar(info, 2, 0) as *mut u64) = c.speed as u64;
                out.push(info);
            }
        }
        unsafe { uv_free_cpu_info(infos, count) };
        ok(mk_array(&out))
    }
}
crate::prim! {
    pub(crate) fn cwd(rt, _w: Erased) -> Obj {
        buffered(uv_cwd, libc::PATH_MAX as usize)
    }
}
crate::prim! {
    pub(crate) fn chdir(rt, path: Ref, _w: Erased) -> Obj {
        let p = c_str!(path);
        let r = unsafe { uv_chdir(p.as_ptr()) };
        if r < 0 { crate::prims::io::fail(crate::prims::io::uv_error(r, -r, Some(path))) } else { unit() }
    }
}
crate::prim! {
    pub(crate) fn os_homedir(rt, _w: Erased) -> Obj {
        buffered(uv_os_homedir, libc::PATH_MAX as usize)
    }
}
crate::prim! {
    pub(crate) fn os_tmpdir(rt, _w: Erased) -> Obj {
        buffered(uv_os_tmpdir, libc::PATH_MAX as usize)
    }
}
crate::prim! {
    pub(crate) fn os_gethostname(rt, _w: Erased) -> Obj {
        buffered(uv_os_gethostname, 256)
    }
}
crate::prim! {
    pub(crate) fn exepath(rt, _w: Erased) -> Obj {
        buffered(uv_exepath, libc::PATH_MAX as usize)
    }
}
crate::prim! {
    /// `System.osGetPasswd`: `PasswdInfo` { username; uid, gid : Option UInt64; shell, homedir : Option String }.
    pub(crate) fn os_get_passwd(rt, _w: Erased) -> Obj {
        let mut p: uv_passwd_t = unsafe { std::mem::zeroed() };
        let r = unsafe { uv_os_get_passwd(&mut p) };
        if r < 0 {
            return uv_fail(r);
        }
        unsafe {
            let known = p.uid != libc::c_ulong::MAX;
            let info = alloc_ctor(0, 5, 0);
            ctor_set(info, 0, c_string(p.username));
            ctor_set(info, 1, if known { some(box_u64(p.uid as u64)) } else { bx(0) });
            ctor_set(info, 2, if known { some(box_u64(p.gid as u64)) } else { bx(0) });
            ctor_set(info, 3, if p.shell.is_null() { bx(0) } else { some(c_string(p.shell)) });
            ctor_set(info, 4, if p.homedir.is_null() { bx(0) } else { some(c_string(p.homedir)) });
            uv_os_free_passwd(&mut p);
            ok(info)
        }
    }
}
crate::prim! {
    /// `System.osGetGroup (gid)`: `GroupInfo` { groupname, members; gid : UInt64 }, if the group exists.
    pub(crate) fn os_get_group(rt, gid: u64, _w: Erased) -> Obj {
        let mut g: uv_group_t = unsafe { std::mem::zeroed() };
        let r = unsafe { uv_os_get_group(&mut g, gid as libc::uid_t) };
        if r == -libc::ENOENT {
            return ok(bx(0));
        }
        if r < 0 {
            return uv_fail(r);
        }
        unsafe {
            let mut members = Vec::new();
            let mut m = g.members;
            while !m.is_null() && !(*m).is_null() {
                members.push(c_string(*m));
                m = m.add(1);
            }
            let info = alloc_ctor(0, 2, 8);
            ctor_set(info, 0, c_string(g.groupname));
            ctor_set(info, 1, mk_array(&members));
            *(ctor_scalar(info, 2, 0) as *mut u64) = g.gid as u64;
            uv_os_free_group(&mut g);
            ok(some(info))
        }
    }
}
crate::prim! {
    /// `System.osEnviron`: the environment's (name, value) pairs.
    pub(crate) fn os_environ(rt, _w: Erased) -> Obj {
        let mut env: *mut uv_env_item_t = std::ptr::null_mut();
        let mut count = 0;
        let r = unsafe { uv_os_environ(&mut env, &mut count) };
        if r < 0 {
            return uv_fail(r);
        }
        let mut out = Vec::new();
        for i in 0..count as usize {
            unsafe {
                let e = &*env.add(i);
                let pair = alloc_ctor(0, 2, 0);
                ctor_set(pair, 0, c_string(e.name));
                ctor_set(pair, 1, c_string(e.value));
                out.push(pair);
            }
        }
        unsafe { uv_os_free_environ(env, count) };
        ok(mk_array(&out))
    }
}
crate::prim! {
    /// `System.osGetenv (name : @&)`: the variable's value, if set.
    pub(crate) fn os_getenv(rt, name: Ref, _w: Erased) -> Obj {
        let Ok(n) = CString::new(unsafe { str_bytes(name.raw()) }) else { return ok(bx(0)) };
        let mut buf = vec![0 as c_char; 1024];
        let mut size = buf.len();
        let mut r = unsafe { uv_os_getenv(n.as_ptr(), buf.as_mut_ptr(), &mut size) };
        if r == UV_ENOBUFS {
            buf = vec![0 as c_char; size];
            r = unsafe { uv_os_getenv(n.as_ptr(), buf.as_mut_ptr(), &mut size) };
        }
        if r == -libc::ENOENT {
            return ok(bx(0));
        }
        if r < 0 {
            return uv_fail(r);
        }
        ok(some(c_string(buf.as_ptr())))
    }
}
crate::prim! {
    pub(crate) fn os_setenv(rt, name: Ref, value: Ref, _w: Erased) -> Obj {
        let (n, v) = (c_str!(name), c_str!(value));
        let r = unsafe { uv_os_setenv(n.as_ptr(), v.as_ptr()) };
        if r < 0 { uv_fail(r) } else { unit() }
    }
}
crate::prim! {
    pub(crate) fn os_unsetenv(rt, name: Ref, _w: Erased) -> Obj {
        let n = c_str!(name);
        let r = unsafe { uv_os_unsetenv(n.as_ptr()) };
        if r < 0 { uv_fail(r) } else { unit() }
    }
}
crate::prim! {
    pub(crate) fn os_getpriority(rt, pid: u64, _w: Erased) -> Obj {
        let mut p = 0;
        let r = unsafe { uv_os_getpriority(pid as libc::pid_t, &mut p) };
        if r < 0 { uv_fail(r) } else { ok(box_u64(p as i64 as u64)) }
    }
}
crate::prim! {
    pub(crate) fn os_setpriority(rt, pid: u64, priority: u64, _w: Erased) -> Obj {
        uv_status(unsafe { uv_os_setpriority(pid as libc::pid_t, priority as i64 as i32) })
    }
}
crate::prim! {
    /// `System.osUname`: `UnameInfo` { sysname, release, version, machine }.
    pub(crate) fn os_uname(rt, _w: Erased) -> Obj {
        let mut u: uv_utsname_t = unsafe { std::mem::zeroed() };
        let r = unsafe { uv_os_uname(&mut u) };
        if r < 0 {
            return uv_fail(r);
        }
        unsafe {
            let info = alloc_ctor(0, 4, 0);
            for (i, f) in [u.sysname.as_ptr(), u.release.as_ptr(), u.version.as_ptr(), u.machine.as_ptr()].into_iter().enumerate() {
                ctor_set(info, i, c_string(f));
            }
            ok(info)
        }
    }
}
crate::prim! {
    pub(crate) fn hrtime(rt, _w: Erased) -> Obj {
        ok(box_u64(unsafe { uv_hrtime() }))
    }
}

/// A random-bytes request's promise and the buffer libuv fills.
struct RandomReq {
    promise: Obj<Promise>,
    bytes: Vec<u8>,
}
extern "C" fn on_random<H: Host>(req: *mut uv_req_t, status: i32, _buf: *mut libc::c_void, len: usize) {
    // SAFETY: `random` gave the request its data; the request is freed once.
    let r: RandomReq = unsafe { take_req_data(req) };
    unsafe { libc::free(req) };
    in_callback::<H>(|rt| {
        let v = if status < 0 {
            except_error(uv_error(status))
        } else {
            except_ok(Obj::<ByteArray>::of_slice(&r.bytes[..len]).erase())
        };
        resolve(rt, r.promise.borrow(), v)
    });
}
crate::prim! {
    /// `System.random (size)`: the promise of `size` random bytes.
    pub(crate) fn random(rt, size: u64, _w: Erased) -> Obj {
        let req = alloc_req(10);
        let promise = new_promise(rt);
        let mut bytes = vec![0u8; size as usize];
        let buf = bytes.as_mut_ptr();
        // SAFETY: a fresh request; the buffer's memory stays where it is when the vector moves into the request.
        unsafe { set_req_data(req, RandomReq { promise: promise.clone(), bytes }) };
        let cb: extern "C" fn(*mut uv_req_t, i32, *mut libc::c_void, usize) = on_random::<H>;
        // SAFETY: the request and the buffer it owns, which libuv fills.
        let r = unsafe { uv_random(uv_loop(), req, buf as *mut _, size as usize, 0, cb as *const libc::c_void) };
        if r < 0 {
            // SAFETY: the request's data, which no callback takes, and the request.
            unsafe {
                drop(take_req_data::<RandomReq>(req));
                libc::free(req);
            }
            return uv_fail(r);
        }
        ok_value(promise)
    }
}
crate::prim! {
    /// `System.getrusage`: `RUsage`, sixteen `UInt64`s, the two times in milliseconds.
    pub(crate) fn getrusage(rt, _w: Erased) -> Obj {
        let mut u: uv_rusage_t = unsafe { std::mem::zeroed() };
        let r = unsafe { uv_getrusage(&mut u) };
        if r < 0 {
            return uv_fail(r);
        }
        let ms = |t: &uv_timeval_t| t.tv_sec as u64 * 1000 + t.tv_usec as u64 / 1000;
        let fields = [ms(&u.ru_utime), ms(&u.ru_stime), u.ru_maxrss, u.ru_ixrss, u.ru_idrss, u.ru_isrss, u.ru_minflt, u.ru_majflt, u.ru_nswap, u.ru_inblock, u.ru_oublock, u.ru_msgsnd, u.ru_msgrcv, u.ru_nsignals, u.ru_nvcsw, u.ru_nivcsw];
        unsafe {
            let o = alloc_ctor(0, 0, 128);
            for (i, f) in fields.into_iter().enumerate() {
                *(ctor_scalar(o, 0, 8 * i) as *mut u64) = f;
            }
            ok(o)
        }
    }
}
crate::prim! {
    pub(crate) fn free_memory(rt, _w: Erased) -> Obj {
        ok(box_u64(unsafe { uv_get_free_memory() }))
    }
}
crate::prim! {
    pub(crate) fn total_memory(rt, _w: Erased) -> Obj {
        ok(box_u64(unsafe { uv_get_total_memory() }))
    }
}
crate::prim! {
    pub(crate) fn constrained_memory(rt, _w: Erased) -> Obj {
        ok(box_u64(unsafe { uv_get_constrained_memory() }))
    }
}
crate::prim! {
    pub(crate) fn available_memory(rt, _w: Erased) -> Obj {
        ok(box_u64(unsafe { uv_get_available_memory() }))
    }
}
