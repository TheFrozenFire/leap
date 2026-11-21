//! `Std.Internal.UV.DNS`: Lean's `runtime/uv/dns.cpp`, name resolution on libuv's thread pool, each answer resolving
//! the promise its query returned.
use super::addr::{ip_addr_v4, ip_addr_v6, to_sockaddr};
use super::ffi::*;
use super::{alloc_req, except_ok, in_callback, resolve_with_code, uv_fail, uv_loop};
use crate::interp::Host;
use crate::obj::*;
use crate::prims::array::mk_array;
use crate::prims::io::{invalid_argument, ok};
use crate::prims::sys::{new_promise, resolve};
use crate::typed::Erased;
use libc::{addrinfo, c_char, sockaddr, sockaddr_in, sockaddr_in6, AF_INET, AF_INET6};
use std::ffi::{CStr, CString};

/// Whether `s` has only the characters a host or service name may.
fn safe_ascii(s: &[u8]) -> bool {
    s.iter().all(|&c| c.is_ascii_alphanumeric() || b"-_.:/+~@=,%".contains(&c))
}

extern "C" fn on_addrinfo<H: Host>(req: *mut uv_req_t, status: i32, res: *mut addrinfo) {
    let promise = unsafe { uv_req_get_data(req) } as O;
    in_callback::<H>(|rt| {
        if status != 0 {
            return resolve_with_code(rt, promise, status);
        }
        let mut out = Vec::new();
        let mut ai = res;
        while !ai.is_null() {
            unsafe {
                let a = (*ai).ai_addr as *const sockaddr;
                match (*a).sa_family as i32 {
                    AF_INET => out.push(ip_addr_v4(&(*(a as *const sockaddr_in)).sin_addr)),
                    AF_INET6 => out.push(ip_addr_v6(&(*(a as *const sockaddr_in6)).sin6_addr)),
                    _ => {}
                }
                ai = (*ai).ai_next;
            }
        }
        resolve(rt, promise, except_ok(mk_array(&out)))
    });
    unsafe {
        if !res.is_null() {
            uv_freeaddrinfo(res);
        }
        libc::free(req);
    }
    dec(promise);
}

crate::prim! {
    /// `DNS.getAddrInfo (host service : @&) (family : UInt8)`: the promise of the host's addresses (family 0 any, 1
    /// IPv4, 2 IPv6).
    pub(crate) fn get_addr_info(rt, host: Ref, service: Ref, family: u8, _w: Erased) -> Obj {
        let (h, s) = unsafe { (str_bytes(host.raw()), str_bytes(service.raw())) };
        if !safe_ascii(h) {
            return invalid_argument("name is not ASCII");
        }
        if !safe_ascii(s) {
            return invalid_argument("service is not ASCII");
        }
        let (h, s) = (CString::new(h).unwrap(), CString::new(s).unwrap());
        let req = alloc_req(UV_GETADDRINFO);
        let promise = new_promise(rt);
        unsafe { uv_req_set_data(req, promise as *mut _) };
        let mut hints: addrinfo = unsafe { std::mem::zeroed() };
        hints.ai_family = match family {
            1 => libc::PF_INET,
            2 => libc::PF_INET6,
            _ => libc::PF_UNSPEC,
        };
        inc(promise);
        let r = unsafe { uv_getaddrinfo(uv_loop(), req, on_addrinfo::<H>, h.as_ptr(), s.as_ptr(), &hints) };
        if r != 0 {
            dec(promise);
            dec(promise);
            unsafe { libc::free(req) };
            return uv_fail(r);
        }
        ok(promise)
    }
}

extern "C" fn on_nameinfo<H: Host>(req: *mut uv_req_t, status: i32, host: *const c_char, service: *const c_char) {
    let promise = unsafe { uv_req_get_data(req) } as O;
    in_callback::<H>(|rt| {
        if status != 0 {
            return resolve_with_code(rt, promise, status);
        }
        let pair = unsafe {
            let p = alloc_ctor(0, 2, 0);
            ctor_set(p, 0, mk_string(&CStr::from_ptr(host).to_string_lossy()));
            ctor_set(p, 1, mk_string(&CStr::from_ptr(service).to_string_lossy()));
            p
        };
        resolve(rt, promise, except_ok(pair))
    });
    unsafe { libc::free(req) };
    dec(promise);
}

crate::prim! {
    /// `DNS.getNameInfo (addr : @& SocketAddress)`: the promise of its host and service names.
    pub(crate) fn get_name_info(rt, addr: Ref, _w: Erased) -> Obj {
        let req = alloc_req(UV_GETNAMEINFO);
        let promise = new_promise(rt);
        unsafe { uv_req_set_data(req, promise as *mut _) };
        let sa = to_sockaddr(addr.raw());
        inc(promise);
        let r = unsafe { uv_getnameinfo(uv_loop(), req, on_nameinfo::<H>, &sa as *const _ as *const sockaddr, 0) };
        if r != 0 {
            dec(promise);
            dec(promise);
            unsafe { libc::free(req) };
            return uv_fail(r);
        }
        ok(promise)
    }
}
