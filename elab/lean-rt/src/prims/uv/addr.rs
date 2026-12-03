//! `Std.Net` addresses: Lean's `runtime/uv/net_addr.cpp`. An `IPv4Addr` is its four octets (an array of `UInt8`), an
//! `IPv6Addr` its eight segments (`UInt16`); an `IPAddr` and a `SocketAddress` tag 0 for IPv4 and 1 for IPv6, a socket
//! address's fields its address and its port (a `UInt16`).
use super::ffi::*;
use super::ok_value;
use crate::obj::*;
use crate::prims::io::invalid_argument;
use crate::typed::Erased;
use crate::view::{Array, Opt, Str};
use libc::{c_char, in6_addr, in_addr, sockaddr, sockaddr_in, sockaddr_in6, sockaddr_storage, AF_INET, AF_INET6};
use std::ffi::{CStr, CString};

pub(crate) fn ipv4_to_in_addr(a: Ref<'_>) -> in_addr {
    let mut s = 0u32;
    for i in 0..4 {
        s |= (a.array_get(i).unbox() as u8 as u32) << ((3 - i) * 8);
    }
    in_addr { s_addr: s.to_be() }
}
pub(crate) fn ipv6_to_in6_addr(a: Ref<'_>) -> in6_addr {
    let mut out = in6_addr { s6_addr: [0; 16] };
    for i in 0..8 {
        let seg = (a.array_get(i).unbox() as u16).to_be_bytes();
        out.s6_addr[2 * i] = seg[0];
        out.s6_addr[2 * i + 1] = seg[1];
    }
    out
}
pub(crate) fn in_addr_to_ipv4(a: &in_addr) -> Obj {
    let h = u32::from_be(a.s_addr);
    Obj::<Array<Any>>::array_of((0..4).map(|i| Obj::scalar((h >> ((3 - i) * 8)) as u8 as usize))).erase()
}
pub(crate) fn in6_addr_to_ipv6(a: &in6_addr) -> Obj {
    Obj::<Array<Any>>::array_of((0..8).map(|i| Obj::scalar(u16::from_be_bytes([a.s6_addr[2 * i], a.s6_addr[2 * i + 1]]) as usize))).erase()
}
/// The `IPAddr` of an IPv4 (`AF_INET`) or IPv6 address.
pub(crate) fn ip_addr_v4(a: &in_addr) -> Obj {
    Obj::ctor(0, [in_addr_to_ipv4(a)], 0)
}
pub(crate) fn ip_addr_v6(a: &in6_addr) -> Obj {
    Obj::ctor(1, [in6_addr_to_ipv6(a)], 0)
}
/// `IPAddr` `a` as an address family and the bytes of its `in_addr` or `in6_addr`.
pub(crate) fn ip_addr_bytes(a: Ref<'_>) -> (i32, Vec<u8>) {
    let ip = a.field(0);
    if a.obj_tag() == 0 {
        (AF_INET, ipv4_to_in_addr(ip).s_addr.to_ne_bytes().to_vec())
    } else {
        (AF_INET6, ipv6_to_in6_addr(ip).s6_addr.to_vec())
    }
}
/// The text form of address bytes of family `af`.
fn ntop_text(af: i32, bytes: &[u8]) -> CString {
    let mut buf = [0 as c_char; 64];
    // SAFETY: `bytes` holds an address of family `af`; libuv writes a NUL-terminated text into `buf`.
    let r = unsafe { uv_inet_ntop(af, bytes.as_ptr() as *const _, buf.as_mut_ptr(), buf.len()) };
    assert_eq!(r, 0);
    // SAFETY: as above.
    unsafe { CStr::from_ptr(buf.as_ptr()) }.to_owned()
}
/// `IPAddr` `a` in its text form.
pub(crate) fn ip_addr_ntop(a: Ref<'_>) -> CString {
    let (af, bytes) = ip_addr_bytes(a);
    ntop_text(af, &bytes)
}
fn socket_address(ip: Obj, port: u16) -> Obj {
    let mut s = Obj::ctor(0, [ip], 2);
    s.set_scalar_field(1, 0, port);
    s
}
/// The `sockaddr` of `SocketAddress` `a`.
pub(crate) fn to_sockaddr(a: Ref<'_>) -> sockaddr_storage {
    // SAFETY: an all-zero `sockaddr_storage` is valid.
    let mut out: sockaddr_storage = unsafe { std::mem::zeroed() };
    let sa = a.field(0);
    let (ip, port) = (sa.field(0), sa.scalar_field::<u16>(1, 0));
    if a.obj_tag() == 0 {
        // SAFETY: `sockaddr_storage` is large and aligned enough for any socket address.
        let c = unsafe { &mut *(&mut out as *mut _ as *mut sockaddr_in) };
        c.sin_addr = ipv4_to_in_addr(ip);
        c.sin_family = AF_INET as u16;
        c.sin_port = port.to_be();
    } else {
        // SAFETY: as above.
        let c = unsafe { &mut *(&mut out as *mut _ as *mut sockaddr_in6) };
        c.sin6_addr = ipv6_to_in6_addr(ip);
        c.sin6_family = AF_INET6 as u16;
        c.sin6_port = port.to_be();
    }
    out
}
/// The `SocketAddress` of an IPv4 or IPv6 `sockaddr`.
///
/// # Safety
/// `s` points to a socket address of the family it names.
pub(crate) unsafe fn of_sockaddr(s: *const sockaddr) -> Obj {
    // SAFETY: the caller's.
    unsafe {
        if (*s).sa_family as i32 == AF_INET {
            let a = &*(s as *const sockaddr_in);
            Obj::ctor(0, [socket_address(in_addr_to_ipv4(&a.sin_addr), u16::from_be(a.sin_port))], 0)
        } else {
            let a = &*(s as *const sockaddr_in6);
            Obj::ctor(1, [socket_address(in6_addr_to_ipv6(&a.sin6_addr), u16::from_be(a.sin6_port))], 0)
        }
    }
}

/// `s` as a C string, unless it has a NUL byte.
fn c_text(s: Ref<'_, Str>) -> Option<CString> {
    CString::new(s.bytes()).ok()
}

crate::prim! {
    /// `IPv4Addr.ofString (s : @&)`.
    pub(crate) fn pton_v4(rt, s: Ref<Str>) -> Obj<Opt<Any>> {
        let mut a = in_addr { s_addr: 0 };
        Ok(match c_text(s) {
            // SAFETY: a NUL-terminated text and an `in_addr` libuv writes.
            Some(c) if unsafe { uv_inet_pton(AF_INET, c.as_ptr(), &mut a as *mut _ as *mut _) } == 0 => Obj::some(in_addr_to_ipv4(&a)),
            _ => Obj::none(),
        })
    }
}
crate::prim! {
    /// `IPv6Addr.ofString (s : @&)`.
    pub(crate) fn pton_v6(rt, s: Ref<Str>) -> Obj<Opt<Any>> {
        let mut a = in6_addr { s6_addr: [0; 16] };
        Ok(match c_text(s) {
            // SAFETY: a NUL-terminated text and an `in6_addr` libuv writes.
            Some(c) if unsafe { uv_inet_pton(AF_INET6, c.as_ptr(), &mut a as *mut _ as *mut _) } == 0 => Obj::some(in6_addr_to_ipv6(&a)),
            _ => Obj::none(),
        })
    }
}
fn ntop(af: i32, bytes: &[u8]) -> Obj<Str> {
    Obj::string_of(&ntop_text(af, bytes).to_string_lossy())
}
crate::prim! {
    /// `IPv4Addr.toString (a : @&)`.
    pub(crate) fn ntop_v4(rt, a: Ref) -> Obj<Str> {
        Ok(ntop(AF_INET, &ipv4_to_in_addr(a).s_addr.to_ne_bytes()))
    }
}
crate::prim! {
    /// `IPv6Addr.toString (a : @&)`.
    pub(crate) fn ntop_v6(rt, a: Ref) -> Obj<Str> {
        Ok(ntop(AF_INET6, &ipv6_to_in6_addr(a).s6_addr))
    }
}
crate::prim! {
    /// `Std.Net.interfaceAddresses`: `InterfaceAddress` { name, physicalAddress, address, netmask; isInternal } of
    /// every IPv4 and IPv6 address.
    pub(crate) fn interface_addresses(rt, _w: Erased) -> Obj {
        let mut info: *mut uv_interface_address_t = std::ptr::null_mut();
        let mut count = 0;
        // SAFETY: libuv fills `info` with `count` entries, freed below.
        if unsafe { uv_interface_addresses(&mut info, &mut count) } != 0 {
            return invalid_argument("failed to get interface addresses");
        }
        let mut out = Vec::new();
        for i in 0..count as usize {
            // SAFETY: entry `i` of the `count` libuv gave.
            let it = unsafe { &*info.add(i) };
            // SAFETY: the address union's family field is common to its members.
            let family = unsafe { it.address.v4.sin_family } as i32;
            // SAFETY: the union members of the family it names.
            let (addr, mask) = unsafe {
                if family == AF_INET {
                    (ip_addr_v4(&it.address.v4.sin_addr), ip_addr_v4(&it.netmask.v4.sin_addr))
                } else if family == AF_INET6 {
                    (ip_addr_v6(&it.address.v6.sin6_addr), ip_addr_v6(&it.netmask.v6.sin6_addr))
                } else {
                    continue;
                }
            };
            let mac = Obj::<Array<Any>>::array_of(it.phys_addr.iter().map(|b| Obj::scalar(*b as u8 as usize))).erase();
            // SAFETY: the interface's NUL-terminated name.
            let name = Obj::string(&unsafe { CStr::from_ptr(it.name) }.to_string_lossy());
            let mut iface = Obj::ctor(0, [name, mac, addr, mask], 1);
            iface.set_scalar_field(4, 0, it.is_internal as u8);
            out.push(iface);
        }
        // SAFETY: the entries libuv gave, freed once.
        unsafe { uv_free_interface_addresses(info, count) };
        ok_value(Obj::<Array<Any>>::array_of(out.into_iter()))
    }
}
