//! `Std.Internal.UV.UDP.Socket`: Lean's `runtime/uv/udp.cpp`.
use super::addr::{ip_addr_ntop, of_sockaddr, to_sockaddr};
use super::ffi::*;
use super::tcp::{buffers, name_of};
use super::{alloc_handle, alloc_req, except_error, except_ok, free_handle, handle_object, in_callback, resolve_with_code, uv_error, uv_fail, uv_loop, uv_status};
use crate::interp::{Host, R};
use crate::obj::*;
use crate::prims::io::{ok, some, unit};
use crate::prims::sys::{new_promise, resolve};
use crate::typed::Erased;
use libc::{sockaddr, sockaddr_storage};

pub const K_UDP: usize = 204;
/// `UV_UDP_REUSEADDR`.
const REUSEADDR: u32 = 4;

struct Socket {
    uv: *mut uv_handle_t,
    /// The promise and buffer of the receive in progress (owned), or null.
    read: O,
    bytes: O,
}

unsafe fn finalize(data: usize) {
    let s = unsafe { Box::from_raw(data as *mut Socket) };
    unsafe { uv_close(s.uv, Some(free_handle)) };
}

fn socket<'a>(o: O) -> &'a mut Socket {
    unsafe { &mut *(external_data(o) as *mut Socket) }
}

crate::prim! {
    /// `Socket.new`.
    pub(crate) fn udp_new(rt, _w: Erased) -> Obj {
        let uv = alloc_handle(UV_UDP);
        let r = unsafe { uv_udp_init(uv_loop(), uv) };
        if r != 0 {
            unsafe { libc::free(uv) };
            return uv_fail(r);
        }
        let s = Box::new(Socket { uv, read: std::ptr::null_mut(), bytes: std::ptr::null_mut() });
        let obj = unsafe { alloc_external_owned(K_UDP, Box::into_raw(s) as usize, finalize) };
        unsafe { uv_handle_set_data(uv, obj as *mut _) };
        ok(obj)
    }
}
crate::prim! {
    pub(crate) fn udp_bind(rt, sock: Ref, addr: Ref, _w: Erased) -> Obj {
        let sa = to_sockaddr(addr.raw());
        uv_status(unsafe { uv_udp_bind(socket(sock.raw()).uv, &sa as *const _ as *const sockaddr, REUSEADDR) })
    }
}
crate::prim! {
    pub(crate) fn udp_connect(rt, sock: Ref, addr: Ref, _w: Erased) -> Obj {
        let sa = to_sockaddr(addr.raw());
        uv_status(unsafe { uv_udp_connect(socket(sock.raw()).uv, &sa as *const _ as *const sockaddr) })
    }
}

/// A send's promise, data, socket (owned) and buffers.
struct Send {
    promise: O,
    data: O,
    socket: O,
    bufs: Vec<uv_buf_t>,
}
extern "C" fn on_send<H: Host>(req: *mut uv_req_t, status: i32) {
    let d = unsafe { Box::from_raw(uv_req_get_data(req) as *mut Send) };
    unsafe { libc::free(req) };
    in_callback::<H>(|rt| resolve_with_code(rt, d.promise, status));
    dec(d.promise);
    dec(d.socket);
    dec(d.data);
}
crate::prim! {
    /// `Socket.send (socket : @&) (data : Array ByteArray) (addr : @& Option SocketAddress)`: the promise of the send.
    pub(crate) fn udp_send(rt, sock: Ref, data: Obj, addr: Ref, _w: Erased) -> Obj {
        let s = socket(sock.raw());
        if data.borrow().array_size() == 0 {
            drop(data);
            let promise = new_promise(rt);
            resolve_with_code(rt, promise, 0)?;
            return ok(promise);
        }
        let data = data.into_raw();
        let bufs = buffers(data);
        let n = bufs.len() as u32;
        let promise = new_promise(rt);
        let req = alloc_req(UV_UDP_SEND);
        let d = Box::into_raw(Box::new(Send { promise, data, socket: sock.raw(), bufs }));
        unsafe { uv_req_set_data(req, d as *mut _) };
        inc(promise);
        inc(sock.raw());
        let sa = (!addr.is_scalar()).then(|| to_sockaddr(addr.field(0).raw()));
        let sa_ptr = sa.as_ref().map_or(std::ptr::null(), |a| a as *const sockaddr_storage as *const sockaddr);
        let r = unsafe { uv_udp_send(req, s.uv, (*d).bufs.as_ptr(), n, sa_ptr, on_send::<H>) };
        if r < 0 {
            drop(unsafe { Box::from_raw(d) });
            dec(promise);
            dec(promise);
            dec(sock.raw());
            dec(data);
            unsafe { libc::free(req) };
            return uv_fail(r);
        }
        ok(promise)
    }
}

extern "C" fn alloc_recv(h: *mut uv_handle_t, _suggested: usize, buf: *mut uv_buf_t) {
    let s = socket(handle_object(h));
    unsafe {
        (*buf).base = sarray_data(s.bytes) as *mut _;
        (*buf).len = array_cap(s.bytes);
    }
}
extern "C" fn on_recv<H: Host>(h: *mut uv_handle_t, nread: isize, _buf: *const uv_buf_t, addr: *const sockaddr, _flags: u32) {
    unsafe { uv_udp_recv_stop(h) };
    let obj = handle_object(h);
    let s = socket(obj);
    let (promise, bytes) = (s.read, s.bytes);
    s.read = std::ptr::null_mut();
    s.bytes = std::ptr::null_mut();
    in_callback::<H>(|rt| {
        let v = if nread >= 0 {
            unsafe {
                set_array_size(bytes, nread as usize);
                let from = if addr.is_null() { bx(0) } else { some(of_sockaddr(addr)) };
                let pair = alloc_ctor(0, 2, 0);
                ctor_set(pair, 0, bytes);
                ctor_set(pair, 1, from);
                except_ok(pair)
            }
        } else {
            dec(bytes);
            except_error(uv_error(nread as i32))
        };
        resolve(rt, promise, v)
    });
    dec(promise);
    dec(obj);
}
/// The error of a receive while another is in progress.
fn already() -> R<Obj> {
    uv_fail(-libc::EALREADY)
}
crate::prim! {
    /// `Socket.recv (socket : @&) (size : UInt64)`: the promise of a datagram of at most `size` bytes and its sender.
    pub(crate) fn udp_recv(rt, sock: Ref, size: u64, _w: Erased) -> Obj {
        let s = socket(sock.raw());
        if !s.read.is_null() {
            return already();
        }
        let bytes = unsafe { alloc_sarray(1, 0, size as usize) };
        let promise = new_promise(rt);
        s.bytes = bytes;
        s.read = promise;
        inc(promise);
        inc(sock.raw());
        let r = unsafe { uv_udp_recv_start(s.uv, alloc_recv, on_recv::<H>) };
        if r < 0 {
            s.bytes = std::ptr::null_mut();
            s.read = std::ptr::null_mut();
            dec(bytes);
            dec(promise);
            dec(promise);
            dec(sock.raw());
            return uv_fail(r);
        }
        ok(promise)
    }
}
extern "C" fn alloc_none(_h: *mut uv_handle_t, _suggested: usize, buf: *mut uv_buf_t) {
    unsafe {
        (*buf).base = std::ptr::null_mut();
        (*buf).len = 0;
    }
}
extern "C" fn on_readable<H: Host>(h: *mut uv_handle_t, nread: isize, _buf: *const uv_buf_t, _addr: *const sockaddr, _flags: u32) {
    unsafe { uv_udp_recv_stop(h) };
    let obj = handle_object(h);
    let s = socket(obj);
    let promise = s.read;
    s.read = std::ptr::null_mut();
    in_callback::<H>(|rt| {
        let n = nread as i32;
        if n == UV_ENOBUFS {
            resolve(rt, promise, except_ok(bx(0)))
        } else if n < 0 {
            resolve(rt, promise, except_error(uv_error(n)))
        } else {
            Ok(())
        }
    });
    dec(promise);
    dec(obj);
}
crate::prim! {
    /// `Socket.waitReadable (socket : @&)`: the promise that a datagram waits.
    pub(crate) fn udp_wait_readable(rt, sock: Ref, _w: Erased) -> Obj {
        let s = socket(sock.raw());
        if !s.read.is_null() {
            return already();
        }
        let promise = new_promise(rt);
        s.read = promise;
        inc(promise);
        inc(sock.raw());
        let r = unsafe { uv_udp_recv_start(s.uv, alloc_none, on_readable::<H>) };
        if r < 0 {
            s.read = std::ptr::null_mut();
            dec(promise);
            dec(promise);
            dec(sock.raw());
            return uv_fail(r);
        }
        ok(promise)
    }
}
crate::prim! {
    /// `Socket.cancelRecv (socket : @&)`: the receive in progress stops, its promise dropped.
    pub(crate) fn udp_cancel_recv(rt, sock: Ref, _w: Erased) -> Obj {
        let s = socket(sock.raw());
        if s.read.is_null() {
            return unit();
        }
        unsafe { uv_udp_recv_stop(s.uv) };
        dec(s.read);
        s.read = std::ptr::null_mut();
        if !s.bytes.is_null() {
            dec(s.bytes);
            s.bytes = std::ptr::null_mut();
        }
        dec(sock.raw());
        unit()
    }
}
crate::prim! {
    pub(crate) fn udp_getpeername(rt, sock: Ref, _w: Erased) -> Obj {
        name_of(socket(sock.raw()).uv, uv_udp_getpeername)
    }
}
crate::prim! {
    pub(crate) fn udp_getsockname(rt, sock: Ref, _w: Erased) -> Obj {
        name_of(socket(sock.raw()).uv, uv_udp_getsockname)
    }
}
crate::prim! {
    pub(crate) fn udp_set_broadcast(rt, sock: Ref, on: u8, _w: Erased) -> Obj {
        uv_status(unsafe { uv_udp_set_broadcast(socket(sock.raw()).uv, on as i32) })
    }
}
crate::prim! {
    pub(crate) fn udp_set_multicast_loop(rt, sock: Ref, on: u8, _w: Erased) -> Obj {
        uv_status(unsafe { uv_udp_set_multicast_loop(socket(sock.raw()).uv, on as i32) })
    }
}
crate::prim! {
    pub(crate) fn udp_set_multicast_ttl(rt, sock: Ref, ttl: u32, _w: Erased) -> Obj {
        uv_status(unsafe { uv_udp_set_multicast_ttl(socket(sock.raw()).uv, ttl as i32) })
    }
}
crate::prim! {
    pub(crate) fn udp_set_ttl(rt, sock: Ref, ttl: u32, _w: Erased) -> Obj {
        uv_status(unsafe { uv_udp_set_ttl(socket(sock.raw()).uv, ttl as i32) })
    }
}
crate::prim! {
    /// `Socket.setMembership (socket multicastAddr : @&) (interfaceAddr : @& Option IPAddr) (membership : UInt8)`.
    pub(crate) fn udp_set_membership(rt, sock: Ref, multicast: Ref, interface: Ref, membership: u8, _w: Erased) -> Obj {
        let m = ip_addr_ntop(multicast.raw());
        let i = (!interface.is_scalar()).then(|| ip_addr_ntop(interface.field(0).raw()));
        let r = unsafe { uv_udp_set_membership(socket(sock.raw()).uv, m.as_ptr(), i.as_ref().map_or(std::ptr::null(), |c| c.as_ptr()), membership as i32) };
        uv_status(r)
    }
}
crate::prim! {
    /// `Socket.setMulticastInterface (socket interfaceAddr : @&)`.
    pub(crate) fn udp_set_multicast_interface(rt, sock: Ref, interface: Ref, _w: Erased) -> Obj {
        let i = ip_addr_ntop(interface.raw());
        uv_status(unsafe { uv_udp_set_multicast_interface(socket(sock.raw()).uv, i.as_ptr()) })
    }
}
