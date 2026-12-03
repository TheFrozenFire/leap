//! `Std.Internal.UV.UDP.Socket`: Lean's `runtime/uv/udp.cpp`.
use super::addr::{ip_addr_ntop, of_sockaddr, to_sockaddr};
use super::ffi::*;
use super::tcp::{buffers, name_of};
use super::{Handle, UvState, alloc_handle, alloc_req, except_error, except_ok, handle_ref, in_callback, new_handle, ok_value, resolve_with_code,
    set_req_data, take_req_data, uv_error, uv_fail, uv_loop, uv_status};
use crate::containers::ByteArray;
use crate::interp::{Host, R};
use crate::obj::*;
use crate::prims::io::unit;
use crate::tasks::{Promise, new_promise, resolve};
use crate::typed::Erased;
use crate::view::{Array, Opt};
use libc::{sockaddr, sockaddr_storage};
use std::cell::Cell;

pub const K_UDP: usize = 204;
/// `UV_UDP_REUSEADDR`.
const REUSEADDR: u32 = 4;

/// A socket object.
type SocketObj = Obj<Handle<Socket>>;

pub(crate) struct Socket {
    uv: *mut uv_handle_t,
    /// The promise and buffer of the receive in progress, if any.
    read: Cell<Option<Obj<Promise>>>,
    bytes: Cell<Option<Vec<u8>>>,
    /// The socket itself while a receive is in progress: the loop keeps it alive.
    reading: Cell<Option<SocketObj>>,
}

impl UvState for Socket {
    const KIND: usize = K_UDP;
    fn handle(&self) -> *mut uv_handle_t { self.uv }
}

impl Socket {
    fn receiving(&self) -> bool {
        let p = self.read.take();
        let r = p.is_some();
        self.read.set(p);
        r
    }
}

crate::prim! {
    /// `Socket.new`.
    pub(crate) fn udp_new(rt, _w: Erased) -> Obj {
        let uv = alloc_handle(UV_UDP);
        // SAFETY: fresh handle memory, initialized on the thread's loop.
        let r = unsafe { uv_udp_init(uv_loop(), uv) };
        if r != 0 {
            // SAFETY: the handle was not initialized, so its memory is ours to free.
            unsafe { libc::free(uv) };
            return uv_fail(r);
        }
        ok_value(new_handle(Socket { uv, read: Cell::new(None), bytes: Cell::new(None), reading: Cell::new(None) }))
    }
}
crate::prim! {
    pub(crate) fn udp_bind(rt, sock: Ref<Handle<Socket>>, addr: Ref, _w: Erased) -> Obj {
        let sa = to_sockaddr(addr);
        // SAFETY: the socket's handle and a socket address libuv reads.
        uv_status(unsafe { uv_udp_bind(sock.state().uv, &sa as *const _ as *const sockaddr, REUSEADDR) })
    }
}
crate::prim! {
    pub(crate) fn udp_connect(rt, sock: Ref<Handle<Socket>>, addr: Ref, _w: Erased) -> Obj {
        let sa = to_sockaddr(addr);
        // SAFETY: the socket's handle and a socket address libuv reads.
        uv_status(unsafe { uv_udp_connect(sock.state().uv, &sa as *const _ as *const sockaddr) })
    }
}

/// A send's promise, data, socket and buffers.
struct Send {
    promise: Obj<Promise>,
    _data: Obj<Array<ByteArray>>,
    _socket: SocketObj,
    bufs: Vec<uv_buf_t>,
}
extern "C" fn on_send<H: Host>(req: *mut uv_req_t, status: i32) {
    // SAFETY: `udp_send` gave the request its data; the request is freed once.
    let d: Send = unsafe { take_req_data(req) };
    unsafe { libc::free(req) };
    in_callback::<H>(|rt| resolve_with_code(rt, d.promise.borrow(), status));
}
crate::prim! {
    /// `Socket.send (socket : @&) (data : Array ByteArray) (addr : @& Option SocketAddress)`: the promise of the send.
    pub(crate) fn udp_send(rt, sock: Ref<Handle<Socket>>, data: Obj<Array<ByteArray>>, addr: Ref<Opt<Any>>, _w: Erased) -> Obj {
        let s = sock.state();
        let promise = new_promise(rt);
        if data.borrow().is_empty() {
            resolve_with_code(rt, promise.borrow(), 0)?;
            return ok_value(promise);
        }
        let bufs = buffers(data.borrow());
        let (base, n) = (bufs.as_ptr(), bufs.len() as u32);
        let req = alloc_req(UV_UDP_SEND);
        // SAFETY: a fresh request; the buffers' memory stays where it is when the vector moves into the request.
        unsafe { set_req_data(req, Send { promise: promise.clone(), _data: data, _socket: sock.to_owned(), bufs }) };
        let sa = addr.get().map(to_sockaddr);
        let sa_ptr = sa.as_ref().map_or(std::ptr::null(), |a| a as *const sockaddr_storage as *const sockaddr);
        // SAFETY: the request, the socket's handle, the buffers the request owns and the optional destination.
        let r = unsafe { uv_udp_send(req, s.uv, base, n, sa_ptr, on_send::<H>) };
        if r < 0 {
            // SAFETY: the request's data, which no callback takes, and the request.
            unsafe {
                drop(take_req_data::<Send>(req));
                libc::free(req);
            }
            return uv_fail(r);
        }
        ok_value(promise)
    }
}

extern "C" fn alloc_recv(h: *mut uv_handle_t, _suggested: usize, buf: *mut uv_buf_t) {
    let s = handle_ref::<Socket>(h).state();
    let mut bytes = s.bytes.take().expect("a receive's buffer");
    // SAFETY: libuv's buffer descriptor; the vector's memory stays where it is while the socket holds it.
    unsafe {
        (*buf).base = bytes.as_mut_ptr() as *mut _;
        (*buf).len = bytes.capacity();
    }
    s.bytes.set(Some(bytes));
}
extern "C" fn on_recv<H: Host>(h: *mut uv_handle_t, nread: isize, _buf: *const uv_buf_t, addr: *const sockaddr, _flags: u32) {
    // SAFETY: the socket's handle, receiving.
    unsafe { uv_udp_recv_stop(h) };
    let s = handle_ref::<Socket>(h).state();
    let (promise, bytes, keep) = (s.read.take(), s.bytes.take(), s.reading.take());
    in_callback::<H>(|rt| {
        let v = if nread >= 0 {
            let mut bytes = bytes.expect("a receive's buffer");
            // SAFETY: libuv filled the first `nread` bytes of the buffer it was given.
            unsafe { bytes.set_len(nread as usize) };
            // SAFETY: a sender's address libuv gives, of the family it names.
            let from = if addr.is_null() { Obj::<Opt<Any>>::none() } else { Obj::some(unsafe { of_sockaddr(addr) }) };
            except_ok(Obj::ctor(0, [Obj::<ByteArray>::of_slice(&bytes).erase(), from.erase()], 0))
        } else {
            except_error(uv_error(nread as i32))
        };
        resolve(rt, promise.expect("a receive's promise").borrow(), v)
    });
    drop(keep);
}
/// The error of a receive while another is in progress.
fn already() -> R<Obj> {
    uv_fail(-libc::EALREADY)
}
crate::prim! {
    /// `Socket.recv (socket : @&) (size : UInt64)`: the promise of a datagram of at most `size` bytes and its sender.
    pub(crate) fn udp_recv(rt, sock: Ref<Handle<Socket>>, size: u64, _w: Erased) -> Obj {
        let s = sock.state();
        if s.receiving() {
            return already();
        }
        let promise = new_promise(rt);
        s.bytes.set(Some(Vec::with_capacity(size as usize)));
        s.read.set(Some(promise.clone()));
        s.reading.set(Some(sock.to_owned()));
        // SAFETY: the socket's handle, with callbacks that find their buffer and promise in the socket.
        let r = unsafe { uv_udp_recv_start(s.uv, alloc_recv, on_recv::<H>) };
        if r < 0 {
            drop((s.bytes.take(), s.read.take(), s.reading.take()));
            return uv_fail(r);
        }
        ok_value(promise)
    }
}
extern "C" fn alloc_none(_h: *mut uv_handle_t, _suggested: usize, buf: *mut uv_buf_t) {
    // SAFETY: libuv's buffer descriptor.
    unsafe {
        (*buf).base = std::ptr::null_mut();
        (*buf).len = 0;
    }
}
extern "C" fn on_readable<H: Host>(h: *mut uv_handle_t, nread: isize, _buf: *const uv_buf_t, _addr: *const sockaddr, _flags: u32) {
    // SAFETY: the socket's handle, receiving.
    unsafe { uv_udp_recv_stop(h) };
    let s = handle_ref::<Socket>(h).state();
    let (promise, keep) = (s.read.take(), s.reading.take());
    in_callback::<H>(|rt| {
        let promise = promise.expect("a wait's promise");
        let n = nread as i32;
        if n == UV_ENOBUFS {
            resolve(rt, promise.borrow(), except_ok(Obj::scalar(0)))
        } else if n < 0 {
            resolve(rt, promise.borrow(), except_error(uv_error(n)))
        } else {
            Ok(())
        }
    });
    drop(keep);
}
crate::prim! {
    /// `Socket.waitReadable (socket : @&)`: the promise that a datagram waits.
    pub(crate) fn udp_wait_readable(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        let s = sock.state();
        if s.receiving() {
            return already();
        }
        let promise = new_promise(rt);
        s.read.set(Some(promise.clone()));
        s.reading.set(Some(sock.to_owned()));
        // SAFETY: the socket's handle, with callbacks that read nothing.
        let r = unsafe { uv_udp_recv_start(s.uv, alloc_none, on_readable::<H>) };
        if r < 0 {
            drop((s.read.take(), s.reading.take()));
            return uv_fail(r);
        }
        ok_value(promise)
    }
}
crate::prim! {
    /// `Socket.cancelRecv (socket : @&)`: the receive in progress stops, its promise dropped.
    pub(crate) fn udp_cancel_recv(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        let s = sock.state();
        if !s.receiving() {
            return unit();
        }
        // SAFETY: the socket's handle, receiving.
        unsafe { uv_udp_recv_stop(s.uv) };
        drop((s.read.take(), s.bytes.take(), s.reading.take()));
        unit()
    }
}
crate::prim! {
    pub(crate) fn udp_getpeername(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        name_of(sock.state().uv, uv_udp_getpeername)
    }
}
crate::prim! {
    pub(crate) fn udp_getsockname(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        name_of(sock.state().uv, uv_udp_getsockname)
    }
}
crate::prim! {
    pub(crate) fn udp_set_broadcast(rt, sock: Ref<Handle<Socket>>, on: u8, _w: Erased) -> Obj {
        // SAFETY: the socket's handle.
        uv_status(unsafe { uv_udp_set_broadcast(sock.state().uv, on as i32) })
    }
}
crate::prim! {
    pub(crate) fn udp_set_multicast_loop(rt, sock: Ref<Handle<Socket>>, on: u8, _w: Erased) -> Obj {
        // SAFETY: the socket's handle.
        uv_status(unsafe { uv_udp_set_multicast_loop(sock.state().uv, on as i32) })
    }
}
crate::prim! {
    pub(crate) fn udp_set_multicast_ttl(rt, sock: Ref<Handle<Socket>>, ttl: u32, _w: Erased) -> Obj {
        // SAFETY: the socket's handle.
        uv_status(unsafe { uv_udp_set_multicast_ttl(sock.state().uv, ttl as i32) })
    }
}
crate::prim! {
    pub(crate) fn udp_set_ttl(rt, sock: Ref<Handle<Socket>>, ttl: u32, _w: Erased) -> Obj {
        // SAFETY: the socket's handle.
        uv_status(unsafe { uv_udp_set_ttl(sock.state().uv, ttl as i32) })
    }
}
crate::prim! {
    /// `Socket.setMembership (socket multicastAddr : @&) (interfaceAddr : @& Option IPAddr) (membership : UInt8)`.
    pub(crate) fn udp_set_membership(rt, sock: Ref<Handle<Socket>>, multicast: Ref, interface: Ref<Opt<Any>>, membership: u8, _w: Erased) -> Obj {
        let m = ip_addr_ntop(multicast);
        let i = interface.get().map(ip_addr_ntop);
        // SAFETY: the socket's handle and NUL-terminated address texts.
        let r = unsafe { uv_udp_set_membership(sock.state().uv, m.as_ptr(), i.as_ref().map_or(std::ptr::null(), |c| c.as_ptr()), membership as i32) };
        uv_status(r)
    }
}
crate::prim! {
    /// `Socket.setMulticastInterface (socket interfaceAddr : @&)`.
    pub(crate) fn udp_set_multicast_interface(rt, sock: Ref<Handle<Socket>>, interface: Ref, _w: Erased) -> Obj {
        let i = ip_addr_ntop(interface);
        // SAFETY: the socket's handle and a NUL-terminated address text.
        uv_status(unsafe { uv_udp_set_multicast_interface(sock.state().uv, i.as_ptr()) })
    }
}
