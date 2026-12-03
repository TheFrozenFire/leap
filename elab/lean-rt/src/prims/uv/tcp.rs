//! `Std.Internal.UV.TCP.Socket`: Lean's `runtime/uv/tcp.cpp`. Each operation in progress (a connection, a send, a
//! receive, an accept, a shutdown) holds a reference to the socket and resolves the promise it returned.
use super::addr::{of_sockaddr, to_sockaddr};
use super::ffi::*;
use super::{Handle, UvState, alloc_handle, alloc_req, except_error, except_ok, handle_ref, in_callback, new_handle, ok_value, resolve_with_code,
    set_req_data, take_req_data, uv_error, uv_fail, uv_loop, uv_status};
use crate::containers::ByteArray;
use crate::interp::{Host, R};
use crate::obj::*;
use crate::prims::io::{fail, unit};
use crate::tasks::{Promise, new_promise, resolve};
use crate::typed::Erased;
use crate::view::{Array, Opt};
use libc::{sockaddr, sockaddr_storage};
use std::cell::Cell;

pub const K_TCP: usize = 203;

/// A socket object.
pub(crate) type SocketObj = Obj<Handle<Socket>>;

pub(crate) struct Socket {
    uv: *mut uv_handle_t,
    /// The promises of the accept, receive and shutdown in progress, if any.
    accept: Cell<Option<Obj<Promise>>>,
    read: Cell<Option<Obj<Promise>>>,
    shutdown: Cell<Option<Obj<Promise>>>,
    /// The buffer of the receive in progress, if any.
    bytes: Cell<Option<Vec<u8>>>,
    /// The socket an accept in progress accepts into, if any.
    client: Cell<Option<SocketObj>>,
    /// The socket itself while a receive or an accept is in progress: the loop keeps it alive.
    reading: Cell<Option<SocketObj>>,
    accepting: Cell<Option<SocketObj>>,
    shutdown_requested: Cell<bool>,
}

impl UvState for Socket {
    const KIND: usize = K_TCP;
    fn handle(&self) -> *mut uv_handle_t { self.uv }
}

/// Whether `cell` holds a value.
fn is_set<T>(cell: &Cell<Option<T>>) -> bool {
    let v = cell.take();
    let set = v.is_some();
    cell.set(v);
    set
}

/// A new socket object, or the libuv error.
fn new_socket() -> Result<SocketObj, i32> {
    let uv = alloc_handle(UV_TCP);
    // SAFETY: fresh handle memory, initialized on the thread's loop.
    let r = unsafe { uv_tcp_init(uv_loop(), uv) };
    if r != 0 {
        // SAFETY: the handle was not initialized, so its memory is ours to free.
        unsafe { libc::free(uv) };
        return Err(r);
    }
    Ok(new_handle(Socket { uv, accept: Cell::new(None), read: Cell::new(None), shutdown: Cell::new(None), bytes: Cell::new(None),
        client: Cell::new(None), reading: Cell::new(None), accepting: Cell::new(None), shutdown_requested: Cell::new(false) }))
}

/// `IO.Error.otherError code details`.
fn other_error(code: i32, details: &str) -> Obj {
    let mut e = Obj::ctor(1, [Obj::string(details)], 4);
    e.set_scalar_field(1, 0, code as u32);
    e
}

crate::prim! {
    /// `Socket.new`.
    pub(crate) fn tcp_new(rt, _w: Erased) -> Obj {
        match new_socket() {
            Ok(o) => ok_value(o),
            Err(r) => uv_fail(r),
        }
    }
}

/// A request's promise and the socket it holds.
struct Pending {
    promise: Obj<Promise>,
    _socket: SocketObj,
}
extern "C" fn on_connect<H: Host>(req: *mut uv_req_t, status: i32) {
    // SAFETY: `tcp_connect` gave the request its data; the request is freed once.
    let p: Pending = unsafe { take_req_data(req) };
    unsafe { libc::free(req) };
    in_callback::<H>(|rt| resolve_with_code(rt, p.promise.borrow(), status));
}
crate::prim! {
    /// `Socket.connect (socket addr : @&)`: the promise of the connection.
    pub(crate) fn tcp_connect(rt, sock: Ref<Handle<Socket>>, addr: Ref, _w: Erased) -> Obj {
        let s = sock.state();
        let sa = to_sockaddr(addr);
        let req = alloc_req(UV_CONNECT);
        let promise = new_promise(rt);
        // SAFETY: a fresh request.
        unsafe { set_req_data(req, Pending { promise: promise.clone(), _socket: sock.to_owned() }) };
        // SAFETY: the request, the socket's handle and a socket address libuv reads.
        let r = unsafe { uv_tcp_connect(req, s.uv, &sa as *const sockaddr_storage as *const sockaddr, on_connect::<H>) };
        if r < 0 {
            // SAFETY: the request's data, which no callback takes, and the request.
            unsafe {
                drop(take_req_data::<Pending>(req));
                libc::free(req);
            }
            return uv_fail(r);
        }
        ok_value(promise)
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
    // SAFETY: `tcp_send` gave the request its data; the request is freed once.
    let d: Send = unsafe { take_req_data(req) };
    unsafe { libc::free(req) };
    in_callback::<H>(|rt| resolve_with_code(rt, d.promise.borrow(), status));
}
/// The buffers of an `Array ByteArray`, valid while it lives.
pub(crate) fn buffers(data: Ref<'_, Array<ByteArray>>) -> Vec<uv_buf_t> {
    data.iter().map(|b| {
        let s = b.as_slice();
        uv_buf_t { base: s.as_ptr() as *mut _, len: s.len() }
    }).collect()
}
crate::prim! {
    /// `Socket.send (socket : @&) (data : Array ByteArray)`: the promise of the write.
    pub(crate) fn tcp_send(rt, sock: Ref<Handle<Socket>>, data: Obj<Array<ByteArray>>, _w: Erased) -> Obj {
        let s = sock.state();
        let promise = new_promise(rt);
        if data.borrow().is_empty() {
            resolve_with_code(rt, promise.borrow(), 0)?;
            return ok_value(promise);
        }
        let bufs = buffers(data.borrow());
        let (base, n) = (bufs.as_ptr(), bufs.len() as u32);
        let req = alloc_req(UV_WRITE);
        // SAFETY: a fresh request; the buffers' memory stays where it is when the vector moves into the request.
        unsafe { set_req_data(req, Send { promise: promise.clone(), _data: data, _socket: sock.to_owned(), bufs }) };
        // SAFETY: the request, the socket's handle and the buffers the request owns.
        let r = unsafe { uv_write(req, s.uv, base, n, on_send::<H>) };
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
extern "C" fn on_recv<H: Host>(stream: *mut uv_stream_t, nread: isize, _buf: *const uv_buf_t) {
    // SAFETY: the socket's stream, reading.
    unsafe { uv_read_stop(stream) };
    let s = handle_ref::<Socket>(stream).state();
    let (promise, bytes, keep) = (s.read.take(), s.bytes.take(), s.reading.take());
    in_callback::<H>(|rt| {
        let v = if nread >= 0 {
            let mut bytes = bytes.expect("a receive's buffer");
            // SAFETY: libuv filled the first `nread` bytes of the buffer it was given.
            unsafe { bytes.set_len(nread as usize) };
            except_ok(Obj::<Opt<ByteArray>>::some(Obj::of_slice(&bytes)).erase())
        } else if nread as i32 == UV_EOF {
            except_ok(Obj::<Opt<ByteArray>>::none().erase())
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
    /// `Socket.recv? (socket : @&) (size : UInt64)`: the promise of at most `size` bytes, `none` at the end.
    pub(crate) fn tcp_recv(rt, sock: Ref<Handle<Socket>>, size: u64, _w: Erased) -> Obj {
        let s = sock.state();
        if is_set(&s.read) {
            return already();
        }
        let promise = new_promise(rt);
        s.bytes.set(Some(Vec::with_capacity(size as usize)));
        s.read.set(Some(promise.clone()));
        s.reading.set(Some(sock.to_owned()));
        // SAFETY: the socket's stream, with callbacks that find their buffer and promise in the socket.
        let r = unsafe { uv_read_start(s.uv, alloc_recv, on_recv::<H>) };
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
extern "C" fn on_readable<H: Host>(stream: *mut uv_stream_t, nread: isize, _buf: *const uv_buf_t) {
    // SAFETY: the socket's stream, reading.
    unsafe { uv_read_stop(stream) };
    let s = handle_ref::<Socket>(stream).state();
    let (promise, keep) = (s.read.take(), s.reading.take());
    in_callback::<H>(|rt| {
        let n = nread as i32;
        let v = if n == UV_ENOBUFS { except_ok(Obj::scalar(1)) } else if n == UV_EOF { except_ok(Obj::scalar(0)) } else { except_error(uv_error(n)) };
        resolve(rt, promise.expect("a wait's promise").borrow(), v)
    });
    drop(keep);
}
crate::prim! {
    /// `Socket.waitReadable (socket : @&)`: the promise of whether data can be read (`false` at the end).
    pub(crate) fn tcp_wait_readable(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        let s = sock.state();
        if is_set(&s.read) {
            return already();
        }
        let promise = new_promise(rt);
        s.read.set(Some(promise.clone()));
        s.reading.set(Some(sock.to_owned()));
        // SAFETY: the socket's stream, with callbacks that read nothing.
        let r = unsafe { uv_read_start(s.uv, alloc_none, on_readable::<H>) };
        if r < 0 {
            drop((s.read.take(), s.reading.take()));
            return uv_fail(r);
        }
        ok_value(promise)
    }
}
crate::prim! {
    /// `Socket.cancelRecv (socket : @&)`: the receive in progress stops, its promise dropped.
    pub(crate) fn tcp_cancel_recv(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        let s = sock.state();
        if !is_set(&s.read) {
            return unit();
        }
        // SAFETY: the socket's stream, reading.
        unsafe { uv_read_stop(s.uv) };
        drop((s.read.take(), s.bytes.take(), s.reading.take()));
        unit()
    }
}
crate::prim! {
    pub(crate) fn tcp_bind(rt, sock: Ref<Handle<Socket>>, addr: Ref, _w: Erased) -> Obj {
        let sa = to_sockaddr(addr);
        // SAFETY: the socket's handle and a socket address libuv reads.
        uv_status(unsafe { uv_tcp_bind(sock.state().uv, &sa as *const _ as *const sockaddr, 0) })
    }
}

extern "C" fn on_connection<H: Host>(stream: *mut uv_stream_t, status: i32) {
    let s = handle_ref::<Socket>(stream).state();
    let Some(promise) = s.accept.take() else { return };
    let (client, keep) = (s.client.take().expect("an accept's socket"), s.accepting.take());
    in_callback::<H>(|rt| {
        if status < 0 {
            return resolve_with_code(rt, promise.borrow(), status);
        }
        // SAFETY: the listening socket's handle and the fresh one accepting its connection.
        let r = unsafe { uv_accept(s.uv, client.borrow().state().uv) };
        if r < 0 {
            return resolve_with_code(rt, promise.borrow(), r);
        }
        resolve(rt, promise.borrow(), except_ok(client.erase()))
    });
    drop(keep);
}
crate::prim! {
    /// `Socket.listen (socket : @&) (backlog : Int32)`.
    pub(crate) fn tcp_listen(rt, sock: Ref<Handle<Socket>>, backlog: u32, _w: Erased) -> Obj {
        // SAFETY: the socket's handle, with a callback that finds its accept in the socket.
        uv_status(unsafe { uv_listen(sock.state().uv, backlog as i32, on_connection::<H>) })
    }
}
/// A new socket with a connection accepted from `s`: `Ok(Some)`, `Ok(None)` when none waits, or the libuv error.
fn accept_now(s: &Socket) -> Result<Option<SocketObj>, i32> {
    let client = new_socket()?;
    // SAFETY: the listening socket's handle and the fresh one accepting its connection.
    let r = unsafe { uv_accept(s.uv, client.borrow().state().uv) };
    if r >= 0 {
        return Ok(Some(client));
    }
    if r == UV_EAGAIN { Ok(None) } else { Err(r) }
}
crate::prim! {
    /// `Socket.accept (socket : @&)`: the promise of the next connection.
    pub(crate) fn tcp_accept(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        let s = sock.state();
        if is_set(&s.accept) {
            return already();
        }
        let promise = new_promise(rt);
        let client = match new_socket() {
            Ok(c) => c,
            Err(r) => {
                resolve_with_code(rt, promise.borrow(), r)?;
                return ok_value(promise);
            }
        };
        // SAFETY: the listening socket's handle and the fresh one accepting its connection.
        let r = unsafe { uv_accept(s.uv, client.borrow().state().uv) };
        if r >= 0 {
            resolve(rt, promise.borrow(), except_ok(client.erase()))?;
        } else if r != UV_EAGAIN {
            resolve_with_code(rt, promise.borrow(), r)?;
        } else {
            s.accepting.set(Some(sock.to_owned()));
            s.accept.set(Some(promise.clone()));
            s.client.set(Some(client));
        }
        ok_value(promise)
    }
}
crate::prim! {
    /// `Socket.tryAccept (socket : @&)`: a connection waiting, if any.
    pub(crate) fn tcp_try_accept(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        let s = sock.state();
        if is_set(&s.accept) {
            return already();
        }
        match accept_now(s) {
            Ok(c) => ok_value(except_ok(match c {
                Some(c) => Obj::<Opt<Handle<Socket>>>::some(c).erase(),
                None => Obj::<Opt<Handle<Socket>>>::none().erase(),
            })),
            Err(r) => uv_fail(r),
        }
    }
}
crate::prim! {
    /// `Socket.cancelAccept (socket : @&)`: the accept in progress stops, its promise dropped.
    pub(crate) fn tcp_cancel_accept(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        let s = sock.state();
        if !is_set(&s.accept) {
            return unit();
        }
        drop((s.accept.take(), s.client.take(), s.accepting.take()));
        unit()
    }
}

extern "C" fn on_shutdown<H: Host>(req: *mut uv_req_t, status: i32) {
    // SAFETY: `tcp_shutdown` gave the request its socket; the request is freed once.
    let sock: SocketObj = unsafe { take_req_data(req) };
    unsafe { libc::free(req) };
    let promise = sock.borrow().state().shutdown.take().expect("a shutdown's promise");
    in_callback::<H>(|rt| resolve_with_code(rt, promise.borrow(), status));
}
crate::prim! {
    /// `Socket.shutdown (socket : @&)`: the promise of the write side's end.
    pub(crate) fn tcp_shutdown(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        let s = sock.state();
        if s.shutdown_requested.get() {
            return fail(other_error(libc::EALREADY, "shutdown already requested").into_raw());
        }
        let req = alloc_req(UV_SHUTDOWN);
        // SAFETY: a fresh request.
        unsafe { set_req_data(req, sock.to_owned()) };
        let promise = new_promise(rt);
        s.shutdown.set(Some(promise.clone()));
        // SAFETY: the request and the socket's handle.
        let r = unsafe { uv_shutdown(req, s.uv, on_shutdown::<H>) };
        if r < 0 {
            // SAFETY: the request's data, which no callback takes, and the request.
            unsafe {
                drop(take_req_data::<SocketObj>(req));
                libc::free(req);
            }
            drop(s.shutdown.take());
            return uv_fail(r);
        }
        s.shutdown_requested.set(true);
        ok_value(promise)
    }
}
/// The address libuv's `name` query gives for handle `h`.
pub(crate) fn name_of(h: *mut uv_handle_t, name: unsafe extern "C" fn(*const uv_handle_t, *mut sockaddr, *mut i32) -> i32) -> R<Obj> {
    // SAFETY: an all-zero `sockaddr_storage` is valid.
    let mut sa: sockaddr_storage = unsafe { std::mem::zeroed() };
    let mut len = std::mem::size_of::<sockaddr_storage>() as i32;
    // SAFETY: a live handle and storage large enough for any socket address.
    let r = unsafe { name(h, &mut sa as *mut _ as *mut sockaddr, &mut len) };
    // SAFETY: libuv wrote a socket address of the family it names.
    if r < 0 { uv_fail(r) } else { ok_value(unsafe { of_sockaddr(&sa as *const _ as *const sockaddr) }) }
}
crate::prim! {
    pub(crate) fn tcp_getpeername(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        name_of(sock.state().uv, uv_tcp_getpeername)
    }
}
crate::prim! {
    pub(crate) fn tcp_getsockname(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        name_of(sock.state().uv, uv_tcp_getsockname)
    }
}
crate::prim! {
    pub(crate) fn tcp_nodelay(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        // SAFETY: the socket's handle.
        uv_status(unsafe { uv_tcp_nodelay(sock.state().uv, 1) })
    }
}
crate::prim! {
    /// `Socket.keepAlive (socket : @&) (enable : Int8) (delay : UInt32)`.
    pub(crate) fn tcp_keepalive(rt, sock: Ref<Handle<Socket>>, enable: u8, delay: u32, _w: Erased) -> Obj {
        // SAFETY: the socket's handle.
        uv_status(unsafe { uv_tcp_keepalive(sock.state().uv, enable as i8 as i32, delay) })
    }
}
