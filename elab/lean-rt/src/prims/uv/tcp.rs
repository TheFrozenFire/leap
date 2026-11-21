//! `Std.Internal.UV.TCP.Socket`: Lean's `runtime/uv/tcp.cpp`. Each operation in progress (a connection, a send, a
//! receive, an accept, a shutdown) holds a reference to the socket and resolves the promise it returned.
use super::addr::{of_sockaddr, to_sockaddr};
use super::ffi::*;
use super::{alloc_handle, alloc_req, except_error, except_ok, free_handle, handle_object, in_callback, resolve_with_code, uv_error, uv_fail, uv_loop, uv_status};
use crate::interp::{Host, R};
use crate::obj::*;
use crate::prims::io::{fail, ok, some, unit};
use crate::prims::sys::{new_promise, resolve};
use crate::typed::Erased;
use libc::{sockaddr, sockaddr_storage};

pub const K_TCP: usize = 203;

pub(crate) struct Socket {
    uv: *mut uv_handle_t,
    /// The promises of the accept, receive and shutdown in progress (owned), or null.
    accept: O,
    read: O,
    shutdown: O,
    /// The buffer of the receive in progress (owned), or null.
    bytes: O,
    /// The socket an accept in progress accepts into (owned), or null.
    client: O,
    shutdown_requested: bool,
}

unsafe fn finalize(data: usize) {
    let s = unsafe { Box::from_raw(data as *mut Socket) };
    assert!(s.accept.is_null() && s.read.is_null() && s.shutdown.is_null() && s.bytes.is_null(), "a TCP socket released with an operation in progress");
    unsafe { uv_close(s.uv, Some(free_handle)) };
}

pub(crate) fn socket<'a>(o: O) -> &'a mut Socket {
    unsafe { &mut *(external_data(o) as *mut Socket) }
}

/// A new socket object, or the libuv error.
fn new_socket() -> Result<O, i32> {
    let uv = alloc_handle(UV_TCP);
    let r = unsafe { uv_tcp_init(uv_loop(), uv) };
    if r != 0 {
        unsafe { libc::free(uv) };
        return Err(r);
    }
    let null = std::ptr::null_mut();
    let s = Box::new(Socket { uv, accept: null, read: null, shutdown: null, bytes: null, client: null, shutdown_requested: false });
    let obj = unsafe { alloc_external_owned(K_TCP, Box::into_raw(s) as usize, finalize) };
    unsafe { uv_handle_set_data(uv, obj as *mut _) };
    Ok(obj)
}

/// `IO.Error.otherError code details`.
fn other_error(code: i32, details: &str) -> O {
    unsafe {
        let e = alloc_ctor(1, 1, 4);
        ctor_set(e, 0, mk_string(details));
        *(ctor_scalar(e, 1, 0) as *mut u32) = code as u32;
        e
    }
}

crate::prim! {
    /// `Socket.new`.
    pub(crate) fn tcp_new(rt, _w: Erased) -> Obj {
        match new_socket() {
            Ok(o) => ok(o),
            Err(r) => uv_fail(r),
        }
    }
}

/// A request's promise and the socket it holds (both owned).
struct Pending {
    promise: O,
    socket: O,
}
extern "C" fn on_connect<H: Host>(req: *mut uv_req_t, status: i32) {
    let p = unsafe { Box::from_raw(uv_req_get_data(req) as *mut Pending) };
    unsafe { libc::free(req) };
    in_callback::<H>(|rt| resolve_with_code(rt, p.promise, status));
    dec(p.socket);
    dec(p.promise);
}
crate::prim! {
    /// `Socket.connect (socket addr : @&)`: the promise of the connection.
    pub(crate) fn tcp_connect(rt, sock: Ref, addr: Ref, _w: Erased) -> Obj {
        let s = socket(sock.raw());
        let sa = to_sockaddr(addr.raw());
        let req = alloc_req(UV_CONNECT);
        let promise = new_promise(rt);
        let data = Box::into_raw(Box::new(Pending { promise, socket: sock.raw() }));
        unsafe { uv_req_set_data(req, data as *mut _) };
        inc(sock.raw());
        inc(promise);
        let r = unsafe { uv_tcp_connect(req, s.uv, &sa as *const sockaddr_storage as *const sockaddr, on_connect::<H>) };
        if r < 0 {
            drop(unsafe { Box::from_raw(data) });
            dec(promise);
            dec(promise);
            dec(sock.raw());
            unsafe { libc::free(req) };
            return uv_fail(r);
        }
        ok(promise)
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
    dec(d.data);
    dec(d.socket);
}
/// The buffers of an `Array ByteArray`.
pub(crate) fn buffers(data: O) -> Vec<uv_buf_t> {
    (0..unsafe { array_size(data) }).map(|i| unsafe {
        let b = array_get(data, i);
        uv_buf_t { base: sarray_data(b) as *mut _, len: array_size(b) }
    }).collect()
}
crate::prim! {
    /// `Socket.send (socket : @&) (data : Array ByteArray)`: the promise of the write.
    pub(crate) fn tcp_send(rt, sock: Ref, data: Obj, _w: Erased) -> Obj {
        let s = socket(sock.raw());
        if data.borrow().array_size() == 0 {
            drop(data);
            let promise = new_promise(rt);
            resolve_with_code(rt, promise, 0)?;
            return ok(promise);
        }
        let data = data.into_raw();
        let bufs = buffers(data);
        let req = alloc_req(UV_WRITE);
        let promise = new_promise(rt);
        let n = bufs.len() as u32;
        let d = Box::into_raw(Box::new(Send { promise, data, socket: sock.raw(), bufs }));
        unsafe { uv_req_set_data(req, d as *mut _) };
        inc(promise);
        inc(sock.raw());
        let r = unsafe { uv_write(req, s.uv, (*d).bufs.as_ptr(), n, on_send::<H>) };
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
extern "C" fn on_recv<H: Host>(stream: *mut uv_stream_t, nread: isize, _buf: *const uv_buf_t) {
    unsafe { uv_read_stop(stream) };
    let obj = handle_object(stream);
    let s = socket(obj);
    let (promise, bytes) = (s.read, s.bytes);
    s.read = std::ptr::null_mut();
    s.bytes = std::ptr::null_mut();
    in_callback::<H>(|rt| {
        let v = if nread >= 0 {
            unsafe { set_array_size(bytes, nread as usize) };
            except_ok(some(bytes))
        } else {
            dec(bytes);
            if nread as i32 == UV_EOF { except_ok(bx(0)) } else { except_error(uv_error(nread as i32)) }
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
    /// `Socket.recv? (socket : @&) (size : UInt64)`: the promise of at most `size` bytes, `none` at the end.
    pub(crate) fn tcp_recv(rt, sock: Ref, size: u64, _w: Erased) -> Obj {
        let s = socket(sock.raw());
        if !s.read.is_null() {
            return already();
        }
        let bytes = unsafe { alloc_sarray(1, 0, size as usize) };
        let promise = new_promise(rt);
        s.bytes = bytes;
        s.read = promise;
        inc(sock.raw());
        inc(promise);
        let r = unsafe { uv_read_start(s.uv, alloc_recv, on_recv::<H>) };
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
extern "C" fn on_readable<H: Host>(stream: *mut uv_stream_t, nread: isize, _buf: *const uv_buf_t) {
    unsafe { uv_read_stop(stream) };
    let obj = handle_object(stream);
    let s = socket(obj);
    let promise = s.read;
    s.read = std::ptr::null_mut();
    in_callback::<H>(|rt| {
        let n = nread as i32;
        let v = if n == UV_ENOBUFS { except_ok(bx(1)) } else if n == UV_EOF { except_ok(bx(0)) } else { except_error(uv_error(n)) };
        resolve(rt, promise, v)
    });
    dec(promise);
    dec(obj);
}
crate::prim! {
    /// `Socket.waitReadable (socket : @&)`: the promise of whether data can be read (`false` at the end).
    pub(crate) fn tcp_wait_readable(rt, sock: Ref, _w: Erased) -> Obj {
        let s = socket(sock.raw());
        if !s.read.is_null() {
            return already();
        }
        let promise = new_promise(rt);
        s.read = promise;
        inc(sock.raw());
        inc(promise);
        let r = unsafe { uv_read_start(s.uv, alloc_none, on_readable::<H>) };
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
    pub(crate) fn tcp_cancel_recv(rt, sock: Ref, _w: Erased) -> Obj {
        let s = socket(sock.raw());
        if s.read.is_null() {
            return unit();
        }
        unsafe { uv_read_stop(s.uv) };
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
    pub(crate) fn tcp_bind(rt, sock: Ref, addr: Ref, _w: Erased) -> Obj {
        let sa = to_sockaddr(addr.raw());
        uv_status(unsafe { uv_tcp_bind(socket(sock.raw()).uv, &sa as *const _ as *const sockaddr, 0) })
    }
}

extern "C" fn on_connection<H: Host>(stream: *mut uv_stream_t, status: i32) {
    let obj = handle_object(stream);
    let s = socket(obj);
    if s.accept.is_null() {
        return;
    }
    let promise = s.accept;
    s.accept = std::ptr::null_mut();
    let client = s.client;
    s.client = std::ptr::null_mut();
    in_callback::<H>(|rt| {
        if status < 0 {
            dec(client);
            return resolve_with_code(rt, promise, status);
        }
        let r = unsafe { uv_accept(s.uv, socket(client).uv) };
        if r < 0 {
            dec(client);
            return resolve_with_code(rt, promise, r);
        }
        resolve(rt, promise, except_ok(client))
    });
    dec(promise);
    dec(obj);
}
crate::prim! {
    /// `Socket.listen (socket : @&) (backlog : Int32)`.
    pub(crate) fn tcp_listen(rt, sock: Ref, backlog: u32, _w: Erased) -> Obj {
        uv_status(unsafe { uv_listen(socket(sock.raw()).uv, backlog as i32, on_connection::<H>) })
    }
}
/// A new socket with a connection accepted from `s`: `Ok(Some)`, `Ok(None)` when none waits, or the libuv error.
fn accept_now(s: &Socket) -> Result<Option<O>, i32> {
    let client = new_socket()?;
    let r = unsafe { uv_accept(s.uv, socket(client).uv) };
    if r >= 0 {
        return Ok(Some(client));
    }
    dec(client);
    if r == UV_EAGAIN { Ok(None) } else { Err(r) }
}
crate::prim! {
    /// `Socket.accept (socket : @&)`: the promise of the next connection.
    pub(crate) fn tcp_accept(rt, sock: Ref, _w: Erased) -> Obj {
        let s = socket(sock.raw());
        if !s.accept.is_null() {
            return already();
        }
        let promise = new_promise(rt);
        let client = match new_socket() {
            Ok(c) => c,
            Err(r) => {
                resolve_with_code(rt, promise, r)?;
                return ok(promise);
            }
        };
        let r = unsafe { uv_accept(s.uv, socket(client).uv) };
        if r >= 0 {
            resolve(rt, promise, except_ok(client))?;
        } else if r != UV_EAGAIN {
            dec(client);
            resolve_with_code(rt, promise, r)?;
        } else {
            inc(sock.raw());
            inc(promise);
            s.accept = promise;
            s.client = client;
        }
        ok(promise)
    }
}
crate::prim! {
    /// `Socket.tryAccept (socket : @&)`: a connection waiting, if any.
    pub(crate) fn tcp_try_accept(rt, sock: Ref, _w: Erased) -> Obj {
        let s = socket(sock.raw());
        if !s.accept.is_null() {
            return already();
        }
        match accept_now(s) {
            Ok(Some(c)) => ok(except_ok(some(c))),
            Ok(None) => ok(except_ok(bx(0))),
            Err(r) => uv_fail(r),
        }
    }
}
crate::prim! {
    /// `Socket.cancelAccept (socket : @&)`: the accept in progress stops, its promise dropped.
    pub(crate) fn tcp_cancel_accept(rt, sock: Ref, _w: Erased) -> Obj {
        let s = socket(sock.raw());
        if s.accept.is_null() {
            return unit();
        }
        dec(s.accept);
        s.accept = std::ptr::null_mut();
        if !s.client.is_null() {
            dec(s.client);
            s.client = std::ptr::null_mut();
        }
        dec(sock.raw());
        unit()
    }
}

extern "C" fn on_shutdown<H: Host>(req: *mut uv_req_t, status: i32) {
    let obj = unsafe { uv_req_get_data(req) } as O;
    unsafe { libc::free(req) };
    let s = socket(obj);
    let promise = s.shutdown;
    s.shutdown = std::ptr::null_mut();
    in_callback::<H>(|rt| resolve_with_code(rt, promise, status));
    dec(promise);
    dec(obj);
}
crate::prim! {
    /// `Socket.shutdown (socket : @&)`: the promise of the write side's end.
    pub(crate) fn tcp_shutdown(rt, sock: Ref, _w: Erased) -> Obj {
        let s = socket(sock.raw());
        if s.shutdown_requested {
            return fail(other_error(libc::EALREADY, "shutdown already requested"));
        }
        let req = alloc_req(UV_SHUTDOWN);
        unsafe { uv_req_set_data(req, sock.raw() as *mut _) };
        let promise = new_promise(rt);
        s.shutdown = promise;
        inc(promise);
        inc(sock.raw());
        let r = unsafe { uv_shutdown(req, s.uv, on_shutdown::<H>) };
        if r < 0 {
            unsafe { libc::free(req) };
            s.shutdown = std::ptr::null_mut();
            dec(promise);
            dec(promise);
            dec(sock.raw());
            return uv_fail(r);
        }
        s.shutdown_requested = true;
        ok(promise)
    }
}
/// The address libuv's `name` query gives for handle `h`.
pub(crate) fn name_of(h: *mut uv_handle_t, name: unsafe extern "C" fn(*const uv_handle_t, *mut sockaddr, *mut i32) -> i32) -> R<Obj> {
    let mut sa: sockaddr_storage = unsafe { std::mem::zeroed() };
    let mut len = std::mem::size_of::<sockaddr_storage>() as i32;
    let r = unsafe { name(h, &mut sa as *mut _ as *mut sockaddr, &mut len) };
    if r < 0 { uv_fail(r) } else { ok(of_sockaddr(&sa as *const _ as *const sockaddr)) }
}
crate::prim! {
    pub(crate) fn tcp_getpeername(rt, sock: Ref, _w: Erased) -> Obj {
        name_of(socket(sock.raw()).uv, uv_tcp_getpeername)
    }
}
crate::prim! {
    pub(crate) fn tcp_getsockname(rt, sock: Ref, _w: Erased) -> Obj {
        name_of(socket(sock.raw()).uv, uv_tcp_getsockname)
    }
}
crate::prim! {
    pub(crate) fn tcp_nodelay(rt, sock: Ref, _w: Erased) -> Obj {
        uv_status(unsafe { uv_tcp_nodelay(socket(sock.raw()).uv, 1) })
    }
}
crate::prim! {
    /// `Socket.keepAlive (socket : @&) (enable : Int8) (delay : UInt32)`.
    pub(crate) fn tcp_keepalive(rt, sock: Ref, enable: u8, delay: u32, _w: Erased) -> Obj {
        uv_status(unsafe { uv_tcp_keepalive(socket(sock.raw()).uv, enable as i8 as i32, delay) })
    }
}
