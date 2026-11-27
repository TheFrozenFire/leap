//! The part of libuv 1.48's interface the runtime uses. Handles and requests are opaque: their memory comes from
//! `malloc` of `uv_handle_size`/`uv_req_size`, their user data through the `get_data`/`set_data` accessors.
#![allow(non_camel_case_types)]
use libc::{addrinfo, c_char, c_int, c_uint, c_void, size_t, sockaddr, sockaddr_in, sockaddr_in6, ssize_t};

pub type uv_loop_t = c_void;
pub type uv_handle_t = c_void;
pub type uv_req_t = c_void;
pub type uv_stream_t = c_void;

// `uv_handle_type`.
pub const UV_TCP: c_int = 12;
pub const UV_ASYNC: i32 = 1;
pub const UV_TIMER: c_int = 13;
pub const UV_UDP: c_int = 15;
pub const UV_SIGNAL: c_int = 16;
// `uv_req_type`.
pub const UV_CONNECT: c_int = 2;
pub const UV_WRITE: c_int = 3;
pub const UV_SHUTDOWN: c_int = 4;
pub const UV_UDP_SEND: c_int = 5;
pub const UV_GETADDRINFO: c_int = 8;
pub const UV_GETNAMEINFO: c_int = 9;
// `uv_run_mode`.
pub const UV_RUN_ONCE: c_int = 1;
pub const UV_RUN_NOWAIT: c_int = 2;
// `uv_loop_option`.
pub const UV_LOOP_BLOCK_SIGNAL: c_int = 0;
pub const UV_METRICS_IDLE_TIME: c_int = 1;
// Error codes beyond the negated `errno` values.
pub const UV_EOF: c_int = -4095;
pub const UV_ENOBUFS: c_int = -libc::ENOBUFS;
pub const UV_EAGAIN: c_int = -libc::EAGAIN;
pub const UV_ECANCELED: c_int = -libc::ECANCELED;
// `uv_udp_flags`.
pub const UV_UDP_PARTIAL: c_uint = 2;
// `uv_membership`.
pub const UV_LEAVE_GROUP: c_int = 0;
pub const UV_JOIN_GROUP: c_int = 1;

#[repr(C)]
pub struct uv_buf_t {
    pub base: *mut c_char,
    pub len: size_t,
}

#[repr(C)]
pub struct uv_cpu_times_s {
    pub user: u64,
    pub nice: u64,
    pub sys: u64,
    pub idle: u64,
    pub irq: u64,
}

#[repr(C)]
pub struct uv_cpu_info_t {
    pub model: *mut c_char,
    pub speed: c_int,
    pub cpu_times: uv_cpu_times_s,
}

#[repr(C)]
pub union uv_sockaddr_in {
    pub v4: sockaddr_in,
    pub v6: sockaddr_in6,
}

#[repr(C)]
pub struct uv_interface_address_t {
    pub name: *mut c_char,
    pub phys_addr: [c_char; 6],
    pub is_internal: c_int,
    pub address: uv_sockaddr_in,
    pub netmask: uv_sockaddr_in,
}

#[repr(C)]
pub struct uv_passwd_t {
    pub username: *mut c_char,
    pub uid: libc::c_ulong,
    pub gid: libc::c_ulong,
    pub shell: *mut c_char,
    pub homedir: *mut c_char,
}

#[repr(C)]
pub struct uv_group_t {
    pub groupname: *mut c_char,
    pub gid: libc::c_ulong,
    pub members: *mut *mut c_char,
}

#[repr(C)]
pub struct uv_utsname_t {
    pub sysname: [c_char; 256],
    pub release: [c_char; 256],
    pub version: [c_char; 256],
    pub machine: [c_char; 256],
}

#[repr(C)]
pub struct uv_env_item_t {
    pub name: *mut c_char,
    pub value: *mut c_char,
}

#[repr(C)]
pub struct uv_timeval_t {
    pub tv_sec: libc::c_long,
    pub tv_usec: libc::c_long,
}

#[repr(C)]
pub struct uv_rusage_t {
    pub ru_utime: uv_timeval_t,
    pub ru_stime: uv_timeval_t,
    pub ru_maxrss: u64,
    pub ru_ixrss: u64,
    pub ru_idrss: u64,
    pub ru_isrss: u64,
    pub ru_minflt: u64,
    pub ru_majflt: u64,
    pub ru_nswap: u64,
    pub ru_inblock: u64,
    pub ru_oublock: u64,
    pub ru_msgsnd: u64,
    pub ru_msgrcv: u64,
    pub ru_nsignals: u64,
    pub ru_nvcsw: u64,
    pub ru_nivcsw: u64,
}

pub type uv_close_cb = extern "C" fn(*mut uv_handle_t);
pub type uv_timer_cb = extern "C" fn(*mut uv_handle_t);
pub type uv_async_cb = extern "C" fn(*mut uv_handle_t);
pub type uv_signal_cb = extern "C" fn(*mut uv_handle_t, c_int);
pub type uv_getaddrinfo_cb = extern "C" fn(*mut uv_req_t, c_int, *mut addrinfo);
pub type uv_getnameinfo_cb = extern "C" fn(*mut uv_req_t, c_int, *const c_char, *const c_char);
pub type uv_alloc_cb = extern "C" fn(*mut uv_handle_t, size_t, *mut uv_buf_t);
pub type uv_read_cb = extern "C" fn(*mut uv_stream_t, ssize_t, *const uv_buf_t);
pub type uv_write_cb = extern "C" fn(*mut uv_req_t, c_int);
pub type uv_connect_cb = extern "C" fn(*mut uv_req_t, c_int);
pub type uv_shutdown_cb = extern "C" fn(*mut uv_req_t, c_int);
pub type uv_connection_cb = extern "C" fn(*mut uv_stream_t, c_int);
pub type uv_udp_send_cb = extern "C" fn(*mut uv_req_t, c_int);
pub type uv_udp_recv_cb = extern "C" fn(*mut uv_handle_t, ssize_t, *const uv_buf_t, *const sockaddr, c_uint);

unsafe extern "C" {
    pub fn uv_version() -> c_uint;
    pub fn uv_strerror(err: c_int) -> *const c_char;
    pub fn uv_loop_size() -> usize;
    pub fn uv_loop_init(l: *mut uv_loop_t) -> c_int;
    pub fn uv_update_time(l: *mut uv_loop_t);
    pub fn uv_run(l: *mut uv_loop_t, mode: c_int) -> c_int;
    pub fn uv_loop_alive(l: *const uv_loop_t) -> c_int;
    pub fn uv_loop_configure(l: *mut uv_loop_t, option: c_int, ...) -> c_int;
    pub fn uv_handle_size(t: c_int) -> size_t;
    pub fn uv_req_size(t: c_int) -> size_t;
    pub fn uv_close(h: *mut uv_handle_t, cb: Option<uv_close_cb>);
    pub fn uv_async_init(l: *mut uv_loop_t, h: *mut uv_handle_t, cb: uv_async_cb) -> c_int;
    pub fn uv_async_send(h: *mut uv_handle_t) -> c_int;
    pub fn uv_is_closing(h: *const uv_handle_t) -> c_int;
    pub fn uv_handle_get_data(h: *const uv_handle_t) -> *mut c_void;
    pub fn uv_handle_set_data(h: *mut uv_handle_t, data: *mut c_void);
    pub fn uv_req_get_data(r: *const uv_req_t) -> *mut c_void;
    pub fn uv_req_set_data(r: *mut uv_req_t, data: *mut c_void);

    pub fn uv_timer_init(l: *mut uv_loop_t, h: *mut uv_handle_t) -> c_int;
    pub fn uv_timer_start(h: *mut uv_handle_t, cb: uv_timer_cb, timeout: u64, repeat: u64) -> c_int;
    pub fn uv_timer_stop(h: *mut uv_handle_t) -> c_int;

    pub fn uv_signal_init(l: *mut uv_loop_t, h: *mut uv_handle_t) -> c_int;
    pub fn uv_signal_start(h: *mut uv_handle_t, cb: uv_signal_cb, signum: c_int) -> c_int;
    pub fn uv_signal_start_oneshot(h: *mut uv_handle_t, cb: uv_signal_cb, signum: c_int) -> c_int;
    pub fn uv_signal_stop(h: *mut uv_handle_t) -> c_int;

    pub fn uv_getaddrinfo(l: *mut uv_loop_t, req: *mut uv_req_t, cb: uv_getaddrinfo_cb, node: *const c_char, service: *const c_char, hints: *const addrinfo) -> c_int;
    pub fn uv_freeaddrinfo(ai: *mut addrinfo);
    pub fn uv_getnameinfo(l: *mut uv_loop_t, req: *mut uv_req_t, cb: uv_getnameinfo_cb, addr: *const sockaddr, flags: c_int) -> c_int;

    pub fn uv_inet_ntop(af: c_int, src: *const c_void, dst: *mut c_char, size: size_t) -> c_int;
    pub fn uv_inet_pton(af: c_int, src: *const c_char, dst: *mut c_void) -> c_int;
    pub fn uv_interface_addresses(addresses: *mut *mut uv_interface_address_t, count: *mut c_int) -> c_int;
    pub fn uv_free_interface_addresses(addresses: *mut uv_interface_address_t, count: c_int);

    pub fn uv_tcp_init(l: *mut uv_loop_t, h: *mut uv_handle_t) -> c_int;
    pub fn uv_tcp_bind(h: *mut uv_handle_t, addr: *const sockaddr, flags: c_uint) -> c_int;
    pub fn uv_tcp_connect(req: *mut uv_req_t, h: *mut uv_handle_t, addr: *const sockaddr, cb: uv_connect_cb) -> c_int;
    pub fn uv_tcp_getsockname(h: *const uv_handle_t, name: *mut sockaddr, len: *mut c_int) -> c_int;
    pub fn uv_tcp_getpeername(h: *const uv_handle_t, name: *mut sockaddr, len: *mut c_int) -> c_int;
    pub fn uv_tcp_nodelay(h: *mut uv_handle_t, enable: c_int) -> c_int;
    pub fn uv_tcp_keepalive(h: *mut uv_handle_t, enable: c_int, delay: c_uint) -> c_int;
    pub fn uv_listen(s: *mut uv_stream_t, backlog: c_int, cb: uv_connection_cb) -> c_int;
    pub fn uv_accept(server: *mut uv_stream_t, client: *mut uv_stream_t) -> c_int;
    pub fn uv_read_start(s: *mut uv_stream_t, alloc: uv_alloc_cb, read: uv_read_cb) -> c_int;
    pub fn uv_read_stop(s: *mut uv_stream_t) -> c_int;
    pub fn uv_write(req: *mut uv_req_t, s: *mut uv_stream_t, bufs: *const uv_buf_t, n: c_uint, cb: uv_write_cb) -> c_int;
    pub fn uv_try_write(s: *mut uv_stream_t, bufs: *const uv_buf_t, n: c_uint) -> c_int;
    pub fn uv_shutdown(req: *mut uv_req_t, s: *mut uv_stream_t, cb: uv_shutdown_cb) -> c_int;

    pub fn uv_udp_init(l: *mut uv_loop_t, h: *mut uv_handle_t) -> c_int;
    pub fn uv_udp_bind(h: *mut uv_handle_t, addr: *const sockaddr, flags: c_uint) -> c_int;
    pub fn uv_udp_connect(h: *mut uv_handle_t, addr: *const sockaddr) -> c_int;
    pub fn uv_udp_getsockname(h: *const uv_handle_t, name: *mut sockaddr, len: *mut c_int) -> c_int;
    pub fn uv_udp_getpeername(h: *const uv_handle_t, name: *mut sockaddr, len: *mut c_int) -> c_int;
    pub fn uv_udp_send(req: *mut uv_req_t, h: *mut uv_handle_t, bufs: *const uv_buf_t, n: c_uint, addr: *const sockaddr, cb: uv_udp_send_cb) -> c_int;
    pub fn uv_udp_recv_start(h: *mut uv_handle_t, alloc: uv_alloc_cb, recv: uv_udp_recv_cb) -> c_int;
    pub fn uv_udp_recv_stop(h: *mut uv_handle_t) -> c_int;
    pub fn uv_udp_set_broadcast(h: *mut uv_handle_t, on: c_int) -> c_int;
    pub fn uv_udp_set_ttl(h: *mut uv_handle_t, ttl: c_int) -> c_int;
    pub fn uv_udp_set_multicast_loop(h: *mut uv_handle_t, on: c_int) -> c_int;
    pub fn uv_udp_set_multicast_ttl(h: *mut uv_handle_t, ttl: c_int) -> c_int;
    pub fn uv_udp_set_multicast_interface(h: *mut uv_handle_t, interface_addr: *const c_char) -> c_int;
    pub fn uv_udp_set_membership(h: *mut uv_handle_t, multicast_addr: *const c_char, interface_addr: *const c_char, membership: c_int) -> c_int;

    pub fn uv_uptime(uptime: *mut f64) -> c_int;
    pub fn uv_cpu_info(info: *mut *mut uv_cpu_info_t, count: *mut c_int) -> c_int;
    pub fn uv_free_cpu_info(info: *mut uv_cpu_info_t, count: c_int);
    pub fn uv_get_free_memory() -> u64;
    pub fn uv_get_total_memory() -> u64;
    pub fn uv_get_constrained_memory() -> u64;
    pub fn uv_get_available_memory() -> u64;
    pub fn uv_hrtime() -> u64;
    pub fn uv_getrusage(rusage: *mut uv_rusage_t) -> c_int;
    pub fn uv_random(l: *mut uv_loop_t, req: *mut uv_req_t, buf: *mut c_void, len: size_t, flags: c_uint, cb: *const c_void) -> c_int;
    pub fn uv_exepath(buffer: *mut c_char, size: *mut size_t) -> c_int;
    pub fn uv_cwd(buffer: *mut c_char, size: *mut size_t) -> c_int;
    pub fn uv_chdir(dir: *const c_char) -> c_int;
    pub fn uv_get_process_title(buffer: *mut c_char, size: size_t) -> c_int;
    pub fn uv_set_process_title(title: *const c_char) -> c_int;
    pub fn uv_os_homedir(buffer: *mut c_char, size: *mut size_t) -> c_int;
    pub fn uv_os_tmpdir(buffer: *mut c_char, size: *mut size_t) -> c_int;
    pub fn uv_os_get_passwd(pwd: *mut uv_passwd_t) -> c_int;
    pub fn uv_os_free_passwd(pwd: *mut uv_passwd_t);
    pub fn uv_os_get_group(group: *mut uv_group_t, gid: libc::uid_t) -> c_int;
    pub fn uv_os_free_group(group: *mut uv_group_t);
    pub fn uv_os_getpid() -> libc::pid_t;
    pub fn uv_os_getppid() -> libc::pid_t;
    pub fn uv_os_getpriority(pid: libc::pid_t, priority: *mut c_int) -> c_int;
    pub fn uv_os_setpriority(pid: libc::pid_t, priority: c_int) -> c_int;
    pub fn uv_os_environ(envitems: *mut *mut uv_env_item_t, count: *mut c_int) -> c_int;
    pub fn uv_os_free_environ(envitems: *mut uv_env_item_t, count: c_int);
    pub fn uv_os_getenv(name: *const c_char, buffer: *mut c_char, size: *mut size_t) -> c_int;
    pub fn uv_os_setenv(name: *const c_char, value: *const c_char) -> c_int;
    pub fn uv_os_unsetenv(name: *const c_char) -> c_int;
    pub fn uv_os_gethostname(buffer: *mut c_char, size: *mut size_t) -> c_int;
    pub fn uv_os_uname(buffer: *mut uv_utsname_t) -> c_int;
}
