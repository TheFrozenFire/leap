//! Rust <-> `LeapServer.lean` bridge for LSP interactive requests (hover, go-to-definition,
//! plainGoal / plainTermGoal, and `$/lean/rpc/*`).
use super::lend::Lend as _;
use super::{MetaHost, env, fun};
use crate::core::Core;
use crate::elab::info_tree::LeanTree;
use lean_rt::interp::{Rt, Trap};
use lean_rt::obj::{O, Obj, bx, inc, mk_string};
use lean_rt::prims::array::mk_array;

type H<C> = MetaHost<C>;

enum Arg {
    Obj(O),
    Scalar(u64),
}

fn pass_arg<C: Core>(rt: &Rt<H<C>>, f: u32, idx: usize, arg: Arg) -> u64 {
    match arg {
        Arg::Obj(o) => env::borrowed_argument(rt, f, idx, o),
        Arg::Scalar(v) => v,
    }
}

fn call_pure<C: Core>(rt: &mut Rt<H<C>>, name: &str, args: &[Arg]) -> Result<Obj, String> {
    let f = fun(rt, name);
    let raw: Vec<u64> = args
        .iter()
        .enumerate()
        .map(|(i, a)| match a {
            Arg::Obj(o) => pass_arg(rt, f, i, Arg::Obj(*o)),
            Arg::Scalar(v) => *v,
        })
        .collect();
    let out = rt.call(f, &raw).map_err(|Trap(t)| format!("{name}: {t}"))?;
    Ok(unsafe { Obj::from_raw(out as O) })
}

fn call_io<C: Core>(rt: &mut Rt<H<C>>, name: &str, args: &[Arg]) -> Result<Obj, String> {
    let saved = if rt.host.sync.versions.is_empty() {
        let m_saved = rt.elab().m.save();
        let env_saved = rt.elab().m.environment_checkpoint();
        let aux_len = rt.elab().aux_decls.len();
        let compile_len = rt.elab().compile_queue.len();
        let entries_len = rt.elab().new_entries.len();
        let _ = super::state::record_base(rt).map_err(|Trap(t)| format!("{name}: {t}"))?;
        Some((m_saved, env_saved, aux_len, compile_len, entries_len))
    } else {
        None
    };
    let res = (|| {
        let f = fun(rt, name);
        let mut raw: Vec<u64> = args
            .iter()
            .enumerate()
            .map(|(i, a)| match a {
                Arg::Obj(o) => pass_arg(rt, f, i, Arg::Obj(*o)),
                Arg::Scalar(v) => *v,
            })
            .collect();
        raw.push(bx(0) as u64);
        let out = rt.call(f, &raw).map_err(|Trap(t)| format!("{name}: {t}"))?;
        let out = unsafe { Obj::from_raw(out as O) };
        if out.borrow().tag() != 0 {
            let error = out.borrow().field(0).to_owned();
            let msg = rt
                .call(rt.host.fns.io_error_to_string, &[error.into_raw() as u64])
                .map_err(|Trap(t)| format!("{name} error format: {t}"))?;
            let msg = unsafe { Obj::from_raw(msg as O) };
            return Err(msg.borrow().str().to_owned());
        }
        Ok(out.borrow().field(0).to_owned())
    })();
    if let Some((m_saved, env_saved, aux_len, compile_len, entries_len)) = saved {
        rt.host.sync.clear();
        let elab = rt.elab();
        for d in &elab.aux_decls[aux_len.min(elab.aux_decls.len())..] {
            elab.branch_decls.remove(&d.name);
        }
        elab.aux_decls.truncate(aux_len);
        elab.compile_queue.truncate(compile_len);
        elab.new_entries.truncate(entries_len);
        elab.m.restore_environment(&env_saved);
        elab.m.restore(m_saved);
    }
    res
}

pub(crate) fn mk_file_map<C: Core>(rt: &mut Rt<H<C>>, src: &str) -> Result<Obj, String> {
    let s = unsafe { Obj::from_raw(mk_string(src)) };
    call_pure(rt, "LeapServer.mkFileMap", &[Arg::Obj(s.borrow().raw())])
}

pub(crate) fn parse_init_params<C: Core>(rt: &mut Rt<H<C>>, json: &str) -> Result<Obj, String> {
    let s = unsafe { Obj::from_raw(mk_string(json)) };
    call_io(rt, "LeapServer.parseInitParams", &[Arg::Obj(s.borrow().raw())])
}

pub(crate) fn msg_to_interactive_diag<C: Core>(
    rt: &mut Rt<H<C>>,
    file_map: O,
    msg: O,
    has_widgets: bool,
) -> Result<Obj, String> {
    call_io(
        rt,
        "LeapServer.msgToInteractiveDiag",
        &[Arg::Obj(file_map), Arg::Obj(msg), Arg::Scalar(has_widgets as u64)],
    )
}

pub(crate) fn mk_snap_input<C: Core>(
    rt: &mut Rt<H<C>>,
    stx: O,
    end_pos: usize,
    env_obj: O,
    trees: &[LeanTree],
) -> Result<Obj, String> {
    let raw_trees: Vec<O> = trees
        .iter()
        .map(|t| {
            inc(t.0);
            t.0
        })
        .collect();
    let arr = unsafe { Obj::from_raw(mk_array(&raw_trees)) };
    call_pure(
        rt,
        "LeapServer.mkSnapInput",
        &[
            Arg::Obj(stx),
            Arg::Obj(bx(end_pos)),
            Arg::Obj(env_obj),
            Arg::Obj(arr.borrow().raw()),
        ],
    )
}

pub(crate) fn mk_sticky_diag<C: Core>(
    rt: &mut Rt<H<C>>,
    file_map: O,
    msg: &str,
) -> Result<Obj, String> {
    let s = unsafe { Obj::from_raw(mk_string(msg)) };
    call_pure(rt, "LeapServer.mkStickyDiag", &[Arg::Obj(file_map), Arg::Obj(s.borrow().raw())])
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn build_document<C: Core>(
    rt: &mut Rt<H<C>>,
    uri: &str,
    mod_name: &str,
    version: i64,
    file_map: O,
    header: O,
    snaps: &[O],
    diags: &[O],
    sticky_diags: &[O],
) -> Result<Obj, String> {
    let uri_obj = unsafe { Obj::from_raw(mk_string(uri)) };
    let mod_obj = unsafe { Obj::from_raw(lean_rt::images::mk_name(mod_name)) };
    let snap_raw: Vec<O> = snaps
        .iter()
        .map(|&o| {
            inc(o);
            o
        })
        .collect();
    let snaps_arr = unsafe { Obj::from_raw(mk_array(&snap_raw)) };
    let diag_raw: Vec<O> = diags
        .iter()
        .map(|&o| {
            inc(o);
            o
        })
        .collect();
    let diags_arr = unsafe { Obj::from_raw(mk_array(&diag_raw)) };
    let sticky_raw: Vec<O> = sticky_diags
        .iter()
        .map(|&o| {
            inc(o);
            o
        })
        .collect();
    let sticky_arr = unsafe { Obj::from_raw(mk_array(&sticky_raw)) };
    let ver = version.max(0) as usize;
    call_io(
        rt,
        "LeapServer.buildDocument",
        &[
            Arg::Obj(uri_obj.borrow().raw()),
            Arg::Obj(mod_obj.borrow().raw()),
            Arg::Obj(bx(ver)),
            Arg::Obj(file_map),
            Arg::Obj(header),
            Arg::Obj(snaps_arr.borrow().raw()),
            Arg::Obj(diags_arr.borrow().raw()),
            Arg::Obj(sticky_arr.borrow().raw()),
        ],
    )
}

pub(crate) fn rpc_connect<C: Core>(rt: &mut Rt<H<C>>, session_id: u64, init_params: O) -> Result<String, String> {
    let out = call_io(rt, "LeapServer.rpcConnect", &[Arg::Scalar(session_id), Arg::Obj(init_params)])?;
    Ok(out.borrow().str().to_owned())
}

pub(crate) fn rpc_keep_alive<C: Core>(rt: &mut Rt<H<C>>, params_json: &str) -> Result<(), String> {
    let s = unsafe { Obj::from_raw(mk_string(params_json)) };
    let _ = call_io(rt, "LeapServer.rpcKeepAlive", &[Arg::Obj(s.borrow().raw())])?;
    Ok(())
}

pub(crate) fn rpc_release<C: Core>(rt: &mut Rt<H<C>>, params_json: &str) -> Result<(), String> {
    let s = unsafe { Obj::from_raw(mk_string(params_json)) };
    let _ = call_io(rt, "LeapServer.rpcRelease", &[Arg::Obj(s.borrow().raw())])?;
    Ok(())
}

pub(crate) fn handle_hover<C: Core>(
    rt: &mut Rt<H<C>>,
    doc: O,
    init_params: O,
    params_json: &str,
) -> Result<String, String> {
    let s = unsafe { Obj::from_raw(mk_string(params_json)) };
    let out = call_io(
        rt,
        "LeapServer.handleHover",
        &[Arg::Obj(doc), Arg::Obj(init_params), Arg::Obj(s.borrow().raw())],
    )?;
    Ok(out.borrow().str().to_owned())
}

pub(crate) fn handle_definition<C: Core>(
    rt: &mut Rt<H<C>>,
    doc: O,
    init_params: O,
    kind: usize,
    params_json: &str,
) -> Result<String, String> {
    let s = unsafe { Obj::from_raw(mk_string(params_json)) };
    let out = call_io(
        rt,
        "LeapServer.handleDefinition",
        &[
            Arg::Obj(doc),
            Arg::Obj(init_params),
            Arg::Obj(bx(kind)),
            Arg::Obj(s.borrow().raw()),
        ],
    )?;
    Ok(out.borrow().str().to_owned())
}

pub(crate) fn handle_plain_goal<C: Core>(
    rt: &mut Rt<H<C>>,
    doc: O,
    init_params: O,
    params_json: &str,
) -> Result<String, String> {
    let s = unsafe { Obj::from_raw(mk_string(params_json)) };
    let out = call_io(
        rt,
        "LeapServer.handlePlainGoal",
        &[Arg::Obj(doc), Arg::Obj(init_params), Arg::Obj(s.borrow().raw())],
    )?;
    Ok(out.borrow().str().to_owned())
}

pub(crate) fn handle_plain_term_goal<C: Core>(
    rt: &mut Rt<H<C>>,
    doc: O,
    init_params: O,
    params_json: &str,
) -> Result<String, String> {
    let s = unsafe { Obj::from_raw(mk_string(params_json)) };
    let out = call_io(
        rt,
        "LeapServer.handlePlainTermGoal",
        &[Arg::Obj(doc), Arg::Obj(init_params), Arg::Obj(s.borrow().raw())],
    )?;
    Ok(out.borrow().str().to_owned())
}

pub(crate) fn handle_rpc_call<C: Core>(
    rt: &mut Rt<H<C>>,
    doc: O,
    init_params: O,
    params_json: &str,
) -> Result<String, String> {
    handle_json_request(rt, "LeapServer.handleRpcCall", doc, init_params, params_json)
}

pub(crate) fn handle_json_request<C: Core>(
    rt: &mut Rt<H<C>>,
    fn_name: &str,
    doc: O,
    init_params: O,
    params_json: &str,
) -> Result<String, String> {
    let s = unsafe { Obj::from_raw(mk_string(params_json)) };
    let out = call_io(
        rt,
        fn_name,
        &[Arg::Obj(doc), Arg::Obj(init_params), Arg::Obj(s.borrow().raw())],
    )?;
    Ok(out.borrow().str().to_owned())
}

pub(crate) fn collect_module_refs<C: Core>(rt: &mut Rt<H<C>>, doc: O) -> Result<String, String> {
    let out = call_io(rt, "LeapServer.collectModuleRefs", &[Arg::Obj(doc)])?;
    Ok(out.borrow().str().to_owned())
}
