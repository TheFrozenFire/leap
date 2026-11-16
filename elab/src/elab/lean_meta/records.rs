//! The extension entries of the native elaborator's records (`LeapMeta`'s `RecordEntry`s), made by the extensions'
//! typed constructors from the records' fields, for the meta layer's states of the extensions whose module states take
//! the current module's records (`env::catch_up`) and for what the module exports. Lean code's records come with their
//! entries (`newRecords`).
use super::{env::est_value, MetaHost};
use crate::core::Core;
use lean_rt::{interp::{R, Rt, Trap}, obj::*};
use serde_json::Value;

type H<C> = MetaHost<C>;

/// An argument of a constructor: an object the call borrows, released after it, or a `Bool`.
enum A {
    O(O),
    B(bool),
}

/// Call the `LeapMeta` function `f` on `args`, `env` (borrowed) first when given; its value, an `IO` one's taken
/// out when `io`.
fn call<C: Core>(rt: &mut Rt<H<C>>, f: &str, env: Option<O>, args: Vec<A>, io: bool) -> R<O> {
    let fi = rt.find_str(f).unwrap_or_else(|| panic!("{f}"));
    let mut raw: Vec<u64> = env.map(|e| e as u64).into_iter().collect();
    raw.extend(args.iter().map(|a| match *a { A::O(o) => o as u64, A::B(b) => b as u64 }));
    if io {
        raw.push(bx(0) as u64);
    }
    let r = rt.call_borrowing(fi, &raw);
    for a in args {
        if let A::O(o) = a { dec(o); }
    }
    let out = r? as O;
    if io { est_value(rt, out, f) } else { Ok(out) }
}

fn trap<T>(msg: String) -> R<T> {
    Err(Trap(msg))
}

fn field<'a>(v: &'a Value, k: &str) -> R<&'a Value> {
    v.get(k).ok_or_else(|| Trap(format!("a record without `{k}`: {v}")))
}

/// A name as records give it: its components, strings and numbers; anonymous for `null`.
fn name(v: &Value) -> R<O> {
    let Some(parts) = v.as_array() else {
        return if v.is_null() { Ok(bx(0)) } else { trap(format!("a record's name {v}")) };
    };
    let mut n = bx(0);
    for p in parts {
        n = match p {
            Value::String(s) => lean_rt::name::mk_name_str(n, s),
            Value::Number(k) => lean_rt::name::mk_name_num(n, k.as_u64().ok_or_else(|| Trap(format!("a name component {p}")))? as usize),
            _ => return trap(format!("a name component {p}")),
        };
    }
    Ok(n)
}

fn name_at(v: &Value, k: &str) -> R<A> {
    name(field(v, k)?).map(A::O)
}

/// The optional name at `k`: anonymous when absent or `null`.
fn opt_name_at(v: &Value, k: &str) -> R<O> {
    v.get(k).map_or(Ok(bx(0)), name)
}

fn u64_of(v: &Value) -> R<u64> {
    v.as_u64().ok_or_else(|| Trap(format!("a record's number {v}")))
}

fn nat_at(v: &Value, k: &str) -> R<A> {
    Ok(A::O(lean_rt::prims::num::mk_nat_u64(u64_of(field(v, k)?)?)))
}

fn bool_of(v: &Value) -> R<bool> {
    v.as_bool().ok_or_else(|| Trap(format!("a record's flag {v}")))
}

fn bool_at(v: &Value, k: &str) -> R<A> {
    bool_of(field(v, k)?).map(A::B)
}

fn items<'a>(v: &'a Value, k: &str) -> R<&'a [Value]> {
    field(v, k)?.as_array().map(Vec::as_slice).ok_or_else(|| Trap(format!("a record's `{k}` is not an array: {v}")))
}

/// The array of the objects `f` makes of the items at `k`.
fn array_at(v: &Value, k: &str, f: impl Fn(&Value) -> R<O>) -> R<A> {
    let xs = items(v, k)?.iter().map(&f).collect::<R<Vec<O>>>()?;
    Ok(A::O(lean_rt::prims::array::mk_array(&xs)))
}

fn nat_of(v: &Value) -> R<O> {
    Ok(lean_rt::prims::num::mk_nat_u64(u64_of(v)?))
}

fn bool_obj(v: &Value) -> R<O> {
    Ok(bx(bool_of(v)? as usize))
}

fn str_of(v: &Value) -> R<O> {
    v.as_str().map(mk_string).ok_or_else(|| Trap(format!("a record's string {v}")))
}

/// A name `Name.toString` renders (with `«»` escapes), as the native elaborator's key strings give it.
fn display_name(s: &str) -> O {
    let mut n = bx(0);
    let (mut cur, mut esc, mut escaped) = (String::new(), false, false);
    let push = |n: O, cur: &mut String, escaped: bool| {
        let c = std::mem::take(cur);
        if !escaped && !c.is_empty() && c.bytes().all(|b| b.is_ascii_digit()) {
            lean_rt::name::mk_name_num(n, c.parse().expect("a numeric component"))
        } else {
            lean_rt::name::mk_name_str(n, &c)
        }
    };
    for ch in s.chars() {
        match ch {
            '«' => { esc = true; escaped = true; }
            '»' => esc = false,
            '.' if !esc => {
                n = push(n, &mut cur, escaped);
                escaped = false;
            }
            _ => cur.push(ch),
        }
    }
    push(n, &mut cur, escaped)
}

/// A discrimination tree key of the native elaborator's (`key_string`), as `Leap.mkKey` makes it.
fn key<C: Core>(rt: &mut Rt<H<C>>, v: &Value) -> R<O> {
    let Some(s) = v.as_str() else { return trap(format!("a record's key {v}")) };
    let nat = |t: &str| t.parse::<u64>().map(lean_rt::prims::num::mk_nat_u64).map_err(|_| Trap(format!("a key's number {s}")));
    let (kind, n, a, b) = match s {
        "*" => (1, bx(0), bx(0), bx(0)),
        "other" => (2, bx(0), bx(0), bx(0)),
        "arrow" => (3, bx(0), bx(0), bx(0)),
        _ => if let Some(r) = s.strip_prefix("const:") {
            let (n, a) = r.rsplit_once(':').ok_or_else(|| Trap(format!("a key {s}")))?;
            (0, display_name(n), nat(a)?, bx(0))
        } else if let Some(r) = s.strip_prefix("proj:") {
            let (r, a) = r.rsplit_once(':').ok_or_else(|| Trap(format!("a key {s}")))?;
            let (n, i) = r.rsplit_once(':').ok_or_else(|| Trap(format!("a key {s}")))?;
            (4, display_name(n), nat(i)?, nat(a)?)
        } else if let Some(r) = s.strip_prefix("lit:") {
            let v: num_bigint::BigInt = r.parse().map_err(|_| Trap(format!("a key's literal {s}")))?;
            (5, bx(0), lean_rt::prims::num::mk_nat(v), bx(0))
        } else {
            return trap(format!("a key {s}"));
        },
    };
    call(rt, "Leap.mkKey", None, vec![A::O(bx(kind)), A::O(n), A::O(a), A::O(b), A::O(mk_string(""))], false)
}

fn keys_at<C: Core>(rt: &mut Rt<H<C>>, v: &Value, k: &str) -> R<A> {
    let xs = items(v, k)?.iter().map(|x| key(rt, x)).collect::<R<Vec<O>>>()?;
    Ok(A::O(lean_rt::prims::array::mk_array(&xs)))
}

fn scope(v: &Value) -> R<A> {
    v.get("scope").map_or(Ok(bx(0)), name).map(A::O)
}

/// The `RecordEntry`s (an owned array) of native record `v`, made in `env` (borrowed), and whether they are final:
/// those of a declaration `env` does not have yet are made again once it does.
pub(super) fn native<C: Core>(rt: &mut Rt<H<C>>, env: O, v: &Value) -> R<(O, bool)> {
    let has = |k: &str| v.get(k).is_some();
    let env_dependent = has("reducibility") || has("congrKinds") || has("funIndInfo");
    let out = if let Some(set) = v.get("simp") {
        let set = A::O(name(set)?);
        if has("unfold") {
            call(rt, "Leap.simpUnfoldEntries", None, vec![set, name_at(v, "unfold")?, A::B(false), A::O(lean_rt::prims::array::mk_array(&[])), scope(v)?], true)?
        } else if has("unfoldThms") {
            call(rt, "Leap.simpUnfoldEntries", None, vec![set, name_at(v, "unfoldThms")?, A::B(true), array_at(v, "thms", name)?, scope(v)?], true)?
        } else {
            let args = vec![set, name_at(v, "thm")?, name_at(v, "proof")?, array_at(v, "levelParams", name)?, keys_at(rt, v, "keys")?,
                nat_at(v, "priority")?, bool_at(v, "post")?, bool_at(v, "perm")?, bool_at(v, "inv")?, bool_at(v, "rfl")?, scope(v)?];
            call(rt, "Leap.simpThmEntries", Some(env), args, true)?
        }
    } else if let Some(attr) = v.get("grind") {
        let attr = A::O(name(attr)?);
        let empty = || A::O(lean_rt::prims::array::mk_array(&[]));
        let (kind, decl, eager, proof, symbols, levels) = if has("cases") {
            (0, name_at(v, "cases")?, bool_at(v, "eager")?, A::O(bx(0)), empty(), empty())
        } else if has("ext") {
            (1, name_at(v, "ext")?, A::B(false), A::O(bx(0)), empty(), empty())
        } else if has("funCC") {
            (2, name_at(v, "funCC")?, A::B(false), A::O(bx(0)), empty(), empty())
        } else if has("inj") {
            let symbols = array_at(v, "symbols", |s| name(field(s, "const")?))?;
            (3, name_at(v, "inj")?, A::B(false), name_at(v, "proof")?, symbols, array_at(v, "levelParams", name)?)
        } else {
            return trap(format!("a grind record the native elaborator does not make: {v}"));
        };
        let args = vec![attr, A::O(bx(kind)), decl, eager, proof, symbols, levels, scope(v)?];
        call(rt, "Leap.grindEntries", Some(env), args, true)?
    } else if has("simproc") {
        return trap(format!("a simproc record the native elaborator does not make: {v}"));
    } else if has("ext") {
        let args = vec![name_at(v, "ext")?, keys_at(rt, v, "keys")?, nat_at(v, "priority")?, scope(v)?];
        call(rt, "Leap.extEntries", None, args, true)?
    } else if has("grindSymbolPrio") {
        call(rt, "Leap.grindSymbolPrioEntries", None, vec![name_at(v, "grindSymbolPrio")?, nat_at(v, "prio")?, scope(v)?], true)?
    } else if has("reducibility") {
        let args = vec![name_at(v, "reducibility")?, A::O(str_of(field(v, "status")?)?), scope(v)?];
        call(rt, "Leap.reducibilityEntries", Some(env), args, true)?
    } else if let Some(kind) = ["meta", "noncomputable", "auxRecursor", "ctorElim", "matcherLike"].iter().position(|&k| has(k)) {
        let k = ["meta", "noncomputable", "auxRecursor", "ctorElim", "matcherLike"][kind];
        call(rt, "Leap.tagEntries", None, vec![A::O(bx(kind)), name_at(v, k)?], true)?
    } else if has("noConfusion") {
        let per_ctor = has("fields");
        let (fields, lhs, rhs) = if per_ctor {
            (nat_at(v, "fields")?, A::O(bx(0)), A::O(bx(0)))
        } else {
            (A::O(bx(0)), nat_at(v, "lhs")?, nat_at(v, "rhs")?)
        };
        let args = vec![name_at(v, "noConfusion")?, nat_at(v, "arity")?, A::B(per_ctor), fields, lhs, rhs];
        call(rt, "Leap.noConfusionEntries", None, args, true)?
    } else if has("sparseCasesOn") {
        let args = vec![name_at(v, "sparseCasesOn")?, name_at(v, "indName")?, nat_at(v, "majorPos")?, nat_at(v, "arity")?, array_at(v, "ctors", name)?];
        call(rt, "Leap.sparseCasesOnEntries", None, args, true)?
    } else if has("congrKinds") {
        call(rt, "Leap.congrKindsEntries", Some(env), vec![name_at(v, "congrKinds")?, array_at(v, "kinds", str_of)?], true)?
    } else if has("funIndInfo") {
        let args = vec![name_at(v, "funIndInfo")?, name_at(v, "funName")?, array_at(v, "levelMask", bool_obj)?, array_at(v, "params", str_of)?];
        call(rt, "Leap.funIndInfoEntries", Some(env), args, true)?
    } else if has("structure") {
        let fields = || items(v, "fields");
        let of_fields = |f: &dyn Fn(&Value) -> R<O>| -> R<A> {
            let xs = fields()?.iter().map(f).collect::<R<Vec<O>>>()?;
            Ok(A::O(lean_rt::prims::array::mk_array(&xs)))
        };
        let args = vec![name_at(v, "structure")?, array_at(v, "fieldNames", name)?,
            of_fields(&|f| name(field(f, "name")?))?, of_fields(&|f| name(field(f, "projFn")?))?,
            of_fields(&|f| opt_name_at(f, "subobject"))?, of_fields(&|f| str_of(field(f, "binderInfo")?))?,
            of_fields(&|f| opt_name_at(f, "autoParam"))?,
            array_at(v, "parents", |p| name(field(p, "structName")?))?, array_at(v, "parents", |p| bool_obj(field(p, "subobject")?))?,
            array_at(v, "parents", |p| name(field(p, "projFn")?))?];
        call(rt, "Leap.structureEntries", Some(env), args, true)?
    } else if has("matcher") {
        let info = matcher_info_of_record(rt, v)?;
        call(rt, "Leap.matcherEntries", None, vec![name_at(v, "matcher")?, A::O(info)], true)?
    } else if has("class") && has("outParams") {
        let args = vec![name_at(v, "class")?, array_at(v, "outParams", nat_of)?, array_at(v, "outLevelParams", nat_of)?];
        call(rt, "Leap.classEntries", None, args, true)?
    } else if has("projection") {
        let args = vec![name_at(v, "projection")?, name_at(v, "ctor")?, nat_at(v, "nparams")?, nat_at(v, "i")?, bool_at(v, "fromClass")?];
        call(rt, "Leap.projectionEntries", None, args, true)?
    } else {
        lean_rt::prims::array::mk_array(&[])
    };
    let made = unsafe { array_size(out) } > 0;
    Ok((out, made || !env_dependent))
}

/// Whether the module exports record `v`'s entries at the exported level too: simp and grind's `exportEntry?` omit
/// annotations on private declarations, whose constants are only in the module's private part; tag extensions
/// (`meta`, `noncomputable`, …) and `noConfusionExt` export every entry.
pub(super) fn exported(v: &Value) -> bool {
    let has = |k: &str| v.get(k).is_some();
    let keys: &[&str] = if has("simp") {
        &["unfold", "unfoldThms", "thm"]
    } else if has("grind") {
        &["ematch", "inj", "cases", "ext", "funCC"]
    } else if has("simproc") {
        &["simproc"]
    } else if has("ext") {
        &["ext"]
    } else if has("sparseCasesOn") {
        &["sparseCasesOn"]
    } else if has("matcher") {
        &["matcher"]
    } else {
        return true;
    };
    let decl = keys.iter().find_map(|&k| v.get(k)).expect("a record's declaration");
    decl.get(0).and_then(Value::as_str) != Some("_private")
}

/// The `MatcherInfo` of a `matcher` record.
fn matcher_info_of_record<C: Core>(rt: &mut Rt<H<C>>, v: &Value) -> R<O> {
    let alts = items(v, "altInfos")?;
    let num = |a: &Value, k: &str| field(a, k).and_then(u64_of).map(|n| n as u32);
    let mi = crate::info::MatcherInfo {
        num_params: num(v, "numParams")?,
        num_discrs: num(v, "numDiscrs")?,
        alt_num_params: Vec::new(),
        alt_infos: alts.iter().map(|a| Ok(crate::info::AltInfo {
            num_fields: num(a, "numFields")?,
            num_overlaps: num(a, "numOverlaps")?,
            has_unit_thunk: bool_of(field(a, "hasUnitThunk")?)?,
        })).collect::<R<_>>()?,
        uelim_pos: match v.get("uElimPos") {
            None | Some(Value::Null) => None,
            Some(p) => Some(u64_of(p)? as u32),
        },
        discr_hnames: Vec::new(),
        overlaps: items(v, "overlaps")?.iter().map(|o| {
            let pair = o.as_array().filter(|p| p.len() == 2).ok_or_else(|| Trap(format!("an overlap entry {o}")))?;
            let js = pair[1].as_array().ok_or_else(|| Trap(format!("an overlap entry {o}")))?;
            Ok((u64_of(&pair[0])? as u32, js.iter().map(|j| u64_of(j).map(|j| j as u32)).collect::<R<_>>()?))
        }).collect::<R<_>>()?,
    };
    let hnames = items(v, "discrInfos")?.iter().map(|d| opt_name_at(d, "hName")).collect::<R<Vec<O>>>()?;
    matcher_info_with(rt, &mi, lean_rt::prims::array::mk_array(&hnames))
}

/// Lean's `MatcherInfo` of the native one (`Leap.matcherInfo`).
pub(super) fn matcher_info<C: Core>(rt: &mut Rt<H<C>>, mi: &crate::info::MatcherInfo) -> R<O> {
    let hnames: Vec<O> = mi.discr_hnames.iter().map(|h| match h {
        Some(n) => super::syntax::lean_name(&mut rt.host, *n),
        None => bx(0),
    }).collect();
    matcher_info_with(rt, mi, lean_rt::prims::array::mk_array(&hnames))
}

fn nat_array(xs: impl Iterator<Item = u32>) -> O {
    let xs: Vec<O> = xs.map(|x| lean_rt::prims::num::mk_nat_u64(x as u64)).collect();
    lean_rt::prims::array::mk_array(&xs)
}

/// `Leap.matcherInfo` of `mi` with the discriminants' equation names `hnames` (consumed).
fn matcher_info_with<C: Core>(rt: &mut Rt<H<C>>, mi: &crate::info::MatcherInfo, hnames: O) -> R<O> {
    let nat = |x: u32| A::O(lean_rt::prims::num::mk_nat_u64(x as u64));
    let thunks: Vec<O> = mi.alt_infos.iter().map(|a| bx(a.has_unit_thunk as usize)).collect();
    let overlapping: Vec<O> = mi.overlaps.iter().map(|(_, js)| nat_array(js.iter().copied())).collect();
    let args = vec![nat(mi.num_params), nat(mi.num_discrs),
        A::O(nat_array(mi.alt_infos.iter().map(|a| a.num_fields))), A::O(nat_array(mi.alt_infos.iter().map(|a| a.num_overlaps))),
        A::O(lean_rt::prims::array::mk_array(&thunks)), A::B(mi.uelim_pos.is_some()),
        A::O(lean_rt::prims::num::mk_nat_u64(mi.uelim_pos.unwrap_or(0) as u64)), A::O(hnames),
        A::O(nat_array(mi.overlaps.iter().map(|&(i, _)| i))), A::O(lean_rt::prims::array::mk_array(&overlapping))];
    call(rt, "Leap.matcherInfo", None, args, false)
}

/// The entries `es` (consumed) of extension `ext` (borrowed) in the order the extension exports them
/// (`Leap.exportOrder`).
pub(super) fn export_order<C: Core>(rt: &mut Rt<H<C>>, ext: O, es: O) -> R<O> {
    inc(ext);
    call(rt, "Leap.exportOrder", None, vec![A::O(ext), A::O(es)], false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn native_records_make_entries_of_decoded_extensions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.elab = &mut elab;
            let rt = &mut layer.rt;
            let env_root = super::super::env::environment(rt, crate::name::Name::ANON).unwrap();
            let env = env_root.0;
            let private = json!(["_private", "RecordTest", 0, "f"]);
            let cases = [
                (json!({"simp": ["simp"], "unfold": ["Nat", "add"], "scope": null}), 1, true),
                (json!({"simp": ["simp"], "unfoldThms": private, "thms": [["Nat", "add_comm"]], "scope": ["RecordTest"]}), 1, false),
                (json!({"simp": ["simp"], "thm": ["Nat", "add_comm"], "proof": ["Nat", "add_comm"], "levelParams": [], "inv": false,
                    "keys": ["const:HAdd.hAdd:6", "*"], "priority": 1000, "post": true, "perm": true, "rfl": false, "scope": null}), 1, true),
                (json!({"grind": ["grind"], "ext": private, "scope": null}), 1, false),
                (json!({"grind": ["grind"], "cases": ["Nat"], "eager": false, "scope": null}), 1, true),
                (json!({"grind": ["grind"], "inj": ["Nat", "succ_inj"], "proof": ["Nat", "succ_inj"], "symbols": [{"const": ["Nat", "succ"]}], "levelParams": [], "scope": null}), 1, true),
                (json!({"ext": ["Nat", "add_comm"], "priority": 1000, "keys": ["const:Eq:3"], "scope": null}), 1, true),
                (json!({"grindSymbolPrio": ["Nat", "add"], "prio": 100, "scope": null}), 1, true),
                (json!({"reducibility": ["Nat", "add"], "status": "reducible", "scope": ["RecordTest"]}), 1, true),
                (json!({"meta": private}), 1, true),
                (json!({"auxRecursor": ["RecordTest", "T", "casesOn"]}), 1, true),
                (json!({"noConfusion": ["RecordTest", "T", "noConfusion"], "arity": 1, "fields": 2}), 1, true),
                (json!({"noConfusion": ["RecordTest", "T", "noConfusion"], "arity": 4, "lhs": 1, "rhs": 2}), 1, true),
                (json!({"sparseCasesOn": private, "indName": ["Nat"], "majorPos": 1, "arity": 3, "ctors": [["Nat", "zero"]]}), 2, false),
                (json!({"congrKinds": ["Nat", "add"], "kinds": ["fixed", "eq"]}), 1, true),
                (json!({"funIndInfo": ["Nat", "add"], "funName": ["Nat", "add"], "levelMask": [], "params": ["param", "target"]}), 1, true),
                (json!({"structure": ["RecordTest", "S"], "fieldNames": [["x"]], "fields": [{"name": ["x"], "projFn": ["RecordTest", "S", "x"],
                    "subobject": null, "binderInfo": "default"}], "parents": [{"structName": ["RecordTest", "P"], "subobject": true,
                    "projFn": ["RecordTest", "S", "toP"]}], "resolutionOrder": []}), 1, true),
                (json!({"matcher": ["RecordTest", "match_1"], "numParams": 1, "numDiscrs": 1, "altNumParams": [0, 1],
                    "altInfos": [{"numFields": 0, "numOverlaps": 0, "hasUnitThunk": true}, {"numFields": 1, "numOverlaps": 1, "hasUnitThunk": false}],
                    "uElimPos": 0, "discrInfos": [{"hName": null}], "overlaps": [[1, [0]]]}), 1, true),
                (json!({"class": ["RecordTest", "C"], "outParams": [1], "outLevelParams": []}), 1, true),
                (json!({"projection": ["RecordTest", "S", "x"], "ctor": ["RecordTest", "S", "mk"], "nparams": 0, "i": 0, "fromClass": false}), 1, true),
                (json!({"instance": ["RecordTest", "inst"], "class": ["RecordTest", "C"], "priority": 1000}), 0, true),
            ];
            for (v, count, at_exported) in cases {
                let (es, made) = native(rt, env, &v).unwrap();
                assert!(made, "{v}");
                assert_eq!(unsafe { array_size(es) }, count, "{v}");
                for k in 0..count {
                    let ext = lean_rt::name::name_string(unsafe { ctor_get(array_get(es, k), 0) });
                    assert!(super::super::env::decoded(rt, &ext).unwrap(), "{ext} of {v}");
                }
                assert_eq!(exported(&v), at_exported, "{v}");
                dec(es);
            }
            // A declaration the environment lacks: made again once it has it.
            let (es, made) = native(rt, env, &json!({"reducibility": ["RecordTest", "g"], "status": "reducible", "scope": null})).unwrap();
            assert!(!made && unsafe { array_size(es) } == 0);
            dec(es);
            let to_string = rt.find_str("Leap.keyToString").unwrap();
            for k in ["const:Nat.add:2", "const:«a.b».c:0", "const:_private.A.0.f:1", "proj:Prod:0:3", "*", "other", "arrow", "lit:7",
                "lit:18446744073709551616"] {
                let key = key(rt, &json!(k)).unwrap();
                let s = rt.call(to_string, &[key as u64]).unwrap() as O;
                assert_eq!(unsafe { str_ref(s) }, k);
                dec(s);
            }
            rt.host.elab = std::ptr::null_mut();
        }).unwrap().join().unwrap();
    }
}
