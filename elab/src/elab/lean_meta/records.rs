//! The extension entries of the native elaborator's records (`LeapMeta`'s `RecordEntry`s), made by the extensions'
//! typed constructors from the records' fields, for the meta layer's states of the extensions whose module states take
//! the current module's records (`env::catch_up`) and for what the module exports. Lean code's records come with their
//! entries (`newRecords`).
use crate::elab::lean_meta::lend::Lend as _;
use super::{env::est_value, MetaHost};
use crate::core::Core;
use lean_rt::{interp::{R, Rt, Trap}, obj::*};
use crate::name::Name;
use crate::record::{NoConfusionShape, Record, Tag};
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

/// A name of a record's JSON part (grind's symbols): its components, strings and numbers.
fn value_name(v: &Value) -> R<O> {
    let Some(parts) = v.as_array() else { return trap(format!("a record's name {v}")) };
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

fn nm<C: Core>(rt: &mut Rt<H<C>>, n: Name) -> A {
    A::O(super::syntax::lean_name(&mut rt.host, n))
}

/// An optional name: anonymous for none (a global scope, a missing proof).
fn opt<C: Core>(rt: &mut Rt<H<C>>, n: Option<Name>) -> A {
    n.map_or(A::O(bx(0)), |n| nm(rt, n))
}

fn opt_obj<C: Core>(rt: &mut Rt<H<C>>, n: Option<Name>) -> O {
    n.map_or(bx(0), |n| super::syntax::lean_name(&mut rt.host, n))
}

fn names<C: Core>(rt: &mut Rt<H<C>>, ns: &[Name]) -> A {
    let xs: Vec<O> = ns.iter().map(|&n| super::syntax::lean_name(&mut rt.host, n)).collect();
    A::O(lean_rt::prims::array::mk_array(&xs))
}

fn objs(xs: Vec<O>) -> A {
    A::O(lean_rt::prims::array::mk_array(&xs))
}

fn nat(x: u32) -> A {
    A::O(lean_rt::prims::num::mk_nat_u64(x as u64))
}

fn nats(xs: &[u32]) -> A {
    A::O(nat_array(xs.iter().copied()))
}

fn strings(xs: &[String]) -> A {
    objs(xs.iter().map(|s| mk_string(s)).collect())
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
fn key<C: Core>(rt: &mut Rt<H<C>>, s: &str) -> R<O> {
    let nat = |t: &str| t.parse::<u64>().map(lean_rt::prims::num::mk_nat_u64).map_err(|_| Trap(format!("a key's number {s}")));
    let mut text = String::new();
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
            if let Some(value) = crate::meta::discr::quoted_literal(r) {
                text = value;
                (6, bx(0), bx(0), bx(0))
            } else {
                let v: num_bigint::BigInt = r.parse().map_err(|_| Trap(format!("a key's literal {s}")))?;
                (5, bx(0), lean_rt::prims::num::mk_nat(v), bx(0))
            }
        } else {
            return trap(format!("a key {s}"));
        },
    };
    call(rt, "Leap.mkKey", None, vec![A::O(bx(kind)), A::O(n), A::O(a), A::O(b), A::O(mk_string(&text))], false)
}

fn keys<C: Core>(rt: &mut Rt<H<C>>, ks: &[String]) -> R<A> {
    let xs = ks.iter().map(|k| key(rt, k)).collect::<R<Vec<O>>>()?;
    Ok(objs(xs))
}

/// The records of a declaration in an extension whose entry is its name, in `Leap.tagEntries`'s order of kinds.
const TAGS: [Tag; 15] = [Tag::Meta, Tag::Noncomputable, Tag::AuxRecursor, Tag::CtorElim, Tag::MatcherLike, Tag::Defeq, Tag::BackwardDefeq,
    Tag::Protected, Tag::Namespace, Tag::ElabAsElim, Tag::MatchPattern, Tag::ElabWithoutExpectedType, Tag::Recursive, Tag::CoeDecl,
    Tag::CompletionBlackList];

/// The `RecordEntry`s (an owned array) of native record `r`, made in `env` (borrowed), and whether they are final:
/// those of a declaration `env` does not have yet are made again once it does. A build module's entries reach Lean's
/// extension states and its export only this way: a record kind without a `Leap.*Entries` producer here, or an
/// extension missing from `Leap.decodedExtensions`, is invisible to importers' Lean code.
pub(super) fn native<C: Core>(rt: &mut Rt<H<C>>, env: O, r: &Record) -> R<(O, bool)> {
    let env_dependent = matches!(r, Record::Reducibility { .. } | Record::CongrKinds { .. } | Record::FunIndInfo { .. } | Record::Instance { .. });
    let empty = || objs(Vec::new());
    let out = match r {
        Record::SimpUnfold { set, unfold, scope } => {
            let args = vec![nm(rt, *set), nm(rt, *unfold), A::B(false), empty(), opt(rt, *scope)];
            call(rt, "Leap.simpUnfoldEntries", None, args, true)?
        }
        Record::SimpUnfoldThms { set, unfold, thms, scope } => {
            let args = vec![nm(rt, *set), nm(rt, *unfold), A::B(true), names(rt, thms), opt(rt, *scope)];
            call(rt, "Leap.simpUnfoldEntries", None, args, true)?
        }
        Record::SimpThm { set, thm, proof, level_params, inv, keys: ks, priority, post, perm, rfl, scope } => {
            // `mkSimpTheoremCore`'s `backwardRfl`: a `rfl` proof, or a proof by a `@[backward_defeq]` theorem.
            let backward_rfl = *rfl || proof.is_some_and(|p| rt.elab().m.info().backward_defeq.contains(&p));
            let args = vec![nm(rt, *set), opt(rt, *thm), opt(rt, *proof), names(rt, level_params), keys(rt, ks)?,
                nat(*priority), A::B(*post), A::B(*perm), A::B(*inv), A::B(*rfl), A::B(backward_rfl), opt(rt, *scope)];
            call(rt, "Leap.simpThmEntries", Some(env), args, true)?
        }
        Record::GrindCases { set, cases, eager, scope } => grind(rt, env, *set, 0, *cases, *eager, bx(0), Vec::new(), &[], *scope)?,
        Record::GrindExt { set, ext, scope } => grind(rt, env, *set, 1, *ext, false, bx(0), Vec::new(), &[], *scope)?,
        Record::GrindFunCC { set, fun_cc, scope } => grind(rt, env, *set, 2, *fun_cc, false, bx(0), Vec::new(), &[], *scope)?,
        Record::GrindInj { set, inj, proof, symbols, level_params, scope } => {
            let symbols = symbols.iter().map(|s| value_name(s.get("const").ok_or_else(|| Trap(format!("a grind symbol {s}")))?)).collect::<R<Vec<O>>>()?;
            let proof = super::syntax::lean_name(&mut rt.host, *proof);
            grind(rt, env, *set, 3, *inj, false, proof, symbols, level_params, *scope)?
        }
        Record::GrindEmatch { .. } => return trap(format!("a grind record the native elaborator does not make: {r:?}")),
        Record::Simproc { .. } => return trap(format!("a simproc record the native elaborator does not make: {r:?}")),
        Record::Ext { name, priority, keys: ks, scope } => {
            let args = vec![nm(rt, *name), keys(rt, ks)?, nat(*priority), opt(rt, *scope)];
            call(rt, "Leap.extEntries", None, args, true)?
        }
        Record::Coe { name, ty, num_args, coercee, scope } => {
            let args = vec![nm(rt, *name), nat(*num_args), nat(*coercee), A::O(mk_string(ty)), opt(rt, *scope)];
            call(rt, "Leap.coeEntries", None, args, true)?
        }
        Record::GrindSymbolPrio { name, prio, scope } => {
            let args = vec![nm(rt, *name), nat(*prio), opt(rt, *scope)];
            call(rt, "Leap.grindSymbolPrioEntries", None, args, true)?
        }
        Record::Reducibility { name, status, scope } => {
            let args = vec![nm(rt, *name), A::O(mk_string(status)), opt(rt, *scope)];
            call(rt, "Leap.reducibilityEntries", Some(env), args, true)?
        }
        Record::Tag(Tag::PartialFixpoint, name) => {
            // The clique's cleaned definitions, which native declarations keep in the file's fixpoint information
            // before publishing this record.
            let Some(info) = rt.elab().pf_eqn_infos.get(name).cloned() else {
                return trap(format!("a partial fixpoint record without its definition: {}", rt.elab().m.st_ref().names.display(*name)));
            };
            let i = info.decl_names.iter().position(|n| n == name).expect("a function of its clique");
            use crate::elab::predef::partial_fixpoint::FixpointType as F;
            let kinds = info.types.iter().map(|t| match t { F::Partial => 0, F::Coinductive => 1, F::Inductive => 2 });
            let array = lean_rt::prims::array::mk_array;
            let perms = info.perms.perms.iter().map(|perm| {
                let xs: Vec<_> = perm.iter().map(|x| x.map_or(bx(0), |k| super::env::some(bx(k)))).collect();
                array(&xs)
            }).collect();
            let rev_deps = info.perms.rev_deps.iter().map(|ds| {
                let xs: Vec<_> = ds.iter().map(|d| nat_array(d.iter().map(|&k| k as u32))).collect();
                array(&xs)
            }).collect();
            let args = vec![nm(rt, *name), names(rt, &info.lparams), A::O(super::handles::expr(&mut rt.host, info.fun_types[i]).into_raw()),
                A::O(super::handles::expr(&mut rt.host, info.values[i]).into_raw()), names(rt, &info.decl_names), nm(rt, info.non_rec),
                A::O(nat_array(kinds)), nat(info.perms.num_fixed as u32), objs(perms), objs(rev_deps)];
            call(rt, "Leap.partialFixpointEntries", None, args, true)?
        }
        Record::Tag(Tag::WfRec, name) => {
            // Native declarations register the cleaned definitions in the persistent store before publishing this
            // record; their argument packer stays with the file's recursion information.
            let (Some(info), Some(eqns)) = (rt.elab().m.env().wf.get(name).cloned(), rt.elab().rec_eqn_infos.get(name).cloned()) else {
                return trap(format!("a well-founded recursion record without its definition: {}", rt.elab().m.st_ref().names.display(*name)));
            };
            let crate::elab::predef::fun_ind::RecEqnInfo::Wf { ap, .. } = &*eqns else {
                return trap(format!("a well-founded recursion record of a structural definition: {}", rt.elab().m.st_ref().names.display(*name)));
            };
            let array = lean_rt::prims::array::mk_array;
            let var_namess = ap.var_namess.iter().map(|ns| {
                let xs: Vec<O> = ns.iter().map(|&n| super::syntax::lean_name(&mut rt.host, n)).collect();
                array(&xs)
            }).collect();
            let perms = info.perms.iter().map(|perm| {
                let xs: Vec<_> = perm.iter().map(|x| x.map_or(bx(0), |k| super::env::some(bx(k as usize)))).collect();
                array(&xs)
            }).collect();
            let rev_deps = info.rev_deps.iter().map(|ds| {
                let xs: Vec<_> = ds.iter().map(|d| nat_array(d.iter().copied())).collect();
                array(&xs)
            }).collect();
            let args = vec![nm(rt, *name), names(rt, &info.lparams), A::O(super::handles::expr(&mut rt.host, info.ty).into_raw()),
                A::O(super::handles::expr(&mut rt.host, info.value).into_raw()), names(rt, &info.decl_names), nm(rt, info.non_rec),
                objs(var_namess), nat(info.num_fixed), objs(perms), objs(rev_deps)];
            call(rt, "Leap.wfEqnEntries", None, args, true)?
        }
        Record::Tag(tag, name) => match TAGS.iter().position(|t| t == tag) {
            Some(kind) => {
                let args = vec![A::O(bx(kind)), nm(rt, *name)];
                call(rt, "Leap.tagEntries", None, args, true)?
            }
            None => lean_rt::prims::array::mk_array(&[]),
        },
        Record::CustomEliminator { name, induction, type_names, scope } => {
            let args = vec![nm(rt, *name), A::B(*induction), names(rt, type_names), opt(rt, *scope)];
            call(rt, "Leap.customEliminatorEntries", None, args, true)?
        }
        Record::UnificationHint { name, scope, keys: ks } => {
            let args = vec![nm(rt, *name), keys(rt, ks)?, opt(rt, *scope)];
            call(rt, "Leap.unificationHintEntries", None, args, true)?
        }
        Record::Instance { name, priority, synth_order, scope, keys: ks, .. } => {
            let args = vec![nm(rt, *name), keys(rt, ks)?, nat(*priority), nats(synth_order), opt(rt, *scope)];
            call(rt, "Leap.instanceEntries", Some(env), args, true)?
        }
        Record::NoConfusion { name, arity, shape } => {
            let (per_ctor, fields, lhs, rhs) = match shape {
                NoConfusionShape::Fields(f) => (true, nat(*f), A::O(bx(0)), A::O(bx(0))),
                NoConfusionShape::Sides { lhs, rhs } => (false, A::O(bx(0)), nat(*lhs), nat(*rhs)),
            };
            let args = vec![nm(rt, *name), nat(*arity), A::B(per_ctor), fields, lhs, rhs];
            call(rt, "Leap.noConfusionEntries", None, args, true)?
        }
        Record::SparseCasesOn { name, ind_name, major_pos, arity, ctors } => {
            let args = vec![nm(rt, *name), nm(rt, *ind_name), nat(*major_pos), nat(*arity), names(rt, ctors)];
            call(rt, "Leap.sparseCasesOnEntries", None, args, true)?
        }
        Record::CongrKinds { name, kinds } => {
            let args = vec![nm(rt, *name), strings(kinds)];
            call(rt, "Leap.congrKindsEntries", Some(env), args, true)?
        }
        Record::FunIndInfo { name, fun_name, level_mask, params } => {
            let mask = objs(level_mask.iter().map(|&b| bx(b as usize)).collect());
            let args = vec![nm(rt, *name), nm(rt, *fun_name), mask, strings(params)];
            call(rt, "Leap.funIndInfoEntries", Some(env), args, true)?
        }
        Record::Structure { name, field_names, fields, parents, .. } => {
            let field_objs = |rt: &mut Rt<H<C>>, f: &dyn Fn(&crate::record::Field) -> Option<Name>| -> A {
                objs(fields.iter().map(|x| opt_obj(rt, f(x))).collect())
            };
            let args = vec![nm(rt, *name), names(rt, field_names),
                field_objs(rt, &|f| Some(f.name)), field_objs(rt, &|f| Some(f.proj_fn)), field_objs(rt, &|f| f.subobject),
                objs(fields.iter().map(|f| mk_string(&f.binder_info)).collect()),
                names(rt, &parents.iter().map(|p| p.struct_name).collect::<Vec<_>>()),
                objs(parents.iter().map(|p| bx(p.subobject as usize)).collect()),
                names(rt, &parents.iter().map(|p| p.proj_fn).collect::<Vec<_>>())];
            call(rt, "Leap.structureEntries", None, args, true)?
        }
        Record::Matcher { name, num_params, num_discrs, alt_infos, u_elim_pos, discr_infos, overlaps, .. } => {
            let mi = crate::info::MatcherInfo {
                num_params: *num_params,
                num_discrs: *num_discrs,
                alt_num_params: Vec::new(),
                alt_infos: alt_infos.iter().map(|a| crate::info::AltInfo { num_fields: a.num_fields, num_overlaps: a.num_overlaps, has_unit_thunk: a.has_unit_thunk }).collect(),
                uelim_pos: *u_elim_pos,
                discr_hnames: discr_infos.clone(),
                overlaps: overlaps.clone(),
            };
            let info = matcher_info(rt, &mi)?;
            let args = vec![nm(rt, *name), A::O(info)];
            call(rt, "Leap.matcherEntries", None, args, true)?
        }
        Record::Class { name, out_params, out_level_params } => {
            let args = vec![nm(rt, *name), nats(out_params), nats(out_level_params)];
            call(rt, "Leap.classEntries", None, args, true)?
        }
        Record::AuxParentProjection { name, nparams, from_class } => {
            let args = vec![nm(rt, *name), nat(*nparams), A::B(*from_class)];
            call(rt, "Leap.auxParentProjectionEntries", None, args, true)?
        }
        Record::Projection { name, ctor, nparams, i, from_class } => {
            let args = vec![nm(rt, *name), nm(rt, *ctor), nat(*nparams), nat(*i), A::B(*from_class)];
            call(rt, "Leap.projectionEntries", None, args, true)?
        }
        Record::Eqns { name, thms } => {
            let args = vec![nm(rt, *name), names(rt, thms)];
            call(rt, "Leap.eqnsEntries", None, args, true)?
        }
        Record::Refl { name, keys: ks, scope } => {
            let args = vec![nm(rt, *name), keys(rt, ks)?, opt(rt, *scope)];
            call(rt, "Leap.reflEntries", None, args, true)?
        }
        Record::PartialFixpointMonotone { name, keys: ks, scope } => {
            let args = vec![nm(rt, *name), keys(rt, ks)?, opt(rt, *scope)];
            call(rt, "Leap.monotoneEntries", None, args, true)?
        }
        Record::Congr { name, fun, hyps, priority, scope } => {
            let args = vec![nm(rt, *name), nm(rt, *fun), nats(hyps), nat(*priority), opt(rt, *scope)];
            call(rt, "Leap.congrEntries", None, args, true)?
        }
        Record::DefaultInstance { name, class, priority } => {
            let args = vec![nm(rt, *name), nm(rt, *class), nat(*priority)];
            call(rt, "Leap.defaultInstanceEntries", None, args, true)?
        }
        Record::Alias { name, target } => {
            let args = vec![nm(rt, *name), nm(rt, *target)];
            call(rt, "Leap.aliasEntries", None, args, true)?
        }
        Record::StructuralRec { name, .. } => {
            // Interpreted declarations supply their entry with the record. Native declarations register the
            // complete predefinition in the persistent store before publishing this record.
            let Some(info) = rt.elab().m.env().structural.get(name).cloned() else {
                return Ok((lean_rt::prims::array::mk_array(&[]), false));
            };
            let array = lean_rt::prims::array::mk_array;
            let perms = info.perms.iter().map(|perm| {
                let xs: Vec<_> = perm.iter().map(|x| x.map_or(bx(0), |k| super::env::some(bx(k as usize)))).collect();
                array(&xs)
            }).collect();
            let rev_deps = info.rev_deps.iter().map(|ds| {
                let xs: Vec<_> = ds.iter().map(|d| nat_array(d.iter().copied())).collect();
                array(&xs)
            }).collect();
            let args = vec![nm(rt, *name), names(rt, &info.lparams), A::O(super::handles::expr(&mut rt.host, info.ty).into_raw()),
                A::O(super::handles::expr(&mut rt.host, info.value).into_raw()), nat(info.rec_arg_pos), names(rt, &info.decl_names),
                nat(info.num_fixed), objs(perms), objs(rev_deps)];
            call(rt, "Leap.structuralEqnEntries", None, args, true)?
        }
        Record::ExtraModUse { module, exported, meta } => {
            let args = vec![nm(rt, *module), A::B(*exported), A::B(*meta)];
            call(rt, "Leap.extraModUseEntries", None, args, true)?
        }
        Record::IndirectModUse { name, kind } => {
            let args = vec![nm(rt, *name), A::O(mk_string(kind))];
            call(rt, "Leap.indirectModUseEntries", None, args, true)?
        }
        Record::DeclRanges { name, range, selection } => {
            let args = vec![nm(rt, *name), nats(range), nats(selection)];
            call(rt, "Leap.declRangeEntries", None, args, true)?
        }
        Record::NoIndex { .. } | Record::Macro { .. } | Record::TermElab { .. }
        | Record::DeprecatedArg { .. } => lean_rt::prims::array::mk_array(&[]),
    };
    let made = unsafe { array_size(out) } > 0;
    Ok((out, made || !env_dependent))
}

/// Apply a native simp entry to Lean's local extension state without appending a module record.
pub(super) fn local_simp<C: Core>(rt: &mut Rt<H<C>>, set: Name, record: &Record) -> R<()> {
    let module = rt.elab().module;
    let env = super::env::environment(rt, module)?;
    let (entries, _) = native(rt, env.0, record)?;
    let args = vec![nm(rt, set), A::O(entries)];
    let out = super::env::State(call(rt, "Leap.addLocalSimpEntry", Some(env.0), args, true)?);
    let (env, index) = unsafe { (ctor_get(out.0, 0), unbx(ctor_get(out.0, 1))) };
    super::env::carry(rt, env, &[index])
}

/// Apply a native erasure of declaration `decl` from simp set `set` to Lean's local extension state
/// (`Leap.eraseLocalSimp`).
pub(super) fn erase_local_simp<C: Core>(rt: &mut Rt<H<C>>, set: Name, decl: Name) -> R<()> {
    let module = rt.elab().module;
    let env = super::env::environment(rt, module)?;
    let args = vec![nm(rt, set), nm(rt, decl)];
    let out = super::env::State(call(rt, "Leap.eraseLocalSimp", Some(env.0), args, true)?);
    let (env, index) = unsafe { (ctor_get(out.0, 0), unbx(ctor_get(out.0, 1))) };
    super::env::carry(rt, env, &[index])
}

/// Apply a native record to its extension's local scope in Lean's state through `add_local` (`Leap.addLocalInstanceEntry`,
/// say), without appending a module record.
pub(super) fn local_entry<C: Core>(rt: &mut Rt<H<C>>, record: &Record, add_local: &str) -> R<()> {
    let module = rt.elab().module;
    let env = super::env::environment(rt, module)?;
    let (entries, _) = native(rt, env.0, record)?;
    let out = super::env::State(call(rt, add_local, Some(env.0), vec![A::O(entries)], true)?);
    let (env, index) = unsafe { (ctor_get(out.0, 0), unbx(ctor_get(out.0, 1))) };
    super::env::carry(rt, env, &[index])
}

/// `Leap.grindEntries` of attribute `set` for declaration `decl` of the kind numbered `kind`.
#[allow(clippy::too_many_arguments)]
fn grind<C: Core>(rt: &mut Rt<H<C>>, env: O, set: Name, kind: usize, decl: Name, eager: bool, proof: O, symbols: Vec<O>, levels: &[Name], scope: Option<Name>) -> R<O> {
    let args = vec![nm(rt, set), A::O(bx(kind)), nm(rt, decl), A::B(eager), A::O(proof), objs(symbols), names(rt, levels), opt(rt, scope)];
    call(rt, "Leap.grindEntries", Some(env), args, true)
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
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let env_root = super::super::env::environment(rt, crate::name::Name::ANON).unwrap();
            let env = env_root.0;
            let private = json!(["_private", "RecordTest", 0, "f"]);
            let cases = [
                (json!({"simp": ["simp"], "unfold": ["Nat", "add"], "scope": null}), 1),
                (json!({"simp": ["simp"], "unfoldThms": private, "thms": [["Nat", "add_comm"]], "scope": ["RecordTest"]}), 1),
                (json!({"grind": ["grind"], "ext": private, "scope": null}), 1),
                (json!({"grind": ["grind"], "cases": ["Nat"], "eager": false, "scope": null}), 1),
                (json!({"ext": ["Nat", "add_comm"], "priority": 1000, "keys": ["const:Eq:3"], "scope": null}), 1),
                (json!({"grindSymbolPrio": ["Nat", "add"], "prio": 100, "scope": null}), 1),
                (json!({"meta": private}), 1),
                (json!({"auxRecursor": ["RecordTest", "T", "casesOn"]}), 1),
                (json!({"noConfusion": ["RecordTest", "T", "noConfusion"], "arity": 1, "fields": 2}), 1),
                (json!({"noConfusion": ["RecordTest", "T", "noConfusion"], "arity": 4, "lhs": 1, "rhs": 2}), 1),
                (json!({"sparseCasesOn": private, "indName": ["Nat"], "majorPos": 1, "arity": 3, "ctors": [["Nat", "zero"]]}), 2),
                (json!({"structure": ["RecordTest", "S"], "fieldNames": [["x"]], "fields": [{"autoParam": null, "binderInfo": "default", "default": null,
                    "name": ["x"], "projFn": ["RecordTest", "S", "x"], "subobject": null}], "parents": [{"structName": ["RecordTest", "P"], "subobject": true,
                    "projFn": ["RecordTest", "S", "toP"]}], "resolutionOrder": []}), 1),
                (json!({"matcher": ["RecordTest", "match_1"], "numParams": 1, "numDiscrs": 1, "altNumParams": [0, 1],
                    "altInfos": [{"numFields": 0, "numOverlaps": 0, "hasUnitThunk": true}, {"numFields": 1, "numOverlaps": 1, "hasUnitThunk": false}],
                    "uElimPos": 0, "discrInfos": [{"hName": null}], "overlaps": [[1, [0]]]}), 1),
                (json!({"class": ["RecordTest", "C"], "outParams": [1], "outLevelParams": []}), 1),
                (json!({"auxParentProjection": ["RecordTest", "S", "toParent"], "nparams": 0, "fromClass": true}), 1),
                (json!({"projection": ["RecordTest", "S", "x"], "ctor": ["RecordTest", "S", "mk"], "nparams": 0, "i": 0, "fromClass": false}), 1),
                (json!({"refl": ["RecordTest", "r"], "keys": ["const:Eq:3", "*", "*", "*"], "scope": null}), 1),
                (json!({"partialFixpointMonotone": ["RecordTest", "m"], "keys": ["*"], "scope": ["RecordTest"]}), 1),
                (json!({"congr": ["RecordTest", "c"], "fun": ["Nat", "add"], "hyps": [2], "priority": 1000, "scope": null}), 1),
                (json!({"defaultInstance": ["RecordTest", "i"], "class": ["RecordTest", "C"], "priority": 100}), 1),
                (json!({"alias": ["RecordTest", "a"], "target": ["Nat", "add"]}), 1),
                // A reducibility status is made before its declaration exists: an instance's applies from its header on.
                (json!({"reducibility": ["Nat", "add"], "status": "reducible", "scope": ["RecordTest"]}), 1),
            ];
            let record = |rt: &mut Rt<H<Native>>, v: &Value| Record::from_json(&mut rt.elab().m.st().names, &crate::json::J::parse(&v.to_string())).unwrap();
            for (v, count) in cases {
                let r = record(rt, &v);
                let (es, made) = native(rt, env, &r).unwrap();
                assert!(made, "{v}");
                assert_eq!(unsafe { array_size(es) }, count, "{v}");
                for k in 0..count {
                    let ext = lean_rt::name::name_string(unsafe { ctor_get(array_get(es, k), 0) });
                    assert!(super::super::env::decoded(rt, &ext).unwrap(), "{ext} of {v}");
                }
                dec(es);
            }
            // Records of a declaration the environment lacks (the test's has no constants): made again once it has it.
            for v in [json!({"congrKinds": ["Nat", "add"], "kinds": ["fixed", "eq"]}),
                json!({"funIndInfo": ["Nat", "add"], "funName": ["Nat", "add"], "levelMask": [], "params": ["param", "target"]}),
                json!({"instance": ["RecordTest", "inst"], "class": ["RecordTest", "C"], "priority": 1000, "synthOrder": [], "scope": null, "keys": ["const:RecordTest.C:0"]})] {
                let r = record(rt, &v);
                let (es, made) = native(rt, env, &r).unwrap();
                assert!(!made && unsafe { array_size(es) } == 0, "{v}");
                dec(es);
            }
            let to_string = rt.find_str("Leap.keyToString").unwrap();
            for k in ["const:Nat.add:2", "const:«a.b».c:0", "const:_private.A.0.f:1", "proj:Prod:0:3", "*", "other", "arrow", "lit:7",
                "lit:18446744073709551616", r#"lit:"""#, r#"lit:"42""#, r#"lit:"rawStx""#,
                r#"lit:"λ.\\\"\n\t\x0d\x7f""#] {
                let key = key(rt, k).unwrap();
                let s = rt.call(to_string, &[key as u64]).unwrap() as O;
                assert_eq!(unsafe { str_ref(s) }, k);
                dec(s);
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
}
