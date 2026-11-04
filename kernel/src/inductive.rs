use crate::{
    check::{Checker, Result},
    env::*,
    nbe::Store,
    parse::*,
    term::*,
};
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::Value;
#[derive(Clone)]
struct Ind {
    d: Decl,
    params: usize,
    indices: usize,
    ctors: Vec<Name>,
    nested: usize,
    recursive: bool,
    reflexive: bool,
    all: Vec<Name>,
}
#[derive(Clone)]
struct Ctor {
    d: Decl,
    induct: Name,
    index: usize,
    params: usize,
    fields: usize,
}
struct Rec {
    d: Decl,
    all: Vec<Name>,
}
fn has_occ(t: &Terms, e: Expr, names: &[Name]) -> bool {
    let mut todo = vec![e];
    let mut seen = FxHashSet::default();
    while let Some(e) = todo.pop() {
        if !seen.insert(e) {
            continue;
        }
        match t.nodes[e as usize] {
            Node::Const(n, _) if names.contains(&n) => return true,
            Node::App(a, b) | Node::Pi(a, b) | Node::Lam(a, b) => {
                todo.push(a);
                todo.push(b);
            }
            Node::Let(a, b, c) => {
                todo.push(a);
                todo.push(b);
                todo.push(c);
            }
            Node::Proj(_, _, a) => todo.push(a),
            _ => {}
        }
    }
    false
}
/// Whether `a` and `b` are the same term, whatever their sharing. `seen`
/// holds pairs already found the same.
fn same_term(t: &Terms, a: Expr, b: Expr, seen: &mut FxHashSet<(Expr, Expr)>) -> bool {
    if a == b || seen.contains(&(a, b)) {
        return true;
    }
    let same = match (&t.nodes[a as usize], &t.nodes[b as usize]) {
        (Node::App(x, y), Node::App(u, v))
        | (Node::Lam(x, y), Node::Lam(u, v))
        | (Node::Pi(x, y), Node::Pi(u, v)) => {
            let (x, y, u, v) = (*x, *y, *u, *v);
            same_term(t, x, u, seen) && same_term(t, y, v, seen)
        }
        (Node::Let(x, y, z), Node::Let(u, v, w)) => {
            let (x, y, z, u, v, w) = (*x, *y, *z, *u, *v, *w);
            same_term(t, x, u, seen) && same_term(t, y, v, seen) && same_term(t, z, w, seen)
        }
        (Node::Proj(n, i, x), Node::Proj(m, j, y)) => {
            let (x, y) = (*x, *y);
            n == m && i == j && same_term(t, x, y, seen)
        }
        (l, r) => l == r,
    };
    if same {
        seen.insert((a, b));
    }
    same
}
/// Check that the inductives `names` occur in `e`, under `depth` binders,
/// only applied to their parameters as bound variables. `seen` holds the
/// subterms and depths already checked.
fn uniform(
    t: &Terms,
    e: Expr,
    names: &[Name],
    levels: &[Level],
    np: usize,
    depth: u32,
    seen: &mut FxHashSet<(Expr, u32)>,
) -> Result<()> {
    if !seen.insert((e, depth)) {
        return Ok(());
    }
    let (f, args) = t.spine(e);
    if let Node::Const(n, us) = &t.nodes[f as usize]
        && names.contains(n)
        && args.len() <= np
    {
        if args.len() != np || us.as_ref() != levels || depth < np as u32 {
            return Err("nonuniform inductive occurrence".into());
        }
        for (i, &a) in args.iter().enumerate() {
            if t.nodes[a as usize] != Node::Bound(depth - 1 - i as u32) {
                return Err("nonuniform inductive parameter".into());
            }
        }
        return Ok(());
    }
    match t.nodes[e as usize] {
        Node::Pi(a, b) | Node::Lam(a, b) => {
            uniform(t, a, names, levels, np, depth, seen)?;
            uniform(t, b, names, levels, np, depth + 1, seen)?;
        }
        Node::App(a, b) => {
            uniform(t, a, names, levels, np, depth, seen)?;
            uniform(t, b, names, levels, np, depth, seen)?;
        }
        Node::Let(a, b, c) => {
            uniform(t, a, names, levels, np, depth, seen)?;
            uniform(t, b, names, levels, np, depth, seen)?;
            uniform(t, c, names, levels, np, depth + 1, seen)?;
        }
        Node::Proj(_, _, a) => uniform(t, a, names, levels, np, depth, seen)?,
        _ => {}
    }
    Ok(())
}
fn ind_app(
    ck: &mut Checker<'_>,
    e: Expr,
    inds: &[Ind],
    params: &[Expr],
    levels: &[Level],
) -> Option<(usize, Vec<Expr>)> {
    let (f, args) = ck.t.spine(e);
    let Node::Const(n, us) = &ck.t.nodes[f as usize] else {
        return None;
    };
    let i = inds.iter().position(|i| i.d.name == *n)?;
    if us.as_ref() != levels
        || args.len() != params.len() + inds[i].indices
        || args[..params.len()] != *params
    {
        return None;
    }
    let names = inds.iter().map(|i| i.d.name).collect::<Vec<_>>();
    if args[params.len()..]
        .iter()
        .any(|&e| has_occ(ck.t, e, &names))
    {
        return None;
    }
    Some((i, args[params.len()..].to_vec()))
}
fn positive(
    ck: &mut Checker<'_>,
    e: Expr,
    inds: &[Ind],
    params: &[Expr],
    levels: &[Level],
) -> Result<()> {
    let e = ck.whnf(e)?;
    let names = inds.iter().map(|i| i.d.name).collect::<Vec<_>>();
    if !has_occ(ck.t, e, &names) {
        return Ok(());
    }
    if let Node::Pi(a, b) = ck.t.nodes[e as usize] {
        if has_occ(ck.t, a, &names) {
            return Err("negative inductive occurrence".into());
        }
        let x = ck.local(a, None);
        let b = ck.t.subst(b, x);
        return positive(ck, b, inds, params, levels);
    }
    if ind_app(ck, e, inds, params, levels).is_some() {
        Ok(())
    } else {
        Err("invalid recursive occurrence".into())
    }
}
type RecursiveArgument = (usize, Vec<Expr>, Vec<Expr>);
fn rec_arg(
    ck: &mut Checker<'_>,
    e: Expr,
    inds: &[Ind],
    params: &[Expr],
    levels: &[Level],
) -> Result<Option<RecursiveArgument>> {
    let mut e = ck.whnf(e)?;
    let mut xs = Vec::new();
    while let Node::Pi(a, b) = ck.t.nodes[e as usize] {
        let x = ck.local(a, None);
        xs.push(x);
        let b = ck.t.subst(b, x);
        e = ck.whnf(b)?;
    }
    Ok(ind_app(ck, e, inds, params, levels).map(|(i, is)| (i, is, xs)))
}
fn ctor_fields(ck: &mut Checker<'_>, c: &Ctor, params: &[Expr]) -> Result<(Vec<Expr>, Expr)> {
    let (ps, ty) = ck.telescope(c.d.ty, |_, i, _| Ok(params.get(i).copied()))?;
    if ps.len() < params.len() {
        return Err("constructor has fewer parameters than its inductive".into());
    }
    ck.telescope(ty, |ck, _, a| Ok(Some(ck.local(a, None))))
}
pub fn add(input: &mut Input, v: &Value) -> Result<()> {
    // The declaration's checks share values over its terms, which the
    // committer reclaims after it, and over constants, which the nested
    // auxiliaries of another declaration may name differently.
    input.checks = Store::default();
    exactly(v, &["types", "ctors", "recs"])?;
    let mut inds = Vec::new();
    for i in array(field(v, "types")?)? {
        exactly(
            i,
            &[
                "name",
                "levelParams",
                "type",
                "numParams",
                "numIndices",
                "all",
                "ctors",
                "numNested",
                "isRec",
                "isUnsafe",
                "isReflexive",
            ],
        )?;
        let d = input.base_decl(i, Kind::Axiom)?;
        inds.push(Ind {
            d,
            params: uint(i, "numParams")?,
            indices: uint(i, "numIndices")?,
            ctors: input.names(field(i, "ctors")?)?,
            nested: uint(i, "numNested")?,
            recursive: flag(i, "isRec")?,
            reflexive: flag(i, "isReflexive")?,
            all: input.names(field(i, "all")?)?,
        });
    }
    if inds.is_empty() {
        return Err("empty inductive declaration".into());
    }
    let names = inds.iter().map(|i| i.d.name).collect::<Vec<_>>();
    let np = inds[0].params;
    let ps = inds[0].d.params.clone();
    let levels = ps
        .iter()
        .map(|&n| input.t.level(Univ::Param(n)))
        .collect::<Vec<_>>();
    let mut ctors = Vec::new();
    for c in array(field(v, "ctors")?)? {
        exactly(
            c,
            &[
                "name",
                "levelParams",
                "type",
                "induct",
                "cidx",
                "numParams",
                "numFields",
                "isUnsafe",
            ],
        )?;
        ctors.push(Ctor {
            d: input.base_decl(c, Kind::Axiom)?,
            induct: input.name(field(c, "induct")?)?,
            index: uint(c, "cidx")?,
            params: uint(c, "numParams")?,
            fields: uint(c, "numFields")?,
        });
    }
    // The block's constructor order is the type records' `ctors` lists,
    // not the order of the constructor records.
    let order = inds
        .iter()
        .flat_map(|i| i.ctors.iter().copied())
        .collect::<Vec<_>>();
    if order.len() != ctors.len() {
        return Err("constructor list or recursion metadata mismatch".into());
    }
    let position = |c: &Ctor| order.iter().position(|&n| n == c.d.name);
    if ctors.iter().any(|c| position(c).is_none()) {
        return Err("constructor list or recursion metadata mismatch".into());
    }
    ctors.sort_by_key(|c| position(c));
    let mut recs = Vec::new();
    for r in array(field(v, "recs")?)? {
        exactly(
            r,
            &[
                "name",
                "levelParams",
                "type",
                "all",
                "numParams",
                "numIndices",
                "numMotives",
                "numMinors",
                "rules",
                "k",
                "isUnsafe",
            ],
        )?;
        let mut rules = Vec::new();
        for rule in array(field(r, "rules")?)? {
            exactly(rule, &["ctor", "nfields", "rhs"])?;
            rules.push(Rule {
                ctor: input.name(field(rule, "ctor")?)?,
                nfields: uint(rule, "nfields")?,
                rhs: input.expr(field(rule, "rhs")?)?,
            });
        }
        let kind = Kind::Recursor {
            params: uint(r, "numParams")?,
            indices: uint(r, "numIndices")?,
            motives: uint(r, "numMotives")?,
            minors: uint(r, "numMinors")?,
            rules,
            k: flag(r, "k")?,
            induct: 0,
        };
        recs.push(Rec {
            d: input.base_decl(r, kind)?,
            all: input.names(field(r, "all")?)?,
        });
    }
    let mut used = FxHashSet::default();
    for n in inds
        .iter()
        .map(|i| i.d.name)
        .chain(ctors.iter().map(|i| i.d.name))
        .chain(recs.iter().map(|i| i.d.name))
    {
        if input.env.decls.contains_key(&n) || !used.insert(n) {
            return Err("inductive declaration name collision".into());
        }
    }
    for i in &inds {
        // Unsafe inductive types are outside the logic this checker vouches for.
        if i.d.unsafe_ {
            return Err(crate::error::Error::Unsupported(
                "unsafe inductive declaration".into(),
            ));
        }
        if i.params != np || i.d.params != ps || i.all != names {
            return Err("inconsistent mutual inductive metadata".into());
        }
    }
    let mut seen = FxHashSet::default();
    for c in &ctors {
        if c.d.unsafe_ || c.d.params != ps || c.params != np {
            return Err("inconsistent constructor parameters".into());
        }
        uniform(&input.t, c.d.ty, &names, &levels, np, 0, &mut seen)?;
    }
    for e in inds
        .iter()
        .map(|i| i.d.ty)
        .chain(ctors.iter().map(|c| c.d.ty))
    {
        let mut todo = vec![e];
        let mut seen = FxHashSet::default();
        while let Some(e) = todo.pop() {
            if !seen.insert(e) {
                continue;
            }
            match input.t.nodes[e as usize] {
                Node::Const(n, _) | Node::Proj(n, _, _) if input.env.has_root(n, "_nested") => {
                    return Err("reference to reserved nested auxiliary name".into());
                }
                Node::App(a, b) | Node::Pi(a, b) | Node::Lam(a, b) => {
                    todo.push(a);
                    todo.push(b);
                }
                Node::Let(a, b, c) => {
                    todo.push(a);
                    todo.push(b);
                    todo.push(c);
                }
                Node::Proj(_, _, a) => todo.push(a),
                _ => {}
            }
        }
    }
    let recnames = names
        .iter()
        .map(|&n| input.env.str_name(n, "rec"))
        .collect::<Vec<_>>();
    for &rn in &recnames {
        if input.env.decls.contains_key(&rn)
            || names.contains(&rn)
            || ctors.iter().any(|c| c.d.name == rn)
        {
            return Err("reserved recursor name collision".into());
        }
    }
    let (generated, recursive, reflexive) = generate_nested(input, &inds, &ctors, &recnames)?;
    if inds
        .iter()
        .any(|i| i.recursive != recursive || i.reflexive != reflexive)
    {
        return Err("recursion metadata mismatch".into());
    }
    verify_recs(input, &recs, &generated, &names)?;
    for name in used {
        let declaration = input.env.get(name)?;
        crate::builtins::validate(&mut input.t, &input.env, declaration)?;
    }
    Ok(())
}
fn generate(
    input: &mut Input,
    inds: &[Ind],
    ctors: &[Ctor],
    recnames: &[Name],
) -> Result<(Vec<Decl>, bool, bool)> {
    let names = inds.iter().map(|i| i.d.name).collect::<Vec<_>>();
    let np = inds[0].params;
    let ps = inds[0].d.params.clone();
    let levels = ps
        .iter()
        .map(|&n| input.t.level(Univ::Param(n)))
        .collect::<Vec<_>>();
    // Type formers are checked before putting any member of the group in scope.
    let mut ck = Checker::new(&mut input.t, &input.env, &mut input.checks, ps.clone());
    let mut params = Vec::new();
    let mut result = 0;
    for (idx, i) in inds.iter().enumerate() {
        ck.infer_sort(i.d.ty, true)?;
        let mut ty = ck.whnf(i.d.ty)?;
        let mut count = 0;
        while let Node::Pi(a, b) = ck.t.nodes[ty as usize] {
            let x = if count < np {
                if idx == 0 {
                    let x = ck.local(a, None);
                    params.push(x);
                    x
                } else {
                    let p = params[count];
                    let pt = ck.infer(p, false)?;
                    if !ck.defeq(a, pt)? {
                        return Err("mutual parameter types differ".into());
                    }
                    p
                }
            } else {
                ck.local(a, None)
            };
            ty = ck.t.subst(b, x);
            ty = ck.whnf(ty)?;
            count += 1;
        }
        if count < np || count - np != i.indices {
            return Err("inductive arity metadata mismatch".into());
        }
        let l = ck.sort(ty)?;
        if idx == 0 {
            result = l;
        } else if !ck.t.level_eq(l, result) {
            return Err("mutual result universe mismatch".into());
        }
    }
    let saved_locals = ck.locals.clone();
    drop(ck);
    let recursive = ctors.iter().any(|c| {
        let mut ty = c.d.ty;
        while let Node::Pi(a, b) = input.t.nodes[ty as usize] {
            if has_occ(&input.t, a, &names) {
                return true;
            }
            ty = b;
        }
        false
    });
    for i in inds {
        let actual = ctors
            .iter()
            .filter(|c| c.induct == i.d.name)
            .map(|c| c.d.name)
            .collect::<Vec<_>>();
        if actual != i.ctors {
            return Err("constructor list or recursion metadata mismatch".into());
        }
        let mut d = i.d.clone();
        d.kind = Kind::Inductive {
            params: np,
            indices: i.indices,
            ctors: i.ctors.clone(),
            recursive,
            all: names.clone(),
        };
        input.env.insert(d)?;
    }
    let mut ck = Checker::new(&mut input.t, &input.env, &mut input.checks, ps.clone());
    ck.locals = saved_locals;
    let mut reflexive = false;
    for c in ctors {
        ck.infer_sort(c.d.ty, true)?;
        let (values, ty) = ck.telescope(c.d.ty, |ck, count, a| {
            if count < np {
                let p = params[count];
                let pt = ck.infer(p, false)?;
                if !ck.defeq(a, pt)? {
                    return Err("constructor parameter type mismatch".into());
                }
                return Ok(Some(p));
            }
            let u = ck.infer_sort(a, false)?;
            if !ck.t.level_eq(result, 0) && !ck.t.level_le(u, result) {
                return Err("constructor field universe too large".into());
            }
            positive(ck, a, inds, &params, &levels)?;
            if matches!(ck.t.nodes[a as usize], Node::Pi(..)) && has_occ(ck.t, a, &names) {
                reflexive = true;
            }
            Ok(Some(ck.local(a, None)))
        })?;
        let count = values.len();
        let Some((idx, _)) = ind_app(&mut ck, ty, inds, &params, &levels) else {
            return Err("invalid constructor result".into());
        };
        if inds[idx].d.name != c.induct
            || count < np
            || count - np != c.fields
            || inds[idx].ctors.get(c.index) != Some(&c.d.name)
        {
            return Err("constructor metadata mismatch".into());
        }
    }
    let saved_locals = ck.locals.clone();
    drop(ck);
    for c in ctors {
        let mut d = c.d.clone();
        d.kind = Kind::Constructor {
            induct: c.induct,
            params: np,
            fields: c.fields,
        };
        input.env.insert(d)?;
    }
    let mut ck = Checker::new(&mut input.t, &input.env, &mut input.checks, ps.clone());
    ck.locals = saved_locals;
    let mut only_prop = !ck.t.positive(result);
    if only_prop && inds.len() == 1 {
        only_prop = ctors.len() > 1;
        if ctors.len() == 1 {
            let (fields, ret) = ctor_fields(&mut ck, &ctors[0], &params)?;
            let (_, ra) = ck.t.spine(ret);
            for f in fields {
                let ft = ck.infer(f, false)?;
                if !ck.is_prop(ft)? && !ra.contains(&f) {
                    only_prop = true;
                }
            }
        }
    }
    let k = inds.len() == 1 && ck.t.level_eq(result, 0) && ctors.len() == 1 && ctors[0].fields == 0;
    drop(ck);
    let mut recps = ps.clone();
    let elim = if only_prop {
        0
    } else {
        let mut s = "u".to_string();
        let mut idx = 1;
        while ps
            .iter()
            .any(|&p| input.env.names[p as usize].as_ref() == s)
        {
            s = format!("u{idx}");
            idx += 1;
        }
        let n = input.env.name(&s);
        recps.insert(0, n);
        input.t.level(Univ::Param(n))
    };
    let reclevels = recps
        .iter()
        .map(|&n| input.t.level(Univ::Param(n)))
        .collect::<Vec<_>>();
    let mut ck = Checker::new(&mut input.t, &input.env, &mut input.checks, recps.clone());
    // Recreate the global parameters in this fresh local context.
    let mut params = Vec::new();
    let mut ty = inds[0].d.ty;
    for _ in 0..np {
        let (a, b) = ck.pi(ty)?;
        let x = ck.local(a, None);
        params.push(x);
        ty = ck.t.subst(b, x);
    }
    struct Info {
        indices: Vec<Expr>,
        major: Expr,
        motive: Expr,
    }
    let mut infos = Vec::new();
    let mut motives = Vec::new();
    for i in inds {
        let mut ty = i.d.ty;
        for &p in &params {
            let (_, b) = ck.pi(ty)?;
            ty = ck.t.subst(b, p);
        }
        let mut indices = Vec::new();
        loop {
            ty = ck.whnf(ty)?;
            let Node::Pi(a, b) = ck.t.nodes[ty as usize] else {
                break;
            };
            let x = ck.local(a, None);
            indices.push(x);
            ty = ck.t.subst(b, x);
        }
        let cf = ck.t.constant(i.d.name, &levels);
        let it = ck.t.apps(cf, &params);
        let it = ck.t.apps(it, &indices);
        let major = ck.local(it, None);
        let sort = ck.t.node(Node::Sort(elim));
        let mt = ck.bind(&[major], sort, false);
        let mt = ck.bind(&indices, mt, false);
        let motive = ck.local(mt, None);
        motives.push(motive);
        infos.push(Info {
            indices,
            major,
            motive,
        });
    }
    let mut minors = Vec::new();
    // Each constructor's fields, and its recursive ones with their
    // arguments, for its minor premise and its computation rule.
    let mut ctor_args = Vec::new();
    for c in ctors {
        let (fields, ret) = ctor_fields(&mut ck, c, &params)?;
        let (idx, is) =
            ind_app(&mut ck, ret, inds, &params, &levels).ok_or("invalid constructor return")?;
        let cf = ck.t.constant(c.d.name, &levels);
        let cv = ck.t.apps(cf, &params);
        let cv = ck.t.apps(cv, &fields);
        let mt = ck.t.apps(motives[idx], &is);
        let mt = ck.t.app(mt, cv);
        let mut ihs = Vec::new();
        let mut recursive = Vec::new();
        for &f in &fields {
            let ft = ck.infer(f, false)?;
            if let Some((idx, is, xs)) = rec_arg(&mut ck, ft, inds, &params, &levels)? {
                let m = ck.t.apps(motives[idx], &is);
                let fx = ck.t.apps(f, &xs);
                let it = ck.t.app(m, fx);
                let it = ck.bind(&xs, it, false);
                ihs.push(ck.local(it, None));
                recursive.push((f, idx, is, xs));
            }
        }
        let mt = ck.bind(&ihs, mt, false);
        let mt = ck.bind(&fields, mt, false);
        minors.push(ck.local(mt, None));
        ctor_args.push((fields, recursive));
    }
    let mut generated = Vec::new();
    let mut minor_idx = 0;
    for (idx, i) in inds.iter().enumerate() {
        let info = &infos[idx];
        let ret = ck.t.apps(info.motive, &info.indices);
        let ret = ck.t.app(ret, info.major);
        let ty = ck.bind(&[info.major], ret, false);
        let ty = ck.bind(&info.indices, ty, false);
        let ty = ck.bind(&minors, ty, false);
        let ty = ck.bind(&motives, ty, false);
        let ty = ck.bind(&params, ty, false);
        let mut rules = Vec::new();
        for (c, (fields, recursive)) in ctors.iter().zip(&ctor_args) {
            if c.induct != i.d.name {
                continue;
            }
            let mut ihs = Vec::new();
            for (f, j, is, xs) in recursive {
                let r = ck.t.constant(recnames[*j], &reclevels);
                let r = ck.t.apps(r, &params);
                let r = ck.t.apps(r, &motives);
                let r = ck.t.apps(r, &minors);
                let r = ck.t.apps(r, is);
                let fx = ck.t.apps(*f, xs);
                let r = ck.t.app(r, fx);
                ihs.push(ck.bind(xs, r, true));
            }
            let rhs = ck.t.apps(minors[minor_idx], fields);
            let rhs = ck.t.apps(rhs, &ihs);
            let rhs = ck.bind(&fields, rhs, true);
            let rhs = ck.bind(&minors, rhs, true);
            let rhs = ck.bind(&motives, rhs, true);
            let rhs = ck.bind(&params, rhs, true);
            rules.push(Rule {
                ctor: c.d.name,
                nfields: fields.len(),
                rhs,
            });
            minor_idx += 1;
        }
        generated.push(Decl {
            name: recnames[idx],
            params: recps.clone(),
            ty,
            kind: Kind::Recursor {
                params: np,
                indices: i.indices,
                motives: inds.len(),
                minors: minors.len(),
                rules,
                k,
                induct: i.d.name,
            },
            unsafe_: false,
            partial: false,
        });
    }
    drop(ck);
    for d in &generated {
        input.env.insert(d.clone())?;
    }
    check_computation_rules(input, &generated)?;
    Ok((generated, recursive, reflexive))
}
/// Verify subject reduction for each independently generated computation rule.
fn check_computation_rules(input: &mut Input, recs: &[Decl]) -> Result<()> {
    for d in recs {
        let Kind::Recursor {
            params,
            indices,
            motives,
            minors,
            rules,
            ..
        } = &d.kind
        else {
            unreachable!()
        };
        let us = d
            .params
            .iter()
            .map(|&p| input.t.level(Univ::Param(p)))
            .collect::<Vec<_>>();
        let mut ck = Checker::new(
            &mut input.t,
            &input.env,
            &mut input.checks,
            d.params.clone(),
        );
        ck.infer_sort(d.ty, true)?;
        let leading = params + motives + minors + indices;
        let (mut prefix, rest) =
            ck.telescope(
                d.ty,
                |ck, i, a| Ok((i < leading).then(|| ck.local(a, None))),
            )?;
        if prefix.len() < leading {
            return Err("recursor type has fewer binders than its arguments".into());
        }
        prefix.truncate(params + motives + minors);
        let (major_ty, _) = ck.pi(rest)?;
        let (major_fn, major_args) = ck.t.spine(major_ty);
        let Node::Const(major_name, cls) = ck.t.nodes[major_fn as usize].clone() else {
            return Err("recursor major is not inductive".into());
        };
        for rule in rules {
            let ctor = input.env.get(rule.ctor)?;
            let Kind::Constructor {
                params: ctor_params,
                induct,
                ..
            } = ctor.kind
            else {
                return Err("computation rule refers to non-constructor".into());
            };
            if induct != major_name || major_args.len() < ctor_params {
                return Err("computation rule constructor belongs to another inductive".into());
            }
            let cty = ck.t.instantiate_levels(ctor.ty, &ctor.params, &cls);
            let (ps, mut cty) =
                ck.telescope(cty, |_, i, _| Ok(major_args[..ctor_params].get(i).copied()))?;
            if ps.len() < ctor_params {
                return Err("constructor has fewer parameters than its inductive".into());
            }
            let mut fields = Vec::new();
            loop {
                let (fs, rest) = ck.telescope(cty, |ck, _, a| Ok(Some(ck.local(a, None))))?;
                fields.extend(fs);
                cty = ck.whnf(rest)?;
                if !matches!(ck.t.nodes[cty as usize], Node::Pi(..)) {
                    break;
                }
            }
            let (_, retargs) = ck.t.spine(cty);
            if retargs.len() < ctor_params {
                return Err("computation rule constructor result arity".into());
            }
            let cf = ck.t.constant(ctor.name, &cls);
            let cv = ck.t.apps(cf, &major_args[..ctor_params]);
            let cv = ck.t.apps(cv, &fields);
            let rf = ck.t.constant(d.name, &us);
            let lhs = ck.t.apps(rf, &prefix);
            let lhs = ck.t.apps(lhs, &retargs[ctor_params..]);
            let lhs = ck.t.app(lhs, cv);
            let expected = ck.infer(lhs, true)?;
            let rhs = ck.t.apps(rule.rhs, &prefix);
            let rhs = ck.t.apps(rhs, &fields);
            let actual = ck.infer(rhs, true)?;
            if !ck.defeq(actual, expected)? {
                return Err("generated computation rule does not preserve types".into());
            }
        }
    }
    Ok(())
}
fn verify_recs(input: &mut Input, recs: &[Rec], generated: &[Decl], names: &[Name]) -> Result<()> {
    // The stream may leave out recursors of the block, as long as the ones
    // it declares do not reduce to them.
    let omitted = generated
        .iter()
        .map(|g| g.name)
        .filter(|&n| recs.iter().all(|r| r.d.name != n))
        .collect::<Vec<_>>();
    for actual in recs {
        let Kind::Recursor { rules, .. } = &actual.d.kind else {
            unreachable!()
        };
        if rules.iter().any(|r| has_occ(&input.t, r.rhs, &omitted)) {
            return Err("recursor reduces to an undeclared recursor".into());
        }
    }
    for actual in recs {
        if actual.all != names || actual.d.unsafe_ {
            return Err("recursor group mismatch".into());
        }
        let expected = generated
            .iter()
            .find(|d| d.name == actual.d.name)
            .ok_or("unexpected recursor name")?;
        if actual.d.params.len() != expected.params.len() {
            return Err("recursor universe arity mismatch".into());
        }
        let (
            Kind::Recursor {
                params: ap,
                indices: ai,
                motives: am,
                minors: an,
                rules: ar,
                k: ak,
                ..
            },
            Kind::Recursor {
                params: ep,
                indices: ei,
                motives: em,
                minors: en,
                rules: er,
                k: ek,
                ..
            },
        ) = (&actual.d.kind, &expected.kind)
        else {
            unreachable!()
        };
        if (ap, ai, am, an, ak) != (ep, ei, em, en, ek) || ar.len() != er.len() {
            return Err("recursor metadata mismatch".into());
        }
        for (a, e) in ar.iter().zip(er) {
            if a.ctor != e.ctor || a.nfields != e.nfields {
                return Err("recursor rule metadata mismatch".into());
            }
        }
        let us = expected
            .params
            .iter()
            .map(|&n| input.t.level(Univ::Param(n)))
            .collect::<Vec<_>>();
        let actual_ty = input
            .t
            .instantiate_levels(actual.d.ty, &actual.d.params, &us);
        let rhss = ar
            .iter()
            .map(|a| input.t.instantiate_levels(a.rhs, &actual.d.params, &us))
            .collect::<Vec<_>>();
        // A supplied term that is the generated one is as well typed; any
        // other is checked and compared with it.
        let mut seen = FxHashSet::default();
        let ty_same = same_term(&input.t, actual_ty, expected.ty, &mut seen);
        let rules_same = rhss
            .iter()
            .zip(er)
            .map(|(&rhs, e)| same_term(&input.t, rhs, e.rhs, &mut seen))
            .collect::<Vec<_>>();
        if ty_same && rules_same.iter().all(|&same| same) {
            continue;
        }
        let mut ck = Checker::new(
            &mut input.t,
            &input.env,
            &mut input.checks,
            expected.params.clone(),
        );
        if !ty_same {
            ck.infer_sort(actual_ty, true)?;
            if !ck.defeq(actual_ty, expected.ty)? {
                return Err(format!(
                    "recursor type mismatch for {}",
                    input.env.names[expected.name as usize]
                )
                .into());
            }
        }
        for ((&rhs, e), same) in rhss.iter().zip(er).zip(rules_same) {
            if same {
                continue;
            }
            ck.infer(rhs, true)?;
            if !ck.defeq(rhs, e.rhs)? {
                return Err("recursor reduction rule mismatch".into());
            }
        }
    }
    // The supplied terms have now been checked against the independently generated package.
    // Keep them so the scratch expressions produced by elaboration can be reclaimed.
    for actual in recs {
        let mut d = actual.d.clone();
        let generated = generated.iter().find(|g| g.name == d.name).unwrap();
        if let (Kind::Recursor { induct: a, .. }, Kind::Recursor { induct: b, .. }) =
            (&mut d.kind, &generated.kind)
        {
            *a = *b;
        }
        input.env.decls.insert(d.name, std::sync::Arc::new(d));
    }
    Ok(())
}

struct Nested {
    params: Vec<Expr>,
    locals: Vec<(Expr, Option<Expr>)>,
    levels: Vec<Level>,
    ps: Vec<Name>,
    np: usize,
    inds: Vec<Ind>,
    ctors: Vec<Ctor>,
    mapping: Vec<(Name, Expr)>,
    ctor_mapping: Vec<(Name, Name, Name)>,
    next: usize,
    /// Results of `replace`, which do not change once computed: a nested
    /// occurrence met again finds the auxiliary made for it.
    replaced: FxHashMap<Expr, Expr>,
}
impl Nested {
    fn bind(&self, input: &mut Input, e: Expr, lambda: bool) -> Expr {
        let mut ck = Checker::new(&mut input.t, &input.env, &mut input.checks, self.ps.clone());
        ck.locals = self.locals.clone();
        ck.bind(&self.params, e, lambda)
    }
    fn instantiate_params(&self, input: &mut Input, mut e: Expr, params: &[Expr]) -> Result<Expr> {
        for &p in params {
            let Node::Pi(_, b) = input.t.nodes[e as usize] else {
                return Err("nested type has fewer parameters than declared".into());
            };
            e = input.t.subst(b, p);
        }
        Ok(e)
    }
    fn replace(&mut self, input: &mut Input, e: Expr) -> Result<Expr> {
        if let Some(&r) = self.replaced.get(&e) {
            return Ok(r);
        }
        let r = self.replace_uncached(input, e)?;
        self.replaced.insert(e, r);
        Ok(r)
    }
    fn replace_uncached(&mut self, input: &mut Input, e: Expr) -> Result<Expr> {
        let (f, args) = input.t.spine(e);
        if let Node::Const(n, us) = input.t.nodes[f as usize].clone()
            && let Some(d) = input.env.decls.get(&n).cloned()
            && let Kind::Inductive { params, all, .. } = &d.kind
        {
            let np = *params;
            if args.len() >= np
                && args[..np].iter().any(|&a| {
                    has_occ(
                        &input.t,
                        a,
                        &self.inds.iter().map(|i| i.d.name).collect::<Vec<_>>(),
                    )
                })
            {
                if args[..np].iter().any(|&a| input.t.meta[a as usize].loose > 0) {
                    return Err("nested parameters contain local variables".into());
                }
                let nested = input.t.apps(f, &args[..np]);
                if let Some(&(aux, _)) = self
                    .mapping
                    .iter()
                    .find(|(_, x)| input.t.same_structure(*x, nested))
                {
                    let aux = input.t.constant(aux, &self.levels);
                    let aux = input.t.apps(aux, &self.params);
                    return Ok(input.t.apps(aux, &args[np..]));
                }
                let mut result = None;
                for &j in all {
                    let jd = input.env.get(j)?.clone();
                    let Kind::Inductive {
                        indices, ctors: cs, ..
                    } = &jd.kind
                    else {
                        return Err("nested mutual group is not inductive".into());
                    };
                    let aux = loop {
                        let prefix = input.env.name("_nested");
                        let base = input.env.replace_prefix(j, 0, prefix).unwrap();
                        let aux = input.env.append_after(base, &self.next.to_string());
                        self.next += 1;
                        if !input.env.decls.contains_key(&aux)
                            && !self.inds.iter().any(|i| i.d.name == aux)
                        {
                            break aux;
                        }
                    };
                    let jf = input.t.constant(j, &us);
                    let nested = input.t.apps(jf, &args[..np]);
                    self.mapping.push((aux, nested));
                    let mut ty = input.t.instantiate_levels(jd.ty, &jd.params, &us);
                    ty = self.instantiate_params(input, ty, &args[..np])?;
                    ty = self.bind(input, ty, false);
                    let mut auxctors = Vec::new();
                    for (idx, &cn) in cs.iter().enumerate() {
                        let cd = input.env.get(cn)?.clone();
                        let an = input
                            .env
                            .replace_prefix(cn, j, aux)
                            .ok_or("constructor is outside inductive namespace")?;
                        let mut cty = input.t.instantiate_levels(cd.ty, &cd.params, &us);
                        cty = self.instantiate_params(input, cty, &args[..np])?;
                        cty = self.bind(input, cty, false);
                        let mut arity = 0;
                        let mut t = cty;
                        while let Node::Pi(_, b) = input.t.nodes[t as usize] {
                            arity += 1;
                            t = b;
                        }
                        if arity < self.np {
                            return Err("nested constructor arity".into());
                        }
                        let d = Decl {
                            name: an,
                            params: self.ps.clone(),
                            ty: cty,
                            kind: Kind::Axiom,
                            unsafe_: false,
                            partial: false,
                        };
                        self.ctors.push(Ctor {
                            d,
                            induct: aux,
                            index: idx,
                            params: self.np,
                            fields: arity - self.np,
                        });
                        auxctors.push(an);
                        self.ctor_mapping.push((an, cn, aux));
                    }
                    self.inds.push(Ind {
                        d: Decl {
                            name: aux,
                            params: self.ps.clone(),
                            ty,
                            kind: Kind::Axiom,
                            unsafe_: false,
                            partial: false,
                        },
                        params: self.np,
                        indices: *indices,
                        ctors: auxctors,
                        nested: 0,
                        recursive: false,
                        reflexive: false,
                        all: Vec::new(),
                    });
                    if j == n {
                        let aux = input.t.constant(aux, &self.levels);
                        let aux = input.t.apps(aux, &self.params);
                        result = Some(input.t.apps(aux, &args[np..]));
                    }
                }
                return result.ok_or_else(|| "nested mutual group missing its member".into());
            }
        }
        let node = match input.t.nodes[e as usize].clone() {
            Node::App(a, b) => Node::App(self.replace(input, a)?, self.replace(input, b)?),
            Node::Pi(a, b) => Node::Pi(self.replace(input, a)?, self.replace(input, b)?),
            Node::Lam(a, b) => Node::Lam(self.replace(input, a)?, self.replace(input, b)?),
            Node::Let(a, b, c) => Node::Let(
                self.replace(input, a)?,
                self.replace(input, b)?,
                self.replace(input, c)?,
            ),
            Node::Proj(n, i, a) => Node::Proj(n, i, self.replace(input, a)?),
            n => n,
        };
        Ok(input.t.node(node))
    }
    fn restore(&self, input: &mut Input, e: Expr, recmap: &[(Name, Name)]) -> Result<Expr> {
        let (f, args) = input.t.spine(e);
        if let Node::Const(n, us) = input.t.nodes[f as usize].clone() {
            if let Some(&(_, new)) = recmap.iter().find(|(old, _)| *old == n) {
                let nf = input.t.constant(new, &us);
                let args = args
                    .iter()
                    .map(|&a| self.restore(input, a, recmap))
                    .collect::<Result<Vec<_>>>()?;
                return Ok(input.t.apps(nf, &args));
            }
            let (aux, nf) = if let Some(&(_, base)) = self.mapping.iter().find(|(aux, _)| *aux == n)
            {
                (n, base)
            } else if let Some(&(_, old, aux)) =
                self.ctor_mapping.iter().find(|(an, _, _)| *an == n)
            {
                let base = self
                    .mapping
                    .iter()
                    .find(|(an, _)| *an == aux)
                    .ok_or("missing nested mapping")?
                    .1;
                let (f, args) = input.t.spine(base);
                let Node::Const(_, us) = input.t.nodes[f as usize].clone() else {
                    unreachable!()
                };
                let cf = input.t.constant(old, &us);
                (aux, input.t.apps(cf, &args))
            } else {
                (0, e)
            };
            if aux != 0 {
                if args.len() < self.np {
                    return Err("auxiliary nested occurrence missing parameters".into());
                }
                // Mapping values use the global parameters; bind then instantiate with this occurrence's arguments.
                let template = self.bind(input, nf, true);
                let mut nf = template;
                for &a in &args[..self.np] {
                    let Node::Lam(_, body) = input.t.nodes[nf as usize] else {
                        return Err("invalid nested restoration template".into());
                    };
                    let a = self.restore(input, a, recmap)?;
                    nf = input.t.subst(body, a);
                }
                let extra = args[self.np..]
                    .iter()
                    .map(|&a| self.restore(input, a, recmap))
                    .collect::<Result<Vec<_>>>()?;
                return Ok(input.t.apps(nf, &extra));
            }
        }
        let node = match input.t.nodes[e as usize].clone() {
            Node::App(a, b) => Node::App(
                self.restore(input, a, recmap)?,
                self.restore(input, b, recmap)?,
            ),
            Node::Pi(a, b) => Node::Pi(
                self.restore(input, a, recmap)?,
                self.restore(input, b, recmap)?,
            ),
            Node::Lam(a, b) => Node::Lam(
                self.restore(input, a, recmap)?,
                self.restore(input, b, recmap)?,
            ),
            Node::Let(a, b, c) => Node::Let(
                self.restore(input, a, recmap)?,
                self.restore(input, b, recmap)?,
                self.restore(input, c, recmap)?,
            ),
            Node::Proj(n, i, a) => Node::Proj(n, i, self.restore(input, a, recmap)?),
            n => n,
        };
        Ok(input.t.node(node))
    }
    fn restore_binders(
        &self,
        input: &mut Input,
        mut e: Expr,
        recmap: &[(Name, Name)],
    ) -> Result<Expr> {
        let lambda = matches!(input.t.nodes[e as usize], Node::Lam(..));
        for &p in &self.params {
            let body = match input.t.nodes[e as usize] {
                Node::Pi(_, b) | Node::Lam(_, b) => b,
                _ => return Err("nested restoration missing binder".into()),
            };
            e = input.t.subst(body, p);
        }
        let e = self.restore(input, e, recmap)?;
        Ok(self.bind(input, e, lambda))
    }
}
fn generate_nested(
    input: &mut Input,
    inds: &[Ind],
    ctors: &[Ctor],
    recnames: &[Name],
) -> Result<(Vec<Decl>, bool, bool)> {
    let np = inds[0].params;
    let ps = inds[0].d.params.clone();
    let levels = ps
        .iter()
        .map(|&n| input.t.level(Univ::Param(n)))
        .collect::<Vec<_>>();
    let mut ck = Checker::new(&mut input.t, &input.env, &mut input.checks, ps.clone());
    let mut params = Vec::new();
    let mut ty = inds[0].d.ty;
    for _ in 0..np {
        let Node::Pi(a, b) = ck.t.nodes[ty as usize] else {
            return Err("inductive has too few parameter binders".into());
        };
        let p = ck.local(a, None);
        params.push(p);
        ty = ck.t.subst(b, p);
    }
    let locals = ck.locals.clone();
    drop(ck);
    let mut nested = Nested {
        params,
        locals,
        levels,
        ps,
        np,
        inds: inds.to_vec(),
        ctors: ctors.to_vec(),
        mapping: Vec::new(),
        ctor_mapping: Vec::new(),
        next: 1,
        replaced: FxHashMap::default(),
    };
    let mut idx = 0;
    while idx < nested.ctors.len() {
        let c = nested.ctors[idx].clone();
        let ty = nested.instantiate_params(input, c.d.ty, &nested.params)?;
        let ty = nested.replace(input, ty)?;
        nested.ctors[idx].d.ty = nested.bind(input, ty, false);
        idx += 1;
    }
    let nnested = nested.mapping.len();
    if inds.iter().any(|i| i.nested != nnested) {
        return Err("nested inductive count mismatch".into());
    }
    if nnested == 0 {
        return generate(input, inds, ctors, recnames);
    }
    for i in &mut nested.inds {
        i.nested = nnested;
    }
    let mut auxrecnames = recnames.to_vec();
    let mut recmap = Vec::new();
    for (idx, i) in nested.inds[inds.len()..].iter().enumerate() {
        let old = input.env.str_name(i.d.name, "rec");
        let new = input
            .env
            .str_name(inds[0].d.name, &format!("rec_{}", idx + 1));
        if input.env.decls.contains_key(&new) {
            return Err("nested recursor name collision".into());
        }
        auxrecnames.push(old);
        recmap.push((old, new));
    }
    let original = input.env.decls.clone();
    let (generated, recursive, reflexive) =
        generate(input, &nested.inds, &nested.ctors, &auxrecnames)?;
    let mut restored = Vec::new();
    for d in generated {
        let name = recmap
            .iter()
            .find(|(old, _)| *old == d.name)
            .map_or(d.name, |(_, new)| *new);
        let ty = nested.restore_binders(input, d.ty, &recmap)?;
        let Kind::Recursor {
            params,
            indices,
            motives,
            minors,
            rules,
            k,
            induct,
        } = d.kind
        else {
            unreachable!()
        };
        let mut newrules = Vec::new();
        for rule in rules {
            let ctor = nested
                .ctor_mapping
                .iter()
                .find(|(aux, _, _)| *aux == rule.ctor)
                .map_or(rule.ctor, |(_, old, _)| *old);
            let rhs = nested.restore_binders(input, rule.rhs, &recmap)?;
            newrules.push(Rule {
                ctor,
                nfields: rule.nfields,
                rhs,
            });
        }
        let induct = nested
            .mapping
            .iter()
            .find(|(aux, _)| *aux == induct)
            .map_or(induct, |(_, e)| {
                let (f, _) = input.t.head_arity(*e);
                if let Node::Const(n, _) = input.t.nodes[f as usize] {
                    n
                } else {
                    unreachable!()
                }
            });
        restored.push(Decl {
            name,
            params: d.params,
            ty,
            kind: Kind::Recursor {
                params,
                indices,
                motives,
                minors,
                rules: newrules,
                k,
                induct,
            },
            unsafe_: false,
            partial: false,
        });
    }
    input.env.decls = original;
    // The group's recursors are declared again, with their own types.
    input.checks = Store::default();
    let names = inds.iter().map(|i| i.d.name).collect::<Vec<_>>();
    for i in inds {
        let mut d = i.d.clone();
        d.kind = Kind::Inductive {
            params: np,
            indices: i.indices,
            ctors: i.ctors.clone(),
            recursive,
            all: names.clone(),
        };
        input.env.insert(d)?;
    }
    for c in ctors {
        let mut d = c.d.clone();
        d.kind = Kind::Constructor {
            induct: c.induct,
            params: np,
            fields: c.fields,
        };
        input.env.insert(d)?;
    }
    for d in &restored {
        input.env.insert(d.clone())?;
    }
    let mut ck = Checker::new(
        &mut input.t,
        &input.env,
        &mut input.checks,
        inds[0].d.params.clone(),
    );
    for c in ctors {
        ck.infer_sort(c.d.ty, true)?;
    }
    drop(ck);
    for d in &restored {
        let mut ck = Checker::new(
            &mut input.t,
            &input.env,
            &mut input.checks,
            d.params.clone(),
        );
        ck.infer_sort(d.ty, true)?;
        if let Kind::Recursor { rules, .. } = &d.kind {
            for rule in rules {
                ck.infer(rule.rhs, true)?;
            }
        }
    }
    check_computation_rules(input, &restored)?;
    Ok((restored, recursive, reflexive))
}
