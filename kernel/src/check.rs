use crate::{env::*, term::*};
use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};
use rustc_hash::{FxHashMap, FxHashSet};
pub type Result<T> = std::result::Result<T, crate::error::Error>;
/// One step of conversion checking: a verdict, or an equivalent pair to compare next.
enum Step {
    Done(bool),
    Next(Expr, Expr),
}
pub struct Checker<'a> {
    pub t: &'a mut Terms,
    pub env: &'a Environment,
    pub params: Vec<Name>,
    pub unsafe_: bool,
    pub partial: bool,
    pub locals: Vec<(Expr, Option<Expr>)>,
    infer: FxHashMap<(Expr, bool), Expr>,
    whnf: FxHashMap<Expr, Expr>,
    core: FxHashMap<(Expr, bool), Expr>,
    unfolded: FxHashMap<Expr, Expr>,
    equal: FxHashMap<(Expr, Expr, bool), bool>,
    active: FxHashSet<(Expr, Expr, bool)>,
    eager: bool,
    normalizing: FxHashSet<Expr>,
    native: FxHashMap<Name, bool>,
    reusable_locals: FxHashMap<Expr, Vec<u32>>,
    result_sorts: FxHashMap<Name, Option<(usize, Level)>>,
}
impl<'a> Checker<'a> {
    pub fn new(t: &'a mut Terms, env: &'a Environment, params: Vec<Name>) -> Self {
        Self {
            t,
            env,
            params,
            unsafe_: false,
            partial: false,
            locals: Vec::new(),
            infer: FxHashMap::default(),
            whnf: FxHashMap::default(),
            core: FxHashMap::default(),
            unfolded: FxHashMap::default(),
            equal: FxHashMap::default(),
            active: FxHashSet::default(),
            eager: false,
            normalizing: FxHashSet::default(),
            native: FxHashMap::default(),
            reusable_locals: FxHashMap::default(),
            result_sorts: FxHashMap::default(),
        }
    }
    pub fn show(&self, e: Expr, depth: usize) -> String {
        if depth == 0 {
            return format!("#{e}");
        }
        let sub = |e| self.show(e, depth - 1);
        match &self.t.nodes[e as usize] {
            Node::Bound(i) => format!("b{i}"),
            Node::Free(i) => format!("x{i}"),
            Node::Sort(l) => format!("Sort({:?})", self.t.levels[*l as usize]),
            Node::Const(n, us) => format!("{}.{us:?}", self.env.names[*n as usize]),
            Node::App(f, a) => format!("({} {})", sub(*f), sub(*a)),
            Node::Pi(a, b) => format!("(Pi {} {})", sub(*a), sub(*b)),
            Node::Lam(a, b) => format!("(fun {} {})", sub(*a), sub(*b)),
            Node::Let(a, v, b) => format!("(let {} := {}; {})", sub(*a), sub(*v), sub(*b)),
            Node::Proj(n, i, a) => format!("{}.{}({})", self.env.names[*n as usize], i, sub(*a)),
            Node::Nat(n) => n.to_string(),
            Node::Str(s) => format!("{s:?}"),
        }
    }
    pub fn local(&mut self, ty: Expr, val: Option<Expr>) -> Expr {
        let i = u32::try_from(self.locals.len()).expect("local context exhausted its index type");
        self.locals.push((ty, val));
        if val.is_none() {
            self.reusable_locals.entry(ty).or_default().push(i);
        }
        self.t.node(Node::Free(i))
    }
    /// Reuse an arbitrary local of exactly the same type only when its index
    /// is above every free index in the expressions being opened. Its type is
    /// immutable, and the checked bound guarantees freshness for those terms.
    fn fresh_local(&mut self, ty: Expr, minimum: u32) -> Expr {
        let minimum = minimum.max(self.t.free[ty as usize]);
        if let Some(candidates) = self.reusable_locals.get(&ty) {
            for &i in candidates {
                if i >= minimum && self.locals.get(i as usize) == Some(&(ty, None)) {
                    return self.t.node(Node::Free(i));
                }
            }
        }
        self.local(ty, None)
    }
    pub fn bind(&mut self, vars: &[Expr], mut body: Expr, lambda: bool) -> Expr {
        for &v in vars.iter().rev() {
            let Node::Free(i) = self.t.nodes[v as usize] else {
                unreachable!()
            };
            body = self.t.abstract_free(body, i, 0);
            let ty = self.locals[i as usize].0;
            body = self.t.node(if lambda {
                Node::Lam(ty, body)
            } else {
                Node::Pi(ty, body)
            });
        }
        body
    }
    pub fn sort(&mut self, e: Expr) -> Result<Level> {
        let e = self.whnf(e)?;
        if let Node::Sort(l) = self.t.nodes[e as usize] {
            Ok(l)
        } else {
            Err(format!("sort expected at expression {e}").into())
        }
    }
    pub fn pi(&mut self, e: Expr) -> Result<(Expr, Expr)> {
        let e = self.whnf(e)?;
        if let Node::Pi(a, b) = self.t.nodes[e as usize] {
            Ok((a, b))
        } else {
            Err(format!("function type expected at expression {e}").into())
        }
    }
    pub fn is_prop(&mut self, e: Expr) -> Result<bool> {
        if self.t.loose[e as usize] > 0 {
            return Err("loose bound variable".into());
        }
        let (head, arity) = self.t.head_arity(e);
        if let Node::Const(name, levels) = &self.t.nodes[head as usize] {
            let declaration = self.env.get(*name)?;
            if declaration.params.len() == levels.len() {
                let shape = *self.result_sorts.entry(*name).or_insert_with(|| {
                    crate::verified_structural::sort_telescope(&self.t.nodes, declaration.ty)
                });
                if let Some((count, result)) = shape
                    && count == arity
                {
                    let levels = levels.clone();
                    let result = self.t.subst_level(result, &declaration.params, &levels);
                    return Ok(self.t.level_eq(result, 0));
                }
            }
        }
        let ty = self.infer(e, false)?;
        let ty = self.whnf(ty)?;
        Ok(matches!(self.t.nodes[ty as usize],Node::Sort(l) if self.t.level_eq(l,0)))
    }
    pub fn infer(&mut self, e: Expr, check: bool) -> Result<Expr> {
        #[cfg(feature = "diagnostic")]
        let _guard = crate::diagnostic::enter("infer", e);
        if self.t.loose[e as usize] > 0 {
            return Err("loose bound variable".into());
        }
        if let Some(&r) = self.infer.get(&(e, check)) {
            return Ok(r);
        }
        if !check && let Some(&r) = self.infer.get(&(e, true)) {
            return Ok(r);
        }
        if matches!(self.t.nodes[e as usize], Node::Nat(_)) {
            let ty = self.named_const("Nat", &[])?;
            self.infer.insert((e, check), ty);
            return Ok(ty);
        }
        let r = match self.t.nodes[e as usize].clone() {
            Node::Bound(_) => return Err("loose bound variable".into()),
            Node::Free(i) => self.locals.get(i as usize).ok_or("unknown local")?.0,
            Node::Sort(l) => {
                if check && !self.t.level_allowed(l, &self.params) {
                    return Err("undeclared universe parameter".into());
                }
                let l = self.t.succ(l);
                self.t.node(Node::Sort(l))
            }
            Node::Const(n, us) => {
                let d = self.env.get(n)?;
                if d.params.len() != us.len() {
                    return Err(format!(
                        "universe arity mismatch for {}",
                        self.env.names[n as usize]
                    )
                    .into());
                }
                if check {
                    if d.unsafe_ && !self.unsafe_ {
                        return Err("safe declaration uses unsafe constant".into());
                    }
                    if d.partial && !self.partial && !self.unsafe_ {
                        return Err("safe declaration uses partial constant".into());
                    }
                    if us.iter().any(|&l| !self.t.level_allowed(l, &self.params)) {
                        return Err("undeclared universe parameter".into());
                    }
                }
                self.t.instantiate_levels(d.ty, &d.params, &us)
            }
            Node::App(..) => self.infer_application(e, check)?,
            Node::Lam(..) => self.infer_binders(e, true, check)?,
            Node::Pi(..) => self.infer_binders(e, false, check)?,
            Node::Let(dom, val, body) => {
                if check {
                    let dt = self.infer(dom, true)?;
                    self.sort(dt)?;
                    let vt = self.infer(val, true)?;
                    if !self.defeq(vt, dom)? {
                        return Err("let value type mismatch".into());
                    }
                }
                if check {
                    let local = self.local(dom, Some(val));
                    let Node::Free(index) = self.t.nodes[local as usize] else {
                        unreachable!()
                    };
                    let opened = self.t.subst(body, local);
                    let ty = self.infer(opened, true)?;
                    let closed = self.t.abstract_free(ty, index, 0);
                    self.t.subst(closed, val)
                } else {
                    let body = self.t.subst(body, val);
                    self.infer(body, false)?
                }
            }
            Node::Proj(n, i, s) => self.infer_proj(n, i, s, check)?,
            Node::Nat(_) => self.named_const("Nat", &[])?,
            Node::Str(_) => {
                let constructor = self.string_constructor(e, check)?;
                let actual = self.infer(constructor, check)?;
                let expected = self.named_const("String", &[])?;
                if check && !self.defeq(actual, expected)? {
                    return Err("String literal constructor form does not have type String".into());
                }
                expected
            }
        };
        self.infer.insert((e, check), r);
        Ok(r)
    }
    /// Instantiate a function telescope once, rather than repeatedly copying
    /// its entire remaining type after every argument. Domains are instantiated
    /// in their preceding argument context before the ordinary checking step.
    fn infer_application(&mut self, e: Expr, check: bool) -> Result<Expr> {
        let mut head = e;
        let mut args = crate::small_args::Arguments::new();
        while let Node::App(f, a) = self.t.nodes[head as usize] {
            args.push(a);
            head = f;
            if self.infer.contains_key(&(head, check))
                || (!check && self.infer.contains_key(&(head, true)))
            {
                break;
            }
        }
        args.reverse();
        let mut ty = self.infer(head, check)?;
        let mut pending = Vec::new();
        for &a in args.iter() {
            let (domain, body) = match self.t.nodes[ty as usize] {
                Node::Pi(domain, body) => (domain, body),
                _ => {
                    ty = self.t.subst_many(ty, &pending);
                    pending.clear();
                    self.pi(ty)?
                }
            };
            if check {
                let domain = if pending.is_empty() {
                    domain
                } else {
                    self.t.subst_many(domain, &pending)
                };
                let (marker, marker_arity) = self.t.head_arity(a);
                let eager = matches!(self.t.nodes[marker as usize],Node::Const(n,_) if self.env.names[n as usize].as_ref()=="eagerReduce")
                    && marker_arity == 2;
                let previous = self.eager;
                self.eager |= eager;
                let same = self.check_type(a, domain);
                self.eager = previous;
                if !same? {
                    return Err(format!(
                        "application type mismatch at {}: argument {}, expected type {}",
                        self.show(e, 8),
                        self.show(a, 12),
                        self.show(domain, 12)
                    )
                    .into());
                }
            }
            pending.push(a);
            ty = body;
        }
        Ok(self.t.subst_many(ty, &pending))
    }
    /// Check lambdas against their expected function type without building and
    /// then re-opening a second copy of the whole inferred telescope.
    pub fn check_type(&mut self, e: Expr, expected: Expr) -> Result<bool> {
        if let Some(&actual) = self.infer.get(&(e, true)) {
            return self.defeq(actual, expected);
        }
        let mut body = e;
        let mut ty = expected;
        let mut locals = Vec::new();
        let mut floor = 0;
        while let Node::Lam(domain, next) = self.t.nodes[body as usize] {
            let normalized = self.whnf(ty)?;
            let Node::Pi(expected_domain, expected_body) = self.t.nodes[normalized as usize] else {
                break;
            };
            let domain = self.t.subst_many(domain, &locals);
            let domain_type = self.infer(domain, true)?;
            self.sort(domain_type)?;
            if !self.defeq(domain, expected_domain)? {
                return Ok(false);
            }
            let minimum = floor
                .max(self.t.free[next as usize])
                .max(self.t.free[expected_body as usize]);
            let local = self.fresh_local(domain, minimum);
            floor = self.t.free[local as usize];
            locals.push(local);
            ty = self.t.subst(expected_body, local);
            body = next;
        }
        let body = self.t.subst_many(body, &locals);
        let actual = self.infer(body, true)?;
        let accepted = self.defeq(actual, ty)?;
        if accepted {
            self.infer.entry((e, true)).or_insert(expected);
        }
        Ok(accepted)
    }
    /// Open a consecutive binder chain simultaneously. Traversing the entire
    /// remaining body once per binder needlessly makes long telescopes quadratic.
    /// Each domain is still checked in its preceding context, and the final body
    /// receives exactly the fresh locals in outermost-to-innermost order.
    fn infer_binders(&mut self, mut e: Expr, lambda: bool, check: bool) -> Result<Expr> {
        let mut locals = Vec::new();
        let mut universes = Vec::new();
        let mut floor = 0;
        loop {
            let (domain, body) = match self.t.nodes[e as usize] {
                Node::Lam(a, b) if lambda => (a, b),
                Node::Pi(a, b) if !lambda => (a, b),
                _ => break,
            };
            let domain = self.t.subst_many(domain, &locals);
            if !lambda || check {
                let ty = self.infer(domain, check)?;
                universes.push(self.sort(ty)?);
            }
            let local = self.fresh_local(domain, floor.max(self.t.free[body as usize]));
            floor = self.t.free[local as usize];
            locals.push(local);
            e = body;
        }
        let body = self.t.subst_many(e, &locals);
        let ty = self.infer(body, check)?;
        if lambda {
            Ok(self.bind(&locals, ty, false))
        } else {
            let mut level = self.sort(ty)?;
            for domain in universes.into_iter().rev() {
                level = self.t.imax(domain, level);
            }
            Ok(self.t.node(Node::Sort(level)))
        }
    }
    pub fn named_const(&mut self, n: &str, us: &[Level]) -> Result<Expr> {
        let n = *self
            .env
            .name_map
            .get(n)
            .ok_or_else(|| format!("missing literal support: {n}"))?;
        self.env.get(n)?;
        Ok(self.t.constant(n, us))
    }
    fn infer_proj(&mut self, n: Name, idx: u32, s: Expr, check: bool) -> Result<Expr> {
        let st = self.infer(s, check)?;
        let st = self.whnf(st)?;
        let (f, args) = self.t.spine(st);
        let Node::Const(sn, us) = self.t.nodes[f as usize].clone() else {
            return Err("projection from non-structure".into());
        };
        if n != sn {
            return Err("projection structure name mismatch".into());
        }
        let d = self.env.get(n)?;
        let Kind::Inductive {
            params,
            indices,
            ctors,
            ..
        } = &d.kind
        else {
            return Err("projection from non-inductive".into());
        };
        if ctors.len() != 1 || args.len() != params + indices {
            return Err("invalid structure projection".into());
        }
        let c = self.env.get(ctors[0])?;
        let mut ty = self.t.instantiate_levels(c.ty, &c.params, &us);
        for &a in &args[..*params] {
            let (_, b) = self.pi(ty)?;
            ty = self.t.subst(b, a);
        }
        let prop = self.is_prop(st)?;
        for i in 0..idx {
            let (a, b) = self.pi(ty)?;
            if self.t.loose[b as usize] > 0 {
                if prop && !self.is_prop(a)? {
                    return Err("projection depends on data in Prop".into());
                }
                let p = self.t.node(Node::Proj(n, i, s));
                ty = self.t.subst(b, p);
            } else {
                ty = b;
            }
        }
        let (r, _) = self.pi(ty)?;
        if prop && !self.is_prop(r)? {
            return Err("data projection out of Prop".into());
        }
        Ok(r)
    }
    pub fn whnf(&mut self, e: Expr) -> Result<Expr> {
        #[cfg(feature = "diagnostic")]
        let _guard = crate::diagnostic::enter("whnf", e);
        if let Some(&r) = self.whnf.get(&e) {
            return Ok(r);
        }
        if !self.normalizing.insert(e) {
            return Err(format!("cyclic normalization: {}", self.show(e, 6)).into());
        }
        let mut r = e;
        let mut seen = FxHashSet::default();
        loop {
            if !seen.insert(r) {
                return Err("cyclic reduction".into());
            }
            let s = self.whnf_core(r)?;
            if let Some(v) = self.reduce_nat(s)? {
                r = v;
                continue;
            }
            if let Some(u) = self.unfold(s)? {
                r = u;
            } else {
                r = s;
                break;
            }
        }
        self.normalizing.remove(&e);
        self.whnf.insert(e, r);
        Ok(r)
    }
    /// Fuse a syntactic run of beta steps with rebuilding an application.
    /// This is the same simultaneous substitution used by whnf_core_inner.
    fn beta_apps(&mut self, mut function: Expr, args: &[Expr]) -> Expr {
        let mut count = 0;
        while count < args.len() {
            let Node::Lam(_, body) = self.t.nodes[function as usize] else {
                break;
            };
            function = body;
            count += 1;
        }
        if count > 0 {
            function = self.t.subst_many(function, &args[..count]);
        }
        self.t.apps(function, &args[count..])
    }
    pub fn unfold(&mut self, e: Expr) -> Result<Option<Expr>> {
        let (f, args) = self.t.spine(e);
        if let Node::Const(n, us) = self.t.nodes[f as usize].clone() {
            let d = self.env.get(n)?;
            if let Kind::Definition { value, .. } = d.kind {
                if d.unsafe_ || d.partial {
                    return Ok(None);
                }
                let v = if let Some(&v) = self.unfolded.get(&f) {
                    v
                } else {
                    let v = self.t.instantiate_levels(value, &d.params, &us);
                    self.unfolded.insert(f, v);
                    v
                };
                return Ok(Some(self.beta_apps(v, &args)));
            }
        }
        Ok(None)
    }
    pub fn whnf_core(&mut self, e: Expr) -> Result<Expr> {
        self.whnf_core_mode(e, false)
    }
    fn whnf_core_mode(&mut self, e: Expr, cheap_proj: bool) -> Result<Expr> {
        if let Some(&r) = self.core.get(&(e, cheap_proj)) {
            return Ok(r);
        }
        let r = self.whnf_core_inner(e, cheap_proj)?;
        self.core.insert((e, cheap_proj), r);
        Ok(r)
    }
    fn whnf_core_inner(&mut self, e: Expr, cheap_proj: bool) -> Result<Expr> {
        let mut r = e;
        loop {
            match self.t.nodes[r as usize] {
                Node::Let(_, v, b) => r = self.t.subst(b, v),
                Node::Free(i) => {
                    if let Some(v) = self.locals[i as usize].1 {
                        r = v;
                    } else {
                        return Ok(r);
                    }
                }
                Node::Proj(n, i, s) => {
                    let sn = if cheap_proj {
                        self.whnf_core_mode(s, true)?
                    } else {
                        self.whnf(s)?
                    };
                    let sn = if matches!(self.t.nodes[sn as usize], Node::Str(_)) {
                        self.expand_string(sn)?
                    } else {
                        sn
                    };
                    let (f, args) = self.t.spine(sn);
                    if let Node::Const(c, _) = self.t.nodes[f as usize]
                        && let Kind::Constructor { params, induct, .. } = self.env.get(c)?.kind
                        && induct == n
                        && params + (i as usize) < args.len()
                    {
                        r = args[params + i as usize];
                        continue;
                    }
                    return Ok(self.t.node(Node::Proj(n, i, sn)));
                }
                Node::App(_, _) => {
                    let (f, args) = self.t.spine(r);
                    let fnorm = self.whnf_core_mode(f, cheap_proj)?;
                    if let Node::Lam(_, body) = self.t.nodes[fnorm as usize] {
                        let mut count = 1;
                        let mut body = body;
                        while count < args.len() {
                            if let Node::Lam(_, b) = self.t.nodes[body as usize] {
                                body = b;
                                count += 1;
                            } else {
                                break;
                            }
                        }
                        let b = self.t.subst_many(body, &args[..count]);
                        r = self.t.apps(b, &args[count..]);
                        continue;
                    }
                    if fnorm != f {
                        r = self.t.apps(fnorm, &args);
                        continue;
                    }
                    if let Some(v) = self.reduce_builtin(f, &args)? {
                        r = v;
                        continue;
                    }
                    return Ok(r);
                }
                _ => return Ok(r),
            }
        }
    }
    fn reduce_builtin(&mut self, f: Expr, args: &[Expr]) -> Result<Option<Expr>> {
        let Node::Const(n, us) = self.t.nodes[f as usize].clone() else {
            return Ok(None);
        };
        let d = self.env.get(n)?;
        if let Kind::Recursor {
            params,
            indices,
            motives,
            minors,
            rules,
            k,
            induct,
        } = &d.kind
        {
            let major = params + indices + motives + minors;
            if args.len() <= major {
                return Ok(None);
            }
            let mut m = args[major];
            if *k {
                let mt = self.infer(m, false)?;
                let mt = self.whnf(mt)?;
                let (mf, ma) = self.t.spine(mt);
                if let Node::Const(i, ls) = self.t.nodes[mf as usize].clone()
                    && i == *induct
                    && ma.len() >= *params
                    && let Some(rule) = rules.first()
                {
                    let c = self.t.constant(rule.ctor, &ls);
                    let c = self.t.apps(c, &ma[..*params]);
                    let ct = self.infer(c, false)?;
                    if self.defeq(ct, mt)? {
                        m = c;
                    }
                }
            }
            m = self.whnf(m)?;
            m = self.literal_constructor(m)?;
            let (mut cf, mut ca) = self.t.spine(m);
            let ctor = if let Node::Const(c, _) = self.t.nodes[cf as usize] {
                matches!(self.env.get(c)?.kind, Kind::Constructor { .. })
            } else {
                false
            };
            if !ctor && self.nonrec_structure(*induct)? {
                let mt = self.infer(m, false)?;
                let mt = self.whnf(mt)?;
                let (mf, ma) = self.t.spine(mt);
                if matches!(self.t.nodes[mf as usize],Node::Const(i,_) if i==*induct)
                    && (!self.is_prop(mt)? || self.proof_only_structure(mt, *induct, &ma)?)
                {
                    let expanded = self.eta_structure(m, mt, *induct, &ma)?;
                    (cf, ca) = self.t.spine(expanded);
                }
            }
            if let Node::Const(c, _) = self.t.nodes[cf as usize]
                && let Some(rule) = rules.iter().find(|r| r.ctor == c)
            {
                let constructor_decl = self.env.get(c)?;
                let Kind::Constructor {
                    params: ctor_params,
                    fields,
                    ..
                } = constructor_decl.kind
                else {
                    return Ok(None);
                };
                if fields != rule.nfields || ca.len() != ctor_params + fields {
                    return Ok(None);
                }
                // A proposition's proofs all denote the same element. Normalizing
                // a proof therefore does not, by itself, identify its constructor
                // parameters or indices. Establish that the constructor really
                // inhabits the recursor's major premise before using its fields.
                // A universe parameter can be zero, so testing `is_prop` alone
                // would miss polymorphic families. Read the expected premise's
                // universe: normalization of a proof need not retain the
                // constructor's original parameters or universe arguments.
                if !*k {
                    let expected = self.major_premise(d, &us, &args[..major])?;
                    let major_sort = self.infer(expected, false)?;
                    let major_level = self.sort(major_sort)?;
                    if !self.t.positive(major_level) {
                        let constructor = self.t.apps(cf, &ca);
                        let actual = self.infer(constructor, true)?;
                        if !self.same_family_instance(actual, expected)? {
                            return Err(
                                "recursor constructor does not inhabit the major premise".into()
                            );
                        }
                    }
                }
                let rhs = self.t.instantiate_levels(rule.rhs, &d.params, &us);
                let applied = args[..params + motives + minors]
                    .iter()
                    .chain(&ca[ca.len() - rule.nfields..])
                    .chain(&args[major + 1..])
                    .copied()
                    .collect::<Vec<_>>();
                return Ok(Some(self.beta_apps(rhs, &applied)));
            }
            return Ok(None);
        }
        if let Kind::Quot(kind) = &d.kind {
            let (major, fun) = match kind.as_str() {
                "lift" => (5, 3),
                "ind" => (4, 3),
                _ => return Ok(None),
            };
            if args.len() > major {
                let m = self.whnf(args[major])?;
                let (mf, ma) = self.t.spine(m);
                if let Node::Const(c, _) = self.t.nodes[mf as usize]
                    && self.env.names[c as usize].as_ref() == "Quot.mk"
                    && ma.len() == 3
                {
                    if !self.t.positive(us[0]) {
                        let expected = self.major_premise(d, &us, &args[..major])?;
                        let actual = self.infer(m, true)?;
                        if !self.same_family_instance(actual, expected)? {
                            return Err(
                                "quotient constructor does not inhabit the major premise".into()
                            );
                        }
                    }
                    let v = self.t.app(args[fun], ma[2]);
                    return Ok(Some(self.t.apps(v, &args[major + 1..])));
                }
            }
            return Ok(None);
        }
        Ok(None)
    }

    // Keep the family, universe instances, parameters and indices as explicit
    // premises. Equality of two proposition-valued types alone does not identify
    // the constructor parameters needed to justify using its fields.
    fn same_family_instance(&mut self, actual: Expr, expected: Expr) -> Result<bool> {
        let actual = self.whnf(actual)?;
        let expected = self.whnf(expected)?;
        let (af, aa) = self.t.spine(actual);
        let (ef, ea) = self.t.spine(expected);
        let (Node::Const(an, au), Node::Const(en, eu)) = (
            self.t.nodes[af as usize].clone(),
            self.t.nodes[ef as usize].clone(),
        ) else {
            return Ok(false);
        };
        if an != en || au.len() != eu.len() || aa.len() != ea.len() {
            return Ok(false);
        }
        if !au
            .iter()
            .zip(eu.iter())
            .all(|(&a, &e)| self.t.level_eq(a, e))
        {
            return Ok(false);
        }
        for (&a, &e) in aa.iter().zip(ea.iter()) {
            if !self.defeq(a, e)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn major_premise(
        &mut self,
        declaration: &Decl,
        levels: &[Level],
        prefix: &[Expr],
    ) -> Result<Expr> {
        let mut ty = self
            .t
            .instantiate_levels(declaration.ty, &declaration.params, levels);
        for &argument in prefix {
            let (_, body) = self.pi(ty)?;
            ty = self.t.subst(body, argument);
        }
        let (expected, _) = self.pi(ty)?;
        Ok(expected)
    }
    fn reduce_nat(&mut self, e: Expr) -> Result<Option<Expr>> {
        let (f, args) = self.t.spine(e);
        let Node::Const(n, _) = self.t.nodes[f as usize] else {
            return Ok(None);
        };
        let name = self.env.names[n as usize].as_ref();
        if matches!(name, "Lean.reduceNat" | "Lean.reduceBool") && args.len() == 1 {
            if !matches!(self.t.nodes[args[0] as usize], Node::Const(..)) {
                return Ok(None);
            }
            return Err(crate::error::Error::Unsupported(
                "native evaluation requires compiler-only code".into(),
            ));
        }
        if name == "Nat.succ"
            && args.len() == 1
            && let Some(v) = self.nat_value(args[0])?
        {
            return Ok(Some(self.t.node(Node::Nat((v + BigUint::one()).into()))));
        }
        if !name.starts_with("Nat.") || args.len() != 2 {
            return Ok(None);
        }
        let op = &name[4..];
        if !matches!(
            op,
            "add"
                | "sub"
                | "mul"
                | "pow"
                | "div"
                | "mod"
                | "gcd"
                | "beq"
                | "ble"
                | "land"
                | "lor"
                | "xor"
                | "shiftLeft"
                | "shiftRight"
        ) {
            return Ok(None);
        }
        // Binary arithmetic is an optimization of the supplied definitions,
        // not an additional equation authorized by their names. When their
        // transitive defining packages differ from the pinned copies, use
        // ordinary delta/iota reduction instead.
        let authorized = if let Some(&yes) = self.native.get(&n) {
            yes
        } else {
            let yes = crate::native::authorized(self.t, self.env, n);
            self.native.insert(n, yes);
            yes
        };
        if !authorized {
            return Ok(None);
        }
        let Some(a) = self.nat_value(args[0])? else {
            return Ok(None);
        };
        let Some(b) = self.nat_value(args[1])? else {
            return Ok(None);
        };
        if op == "beq" || op == "ble" {
            let yes = if op == "beq" { a == b } else { a <= b };
            return Ok(Some(
                self.named_const(if yes { "Bool.true" } else { "Bool.false" }, &[])?,
            ));
        }
        let v = match op {
            "add" => a + b,
            "sub" => {
                if a >= b {
                    a - b
                } else {
                    BigUint::zero()
                }
            }
            "mul" => a * b,
            "div" => {
                if b.is_zero() {
                    BigUint::zero()
                } else {
                    a / b
                }
            }
            "mod" => {
                if b.is_zero() {
                    a
                } else {
                    a % b
                }
            }
            "gcd" => a.gcd(&b),
            "land" => a & b,
            "lor" => a | b,
            "xor" => a ^ b,
            "pow" => a.pow(b.to_u32().ok_or("exponent too large")?),
            "shiftLeft" => {
                if a.is_zero() {
                    a
                } else {
                    a << b.to_u32().ok_or("shift too large")?
                }
            }
            "shiftRight" => crate::native::shift_right(a, &b),
            _ => unreachable!(),
        };
        Ok(Some(self.t.node(Node::Nat(v.into()))))
    }
    fn nat_value(&mut self, e: Expr) -> Result<Option<BigUint>> {
        let e = self.whnf(e)?;
        match &self.t.nodes[e as usize] {
            Node::Nat(v) => Ok(Some((**v).clone())),
            Node::Const(n, _) if self.env.names[*n as usize].as_ref() == "Nat.zero" => {
                Ok(Some(BigUint::zero()))
            }
            _ => Ok(None),
        }
    }
    fn literal_constructor(&mut self, e: Expr) -> Result<Expr> {
        match &self.t.nodes[e as usize] {
            Node::Nat(v) => {
                if v.is_zero() {
                    self.named_const("Nat.zero", &[])
                } else {
                    let p = self.t.node(Node::Nat((&**v - BigUint::one()).into()));
                    let s = self.named_const("Nat.succ", &[])?;
                    Ok(self.t.app(s, p))
                }
            }
            Node::Str(_) => self.expand_string(e),
            _ => Ok(e),
        }
    }
    fn expand_string(&mut self, e: Expr) -> Result<Expr> {
        let constructor = self.string_constructor(e, false)?;
        self.whnf(constructor)
    }
    fn string_constructor(&mut self, e: Expr, check: bool) -> Result<Expr> {
        let Node::Str(s) = self.t.nodes[e as usize].clone() else {
            return Ok(e);
        };
        let char_ty = self.named_const("Char", &[])?;
        let nil = self.named_const("List.nil", &[0])?;
        let mut list = self.t.app(nil, char_ty);
        // Check from the tail outward. Each later application finds its tail's
        // inference result in the ordinary cache, so a long string does not
        // require a call stack proportional to its length. These are full
        // inference calls in checking mode, not trusted cache insertions.
        self.infer(list, check)?;
        for c in s.chars().rev() {
            let cmk = self.named_const("Char.ofNat", &[])?;
            let nat = self.t.node(Node::Nat(BigUint::from(c as u32).into()));
            let ch = self.t.app(cmk, nat);
            let cons = self.named_const("List.cons", &[0])?;
            list = self.t.apps(cons, &[char_ty, ch, list]);
            self.infer(list, check)?;
        }
        let mk = self.named_const("String.ofList", &[])?;
        let s = self.t.app(mk, list);
        Ok(s)
    }
    pub fn nonrec_structure(&self, n: Name) -> Result<bool> {
        Ok(
            matches!(&self.env.get(n)?.kind,Kind::Inductive{params:_,indices:0,ctors,recursive:false,..} if ctors.len()==1),
        )
    }
    // Proof irrelevance permits replacing a proof-only structure by its projections.
    // Data fields in Prop cannot be projected and must never enter this expansion.
    fn proof_only_structure(&mut self, ty: Expr, n: Name, args: &[Expr]) -> Result<bool> {
        let d = self.env.get(n)?;
        let Kind::Inductive { params, ctors, .. } = &d.kind else {
            return Ok(false);
        };
        if ctors.len() != 1 {
            return Ok(false);
        }
        let c = self.env.get(ctors[0])?;
        let (f, _) = self.t.head_arity(ty);
        let Node::Const(_, us) = self.t.nodes[f as usize].clone() else {
            return Ok(false);
        };
        let mut ct = self.t.instantiate_levels(c.ty, &c.params, &us);
        for &p in &args[..*params] {
            let (_, b) = self.pi(ct)?;
            ct = self.t.subst(b, p);
        }
        loop {
            ct = self.whnf(ct)?;
            let Node::Pi(a, b) = self.t.nodes[ct as usize] else {
                return Ok(true);
            };
            if !self.is_prop(a)? {
                return Ok(false);
            }
            let p = self.fresh_local(a, self.t.free[ct as usize]);
            ct = self.t.subst(b, p);
        }
    }
    fn eta_structure(&mut self, e: Expr, ty: Expr, n: Name, args: &[Expr]) -> Result<Expr> {
        let d = self.env.get(n)?;
        let Kind::Inductive { params, ctors, .. } = &d.kind else {
            unreachable!()
        };
        let c = self.env.get(ctors[0])?;
        let Kind::Constructor { fields, .. } = c.kind else {
            unreachable!()
        };
        let (f, _) = self.t.head_arity(ty);
        let Node::Const(_, us) = self.t.nodes[f as usize].clone() else {
            unreachable!()
        };
        let cf = self.t.constant(c.name, &us);
        let mut r = self.t.apps(cf, &args[..*params]);
        for i in 0..fields {
            let p = self.t.node(Node::Proj(n, i as u32, e));
            r = self.t.app(r, p);
        }
        Ok(r)
    }
    fn nat_predecessor(&mut self, e: Expr) -> Option<Expr> {
        match &self.t.nodes[e as usize] {
            Node::Nat(v) if !v.is_zero() => {
                Some(self.t.node(Node::Nat((&**v - BigUint::one()).into())))
            }
            Node::App(f, a) => match self.t.nodes[*f as usize] {
                Node::Const(n, _) if self.env.names[n as usize].as_ref() == "Nat.succ" => Some(*a),
                _ => None,
            },
            _ => None,
        }
    }
    fn delta_step(&mut self, a: Expr, b: Expr) -> Result<Option<(Expr, Expr)>> {
        let ar = self.delta_rank(a);
        let br = self.delta_rank(b);
        if ar.is_none() && br.is_none() {
            return Ok(None);
        }
        if ar.is_some() && br.is_none() {
            let (bf, _) = self.t.head_arity(b);
            if matches!(self.t.nodes[bf as usize], Node::Proj(..)) {
                let bn = self.whnf_core(b)?;
                if bn != b {
                    return Ok(Some((a, bn)));
                }
            }
            return Ok(Some((self.unfold(a)?.unwrap(), b)));
        }
        if br.is_some() && ar.is_none() {
            let (af, _) = self.t.head_arity(a);
            if matches!(self.t.nodes[af as usize], Node::Proj(..)) {
                let an = self.whnf_core(a)?;
                if an != a {
                    return Ok(Some((an, b)));
                }
            }
            return Ok(Some((a, self.unfold(b)?.unwrap())));
        }
        if ar > br {
            Ok(Some((self.unfold(a)?.unwrap(), b)))
        } else if br > ar {
            Ok(Some((a, self.unfold(b)?.unwrap())))
        } else {
            Ok(Some((self.unfold(a)?.unwrap(), self.unfold(b)?.unwrap())))
        }
    }
    fn delta_rank(&self, e: Expr) -> Option<(u8, u32)> {
        let (f, _) = self.t.head_arity(e);
        let Node::Const(n, _) = self.t.nodes[f as usize] else {
            return None;
        };
        let d = self.env.decls.get(&n)?;
        match d.kind {
            Kind::Definition { hints, .. } if !d.unsafe_ && !d.partial => Some(match hints {
                Hints::Abbrev => (2, 0),
                Hints::Opaque => (0, 0),
                Hints::Regular(height) => (1, height),
            }),
            _ => None,
        }
    }
    fn defeq_key(&self, a: Expr, b: Expr) -> (Expr, Expr, bool) {
        if a < b {
            (a, b, self.eager)
        } else {
            (b, a, self.eager)
        }
    }
    /// Conversion iterates over the steps that replace the compared pair by
    /// an equivalent one (reductions, unfoldings, proof irrelevance), so the
    /// native stack does not grow with the length of a reduction sequence.
    /// Every pair visited this way has the same verdict and is cached with it.
    pub fn defeq(&mut self, a: Expr, b: Expr) -> Result<bool> {
        #[cfg(feature = "diagnostic")]
        let _guard = crate::diagnostic::enter("defeq", a);
        let (mut a, mut b) = (a, b);
        let mut visited = Vec::new();
        let result = loop {
            if a == b
                || crate::verified_node_eq::same(
                    &self.t.nodes[a as usize],
                    &self.t.nodes[b as usize],
                )
            {
                break Ok(true);
            }
            let key = self.defeq_key(a, b);
            if let Some(&r) = self.equal.get(&key) {
                break Ok(r);
            }
            if !self.active.insert(key) {
                break Ok(false);
            }
            visited.push(key);
            match self.defeq_step(a, b) {
                Ok(Step::Done(r)) => break Ok(r),
                Ok(Step::Next(x, y)) => (a, b) = (x, y),
                Err(e) => break Err(e),
            }
        };
        for key in visited {
            self.active.remove(&key);
            if let Ok(r) = result {
                self.equal.insert(key, r);
            }
        }
        if matches!(result, Ok(false)) && std::env::var_os("KERNEL_TRACE_DEFEQ").is_some() {
            eprintln!("defeq false: {} ~ {}", self.show(a, 5), self.show(b, 5));
        }
        result
    }
    /// Compare two argument lists from the last argument to the first, as the
    /// official kernel does: trailing arguments are usually the cheap ones to
    /// tell apart.
    fn defeq_args(&mut self, xs: &[Expr], ys: &[Expr]) -> Result<bool> {
        for (&x, &y) in xs.iter().zip(ys.iter()).rev() {
            if !self.defeq(x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    fn compare_pi_chain(&mut self, mut a: Expr, mut b: Expr) -> Result<Step> {
        let mut locals = Vec::new();
        let mut floor = 0;
        while let (Node::Pi(ad, ab), Node::Pi(bd, bb)) = (
            self.t.nodes[a as usize].clone(),
            self.t.nodes[b as usize].clone(),
        ) {
            let ad = self.t.subst_many(ad, &locals);
            let bd = self.t.subst_many(bd, &locals);
            if !self.defeq(ad, bd)? {
                return Ok(Step::Done(false));
            }
            let minimum = floor
                .max(self.t.free[ab as usize])
                .max(self.t.free[bb as usize])
                .max(self.t.free[bd as usize]);
            let local = self.fresh_local(ad, minimum);
            floor = self.t.free[local as usize];
            locals.push(local);
            a = ab;
            b = bb;
        }
        let a = self.t.subst_many(a, &locals);
        let b = self.t.subst_many(b, &locals);
        Ok(Step::Next(a, b))
    }
    fn defeq_step(&mut self, a: Expr, b: Expr) -> Result<Step> {
        // Binding comparison precedes proof irrelevance, as in the kernel.
        if matches!(self.t.nodes[a as usize], Node::Pi(..))
            && matches!(self.t.nodes[b as usize], Node::Pi(..))
        {
            return self.compare_pi_chain(a, b);
        }
        if let (Node::Lam(ad, ab), Node::Lam(bd, bb)) = (
            self.t.nodes[a as usize].clone(),
            self.t.nodes[b as usize].clone(),
        ) {
            if !self.defeq(ad, bd)? {
                return Ok(Step::Done(false));
            }
            let minimum = self.t.free[ab as usize]
                .max(self.t.free[bb as usize])
                .max(self.t.free[bd as usize]);
            let x = self.fresh_local(ad, minimum);
            let ab = self.t.subst(ab, x);
            let bb = self.t.subst(bb, x);
            if matches!(self.t.nodes[a as usize], Node::Lam(..)) {
                return self.compare_lambda_bodies(ab, bb);
            }
            return Ok(Step::Next(ab, bb));
        }
        if let (Node::Sort(u), Node::Sort(v)) =
            (&self.t.nodes[a as usize], &self.t.nodes[b as usize])
        {
            return Ok(Step::Done(self.t.level_eq(*u, *v)));
        }
        if let (Node::Nat(x), Node::Nat(y)) = (&self.t.nodes[a as usize], &self.t.nodes[b as usize])
        {
            return Ok(Step::Done(x == y));
        }
        if let (Some(x), Some(y)) = (self.nat_predecessor(a), self.nat_predecessor(b)) {
            return Ok(Step::Next(x, y));
        }
        let at = self.infer(a, false)?;
        if self.is_prop(at)? {
            let bt = self.infer(b, false)?;
            return Ok(Step::Next(at, bt));
        }
        let an = self.whnf_core_mode(a, true)?;
        let bn = self.whnf_core_mode(b, true)?;
        if an == bn {
            return Ok(Step::Done(true));
        }
        if an != a || bn != b {
            return Ok(Step::Next(an, bn));
        }
        // Compare equally headed applications before unfolding large definitions.
        let (af, aa) = self.t.spine(a);
        let (bf, ba) = self.t.spine(b);
        let same_head = af == bf
            || match (&self.t.nodes[af as usize], &self.t.nodes[bf as usize]) {
                (Node::Const(n, us), Node::Const(m, vs)) => {
                    n == m
                        && us.len() == vs.len()
                        && us
                            .iter()
                            .zip(vs.iter())
                            .all(|(&u, &v)| self.t.level_eq(u, v))
                }
                _ => false,
            };
        if aa.len() == ba.len()
            && same_head
            && !aa.is_empty()
            && self.delta_rank(a) != Some((2, 0))
            && self.defeq_args(&aa, &ba)?
        {
            return Ok(Step::Done(true));
        }
        match (
            self.t.nodes[a as usize].clone(),
            self.t.nodes[b as usize].clone(),
        ) {
            (Node::Const(n, us), Node::Const(m, vs)) if n == m && us.len() == vs.len() => {
                if us
                    .iter()
                    .zip(vs.iter())
                    .all(|(&u, &v)| self.t.level_eq(u, v))
                {
                    return Ok(Step::Done(true));
                }
            }
            (Node::Proj(n, i, mut x), Node::Proj(m, j, mut y)) if n == m && i == j => loop {
                if x == y {
                    return Ok(Step::Done(true));
                }
                let (xf, xa) = self.t.spine(x);
                let (yf, ya) = self.t.spine(y);
                if xf == yf
                    && xa.len() == ya.len()
                    && self.delta_rank(x).is_some_and(|(k, _)| k == 1)
                    && self.defeq_args(&xa, &ya)?
                {
                    return Ok(Step::Done(true));
                }
                if let Some((nx, ny)) = self.delta_step(x, y)? {
                    x = self.whnf_core_mode(nx, true)?;
                    y = self.whnf_core_mode(ny, true)?;
                    continue;
                }
                let px = self.t.node(Node::Proj(n, i, x));
                let py = self.t.node(Node::Proj(n, i, y));
                let nx = self.whnf_core(px)?;
                let ny = self.whnf_core(py)?;
                if nx != px || ny != py {
                    return Ok(Step::Next(nx, ny));
                }
                if self.defeq(x, y)? {
                    return Ok(Step::Done(true));
                }
                break;
            },
            (Node::Nat(x), Node::Nat(y)) => return Ok(Step::Done(x == y)),
            (Node::Str(x), Node::Str(y)) => return Ok(Step::Done(x == y)),
            _ => {}
        }
        if self.eager || (!self.t.has_free(a) && !self.t.has_free(b)) {
            if let Some(v) = self.reduce_nat(a)? {
                return Ok(Step::Next(v, b));
            }
            if let Some(v) = self.reduce_nat(b)? {
                return Ok(Step::Next(a, v));
            }
        }
        if let Some((au, bu)) = self.delta_step(a, b)? {
            return Ok(Step::Next(au, bu));
        }
        let an = self.whnf_core(a)?;
        let bn = self.whnf_core(b)?;
        if an != a || bn != b {
            return Ok(Step::Next(an, bn));
        }
        match (
            self.t.nodes[a as usize].clone(),
            self.t.nodes[b as usize].clone(),
        ) {
            (Node::Lam(dom, body), _) => {
                let bt = self.infer(b, false)?;
                let bt = self.whnf(bt)?;
                let Node::Pi(bdom, _) = self.t.nodes[bt as usize] else {
                    return Ok(Step::Done(false));
                };
                if !self.defeq(dom, bdom)? {
                    return Ok(Step::Done(false));
                }
                let minimum = self.t.free[body as usize]
                    .max(self.t.free[b as usize])
                    .max(self.t.free[bt as usize]);
                let x = self.fresh_local(dom, minimum);
                let ax = self.t.subst(body, x);
                let bx = self.t.app(b, x);
                return self.compare_lambda_bodies(ax, bx);
            }
            (_, Node::Lam(dom, body)) => {
                let at = self.infer(a, false)?;
                let at = self.whnf(at)?;
                let Node::Pi(adom, _) = self.t.nodes[at as usize] else {
                    return Ok(Step::Done(false));
                };
                if !self.defeq(dom, adom)? {
                    return Ok(Step::Done(false));
                }
                let minimum = self.t.free[body as usize]
                    .max(self.t.free[a as usize])
                    .max(self.t.free[at as usize]);
                let x = self.fresh_local(dom, minimum);
                let bx = self.t.subst(body, x);
                let ax = self.t.app(a, x);
                return self.compare_lambda_bodies(ax, bx);
            }
            (Node::Nat(_), _) => {
                let a = self.literal_constructor(a)?;
                return Ok(Step::Next(a, b));
            }
            (_, Node::Nat(_)) => {
                let b = self.literal_constructor(b)?;
                return Ok(Step::Next(a, b));
            }
            (Node::Str(_), _) => {
                let a = self.expand_string(a)?;
                return Ok(Step::Next(a, b));
            }
            (_, Node::Str(_)) => {
                let b = self.expand_string(b)?;
                return Ok(Step::Next(a, b));
            }
            _ => {}
        }
        if !aa.is_empty()
            && aa.len() == ba.len()
            && self.defeq(af, bf)?
            && self.defeq_args(&aa, &ba)?
        {
            return Ok(Step::Done(true));
        }
        // Structural eta and the field-free unit rule require no indices and no recursion.
        let at = self.whnf(at)?;
        let (tf, ta) = self.t.spine(at);
        if let Node::Const(n, _) = self.t.nodes[tf as usize]
            && self.nonrec_structure(n)?
        {
            let d = self.env.get(n)?;
            let Kind::Inductive { ctors, .. } = &d.kind else {
                unreachable!()
            };
            let c = self.env.get(ctors[0])?;
            if matches!(c.kind, Kind::Constructor { fields: 0, .. }) {
                let bt = self.infer(b, false)?;
                return Ok(Step::Next(at, bt));
            }
            let a_ctor = matches!(self.t.nodes[af as usize],Node::Const(cn,_) if cn==c.name);
            let b_ctor = matches!(self.t.nodes[bf as usize],Node::Const(cn,_) if cn==c.name);
            if a_ctor || b_ctor {
                let bt = self.infer(b, false)?;
                if !self.defeq(at, bt)? {
                    return Ok(Step::Done(false));
                }
                let (ctor, other) = if a_ctor { (a, b) } else { (b, a) };
                let expanded = self.eta_structure(other, at, n, &ta)?;
                let (_, ca) = self.t.spine(ctor);
                let (_, ea) = self.t.spine(expanded);
                if ca.len() != ea.len() {
                    return Ok(Step::Done(false));
                }
                return Ok(Step::Done(self.defeq_args(&ca, &ea)?));
            }
        }
        Ok(Step::Done(false))
    }

    /// Lambda denotation collapses to the proof element over empty domains.
    /// A common fully checked body type prevents proof/data comparisons from
    /// treating this collapse as an extensional equality. For telescopes the
    /// comparison can be postponed until the innermost lambda pair.
    fn compare_lambda_bodies(&mut self, a: Expr, b: Expr) -> Result<Step> {
        if a == b
            || crate::verified_node_eq::same(&self.t.nodes[a as usize], &self.t.nodes[b as usize])
        {
            return Ok(Step::Done(true));
        }
        if !matches!(
            (&self.t.nodes[a as usize], &self.t.nodes[b as usize]),
            (Node::Lam(..), Node::Lam(..))
        ) {
            let at = self.infer(a, true)?;
            let bt = self.infer(b, true)?;
            if !self.defeq(at, bt)? {
                return Ok(Step::Done(false));
            }
        }
        Ok(Step::Next(a, b))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn axiom(env: &mut Environment, name: &str, ty: Expr) -> Name {
        let name = env.name(name);
        env.insert(Decl {
            name,
            params: vec![],
            ty,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
        })
        .unwrap();
        name
    }

    #[test]
    fn proposition_families_require_their_full_arity_and_universe() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let one = t.succ(0);
        let sort_one = t.node(Node::Sort(one));
        let nat_name = env.name("Nat");
        env.insert(Decl {
            name: nat_name,
            params: vec![],
            ty: sort_one,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
        })
        .unwrap();
        let nat = t.constant(nat_name, &[]);
        let z_name = env.name("z");
        env.insert(Decl {
            name: z_name,
            params: vec![],
            ty: nat,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
        })
        .unwrap();
        let z = t.constant(z_name, &[]);
        let u_name = env.name("u");
        let u = t.level(Univ::Param(u_name));
        let sort_u = t.node(Node::Sort(u));
        let family_type = t.node(Node::Pi(nat, sort_u));
        let family_name = env.name("P");
        env.insert(Decl {
            name: family_name,
            params: vec![u_name],
            ty: family_type,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
        })
        .unwrap();
        let prop_family = t.constant(family_name, &[0]);
        let data_family = t.constant(family_name, &[one]);
        let proposition = t.app(prop_family, z);
        let data_type = t.app(data_family, z);
        let overapplied = t.app(proposition, z);
        let mut checker = Checker::new(&mut t, &env, vec![]);
        assert!(!checker.is_prop(prop_family).unwrap());
        assert!(checker.is_prop(proposition).unwrap());
        assert!(!checker.is_prop(data_type).unwrap());
        assert!(checker.is_prop(overapplied).is_err());
    }
    #[test]
    fn recursor_can_discard_the_fields_of_a_proof_only_structure() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let prop = t.node(Node::Sort(0));
        let one = t.succ(0);
        let type_ = t.node(Node::Sort(one));
        let nat = axiom(&mut env, "Nat", type_);
        let nat = t.constant(nat, &[]);
        let p = axiom(&mut env, "P", prop);
        let p = t.constant(p, &[]);
        let q = axiom(&mut env, "Q", prop);
        let q = t.constant(q, &[]);
        let both = env.name("Both");
        let ctor = env.name("Both.mk");
        let rec = env.name("Both.rec");
        let both_expr = t.constant(both, &[]);
        env.insert(Decl {
            name: both,
            params: vec![],
            ty: prop,
            kind: Kind::Inductive {
                params: 0,
                indices: 0,
                ctors: vec![ctor],
                recursive: false,
                all: vec![both],
            },
            unsafe_: false,
            partial: false,
        })
        .unwrap();
        let tail = t.node(Node::Pi(q, both_expr));
        let ctor_type = t.node(Node::Pi(p, tail));
        env.insert(Decl {
            name: ctor,
            params: vec![],
            ty: ctor_type,
            kind: Kind::Constructor {
                induct: both,
                params: 0,
                fields: 2,
            },
            unsafe_: false,
            partial: false,
        })
        .unwrap();
        let h = axiom(&mut env, "h", both_expr);
        let h = t.constant(h, &[]);
        let mut ck = Checker::new(&mut t, &env, vec![]);
        let motive_type = ck.t.node(Node::Pi(both_expr, type_));
        let motive = ck.local(motive_type, None);
        let x = ck.local(p, None);
        let y = ck.local(q, None);
        let cf = ck.t.constant(ctor, &[]);
        let constructed = ck.t.apps(cf, &[x, y]);
        let result = ck.t.app(motive, constructed);
        let minor_type = ck.bind(&[x, y], result, false);
        let minor = ck.local(minor_type, None);
        let major = ck.local(both_expr, None);
        let result = ck.t.app(motive, major);
        let rec_type = ck.bind(&[motive, minor, major], result, false);
        let rhs = ck.t.apps(minor, &[x, y]);
        let rhs = ck.bind(&[motive, minor, x, y], rhs, true);
        drop(ck);
        env.insert(Decl {
            name: rec,
            params: vec![],
            ty: rec_type,
            kind: Kind::Recursor {
                params: 0,
                indices: 0,
                motives: 1,
                minors: 1,
                rules: vec![Rule {
                    ctor,
                    nfields: 2,
                    rhs,
                }],
                k: false,
                induct: both,
            },
            unsafe_: false,
            partial: false,
        })
        .unwrap();
        let motive = t.node(Node::Lam(both_expr, nat));
        let zero = t.node(Node::Nat(BigUint::zero().into()));
        let tail = t.node(Node::Lam(q, zero));
        let minor = t.node(Node::Lam(p, tail));
        let rf = t.constant(rec, &[]);
        let call = t.apps(rf, &[motive, minor, h]);
        let mut ck = Checker::new(&mut t, &env, vec![]);
        let ty = ck.infer(call, true).unwrap();
        assert!(ck.defeq(ty, nat).unwrap());
        assert!(ck.defeq(call, zero).unwrap());
    }

    #[test]
    fn function_eta_checks_the_domain_even_when_results_are_proofs() {
        let mut terms = Terms::new();
        let mut env = Environment::new();
        let prop = terms.node(Node::Sort(0));
        let p = axiom(&mut env, "p", prop);
        let q = axiom(&mut env, "q", prop);
        let p = terms.constant(p, &[]);
        let q = terms.constant(q, &[]);
        let h = axiom(&mut env, "h", p);
        let h = terms.constant(h, &[]);
        let function_type = terms.node(Node::Pi(q, p));
        let g = axiom(&mut env, "g", function_type);
        let g = terms.constant(g, &[]);
        let lambda = terms.node(Node::Lam(p, h));
        let mut checker = Checker::new(&mut terms, &env, vec![]);
        checker.infer(lambda, true).unwrap();
        assert!(!checker.defeq(lambda, g).unwrap());
    }
}
