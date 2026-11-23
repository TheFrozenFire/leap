use super::*;

struct DependencyWalk<'a> {
    terms: &'a Terms,
    string_names: [Option<Name>; 3],
    character_names: [Option<Name>; 2],
    seen: FxHashSet<Expr>,
    terms_todo: Vec<Expr>,
    names: Vec<Name>,
}

impl DependencyWalk<'_> {
    /// Append names used by the queued expressions, visiting shared nodes once.
    fn expressions(&mut self) {
        while let Some(e) = self.terms_todo.pop() {
            if !self.seen.insert(e) {
                continue;
            }
            match &self.terms.nodes[e as usize] {
                Node::Const(n, _) => self.names.push(*n),
                Node::Proj(n, _, a) => {
                    self.names.push(*n);
                    self.terms_todo.push(*a);
                }
                Node::App(a, b) | Node::Pi(a, b) | Node::Lam(a, b) => {
                    self.terms_todo.push(*a);
                    self.terms_todo.push(*b);
                }
                Node::Let(a, b, c) => {
                    self.terms_todo.push(*a);
                    self.terms_todo.push(*b);
                    self.terms_todo.push(*c);
                }
                Node::Str(s) => {
                    self.names.extend(self.string_names.into_iter().flatten());
                    if !s.is_empty() {
                        self.names.extend(self.character_names.into_iter().flatten());
                    }
                }
                // The numeral expansion uses only the allowed native names.
                _ => {}
            }
        }
    }

    fn declaration(&mut self, env: &Environment, d: &Decl) {
        self.terms_todo.push(d.ty);
        match &d.kind {
            Kind::Definition { value, .. } => self.terms_todo.push(*value),
            Kind::Inductive { ctors, all, .. } => {
                self.names.extend_from_slice(ctors);
                self.names.extend_from_slice(all);
            }
            Kind::Constructor { induct, .. } => self.names.push(*induct),
            Kind::Recursor { induct, rules, .. } => {
                self.names.push(*induct);
                for rule in rules {
                    self.names.push(rule.ctor);
                    self.terms_todo.push(rule.rhs);
                }
            }
            Kind::Quot(kind) => {
                self.names.extend(env.name_map.get("Eq").copied());
                if matches!(kind.as_str(), "lift" | "ind") {
                    self.names.extend(env.name_map.get("Quot.mk").copied());
                }
            }
            Kind::Axiom | Kind::Opaque => {}
        }
    }
}

/// Generated recursors may use their block, siblings, native result names,
/// and declarations reachable from the block's formers and constructors.
pub(super) fn check(input: &Input, inds: &[Ind], ctors: &[Ctor], recursors: &[Decl]) -> Result<()> {
    let (native_names, string_names, character_names) = crate::nbe::recursor_dependency_names(&input.env);
    let mut walk = DependencyWalk {
        terms: &input.t, string_names, character_names,
        seen: FxHashSet::default(), terms_todo: Vec::new(), names: Vec::new(),
    };
    for d in recursors {
        walk.terms_todo.push(d.ty);
        if let Kind::Recursor { rules, .. } = &d.kind {
            for rule in rules {
                walk.terms_todo.push(rule.rhs);
            }
        }
    }
    walk.expressions();
    let mut needed = FxHashSet::default();
    let mut missing = 0usize;
    for n in std::mem::take(&mut walk.names) {
        if needed.insert(n) {
            missing += 1;
        }
    }
    for n in native_names.into_iter().flatten() {
        if needed.remove(&n) {
            missing -= 1;
        }
    }
    for d in recursors {
        if needed.remove(&d.name) {
            missing -= 1;
        }
    }
    walk.seen = FxHashSet::default();
    walk.names.extend(inds.iter().map(|i| i.d.name));
    walk.names.extend(ctors.iter().map(|c| c.d.name));
    let mut seen_names = FxHashSet::default();
    let mut next = 0;
    // Expand only as far as necessary to find every generated dependency.
    while missing != 0 && next < walk.names.len() {
        let name = walk.names[next];
        next += 1;
        if needed.remove(&name) {
            missing -= 1;
        }
        if seen_names.insert(name) {
            if let Some(d) = input.env.decls.get(&name) {
                walk.declaration(&input.env, d);
                walk.expressions();
            }
        }
    }
    if missing == 0 {
        return Ok(());
    }
    let name = needed.into_iter().next().expect("unresolved recursor dependency");
    Err(format!("generated recursor for {} uses {} outside its block dependency closure",
        input.env.names[inds[0].d.name as usize], input.env.names[name as usize]).into())
}
