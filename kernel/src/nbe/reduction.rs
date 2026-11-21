//! Checkpoints for an outer weak-head reduction.
use super::*;

/// The latest successful evaluation at this hash position. Stored IDs are valid
/// until the surrounding reduction commits or restores its checkpoint.
#[derive(Clone, Copy)]
pub(super) struct Evaluation {
    env: EnvId,
    expr: Expr,
    value: V,
}

const WINDOW_BITS: u32 = 16;

/// Every semantic ID held by a caller or an outer frame precedes this checkpoint.
/// Immutable value, spine and environment edges point into the prefix they were
/// created in. The mutable edges are slot observations, pruning hints and the
/// interning and checking caches below, including the engine's local caches.
/// Reuse of suffix IDs is safe only after restoring all of those roots and
/// checking that the successful result is itself in the old prefix.
struct ReductionCheckpoint {
    vals: Vec<Slot>,
    spines: usize,
    envs: Vec<EnvNode>,
    frame_values: usize,
    frame_ids: EnvIndex,
    exact_vars: FxHashMap<Expr, Vec<u32>>,
    sparse_envs: FxHashMap<(u32, Vec<(u32, V)>), EnvId>,
    sparse_keys: Table<EnvId>,
    complete_envs: Table<()>,
    sparse_bytes: usize,
    nats: usize,
    nat_ids: FxHashMap<BigUint, V>,
    substs: usize,
    locals: usize,
    apps: Table<V>,
    proj_apps: FxHashMap<(V, Elim), V>,
    heads: Table<V>,
    vars: Table<V>,
    sorts: FxHashMap<Level, V>,
    extended: EnvIndex,
    subst_ids: FxHashMap<(Name, List), u32>,
    local_ids: FxHashMap<(u32, u32, Expr, Option<Expr>), V>,
    literals: FxHashMap<Expr, V>,
    subst_levels: FxHashMap<(u32, Level), Level>,
    subst_lists: FxHashMap<(u32, List), List>,
    eval: Table<V>,
    consts: Table<V>,
    const_infer: Table<(V, List, u32)>,
    const_types: FxHashMap<(Name, List), V>,
    unfolded: FxHashMap<(Name, List), V>,
    rules: FxHashMap<(Name, Expr, u32), V>,
    infer: Table<(V, u32)>,
    types: FxHashMap<V, V>,
    checked: Table<V>,
    string_types: FxHashMap<(Expr, u32), V>,
    props: FxHashMap<V, bool>,
    closed: Vec<Option<bool>>,
    equal: [Table<()>; 2],
    unequal: [Table<()>; 2],
    incongruent: [Table<()>; 2],
    local_infer: Table<V>,
    local_eval: Table<V>,
    local_values: Vec<Option<V>>,
}

impl ReductionCheckpoint {
    fn new(en: &Engine<'_>) -> Self {
        // Levels, level lists and syntax-only facts keep their stable IDs on
        // either outcome. Classify every Store field here when the store changes.
        let Store {
            u: _,
            level_eqs: _,
            imported: _,
            vals,
            spines,
            envs,
            frame_values,
            frame_ids,
            exact_vars,
            sparse_envs,
            sparse_keys,
            complete_envs,
            sparse_bytes,
            lists: _,
            list_ids: _,
            nats,
            nat_ids,
            substs,
            locals,
            apps,
            proj_apps,
            heads,
            vars,
            sorts,
            extended,
            subst_ids,
            local_ids,
            context: _,
            literals,
            subst_levels,
            subst_lists,
            eval,
            consts,
            const_infer,
            const_lists: _,
            const_types,
            unfolded,
            rules,
            infer,
            types,
            checked,
            string_types,
            props,
            closed,
            equal,
            unequal,
            incongruent,
            scopes: _,
            native: _,
            signatures: _,
        } = &en.s;
        Self {
            vals: vals.clone(),
            spines: spines.len(),
            envs: envs.clone(),
            frame_values: frame_values.len(),
            frame_ids: frame_ids.clone(),
            exact_vars: exact_vars.clone(),
            sparse_envs: sparse_envs.clone(),
            sparse_keys: sparse_keys.clone(),
            complete_envs: complete_envs.clone(),
            sparse_bytes: *sparse_bytes,
            nats: nats.len(),
            nat_ids: nat_ids.clone(),
            substs: substs.len(),
            locals: locals.len(),
            apps: apps.clone(),
            proj_apps: proj_apps.clone(),
            heads: heads.clone(),
            vars: vars.clone(),
            sorts: sorts.clone(),
            extended: extended.clone(),
            subst_ids: subst_ids.clone(),
            local_ids: local_ids.clone(),
            literals: literals.clone(),
            subst_levels: subst_levels.clone(),
            subst_lists: subst_lists.clone(),
            eval: eval.clone(),
            consts: consts.clone(),
            const_infer: const_infer.clone(),
            const_types: const_types.clone(),
            unfolded: unfolded.clone(),
            rules: rules.clone(),
            infer: infer.clone(),
            types: types.clone(),
            checked: checked.clone(),
            string_types: string_types.clone(),
            props: props.clone(),
            closed: closed.clone(),
            equal: equal.clone(),
            unequal: unequal.clone(),
            incongruent: incongruent.clone(),
            local_infer: en.local_infer.clone(),
            local_eval: en.local_eval.clone(),
            local_values: en.local_values.clone(),
        }
    }

    fn restore(mut self, en: &mut Engine<'_>, input: V, output: V) {
        debug_assert!((input.0 as usize) < self.vals.len());
        debug_assert!(
            (output.0 as usize) < self.vals.len(),
            "reduction result escapes its checkpoint"
        );
        let s = &mut en.s;
        self.apps.match_capacity(&s.apps);
        self.eval.match_capacity(&s.eval);
        self.extended.match_capacity(&s.extended, |id| {
            let env = self.envs[id.0 as usize];
            binding_hash(env.parent, env.value)
        });
        self.frame_ids.match_capacity(&s.frame_ids, |id| {
            let f = self.envs[id.0 as usize];
            let start = f.frame_start as usize;
            let end = start + f.presence.count_ones() as usize;
            frame_hash(f.subst, f.presence, &s.frame_values[start..end])
        });
        s.vals.truncate(self.vals.len());
        s.vals.copy_from_slice(&self.vals);
        s.spines.truncate(self.spines);
        s.envs.truncate(self.envs.len());
        s.envs.copy_from_slice(&self.envs);
        s.frame_values.truncate(self.frame_values);
        s.frame_ids = self.frame_ids;
        s.exact_vars = self.exact_vars;
        s.sparse_envs = self.sparse_envs;
        s.sparse_keys = self.sparse_keys;
        s.complete_envs = self.complete_envs;
        s.sparse_bytes = self.sparse_bytes;
        s.nats.truncate(self.nats);
        s.nat_ids = self.nat_ids;
        s.substs.truncate(self.substs);
        s.locals.truncate(self.locals);
        s.apps = self.apps;
        s.proj_apps = self.proj_apps;
        s.heads = self.heads;
        s.vars = self.vars;
        s.sorts = self.sorts;
        s.extended = self.extended;
        s.subst_ids = self.subst_ids;
        s.local_ids = self.local_ids;
        s.literals = self.literals;
        s.subst_levels = self.subst_levels;
        s.subst_lists = self.subst_lists;
        s.eval = self.eval;
        s.consts = self.consts;
        s.const_infer = self.const_infer;
        s.const_types = self.const_types;
        s.unfolded = self.unfolded;
        s.rules = self.rules;
        s.infer = self.infer;
        s.types = self.types;
        s.checked = self.checked;
        s.string_types = self.string_types;
        s.props = self.props;
        s.closed = self.closed;
        s.equal = self.equal;
        s.unequal = self.unequal;
        s.incongruent = self.incongruent;
        en.local_infer = self.local_infer;
        en.local_eval = self.local_eval;
        en.local_values = self.local_values;
        debug_assert!(en.trial_evals.is_empty());
        debug_assert!(s.vals.iter().all(|slot| {
            [slot.red, slot.whnf_or_domain]
                .iter()
                .all(|&edge| edge >= STUCK || (edge as usize) < s.vals.len())
        }));
        debug_assert!(
            s.envs
                .iter()
                .all(|env| (env.pruned.0 as usize) < s.envs.len())
        );
        debug_assert!(
            en.local_values
                .iter()
                .flatten()
                .all(|v| (v.0 as usize) < s.vals.len())
        );
        // Both endpoints are live in the restored prefix.
        s.vals[input.0 as usize].whnf_or_domain = output.0;
    }
}

impl Engine<'_> {
    /// Execute the ordinary reduction with its usual exact interning and caches.
    /// A fresh result or a diagnostic can name suffix objects, so it commits
    /// the whole reduction. An old result can retain just the input's WHNF stamp.
    #[cold]
    pub(super) fn scoped_whnf(&mut self, v: V) -> Result<V> {
        debug_assert!(self.in_whnf && self.probe.is_none());
        let checkpoint = ReductionCheckpoint::new(self);
        self.first_trial_env = id(self.s.envs.len());
        self.trial_evals.resize(
            1 << WINDOW_BITS,
            Evaluation {
                env: EnvId(NONE),
                expr: 0,
                value: UNUSED,
            },
        );
        let result = self.whnf_walk(v);
        self.first_trial_env = NONE;
        if let Ok(out) = &result
            && (out.0 as usize) < checkpoint.vals.len()
        {
            self.trial_evals.clear();
            checkpoint.restore(self, v, *out);
        } else {
            for entry in self.trial_evals.drain(..) {
                if entry.env.0 != NONE {
                    self.s
                        .eval
                        .insert(pack(entry.env.0, entry.expr), entry.value);
                }
            }
        }
        result
    }

    /// New environments cannot hit the evaluation memo's pre-region rows.
    /// A collision forgets a successful evaluation. An exact key remains
    /// necessary for every hit; applications and environments still intern normally.
    pub(super) fn scoped_eval(&mut self, env: EnvId, expr: Expr) -> Result<V> {
        let hash = pack(env.0, expr).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let i = (hash >> (64 - WINDOW_BITS)) as usize;
        let entry = self.trial_evals[i];
        if entry.env == env && entry.expr == expr {
            return Ok(entry.value);
        }
        let value = self.guarded(|en| en.eval_compound(env, expr))?;
        self.trial_evals[i] = Evaluation { env, expr, value };
        Ok(value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_an_old_whnf_result_reclaims_the_region() {
        for old_result in [false, true] {
            let mut environment = Environment::new();
            let mut terms = Terms::new();
            let prop = terms.node(Node::Sort(0));
            let bound = terms.node(Node::Bound(0));
            let rhs = terms.node(Node::Let(prop, prop, bound));
            let name = environment.name("testReduction");
            environment
                .insert(Decl {
                    name,
                    params: vec![],
                    ty: prop,
                    kind: Kind::Definition {
                        value: rhs,
                        hints: Hints::Abbrev,
                    },
                    unsafe_: false,
                    partial: false,
                    identity: None,
                })
                .unwrap();
            let mut en = Engine::new(
                terms,
                None,
                None,
                &environment,
                Store::default(),
                vec![],
                false,
                false,
            );
            let input = en.constant(name, List(0));
            if old_result {
                en.sort(0);
            }
            let values = en.s.vals.len();
            let envs = en.s.envs.len();
            en.in_whnf = true;
            let output = en.scoped_whnf(input).ok().unwrap();
            en.in_whnf = false;
            assert!(matches!(en.view().val(output), Val::Sort(0)));
            assert_eq!(en.whnf(input).ok(), Some(output));
            assert_eq!(en.trial_evals.len(), 0);
            if old_result {
                assert_eq!(en.s.vals.len(), values);
                assert_eq!(en.s.envs.len(), envs);
                assert!(!en.s.unfolded.contains_key(&(name, List(0))));
                assert_eq!(en.s.vals[input.0 as usize].red, NONE);
            } else {
                assert!(output.0 as usize >= values);
                assert_eq!(en.s.unfolded.get(&(name, List(0))), Some(&output));
                assert_eq!(en.s.envs.len(), envs + 1);
                assert_eq!(en.extend(ROOT, output).0 as usize, envs);
                assert_eq!(en.s.envs.len(), envs + 1);
            }
        }
    }
}
