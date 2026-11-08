//! Reading the elaboration data `TermElab.lean meta` wrote.
use super::*;
use crate::json::J;
use std::io::BufRead;

fn name(names: &mut Names, v: &J) -> Name {
    let mut n = Name::ANON;
    for c in v.as_array().expect("name") {
        n = match c {
            J::Str(s) => names.str(n, s),
            c => names.num(n, c.as_u64().expect("name component")),
        };
    }
    n
}

fn opt_name(names: &mut Names, v: &J) -> Option<Name> {
    if v.is_null() { None } else { Some(name(names, v)) }
}

fn u(v: &J) -> u32 {
    v.as_u64().expect("integer") as u32
}

impl Info {
    /// The data `TermElab.lean meta` wrote to `dir`: `head.jsonl`, `i.jsonl` for each module in import order
    /// (`modules.txt`), then `tail.jsonl`.
    pub fn load(names: &mut Names, dir: &std::path::Path) -> Info {
        let modules = std::fs::read_to_string(dir.join("modules.txt")).expect("modules.txt").lines().count();
        let files = std::iter::once("head.jsonl".to_string()).chain((0..modules).map(|i| format!("{i}.jsonl"))).chain(["tail.jsonl".to_string()]);
        let mut info = Info::default();
        for f in files {
            let input = std::io::BufReader::new(std::fs::File::open(dir.join(&f)).unwrap_or_else(|e| panic!("{f}: {e}")));
            for line in input.lines() {
                let line = line.expect("read meta");
                if line.is_empty() {
                    continue;
                }
                let v = J::parse(&line);
                info.record(names, &v);
            }
        }
        for (i, e) in info.instances.iter().enumerate() {
            info.inst_index.insert(e.name, i as u32);
        }
        info.build_instance_trie();
        info
    }
    /// The instance index from the exported keys. Re-registered instances keep their first slot with the last
    /// priority.
    fn build_instance_trie(&mut self) {
        let mut first: FxHashMap<Name, u32> = FxHashMap::default();
        for (i, e) in self.instances.iter().enumerate() {
            first.entry(e.name).or_insert(i as u32);
        }
        let mut last_prio: FxHashMap<Name, u32> = FxHashMap::default();
        for e in &self.instances {
            last_prio.insert(e.name, e.prio);
        }
        for (i, ks) in std::mem::take(&mut self.inst_keys).iter().enumerate() {
            let e = &self.instances[i];
            if first[&e.name] != i as u32 {
                continue;
            }
            self.inst_trie.insert(ks, i as u32);
        }
        for e in self.instances.iter_mut() {
            e.prio = last_prio[&e.name];
        }
    }
    fn record(&mut self, names: &mut Names, v: &J) {
        let o = v.as_object().unwrap();
        let (k, x) = o.iter().next().unwrap();
        match *k {
            "reducibility" => {
                let r = match v["status"].as_str().unwrap() {
                    "reducible" => Red::Reducible,
                    "irreducible" => Red::Irreducible,
                    "implicitReducible" => Red::ImplicitReducible,
                    "instanceReducible" => Red::InstanceReducible,
                    _ => Red::Semireducible,
                };
                // Only global reducibility; scoped entries are rare.
                if v.get("scope").is_none_or(|s| s.is_null()) {
                    self.red.insert(name(names, x), r);
                }
            }
            "simp" => {
                let set = name(names, x);
                let scope = opt_name(names, &v["scope"]);
                if let Some(t) = v.get("thm") {
                    if t.is_null() || v["proof"].is_null() {
                        return;
                    }
                    let thm = SimpThm {
                        origin: name(names, t),
                        inv: v["inv"].as_bool().unwrap(),
                        proof: name(names, &v["proof"]),
                        prio: u(&v["priority"]),
                        post: v["post"].as_bool().unwrap(),
                        perm: v["perm"].as_bool().unwrap(),
                        rfl: v["rfl"].as_bool().unwrap(),
                        scope,
                        keys: v["keys"].as_array().unwrap().iter().map(|k| crate::meta::discr::parse_key(names, &mut self.big_lits, k.as_str().unwrap())).collect(),
                    };
                    let keys = thm.keys.clone();
                    let s = self.simp_data.entry(set).or_default();
                    let i = s.thms.len() as u32;
                    if thm.post { s.post.insert(&keys, i) } else { s.pre.insert(&keys, i) }
                    s.thms.push(thm);
                } else if let Some(n) = v.get("unfold") {
                    let n = name(names, n);
                    self.simp_data.entry(set).or_default().unfold.push((n, scope));
                } else if let Some(n) = v.get("unfoldThms") {
                    let n = name(names, n);
                    let thms = v["thms"].as_array().unwrap().iter().map(|t| name(names, t)).collect();
                    self.simp_data.entry(set).or_default().unfold_thms.insert(n, thms);
                }
            }
            "simproc" => {
                self.simprocs.push(SimprocEntry {
                    name: name(names, x),
                    set: name(names, &v["set"]),
                    post: v["post"].as_bool().unwrap(),
                    keys: v["keys"].as_array().unwrap().iter().map(|k| crate::meta::discr::parse_key(names, &mut self.big_lits, k.as_str().unwrap())).collect(),
                    scope: opt_name(names, &v["scope"]),
                });
            }
            "instance" => {
                let e = InstEntry {
                    name: name(names, x),
                    class: name(names, &v["class"]),
                    prio: u(&v["priority"]),
                    synth_order: std::rc::Rc::new(v["synthOrder"].as_array().unwrap().iter().map(u).collect()),
                    scope: opt_name(names, &v["scope"]),
                };
                let keys = v["keys"].as_array().unwrap().iter().map(|k| crate::meta::discr::parse_key(names, &mut self.big_lits, k.as_str().unwrap())).collect();
                self.instances.push(e);
                self.inst_keys.push(keys);
            }
            "defaultInstance" => {
                let c = name(names, &v["class"]);
                let n = name(names, x);
                self.default_instances.entry(c).or_default().push((n, u(&v["priority"])));
            }
            "class" => {
                let c = ClassInfo { out_params: v["outParams"].as_array().unwrap().iter().map(u).collect() };
                self.classes.insert(name(names, x), c);
            }
            "structure" => {
                let field_names = v["fieldNames"].as_array().unwrap().iter().map(|f| name(names, f)).collect();
                let fields = v["fields"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|f| FieldInfo {
                        name: name(names, &f["name"]),
                        proj_fn: name(names, &f["projFn"]),
                        subobject: opt_name(names, &f["subobject"]),
                        bi: match f["binderInfo"].as_str().unwrap() {
                            "implicit" => BI::Implicit,
                            "strictImplicit" => BI::StrictImplicit,
                            "instImplicit" => BI::Inst,
                            _ => BI::Default,
                        },
                        default: opt_name(names, &f["default"]),
                        inherited_default: f.get("inheritedDefault").and_then(|d| opt_name(names, d)),
                    })
                    .collect();
                let parents = v["parents"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|p| ParentInfo {
                        struct_name: name(names, &p["structName"]),
                        subobject: p["subobject"].as_bool().unwrap(),
                        proj_fn: name(names, &p["projFn"]),
                    })
                    .collect();
                let resolution_order = v
                    .get("resolutionOrder")
                    .and_then(|r| r.as_array())
                    .map(|r| r.iter().map(|n| name(names, n)).collect())
                    .unwrap_or_default();
                self.structures.insert(name(names, x), StructInfo { field_names, fields, parents, resolution_order });
            }
            "projection" => {
                let p = ProjInfo {
                    ctor: name(names, &v["ctor"]),
                    nparams: u(&v["nparams"]),
                    i: u(&v["i"]),
                    from_class: v["fromClass"].as_bool().unwrap(),
                };
                self.projections.insert(name(names, x), p);
            }
            "matcher" => {
                let m = MatcherInfo {
                    num_params: u(&v["numParams"]),
                    num_discrs: u(&v["numDiscrs"]),
                    alt_num_params: v["altNumParams"].as_array().unwrap().iter().map(u).collect(),
                    uelim_pos: v["uElimPos"].as_u64().map(|k| k as u32),
                };
                self.matchers.insert(name(names, x), m);
            }
            "customEliminator" => {
                if v["scope"].is_null() {
                    let types = v["typeNames"].as_array().unwrap().iter().map(|t| name(names, t)).collect();
                    self.custom_eliminators.insert((v["induction"].as_bool().unwrap(), types), name(names, x));
                }
            }
            "ext" => {
                if v["scope"].is_null() {
                    let keys = v["keys"].as_array().unwrap().iter().map(|k| crate::meta::discr::parse_key(names, &mut self.big_lits, k.as_str().unwrap())).collect();
                    self.ext_theorems.push(ExtEntry { name: name(names, x), prio: u(&v["priority"]), keys });
                }
            }
            "congr" => {
                if v["scope"].is_null() {
                    let c = CongrThm { name: name(names, x), hyps: v["hyps"].as_array().unwrap().iter().map(u).collect(), prio: u(&v["priority"]) };
                    // `addSimpCongrTheoremEntry`'s insertion: before the first of no higher priority.
                    let es = self.congr_thms.entry(name(names, &v["fun"])).or_default();
                    let at = es.iter().position(|e| c.prio >= e.prio).unwrap_or(es.len());
                    es.insert(at, c);
                }
            }
            "refl" => {
                if v["scope"].is_null() {
                    let keys = v["keys"].as_array().unwrap().iter().map(|k| crate::meta::discr::parse_key(names, &mut self.big_lits, k.as_str().unwrap())).collect();
                    self.refl_lemmas.push((name(names, x), keys));
                }
            }
            "eqns" => {
                let thms = v["thms"].as_array().unwrap().iter().map(|t| name(names, t)).collect();
                self.eqns.insert(name(names, x), thms);
            }
            "wfRec" => {
                self.wf_rec.insert(name(names, x));
            }
            "partialFixpoint" => {
                self.partial_fixpoint.insert(name(names, x));
            }
            "defeq" => {
                self.defeq.insert(name(names, x));
            }
            "noIndex" => {
                let keys = v["keys"].as_array().unwrap().iter().map(|ks| ks.as_array().unwrap().iter().map(|k| crate::meta::discr::parse_key(names, &mut self.big_lits, k.as_str().unwrap())).collect()).collect();
                self.no_index_keys.insert((name(names, x), v["inv"].as_bool().unwrap()), keys);
            }
            "matchPattern" => {
                self.match_patterns.insert(name(names, x));
            }
            "auxRecursor" => {
                self.aux_recursors.insert(name(names, x));
            }
            "noConfusion" => {
                self.no_confusion.insert(name(names, x));
            }
            "elabAsElim" => {
                self.elab_as_elim.insert(name(names, x));
            }
            "elabWithoutExpectedType" => {
                self.elab_without_expected_type.insert(name(names, x));
            }
            "coe" => {
                let c = CoeInfo {
                    kind: match v["type"].as_str().unwrap() {
                        "coeFun" => CoeKind::CoeFun,
                        "coeSort" => CoeKind::CoeSort,
                        _ => CoeKind::Coe,
                    },
                    num_args: u(&v["numArgs"]),
                    coercee: u(&v["coercee"]),
                };
                self.coes.insert(name(names, x), c);
            }
            "coeDecl" => {
                self.coe_decls.insert(name(names, x));
            }
            "alias" => {
                let ts = v["targets"].as_array().unwrap().iter().map(|t| name(names, t)).collect();
                self.aliases.insert(name(names, x), ts);
            }
            "protected" => {
                self.protected.insert(name(names, x));
            }
            "namespace" => {
                self.namespaces.insert(name(names, x));
            }
            "structuralRec" => {
                self.structural_rec.insert(name(names, x), u(&v["recArgPos"]));
            }
            _ => {}
        }
    }
}
