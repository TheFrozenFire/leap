//! `lean-rt stats LEAN_PATH MODULE...`: load the IR of the modules' import closure and count it.
//! `lean-rt dump LEAN_PATH MODULE... -- NAME...`: print the IR of the named declarations.
use lean_rt::images::{Images, mk_name};
use lean_rt::ir::*;
use lean_rt::name::name_string;
use lean_rt::obj::*;

struct NoHost;
impl lean_rt::interp::Host for NoHost {
    fn ext_tag(_: &mut lean_rt::interp::Rt<Self>, _: O) -> lean_rt::interp::R<usize> {
        lean_rt::interp::trap("external object")
    }
    fn ext_proj(_: &mut lean_rt::interp::Rt<Self>, _: O, _: usize) -> lean_rt::interp::R<O> {
        lean_rt::interp::trap("external object")
    }
    fn ext_sproj(_: &mut lean_rt::interp::Rt<Self>, _: O, _: usize, _: usize) -> lean_rt::interp::R<u64> {
        lean_rt::interp::trap("external object")
    }
}

fn show(o: O) -> String {
    unsafe {
        if is_scalar(o) {
            format!("{}", unbx(o))
        } else if tag(o) == STRING {
            format!("{:?}", str_ref(o))
        } else if tag(o) <= MAX_CTOR_TAG {
            let fs: Vec<String> = (0..ctor_num_objs(o)).map(|i| show(ctor_get(o, i))).collect();
            format!("(#{} {})", tag(o), fs.join(" "))
        } else {
            format!("<tag {}>", tag(o))
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args[1] == "run" {
        let search = args[2].split(':').map(Into::into).collect();
        let rest = &args[3..];
        let split = rest.iter().position(|a| a == "--").unwrap();
        let roots: Vec<O> = rest[..split].iter().map(|m| mk_name(m)).collect();
        let t = std::time::Instant::now();
        let (mut rt, _im) = lean_rt::load::load(NoHost, search, &roots, |_| {}).unwrap_or_else(|e| panic!("{e}"));
        eprintln!("loaded {} functions in {:?}", rt.fns.len(), t.elapsed());
        rt.trace = std::env::var("LEAN_RT_TRACE").is_ok();
        if rest[split + 1] == "--missing" {
            for f in &rt.fns {
                if let (lean_rt::interp::Kind::Missing, Some(h)) = (&f.kind, &f.head) {
                    println!("{} {:?}", head_string(h), h.ext);
                }
            }
            return;
        }
        let f = rt.find(mk_name(&rest[split + 1])).expect("no such function");
        let vs: Vec<u64> = rest[split + 2..]
            .iter()
            .map(|a| match a.parse::<usize>() {
                Ok(n) => bx(n) as u64,
                Err(_) if a == "_" => bx(0) as u64,
                Err(_) => mk_string(a) as u64,
            })
            .collect();
        let t = std::time::Instant::now();
        match rt.call(f, &vs) {
            Ok(r) => println!("{}", show(r as O)),
            Err(e) => println!("trap: {}", e.0),
        }
        eprintln!("{} calls in {:?}", rt.calls, t.elapsed());
        return;
    }
    let args: Vec<String> = std::env::args().collect();
    let search = args[2].split(':').map(Into::into).collect();
    let rest = &args[3..];
    let split = rest.iter().position(|a| a == "--").unwrap_or(rest.len());
    let roots: Vec<O> = rest[..split].iter().map(|m| mk_name(m)).collect();
    let mut im = Images::new(search);
    let t = std::time::Instant::now();
    im.load(&roots).unwrap_or_else(|e| panic!("{e}"));
    let mut decls = 0;
    let mut externs = 0;
    let mut by_name = std::collections::HashMap::new();
    for m in &im.modules {
        if let Some(ds) = Images::entries(m.ir.root, "Lean.IR.declMapExt") {
            for i in 0..unsafe { array_size(ds) } {
                let d = unsafe { array_get(ds, i) };
                decls += 1;
                if unsafe { tag(d) } == 1 {
                    externs += 1;
                }
                by_name.insert(name_string(unsafe { ctor_get(d, 0) }), d);
            }
        }
    }
    eprintln!("{} modules, {decls} IR declarations ({externs} extern) in {:?}", im.modules.len(), t.elapsed());
    if args[1] == "olean-all" {
        let mut n = 0;
        for i in 0..im.modules.len() {
            eprintln!("{}", name_string(im.modules[i].name));
            let parts = im.olean(i).unwrap();
            for ext in ["Lean.Elab.macroAttribute", "Lean.Elab.Tactic.tacticElabAttribute"] {
                if let Some(es) = Images::entries(parts[2].root, ext) {
                    for k in 0..unsafe { array_size(es) } {
                        let e = unsafe { array_get(es, k) };
                        if k == 0 { unsafe { eprintln!("  entry tag {} objs {} cs {} f0 {:?} f0tag {}", tag(e), ctor_num_objs(e), (*e).cs_sz, ctor_get(e,0), if is_scalar(ctor_get(e,0)) {99} else {tag(ctor_get(e,0))}) }; }
                        let (key, decl) = unsafe { (ctor_get(e, 0), ctor_get(e, 1)) };
                        eprintln!("  {} {}", name_string(key), name_string(decl));
                        n += 1;
                    }
                }
            }
        }
        println!("{n} tactic elaborators");
    }
    if args[1] == "entries" {
        let i = im.modules.len() - 1;
        let show = |root: O, what: &str| unsafe {
            let es = ctor_get(root, 4);
            for k in 0..array_size(es) {
                let p = array_get(es, k);
                println!("{what} {} {}", name_string(ctor_get(p, 0)), array_size(ctor_get(p, 1)));
            }
        };
        show(im.modules[i].ir.root, "ir");
        let parts = im.olean(i).unwrap();
        for (k, p) in parts.iter().enumerate() {
            show(p.root, ["olean", "server", "private"][k]);
        }
    }
    if args[1] == "externs" {
        let mut v: Vec<_> = by_name.iter().filter(|(_, d)| unsafe { tag(**d) } == 1).collect();
        v.sort_by_key(|(n, _)| (*n).clone());
        for (_, &d) in v {
            let h = unsafe { decode_head(d) };
            println!("{} {:?}", head_string(&h), h.ext.unwrap());
        }
    }
    if args[1] == "decode" {
        struct R;
        impl Resolve for R {
            fn fun(&mut self, _: O) -> u32 {
                0
            }
        }
        let (mut n, mut instrs, mut structs) = (0, 0usize, 0);
        fn count(b: &Block, c: &mut usize, s: &mut usize) {
            *c += b.instrs.len() + 1;
            for i in &b.instrs {
                if let Instr::VDecl(_, Ty::Struct(_) | Ty::Union(_), _) = i {
                    *s += 1;
                }
            }
            if let Term::Case(_, _, _, alts) = &*b.term {
                for (_, a) in alts {
                    count(a, c, s);
                }
            }
        }
        for &d in by_name.values() {
            let h = unsafe { decode_head(d) };
            if h.ext.is_none() {
                let c = unsafe { decode_code(&h, &mut R) };
                count(&c.body, &mut instrs, &mut structs);
                for j in &c.jps {
                    count(&j.body, &mut instrs, &mut structs);
                }
                n += 1;
            }
        }
        eprintln!("decoded {n} bodies, {instrs} instructions, {structs} struct/union values in {:?}", t.elapsed());
    }
    if args[1] == "dump" {
        for n in &rest[split + 1..] {
            match by_name.get(n) {
                Some(&d) => {
                    let h = unsafe { decode_head(d) };
                    println!("{}", head_string(&h));
                    if h.ext.is_none() {
                        struct R;
                        impl Resolve for R {
                            fn fun(&mut self, _: O) -> u32 {
                                0
                            }
                        }
                        let c = unsafe { decode_code(&h, &mut R) };
                        println!("{:#?}", c.body);
                    } else {
                        println!("  extern {:?}", h.ext);
                    }
                }
                None => println!("-- {n}: no IR"),
            }
        }
    }
}
