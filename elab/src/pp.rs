//! A compact printer for terms, for diagnostics.
use crate::expr::{E, Expr};
use crate::meta::Meta;

pub fn pp(m: &Meta, e: Expr, depth: u32) -> String {
    let mut s = String::new();
    go(m, e, depth, &mut s);
    s
}

fn go(m: &Meta, e: Expr, depth: u32, s: &mut String) {
    if depth == 0 {
        s.push('…');
        return;
    }
    match m.st.get(e) {
        E::BVar(i) => s.push_str(&format!("#{i}")),
        E::FVar(x) => s.push_str(&m.st.names.display(m.fvars[x as usize].name)),
        E::MVar(i) => match m.massign.get(i as usize).copied().flatten() {
            Some(v) => go(m, v, depth, s),
            None => s.push_str(&format!("?m{i}")),
        },
        E::Sort(l) => s.push_str(&format!("Sort({})", m.st.lv.display(&m.st.names, l))),
        E::Const(c, _) => s.push_str(&m.st.names.display(c)),
        E::App(..) => {
            let (f, args) = m.st.app_args(e);
            s.push('(');
            go(m, f, depth, s);
            for a in args {
                s.push(' ');
                go(m, a, depth - 1, s);
            }
            s.push(')');
        }
        E::Lam(x, _, t, b) => {
            s.push_str(&format!("(fun {} : ", m.st.names.display(x)));
            go(m, t, depth - 1, s);
            s.push_str(" => ");
            go(m, b, depth - 1, s);
            s.push(')');
        }
        E::Pi(x, bi, t, b) => {
            s.push_str(&format!("({}({}) : ", match bi { crate::expr::BI::Default => "", crate::expr::BI::Implicit => "{}", crate::expr::BI::StrictImplicit => "⦃⦄", crate::expr::BI::Inst => "[]" }, m.st.names.display(x)));
            go(m, t, depth - 1, s);
            s.push_str(") → ");
            go(m, b, depth - 1, s);
        }
        E::Let(x, _, v, b, _) => {
            s.push_str(&format!("(let {} := ", m.st.names.display(x)));
            go(m, v, depth - 1, s);
            s.push_str("; ");
            go(m, b, depth - 1, s);
            s.push(')');
        }
        E::Nat(k) => s.push_str(&k.to_string()),
        E::BigNat(i) => s.push_str(&m.st.ex.bignats[i as usize].to_string()),
        E::Str(i) => s.push_str(&format!("{:?}", m.st.ex.strs[i as usize])),
        E::Proj(_, i, x) => {
            go(m, x, depth - 1, s);
            s.push_str(&format!(".{}", i + 1));
        }
    }
}
