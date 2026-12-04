//! Lean.Json.compress's work queue and string escaping.
use super::*;
use crate::interp::{Host, Rt};
use crate::view::{Array, Str};
use crate::views::{Json, JsonNumber, JsonView, TreeImplView};
use num_traits::ToPrimitive;

fn escaped(out: &mut String, text: &str) {
    const HEX: &[u8] = b"0123456789abcdef";
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            c if c < ' ' => {
                out.push_str("\\u00");
                out.push(HEX[c as usize >> 4] as char);
                out.push(HEX[c as usize & 15] as char);
            }
            c => out.push(c),
        }
    }
}

fn quoted(out: &mut String, text: &str) {
    out.push('"');
    escaped(out, text);
    out.push('"');
}

/// JsonNumber.toString bounds its decimal part by nine plus the mantissa's digit count.
fn number(out: &mut String, value: Ref<'_, JsonNumber>) {
    let mantissa = crate::prims::num::int_big(value.mantissa().raw()).to_string();
    let exponent = value.exponent().big();
    if exponent == 0.into() { out.push_str(&mantissa); return; }
    let digits = mantissa.strip_prefix('-').unwrap_or(&mantissa);
    if mantissa.starts_with('-') { out.push('-'); }
    let bound = digits.len() + 9;
    let places = exponent.to_usize().map_or(bound, |n| n.min(bound));
    let exp = exponent - places;
    let split = digits.len().saturating_sub(places);
    out.push_str(if split == 0 { "0" } else { &digits[..split] });
    let right = digits[split..].trim_end_matches('0');
    if !right.is_empty() || exp != 0.into() {
        out.push('.');
        if !right.is_empty() {
            for _ in digits.len()..places { out.push('0'); }
            out.push_str(right);
        }
        if exp != 0.into() { out.push_str("e-"); out.push_str(&exp.to_string()); }
    }
}

struct Queue<'a> {
    kinds: Vec<usize>,
    values: Vec<Ref<'a, Json>>,
    keys: Vec<Ref<'a, Str>>,
}

impl Queue<'_> {
    fn render(mut self, mut out: String) -> String {
        while let Some(kind) = self.kinds.pop() {
            match kind {
                0 => {
                    let value = self.values.pop().expect("JSON queue value");
                    match value.view() {
                        JsonView::Null => out.push_str("null"),
                        JsonView::Bool(b) => out.push_str(if b.b() { "true" } else { "false" }),
                        JsonView::Num(n) => number(&mut out, n.n()),
                        JsonView::Str(s) => quoted(&mut out, s.s().as_str()),
                        JsonView::Arr(a) => {
                            out.push('[');
                            self.kinds.push(2);
                            for x in a.elems().iter().rev() {
                                self.kinds.push(1);
                                self.values.push(x);
                            }
                        }
                        JsonView::Obj(o) => {
                            out.push('{');
                            self.kinds.push(4);
                            // TreeMap.Raw.foldr visits right, key, left. The work queue pops the
                            // fields in the opposite order, preserving Lean's string-key order.
                            let mut tree = o.kv_pairs();
                            let mut path = Vec::new();
                            loop {
                                while let TreeImplView::Inner(node) = tree.view() { path.push(node); tree = node.r(); }
                                let Some(node) = path.pop() else { break; };
                                self.kinds.push(3);
                                self.keys.push(node.k());
                                self.values.push(node.v());
                                tree = node.l();
                            }
                        }
                    }
                }
                1 | 3 => {
                    if kind == 3 {
                        quoted(&mut out, self.keys.pop().expect("JSON queue field key").as_str());
                        out.push(':');
                    }
                    if self.kinds.last().copied() != Some(if kind == 1 { 2 } else { 4 }) { self.kinds.push(5); }
                    self.kinds.push(0);
                }
                2 => out.push(']'),
                4 => out.push('}'),
                5 => out.push(','),
                _ => unreachable!("JSON work-item kind"),
            }
        }
        out
    }
}

crate::prim! {
    /// `Lean.Json.compress (j)`.
    fn compress(rt, j: Obj<Json>) -> Obj<Str> {
        let queue = Queue { kinds: vec![0], values: vec![j.borrow()], keys: Vec::new() };
        Ok(Obj::string_of(&queue.render(String::new())))
    }
}

crate::prim! {
    /// `Lean.Json.compress.go (acc) (q)`: its work queue `{ kinds, values, keys }`.
    fn compress_go(rt, acc: Obj<Str>, q: Obj) -> Obj<Str> {
        let (acc, q) = (acc.borrow(), q.borrow());
        let field = |i| q.field(i).downcast::<Array<Any>>().map_err(crate::interp::Trap);
        let kinds = field(0)?.iter().map(|k| k.unbox()).collect();
        let values = q.field(1).downcast::<Array<Json>>().map_err(crate::interp::Trap)?.iter().collect();
        let keys = q.field(2).downcast::<Array<Str>>().map_err(crate::interp::Trap)?.iter().collect();
        let queue = Queue { kinds, values, keys };
        Ok(Obj::string_of(&queue.render(acc.as_str().to_owned())))
    }
}

pub fn register<H: Host>(rt: &mut Rt<H>) {
    rt.over_typed("Lean.Json.compress", compress());
    rt.over_typed("_private.Lean.Data.Json.Printer.0.Lean.Json.compress.go", compress_go());
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ctor(tag: u8, fields: &[O]) -> O {
        unsafe {
            let node = alloc_ctor(tag, fields.len(), 0);
            for (i, &field) in fields.iter().enumerate() { ctor_set(node, i, field); }
            node
        }
    }

    fn json_number(mantissa: num_bigint::BigInt, exponent: num_bigint::BigInt) -> O {
        ctor(2, &[ctor(0, &[crate::prims::num::mk_int(mantissa), crate::prims::num::mk_nat(exponent)])])
    }

    fn json_bool(value: bool) -> O {
        unsafe {
            let node = alloc_ctor(1, 0, 1);
            *ctor_scalar(node, 0, 0) = u8::from(value);
            node
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the Lean core images of elab/lean-meta/lean-toolchain"]
    fn json_printer_matches_lean_ir_and_continuations() {
        let search = std::env::var("LEAP_LEAN_PATH").unwrap().split(':').map(Into::into).collect();
        let root = crate::images::mk_name("Lean.Data.Json.Printer");
        let (mut rt, _images) = crate::load::load(super::super::tests::NoHost, crate::images::Images::imported(search, &[root], &mut |_| None).unwrap(), &[], |_| {}).unwrap();
        dec(root);
        let reference = rt.find_str("Lean.Json.compress").unwrap();
        let go = rt.fns.iter().position(|f| crate::name::name_string(f.name) == "_private.Lean.Data.Json.Printer.0.Lean.Json.compress.go").unwrap() as u32;
        assert_eq!(rt.fns[go as usize].head.as_ref().unwrap().params.len(), 2);
        let check = |rt: &mut Rt<_>, value| {
            inc(value);
            let native = (compress::<_>().imp)(rt, &[value as u64]).unwrap() as O;
            let stock = rt.call_borrowing(reference, &[value as u64]).unwrap() as O;
            unsafe { assert_eq!(str_ref(native), str_ref(stock)); }
            dec(native); dec(stock); dec(value);
        };
        for value in [bx(0), json_bool(false), json_bool(true), ctor(4, &[crate::prims::array::mk_array(&[])]), ctor(5, &[bx(1)])] {
            check(&mut rt, value);
        }
        for mantissa in [-1234567890i64, -1000, -1, 0, 1, 100, 1234567890] {
            for exponent in [0, 1, 2, 3, 9, 10, 11, 30, 1000] { check(&mut rt, json_number(mantissa.into(), exponent.into())); }
            check(&mut rt, json_number(mantissa.into(), num_bigint::BigInt::from(1) << 100));
        }
        for text in ["", "plain ascii", "α😀", "\"\\\n\r\t\u{8}\u{c}", "\0\u{1f}\u{7f}\u{85}\u{2028}\u{2029}"] {
            check(&mut rt, ctor(3, &[mk_string(text)]));
        }
        for n in 0..12 {
            let mut tree = bx(1);
            for i in 0..n {
                tree = ctor(0, &[bx(i + 1), mk_string(&format!("key{i:02}")), ctor(3, &[mk_string("value\tα")]), tree, bx(1)]);
            }
            // Left chains require descending keys in the parent.
            let value = ctor(5, &[tree]);
            inc(value);
            check(&mut rt, value);
            let q = ctor(0, &[
                crate::prims::array::mk_array(&[bx(2), bx(1)]),
                crate::prims::array::mk_array(&[value]),
                crate::prims::array::mk_array(&[]),
            ]);
            let acc = mk_string("prefix[");
            inc(acc); inc(q);
            let native = (compress_go::<_>().imp)(&mut rt, &[acc as u64, q as u64]).unwrap() as O;
            let stock = rt.call_borrowing(go, &[acc as u64, q as u64]).unwrap() as O;
            unsafe { assert_eq!(str_ref(native), str_ref(stock)); }
            dec(native); dec(stock); dec(q); dec(acc);
        }
        let mut nested = ctor(3, &[mk_string("leaf")]);
        for _ in 0..300 { nested = ctor(4, &[crate::prims::array::mk_array(&[nested])]); }
        check(&mut rt, nested);
        for negative in [false, true] {
            let mut mantissa = num_bigint::BigInt::from(1) << 200usize;
            if negative { mantissa = -mantissa; }
            for exponent in [0, 10, 70, 1000] { check(&mut rt, json_number(mantissa.clone(), exponent.into())); }
        }
        let search = std::env::var("LEAP_LEAN_PATH").unwrap().split(':').map(Into::into).collect();
        let root = crate::images::mk_name("Lean.Data.Json.Printer");
        let (mut native_rt, _native_images) = crate::load::load(super::super::tests::NoHost, crate::images::Images::imported(search, &[root], &mut |_| None).unwrap(), &[], register).unwrap();
        dec(root);
        let public = native_rt.find_str("Lean.Json.compress").unwrap();
        let go = native_rt.fns.iter().find(|f| crate::name::name_string(f.name) == "_private.Lean.Data.Json.Printer.0.Lean.Json.compress.go").unwrap();
        assert!(matches!(go.kind, crate::interp::Kind::Prim(..)));
        let value = ctor(4, &[crate::prims::array::mk_array(&[json_bool(false), json_bool(true), bx(0), ctor(3, &[mk_string("\\α\t")])])]);
        // Running the wrapper's IR reaches the native continuation even when callers inline the wrapper.
        let result = native_rt.call_ir(public, &[value as u64]).unwrap() as O;
        unsafe { assert_eq!(str_ref(result), "[false,true,null,\"\\\\α\\u0009\"]"); }
        dec(result);
    }
}
