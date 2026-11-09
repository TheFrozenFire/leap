//! `leap-elab pretty-check FORMATS`: the layout of `FormatCases.lean`'s documents against Lean's.
use super::format::{Flatten, Format};
use serde_json::Value;

fn doc(v: &Value) -> Format {
    let a = v.as_array().expect("document");
    match a[0].as_str().unwrap() {
        "nil" => Format::Nil,
        "line" => Format::Line,
        "align" => Format::Align(a[1].as_bool().unwrap()),
        "text" => Format::text(a[1].as_str().unwrap()),
        "nest" => Format::nest(a[1].as_i64().unwrap(), doc(&a[2])),
        "app" => doc(&a[1]).append(doc(&a[2])),
        "group" => Format::Group(std::rc::Rc::new(doc(&a[1])), if a[2] == "fill" { Flatten::Fill } else { Flatten::AllOrNone }),
        "tag" => Format::tag(a[1].as_u64().unwrap(), doc(&a[2])),
        k => panic!("document {k}"),
    }
}

pub fn main(args: &[String]) {
    let text = std::fs::read_to_string(&args[0]).expect("FORMATS");
    let (mut n, mut ok) = (0, 0);
    for line in text.lines() {
        let v: Value = serde_json::from_str(line).expect("case");
        let got = doc(&v["f"]).pretty(v["w"].as_u64().unwrap() as usize, 0, 0);
        n += 1;
        if got == v["out"].as_str().unwrap() {
            ok += 1;
        } else if n - ok <= 5 {
            println!("width {}: {}\n   ours  {got:?}\n   stock {:?}", v["w"], v["f"], v["out"]);
        }
    }
    println!("formats {ok}/{n} laid out as Lean does");
}
