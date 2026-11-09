//! Lean's C runtime, as primitives of the interpreter.
pub mod array;
pub mod io;
pub mod num;
pub mod string;
pub mod sys;

use crate::interp::{Host, Rt};

pub fn register<H: Host>(rt: &mut Rt<H>) {
    num::register(rt);
    string::register(rt);
    array::register(rt);
    sys::register(rt);
    io::register(rt);
}
