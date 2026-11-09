/-
`lean --run FormatCases.lean OUT N`: N pseudo-random `Std.Format` documents, each with a width and its rendering by
`Format.pretty`, one JSON line per case (`leap-elab pretty-check OUT` compares leap's layout with them).
A document is `["nil"]`, `["line"]`, `["align", force]`, `["text", s]`, `["nest", n, f]`, `["app", f, g]`,
`["group", f, "all" | "fill"]` or `["tag", n, f]`.
-/
import Lean
open Lean Std

/-- A linear congruential generator. -/
def next (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % (2 ^ 64)

def texts : Array String := #["a", "bb", "ccc", "fun x =>", "(", ")", "[", "]", ", ", " ", "λ", "αβγ", "x\ny", "\n", "", "long_identifier_name", "⟨", "⟩"]

partial def gen (s : Nat) (depth : Nat) : Format × Json × Nat :=
  let s := next s
  let k := (s / 65536) % (if depth == 0 then 4 else 9)
  match k with
  | 0 => let s := next s; let t := texts[(s / 65536) % texts.size]!; (Format.text t, Json.arr #["text", t], s)
  | 1 => (Format.line, Json.arr #["line"], s)
  | 2 => (Format.nil, Json.arr #["nil"], s)
  | 3 => let s := next s; let b := (s / 65536) % 2 == 0; (Format.align b, Json.arr #["align", b], s)
  | 4 => let s := next s; let n : Int := ((s / 65536) % 7 : Nat) - 2; let (f, j, s) := gen s (depth - 1)
         (Format.nest n f, Json.arr #["nest", toJson n, j], s)
  | 5 => let s := next s; let fill := (s / 65536) % 3 == 0; let (f, j, s) := gen s (depth - 1)
         (Format.group f (if fill then .fill else .allOrNone), Json.arr #["group", j, if fill then "fill" else "all"], s)
  | 6 => let (f, j, s) := gen s (depth - 1); (Format.tag 3 f, Json.arr #["tag", 3, j], s)
  | _ => let (f, j, s) := gen s (depth - 1); let (g, k, s) := gen s (depth - 1)
         (f ++ g, Json.arr #["app", j, k], s)

def main (args : List String) : IO Unit := do
  let out := args[0]!
  let n := args[1]!.toNat!
  let h ← IO.FS.Handle.mk out .write
  let mut s := 42
  for _ in [0:n] do
    s := next s
    let depth := 3 + (s / 65536) % 6
    let (f, j, s') := gen s depth
    s := next s'
    let w := 1 + (s / 65536) % 40
    h.putStrLn <| Json.compress <| Json.mkObj [("f", j), ("w", w), ("out", f.pretty w)]
