import JS.Number

namespace Sorting

/-- The shallow model of `sorting/sort.ts`'s `insert`. -/
def insert (x : JS.Number) (xs : Array JS.Number) : Array JS.Number :=
  if h : xs.size = 0 then #[x]
  else
    let head := xs[0]
    let tail := xs.extract 1 xs.size
    if JS.Number.lessThan head x = some false then #[x] ++ xs
    else #[head] ++ insert x tail
termination_by xs.size
decreasing_by simp [Array.size_extract]; omega

/-- The shallow model of `sorting/sort.ts`'s `sort`. -/
def sort (xs : Array JS.Number) : Array JS.Number :=
  if h : xs.size = 0 then #[]
  else
    let head := xs[0]
    let tail := xs.extract 1 xs.size
    insert head (sort tail)
termination_by xs.size
decreasing_by simp [Array.size_extract]; omega

/-- The `while` loop in `sorting/mergeSort.ts`, returning the final result and counters. -/
def mergeLoop (left right result : Array JS.Number) (i j : Nat) :
    Array JS.Number × Nat × Nat :=
  if h : i < left.size ∧ j < right.size then
    if JS.Number.lessThan right[j] left[i] = some false then
      let result := result.push left[i]
      let i := i + 1
      mergeLoop left right result i j
    else
      let result := result.push right[j]
      let j := j + 1
      mergeLoop left right result i j
  else (result, i, j)
termination_by (left.size - i) + (right.size - j)
decreasing_by all_goals omega

/-- The shallow model of `sorting/mergeSort.ts`'s `merge`. -/
def merge (left right : Array JS.Number) : Array JS.Number :=
  let result := #[]
  let i := 0
  let j := 0
  let (result, i, j) := mergeLoop left right result i j
  result ++ left.extract i left.size ++ right.extract j right.size

/-- The shallow model of `sorting/mergeSort.ts`'s `mergeSort`. -/
def mergeSort (xs : Array JS.Number) : Array JS.Number :=
  if xs.size ≤ 1 then xs
  else
    let mid := xs.size / 2
    let left := mergeSort (xs.extract 0 mid)
    let right := mergeSort (xs.extract mid xs.size)
    merge left right
termination_by xs.size
decreasing_by all_goals simp [Array.size_extract]; omega

end Sorting
