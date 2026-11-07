/** @ensures same(result, [...old(xs), value]) */
export function appendInPlace(xs: number[], value: number): number[] {
  xs.push(value);
  return xs;
}
