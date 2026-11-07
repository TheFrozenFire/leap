/** @ensures same(result, [...left, ...right]) */
export function append(left: number[], right: number[]): number[] {
  return [...left, ...right];
}
