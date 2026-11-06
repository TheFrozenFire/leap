export function accumulators(xs: number[]): number {
  const left: number[] = [];
  const right: number[] = [];
  let i = 0;
  let count = 0;
  let total: number = 0;
  while (i < xs.length) {
    left.push(xs[i]);
    right.push(xs[i]);
    total += xs[i];
    count += 1;
    i += 1;
  }
  return left.length + right.length + count;
}
