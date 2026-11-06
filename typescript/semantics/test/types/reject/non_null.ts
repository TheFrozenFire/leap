// expect: 4:10: non-null assertions are unsupported in typed code
export function main(xs: number[]): number {
  const first: number | undefined = xs[0];
  return first! + 1;
}
