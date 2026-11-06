export function swap(p: [number, number]): number {
  let a = 0;
  let b = 0;
  [a, b] = p;
  [a, b] = [b, a];
  return a - b;
}

export function fields(o: { x: number; y: string }): string {
  let x = 0;
  let label = "";
  ({ x, y: label } = o);
  return label + x;
}

export function nestedDefaults(xs: [number, [string, boolean]], ys: number[]): string {
  let n = 0;
  let s = "";
  let flag = false;
  let first = 0;
  let rest: number[] = [];
  [n, [s, flag]] = xs;
  [first = -1, , ...rest] = ys;
  return s + n + flag + first + rest.length;
}
