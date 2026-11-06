// expect: 3:4: a destructuring target must be a variable or a nested pattern
export function setX(o: { x: number }, p: [number]): number {
  [o.x] = p;
  return o.x;
}
