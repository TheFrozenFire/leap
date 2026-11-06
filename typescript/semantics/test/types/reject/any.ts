// expect: 3:12: 'any' is unsupported in typed code
export function main(): number {
  const x: any = "not a number";
  return x * 2;
}
