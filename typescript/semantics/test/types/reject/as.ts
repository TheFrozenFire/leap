// expect: 3:11: type assertions ('as') are unsupported in typed code
export function main(u: unknown): number {
  return (u as number) * 2;
}
