export function main() {
  const a = Object.preventExtensions([]);
  const before = Object.getOwnPropertyDescriptor(a, "length");
  Object.freeze(a);
  return [before, Object.isSealed(a), Object.isFrozen(a), Object.getOwnPropertyDescriptor(a, "length")];
}
