const base = {get value() { return this.stored; }};
const child = {stored: 11, read() { return (() => super.value)(); }};
Object.setPrototypeOf(child, base);
export function main() { return child.read(); }
