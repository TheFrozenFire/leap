export function numberBits(value) {
  const view = new DataView(new ArrayBuffer(8));
  view.setFloat64(0, value, false);
  return view.getBigUint64(0, false).toString(16).padStart(16, '0');
}

export function serializeString(value) {
  let result = '"';
  for (let i = 0; i < value.length; i++) result += value.charCodeAt(i).toString(16).padStart(4, '0');
  return result + '"';
}

/** The value encoding of JS.serialize, with eight levels of object nesting. */
function serializeAt(value, depth) {
  if (value === undefined) return 'u';
  if (value === null) return 'null';
  if (typeof value === 'boolean') return String(value);
  if (typeof value === 'number') return Number.isNaN(value) ? 'n:nan' : 'n:' + numberBits(value);
  if (typeof value === 'string') return serializeString(value);
  if (depth === 0) return '…';
  if (Array.isArray(value)) {
    const elems = [];
    for (let i = 0; i < value.length; i++) elems.push(Object.hasOwn(value, i) ? serializeAt(value[i], depth - 1) : '');
    return '[' + elems.join(',') + ']';
  }
  if (typeof value === 'function') return 'function';
  if (value instanceof Error) return 'error:' + serializeAt(Object.hasOwn(value, 'message') ? value.message : undefined, depth - 1);
  if (typeof value === 'object') return '{' + Object.keys(value).map(k => serializeString(k) + ':' + serializeAt(value[k], depth - 1)).join(',') + '}';
  throw new Error(`unsupported serialization type: ${typeof value}`);
}

export function serialize(value) {
  return serializeAt(value, 8);
}
