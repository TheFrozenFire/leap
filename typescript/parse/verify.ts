import ts from 'typescript';
import { basename, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';
import { translateModule } from './ts2ast.ts';
import { projectArgs } from './project.ts';
import { checkContracts, readContracts, type FunctionContract, type Tag } from './contracts.ts';

type Ty = 'array' | 'booleans' | 'strings' | 'number' | 'nat' | 'boolean' | 'string' | `record:${string}` | `records:${string}`;
type E = { code: string; type: Ty; prop: string };
type V = E & { mutable: boolean; local: boolean; loc: string; dense: string; fresh: string };
type Vars = Map<string, V>;
type Fn = { node: ts.FunctionDeclaration; name: string; params: [string, Ty][]; result: Ty; calls: Set<string>; recursive: boolean; group: number; effect: string; loops: Loop[]; each: Each[]; size: number };
type Loop = { node: ts.WhileStatement | ts.ForStatement; name: string; params: string[]; changed: string[]; counters: [string, string][]; vars: Vars };
type Each = { node: ts.ForOfStatement; name: string; target: string; array: string; params: string[]; changed: string[]; vars: Vars };
const q = (s: string) => `«${s}»`;
const str = JSON.stringify;
const par = (s: string) => `(${s})`;
const isRecordArray = (t: Ty) => t.startsWith('records:');
const recordType = (t: Ty): Ty => `record:${t.slice(8)}`;
const isRecord = (t: Ty) => t.startsWith('record:');
const isHeap = (t: Ty) => isArray(t) || isRecord(t);
const codec = (t: Ty) => q(t.slice(7) + '_fields');
const isArray = (t: Ty) => ['array', 'booleans', 'strings'].includes(t) || isRecordArray(t);
const element = (t: Ty): Ty => isRecordArray(t) ? recordType(t) : t === 'booleans' ? 'boolean' : t === 'strings' ? 'string' : 'number';
const encode = (t: Ty) => t === 'booleans' ? 'Value.bool' : t === 'strings' ? 'Value.string' : 'Value.number';
const denseType = (t: Ty) => isRecordArray(t) ? `DenseRecords ${codec(recordType(t))}` : isRecord(t) ? `RecordValues ${codec(t)}` : t === 'array' ? 'DenseNumbers' : `DenseValues ${encode(t)}`;
const denseCtor = (t: Ty) => isRecord(t) ? 'RecordValues' : t === 'array' ? 'DenseNumbers' : 'DenseValues';
const returns = (t: Ty) => isRecordArray(t) ? `ReturnsRecords ${codec(recordType(t))}` : isRecord(t) ? `ReturnsRecord ${codec(t)}` : t === 'array' ? 'ReturnsNumbers' : `ReturnsValues ${encode(t)}`;
const returnsMethod = (t: Ty) => isRecordArray(t) ? 'returnsRecords' : isRecord(t) ? 'returnsRecord' : t === 'array' ? 'returnsNumbers' : 'returnsValues';
const typ = (t: Ty): string => isRecordArray(t) ? `Array ${typ(recordType(t))}` : isRecord(t) ? q(t.slice(7)) : ({ array: 'Array JS.Number', booleans: 'Array Bool', strings: 'Array JS.JSString', string: 'JS.JSString', number: 'JS.Number', nat: 'Nat', boolean: 'Bool' })[t as Exclude<Ty, `record:${string}` | `records:${string}`>];
const tuple = (xs: string[]) => xs.length === 1 ? xs[0] : `(${xs.join(', ')})`;
const value = (e: E, loc: string) => isHeap(e.type) ? `.object ${loc}` : e.type === 'string' ? `.string (${e.code})` : e.type === 'boolean' ? `.bool ${e.code}` : `.number ${e.type === 'nat' ? `(.ofNat ${e.code})` : e.code}`;
const statements = (s: ts.Statement) => ts.isBlock(s) ? [...s.statements] : [s];
const indent = (s: string, n = 2) => s.split('\n').map(l => ' '.repeat(n) + l).join('\n');
const makeV = (e: E, mutable: boolean, local: boolean): V => ({ ...e, mutable, local, loc: '', dense: '', fresh: '' });

/** Generates a Lean file. The kernel checks every emitted proof against the imported AST. */
export function generate(file: string, project?: string): string {
  const tr = translateModule(file, project);
  const { source } = tr;
  const fail: (node: ts.Node, message: string) => never = tr.fail;
  const request = source.statements.find(s => (ts.isImportDeclaration(s) || ts.isExportDeclaration(s)) && s.moduleSpecifier && ts.isStringLiteral(s.moduleSpecifier) && tr.module.requests.includes(s.moduleSpecifier.text));
  if (request) fail(request, 'modules that import other modules are unsupported');
  const position = (n: ts.Node) => {
    const p = source.getLineAndCharacterOfPosition(n.getStart());
    return `${tr.file}:${p.line + 1}:${p.character + 1}`;
  };
  const at = (n: ts.Node, code: string) => `ts_source ${str(position(n))} in\n${code}`;
  const fns = new Map<string, Fn>();
  const shapes = new Map<string, [string, Ty][]>();
  const typeOf = (n: ts.TypeNode): Ty => {
    if (n.kind === ts.SyntaxKind.NumberKeyword) return 'number';
    if (n.kind === ts.SyntaxKind.BooleanKeyword) return 'boolean';
    if (n.kind === ts.SyntaxKind.StringKeyword) return 'string';
    if (ts.isArrayTypeNode(n) && ts.isTypeReferenceNode(n.elementType) && ts.isIdentifier(n.elementType.typeName) && shapes.has(n.elementType.typeName.text)) return `records:${n.elementType.typeName.text}`;
    if (ts.isArrayTypeNode(n) && n.elementType.kind === ts.SyntaxKind.BooleanKeyword) return 'booleans';
    if (ts.isArrayTypeNode(n) && n.elementType.kind === ts.SyntaxKind.StringKeyword) return 'strings';
    if (ts.isArrayTypeNode(n) && n.elementType.kind === ts.SyntaxKind.NumberKeyword) return 'array';
    if (ts.isTypeReferenceNode(n) && ts.isIdentifier(n.typeName) && shapes.has(n.typeName.text)) return `record:${n.typeName.text}`;
    return fail(n, 'verification supports number, boolean, string, and primitive arrays');
  };
  for (const s of source.statements) {
    if (ts.isInterfaceDeclaration(s) || ts.isTypeAliasDeclaration(s)) {
      if (ts.isInterfaceDeclaration(s) && (s.heritageClauses || s.typeParameters)) fail(s, 'record interfaces require fixed fields');
      if (ts.isTypeAliasDeclaration(s) && (!ts.isTypeLiteralNode(s.type) || s.typeParameters)) fail(s, 'record aliases require fixed fields');
      const members = ts.isInterfaceDeclaration(s) ? s.members : (s.type as ts.TypeLiteralNode).members;
      const fields: [string, Ty][] = members.map(m => {
        if (!ts.isPropertySignature(m) || !m.name || !ts.isIdentifier(m.name) || !m.type || m.questionToken || m.modifiers?.length) return fail(m, 'record fields require mandatory primitive properties');
        const ty = typeOf(m.type);
        if (isHeap(ty) || m.name.text === '__proto__') return fail(m, 'record fields require primitive values and ordinary keys');
        return [m.name.text, ty];
      });
      if (new Set(fields.map(([n]) => n)).size !== fields.length) fail(s, 'record keys must be distinct');
      shapes.set(s.name.text, fields);
    }
  }
  for (const s of source.statements) {
    if (ts.isInterfaceDeclaration(s) || ts.isTypeAliasDeclaration(s)) continue;
    if (!ts.isFunctionDeclaration(s) || !s.name || !s.body || !s.type) fail(s, 'verification requires named, typed function declarations');
    if (s.typeParameters || s.asteriskToken || s.modifiers?.some(m => m.kind !== ts.SyntaxKind.ExportKeyword)) fail(s, 'verification requires ordinary first-order functions');
    const params: [string, Ty][] = s.parameters.map(p => {
      if (!ts.isIdentifier(p.name) || !p.type || p.initializer || p.questionToken || p.dotDotDotToken) return fail(p, 'verification requires identifier parameters with explicit types');
      return [p.name.text, typeOf(p.type)];
    });
    if (params.some(([n]) => source.statements.some(d => ts.isFunctionDeclaration(d) && d.name?.text === n))) fail(s, 'parameter names must be distinct from module functions');
    fns.set(s.name.text, { node: s, name: s.name.text, params, result: typeOf(s.type), calls: new Set(), recursive: false, group: -1, effect: '', loops: [], each: [], size: 0 });
  }
  if (!fns.size) fail(source, 'verification requires at least one function');
  const contracts = readContracts(source, fail);
  checkContracts(tr.file, source, contracts);
  const noContract: FunctionContract = { requires: [], ensures: [], decreases: undefined, spec: false };
  const contractOf = (f: Fn) => contracts.functions.get(f.node) ?? noContract;
  const loopContract = (node: ts.Node) => contracts.loops.get(node as ts.WhileStatement | ts.ForStatement);
  for (const f of fns.values()) if (contractOf(f).ensures.length && f.params.some(([n]) => n === 'result')) fail(f.node, 'a function with @ensures cannot name a parameter result');
  const stem = source.fileName.split('/').pop()!.replace(/\.ts$/, '');
  const envName = `${stem[0].toUpperCase()}${stem.slice(1)}Env`;
  let serial = 0;
  const fresh = (s: string) => `${s}${++serial}`;
  const jsString = (s: string) => `JS.JSString.mk [${Array.from({ length: s.length }, (_, i) => `(UInt16.ofNat ${s.charCodeAt(i)})`).join(', ')}]`;
  const pure = (code: string, type: Ty, prop = ''): E => ({ code, type, prop });
  const coerce = (e: E, t: Ty, n: ts.Node): E => {
    if (e.type === t) return e;
    if (e.type === 'nat' && t === 'number') return pure(`(JS.Number.ofNat ${e.code})`, t);
    return fail(n, `expected ${t}, found ${e.type}`);
  };
  const asText = (e: E, n: ts.Node) => e.type === 'string' ? e.code : e.type === 'number' ? `${e.code}.toJSString` : e.type === 'nat' ? `(JS.Number.ofNat ${e.code}).toJSString` : fail(n, 'template substitutions require numbers or strings');
  /** The translation mode: code, or a contract proposition (`@requires`, `@ensures`, `@invariant`), or a `@decreases` measure; `oldVars` is the pre-state of an `@ensures`. */
  let contract: '' | 'logic' | 'measure' = '';
  let oldVars: Vars | undefined;
  function translate(mode: 'logic' | 'measure', n: ts.Expression, vs: Vars, old: Vars | undefined, f: Fn): E {
    const saved: [typeof contract, typeof oldVars] = [contract, oldVars];
    [contract, oldVars] = [mode, old];
    try {
      const want: Ty = mode === 'logic' ? 'boolean' : 'nat';
      return coerce(expr(n, vs, want, { ...f, calls: new Set(), loops: [], each: [] }), want, n);
    } finally {
      [contract, oldVars] = saved;
    }
  }
  const proposition = (n: ts.Expression, vs: Vars, old: Vars | undefined, f: Fn) => cond(translate('logic', n, vs, old, f));
  /** The contract vocabulary of `spec.d.ts`, `!`, `Number.isNaN`, `String` and `toReversed`. */
  function vocabulary(n: ts.Expression, vs: Vars, f: Fn): E | undefined {
    const decided = (p: string) => pure(`(decide (${p}))`, 'boolean', p);
    if (ts.isPrefixUnaryExpression(n) && n.operator === ts.SyntaxKind.ExclamationToken) {
      const a = coerce(expr(n.operand, vs, 'boolean', f), 'boolean', n.operand);
      return pure(`(!${a.code})`, 'boolean', `¬(${cond(a)})`);
    }
    if (!ts.isCallExpression(n)) return undefined;
    const c = n.expression, args = n.arguments;
    const arity = (k: number) => { if (args.length !== k) fail(n, `${c.getText()} takes ${k} arguments`); };
    if (ts.isIdentifier(c) && !fns.has(c.text)) {
      if (c.text === 'forall' || c.text === 'exists') {
        arity(3);
        const i = args[0];
        if (!ts.isIdentifier(i) || vs.has(i.text) || fns.has(i.text)) return fail(i, 'a quantified variable must be a fresh identifier');
        const inner = new Map(vs);
        inner.set(i.text, makeV(pure(q(i.text), 'nat'), false, false));
        const range = cond(coerce(expr(args[1], inner, 'boolean', f), 'boolean', args[1]));
        const body = cond(coerce(expr(args[2], inner, 'boolean', f), 'boolean', args[2]));
        return decided(`${c.text === 'forall' ? '∀' : '∃'} ${q(i.text)} : Nat, ${c.text === 'forall' ? '∀' : '∃'} ${q('h_' + i.text)} : ${range}, ${body}`);
      }
      if (c.text === 'same') {
        arity(2);
        const a = expr(args[0], vs, undefined, f);
        return decided(`${a.code} = ${coerce(expr(args[1], vs, a.type, f), a.type, args[1]).code}`);
      }
      if (c.text === 'permutation') {
        arity(2);
        const a = expr(args[0], vs, undefined, f);
        if (!isArray(a.type)) return fail(args[0], 'permutation compares arrays');
        return decided(`${a.code}.toList.Perm ${coerce(expr(args[1], vs, a.type, f), a.type, args[1]).code}.toList`);
      }
      if (c.text === 'old') {
        arity(1);
        if (!oldVars) return fail(n, 'old(e) is available in @ensures');
        return expr(args[0], oldVars, undefined, f);
      }
      if (c.text === 'String') {
        arity(1);
        return pure(asText(expr(args[0], vs, 'number', f), args[0]), 'string');
      }
    }
    if (ts.isPropertyAccessExpression(c) && ts.isIdentifier(c.expression) && c.expression.text === 'Number' && c.name.text === 'isNaN') {
      arity(1);
      return pure(`(JS.Number.isNaN ${coerce(expr(args[0], vs, 'number', f), 'number', args[0]).code})`, 'boolean');
    }
    if (ts.isPropertyAccessExpression(c) && c.name.text === 'toReversed') {
      arity(0);
      const a = expr(c.expression, vs, undefined, f);
      if (!isArray(a.type)) return fail(c.expression, 'toReversed requires an array');
      return pure(`${a.code}.reverse`, a.type);
    }
    return undefined;
  }
  function expr(n: ts.Expression, vs: Vars, want: Ty | undefined, f: Fn): E {
    if (ts.isParenthesizedExpression(n)) return expr(n.expression, vs, want, f);
    if (contract) {
      const e = vocabulary(n, vs, f);
      if (e) return e;
    }
    if (ts.isIdentifier(n)) {
      const v = vs.get(n.text);
      if (!v) return fail(n, 'unbound verification variable');
      return v;
    }
    if (ts.isNumericLiteral(n)) {
      const x = Number(n.text);
      if (!Number.isSafeInteger(x) || x < 0) fail(n, 'verification requires nonnegative safe integer literals');
      return want === 'number' ? pure(`(JS.Number.ofNat ${x})`, 'number') : pure(String(x), 'nat');
    }
    if (ts.isStringLiteral(n) || ts.isNoSubstitutionTemplateLiteral(n)) return pure(jsString(n.text), 'string');
    if (ts.isTemplateExpression(n)) {
      let acc = jsString(n.head.text);
      for (const span of n.templateSpans) acc = `(${acc} ++ ${asText(expr(span.expression, vs, undefined, f), span.expression)} ++ ${jsString(span.literal.text)})`;
      return pure(acc, 'string');
    }
    if (n.kind === ts.SyntaxKind.TrueKeyword || n.kind === ts.SyntaxKind.FalseKeyword) return pure(n.kind === ts.SyntaxKind.TrueKeyword ? 'true' : 'false', 'boolean');
    if (ts.isObjectLiteralExpression(n)) {
      if (!want || !isRecord(want)) return fail(n, 'object literals require an explicit interface or record alias');
      const fields = shapes.get(want.slice(7))!;
      if (n.properties.length !== fields.length) return fail(n, 'object literals must initialize every field');
      const values = new Map<string, E>();
      for (const p of n.properties) {
        if (!ts.isPropertyAssignment(p) || !ts.isIdentifier(p.name) || !isPure(p.initializer)) return fail(p, 'record initializers require fixed keys and pure primitive values');
        const field = fields.find(([key]) => key === p.name.getText());
        if (!field || values.has(field[0])) return fail(p, 'record literal keys must match its declared shape');
        values.set(field[0], coerce(expr(p.initializer, vs, field[1], f), field[1], p.initializer));
      }
      return pure(`(${q(want.slice(7))}.mk ${fields.map(([key]) => values.get(key)!.code).join(' ')})`, want);
    }
    if (ts.isPropertyAccessExpression(n)) {
      const a = expr(n.expression, vs, undefined, f);
      if (isRecord(a.type)) {
        const field = shapes.get(a.type.slice(7))!.find(([key]) => key === n.name.text);
        if (!field) return fail(n, 'property is absent from the declared record shape');
        return pure(`${a.code}.${q(field[0])}`, field[1]);
      }
    }
    if (ts.isPropertyAccessExpression(n) && n.name.text === 'length') {
      const a = expr(n.expression, vs, undefined, f);
      if (!isArray(a.type) && a.type !== 'string') return fail(n.expression, 'length requires an array or string');
      return pure(`${a.code}.${a.type === 'string' ? 'length' : 'size'}`, 'nat');
    }
    if (ts.isElementAccessExpression(n)) {
      const a = expr(n.expression, vs, undefined, f);
      if (!isArray(a.type) && a.type !== 'string') return fail(n.expression, 'indexing requires an array or string');
      const i = coerce(expr(n.argumentExpression, vs, 'nat', f), 'nat', n.argumentExpression);
      if (a.type === 'string') return pure(`(JS.JSString.mk [${a.code}.units[${i.code}]'(by change ${i.code} < ${a.code}.length; ts_omega ${str(position(n))})])`, 'string');
      return pure(`(${a.code}[${i.code}]'(by ts_omega ${str(position(n))}))`, element(a.type));
    }
    if (assignment(n)) return assigned(n, vs, f)[1];
    if (ts.isBinaryExpression(n)) {
      const op = n.operatorToken.getText();
      if (op === '&&' || op === '||') {
        const b = coerce(expr(n.right, vs, 'boolean', f), 'boolean', n.right);
        if (contract && op === '||' && ts.isPrefixUnaryExpression(n.left) && n.left.operator === ts.SyntaxKind.ExclamationToken) {
          const p = `(${cond(coerce(expr(n.left.operand, vs, 'boolean', f), 'boolean', n.left.operand))}) → (${cond(b)})`;
          return pure(`(decide (${p}))`, 'boolean', p);
        }
        const a = coerce(expr(n.left, vs, 'boolean', f), 'boolean', n.left);
        const p = `(${cond(a)}) ${op === '&&' ? '∧' : '∨'} (${cond(b)})`;
        return pure(`(decide (${p}))`, 'boolean', p);
      }
      let a = expr(n.left, vs, want, f), b = expr(n.right, vs, a.type, f);
      if (a.type === 'nat' && b.type === 'number') a = coerce(a, 'number', n.left);
      if (a.type === 'number' && b.type === 'nat') b = coerce(b, 'number', n.right);
      if (contract && op === '*') {
        if (a.type !== 'nat' || b.type !== 'nat') return fail(n, 'contract multiplication requires lengths, counters and nonnegative integer literals');
        return pure(`(${a.code} * ${b.code})`, 'nat');
      }
      if (contract === 'logic' && op === '-' && a.type === 'nat') return fail(n, 'contracts subtract lengths and counters only in @decreases; add on the other side instead');
      return binary(n, a, b);
    }

    if (ts.isConditionalExpression(n)) {
      const c = cond(expr(n.condition, vs, 'boolean', f));
      const a = expr(n.whenTrue, vs, want, f), b = coerce(expr(n.whenFalse, vs, want ?? a.type, f), a.type, n.whenFalse);
      return pure(`(if h : ${c} then ${a.code} else ${b.code})`, a.type);
    }
    if (ts.isArrayLiteralExpression(n)) {
      const t: Ty = want && isArray(want) ? want : n.elements.length ? (() => {
        const e = n.elements[0];
        const t = expr(ts.isSpreadElement(e) ? e.expression : e, vs, undefined, f).type;
        return isArray(t) ? t : isRecord(t) ? `records:${t.slice(7)}` : t === 'boolean' ? 'booleans' : t === 'string' ? 'strings' : 'array';
      })() : 'array';
      const parts = n.elements.map(e => ts.isSpreadElement(e)
        ? coerce(expr(e.expression, vs, t, f), t, e).code
        : `#[${coerce(expr(e, vs, element(t), f), element(t), e).code}]`);
      return pure(parts.length ? par(parts.join(' ++ ')) : `(#[] : ${typ(t)})`, t);
    }
    if (ts.isCallExpression(n)) {
      const c = n.expression;
      if (ts.isPropertyAccessExpression(c)) {
        if (ts.isIdentifier(c.expression) && c.expression.text === 'Math' && c.name.text === 'floor') {
          const a = n.arguments[0];
          if (n.arguments.length !== 1 || !ts.isBinaryExpression(a) || a.operatorToken.kind !== ts.SyntaxKind.SlashToken || a.right.getText() !== '2') return fail(n, 'verification supports Math.floor(n / 2)');
          return pure(`(${coerce(expr(a.left, vs, 'nat', f), 'nat', a.left).code} / 2)`, 'nat');
        }
        const receiver = expr(c.expression, vs, undefined, f);
        if (receiver.type === 'string') {
          const name = c.name.text;
          if (name === 'slice' && n.arguments.length >= 1 && n.arguments.length <= 2) {
            const a = coerce(expr(n.arguments[0], vs, 'number', f), 'number', n.arguments[0]);
            const b = n.arguments[1] ? coerce(expr(n.arguments[1], vs, 'number', f), 'number', n.arguments[1]) : pure(`(JS.Number.ofNat ${receiver.code}.length)`, 'number');
            return pure(`(sliceString ${receiver.code} ${a.code} ${b.code})`, 'string');
          }
          if (['startsWith', 'includes', 'indexOf'].includes(name) && n.arguments.length === 1) {
            const needle = coerce(expr(n.arguments[0], vs, 'string', f), 'string', n.arguments[0]);
            const found = `(JS.Builtins.String.findPosition false ${receiver.code} ${needle.code} 0)`;
            if (name === 'startsWith') return pure(`(JS.Builtins.String.matchesAt ${receiver.code} ${needle.code} 0)`, 'boolean');
            if (name === 'includes') return pure(`${found}.isSome`, 'boolean');
            return pure(`(match ${found} with | some i => JS.Number.ofNat i | none => JS.Number.ofInt (-1))`, 'number');
          }
          return fail(n, 'string verification supports slice(start, end), startsWith, includes and indexOf with one search argument');
        }
        if (c.name.text === 'slice' && n.arguments.length >= 1 && n.arguments.length <= 2) {
          const a = expr(c.expression, vs, undefined, f);
          if (!isArray(a.type)) return fail(c.expression, 'slice requires a primitive array');
          const start = coerce(expr(n.arguments[0], vs, 'nat', f), 'nat', n.arguments[0]).code;
          const stop = n.arguments[1] ? coerce(expr(n.arguments[1], vs, 'nat', f), 'nat', n.arguments[1]).code : `${a.code}.size`;
          return pure(`(${a.code}.extract ${start} ${stop})`, a.type);
        }
        return fail(n, 'verification supports slice, push, and Math.floor');
      }
      if (!ts.isIdentifier(c) || !fns.has(c.text)) return fail(c, 'verification calls must name module functions');
      const g = fns.get(c.text)!;
      if (g.effect) return fail(n, 'calls to functions with argument effects require effect composition');
      if (g === f) f.recursive = true; else f.calls.add(g.name);
      if (n.arguments.length !== g.params.length) return fail(n, 'verification requires full application');
      return pure(`(${q(g.name)} ${n.arguments.map((a, i) => coerce(expr(a, vs, g.params[i][1], f), g.params[i][1], a).code).join(' ')})`, g.result);
    }
    return fail(n, `verification does not support ${ts.SyntaxKind[n.kind]}`);
  }
  function binary(n: ts.BinaryExpression, a: E, b: E): E {
    const op = n.operatorToken.getText().replace(/=$/, m => ['+=', '-='].includes(n.operatorToken.getText()) ? '' : m);
      if (op === '+' && a.type === 'string' && b.type === 'string') return pure(`(${a.code} ++ ${b.code})`, 'string');
      if (op === '+' || op === '-') {
        if (a.type !== b.type || !['nat', 'number'].includes(a.type)) return fail(n, 'arithmetic requires numeric operands');
        return a.type === 'nat' ? pure(`(${a.code} ${op} ${b.code})`, 'nat') : pure(`(JS.Number.${op === '+' ? 'add' : 'sub'} ${a.code} ${b.code})`, 'number');
      }
      if (!['<', '<=', '>', '>=', '===', '!=='].includes(op)) return fail(n, `verification does not support operator ${op}`);
      let p: string;
      if (a.type === 'nat' && b.type === 'nat') {
        p = `${a.code} ${{ '<': '<', '<=': '≤', '>': '>', '>=': '≥', '===': '=', '!==': '≠' }[op]} ${b.code}`;
      } else if (a.type === 'number' && b.type === 'number') {
        p = op === '<=' ? `JS.Number.lessThan ${b.code} ${a.code} = some false`
          : op === '>=' ? `JS.Number.lessThan ${a.code} ${b.code} = some false`
          : op === '<' ? `JS.Number.lessThan ${a.code} ${b.code} = some true`
          : op === '>' ? `JS.Number.lessThan ${b.code} ${a.code} = some true`
          : `JS.Number.equal ${a.code} ${b.code} = ${op === '===' ? 'true' : 'false'}`;
      } else if (a.type === b.type && ['boolean', 'string'].includes(a.type) && ['===', '!=='].includes(op)) p = `${a.code} ${op === '===' ? '=' : '≠'} ${b.code}`;
      else return fail(n, 'verification comparison has incompatible operands');
      return pure(`(decide (${p}))`, 'boolean', p);
  }
  const assignment = (n: ts.Expression): n is ts.BinaryExpression => ts.isBinaryExpression(n) && ['=', '+=', '-='].includes(n.operatorToken.getText());
  function assigned(n: ts.BinaryExpression, vs: Vars, f: Fn): [string, E] {
    if (!ts.isIdentifier(n.left)) return fail(n.left, 'verification assignment requires a local identifier');
    const name = n.left.text, old = vs.get(name);
    if (!old?.mutable || isArray(old.type)) return fail(n, 'verification assignment requires a mutable scalar');
    if (!isPure(n.right)) return fail(n.right, 'assignment right operand must be pure');
    const rhs = coerce(expr(n.right, vs, old.type, f), old.type, n.right);
    return [name, n.operatorToken.kind === ts.SyntaxKind.EqualsToken ? rhs : binary(n, old, rhs)];
  }
  function stateExpr(n: ts.Expression, vs: Vars, want: Ty | undefined, f: Fn): [E, Vars] {
    if (ts.isParenthesizedExpression(n)) return stateExpr(n.expression, vs, want, f);
    if (assignment(n)) {
      const [name, e] = assigned(n, vs, f), next = new Map(vs);
      next.set(name, { ...vs.get(name)!, ...e });
      return [e, next];
    }
    if (ts.isBinaryExpression(n) && !isPure(n)) {
      if (['&&', '||'].includes(n.operatorToken.getText())) return fail(n, 'effectful short-circuit operands require branch state joining');
      const [a, vs1] = stateExpr(n.left, vs, want, f);
      const [b, vs2] = stateExpr(n.right, vs1, a.type, f);
      return [binary(n, a, b), vs2];
    }
    return [expr(n, vs, want, f), vs];
  }
  function cond(e: E): string {
    if (e.type !== 'boolean') throw new Error('nonboolean condition');
    return e.prop || `${e.code} = true`;
  }
  function decl(n: ts.VariableStatement, vs: Vars, f: Fn): [string, Vars] {
    if (!(n.declarationList.flags & (ts.NodeFlags.Const | ts.NodeFlags.Let))) fail(n, 'verification does not support var');
    const mutable = !!(n.declarationList.flags & ts.NodeFlags.Let);
    if (n.declarationList.declarations.length !== 1) fail(n, 'verification requires one declaration per statement');
    const d = n.declarationList.declarations[0];
    if (!d.initializer) return fail(d, 'verification requires initialized declarations');
    const [e, vs1] = stateExpr(d.initializer, vs, d.type ? typeOf(d.type) : undefined, f);
    const next = new Map(vs1);
    if (isHeap(e.type) && ts.isIdentifier(d.initializer)) {
      for (const [name, v] of next) if (isHeap(v.type) && v.code === e.code) next.set(name, { ...v, local: false });
    }
    let code = '';
    const bind = (name: string, e: E, local: boolean) => {
      if (vs.has(name) || fns.has(name) || name === 'arguments' || name === 'Math') fail(d, 'verification requires distinct local names');
      code += `let ${q(name)} := ${e.code}\n`;
      next.set(name, makeV(pure(q(name), e.type), mutable, local));
    };
    if (ts.isIdentifier(d.name)) bind(d.name.text, e, ts.isArrayLiteralExpression(d.initializer) || ts.isObjectLiteralExpression(d.initializer));
    else if (ts.isArrayBindingPattern(d.name)) {
      const [h, t] = d.name.elements;
      if (d.name.elements.length !== 2 || !ts.isBindingElement(h) || !ts.isBindingElement(t) || !ts.isIdentifier(h.name) || !ts.isIdentifier(t.name) || h.dotDotDotToken || !t.dotDotDotToken || h.initializer || t.initializer || e.type !== 'array') return fail(d, 'verification supports numeric [head, ...tail]');
      bind(h.name.text, pure(`(${e.code}[0]'(by ts_omega ${str(position(d))}))`, 'number'), false);
      bind(t.name.text, pure(`(${e.code}.extract 1 ${e.code}.size)`, 'array'), true);
    } else fail(d, 'unsupported verification binding');
    return [code, next];
  }
  function change(s: ts.ExpressionStatement, vs: Vars, f: Fn): [string, E] {
    const e = s.expression;
    if (assignment(e) && ts.isPropertyAccessExpression(e.left) && ts.isIdentifier(e.left.expression)) {
      const name = e.left.expression.text, v = vs.get(name);
      if (!v?.local || !isRecord(v.type) || e.operatorToken.kind !== ts.SyntaxKind.EqualsToken) return fail(e, 'record writes require a fresh unshared record and simple assignment');
      const field = shapes.get(v.type.slice(7))!.find(([key]) => key === (e.left as ts.PropertyAccessExpression).name.text);
      if (!field || !isPure(e.right)) return fail(e, 'record writes require an existing field and a pure value');
      const rhs = coerce(expr(e.right, vs, field[1], f), field[1], e.right);
      return [name, pure(`({ ${v.code} with ${q(field[0])} := ${rhs.code} })`, v.type)];
    }
    if (assignment(e)) return assigned(e, vs, f);
    if ((ts.isPostfixUnaryExpression(e) || ts.isPrefixUnaryExpression(e)) && (e.operator === ts.SyntaxKind.PlusPlusToken || e.operator === ts.SyntaxKind.MinusMinusToken) && ts.isIdentifier(e.operand)) {
      const v = vs.get(e.operand.text);
      if (!v?.mutable || v.type !== 'nat') return fail(e, 'verification updates require mutable natural counters');
      return [e.operand.text, pure(`(${v.code} ${e.operator === ts.SyntaxKind.PlusPlusToken ? '+' : '-'} 1)`, 'nat')];
    }
    if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && e.expression.name.text === 'push' && ts.isIdentifier(e.expression.expression)) {
      const name = e.expression.expression.text, v = vs.get(name);
      if ((!v?.local && f.effect !== name) || !v || !isArray(v.type) || isRecordArray(v.type) || e.arguments.length !== 1) return fail(e, 'verification push requires a fresh unshared array and one argument');
      return [name, pure(`(${v.code}.push ${coerce(expr(e.arguments[0], vs, element(v.type), f), element(v.type), e.arguments[0]).code})`, v.type)];
    }
    return fail(s, 'verification assignment rule is not available for this statement');
  }
  type ModelControl = { brk: (vs: Vars) => string; cont: (vs: Vars) => string } | undefined;
  /** The shallow model of statements; with `site`, the proposition `site` gives at the function's loop instead of the loop and what follows it. */
  function model(ss: ts.Statement[], vs: Vars, f: Fn, done: (v: Vars) => string, control: ModelControl, site: ((vs: Vars) => string) | undefined): string {
    const [s, ...rest] = ss;
    if (!s) return done(vs);
    const next = (v: Vars) => model(rest, v, f, done, control, site);
    if (ts.isReturnStatement(s) && s.expression) return coerce(stateExpr(s.expression, vs, f.result, f)[0], f.result, s.expression).code;
    if (ts.isVariableStatement(s)) {
      const [c, v] = decl(s, vs, f);
      return c + next(v);
    }
    if (ts.isExpressionStatement(s)) {
      const [name, e] = change(s, vs, f);
      return `let ${q(name)} := ${e.code}\n${next(vs)}`;
    }
    if (ts.isIfStatement(s)) {
      const c = cond(expr(s.expression, vs, 'boolean', f));
      return `if h : ${c} then\n${indent(model(statements(s.thenStatement), vs, f, next, control, site))}\nelse\n${indent(s.elseStatement ? model(statements(s.elseStatement), vs, f, next, control, site) : next(vs))}`;
    }
    if (ts.isForOfStatement(s)) {
      if (!ts.isIdentifier(s.initializer) || !ts.isIdentifier(s.expression)) return fail(s, 'verified for-of requires an enclosing target binding and a named dense array');
      const target = s.initializer.text, array = s.expression.text;
      const arrayType = vs.get(array)?.type;
      if (!arrayType || !isArray(arrayType) || isRecordArray(arrayType) || vs.get(target)?.type !== element(arrayType) || !vs.get(target)?.mutable) return fail(s, 'for-of target must be a mutable primitive matching the dense array elements');
      const changed = new Set([target]);
      const scan = (n: ts.Node) => {
        if (ts.isExpressionStatement(n)) changed.add(change(n, vs, f)[0]);
        ts.forEachChild(n, scan);
      };
      scan(s.statement);
      if ([...changed].some(n => isArray(vs.get(n)!.type))) return fail(s, 'for-of body must keep its arrays');
      const names = [...vs.keys()], writes = names.filter(n => changed.has(n));
      const reads = names.filter(n => !changed.has(n) && (n === array || new RegExp(`\\b${n}\\b`).test(s.getText())));
      const loop: Each = { node: s, name: f.name + 'Each', target, array, params: [...reads, ...writes], changed: writes, vars: new Map(vs) };
      f.each.push(loop);
      return `let ${tuple(writes.map(q))} := (${q(loop.name)} 0 ${loop.params.map(n => vs.get(n)!.code).join(' ')})\n${next(vs)}`;
    }
    if ((ts.isBreakStatement(s) || ts.isContinueStatement(s)) && control && !s.label) return (ts.isBreakStatement(s) ? control.brk : control.cont)(vs);
    if ((ts.isWhileStatement(s) || ts.isForStatement(s)) && site) return site(vs);
    if (ts.isWhileStatement(s) || ts.isForStatement(s)) {
      if (ts.isForStatement(s) && (s.initializer || !s.condition || !s.incrementor)) return fail(s, 'verified for loops require an enclosing counter, a test, and an update');
      const changed = new Set<string>();
      const scan = (n: ts.Node) => {
        if (ts.isExpressionStatement(n)) changed.add(change(n, vs, f)[0]);
        ts.forEachChild(n, scan);
      };
      scan(s.statement);
      if (ts.isForStatement(s)) changed.add(change(ts.factory.createExpressionStatement(s.incrementor!), vs, f)[0]);
      const names = [...vs.keys()], writes = names.filter(n => changed.has(n));
      const tags = loopContract(s);
      const text = [s.getText(), ...(tags ? [...tags.invariant, ...(tags.decreases ? [tags.decreases] : [])].map(t => t.text) : [])].join(' ');
      const reads = names.filter(n => !changed.has(n) && new RegExp(`\\b${n}\\b`).test(text));
      const counters: [string, string][] = [];
      const bounds = (n: ts.Expression) => {
        if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) { bounds(n.left); bounds(n.right); return; }
        if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.LessThanToken && ts.isIdentifier(n.left) && changed.has(n.left.text) && ts.isPropertyAccessExpression(n.right) && n.right.name.text === 'length' && ts.isIdentifier(n.right.expression)) counters.push([n.left.text, n.right.expression.text]);
      };
      bounds(ts.isWhileStatement(s) ? s.expression : s.condition!);
      if (!counters.length) return fail(s, 'cannot derive a decreasing length-bounded counter measure');
      const loop: Loop = { node: s, name: f.name + 'Loop', params: [...reads, ...writes], changed: writes, counters, vars: new Map(vs) };
      f.loops.push(loop);
      const call = `(${q(loop.name)} ${loop.params.map(q).join(' ')})`;
      return `let ${tuple(writes.map(q))} := ${call}\n${next(vs)}`;
    }
    return fail(s, 'verification statement is outside the subset');
  }
  const models: string[] = [];
  const order: Fn[] = [], active = new Set<string>();
  const modelBodies = new Map<string, string>();
  for (const f of fns.values()) {
    const ss = [...f.node.body!.statements];
    const first = ss[0];
    if (ts.isExpressionStatement(first) && ts.isCallExpression(first.expression) && ts.isPropertyAccessExpression(first.expression.expression) && first.expression.expression.name.text === 'push' && ts.isIdentifier(first.expression.expression.expression)) {
      const name = first.expression.expression.expression.text;
      if (f.params.some(([n, t]) => n === name && t === 'array')) {
        if (ss.length !== 2 || !ts.isReturnStatement(ss[1]) || !ss[1].expression || ss[1].expression.getText() !== name) fail(f.node, 'argument-array effects require a push followed by return of that array');
        f.effect = name;
      }
    }
  }
  for (const f of fns.values()) {
    const vs = new Map(f.params.map(([n, t]) => [n, makeV(pure(q(n), t), true, false)]));
    modelBodies.set(f.name, model([...f.node.body!.statements], vs, f, () => fail(f.node, 'function can finish without returning'), undefined, undefined));
    if (f.recursive && !f.params.some(p => isArray(p[1]))) fail(f.node, 'recursive termination requires array arguments');
    if (f.loops.length + f.each.length > 1) fail(f.node, 'verification supports one loop per function');
    // Array sizes are affine candidates; each candidate is separately proved by Lean.
    const initial = f.node.body!.statements[0];
    if (ts.isIfStatement(initial) && ts.isReturnStatement(initial.thenStatement) && initial.thenStatement.expression && ts.isArrayLiteralExpression(initial.thenStatement.expression)) f.size = initial.thenStatement.expression.elements.filter(e => !ts.isSpreadElement(e)).length;
  }
  const groups: Fn[][] = [];
  const indexes = new Map<string, number>(), low = new Map<string, number>(), stack: Fn[] = [];
  const visit = (f: Fn) => {
    indexes.set(f.name, indexes.size); low.set(f.name, indexes.get(f.name)!);
    stack.push(f); active.add(f.name);
    for (const name of f.calls) {
      const g = fns.get(name)!;
      if (!indexes.has(name)) { visit(g); low.set(f.name, Math.min(low.get(f.name)!, low.get(name)!)); }
      else if (active.has(name)) low.set(f.name, Math.min(low.get(f.name)!, indexes.get(name)!));
    }
    if (low.get(f.name) !== indexes.get(f.name)) return;
    const group: Fn[] = [];
    let g: Fn;
    do { g = stack.pop()!; active.delete(g.name); group.push(g); } while (g !== f);
    for (const g of group) {
      g.group = groups.length;
      if (group.length > 1 && !g.params.some(p => isArray(p[1]))) fail(g.node, 'mutual termination requires an array measure on every function');
      order.push(g);
    }
    groups.push(group);
  };
  for (const f of fns.values()) if (!indexes.has(f.name)) visit(f);
  const mutual = (f: Fn) => groups[f.group].length > 1;
  for (const f of fns.values()) {
    const d = contractOf(f).decreases;
    if (!d) continue;
    if (!f.recursive || mutual(f)) fail(d.expr, '@decreases annotates a function that calls itself and no other function of its cycle');
    const scalars = new Set(f.params.filter(p => !isArray(p[1])).map(p => p[0]));
    const check = (n: ts.Node) => {
      if (ts.isIdentifier(n) && scalars.has(n.text)) fail(n, 'a function measure can mention only array parameters');
      ts.forEachChild(n, check);
    };
    check(d.expr);
  }
  /** The termination measure of a recursive function at the arguments `vs`: its `@decreases`, or the sum of its array arguments' sizes. */
  function measure(f: Fn, vs: Vars): string {
    const d = contractOf(f).decreases;
    if (d) return translate('measure', d.expr, vs, undefined, f).code;
    return f.params.filter(p => isArray(p[1])).map(([n]) => `${vs.get(n)!.code}.size`).join(' + ') || '0';
  }
  const paramVars = (f: Fn): Vars => new Map(f.params.map(([n, t]) => [n, makeV(pure(q(n), t), false, false)]));
  function loopMeasure(l: Loop, vs: Vars, f: Fn): string {
    const d = loopContract(l.node)?.decreases;
    if (d) return translate('measure', d.expr, vs, undefined, f).code;
    return l.counters.map(([i, a]) => `(${vs.get(a)!.code}.size - ${vs.get(i)!.code})`).join(' + ');
  }
  for (const f of order) {
    if (mutual(f) && groups[f.group][0] === f) models.push("mutual");
    for (const l of f.each) {
      const iterate = (vs: Vars) => `(${q(l.name)} (index + 1) ${l.params.map(n => vs.get(n)!.code).join(' ')})`;
      const body = model(statements(l.node.statement), l.vars, f, iterate, { brk: vs => tuple(l.changed.map(n => vs.get(n)!.code)), cont: iterate }, undefined);
      models.push(at(l.node, `def ${q(l.name)} (index : Nat) ${l.params.map(n => `(${q(n)} : ${typ(l.vars.get(n)!.type)})`).join(' ')} : ${l.changed.map(n => typ(l.vars.get(n)!.type)).join(' × ')} :=\n  if h : index < ${q(l.array)}.size then\n    let ${q(l.target)} := ${q(l.array)}[index]\n${indent(body, 4)}\n  else ${tuple(l.changed.map(q))}\ntermination_by ${q(l.array)}.size - index\ndecreasing_by all_goals omega`));
    }
    for (const l of f.loops) {
      const call = `(${q(l.name)} ${l.params.map(q).join(' ')})`;
      const iterate = (vs: Vars) => {
        if (ts.isWhileStatement(l.node)) return `(${q(l.name)} ${l.params.map(n => vs.get(n)!.code).join(' ')})`;
        const [name, e] = change(ts.factory.createExpressionStatement(l.node.incrementor!), vs, f);
        const next = new Map(vs); next.set(name, { ...next.get(name)!, ...e });
        return `(${q(l.name)} ${l.params.map(n => next.get(n)!.code).join(' ')})`;
      };
      const body = model(statements(l.node.statement), l.vars, f, iterate, { brk: vs => tuple(l.changed.map(n => vs.get(n)!.code)), cont: iterate }, undefined);
      models.push(at(l.node, `def ${q(l.name)} ${l.params.map(n => `(${q(n)} : ${typ(l.vars.get(n)!.type)})`).join(' ')} : ${l.changed.map(n => typ(l.vars.get(n)!.type)).join(' × ')} :=\n  if h : ${cond(expr(ts.isWhileStatement(l.node) ? l.node.expression : l.node.condition!, l.vars, 'boolean', f))} then\n${indent(body, 4)}\n  else ${tuple(l.changed.map(q))}\ntermination_by ${loopMeasure(l, l.vars, f)}\ndecreasing_by all_goals omega\n`));
    }
    models.push((mutual(f) ? (code: string) => code : (code: string) => at(f.node, code))(`def ${q(f.name)} ${f.params.map(([n, t]) => `(${q(n)} : ${typ(t)})`).join(' ')} : ${typ(f.result)} :=\n${indent(modelBodies.get(f.name)!)}\n${f.recursive || mutual(f) ? `termination_by ${measure(f, paramVars(f))}\ndecreasing_by all_goals simp [Array.size_extract]; ts_omega ${str(position(f.node))}\n` : ''}`));
    if (mutual(f) && groups[f.group].at(-1) === f) models.push('end');
  }
  type PC = { vars: Vars; arrays: V[]; frame: string; state: string; env: string; hyps: string[]; f: Fn; iterator?: string; control?: { brk: (c: PC) => string; cont: (c: PC) => string } };
  const leanSimp = (xs: string[]) => `[${xs.filter(Boolean).join(', ')}]`;
  const arith = (c: PC) => `(try simp only ${leanSimp([...order.slice(0, order.indexOf(c.f) + 1).filter(f => isArray(f.result) && (f.recursive || f.loops.length)).map(f => q(f.name + '_size')), 'Array.size_extract', 'Array.size_append', 'Array.size_push', 'Array.size_empty', 'Array.size_singleton', 'List.length_map', 'List.length_nil', 'List.length_cons', 'List.length_append', 'Array.length_toList', 'Nat.min_self', 'Nat.min_zero', 'Nat.zero_min', 'Nat.add_zero', 'Nat.sub_zero'])}) <;> ts_omega ${str(position(c.f.node))}`;
  function move(c: PC, state: string, frame: string, kept: string): PC {
    const transport = (v: V) => isHeap(v.type) ? { ...v, dense: `(${v.dense}.kept ${par(kept)})` } : v;
    return { ...c, state, frame, iterator: c.iterator ? `(${c.iterator}.extend ${frame}.world ${par(kept)})` : undefined, vars: new Map([...c.vars].map(([n, v]) => [n, transport(v)])), arrays: c.arrays.map(transport) };
  }
  const heapProof = (c: PC, v: V) => dense(c, v) + (isRecordArray(v.type) ? ".dense" : "");
  const dense = (c: PC, v: V) => c.arrays.find(a => a.loc === v.loc)?.dense ?? v.dense;
  function pureProof(n: ts.Expression, c: PC): string {
    const facts: string[] = ['evalPure', 'evalPureArgs', 'binaryP', 'isStrictlyEqual', 'number_zero', 'number_one', 'number_two', 'toBoolean', 'generated_beq'];
    const seen = new Set<string>();
    const lookups: string[] = [];
    const numFacts: string[] = [];
    const natFact = (lemma: string) => {
      const h = fresh('hnum');
      numFacts.push(`have ${h} := ${lemma}\ntry simp only [Array.size_extract, Nat.min_self, Nat.zero_min, Nat.min_zero, Nat.add_zero, Nat.sub_zero] at ${h}`); facts.push(h);
    };
    const scan = (n: ts.Node) => {
      if (ts.isIdentifier(n) && c.vars.has(n.text) && !seen.has(n.text)) {
        seen.add(n.text);
        const h = fresh('hlookup'), v = c.vars.get(n.text)!;
        lookups.push(`have ${h} : lookupVar ${c.state} ${c.env} ${str(n.text)} = some (${value(v, v.loc)}) := ${c.frame}.var rfl`);
        facts.push(h);
      }
      if (ts.isNumericLiteral(n) && !['0', '1', '2'].includes(n.text)) {
        const h = fresh('hliteral');
        const bits = new DataView(new ArrayBuffer(8)); bits.setFloat64(0, Number(n.text));
        numFacts.push(`have ${h} : (⟨${bits.getBigUint64(0)}⟩ : Number) = .ofNat ${n.text} := by decide +kernel`);
        facts.push(h);
      }
      if (ts.isPropertyAccessExpression(n) && ts.isIdentifier(n.expression)) {
        const v = c.vars.get(n.expression.text);
        if (v && isRecord(v.type)) facts.push(`${dense(c, v)}.getMemberP (key := ${str(n.name.text)}) (v := ${value(expr(n, c.vars, undefined, c.f), '')}) (by rfl)`);
      }
      if (ts.isPropertyAccessExpression(n) && n.name.text === 'length' && ts.isIdentifier(n.expression) && !isRecord(c.vars.get(n.expression.text)!.type)) {
        const v = c.vars.get(n.expression.text)!;
        facts.push(v.type === 'string' ? `getMemberP_string_length ${c.state} ${v.code}` : `${dense(c, v)}.getMemberP_length`);
      }
      if (ts.isElementAccessExpression(n) && ts.isIdentifier(n.expression)) {
        const v = c.vars.get(n.expression.text)!;
        facts.push(v.type === 'string' ? `getMemberP_string_index ${c.state} ${v.code} (i := ${expr(n.argumentExpression, c.vars, 'nat', c.f).code}) (by ${arith(c)}) (by ${arith(c)})` : `${dense(c, v)}.getMemberP_index (i := ${expr(n.argumentExpression, c.vars, 'nat', c.f).code}) (${dense(c, v)}.size_le ${c.frame}.world) (by ${arith(c)})`);
      }
      if (ts.isBinaryExpression(n) && !['&&', '||'].includes(n.operatorToken.getText())) {
        let a = expr(n.left, c.vars, undefined, c.f), b = expr(n.right, c.vars, a.type, c.f);
        if (a.type === 'nat' && b.type === 'nat') {
          const op = n.operatorToken.getText();
          if (['<', '<=', '>', '>='].includes(op)) {
            if (op === '<=' || op === '>') [a, b] = [b, a];
            natFact(`Number.lessThan_ofNat (a := ${a.code}) (b := ${b.code}) (by ${arith(c)}) (by ${arith(c)})`);
          }
          if (op === '===' || op === '!==') natFact(`Number.equal_ofNat (a := ${a.code}) (b := ${b.code}) (by ${arith(c)}) (by ${arith(c)})`);
          if (op === '+') natFact(`Number.add_ofNat (a := ${a.code}) (b := ${b.code}) (by ${arith(c)})`);
          if (op === '-') natFact(`Number.sub_ofNat (a := ${a.code}) (b := ${b.code}) (by ${arith(c)}) (by ${arith(c)})`);
        }
      }
      ts.forEachChild(n, scan);
    };
    scan(n);
    let split = '';
    if (ts.isBinaryExpression(n) && ['&&', '||'].includes(n.operatorToken.getText())) {
      const h = fresh('hshort'); split = `by_cases ${h} : ${cond(expr(n.left, c.vars, 'boolean', c.f))} <;> `; facts.push(h);
    }
    return `by\n  as_aux_lemma =>\n${indent(`${lookups.join('\n')}\n${c.arrays.filter(a => isArray(a.type)).map(a => `have := ${a.dense}.size_le ${c.frame}.world`).join('\n')}\n${numFacts.join('\n')}\n${split}simp ${leanSimp(facts)}\n${` <;> first | rfl | (ts_omega ${str(position(n))})`}`, 4)}`;
  }
  function deep(n: ts.Expression): string {
    if (ts.isParenthesizedExpression(n)) return deep(n.expression);
    if (ts.isIdentifier(n)) return `(.ident ${str(n.text)})`;
    if (ts.isStringLiteral(n) || ts.isNoSubstitutionTemplateLiteral(n)) return `(.str (${jsString(n.text)}))`;
    if (n.kind === ts.SyntaxKind.TrueKeyword || n.kind === ts.SyntaxKind.FalseKeyword) return `(.bool ${n.kind === ts.SyntaxKind.TrueKeyword ? 'true' : 'false'})`;
    if (ts.isNumericLiteral(n)) {
      const b = new DataView(new ArrayBuffer(8)); b.setFloat64(0, Number(n.text));
      return `(.num ⟨${b.getBigUint64(0)}⟩)`;
    }
    if (ts.isPropertyAccessExpression(n)) return `(.member ${deep(n.expression)} ${str(n.name.text)})`;
    if (ts.isElementAccessExpression(n)) return `(.index ${deep(n.expression)} ${deep(n.argumentExpression)})`;
    if (ts.isBinaryExpression(n)) {
      const op = ({ '+': 'add', '-': 'sub', '<': 'lt', '<=': 'le', '>': 'gt', '>=': 'ge', '===': 'strictEq', '!==': 'strictNe' } as Record<string, string>)[n.operatorToken.getText()];
      if (op) return `(.binary .${op} ${deep(n.left)} ${deep(n.right)})`;
    }
    return fail(n, 'cannot encode a pure expression');
  }
  function isPure(n: ts.Expression): boolean {
    if (ts.isObjectLiteralExpression(n) || ts.isTemplateExpression(n) || ts.isNoSubstitutionTemplateLiteral(n) || ts.isCallExpression(n) || ts.isArrayLiteralExpression(n) || ts.isConditionalExpression(n) || assignment(n) || ts.isPostfixUnaryExpression(n) || ts.isPrefixUnaryExpression(n)) return false;
    let yes = true;
    ts.forEachChild(n, child => { if (ts.isExpression(child) && !isPure(child)) yes = false; });
    return yes;
  }
  function evaluate(n: ts.Expression, want: Ty | undefined, c: PC, k: (v: V, c: PC) => string): string {
    if (ts.isParenthesizedExpression(n)) return evaluate(n.expression, want, c, k);
    const e = stateExpr(n, c.vars, want, c.f)[0];
    if (ts.isPropertyAccessExpression(n) && isRecord(expr(n.expression, c.vars, undefined, c.f).type) && !ts.isIdentifier(n.expression)) {
      return `refine evalExpr_member ?_\n${evaluate(n.expression, undefined, c, (v, c1) => `refine ⟨${value(e, '')}, ${dense(c1, v)}.getMemberP (by rfl), ?_⟩\n${k(makeV(e, false, false), c1)}`)}`;
    }
    if (ts.isElementAccessExpression(n) && isRecord(e.type) && ts.isIdentifier(n.expression)) {
      const a = c.vars.get(n.expression.text)!, i = expr(n.argumentExpression, c.vars, 'nat', c.f).code;
      const hd = dense(c, a);
      const v: V = { ...makeV(e, false, false), loc: `(${hd}.refs[${i}]!)`, dense: `(${hd}.at (by ${arith(c)}))` };
      return `refine Total.evalPure (v := .object ${v.loc}) (${pureProof(n, c)}) ?_\n${k(v, { ...c, arrays: [...c.arrays, v] })}`;
    }
    if (ts.isObjectLiteralExpression(n)) {
      const loc = `${c.state}.objs.size`, state = fresh('σ'), frame = fresh('hF'), kept = fresh('hk'), ho = fresh('ho');
      const props = n.properties as ts.NodeArray<ts.PropertyAssignment>;
      const fields = shapes.get(e.type.slice(7))!;
      const object = (values: string[]) => `recordObject ${c.state}.intrinsics.objectPrototype [${values.join(', ')}]`;
      const c1 = move(c, state, frame, kept);
      const build = (i: number, cur: PC, objProof: string, values: string[], keep: string): string => {
        if (i === props.length) {
          const hd = fresh('hd');
          const v: V = { ...makeV(e, false, true), loc, dense: hd, fresh: `${c.frame}.ext.objs_size` };
          const next: PC = { ...cur, arrays: [...cur.arrays, v] };
          return `refine recordParts_nil ?_\nhave ${hd} : ${denseType(e.type)} ${cur.state} ${loc} ${e.code} := by\n  simpa [RecordValues, ${codec(e.type)}, recordObject] using ${objProof}\n${k(v, next)}`;
        }
        const prop = props[i], key = prop.name.getText(), ty = fields.find(([name]) => name === key)![1];
        return `refine recordParts_cons (by decide) (by simp) (by simp) ?_\n${evaluate(prop.initializer, ty, cur, (v, cur1) => {
          const nextState = fresh('σ'), nextFrame = fresh('hF'), nextKeep = fresh('hk'), nextObj = fresh('ho');
          const nextValues = [...values, `(.string (ofString ${str(key)}), .data (${value(v, '')}))`];
          const next = move(c, nextState, nextFrame, nextKeep);
          const valid = `by intro kp h; simp only [recordObject, List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with ${nextValues.map(() => 'rfl').join(' | ')} <;> trivial`;
          return `refine ⟨${object(values)}, ${objProof}, rfl, rfl, rfl, (by simp [recordObject] <;> decide +kernel), ?_⟩\nlet ${nextState} : State := { ${cur1.state} with objs := ${cur1.state}.objs.set! (${loc}) (${object(nextValues)}) }\nhave ${nextFrame} : Frame _ _ ${cur1.env} ${nextState} := ${cur1.frame}.setObj ${c.frame}.ext.objs_size (ObjWF.recordObject (by rw [${keep}.intrinsics]; exact ${c.frame}.world.objectPrototype_lt) (${valid}))\nhave ${nextKeep} : Kept ${c.state} ${nextState} := ${keep}.setObj (Nat.le_refl _) _\nhave ${nextObj} : ${nextState}.obj? (${loc}) = some (${object(nextValues)}) := by\n  simp [${nextState}, lt_of_obj? ${objProof}]\nchange Total (fun k => recordParts k ${cur1.env} (${loc}) _) _ ${nextState}\n${build(i + 1, next, nextObj, nextValues, nextKeep)}`;
        })}`;
      };
      return `have ${fresh('halloc')} := ${c.frame}.ext.objs_size\n${c.arrays.map(old => `have ${fresh('hne')} : ${old.loc} ≠ ${loc} := by have := lt_of_obj? ${old.dense}${isRecordArray(old.type) ? ".dense" : ""}; ts_omega ${str(position(n))}`).join('\n')}\nrefine evalExpr_record (parts := [${props.map(p => `(${jsString(p.name.getText())}, ${deep(p.initializer)})`).join(', ')}]) ?_\nlet ${state} : State := { ${c.state} with objs := ${c.state}.objs.push (${object([])}) }\nhave ${frame} : Frame _ _ ${c.env} ${state} := ${c.frame}.alloc (ObjWF.recordObject ${c.frame}.world.objectPrototype_lt (by simp [recordObject]))\nhave ${kept} : Kept ${c.state} ${state} := (Extends.pushObj _).kept\nhave ${ho} : ${state}.obj? (${loc}) = some (${object([])}) := by simp [${state}]\nchange Total (fun k => recordParts k ${c.env} (${loc}) _) _ ${state}\n${build(0, c1, ho, [], kept)}`;
    }
    if (ts.isTemplateExpression(n) || ts.isNoSubstitutionTemplateLiteral(n)) {
      const spans = ts.isTemplateExpression(n) ? n.templateSpans : [];
      const parts = (i: number, c1: PC): string => {
        if (i === spans.length) return `refine templateParts_nil ?_\n${k(makeV(e, false, false), c1)}`;
        const span = spans[i];
        return `refine templateParts_cons ?_\n${evaluate(span.expression, undefined, c1, (v, c2) => `refine ⟨${asText(v, span.expression)}, (by intro k; simp [toJSString, primitiveToString]), ?_⟩\n${parts(i + 1, c2)}`)}`;
      };
      return `refine evalExpr_template ?_\nsimp only [List.headD_cons, List.tail_cons, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right]\n${parts(0, c)}`;
    }
    if (isPure(n)) {
      const v = ts.isIdentifier(n) ? c.vars.get(n.text)! : makeV(e, false, false);
      return `refine Total.evalPure (v := ${value(v, v.loc)}) (${pureProof(n, c)}) ?_\n${k(v, c)}`;
    }
    if (assignment(n)) {
      const [name, result] = assigned(n, c.vars, c.f), old = c.vars.get(name)!;
      const state = fresh('σ'), frame = fresh('hF'), kept = fresh('hk');
      const c1 = move(c, state, frame, kept), v = makeV(result, false, false);
      c1.vars.set(name, { ...old, ...result });
      const compound = n.operatorToken.kind !== ts.SyntaxKind.EqualsToken;
      const rhs = expr(n.right, c.vars, old.type, c.f);
      const numberFact = old.type === 'nat' && compound ? `Number.${n.operatorToken.kind === ts.SyntaxKind.PlusEqualsToken ? 'add' : 'sub'}_ofNat (a := ${old.code}) (b := ${rhs.code}) (by ${arith(c)})${n.operatorToken.kind === ts.SyntaxKind.MinusEqualsToken ? ` (by ${arith(c)})` : ''}` : '';
      return `refine ${c.frame}.${compound ? 'compound' : 'assign'} (v := ${value(rhs, '')}) ${compound ? `(result := ${value(v, '')}) ` : ''}rfl (${pureProof(n.right, c)}) ${compound ? `(by simp [binaryP${numberFact ? ', ' + numberFact : ''}]) ` : ''}trivial ?_\nintro ${state} ${frame} ${kept}\n${k(v, c1)}`;
    }
    if (ts.isBinaryExpression(n)) {
      return `refine evalExpr_binary (by decide) ?_\n${evaluate(n.left, want, c, (a, c1) => evaluate(n.right, a.type, c1, (b, c2) => {
        const v = makeV(binary(n, a, b), false, false);
        return `refine ⟨${value(v, '')}, by simp [binaryP, isStrictlyEqual, generated_beq], ?_⟩\n${k(v, c2)}`;
      }))}`;
    }
    if (ts.isConditionalExpression(n)) {
      const test = expr(n.condition, c.vars, 'boolean', c.f), h = fresh('h');
      return `refine evalExpr_cond ?_\n${evaluate(n.condition, 'boolean', c, (_, c1) => `by_cases ${h} : ${cond(test)}\n· simp only [toBoolean, ${test.prop ? `decide_eq_true ${h}` : h}, ↓reduceIte]\n${indent(evaluate(n.whenTrue, want, { ...c1, hyps: [...c1.hyps, h] }, k))}\n· simp only [toBoolean, ${test.prop ? `decide_eq_false ${h}` : `Bool.eq_false_iff.mpr ${h}`}, Bool.false_eq_true, ↓reduceIte]\n${indent(evaluate(n.whenFalse, want, { ...c1, hyps: [...c1.hyps, h] }, k))}`)}`;
    }
    if (ts.isArrayLiteralExpression(n)) {
      return `refine ${c.frame}.array ?_\n${elements([...n.elements], element(e.type), c, [], (parts, c1) => {
        const a = parts.length ? par(parts.map(v => isArray(v.type) ? v.code : `#[${coerce(v, element(e.type), n).code}]`).join(' ++ ')) : `(#[] : ${typ(e.type)})`;
        if (isRecordArray(e.type)) {
          if (n.elements.some(ts.isSpreadElement)) return fail(n, 'record array literals require explicit elements');
          const state = fresh('σ'), frame = fresh('hF'), kept = fresh('hk'), hd = fresh('hd'), hdr = fresh('hdr');
          const refs = `#[${parts.map(v => v.loc).join(', ')}]`;
          const v: V = { ...makeV(pure(a, e.type), false, true), loc: `${c1.state}.objs.size`, dense: hdr, fresh: `${c1.frame}.ext.objs_size` };
          const c2 = move(c1, state, frame, kept); c2.arrays.push(v);
          return `refine evalElems_nil ⟨${refs}.toList.map Value.object, by simp, ${c1.frame}, (by\n  intro w hw\n  simp only [List.toList_toArray, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at hw\n  ${parts.length ? `rcases hw with ${parts.map(() => 'rfl').join(' | ')}` : 'all_goals cases hw'}\n${parts.map(v => `  · exact lt_of_obj? ${heapProof(c1, v)}`).join('\n')}), (by simp), ?_⟩\nintro ${state} ${frame} ${kept} ${hd}\nhave ${hdr} : ${denseType(e.type)} ${state} ${v.loc} ${a} := by\n  refine ⟨${refs}, ${hd}, rfl, ?_⟩\n  intro i hi\n${parts.length ? `  have cases : ${parts.map((_, i) => `i = ${i}`).join(' ∨ ')} := by simp at hi; omega\n  rcases cases with ${parts.map(() => 'rfl').join(' | ')}` : '  simp at hi'}\n${parts.map(v => `  · exact ${dense(c1, v)}.kept ${kept}`).join('\n')}\n${k(v, c2)}`;
        }
        const state = fresh('σ'), frame = fresh('hF'), kept = fresh('hk'), hd = fresh('hd');
        const v: V = { ...makeV(pure(a, e.type), false, true), loc: `${c1.state}.objs.size`, dense: `(${denseCtor(e.type)}.of_dense ${e.type === 'array' ? '' : `(encode := ${encode(e.type)}) `}${hd} rfl)`, fresh: `${c1.frame}.ext.objs_size` };
        const c2 = move(c1, state, frame, kept); c2.arrays.push(v);
        return `${c1.arrays.map(old => `have ${fresh('hne')} : ${old.loc} ≠ ${v.loc} := by have := lt_of_obj? ${old.dense}${isRecordArray(old.type) ? ".dense" : ""}; ts_omega ${str(position(n))}`).join('\n')}\nrefine evalElems_nil ⟨${a}.toList.map ${encode(e.type)}, by simp, ${c1.frame}, (by intro w hw; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw; trivial), by ${arith(c1)}, ?_⟩\nintro ${state} ${frame} ${kept} ${hd}\n${k(v, c2)}`;
      })}`;
    }
    if (ts.isCallExpression(n)) {
      const callee = n.expression;
      if (ts.isPropertyAccessExpression(callee)) {
        if (callee.name.text === 'floor') {
          const a = n.arguments[0] as ts.BinaryExpression;
          const numerator = expr(a.left, c.vars, 'nat', c.f).code;
          const hm = fresh('hm');
          const v = makeV(e, false, false);
          return `obtain ⟨m, mf, mo, hm, hmf, hmo, hmk⟩ := henv.math\nhave ${hm} : lookupVar ${c.state} ${c.env} "Math" = some (.object m) :=\n  (${c.frame}.lookupVar_outer rfl).trans (by simpa [hcenv] using hm)\nrefine evalExpr_call_floor (x := Number.div (.ofNat ${numerator}) (.ofNat 2))\n  (by simp [evalPure, ${hm}]) (getPropP_kept ${c.frame}.ext.kept hmf)\n  ((${c.frame}.ext.obj mf (lt_of_obj? hmo)).trans hmo) hmk\n  (${pureProof(a, c)}) ?_\nsimp only [Number.floor_div_ofNat_two ${numerator} (by ${arith(c)})]\n${k(v, c)}`;
        }
        const receiver = expr(callee.expression, c.vars, undefined, c.f);
        if (receiver.type === 'string') {
          const name = callee.name.text;
          const argTypes: Ty[] = n.arguments.map(() => name === 'slice' ? 'number' : 'string');
          const av = n.arguments.map((a, i) => coerce(expr(a, c.vars, argTypes[i], c.f), argTypes[i], a));
          const argsProof = `by simp [evalPureArgs, ${n.arguments.map((a, i) => `show evalPure ${c.state} ${c.env} ${deep(a)} = some (${value(av[i], '')}) from ${pureProof(a, c)}`).join(', ')}]`;
          const hb = name === 'slice' ? 'findBuiltin_string_slice' : 'findBuiltin_string_search (by simp)';
          const run = name === 'slice' ? `run_string_slice${av.length === 1 ? '_default' : ''} (s := ${c.state}) ${receiver.code} ${av[0].code} ${av[1]?.code ?? `(by ${arith(c)})`}` : `run_string_search (s := ${c.state}) ${receiver.code} ${av[0].code} (name := ${str(name)}) (by simp)`;
          return `refine evalExpr_string_builtin (text := ${receiver.code}) (name := ${str(name)}) (v := ${value(e, '')}) (vs := [${av.map(a => value(a, '')).join(', ')}]) ${c.frame}.world (by decide) rfl (${hb}) (${pureProof(callee.expression, c)}) (${argsProof}) ?_ ?_\n· intro k; exact (${run} (call := callFunction k)).trans (by simp [JS.Builtins.String.searchResult] <;> rfl)\n${k(makeV(e, false, false), c)}`;
        }
        if (callee.name.text === 'slice') {
          if (!ts.isIdentifier(callee.expression)) return fail(callee, 'slice requires a named dense array');
          const a = c.vars.get(callee.expression.text)!;
          const start = expr(n.arguments[0], c.vars, 'nat', c.f).code;
          const stop = n.arguments[1] ? expr(n.arguments[1], c.vars, 'nat', c.f).code : `${a.code}.size`;
          const args = n.arguments.map(a => expr(a, c.vars, 'nat', c.f));
          const state = fresh('σ'), frame = fresh('hF'), kept = fresh('hk'), hd = fresh('hd'), hdN = fresh('hdN');
          const c1 = move(c, state, frame, kept);
          const v: V = { ...makeV(e, false, true), loc: `${c.state}.objs.size`, dense: hdN, fresh: `${c.frame}.ext.objs_size` }; c1.arrays.push(v);
          return `refine ${c.frame}.slice (vs := [${args.map(a => value(a, '')).join(', ')}]) (a := ${start}) (stop := ${stop}) (${pureProof(callee.expression, c)}) ${dense(c, a)}.dense\n  (by simp [evalPureArgs, ${args.map((_, i) => `show evalPure ${c.state} ${c.env} ${deep(n.arguments[i])} = some (${value(args[i], "")}) from ${pureProof(n.arguments[i], c)}`).join(', ')}])\n  (by simp [arg, number_zero]) (by ${arith(c)})\n  (${n.arguments[1] ? `Or.inr ⟨${stop}, rfl, by ${arith(c)}, by simp; ts_omega ${str(position(n))}⟩` : 'Or.inl ⟨rfl, by simp⟩'}) ?_\nintro ${state} ${frame} ${kept} ${hd}\nhave ${hdN} : ${denseType(e.type)} ${state} ${v.loc} ${v.code} := ${denseCtor(e.type)}.of_dense ${hd} (by simp only [List.length_map, Array.length_toList]; exact values_slice ${encode(e.type)} ${a.code} ${start} ${stop})\n${k(v, c1)}`;
        }

      }
      if (!ts.isIdentifier(callee)) return fail(callee, 'unsupported verification call');
      const g = fns.get(callee.text)!;
      const hl = fresh('hl');
      return `have ${hl} : lookupVar ${c.state} _ ${str(g.name)} = some (.object ${q(g.name + 'L')}) :=\n  (${c.frame}.lookupVar_outer rfl).trans (by simpa [hcenv] using henv.${q(g.name)})\nrefine evalExpr_call_ident ${hl} (evalArgs_total ?_)\n${args([...n.arguments], g.params.map(p => p[1]), c, [], (av, c1) => {
        const arrays = av.filter(v => isHeap(v.type));
        const argv = arrays.map(a => a.code).join(' ');
        const link = g === c.f && !mutual(g) ? `ih (${measure(g, new Map(g.params.map(([name], i) => [name, av[i]])))}) (by ${arith(c1)})` : q(g.name + '_link') + ' _';
        const invocation = `${link} ${argv} rfl (s := ${c1.state}) (menv := menv) ${av.filter(v => !isHeap(v.type)).map((v, i) => {
          const name = g.params.filter(p => !isHeap(p[1]))[i][0]; return `(${q(name)} := ${coerce(v, g.params.find(p => p[0] === name)![1], n).code})`;
        }).join(' ')} ${c1.frame}.world (henv.extends ${c1.frame}.ext) ${av.filter(v => v.type === 'string').map(() => `(by ${arith(c1)})`).join(' ')} ${arrays.map(a => dense(c1, a)).join(' ')}${capacity(g) ? ` (by ${arith(c1)})` : ''}`;
        const state = fresh('σ'), frame = fresh('hF'), kept = fresh('hk'), hd = fresh('hd'), hf = fresh('hf'), loc = fresh('out');
        const c2 = move(c1, state, frame, kept);
        const v: V = { ...makeV(e, false, false), loc, dense: hd, fresh: `Nat.le_trans ${c1.frame}.ext.objs_size ${hf}` }; if (isHeap(e.type)) c2.arrays.push(v);
        return `refine evalElems_nil ⟨(henv.${q(g.name + 'Closure')}.kept ${c1.frame}.ext.kept).callable, ?_⟩\nhave hcall := ${invocation}\nrefine hcall.${isHeap(e.type) ? returnsMethod(e.type) + '_frame' : 'returnsScalar_frame'} ${c1.frame} ${isHeap(e.type) ? '' : '(by intro; trivial)'} ?_\nintro ${isHeap(e.type) ? `${loc} ` : ''}${state} ${frame} ${kept} ${hd}${isHeap(e.type) ? ` ${hf}` : ''}\n${k(v, c2)}`;
      })}`;
    }
    return fail(n, 'no total-correctness expression rule');
  }
  function elements(es: ts.Expression[], elem: Ty, c: PC, parts: V[], k: (parts: V[], c: PC) => string): string {
    const [e, ...rest] = es;
    if (!e) return k(parts, c);
    if (ts.isSpreadElement(e)) {
      return `refine ${c.frame}.spread ?_\n${evaluate(e.expression, undefined, c, (v, c1) => {
        const state = fresh('σ'), frame = fresh('hF'), kept = fresh('hk');
        const c2 = move(c1, state, frame, kept);
        return `refine ⟨${v.loc}, _, rfl, ${c1.frame}, ${dense(c1, v)}.dense, ?_⟩\nintro ${state} ${frame} ${kept}\n${elements(rest, elem, c2, [...parts, v], k)}`;
      })}`;
    }
    return `refine evalElems_expr ?_\n${evaluate(e, elem, c, (v, c1) => elements(rest, elem, c1, [...parts, v], k))}`;
  }
  function args(es: ts.Expression[], types: Ty[], c: PC, parts: V[], k: (parts: V[], c: PC) => string): string {
    if (!es.length) return k(parts, c);
    return `refine evalElems_expr ?_\n${evaluate(es[0], types[0], c, (v, c1) => args(es.slice(1), types.slice(1), c1, [...parts, v], k))}`;
  }
  function capacity(f: Fn): string {
    if (f.effect) return `${q(f.effect)}.size + 1 ≤ 2^32 - 1`;
    const arrays = f.params.filter(p => isArray(p[1]));
    return isArray(f.result) && (arrays.length > 1 || f.size > 0) ? `${arrays.map(([n]) => `${q(n)}.size`).join(' + ')} + ${f.size} ≤ 2^32 - 1` : '';
  }
  function alias(f: Fn): { condition: string; param: string } | undefined {
    const s = f.node.body!.statements[0];
    if (ts.isIfStatement(s) && ts.isReturnStatement(s.thenStatement) && s.thenStatement.expression && ts.isIdentifier(s.thenStatement.expression)) {
      const name = s.thenStatement.expression.text;
      if (f.params.some(p => p[0] === name && isHeap(p[1]))) {
        const vs = new Map(f.params.map(([n, t]) => [n, makeV(pure(q(n), t), true, false)]));
        return { condition: cond(expr(s.expression, vs, 'boolean', f)), param: name };
      }
    }
    if (f.node.body!.statements.length === 1 && ts.isReturnStatement(s) && s.expression && ts.isIdentifier(s.expression) && f.params.some(p => p[0] === s.expression!.getText() && isHeap(p[1]))) return { condition: 'True', param: s.expression.text };
    return undefined;
  }
  function freshContract(f: Fn): string {
    if (f.effect) return `(· = ${q(f.effect + 'L')})`;
    const a = alias(f);
    return a ? `(fun out => (${a.condition} → out = ${q(a.param + 'L')}) ∧ (¬ (${a.condition}) → s.objs.size ≤ out))` : '(s.objs.size ≤ ·)';
  }
  function finish(v: V, c: PC): string {
    const f = c.f, result = `(${q(f.name)} ${f.params.map(([n]) => q(n)).join(' ')})`;
    const h = fresh('hmodel');
    const eq = `have ${h} : ${result} = ${coerce(v, f.result, f.node).code} := by\n  rw [${q(f.name)}] <;> simp only ${leanSimp([...c.hyps, '↓reduceDIte', '↓reduceIte'])}\n`;
    if (isHeap(f.result)) {
      const a = alias(f);
      const freshness = f.effect ? 'rfl' : a ? `by\n${indent(`constructor\n` + `· intro h; ${v.loc === q(a.param + 'L') ? 'rfl' : `exfalso; ${arith(c)}`}\n· intro h; ${v.fresh ? `exact ${v.fresh}` : `exfalso; ${arith(c)}`}`)}` : v.fresh;
      return eq + `${f.effect ? `simpa only [arrayEffect, Ctx.call_s₀, ${h}, Array.toList_push, List.map_append, List.map_cons, List.map_nil] using ` : 'exact '}${c.frame}.${returnsMethod(f.result)} ${isArray(f.result) && !isRecordArray(f.result) ? `(ys := ${result}) (out := ${v.loc}) (fresh := ${freshContract(f)})` : `(x := ${result}) (l := ${v.loc})`} (by rw [${h}]; exact ${dense(c, v)}) (${freshness})`;
    }
    return eq + `exact ${c.frame}.returnsScalar (by simp only [${h}] <;> rfl)`;
  }
  function proof(ss: ts.Statement[], c: PC, done: (c: PC) => string): string {
    if (!ss.length) return done(c);
    return `as_aux_lemma =>\n${indent(proofCore(ss, c, done))}`;
  }
  function proofCore(ss: ts.Statement[], c: PC, done: (c: PC) => string): string {
    const [s, ...rest] = ss;
    if (!s) return done(c);
    const next = (c: PC) => proof(rest, c, done);
    if ((ts.isBreakStatement(s) || ts.isContinueStatement(s)) && c.control && !s.label) return `refine evalStmts_cons (evalStmt_labeled (evalLabeled_${ts.isBreakStatement(s) ? 'break' : 'continue'} ?_))\n${(ts.isBreakStatement(s) ? c.control.brk : c.control.cont)(c)}`;
    if (ts.isReturnStatement(s) && s.expression) return `refine evalStmts_cons (evalStmt_labeled (evalLabeled_return ?_))\n${evaluate(s.expression, c.f.result, c, finish)}`;
    if (ts.isVariableStatement(s)) {
      const d = s.declarationList.declarations[0];
      if (ts.isIdentifier(d.name)) {
        const name = d.name.text, mutable = !!(s.declarationList.flags & ts.NodeFlags.Let);
        return `refine ${c.frame}.declIdent (by decide) rfl (by simp) (by simp) ?_\n${evaluate(d.initializer!, d.type ? typeOf(d.type) : undefined, c, (v, c1) => {
          const state = fresh('σ'), frame = fresh('hF'), kept = fresh('hk');
          const c2 = move(c1, state, frame, kept); c2.vars.set(name, { ...v, mutable, local: ts.isArrayLiteralExpression(d.initializer!) || ts.isObjectLiteralExpression(d.initializer!) });
          return `refine ⟨_, ${c1.frame}, rfl, ${isHeap(v.type) ? `lt_of_obj? ${heapProof(c1, v)}` : 'trivial'}, ?_⟩\nintro ${state} ${frame} ${kept}\n${next(c2)}`;
        })}`;
      }
      if (ts.isArrayBindingPattern(d.name) && ts.isIdentifier(d.initializer!)) {
        const h = d.name.elements[0] as ts.BindingElement, t = d.name.elements[1] as ts.BindingElement;
        const a = c.vars.get(d.initializer.text)!;
        const loc = fresh('tailL'), state = fresh('σ'), frame = fresh('hF'), kept = fresh('hk'), hf = fresh('hf'), hd = fresh('hd'), hdt = fresh('hdt');
        const c1 = move(c, state, frame, kept);
        const hv = makeV(pure(`(${a.code}[0]'(by ${arith(c)}))`, 'number'), false, false);
        const tv: V = { ...makeV(pure(`(${a.code}.extract 1 ${a.code}.size)`, 'array'), false, true), loc, dense: hdt, fresh: `Nat.le_trans ${c.frame}.ext.objs_size ${hf}` };
        c1.vars.set(h.name.getText(), hv); c1.vars.set(t.name.getText(), tv); c1.arrays.push(tv);
        return `refine ${c.frame}.declHeadRest (v₀ := .number ${hv.code}) (by decide) rfl rfl (by simp) (by simp)\n  (${pureProof(d.initializer, c)}) ${dense(c, a)}.dense (by simp [show 0 < ${a.code}.size by ${arith(c)}]) ?_\nintro ${loc} ${state} ${frame} ${kept} ${hf} ${hd}\nhave ${hdt} := DenseNumbers.of_drop ${hd}\n${next(c1)}`;
      }
      return fail(d, 'no verification declaration rule');
    }
    if (ts.isIfStatement(s)) {
      const e = expr(s.expression, c.vars, 'boolean', c.f), h = fresh('h');
      const branch = (b: ts.Statement | undefined, c: PC) => b ? statementProof(b, c, next) : next(c);
      return `refine evalStmts_cons (evalStmt_labeled (evalLabeled_if ?_))\n${evaluate(s.expression, 'boolean', c, (_, c1) => `by_cases ${h} : ${cond(e)}\n· simp only [toBoolean, ${e.prop ? `decide_eq_true ${h}` : h}, ↓reduceIte]\n${indent(branch(s.thenStatement, { ...c1, hyps: [...c1.hyps, h] }))}\n· simp only [toBoolean, ${e.prop ? `decide_eq_false ${h}` : `Bool.eq_false_iff.mpr ${h}`}, Bool.false_eq_true, ↓reduceIte]\n${indent(branch(s.elseStatement, { ...c1, hyps: [...c1.hyps, h] }))}`)}`;
    }
    if (ts.isExpressionStatement(s) && assignment(s.expression) && ts.isPropertyAccessExpression(s.expression.left)) {
      const update = s.expression, left = update.left as ts.PropertyAccessExpression;
      const [name, e] = change(s, c.vars, c.f), old = c.vars.get(name)!;
      const ty = shapes.get(old.type.slice(7))!.find(([key]) => key === left.name.text)![1];
      const rhs = coerce(expr(update.right, c.vars, ty, c.f), ty, update.right);
      const state = fresh('σ'), frame = fresh('hF'), hd = fresh('hd'), ho = fresh('hother');
      const c1: PC = { ...c, state, frame, vars: new Map(c.vars), arrays: c.arrays.map(a => a.loc === old.loc ? { ...old, ...e, dense: hd } : { ...a, dense: `(${denseCtor(a.type)}.of_obj_eq (${ho} ${a.loc} (by ts_omega ${str(position(s))})) rfl ${a.dense})` }) };
      for (const [n, v] of c1.vars) if (isHeap(v.type)) c1.vars.set(n, { ...v, ...c1.arrays.find(a => a.loc === v.loc)! });
      const obj = `recordObject ${c.state}.intrinsics.objectPrototype (${codec(old.type)} ${e.code})`;
      const fields = shapes.get(old.type.slice(7))!;
      return `refine evalStmts_cons (evalStmt_labeled (evalLabeled_expr (evalExpr_assign_record (v := ${value(rhs, '')}) (y := ${e.code}) (${pureProof(left.expression, c)}) (${pureProof(update.right, c)}) ${dense(c, old)} (by rfl) (by rfl) ?_)))\nlet ${state} : State := { ${c.state} with objs := ${c.state}.objs.set! (${old.loc}) (${obj}) }\nhave ${frame} : Frame _ _ ${c.env} ${state} := ${c.frame}.setObj ${old.fresh} (ObjWF.recordObject (${c.frame}.world.proto_lt ${dense(c, old)} rfl) (by\n  intro kp h; simp only [${codec(old.type)}, List.mem_cons, List.mem_nil_iff, or_false] at h\n  rcases h with ${fields.map(() => 'rfl').join(' | ')} <;> trivial))\nhave ${hd} : ${denseType(old.type)} ${state} ${old.loc} ${e.code} := by\n  simp [RecordValues, ${state}, lt_of_obj? ${dense(c, old)}]\nhave ${ho} : ∀ l', l' ≠ ${old.loc} → ${state}.obj? l' = ${c.state}.obj? l' := by\n  intro l' h; simp [${state}, Ne.symm h]\nchange Total (evalStmts · ${c.env} _) _ ${state}\n${next(c1)}`;
    }
    if (ts.isExpressionStatement(s) && assignment(s.expression)) return `refine evalStmts_cons (evalStmt_labeled (evalLabeled_expr ?_))\n${evaluate(s.expression, undefined, c, (_, c1) => next(c1))}`;
    if (ts.isExpressionStatement(s)) {
      const [name, e] = change(s, c.vars, c.f), old = c.vars.get(name)!;
      const state = fresh('σ'), frame = fresh('hF'), kept = fresh('hk');
      const c1 = move(c, state, frame, kept); c1.vars.set(name, { ...old, ...e });
      const update = s.expression;
      if (ts.isPostfixUnaryExpression(update) || ts.isPrefixUnaryExpression(update)) {
        const increment = update.operator === ts.SyntaxKind.PlusPlusToken;
        return `refine evalStmts_cons (evalStmt_labeled (evalLabeled_expr (${c.frame}.update rfl ?_)))\nintro ${state} ${frame} ${kept}\nsimp only [Number.${increment ? 'add' : 'sub'}_ofNat (a := ${old.code}) (b := 1) (by ${arith(c)})${increment ? '' : ` (by ${arith(c)})`}] at ${frame}\n${next(c1)}`;
      }
      if (ts.isCallExpression(update)) {
        const arg = update.arguments[0], v = coerce(expr(arg, c.vars, element(old.type), c.f), element(old.type), arg);
        if (c.f.effect === name) {
          const hd = fresh('hd'), hdN = fresh('hdN'), ho = fresh('hother');
          const nextCtx: PC = { ...c, state, frame, vars: new Map(c.vars), arrays: c.arrays.map(a => a.loc === old.loc ? { ...old, ...e, dense: hdN } : { ...a, dense: `(${denseCtor(a.type)}.of_obj_eq (${ho} ${a.loc} (by have := lt_of_obj? ${a.dense}; have := lt_of_obj? ${dense(c, old)}; ts_omega ${str(position(s))})) rfl ${a.dense})` }) };
          nextCtx.vars.set(name, { ...old, ...e, dense: hdN });
          return `refine evalStmts_cons (${c.frame}.pushEffect (v := ${value(v, '')}) hr hxrealm hborrow ${q('h' + name)}.dense (${pureProof((update.expression as ts.PropertyAccessExpression).expression, c)}) ${dense(c, old)}.dense (${pureProof(arg, c)}) trivial (by ${arith(c)}) ?_)\nintro ${state} ${frame} ${hd} ${ho}\nhave ${hdN} : DenseNumbers ${state} ${old.loc} ${e.code} := DenseNumbers.of_dense ${hd} (by simp)\n${next(nextCtx)}`;
        }
        const hd = fresh('hd'), hdN = fresh('hdN'), ho = fresh('hother');
        c1.arrays = c.arrays.map(a => a.loc === old.loc ? { ...a, ...e, dense: hdN } : { ...a, dense: `(${denseCtor(a.type)}.of_obj_eq (${ho} ${a.loc} (by have := lt_of_obj? ${dense(c, a)}; have := ${old.fresh}; ts_omega ${str(position(s))})) (${frame}.ext.intrinsics.trans ${c.frame}.ext.intrinsics.symm) ${a.dense})` });
        c1.vars.set(name, { ...old, ...e, dense: hdN });
        for (const [n, v] of c1.vars) if (isArray(v.type)) c1.vars.set(n, c1.arrays.find(a => a.loc === v.loc)!);
        return `refine evalStmts_cons (${c.frame}.push (v := ${value(v, '')}) (by simp [evalPure, ${c.frame}.var (x := ${str(name)}) rfl]) ${dense(c, old)}.dense (${old.fresh}) (${pureProof(arg, c)}) trivial (by ${arith(c)}) ?_)\nintro ${state} ${frame} ${hd} ${ho}\nhave ${hdN} : ${denseType(old.type)} ${state} ${old.loc} ${e.code} := ${denseCtor(old.type)}.of_dense ${hd} (by simp)\n${next(c1)}`;
      }
    }
    if (ts.isForOfStatement(s)) return eachProof(c.f.each.find(l => l.node === s)!, c, next);
    if (ts.isWhileStatement(s) || ts.isForStatement(s)) return loopProof(c.f.loops.find(l => l.node === s)!, c, next);
    return fail(s, 'no verification statement rule');
  }
  function evaluateUpdate(update: ts.Expression, c: PC, done: (c: PC) => string): string {
    if (assignment(update)) return evaluate(update, undefined, c, (_, c1) => done(c1));
    if ((!ts.isPostfixUnaryExpression(update) && !ts.isPrefixUnaryExpression(update)) || !ts.isIdentifier(update.operand)) return fail(update, 'for update requires a scalar assignment or counter update');
    const [name, e] = change(ts.factory.createExpressionStatement(update), c.vars, c.f), old = c.vars.get(name)!;
    const state = fresh('σ'), frame = fresh('hF'), kept = fresh('hk');
    const c1 = move(c, state, frame, kept); c1.vars.set(name, { ...old, ...e });
    const increment = update.operator === ts.SyntaxKind.PlusPlusToken;
    return `refine ${c.frame}.update (x := ${str(name)}) (n := .ofNat ${old.code}) (increment := ${increment}) (pre := ${ts.isPrefixUnaryExpression(update)}) rfl ?_\nintro ${state} ${frame} ${kept}\nsimp only [Number.${increment ? 'add' : 'sub'}_ofNat (a := ${old.code}) (b := 1) (by ${arith(c)})${increment ? '' : ` (by ${arith(c)})`}] at ${frame}\n${done(c1)}`;
  }
  function statementProof(s: ts.Statement, c: PC, done: (c: PC) => string): string {
    if (ts.isBlock(s)) {
      if (s.statements.some(ts.isVariableStatement)) return fail(s, 'block-local declarations need a block frame rule');
      const state = fresh('σ'), frame = fresh('hF'), kept = fresh('hk');
      return `refine ${c.frame}.blockStmt rfl rfl ?_\nintro ${state} ${frame} ${kept}\n${proof([...s.statements], { ...move(c, state, frame, kept), env: `${c.state}.envs.size` }, c => `refine evalStmts_nil ?_\n${done(c)}`)}`;
    }
    const code = proofCore([s], c, done);
    return code.replace(/^refine evalStmts_cons /, 'refine ');
  }
  function lexical(f: Fn): [string, boolean][] {
    return [...f.node.body!.statements].flatMap(s => {
      if (!ts.isVariableStatement(s)) return [];
      const mutable = !!(s.declarationList.flags & ts.NodeFlags.Let);
      const d = s.declarationList.declarations[0];
      return (ts.isIdentifier(d.name) ? [d.name.text] : (d.name as ts.ArrayBindingPattern).elements.map(e => (e as ts.BindingElement).name.getText())).map(n => [n, mutable] as [string, boolean]);
    });
  }
  const invariants: string[] = [];
  function bindings(c: PC, argsL: string): string {
    const b = (n: string, m: boolean) => `(${str(n)}, ⟨${c.vars.has(n) ? `some (${value(c.vars.get(n)!, c.vars.get(n)!.loc)})` : 'none'}, ${m}⟩)`;
    return `[("arguments", ⟨some (.object ${argsL}), false⟩), ${[...c.f.params.map(([n]) => b(n, true)), ...lexical(c.f).map(([n, m]) => b(n, m))].join(', ')}]`;
  }
  function loopProof(l: Loop, c: PC, next: (c: PC) => string): string {
    const changedArrays = l.changed.filter(n => isArray(c.vars.get(n)!.type));
    const allArrays = [...c.vars.keys()].filter(n => isArray(c.vars.get(n)!.type));
    const invName = q(l.name + 'Inv'), state = fresh('τ'), frame = fresh('hF');
    const invVars = new Map(c.vars);
    for (const n of l.changed) invVars.set(n, { ...c.vars.get(n)!, code: q(n + '_loop') });
    for (const n of allArrays) invVars.set(n, { ...invVars.get(n)!, dense: q('hd_' + n), fresh: changedArrays.includes(n) ? q('hf_' + n) : '' });
    const cv: PC = { ...c, vars: invVars, state, frame, env: 's.envs.size', hyps: [], arrays: allArrays.map(n => invVars.get(n)!) };
    const start = loopMeasure(l, c.vars, c.f);
    const call = (vs: Vars) => `(${q(l.name)} ${l.params.map(n => vs.get(n)!.code).join(' ')})`;
    const entryVars = new Map([...c.vars].map(([name, v]) => [name, { ...v, code: q(name + '_entry'), loc: q(name + '_loc') }]));
    const currentVars = new Map(entryVars);
    for (const name of l.changed) currentVars.set(name, { ...entryVars.get(name)!, code: q(name + '_loop') });
    const invMeasure = loopMeasure(l, currentVars, c.f);
    const invBounds = l.counters.map(([i, a]) => `${currentVars.get(i)!.code} ≤ ${currentVars.get(a)!.code}.size`);
    const invCount = l.counters.map(([i]) => currentVars.get(i)!.code).join(' + ');
    const bounded = l.changed.filter(n => isArray(c.vars.get(n)!.type) || (c.vars.get(n)!.type === 'nat' && !l.counters.some(([i]) => i === n)));
    const bound = (n: string, vs: Vars) => vs.get(n)!.code + (isArray(vs.get(n)!.type) ? '.size' : '');
    const pairs = changedArrays.flatMap((n, i) => allArrays.filter(m => m !== n && (!changedArrays.includes(m) || changedArrays.indexOf(m) > i)).map(m => [n, m]));
    const terms = [`n = ${invMeasure}`, ...invBounds, ...bounded.map(n => `${bound(n, currentVars)} ≤ ${invCount}`), `${call(currentVars)} = ${call(entryVars)}`, `Frame ctx ${bindings({ ...c, vars: currentVars }, 'argsL')} ctx.fenv ${state}`,
      ...allArrays.map(n => `${denseType(currentVars.get(n)!.type)} ${state} ${currentVars.get(n)!.loc} ${currentVars.get(n)!.code}`),
      ...changedArrays.map(n => `ctx.s₀.objs.size ≤ ${currentVars.get(n)!.loc}`),
      ...pairs.map(([n, m]) => `${currentVars.get(n)!.loc} ≠ ${currentVars.get(m)!.loc}`)];
    const invLocs = allArrays.map(n => entryVars.get(n)!.loc);
    const invParams = [...entryVars.values()].map(v => `(${v.code} : ${typ(v.type)})`).join(' ');
    const I = `${invName} (Ctx.call s cl ${q(c.f.name + 'L')} .undefined) s.objs.size ${allArrays.map(n => c.vars.get(n)!.loc).join(' ')} ${[...c.vars.values()].map(v => v.code).join(' ')}`;
    const witnesses = l.changed.map(n => `(${cv.vars.get(n)!.code} : ${typ(cv.vars.get(n)!.type)})`).join(' ');
    const initWitness = l.changed.map(n => c.vars.get(n)!.code).join(', ');
    const destruct = [...l.changed.map(n => cv.vars.get(n)!.code), 'hnloop', ...l.counters.map((_, i) => 'hbound' + i), ...bounded.map(n => q('hsize_' + n)), 'hloop', frame, ...allArrays.map(n => q('hd_' + n)), ...changedArrays.map(n => q('hf_' + n)), ...pairs.map((_, i) => 'hne' + i)];
    const test = expr(ts.isWhileStatement(l.node) ? l.node.expression : l.node.condition!, cv.vars, 'boolean', c.f), hc = fresh('hcondition');
    const continuation = (c1: PC): string => {
      const nextM = loopMeasure(l, c1.vars, c.f);
      const witnesses = l.changed.map(n => c1.vars.get(n)!.code);
      return `have hstep : ${call(cv.vars)} = ${call(c1.vars)} := by\n  rw [${q(l.name)}]\n  simp only ${leanSimp([...c1.hyps, 'and_self', 'true_and', 'and_true', 'Bool.false_eq_true', '↓reduceDIte', '↓reduceIte'])}\n` +
        `have hframe : Frame (Ctx.call s cl ${q(c.f.name + 'L')} .undefined) ${bindings(c1, 's.objs.size')} s.envs.size ${c1.state} := by\n  as_aux_lemma =>\n  exact ${c1.frame}.top.congr (by simp [updateVars])\nchange ∃ m < n, (${I}) m ${c1.state}\nas_aux_lemma =>\nrefine ⟨${nextM}, by ${arith(c1)}, ${witnesses.join(', ')}, rfl, ${[...l.counters.map(() => `by ${arith(c1)}`), ...bounded.map(() => `by ${arith(c1)}`), 'hstep.symm.trans hloop', 'hframe', ...allArrays.map(n => dense(c1, c1.vars.get(n)!)), ...changedArrays.map(n => q('hf_' + n)), ...pairs.map((_, i) => 'hne' + i)].join(', ')}⟩`;
    };
    const iterate = (c1: PC) => ts.isWhileStatement(l.node) ? continuation(c1) : evaluateUpdate(l.node.incrementor!, { ...c1, frame: `${c1.frame}.top`, env: 's.envs.size' }, continuation);
    const breakExit = (c1: PC) => {
      const hdone = fresh('hbreak');
      return `have ${hdone} : ${call(c.vars)} = ${tuple(l.changed.map(n => c1.vars.get(n)!.code))} := by\n  rw [← hloop, ${q(l.name)}]\n  simp only ${leanSimp([...c1.hyps, '↓reduceDIte', '↓reduceIte'])}\n${next({ ...c1, frame: `${c1.frame}.top`, env: c.env, hyps: [...c.hyps, hdone] })}`;
    };
    const hdone = fresh('hdone');
    const exit = `have ${hdone} : ${call(c.vars)} = ${tuple(l.changed.map(n => cv.vars.get(n)!.code))} := by\n  rw [← hloop, ${q(l.name)}]\n  simp only [${hc}, ↓reduceDIte, ↓reduceIte]\n${next({ ...cv, hyps: [...c.hyps, hc, hdone] })}`;
    invariants.push(at(l.node, `def ${invName} (ctx : Ctx) (argsL ${invLocs.join(' ')} : Loc) ${invParams} (n : Nat) (${state} : State) : Prop :=\n  ∃ ${witnesses}, ${terms.join(' ∧ ')}`));
    const initFacts = [...l.counters.map(() => 'by simp'), ...bounded.map(() => 'by simp'), 'rfl', '?_', ...allArrays.map(n => dense(c, c.vars.get(n)!)), ...changedArrays.map(n => c.vars.get(n)!.fresh), ...pairs.map(() => `by ts_omega ${str(position(l.node))}`)];
    return `have hinit : (${I}) (${start}) ${c.state} := by\n  refine ⟨${initWitness}, rfl, ${initFacts.join(', ')}⟩\n  simpa [bodyVars, paramBindings, updateVars, ${q(c.f.name + 'Body_lexical')}, number_zero, number_one, number_two] using ${c.frame}\n` +
      `refine evalStmts_cons (evalStmt_labeled (evalLabeled_${ts.isWhileStatement(l.node) ? 'while' : 'for'} (${ts.isWhileStatement(l.node) ? 'evalWhile_rule' : 'forBody_rule'} (${I}) ?_ _ ${c.state} hinit)))\nas_aux_lemma =>\nintro n ${state}\nclear hinit\nrintro ⟨${destruct.join(', ')}⟩\n` +
      evaluate(ts.isWhileStatement(l.node) ? l.node.expression : l.node.condition!, 'boolean', cv, (_, c1) => `by_cases ${hc} : ${cond(test)}\n· simp only [toBoolean, decide_eq_true ${hc}, ↓reduceIte]\n${indent(`${l.counters.map((_, i) => `have htest${i} := ${hc}${l.counters.length === 1 ? '' : '.2'.repeat(i) + (i < l.counters.length - 1 ? '.1' : '')}`).join('\n')}\n${statementProof(l.node.statement, { ...c1, hyps: [hc], control: { brk: breakExit, cont: iterate } }, iterate)}`)}\n· simp only [toBoolean, decide_eq_false ${hc}, Bool.false_eq_true, ↓reduceIte]\n${indent(exit)}`);
  }
  function eachProof(l: Each, c: PC, next: (c: PC) => string): string {
    const arr = c.vars.get(l.array)!;
    if (c.arrays.some(a => a.loc !== arr.loc)) return fail(l.node, 'for-of proof requires a single input array');
    const r = fresh('iter'), state0 = fresh('σ'), frame0 = fresh('hF'), hit0 = fresh('hit'), he0 = fresh('he'), hget = fresh('hget');
    const I = fresh('I'), index = fresh('index'), state = fresh('τ'), frame = fresh('hF'), hit = fresh('hit');
    const vs = new Map(c.vars);
    for (const n of l.changed) vs.set(n, { ...vs.get(n)!, code: q(n + '_each') });
    vs.set(l.array, { ...arr, dense: `(${denseCtor(arr.type)}.of_dense ${hit}.array rfl)` });
    const cv: PC = { ...c, vars: vs, arrays: [vs.get(l.array)!], frame, state, iterator: hit };
    const call = (i: string, v: Vars) => `(${q(l.name)} ${i} ${l.params.map(n => v.get(n)!.code).join(' ')})`;
    const initial = call('0', c.vars);
    const bounded = l.changed.filter(n => vs.get(n)!.type === 'nat');
    const terms = [...bounded.map(n => `${vs.get(n)!.code} ≤ ${index}`), `${call(index, vs)} = ${initial}`, `Frame (Ctx.call s cl ${q(c.f.name + 'L')} .undefined) ${bindings(cv, 's.objs.size')} s.envs.size ${state}`, `Iterating s ${state} ${r} ${arr.loc} (${arr.code}.toList.map ${encode(arr.type)}) ${index}`];
    const witnesses = l.changed.map(n => `(${vs.get(n)!.code} : ${typ(vs.get(n)!.type)})`).join(' ');
    const destruct = [...l.changed.map(n => vs.get(n)!.code), ...bounded.map(n => q('hbound_' + n)), 'hloop', frame, hit].join(', ');
    const nextState = fresh('σ'), nextFrame = fresh('hF'), nextHit = fresh('hit'), he = fresh('he');
    const c1 = { ...cv, frame: nextFrame, state: nextState, iterator: nextHit, arrays: [{ ...vs.get(l.array)!, dense: `(${denseCtor(arr.type)}.of_dense ${nextHit}.array rfl)` }], vars: new Map(vs) };
    c1.vars.set(l.array, c1.arrays[0]);
    const bindState = fresh('σ'), bindFrame = fresh('hF'), kept = fresh('hk');
    const c2 = move(c1, bindState, bindFrame, kept);
    c2.vars.set(l.target, { ...vs.get(l.target)!, code: `(${arr.code}[${index}]'(by ts_omega ${str(position(l.node))}))` });
    const continuation = (c3: PC) => `have hstep : ${call(index, vs)} = ${call(`(${index} + 1)`, c3.vars)} := by\n  rw [${q(l.name)}]\n  simp only ${leanSimp([`show ${index} < ${arr.code}.size by ts_omega ${str(position(l.node))}`, ...c3.hyps, 'Bool.false_eq_true', '↓reduceDIte', '↓reduceIte'])}\nchange (${I}) (${index} + 1) ${c3.state}\nrefine ⟨${l.changed.map(n => c3.vars.get(n)!.code).join(', ')}, ${[...bounded.map(() => `by ${arith(c3)}`), 'hstep.symm.trans hloop', '?_', c3.iterator!].join(', ')}⟩\nexact ${c3.frame}.top.congr (by simp [updateVars])`;
    const breakExit = (c3: PC) => {
      const hdone = fresh('hbreak');
      return `refine ⟨rfl, ${c3.iterator!}, ?_⟩\nhave ${hdone} : ${initial} = ${tuple(l.changed.map(n => c3.vars.get(n)!.code))} := by\n  rw [← hloop, ${q(l.name)}]\n  simp only ${leanSimp([`show ${index} < ${arr.code}.size by ts_omega ${str(position(l.node))}`, ...c3.hyps, 'Bool.false_eq_true', '↓reduceDIte', '↓reduceIte'])}\n${next({ ...c3, frame: `${c3.frame}.top`, env: c.env, hyps: [...c.hyps, hdone] })}`;
    };
    const continueLoop = (c3: PC) => `refine ⟨rfl, ?_⟩\n${continuation(c3)}`;
    const endState = fresh('σ'), endFrame = fresh('hF'), hworld = fresh('hw'), hkept = fresh('hk'), endEnv = fresh('he');
    const endc: PC = { ...cv, state: endState, frame: endFrame, arrays: [], hyps: [] };
    // The input array is a caller cell, so the terminal iterator step keeps it.
    const originalArray = c.f.params.find(([n, t]) => n === l.array && isArray(t));
    if (!originalArray) return fail(l.node, 'for-of iterable must be an input array');
    const endArray = { ...vs.get(l.array)!, dense: `(${q('h' + l.array)}.kept ${hkept})` };
    endc.vars = new Map(vs); endc.vars.set(l.array, endArray); endc.arrays = [endArray];
    const hdone = fresh('hdone'); endc.hyps = [...c.hyps, hdone];
    return `obtain ⟨${r}, ${state0}, _, ${hget}, ${hit0}, ${he0}⟩ := run_getIterator ${c.frame}.base ${c.frame}.ext.kept ${c.frame}.world.cells ${dense(c, arr)}.dense\nhave ${frame0} := ${c.frame}.of_iterator ${hit0}.world ${hit0}.kept ${he0}\nlet ${I} : Nat → State → Prop := fun ${index} ${state} => ∃ ${witnesses}, ${terms.join(' ∧ ')}\nhave hinit : ${I} 0 ${state0} := ⟨${l.changed.map(n => c.vars.get(n)!.code).join(', ')}, ${[...bounded.map(() => 'by simp'), 'rfl', frame0, hit0].join(', ')}⟩\nrefine evalStmts_cons (evalStmt_labeled (evalLabeled_forOf_assign ?_))\n${evaluate(l.node.expression, arr.type, c, () => `refine Total.of_succ (c := fun k => getIterator (callFunction k) (.object ${arr.loc})) (Total.of_forall ${hget} ?_)\nrefine evalForOf_rule (s₀ := s) (l := ${arr.loc}) (vals := ${arr.code}.toList.map ${encode(arr.type)}) ${I} ?_ ?_ ?_ 0 ${state0} hinit\n· intro ${index} ${state}\n  rintro ⟨${destruct}⟩\n  exact ${hit}\n· intro ${index} ${state}\n  rintro ⟨${destruct}⟩\n  intro hlt ${nextState} ${nextHit} ${he}\n  simp only [List.length_map, Array.length_toList] at hlt\n  have ${nextFrame} := ${frame}.of_iterator ${nextHit}.world ${nextHit}.kept ${he}\n  simp only [List.getElem_map, Array.getElem_toList]\n  refine ${nextFrame}.bindAssign (x := ${str(l.target)}) rfl trivial ?_\n  intro ${bindState} ${bindFrame} ${kept}\n${indent(statementProof(l.node.statement, { ...c2, control: { brk: breakExit, cont: continueLoop } }, continuation))}\n· intro ${state} ${endState}\n  rintro ⟨${destruct}⟩\n  intro ${hworld} ${hkept} ${endEnv}\n  have ${endFrame} := ${frame}.of_iterator (${frame}.base.of_kept ${hkept} ${hworld}) ${hkept} ${endEnv}\n  have ${hdone} : ${initial} = ${tuple(l.changed.map(n => vs.get(n)!.code))} := by\n    rw [← hloop, ${q(l.name)}]\n    simp only [Array.length_toList, List.length_map, Nat.lt_irrefl, ↓reduceDIte]\n${indent(next(endc))}`)}`;
  }
  function sizeProof(f: Fn): string[] {
    if (!isArray(f.result) || (!f.recursive && !f.loops.length)) return [];
    const rhs = f.params.filter(p => isArray(p[1])).map(([n]) => `${q(n)}.size`).join(' + ') + ` + ${f.size}`;
    if (f.loops.length) {
      const l = f.loops[0], arr = l.changed.find(n => isArray(l.vars.get(n)!.type))!;
      const proj = (name: string) => {
        const i = l.changed.indexOf(name), last = i === l.changed.length - 1;
        return 'p' + '.2'.repeat(last ? i - 1 : i) + (last ? '.2' : '.1');
      };
      const call = `(${q(l.name)} ${l.params.map(q).join(' ')})`;
      const lhs = `${proj(arr)}.size + ${l.counters.map(([i, a]) => `(${q(a)}.size - ${proj(i)})`).join(' + ')}`;
      const rhsLoop = `${q(arr)}.size + ${l.counters.map(([i, a]) => `(${q(a)}.size - ${q(i)})`).join(' + ')}`;
      const done = l.counters.length === 1 ? [at(l.node, `theorem ${q(l.name + '_done')} ${l.params.map(n => `(${q(n)} : ${typ(l.vars.get(n)!.type)})`).join(' ')} :\n    let p := ${call}\n    ${q(l.counters[0][1])}.size - ${proj(l.counters[0][0])} = 0 := by\n  fun_induction ${q(l.name)} ${l.params.map(q).join(' ')} <;> simp_all +zetaDelta <;> omega`)] : [];
      return [...done, at(l.node, `theorem ${q(l.name + '_conservation')} ${l.params.map(n => `(${q(n)} : ${typ(l.vars.get(n)!.type)})`).join(' ')} :\n    let p := ${call}\n    ${lhs} = ${rhsLoop} := by\n  fun_induction ${q(l.name)} ${l.params.map(q).join(' ')} <;> simp_all +zetaDelta <;> omega`),
        at(f.node, `theorem ${q(f.name + '_size')} ${f.params.map(([n, t]) => `(${q(n)} : ${typ(t)})`).join(' ')} :\n    (${q(f.name)} ${f.params.map(([n]) => q(n)).join(' ')}).size = ${rhs} := by\n  have h := ${q(l.name + '_conservation')} ${l.params.map(n => l.changed.includes(n) ? (n === arr ? '#[]' : '0') : q(n)).join(' ')}\n  ${l.counters.length === 1 ? `have hd := ${q(l.name + '_done')} ${l.params.map(n => l.changed.includes(n) ? (n === arr ? '#[]' : '0') : q(n)).join(' ')}\n  simp only [hd, Nat.add_zero] at h\n  ` : ''}simpa only [${q(f.name)}, Array.size_append, Array.size_extract, Array.size_empty, Nat.min_self, Nat.sub_zero, Nat.zero_add, Nat.add_zero] using h`)];
    }
    return [at(f.node, `theorem ${q(f.name + '_size')} ${f.params.map(([n, t]) => `(${q(n)} : ${typ(t)})`).join(' ')} :\n    (${q(f.name)} ${f.params.map(([n]) => q(n)).join(' ')}).size = ${rhs} := by\n  fun_induction ${q(f.name)} ${f.params.map(([n]) => q(n)).join(' ')} <;> simp_all +zetaDelta ${leanSimp([...order.slice(0, order.indexOf(f)).filter(g => isArray(g.result) && (g.recursive || g.loops.length)).map(g => q(g.name + '_size')), 'Array.size_extract'])} <;> omega`)];
  }
  function linkProof(f: Fn): string {
    serial = 0;
    const arrays = f.params.filter(p => isHeap(p[1])), scalars = f.params.filter(p => !isHeap(p[1]));
    const locs = [...fns.keys()].map(n => q(n + 'L'));
    const argv = f.params.map(([n, t]) => value(pure(q(n), t), q(n + 'L'))).join(', ');
    const result = `(${q(f.name)} ${f.params.map(([n]) => q(n)).join(' ')})`;
    const post = isHeap(f.result) ? `${returns(f.result)} ${f.effect ? `(arrayEffect s ${q(f.effect + 'L')} ${result})` : 's'} ${result} ${freshContract(f)}` : `ReturnsScalar s (${value(pure(result, f.result), '')})`;
    const vars: Vars = new Map(f.params.map(([n, t]) => [n, {
      ...makeV(pure(q(n), t), true, false), loc: q(n + 'L'), dense: `(${q('h' + n)}.kept hF.ext.kept)`, fresh: '',
    }]));
    const c: PC = { vars, arrays: [...vars.values()].filter(v => isHeap(v.type)), frame: 'hF', state: 'σ', env: 's.envs.size', hyps: [], f };
    const valid = f.params.map(([n, t]) => isHeap(t) ? `exact lt_of_obj? ${q('h' + n)}${isRecordArray(t) ? ".dense" : ""}` : 'trivial');
    const cap = capacity(f);
    return (mutual(f) ? (code: string) => code : (code: string) => at(f.node, code))(`theorem ${q(f.name + '_link')} ${mutual(f) ? '(n : Nat)' : ''} : ∀ ${mutual(f) ? '' : '(n : Nat)'} ${arrays.map(([n, t]) => `(${q(n)} : ${typ(t)})`).join(' ')},\n    ${measure(f, paramVars(f))} = n →\n    ∀ {s : State} ${f.effect ? '{realm : State}' : ''} {menv : EnvLoc} {${[...locs, ...arrays.map(([n]) => q(n + 'L'))].join(' ')} : Loc}\n      ${scalars.map(([n, t]) => `{${q(n)} : ${typ(t)}}`).join(' ')},\n    World s → ${q(envName)} s menv ${locs.join(' ')} →\n    ${f.effect ? `World realm → Extends realm s → realm.objs.size ≤ ${q(f.effect + 'L')} →` : ''}\n    ${scalars.filter(p => p[1] === 'string').map(([n]) => `${q(n)}.length ≤ 2^32 - 1 →`).join(' ')}\n    ${arrays.map(([n, t]) => `${denseType(t)} s ${q(n + 'L')} ${q(n)} →`).join(' ')}\n    ${cap ? cap + ' →' : ''}\n    Total (callFunction · (.object ${q(f.name + 'L')}) .undefined [${argv}]) (${post}) s := by\n  ${mutual(f) ? '' : 'intro n'}\n${f.recursive && !mutual(f) ? '  induction n using Nat.strongRecOn with\n  | _ n ih =>\n' : ''}  intro ${[...arrays.map(([n]) => q(n)), 'hn', 's', ...(f.effect ? ['realm'] : []), 'menv', ...locs, ...arrays.map(([n]) => q(n + 'L')), ...scalars.map(([n]) => q(n)), 'hw', 'henv', ...(f.effect ? ['hr', 'hxrealm', 'hborrow'] : []), ...scalars.filter(p => p[1] === 'string').map(([n]) => q('hsize_' + n)), ...arrays.map(([n]) => q('h' + n)), ...(cap ? ['hcapacity'] : [])].join(' ')}\n${arrays.filter(([, t]) => isArray(t)).map(([n]) => `  have hsize_${n} := ${q('h' + n)}.size_le hw`).join('\n')}\n${arrays.map(([n, t]) => `  have hloc_${n} := lt_of_obj? ${q('h' + n)}${isRecordArray(t) ? '.dense' : ''}`).join('\n')}\n  obtain ⟨o, cl, ho, hk, hcode, hcenv, hkind⟩ := henv.${q(f.name + 'Closure')}\n  refine callFunction_frame hw ho hk (${q(f.name + '_simple')} hcode hkind) trivial\n    (by\n      simp only [List.mem_cons, List.mem_nil_iff, or_false]\n      rintro a (${valid.map(() => 'rfl').join(' | ')})\n${valid.map(v => '      · ' + v).join('\n')}) fun σ hF => ?_\n${indent(proof([...f.node.body!.statements], c, () => fail(f.node, 'missing return')))}`);
  }
  function corollaries(f: Fn): string {
    const arrays = f.params.filter(p => isHeap(p[1])), scalars = f.params.filter(p => !isHeap(p[1])), locs = [...fns.keys()].map(n => q(n + 'L'));
    const result = `(${q(f.name)} ${f.params.map(([n]) => q(n)).join(' ')})`;
    const argv = f.params.map(([n, t]) => value(pure(q(n), t), q(n + 'L'))).join(', ');
    const cap = capacity(f);
    const post = isHeap(f.result) ? `${denseType(f.result)} s' out ${result} ∧ ${freshContract(f)} out` : `v = ${value(pure(result, f.result), '')}`;
    return at(f.node, `theorem ${q(f.name + '_call')} {s : State} ${f.effect ? '{realm : State}' : ''} {menv : EnvLoc}\n    {${[...locs, ...arrays.map(([n]) => q(n + 'L'))].join(' ')} : Loc}\n    ${[...arrays, ...scalars].map(([n, t]) => `{${q(n)} : ${typ(t)}}`).join(' ')}\n    (hw : World s) (henv : ${q(envName)} s menv ${locs.join(' ')})\n    ${f.effect ? `(hr : World realm) (hxrealm : Extends realm s) (hborrow : realm.objs.size ≤ ${q(f.effect + 'L')})` : ''}\n    ${scalars.filter(p => p[1] === 'string').map(([n]) => `(${q('hsize_' + n)} : ${q(n)}.length ≤ 2^32 - 1)`).join(' ')}\n    ${arrays.map(([n, t]) => `(${q('h' + n)} : ${denseType(t)} s ${q(n + 'L')} ${q(n)})`).join(' ')}\n    ${cap ? `(hcapacity : ${cap})` : ''} :\n    ∃ k₀ ${isHeap(f.result) ? 'out' : 'v'} s', (∀ k, k₀ ≤ k → run (callFunction k (.object ${q(f.name + 'L')}) .undefined [${argv}]) s =\n      (.ok ${isHeap(f.result) ? '(.object out)' : 'v'}, s')) ∧\n      ${post} ∧ World s' ∧ Extends ${f.effect ? `(arrayEffect s ${q(f.effect + 'L')} ${result})` : 's'} s' := by\n  exact (${q(f.name + '_link')} _ ${arrays.map(([n]) => q(n)).join(' ')} rfl ${scalars.map(([n]) => `(${q(n)} := ${q(n)})`).join(' ')} hw henv ${f.effect ? 'hr hxrealm hborrow' : ''} ${scalars.filter(p => p[1] === 'string').map(([n]) => q('hsize_' + n)).join(' ')} ${arrays.map(([n]) => q('h' + n)).join(' ')} ${cap ? 'hcapacity' : ''}).${isHeap(f.result) ? returnsMethod(f.result) : 'returnsScalar'}`);
  }
  const hasBreak = (n: ts.Node): boolean => ts.isBreakStatement(n) || (!ts.isFunctionLike(n) && !!ts.forEachChild(n, c => hasBreak(c) || undefined));
  const unique = (names: string[]) => names.map((n, i) => names.indexOf(n) === i ? n : `${n}_${names.slice(0, i).filter(m => m === n).length + 1}`);
  const lineOf = (n: ts.Node) => source.getLineAndCharacterOfPosition(n.getStart()).line + 1;
  /** The contract layer: per contract tag a `ts_obligation`, per contracted function its `_spec` theorem, per loop with `@invariant` its invariant, summary and entry theorems. */
  function contractCommands(): string[] {
    const out: string[] = [];
    const spec = order.filter(g => contractOf(g).spec);
    const specModels = spec.filter(g => !g.recursive && !mutual(g)).map(g => q(g.name));
    // A recursive model's equation would make `simp` loop; `grind` instantiates it boundedly.
    const eqs = spec.filter(g => g.recursive || mutual(g)).map(g => `${q(g.name)}.eq_1`).join(', ');
    for (const f of order) {
      const c = contractOf(f), params = paramVars(f);
      const args = f.params.map(([n]) => q(n)).join(' ');
      const binders = f.params.map(([n, t]) => `(${q(n)} : ${typ(t)})`).join(' ');
      const reqNames = unique(c.requires.map(t => `requires_${lineOf(t.expr)}`));
      const reqBinders = c.requires.map((t, i) => `(${reqNames[i]} : ${proposition(t.expr, params, undefined, f)})`).join(' ');
      const reqArgs = reqNames.join(' ');
      const callees = [...f.calls].map(n => fns.get(n)!).filter(g => contractOf(g).ensures.length);
      const facts = [...callees.map(g => q(g.name + '_spec')), ...specModels];
      const deps = callees.map(g => q(g.name + '_spec'));
      const l = f.loops[0], tags = l ? loopContract(l.node)?.invariant ?? [] : [];
      if (tags.length) {
        const body = [...f.node.body!.statements], index = body.indexOf(l.node);
        if (index < 0 || body.slice(0, index).some(s => !ts.isVariableStatement(s) && !ts.isExpressionStatement(s))) fail(l.node, 'a loop with @invariant follows only declarations and assignments at the top level of its function');
        const scratch: Fn = { ...f, calls: new Set(), loops: [], each: [] };
        const inv = `${q(l.name)}.invariant`, largs = l.params.map(q).join(' ');
        const lbinders = l.params.map(n => `(${q(n)} : ${typ(l.vars.get(n)!.type)})`).join(' ');
        const invAt = (vs: Vars) => `(${inv} ${l.params.map(n => vs.get(n)!.code).join(' ')})`;
        const iterate = (vs: Vars) => {
          if (ts.isWhileStatement(l.node)) return invAt(vs);
          const [name, e] = change(ts.factory.createExpressionStatement(l.node.incrementor!), vs, scratch);
          const next = new Map(vs); next.set(name, { ...next.get(name)!, ...e });
          return invAt(next);
        };
        const guard = cond(expr(ts.isWhileStatement(l.node) ? l.node.expression : l.node.condition!, l.vars, 'boolean', scratch));
        const step = model(statements(l.node.statement), l.vars, scratch, iterate, { brk: invAt, cont: iterate }, undefined);
        const after = `let ${tuple(l.changed.map(q))} := (${q(l.name)} ${largs})\n${inv} ${largs}${hasBreak(l.node.statement) ? '' : ` ∧ ¬(${guard})`}`;
        const prefix = (site: (vs: Vars) => string) => model(body, params, scratch, () => 'True', undefined, site);
        const L = lineOf(l.node), pos = str(position(l.node));
        const init = `${q(l.name)}.invariant_init_${L}`, preserved = `${q(l.name)}.invariant_preserved_${L}`;
        const loopFacts = `[${[inv, ...facts].join(', ')}] [${eqs}]`;
        out.push(at(l.node, `def ${inv} ${lbinders} : Prop :=\n  ${tags.map(t => par(proposition(t.expr, l.vars, undefined, f))).join(' ∧ ')}`));
        out.push(at(l.node, `ts_obligation ${init} ${str(tr.file)} ${pos} "loop invariant on entry" [${deps.join(', ')}] ${binders} ${reqBinders} :\n${indent(prefix(invAt))} := by\n  ts_auto ${loopFacts}`));
        out.push(at(l.node, `ts_obligation ${preserved} ${str(tr.file)} ${pos} "loop invariant preservation" [${deps.join(', ')}] ${lbinders} (hinv : ${inv} ${largs}) :\n  if h : ${guard} then\n${indent(step, 4)}\n  else True := by\n  repeat' split\n  all_goals ts_auto ${loopFacts}`));
        out.push(at(l.node, `ts_theorem ${q(l.name + '_invariant')} ${pos} [${preserved}] ${lbinders} :\n  ${inv} ${largs} →\n${indent(after)} := by\n  fun_induction ${q(l.name)} ${largs} <;> intro hinv <;> have hstep := ${preserved} ${l.params.map(() => '_').join(' ')} hinv\n  all_goals first\n    | exact ⟨hinv, by assumption⟩\n    | exact hinv\n    | (simp only [↓reduceDIte, *] at hstep; first | exact hstep | (apply_assumption; exact hstep))`));
        out.push(at(l.node, `ts_theorem ${q(l.name + '_entry')} ${pos} [${init}, ${q(l.name + '_invariant')}] ${binders} ${reqBinders} :\n${indent(prefix(() => after))} := by\n  exact ${q(l.name + '_invariant')} ${l.params.map(() => '_').join(' ')} (${init} ${args} ${reqArgs})`));
        facts.push(inv);
        deps.push(q(l.name + '_entry'));
      }
      const post = new Map(params), result = pure(`(${q(f.name)} ${args})`, f.result);
      post.set('result', makeV(result, false, false));
      if (f.effect) post.set(f.effect, makeV(result, false, false));
      const ensNames = unique(c.ensures.map(t => `${q(f.name)}.ensures_${lineOf(t.expr)}`));
      const concls = c.ensures.map(t => proposition(t.expr, post, params, f));
      const auto = `ts_auto [${facts.join(', ')}] [${eqs}]`;
      const steps = [
        ...(tags.length ? [`have hloop := ${q(l.name + '_entry')} ${args} ${reqArgs}`] : []),
        f.recursive && !mutual(f) ? `fun_induction ${q(f.name)} ${args} <;> ${auto}` : `unfold ${q(f.name)}\n  ${tags.length ? `ts_loop_result ${q(l.name)} (${l.changed.map(q).join(' ')})\n  ` : ''}${auto}`];
      c.ensures.forEach((t, i) => out.push(at(t.expr, `ts_obligation ${ensNames[i]} ${str(tr.file)} ${str(position(t.expr))} ${str('postcondition `' + t.text + '`')} [${deps.join(', ')}] ${binders} ${reqBinders} :\n  ${concls[i]} := by\n  ${steps.join('\n  ')}`)));
      if (c.ensures.length) out.push(at(f.node, `ts_theorem ${q(f.name + '_spec')} ${str(position(f.node))} [${ensNames.join(', ')}] ${binders} ${reqBinders} :\n  ${concls.map(par).join(' ∧ ')} := by\n  exact ${c.ensures.length === 1 ? `${ensNames[0]} ${args} ${reqArgs}` : `⟨${ensNames.map(n => `${n} ${args} ${reqArgs}`).join(', ')}⟩`}`));
    }
    return out;
  }
  function emit(): string {
    const list = [...fns.values()], locs = list.map(f => q(f.name + 'L'));
    const fs = `[${list.map(f => `(${str(f.name)}, ${q(f.name + 'Fn')})`).join(', ')}]`;
    const math = source.text.includes('Math.floor');
    const commands = [`section`, `set_option linter.unusedSimpArgs false`, `set_option linter.unusedVariables false`, `set_option Elab.async false`, `open JS JS.Logic`, `open JSString (ofString)`, `import_js ${str(tr.file)}`, ...Array.from(shapes, ([name, fields]) => `structure ${q(name)} where\n${fields.map(([key, ty]) => `  ${q(key)} : ${typ(ty)}`).join('\n')}\n  deriving DecidableEq, Repr\n\ndef ${q(name + '_fields')} (x : ${q(name)}) : List (PropertyKey × Property) :=\n  [${fields.map(([key, ty]) => `(.string (ofString ${str(key)}), .data (${value(pure(`x.${q(key)}`, ty), '')}))`).join(', ')}]`), ...models];
    for (const [i, f] of list.entries()) {
      commands.push(at(f.node, `def ${q(f.name + 'Fn')} : JS.Function := match ${q(stem)}.module.body[${i}]? with\n  | some (JS.Stmt.funDecl _ f) => f\n  | _ => default`));
      commands.push(`def ${q(f.name + 'Body')} : List Stmt := match ${q(f.name + 'Fn')} with | .mk _ _ _ b _ => b`);
      commands.push(`theorem ${q(f.name + 'Body_lexical')} : lexicalNames ${q(f.name + 'Body')} = [${lexical(f).map(([n, m]) => `(${str(n)}, ${m})`).join(', ')}] := rfl`);
      commands.push(`theorem ${q(f.name + 'Fn_eq')} : ${q(f.name + 'Fn')} = .mk (some ${str(f.name)}) [${f.params.map(([n]) => `.ident ${str(n)}`).join(', ')}] none ${q(f.name + 'Body')} .normal := rfl`);
      commands.push(`theorem ${q(f.name + '_simple')} {c : Closure} (hcode : c.code = .function ${q(f.name + 'Fn')}) (hkind : c.kind = .normal) :\n    SimpleFunction c [${f.params.map(([n]) => str(n)).join(', ')}] ${q(f.name + 'Body')} :=\n  ⟨hkind, ⟨_, _, by rw [hcode, ${q(f.name + 'Fn_eq')}]; rfl⟩, rfl, rfl, by decide, by decide⟩`);
    }
    commands.push(`theorem ${q(stem + '_module_body')} : ${q(stem)}.module.body = ${fs}.map (fun p => .funDecl p.1 p.2) := rfl`);
    commands.push(`structure ${q(envName)} (s : State) (menv : EnvLoc) (${locs.join(' ')} : Loc) : Prop where\n${list.map((f, i) => `  ${q(f.name)} : lookupVar s menv ${str(f.name)} = some (.object ${locs[i]})`).join('\n')}\n${list.map((f, i) => `  ${q(f.name + 'Closure')} : ClosureAt s ${locs[i]} ${q(f.name + 'Fn')} menv`).join('\n')}${math ? '\n  math : ∃ m f fo, lookupVar s menv "Math" = some (.object m) ∧ getPropP s m (ofString "floor") = some (.object f) ∧ s.obj? f = some fo ∧ fo.kind = .builtin "Math.floor"' : ''}`);
    commands.push(`theorem ${q(envName)}.extends {s s' : State} {menv : EnvLoc} {${locs.join(' ')} : Loc}\n    (hx : Extends s s') (h : ${q(envName)} s menv ${locs.join(' ')}) : ${q(envName)} s' menv ${locs.join(' ')} := by\n${math ? '  obtain ⟨m, f, fo, hm, hf, hfo, hk⟩ := h.math\n' : ''}  exact ⟨${[...list.map(f => `lookupVar_extends hx h.${q(f.name)}`), ...list.map(f => `h.${q(f.name + 'Closure')}.kept hx.kept`), ...(math ? ['⟨m, f, fo, lookupVar_extends hx hm, getPropP_kept hx.kept hf, (hx.obj f (lt_of_obj? hfo)).trans hfo, hk⟩'] : [])].join(', ')}⟩`);
    for (const f of order) {
      const link = linkProof(f);
      if (mutual(f) && groups[f.group][0] === f) commands.push('mutual');
      commands.push(...sizeProof(f), ...invariants.splice(0), link + (mutual(f) ? `\ntermination_by n\ndecreasing_by all_goals simp_all [Array.size_extract]; ts_omega ${str(position(f.node))}` : ''));
      if (mutual(f) && groups[f.group].at(-1) === f) {
        commands.push('end', ...groups[f.group].map(corollaries));
      } else if (!mutual(f)) commands.push(corollaries(f));
    }
    commands.push(at(source, `theorem ${q(stem + '_module')} {s : State} (hw : World s) :\n    ∃ s' v, Converges (evalProgram · ${q(stem)}.program) s (.ok v, s') ∧ World s' ∧ Extends s s' ∧\n      ${q(envName)} s' s.envs.size ${list.map((_, i) => `(s.objs.size + ${2 * i})`).join(' ')} := by\n  obtain ⟨s', v, hc, hw', hx, -, hrec, hb⟩ := evalProgram_functions (file := ${str(basename(tr.file))}) (fs := ${fs}) hw
    (by decide) (by decide) (by decide) ${q(stem + '_module_body')} (by decide) (by\n    intro p hp\n    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp\n    rcases hp with ${list.map(() => 'rfl').join(' | ')}\n${list.map(f => `    · exact ⟨_, _, _, _, ${q(f.name + 'Fn_eq')}⟩`).join('\n')})\n${list.map((_, i) => `  obtain ⟨h${i}, hc${i}⟩ := hb ${i} (by decide)`).join('\n')}\n${math ? '  obtain ⟨g, b, m, f, fo, hg, hgb, hbv, hf, hfo, hk⟩ := hw\'.mathFloor\n  have hglob : s.globalEnv < s.envs.size := by\n    obtain ⟨g\', _, _, _, hg\', _⟩ := hw.realm.math; exact lt_of_env? hg\'\n  have hmath : lookupVar s\' s.envs.size "Math" = some (.object m) := by\n    rw [lookupVar_outer hrec rfl rfl rfl hglob, ← hx.globalEnv, lookupVar_here hg hgb, hbv]\n' : ''}  exact ⟨s', v, hc, hw', hx, ⟨${[...list.map((_, i) => 'h' + i), ...list.map((_, i) => 'hc' + i), ...(math ? ['⟨m, f, fo, hmath, hf, hfo, hk⟩'] : [])].join(', ')}⟩⟩`));
    commands.push(`theorem ${q(stem + '_initial')} :\n    ∃ s' v, Converges (evalProgram · ${q(stem)}.program) initialState (.ok v, s') ∧ World s' ∧\n      ${q(envName)} s' initialState.envs.size ${list.map((_, i) => `(initialState.objs.size + ${2 * i})`).join(' ')} := by\n  obtain ⟨s', v, hc, hw, _, he⟩ := ${q(stem + '_module')} world_initialState\n  exact ⟨s', v, hc, hw, he⟩`);
    // Recursive models and loop models are well-founded definitions, irreducible already.
    const opaque = order.filter(f => !contractOf(f).spec && !f.recursive && !mutual(f)).map(f => q(f.name));
    if (opaque.length) commands.push(`attribute [irreducible] ${opaque.join(' ')}`);
    const sizes = order.filter(f => isArray(f.result) && (f.recursive || f.loops.length)).map(f => q(f.name + '_size'));
    if (sizes.length) commands.push(`attribute [ts_simp] ${sizes.join(' ')}`);
    commands.push(...contractCommands());
    return `verify_commands\n${commands.join('\n\n')}\nend\nend_verify\n`;
  }
  return 'import JS.Verify\n\n' + emit();
}

if (process.argv[1] && import.meta.url === pathToFileURL(resolve(process.argv[1])).href) {
  try {
    const { file, project } = projectArgs(process.argv.slice(2));
    process.stdout.write(generate(file, project));
  } catch (e) {
    console.error(e instanceof Error ? e.message : String(e)); process.exitCode = 1;
  }
}
