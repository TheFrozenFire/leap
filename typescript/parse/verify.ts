import ts from 'typescript';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';
import { translateModule } from './ts2ast.ts';

type Ty = 'array' | 'number' | 'nat' | 'boolean';
type E = { code: string; type: Ty; prop: string };
type V = E & { mutable: boolean; local: boolean; loc: string; dense: string; fresh: string };
type Vars = Map<string, V>;
type Fn = { node: ts.FunctionDeclaration; name: string; params: [string, Ty][]; result: Ty; calls: Set<string>; recursive: boolean; loops: Loop[]; size: number };
type Loop = { node: ts.WhileStatement; name: string; params: string[]; changed: string[]; counters: [string, string][]; vars: Vars };
const q = (s: string) => `«${s}»`;
const str = JSON.stringify;
const par = (s: string) => `(${s})`;
const typ = (t: Ty) => ({ array: 'Array JS.Number', number: 'JS.Number', nat: 'Nat', boolean: 'Bool' })[t];
const tuple = (xs: string[]) => xs.length === 1 ? xs[0] : `(${xs.join(', ')})`;
const value = (e: E, loc: string) => e.type === 'array' ? `.object ${loc}` : e.type === 'boolean' ? `.bool ${e.code}` : `.number ${e.type === 'nat' ? `(.ofNat ${e.code})` : e.code}`;
const statements = (s: ts.Statement) => ts.isBlock(s) ? [...s.statements] : [s];
const indent = (s: string, n = 2) => s.split('\n').map(l => ' '.repeat(n) + l).join('\n');
const makeV = (e: E, mutable: boolean, local: boolean): V => ({ ...e, mutable, local, loc: '', dense: '', fresh: '' });

/** Generates a Lean file. The kernel checks every emitted proof against the imported AST. */
export function generate(file: string): string {
  const tr = translateModule(file);
  const { source } = tr;
  const fail: (node: ts.Node, message: string) => never = tr.fail;
  const position = (n: ts.Node) => {
    const p = source.getLineAndCharacterOfPosition(n.getStart(source));
    return `${tr.file}:${p.line + 1}:${p.character + 1}`;
  };
  const at = (n: ts.Node, code: string) => `ts_source ${str(position(n))} in\n${code}`;
  const fns = new Map<string, Fn>();
  const typeOf = (n: ts.TypeNode): Ty => {
    if (n.kind === ts.SyntaxKind.NumberKeyword) return 'number';
    if (n.kind === ts.SyntaxKind.BooleanKeyword) return 'boolean';
    if (ts.isArrayTypeNode(n) && n.elementType.kind === ts.SyntaxKind.NumberKeyword) return 'array';
    return fail(n, 'verification supports number, boolean, and number[]');
  };
  for (const s of source.statements) {
    if (!ts.isFunctionDeclaration(s) || !s.name || !s.body || !s.type) fail(s, 'verification requires named, typed function declarations');
    if (s.typeParameters || s.asteriskToken || s.modifiers?.some(m => m.kind !== ts.SyntaxKind.ExportKeyword)) fail(s, 'verification requires ordinary first-order functions');
    const params: [string, Ty][] = s.parameters.map(p => {
      if (!ts.isIdentifier(p.name) || !p.type || p.initializer || p.questionToken || p.dotDotDotToken) return fail(p, 'verification requires identifier parameters with explicit types');
      return [p.name.text, typeOf(p.type)];
    });
    fns.set(s.name.text, { node: s, name: s.name.text, params, result: typeOf(s.type), calls: new Set(), recursive: false, loops: [], size: 0 });
  }
  if (!fns.size) fail(source, 'verification requires at least one function');
  const stem = source.fileName.split('/').pop()!.replace(/\.ts$/, '');
  const envName = `${stem[0].toUpperCase()}${stem.slice(1)}Env`;
  let serial = 0;
  const fresh = (s: string) => `${s}${++serial}`;
  const pure = (code: string, type: Ty, prop = ''): E => ({ code, type, prop });
  const coerce = (e: E, t: Ty, n: ts.Node): E => {
    if (e.type === t) return e;
    if (e.type === 'nat' && t === 'number') return pure(`(JS.Number.ofNat ${e.code})`, t);
    return fail(n, `expected ${t}, found ${e.type}`);
  };
  function expr(n: ts.Expression, vs: Vars, want: Ty | undefined, f: Fn): E {
    if (ts.isParenthesizedExpression(n)) return expr(n.expression, vs, want, f);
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
    if (n.kind === ts.SyntaxKind.TrueKeyword || n.kind === ts.SyntaxKind.FalseKeyword) return pure(n.kind === ts.SyntaxKind.TrueKeyword ? 'true' : 'false', 'boolean');
    if (ts.isPropertyAccessExpression(n) && n.name.text === 'length') {
      const a = coerce(expr(n.expression, vs, 'array', f), 'array', n.expression);
      return pure(`${a.code}.size`, 'nat');
    }
    if (ts.isElementAccessExpression(n)) {
      const a = coerce(expr(n.expression, vs, 'array', f), 'array', n.expression);
      const i = coerce(expr(n.argumentExpression, vs, 'nat', f), 'nat', n.argumentExpression);
      return pure(`(${a.code}[${i.code}]'(by ts_omega ${str(position(n))}))`, 'number');
    }
    if (ts.isBinaryExpression(n)) {
      const op = n.operatorToken.getText(source);
      if (op === '&&' || op === '||') {
        const a = coerce(expr(n.left, vs, 'boolean', f), 'boolean', n.left);
        const b = coerce(expr(n.right, vs, 'boolean', f), 'boolean', n.right);
        const p = `(${cond(a)}) ${op === '&&' ? '∧' : '∨'} (${cond(b)})`;
        return pure(`(decide (${p}))`, 'boolean', p);
      }
      let a = expr(n.left, vs, want, f), b = expr(n.right, vs, a.type, f);
      if (a.type === 'nat' && b.type === 'number') a = coerce(a, 'number', n.left);
      if (a.type === 'number' && b.type === 'nat') b = coerce(b, 'number', n.right);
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
      } else if (a.type === 'boolean' && b.type === 'boolean' && ['===', '!=='].includes(op)) p = `${a.code} ${op === '===' ? '=' : '≠'} ${b.code}`;
      else return fail(n, 'verification comparison has incompatible operands');
      return pure(`(decide (${p}))`, 'boolean', p);
    }
    if (ts.isConditionalExpression(n)) {
      const c = cond(expr(n.condition, vs, 'boolean', f));
      const a = expr(n.whenTrue, vs, want, f), b = coerce(expr(n.whenFalse, vs, want ?? a.type, f), a.type, n.whenFalse);
      return pure(`(if h : ${c} then ${a.code} else ${b.code})`, a.type);
    }
    if (ts.isArrayLiteralExpression(n)) {
      const parts = n.elements.map(e => ts.isSpreadElement(e)
        ? coerce(expr(e.expression, vs, 'array', f), 'array', e).code
        : `#[${coerce(expr(e, vs, 'number', f), 'number', e).code}]`);
      return pure(parts.length ? par(parts.join(' ++ ')) : '(#[] : Array JS.Number)', 'array');
    }
    if (ts.isCallExpression(n)) {
      const c = n.expression;
      if (ts.isPropertyAccessExpression(c)) {
        if (ts.isIdentifier(c.expression) && c.expression.text === 'Math' && c.name.text === 'floor') {
          const a = n.arguments[0];
          if (n.arguments.length !== 1 || !ts.isBinaryExpression(a) || a.operatorToken.kind !== ts.SyntaxKind.SlashToken || a.right.getText(source) !== '2') return fail(n, 'verification supports Math.floor(n / 2)');
          return pure(`(${coerce(expr(a.left, vs, 'nat', f), 'nat', a.left).code} / 2)`, 'nat');
        }
        if (c.name.text === 'slice' && n.arguments.length >= 1 && n.arguments.length <= 2) {
          const a = coerce(expr(c.expression, vs, 'array', f), 'array', c.expression);
          const start = coerce(expr(n.arguments[0], vs, 'nat', f), 'nat', n.arguments[0]).code;
          const stop = n.arguments[1] ? coerce(expr(n.arguments[1], vs, 'nat', f), 'nat', n.arguments[1]).code : `${a.code}.size`;
          return pure(`(${a.code}.extract ${start} ${stop})`, 'array');
        }
        return fail(n, 'verification supports slice, push, and Math.floor');
      }
      if (!ts.isIdentifier(c) || !fns.has(c.text)) return fail(c, 'verification calls must name module functions');
      const g = fns.get(c.text)!;
      if (g === f) f.recursive = true; else f.calls.add(g.name);
      if (n.arguments.length !== g.params.length) return fail(n, 'verification requires full application');
      return pure(`(${q(g.name)} ${n.arguments.map((a, i) => coerce(expr(a, vs, g.params[i][1], f), g.params[i][1], a).code).join(' ')})`, g.result);
    }
    return fail(n, `verification does not support ${ts.SyntaxKind[n.kind]}`);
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
    const e = expr(d.initializer, vs, d.type ? typeOf(d.type) : undefined, f);
    const next = new Map(vs);
    if (e.type === 'array' && ts.isIdentifier(d.initializer)) {
      for (const [name, v] of next) if (v.type === 'array' && v.code === e.code) next.set(name, { ...v, local: false });
    }
    let code = '';
    const bind = (name: string, e: E, local: boolean) => {
      if (vs.has(name) || fns.has(name) || name === 'arguments' || name === 'Math') fail(d, 'verification requires distinct local names');
      code += `let ${q(name)} := ${e.code}\n`;
      next.set(name, makeV(pure(q(name), e.type), mutable, local));
    };
    if (ts.isIdentifier(d.name)) bind(d.name.text, e, ts.isArrayLiteralExpression(d.initializer));
    else if (ts.isArrayBindingPattern(d.name)) {
      const [h, t] = d.name.elements;
      if (d.name.elements.length !== 2 || !ts.isBindingElement(h) || !ts.isBindingElement(t) || !ts.isIdentifier(h.name) || !ts.isIdentifier(t.name) || h.dotDotDotToken || !t.dotDotDotToken || h.initializer || t.initializer || e.type !== 'array') return fail(d, 'verification supports [head, ...tail]');
      bind(h.name.text, pure(`(${e.code}[0]'(by ts_omega ${str(position(d))}))`, 'number'), false);
      bind(t.name.text, pure(`(${e.code}.extract 1 ${e.code}.size)`, 'array'), true);
    } else fail(d, 'unsupported verification binding');
    return [code, next];
  }
  function change(s: ts.ExpressionStatement, vs: Vars, f: Fn): [string, E] {
    const e = s.expression;
    if ((ts.isPostfixUnaryExpression(e) || ts.isPrefixUnaryExpression(e)) && (e.operator === ts.SyntaxKind.PlusPlusToken || e.operator === ts.SyntaxKind.MinusMinusToken) && ts.isIdentifier(e.operand)) {
      const v = vs.get(e.operand.text);
      if (!v?.mutable || v.type !== 'nat') return fail(e, 'verification updates require mutable natural counters');
      return [e.operand.text, pure(`(${v.code} ${e.operator === ts.SyntaxKind.PlusPlusToken ? '+' : '-'} 1)`, 'nat')];
    }
    if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && e.expression.name.text === 'push' && ts.isIdentifier(e.expression.expression)) {
      const name = e.expression.expression.text, v = vs.get(name);
      if (!v?.local || v.type !== 'array' || e.arguments.length !== 1) return fail(e, 'verification push requires a fresh unshared array and one argument');
      return [name, pure(`(${v.code}.push ${coerce(expr(e.arguments[0], vs, 'number', f), 'number', e.arguments[0]).code})`, 'array')];
    }
    return fail(s, 'verification assignment rule is not available for this statement');
  }
  function model(ss: ts.Statement[], vs: Vars, f: Fn, done: (v: Vars) => string): string {
    const [s, ...rest] = ss;
    if (!s) return done(vs);
    const next = (v: Vars) => model(rest, v, f, done);
    if (ts.isReturnStatement(s) && s.expression) return coerce(expr(s.expression, vs, f.result, f), f.result, s.expression).code;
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
      return `if h : ${c} then\n${indent(model(statements(s.thenStatement), vs, f, next))}\nelse\n${indent(s.elseStatement ? model(statements(s.elseStatement), vs, f, next) : next(vs))}`;
    }
    if (ts.isWhileStatement(s)) {
      const changed = new Set<string>();
      const scan = (n: ts.Node) => {
        if (ts.isExpressionStatement(n)) changed.add(change(n, vs, f)[0]);
        ts.forEachChild(n, scan);
      };
      scan(s.statement);
      const names = [...vs.keys()], writes = names.filter(n => changed.has(n));
      const reads = names.filter(n => !changed.has(n) && new RegExp(`\\b${n}\\b`).test(s.getText(source)));
      const counters: [string, string][] = [];
      const bounds = (n: ts.Expression) => {
        if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) { bounds(n.left); bounds(n.right); return; }
        if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.LessThanToken && ts.isIdentifier(n.left) && changed.has(n.left.text) && ts.isPropertyAccessExpression(n.right) && n.right.name.text === 'length' && ts.isIdentifier(n.right.expression)) counters.push([n.left.text, n.right.expression.text]);
      };
      bounds(s.expression);
      if (!counters.length) return fail(s, 'cannot derive a decreasing length-bounded counter measure');
      const loop: Loop = { node: s, name: f.name + 'Loop', params: [...reads, ...writes], changed: writes, counters, vars: new Map(vs) };
      f.loops.push(loop);
      const call = `(${q(loop.name)} ${loop.params.map(q).join(' ')})`;
      return `let ${tuple(writes.map(q))} := ${call}\n${next(vs)}`;
    }
    return fail(s, 'verification statement is outside the subset');
  }
  const models: string[] = [];
  const order: Fn[] = [], visited = new Set<string>(), active = new Set<string>();
  const modelBodies = new Map<string, string>();
  for (const f of fns.values()) {
    const vs = new Map(f.params.map(([n, t]) => [n, makeV(pure(q(n), t), true, false)]));
    modelBodies.set(f.name, model([...f.node.body!.statements], vs, f, () => fail(f.node, 'function can finish without returning')));
    if (f.recursive && !f.params.some(p => p[1] === 'array')) fail(f.node, 'recursive termination requires array arguments');
    if (f.loops.length > 1) fail(f.node, 'verification supports one loop per function');
    // Array sizes are affine candidates; each candidate is separately proved by Lean.
    const first = f.node.body!.statements[0];
    if (ts.isIfStatement(first) && ts.isReturnStatement(first.thenStatement) && first.thenStatement.expression && ts.isArrayLiteralExpression(first.thenStatement.expression)) f.size = first.thenStatement.expression.elements.filter(e => !ts.isSpreadElement(e)).length;
  }
  const visit = (f: Fn) => {
    if (visited.has(f.name)) return;
    if (active.has(f.name)) fail(f.node, 'mutual recursion requires a manual termination argument');
    active.add(f.name); for (const c of f.calls) visit(fns.get(c)!); active.delete(f.name); visited.add(f.name); order.push(f);
  };
  for (const f of fns.values()) visit(f);
  function loopMeasure(l: Loop, vs: Vars): string {
    return l.counters.map(([i, a]) => `(${vs.get(a)!.code}.size - ${vs.get(i)!.code})`).join(' + ');
  }
  for (const f of order) {
    for (const l of f.loops) {
      const call = `(${q(l.name)} ${l.params.map(q).join(' ')})`;
      const body = model(statements(l.node.statement), l.vars, f, () => call);
      models.push(at(l.node, `def ${q(l.name)} ${l.params.map(n => `(${q(n)} : ${typ(l.vars.get(n)!.type)})`).join(' ')} : ${l.changed.map(n => typ(l.vars.get(n)!.type)).join(' × ')} :=\n  if h : ${cond(expr(l.node.expression, l.vars, 'boolean', f))} then\n${indent(body, 4)}\n  else ${tuple(l.changed.map(q))}\ntermination_by ${loopMeasure(l, l.vars)}\ndecreasing_by all_goals omega\n`));
    }
    models.push(at(f.node, `def ${q(f.name)} ${f.params.map(([n, t]) => `(${q(n)} : ${typ(t)})`).join(' ')} : ${typ(f.result)} :=\n${indent(modelBodies.get(f.name)!)}\n${f.recursive ? `termination_by ${f.params.filter(p => p[1] === 'array').map(([n]) => `${q(n)}.size`).join(' + ')}\ndecreasing_by all_goals simp [Array.size_extract]; omega\n` : ''}`));
  }
  type PC = { vars: Vars; arrays: V[]; frame: string; state: string; env: string; hyps: string[]; f: Fn };
  const leanSimp = (xs: string[]) => `[${xs.filter(Boolean).join(', ')}]`;
  const arith = (c: PC) => `(try simp only ${leanSimp([...order.slice(0, order.indexOf(c.f) + 1).filter(f => f.result === 'array' && (f.recursive || f.loops.length)).map(f => q(f.name + '_size')), 'Array.size_extract', 'Array.size_append', 'Array.size_push', 'Array.size_empty', 'Array.size_singleton', 'List.length_map', 'List.length_nil', 'List.length_cons', 'List.length_append', 'Array.length_toList', 'Nat.min_self', 'Nat.min_zero', 'Nat.zero_min', 'Nat.add_zero', 'Nat.sub_zero'])}) <;> ts_omega ${str(position(c.f.node))}`;
  function move(c: PC, state: string, frame: string, kept: string): PC {
    const transport = (v: V) => v.type === 'array' ? { ...v, dense: `(${v.dense}.kept ${par(kept)})` } : v;
    return { ...c, state, frame, vars: new Map([...c.vars].map(([n, v]) => [n, transport(v)])), arrays: c.arrays.map(transport) };
  }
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
      if (ts.isPropertyAccessExpression(n) && n.name.text === 'length' && ts.isIdentifier(n.expression)) {
        const v = c.vars.get(n.expression.text)!;
        facts.push(`${dense(c, v)}.getMemberP_length`);
      }
      if (ts.isElementAccessExpression(n) && ts.isIdentifier(n.expression)) {
        const v = c.vars.get(n.expression.text)!;
        facts.push(`${dense(c, v)}.getMemberP_index (i := ${expr(n.argumentExpression, c.vars, 'nat', c.f).code}) (${dense(c, v)}.size_le ${c.frame}.world) (by ${arith(c)})`);
      }
      if (ts.isBinaryExpression(n) && !['&&', '||'].includes(n.operatorToken.getText(source))) {
        let a = expr(n.left, c.vars, undefined, c.f), b = expr(n.right, c.vars, a.type, c.f);
        if (a.type === 'nat' && b.type === 'nat') {
          const op = n.operatorToken.getText(source);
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
    if (ts.isBinaryExpression(n) && ['&&', '||'].includes(n.operatorToken.getText(source))) {
      const h = fresh('hshort'); split = `by_cases ${h} : ${cond(expr(n.left, c.vars, 'boolean', c.f))} <;> `; facts.push(h);
    }
    return `by\n  as_aux_lemma =>\n${indent(`${lookups.join('\n')}\n${c.arrays.map(a => `have := ${a.dense}.size_le ${c.frame}.world`).join('\n')}\n${numFacts.join('\n')}\n${split}simp ${leanSimp([...facts, ...c.hyps])}\n${` <;> (ts_omega ${str(position(n))})`}`, 4)}`;
  }
  function deep(n: ts.Expression): string {
    if (ts.isParenthesizedExpression(n)) return deep(n.expression);
    if (ts.isIdentifier(n)) return `(.ident ${str(n.text)})`;
    if (ts.isNumericLiteral(n)) {
      const b = new DataView(new ArrayBuffer(8)); b.setFloat64(0, Number(n.text));
      return `(.num ⟨${b.getBigUint64(0)}⟩)`;
    }
    if (ts.isPropertyAccessExpression(n)) return `(.member ${deep(n.expression)} ${str(n.name.text)})`;
    if (ts.isElementAccessExpression(n)) return `(.index ${deep(n.expression)} ${deep(n.argumentExpression)})`;
    if (ts.isBinaryExpression(n)) {
      const op = ({ '+': 'add', '-': 'sub', '<': 'lt', '<=': 'le', '>': 'gt', '>=': 'ge', '===': 'strictEq', '!==': 'strictNe' } as Record<string, string>)[n.operatorToken.getText(source)];
      if (op) return `(.binary .${op} ${deep(n.left)} ${deep(n.right)})`;
    }
    return fail(n, 'cannot encode a pure expression');
  }
  function isPure(n: ts.Expression): boolean {
    if (ts.isCallExpression(n) || ts.isArrayLiteralExpression(n) || ts.isConditionalExpression(n)) return false;
    let yes = true;
    ts.forEachChild(n, child => { if (ts.isExpression(child) && !isPure(child)) yes = false; });
    return yes;
  }
  function evaluate(n: ts.Expression, want: Ty | undefined, c: PC, k: (v: V, c: PC) => string): string {
    if (ts.isParenthesizedExpression(n)) return evaluate(n.expression, want, c, k);
    const e = expr(n, c.vars, want, c.f);
    if (isPure(n)) {
      const v = ts.isIdentifier(n) ? c.vars.get(n.text)! : makeV(e, false, false);
      return `refine Total.evalPure (v := ${value(v, v.loc)}) (${pureProof(n, c)}) ?_\n${k(v, c)}`;
    }
    if (ts.isConditionalExpression(n)) {
      const test = expr(n.condition, c.vars, 'boolean', c.f), h = fresh('h');
      return `refine evalExpr_cond ?_\n${evaluate(n.condition, 'boolean', c, (_, c1) => `by_cases ${h} : ${cond(test)}\n· simp only [toBoolean, ${test.prop ? `decide_eq_true ${h}` : h}, ↓reduceIte]\n${indent(evaluate(n.whenTrue, want, { ...c1, hyps: [...c1.hyps, h] }, k))}\n· simp only [toBoolean, ${test.prop ? `decide_eq_false ${h}` : `Bool.eq_false_iff.mpr ${h}`}, Bool.false_eq_true, ↓reduceIte]\n${indent(evaluate(n.whenFalse, want, { ...c1, hyps: [...c1.hyps, h] }, k))}`)}`;
    }
    if (ts.isArrayLiteralExpression(n)) {
      return `refine ${c.frame}.array ?_\n${elements([...n.elements], c, [], (parts, c1) => {
        const a = parts.length ? par(parts.map(v => v.type === 'array' ? v.code : `#[${coerce(v, 'number', n).code}]`).join(' ++ ')) : '(#[] : Array JS.Number)';
        const state = fresh('σ'), frame = fresh('hF'), kept = fresh('hk'), hd = fresh('hd');
        const v: V = { ...makeV(pure(a, 'array'), false, true), loc: `${c1.state}.objs.size`, dense: `(DenseNumbers.of_dense ${hd} rfl)`, fresh: `${c1.frame}.ext.objs_size` };
        const c2 = move(c1, state, frame, kept); c2.arrays.push(v);
        return `refine evalElems_nil ⟨${a}.toList.map .number, by simp, ${c1.frame}, numbers_valid _ _, by ${arith(c1)}, ?_⟩\nintro ${state} ${frame} ${kept} ${hd}\n${k(v, c2)}`;
      })}`;
    }
    if (ts.isCallExpression(n)) {
      const callee = n.expression;
      if (ts.isPropertyAccessExpression(callee)) {
        if (callee.name.text === 'slice') {
          if (!ts.isIdentifier(callee.expression)) return fail(callee, 'slice requires a named dense array');
          const a = c.vars.get(callee.expression.text)!;
          const start = expr(n.arguments[0], c.vars, 'nat', c.f).code;
          const stop = n.arguments[1] ? expr(n.arguments[1], c.vars, 'nat', c.f).code : `${a.code}.size`;
          const args = n.arguments.map(a => expr(a, c.vars, 'nat', c.f));
          const state = fresh('σ'), frame = fresh('hF'), kept = fresh('hk'), hd = fresh('hd'), hdN = fresh('hdN');
          const c1 = move(c, state, frame, kept);
          const v: V = { ...makeV(e, false, true), loc: `${c.state}.objs.size`, dense: hdN, fresh: `${c.frame}.ext.objs_size` }; c1.arrays.push(v);
          return `refine ${c.frame}.slice (vs := [${args.map(a => value(a, '')).join(', ')}]) (a := ${start}) (stop := ${stop}) (${pureProof(callee.expression, c)}) ${dense(c, a)}.dense\n  (by simp [evalPureArgs, ${args.map((_, i) => `show evalPure ${c.state} ${c.env} ${deep(n.arguments[i])} = some (${value(args[i], "")}) from ${pureProof(n.arguments[i], c)}`).join(', ')}])\n  (by simp [arg, number_zero]) (by ${arith(c)})\n  (${n.arguments[1] ? `Or.inr ⟨${stop}, rfl, by ${arith(c)}, by simp; ts_omega ${str(position(n))}⟩` : 'Or.inl ⟨rfl, by simp⟩'}) ?_\nintro ${state} ${frame} ${kept} ${hd}\nhave ${hdN} : DenseNumbers ${state} ${v.loc} ${v.code} := DenseNumbers.of_dense ${hd} (by simp only [List.length_map, Array.length_toList]; exact numbers_slice ${a.code} ${start} ${stop})\n${k(v, c1)}`;
        }
        if (callee.name.text === 'floor') {
          const a = n.arguments[0] as ts.BinaryExpression;
          const numerator = expr(a.left, c.vars, 'nat', c.f).code;
          const hm = fresh('hm');
          const v = makeV(e, false, false);
          return `obtain ⟨m, mf, mo, hm, hmf, hmo, hmk⟩ := henv.math\nhave ${hm} : lookupVar ${c.state} ${c.env} "Math" = some (.object m) :=\n  (${c.frame}.lookupVar_outer rfl).trans (by simpa [hcenv] using hm)\nrefine evalExpr_call_floor (x := Number.div (.ofNat ${numerator}) (.ofNat 2))\n  (by simp [evalPure, ${hm}]) (getPropP_kept ${c.frame}.ext.kept hmf)\n  ((${c.frame}.ext.obj mf (lt_of_obj? hmo)).trans hmo) hmk\n  (${pureProof(a, c)}) ?_\nsimp only [Number.floor_div_ofNat_two ${numerator} (by ${arith(c)})]\n${k(v, c)}`;
        }
      }
      if (!ts.isIdentifier(callee)) return fail(callee, 'unsupported verification call');
      const g = fns.get(callee.text)!;
      const hl = fresh('hl');
      return `have ${hl} : lookupVar ${c.state} _ ${str(g.name)} = some (.object ${q(g.name + 'L')}) :=\n  (${c.frame}.lookupVar_outer rfl).trans (by simpa [hcenv] using henv.${q(g.name)})\nrefine evalExpr_call_ident ${hl} (evalArgs_total ?_)\n${args([...n.arguments], g.params.map(p => p[1]), c, [], (av, c1) => {
        const arrays = av.filter(v => v.type === 'array');
        const argv = arrays.map(a => a.code).join(' ');
        const link = g === c.f ? `ih (${arrays.map(a => `${a.code}.size`).join(' + ')}) (by ${arith(c1)})` : q(g.name + '_link') + ' _';
        const invocation = `${link} ${argv} rfl (s := ${c1.state}) (menv := menv) ${av.filter(v => v.type !== 'array').map((v, i) => {
          const name = g.params.filter(p => p[1] !== 'array')[i][0]; return `(${q(name)} := ${coerce(v, g.params.find(p => p[0] === name)![1], n).code})`;
        }).join(' ')} ${c1.frame}.world (henv.extends ${c1.frame}.ext) ${arrays.map(a => dense(c1, a)).join(' ')}${capacity(g) ? ` (by ${arith(c1)})` : ''}`;
        const state = fresh('σ'), frame = fresh('hF'), kept = fresh('hk'), hd = fresh('hd'), hf = fresh('hf'), loc = fresh('out');
        const c2 = move(c1, state, frame, kept);
        const v: V = { ...makeV(e, false, false), loc, dense: hd, fresh: `Nat.le_trans ${c1.frame}.ext.objs_size ${hf}` }; if (e.type === 'array') c2.arrays.push(v);
        return `refine evalElems_nil ⟨(henv.${q(g.name + 'Closure')}.kept ${c1.frame}.ext.kept).callable, ?_⟩\nhave hcall := ${invocation}\nrefine hcall.${e.type === 'array' ? 'returnsNumbers_frame' : 'returnsScalar_frame'} ${c1.frame} ${e.type === 'array' ? '' : '(by intro; trivial)'} ?_\nintro ${e.type === 'array' ? `${loc} ` : ''}${state} ${frame} ${kept} ${hd}${e.type === 'array' ? ` ${hf}` : ''}\n${k(v, c2)}`;
      })}`;
    }
    return fail(n, 'no total-correctness expression rule');
  }
  function elements(es: ts.Expression[], c: PC, parts: V[], k: (parts: V[], c: PC) => string): string {
    const [e, ...rest] = es;
    if (!e) return k(parts, c);
    if (ts.isSpreadElement(e)) {
      return `refine ${c.frame}.spread ?_\n${evaluate(e.expression, 'array', c, (v, c1) => {
        const state = fresh('σ'), frame = fresh('hF'), kept = fresh('hk');
        const c2 = move(c1, state, frame, kept);
        return `refine ⟨${v.loc}, _, rfl, ${c1.frame}, ${dense(c1, v)}.dense, ?_⟩\nintro ${state} ${frame} ${kept}\n${elements(rest, c2, [...parts, v], k)}`;
      })}`;
    }
    return `refine evalElems_expr ?_\n${evaluate(e, 'number', c, (v, c1) => elements(rest, c1, [...parts, v], k))}`;
  }
  function args(es: ts.Expression[], types: Ty[], c: PC, parts: V[], k: (parts: V[], c: PC) => string): string {
    if (!es.length) return k(parts, c);
    return `refine evalElems_expr ?_\n${evaluate(es[0], types[0], c, (v, c1) => args(es.slice(1), types.slice(1), c1, [...parts, v], k))}`;
  }
  function capacity(f: Fn): string {
    const arrays = f.params.filter(p => p[1] === 'array');
    return f.result === 'array' && (arrays.length > 1 || f.size > 0) ? `${arrays.map(([n]) => `${q(n)}.size`).join(' + ')} + ${f.size} ≤ 2^32 - 1` : '';
  }
  function alias(f: Fn): { condition: string; param: string } | undefined {
    const s = f.node.body!.statements[0];
    if (ts.isIfStatement(s) && ts.isReturnStatement(s.thenStatement) && s.thenStatement.expression && ts.isIdentifier(s.thenStatement.expression)) {
      const name = s.thenStatement.expression.text;
      if (f.params.some(p => p[0] === name && p[1] === 'array')) {
        const vs = new Map(f.params.map(([n, t]) => [n, makeV(pure(q(n), t), true, false)]));
        return { condition: cond(expr(s.expression, vs, 'boolean', f)), param: name };
      }
    }
    if (f.node.body!.statements.length === 1 && ts.isReturnStatement(s) && s.expression && ts.isIdentifier(s.expression) && f.params.some(p => p[0] === s.expression!.getText(source) && p[1] === 'array')) return { condition: 'True', param: s.expression.text };
    return undefined;
  }
  function freshContract(f: Fn): string {
    const a = alias(f);
    return a ? `(fun out => (${a.condition} → out = ${q(a.param + 'L')}) ∧ (¬ (${a.condition}) → s.objs.size ≤ out))` : '(s.objs.size ≤ ·)';
  }
  function finish(v: V, c: PC): string {
    const f = c.f, result = `(${q(f.name)} ${f.params.map(([n]) => q(n)).join(' ')})`;
    const h = fresh('hmodel');
    const eq = `have ${h} : ${result} = ${coerce(v, f.result, f.node).code} := by\n  rw [${q(f.name)}] <;> simp only ${leanSimp([...c.hyps, '↓reduceDIte', '↓reduceIte'])}\n`;
    if (f.result === 'array') {
      const a = alias(f);
      const freshness = a ? `by\n${indent(`constructor\n` + `· intro h; ${v.loc === q(a.param + 'L') ? 'rfl' : `exfalso; ${arith(c)}`}\n· intro h; ${v.fresh ? `exact ${v.fresh}` : `exfalso; ${arith(c)}`}`)}` : v.fresh;
      return eq + `exact ${c.frame}.returnsNumbers (by rw [${h}]; exact ${dense(c, v)}) (${freshness})`;
    }
    return eq + `exact ${c.frame}.returnsScalar (by simp only [${h}])`;
  }
  function proof(ss: ts.Statement[], c: PC, done: (c: PC) => string): string {
    if (!ss.length) return done(c);
    return `as_aux_lemma =>\n${indent(proofCore(ss, c, done))}`;
  }
  function proofCore(ss: ts.Statement[], c: PC, done: (c: PC) => string): string {
    const [s, ...rest] = ss;
    if (!s) return done(c);
    const next = (c: PC) => proof(rest, c, done);
    if (ts.isReturnStatement(s) && s.expression) return `refine evalStmts_cons (evalStmt_labeled (evalLabeled_return ?_))\n${evaluate(s.expression, c.f.result, c, finish)}`;
    if (ts.isVariableStatement(s)) {
      const d = s.declarationList.declarations[0];
      if (ts.isIdentifier(d.name)) {
        const name = d.name.text, mutable = !!(s.declarationList.flags & ts.NodeFlags.Let);
        return `refine ${c.frame}.declIdent (by decide) rfl (by simp) (by simp) ?_\n${evaluate(d.initializer!, d.type ? typeOf(d.type) : undefined, c, (v, c1) => {
          const state = fresh('σ'), frame = fresh('hF'), kept = fresh('hk');
          const c2 = move(c1, state, frame, kept); c2.vars.set(name, { ...v, mutable, local: ts.isArrayLiteralExpression(d.initializer!) });
          return `refine ⟨${c1.frame}, ${v.type === 'array' ? `lt_of_obj? ${dense(c1, v)}` : 'trivial'}, ?_⟩\nintro ${state} ${frame} ${kept}\n${next(c2)}`;
        })}`;
      }
      if (ts.isArrayBindingPattern(d.name) && ts.isIdentifier(d.initializer!)) {
        const h = d.name.elements[0] as ts.BindingElement, t = d.name.elements[1] as ts.BindingElement;
        const a = c.vars.get(d.initializer.text)!;
        const loc = fresh('tailL'), state = fresh('σ'), frame = fresh('hF'), kept = fresh('hk'), hf = fresh('hf'), hd = fresh('hd'), hdt = fresh('hdt');
        const c1 = move(c, state, frame, kept);
        const hv = makeV(pure(`(${a.code}[0]'(by ${arith(c)}))`, 'number'), false, false);
        const tv: V = { ...makeV(pure(`(${a.code}.extract 1 ${a.code}.size)`, 'array'), false, true), loc, dense: hdt, fresh: `Nat.le_trans ${c.frame}.ext.objs_size ${hf}` };
        c1.vars.set(h.name.getText(source), hv); c1.vars.set(t.name.getText(source), tv); c1.arrays.push(tv);
        return `refine ${c.frame}.declHeadRest (v₀ := .number ${hv.code}) (by decide) rfl rfl (by simp) (by simp)\n  (${pureProof(d.initializer, c)}) ${dense(c, a)}.dense (by simp [show 0 < ${a.code}.size by ${arith(c)}]) ?_\nintro ${loc} ${state} ${frame} ${kept} ${hf} ${hd}\nhave ${hdt} := DenseNumbers.of_drop ${hd}\n${next(c1)}`;
      }
      return fail(d, 'no verification declaration rule');
    }
    if (ts.isIfStatement(s)) {
      const e = expr(s.expression, c.vars, 'boolean', c.f), h = fresh('h');
      const branch = (b: ts.Statement | undefined, c: PC) => b ? statementProof(b, c, next) : next(c);
      return `refine evalStmts_cons (evalStmt_labeled (evalLabeled_if ?_))\n${evaluate(s.expression, 'boolean', c, (_, c1) => `by_cases ${h} : ${cond(e)}\n· simp only [toBoolean, ${e.prop ? `decide_eq_true ${h}` : h}, ↓reduceIte]\n${indent(branch(s.thenStatement, { ...c1, hyps: [...c1.hyps, h] }))}\n· simp only [toBoolean, ${e.prop ? `decide_eq_false ${h}` : `Bool.eq_false_iff.mpr ${h}`}, Bool.false_eq_true, ↓reduceIte]\n${indent(branch(s.elseStatement, { ...c1, hyps: [...c1.hyps, h] }))}`)}`;
    }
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
        const arg = update.arguments[0], v = coerce(expr(arg, c.vars, 'number', c.f), 'number', arg);
        const hd = fresh('hd'), hdN = fresh('hdN'), ho = fresh('hother');
        c1.arrays = c.arrays.map(a => a.loc === old.loc ? { ...a, ...e, dense: hdN } : { ...a, dense: `(DenseNumbers.of_obj_eq (${ho} ${a.loc} (by have := lt_of_obj? ${dense(c, a)}; have := ${old.fresh}; ts_omega ${str(position(s))})) (${frame}.ext.intrinsics.trans ${c.frame}.ext.intrinsics.symm) ${a.dense})` });
        c1.vars.set(name, { ...old, ...e, dense: hdN });
        for (const [n, v] of c1.vars) if (v.type === 'array') c1.vars.set(n, c1.arrays.find(a => a.loc === v.loc)!);
        return `refine evalStmts_cons (${c.frame}.push (v := .number ${v.code}) (by simp [evalPure, ${c.frame}.var (x := ${str(name)}) rfl]) ${dense(c, old)}.dense (${old.fresh}) (${pureProof(arg, c)}) trivial (by ${arith(c)}) ?_)\nintro ${state} ${frame} ${hd} ${ho}\nhave ${hdN} : DenseNumbers ${state} ${old.loc} ${e.code} := DenseNumbers.of_dense ${hd} (by simp)\n${next(c1)}`;
      }
    }
    if (ts.isWhileStatement(s)) return loopProof(c.f.loops.find(l => l.node === s)!, c, next);
    return fail(s, 'no verification statement rule');
  }
  function statementProof(s: ts.Statement, c: PC, done: (c: PC) => string): string {
    if (ts.isBlock(s)) {
      if (s.statements.some(ts.isVariableStatement)) return fail(s, 'block-local declarations need a block frame rule');
      const state = fresh('σ'), frame = fresh('hF'), kept = fresh('hk');
      return `refine ${c.frame}.blockStmt rfl rfl ?_\nintro ${state} ${frame} ${kept}\n${proof([...s.statements], { ...move(c, state, frame, kept), env: `${c.state}.envs.size` }, c => `refine evalStmts_nil ?_\n${done(c)}`)}`;
    }
    const code = proofCore([s], c, c => `refine evalStmts_nil ?_\n${done(c)}`);
    return code.replace(/^refine evalStmts_cons \(evalStmt_labeled \((evalLabeled_\w+) \?_\)\)/, 'refine evalStmt_labeled ($1 ?_)');
  }
  function lexical(f: Fn): [string, boolean][] {
    return [...f.node.body!.statements].flatMap(s => {
      if (!ts.isVariableStatement(s)) return [];
      const mutable = !!(s.declarationList.flags & ts.NodeFlags.Let);
      const d = s.declarationList.declarations[0];
      return (ts.isIdentifier(d.name) ? [d.name.text] : (d.name as ts.ArrayBindingPattern).elements.map(e => (e as ts.BindingElement).name.getText(source))).map(n => [n, mutable] as [string, boolean]);
    });
  }
  const invariants: string[] = [];
  function bindings(c: PC, argsL: string): string {
    const b = (n: string, m: boolean) => `(${str(n)}, ⟨${c.vars.has(n) ? `some (${value(c.vars.get(n)!, c.vars.get(n)!.loc)})` : 'none'}, ${m}⟩)`;
    return `[("arguments", ⟨some (.object ${argsL}), false⟩), ${[...c.f.params.map(([n]) => b(n, true)), ...lexical(c.f).map(([n, m]) => b(n, m))].join(', ')}]`;
  }
  function loopProof(l: Loop, c: PC, next: (c: PC) => string): string {
    const changedArrays = l.changed.filter(n => c.vars.get(n)!.type === 'array');
    if (changedArrays.length !== 1 || l.changed.some(n => !['array', 'nat'].includes(c.vars.get(n)!.type))) return fail(l.node, 'loop simulation requires one fresh array accumulator and natural counters');
    const arr = changedArrays[0], initial = c.vars.get(arr)!;
    const invName = q(l.name + 'Inv'), state = fresh('τ'), frame = fresh('hF');
    const invVars = new Map(c.vars);
    for (const n of l.changed) invVars.set(n, { ...c.vars.get(n)!, code: q(n + '_loop'), dense: n === arr ? 'hacc' : '' });
    const cv: PC = { ...c, vars: invVars, state, frame, env: 's.envs.size', hyps: [], arrays: [] };
    cv.arrays = [...invVars].filter(([, v]) => v.type === 'array').map(([n, v]) => n === arr ? v : { ...v, dense: `(${q('h' + n)}.kept ${frame}.ext.kept)` });
    for (const [n, v] of cv.vars) if (v.type === 'array') cv.vars.set(n, cv.arrays.find(a => a.loc === v.loc)!);
    const start = loopMeasure(l, c.vars);
    const call = (vs: Vars) => `(${q(l.name)} ${l.params.map(n => vs.get(n)!.code).join(' ')})`;
    const entryVars = new Map([...c.vars].map(([name, v]) => [name, { ...v, code: q(name + '_entry'), loc: q(name + '_loc') }]));
    const currentVars = new Map(entryVars);
    for (const name of l.changed) currentVars.set(name, { ...entryVars.get(name)!, code: q(name + '_loop') });
    const invMeasure = loopMeasure(l, currentVars);
    const invBounds = l.counters.map(([i, a]) => `${currentVars.get(i)!.code} ≤ ${currentVars.get(a)!.code}.size`);
    const invCount = l.counters.map(([i]) => currentVars.get(i)!.code).join(' + ');
    const invArray = currentVars.get(arr)!;
    const terms = [`n = ${invMeasure}`, ...invBounds, `${invArray.code}.size ≤ ${invCount}`, `${call(currentVars)} = ${call(entryVars)}`, `Frame ctx ${bindings({ ...c, vars: currentVars }, 'argsL')} ctx.fenv ${state}`, `DenseNumbers ${state} ${invArray.loc} ${invArray.code}`, `ctx.s₀.objs.size ≤ ${invArray.loc}`];
    const invLocs = [...entryVars.values()].filter(v => v.type === 'array').map(v => v.loc);
    const invParams = [...entryVars.values()].map(v => `(${v.code} : ${typ(v.type)})`).join(' ');
    const I = `${invName} (Ctx.call s cl ${q(c.f.name + 'L')} .undefined) s.objs.size ${[...c.vars.values()].filter(v => v.type === 'array').map(v => v.loc).join(' ')} ${[...c.vars.values()].map(v => v.code).join(' ')}`;
    const witnesses = l.changed.map(n => `(${cv.vars.get(n)!.code} : ${typ(cv.vars.get(n)!.type)})`).join(' ');
    const initWitness = l.changed.map(n => c.vars.get(n)!.code).join(', ');
    const hbounds = l.counters.map((_, i) => 'hbound' + i);
    const destruct = [...l.changed.map(n => cv.vars.get(n)!.code), 'hnloop', ...hbounds, 'haccsize', 'hloop', frame, 'hacc', 'hfresh'];
    const test = expr(l.node.expression, cv.vars, 'boolean', c.f), hc = fresh('hcondition');
    const continuation = (c1: PC): string => {
      const nextM = loopMeasure(l, c1.vars);
      const witnesses = l.changed.map(n => c1.vars.get(n)!.code);
      return `have hstep : ${call(cv.vars)} = ${call(c1.vars)} := by\n  as_aux_lemma =>\n  rw [${q(l.name)}]\n  simp only ${leanSimp([...c1.hyps, 'and_self', 'true_and', 'and_true', '↓reduceDIte', '↓reduceIte'])}\n` +
        `have hframe : Frame (Ctx.call s cl ${q(c.f.name + 'L')} .undefined) ${bindings(c1, 's.objs.size')} s.envs.size ${c1.state} := by\n  as_aux_lemma =>\n  exact ${c1.frame}.top.congr (by simp [updateVars])\nchange ∃ m < n, (${I}) m ${c1.state}\nas_aux_lemma =>\nrefine ⟨${nextM}, by ${arith(c1)}, ${witnesses.join(', ')}, rfl, ${l.counters.map(() => `by ${arith(c1)}`).join(', ')}, by ${arith(c1)}, hstep.symm.trans hloop, hframe, ${dense(c1, c1.vars.get(arr)!)}, hfresh⟩`;

    };
    const hdone = fresh('hdone');
    const exit = `have ${hdone} : ${call(c.vars)} = ${tuple(l.changed.map(n => cv.vars.get(n)!.code))} := by\n  rw [← hloop, ${q(l.name)}]\n  simp only [${hc}, ↓reduceDIte, ↓reduceIte]\n${next({ ...cv, hyps: [...c.hyps, hc, hdone] })}`;
    invariants.push(at(l.node, `def ${invName} (ctx : Ctx) (argsL ${invLocs.join(' ')} : Loc) ${invParams} (n : Nat) (${state} : State) : Prop :=\n  ∃ ${witnesses}, ${terms.join(' ∧ ')}`));
    return `have hinit : (${I}) (${start}) ${c.state} := by\n  refine ⟨${initWitness}, rfl, ${l.counters.map(() => 'by simp').join(', ')}, by simp, rfl, ?_, ${dense(c, initial)}, ${initial.fresh}⟩\n  simpa [bodyVars, paramBindings, updateVars, ${q(c.f.name + 'Body_lexical')}, number_zero, number_one, number_two] using ${c.frame}\n` +
      `refine evalStmts_cons (evalStmt_labeled (evalLabeled_while (evalWhile_rule (${I}) ?_ _ ${c.state} hinit)))\nas_aux_lemma =>\nintro n ${state}\nclear hinit\nrintro ⟨${destruct.join(', ')}⟩\n` +
      evaluate(l.node.expression, 'boolean', cv, (_, c1) => `by_cases ${hc} : ${cond(test)}\n· simp only [toBoolean, decide_eq_true ${hc}, ↓reduceIte]\n${indent(`${l.counters.map((_, i) => `have htest${i} := ${hc}${l.counters.length === 1 ? '' : '.2'.repeat(i) + (i < l.counters.length - 1 ? '.1' : '')}`).join('\n')}\n${statementProof(l.node.statement, { ...c1, hyps: [hc] }, continuation)}`)}\n· simp only [toBoolean, decide_eq_false ${hc}, Bool.false_eq_true, ↓reduceIte]\n${indent(exit)}`);
  }
  function sizeProof(f: Fn): string[] {
    if (f.result !== 'array' || (!f.recursive && !f.loops.length)) return [];
    const rhs = f.params.filter(p => p[1] === 'array').map(([n]) => `${q(n)}.size`).join(' + ') + ` + ${f.size}`;
    if (f.loops.length) {
      const l = f.loops[0], arr = l.changed.find(n => l.vars.get(n)!.type === 'array')!;
      const proj = (name: string) => {
        const i = l.changed.indexOf(name), last = i === l.changed.length - 1;
        return 'p' + '.2'.repeat(last ? i - 1 : i) + (last ? '.2' : '.1');
      };
      const call = `(${q(l.name)} ${l.params.map(q).join(' ')})`;
      const lhs = `${proj(arr)}.size + ${l.counters.map(([i, a]) => `(${q(a)}.size - ${proj(i)})`).join(' + ')}`;
      const rhsLoop = `${q(arr)}.size + ${l.counters.map(([i, a]) => `(${q(a)}.size - ${q(i)})`).join(' + ')}`;
      return [at(l.node, `theorem ${q(l.name + '_conservation')} ${l.params.map(n => `(${q(n)} : ${typ(l.vars.get(n)!.type)})`).join(' ')} :\n    let p := ${call}\n    ${lhs} = ${rhsLoop} := by\n  fun_induction ${q(l.name)} ${l.params.map(q).join(' ')} <;> simp_all +zetaDelta <;> omega`),
        at(f.node, `theorem ${q(f.name + '_size')} ${f.params.map(([n, t]) => `(${q(n)} : ${typ(t)})`).join(' ')} :\n    (${q(f.name)} ${f.params.map(([n]) => q(n)).join(' ')}).size = ${rhs} := by\n  have h := ${q(l.name + '_conservation')} ${l.params.map(n => l.changed.includes(n) ? (n === arr ? '#[]' : '0') : q(n)).join(' ')}\n  simpa only [${q(f.name)}, Array.size_append, Array.size_extract, Array.size_empty, Nat.min_self, Nat.sub_zero, Nat.zero_add, Nat.add_zero] using h`)];
    }
    return [at(f.node, `theorem ${q(f.name + '_size')} ${f.params.map(([n, t]) => `(${q(n)} : ${typ(t)})`).join(' ')} :\n    (${q(f.name)} ${f.params.map(([n]) => q(n)).join(' ')}).size = ${rhs} := by\n  fun_induction ${q(f.name)} ${f.params.map(([n]) => q(n)).join(' ')} <;> simp_all +zetaDelta ${leanSimp([...order.slice(0, order.indexOf(f)).filter(g => g.result === 'array' && (g.recursive || g.loops.length)).map(g => q(g.name + '_size')), 'Array.size_extract'])} <;> omega`)];
  }
  function linkProof(f: Fn): string {
    serial = 0;
    const arrays = f.params.filter(p => p[1] === 'array'), scalars = f.params.filter(p => p[1] !== 'array');
    const locs = [...fns.keys()].map(n => q(n + 'L'));
    const argv = f.params.map(([n, t]) => value(pure(q(n), t), q(n + 'L'))).join(', ');
    const result = `(${q(f.name)} ${f.params.map(([n]) => q(n)).join(' ')})`;
    const post = f.result === 'array' ? `ReturnsNumbers s ${result} ${freshContract(f)}` : `ReturnsScalar s (${value(pure(result, f.result), '')})`;
    const vars: Vars = new Map(f.params.map(([n, t]) => [n, {
      ...makeV(pure(q(n), t), true, false), loc: q(n + 'L'), dense: `(${q('h' + n)}.kept hF.ext.kept)`, fresh: '',
    }]));
    const c: PC = { vars, arrays: [...vars.values()].filter(v => v.type === 'array'), frame: 'hF', state: 'σ', env: 's.envs.size', hyps: [], f };
    const valid = f.params.map(([n, t]) => t === 'array' ? `exact lt_of_obj? ${q('h' + n)}` : 'trivial');
    const cap = capacity(f);
    return at(f.node, `theorem ${q(f.name + '_link')} : ∀ (n : Nat) ${arrays.map(([n]) => `(${q(n)} : Array JS.Number)`).join(' ')},\n    ${arrays.map(([n]) => `${q(n)}.size`).join(' + ') || '0'} = n →\n    ∀ {s : State} {menv : EnvLoc} {${[...locs, ...arrays.map(([n]) => q(n + 'L'))].join(' ')} : Loc}\n      ${scalars.map(([n, t]) => `{${q(n)} : ${typ(t)}}`).join(' ')},\n    World s → ${q(envName)} s menv ${locs.join(' ')} →\n    ${arrays.map(([n]) => `DenseNumbers s ${q(n + 'L')} ${q(n)} →`).join(' ')}\n    ${cap ? cap + ' →' : ''}\n    Total (callFunction · (.object ${q(f.name + 'L')}) .undefined [${argv}]) (${post}) s := by\n  intro n\n${f.recursive ? '  induction n using Nat.strongRecOn with\n  | _ n ih =>\n' : ''}  intro ${[...arrays.map(([n]) => q(n)), 'hn', 's', 'menv', ...locs, ...arrays.map(([n]) => q(n + 'L')), ...scalars.map(([n]) => q(n)), 'hw', 'henv', ...arrays.map(([n]) => q('h' + n)), ...(cap ? ['hcapacity'] : [])].join(' ')}\n${arrays.map(([n]) => `  have hsize_${n} := ${q('h' + n)}.size_le hw`).join('\n')}\n  obtain ⟨o, cl, ho, hk, hcode, hcenv, hkind⟩ := henv.${q(f.name + 'Closure')}\n  refine callFunction_frame hw ho hk (${q(f.name + '_simple')} hcode hkind) trivial\n    (by\n      simp only [List.mem_cons, List.mem_nil_iff, or_false]\n      rintro a (${valid.map(() => 'rfl').join(' | ')})\n${valid.map(v => '      · ' + v).join('\n')}) fun σ hF => ?_\n${indent(proof([...f.node.body!.statements], c, () => fail(f.node, 'missing return')))}`);
  }
  function corollaries(f: Fn): string {
    const arrays = f.params.filter(p => p[1] === 'array'), scalars = f.params.filter(p => p[1] !== 'array'), locs = [...fns.keys()].map(n => q(n + 'L'));
    const result = `(${q(f.name)} ${f.params.map(([n]) => q(n)).join(' ')})`;
    const argv = f.params.map(([n, t]) => value(pure(q(n), t), q(n + 'L'))).join(', ');
    const cap = capacity(f);
    const post = f.result === 'array' ? `DenseNumbers s' out ${result} ∧ ${freshContract(f)} out` : `v = ${value(pure(result, f.result), '')}`;
    return at(f.node, `theorem ${q(f.name + '_call')} {s : State} {menv : EnvLoc}\n    {${[...locs, ...arrays.map(([n]) => q(n + 'L'))].join(' ')} : Loc}\n    ${[...arrays, ...scalars].map(([n, t]) => `{${q(n)} : ${typ(t)}}`).join(' ')}\n    (hw : World s) (henv : ${q(envName)} s menv ${locs.join(' ')})\n    ${arrays.map(([n]) => `(${q('h' + n)} : DenseNumbers s ${q(n + 'L')} ${q(n)})`).join(' ')}\n    ${cap ? `(hcapacity : ${cap})` : ''} :\n    ∃ k₀ ${f.result === 'array' ? 'out' : 'v'} s', (∀ k, k₀ ≤ k → run (callFunction k (.object ${q(f.name + 'L')}) .undefined [${argv}]) s =\n      (.ok ${f.result === 'array' ? '(.object out)' : 'v'}, s')) ∧\n      ${post} ∧ World s' ∧ Extends s s' := by\n  exact (${q(f.name + '_link')} _ ${arrays.map(([n]) => q(n)).join(' ')} rfl ${scalars.map(([n]) => `(${q(n)} := ${q(n)})`).join(' ')} hw henv ${arrays.map(([n]) => q('h' + n)).join(' ')} ${cap ? 'hcapacity' : ''}).${f.result === 'array' ? 'returnsNumbers' : 'returnsScalar'}`);
  }
  function emit(): string {
    const list = [...fns.values()], locs = list.map(f => q(f.name + 'L'));
    const fs = `[${list.map(f => `(${str(f.name)}, ${q(f.name + 'Fn')})`).join(', ')}]`;
    const math = source.text.includes('Math.floor');
    const commands = [`section`, `set_option linter.unusedSimpArgs false`, `set_option Elab.async false`, `open JS JS.Logic`, `open JSString (ofString)`, `import_js ${str(tr.file)}`, ...models];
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
      commands.push(...sizeProof(f), ...invariants.splice(0), link, corollaries(f));
    }
    commands.push(at(source, `theorem ${q(stem + '_module')} {s : State} (hw : World s) :\n    ∃ s', Converges (evalModule · ${q(stem)}.module) s (.ok s.envs.size, s') ∧ World s' ∧ Extends s s' ∧\n      ${q(envName)} s' s.envs.size ${list.map((_, i) => `(s.objs.size + ${2 * i})`).join(' ')} := by\n  obtain ⟨s', hc, hw', hx, hrec, hb⟩ := evalModule_functions (fs := ${fs}) hw ${q(stem + '_module_body')} (by decide) (by\n    intro p hp\n    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp\n    rcases hp with ${list.map(() => 'rfl').join(' | ')}\n${list.map(f => `    · exact ⟨_, _, _, _, ${q(f.name + 'Fn_eq')}⟩`).join('\n')})\n${list.map((_, i) => `  obtain ⟨h${i}, hc${i}⟩ := hb ${i} (by decide)`).join('\n')}\n${math ? '  obtain ⟨g, b, m, f, fo, hg, hgb, hbv, hf, hfo, hk⟩ := hw\'.mathFloor\n  have hglob : s.globalEnv < s.envs.size := by\n    obtain ⟨g\', _, _, _, hg\', _⟩ := hw.realm.math; exact lt_of_env? hg\'\n  have hmath : lookupVar s\' s.envs.size "Math" = some (.object m) := by\n    rw [lookupVar_outer hrec rfl rfl rfl hglob, ← hx.globalEnv, lookupVar_here hg hgb, hbv]\n' : ''}  exact ⟨s', hc, hw', hx, ⟨${[...list.map((_, i) => 'h' + i), ...list.map((_, i) => 'hc' + i), ...(math ? ['⟨m, f, fo, hmath, hf, hfo, hk⟩'] : [])].join(', ')}⟩⟩`));
    commands.push(`theorem ${q(stem + '_initial')} :\n    ∃ s', Converges (evalModule · ${q(stem)}.module) initialState (.ok initialState.envs.size, s') ∧ World s' ∧\n      ${q(envName)} s' initialState.envs.size ${list.map((_, i) => `(initialState.objs.size + ${2 * i})`).join(' ')} := by\n  obtain ⟨s', hc, hw, _, he⟩ := ${q(stem + '_module')} world_initialState\n  exact ⟨s', hc, hw, he⟩`);
    return `verify_commands\n${commands.join('\n\n')}\nend\nend_verify\n`;
  }
  return 'import JS.Verify\n\n' + emit();
}

if (process.argv[1] && import.meta.url === pathToFileURL(resolve(process.argv[1])).href) {
  try {
    if (process.argv.length !== 3) throw new Error('usage: node verify.ts FILE.ts');
    process.stdout.write(generate(process.argv[2]));
  } catch (e) {
    console.error(e instanceof Error ? e.message : String(e)); process.exitCode = 1;
  }
}
