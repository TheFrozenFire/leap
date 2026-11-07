import ts from 'typescript';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';
import { translateModule } from './ts2ast.ts';
import { numberBits } from './serialize.mjs';

/** The kind of a shallow value: an exact integer, a Number, a Boolean, an owned array of Numbers,
or an array read, which is a Number or `undefined`. */
type Kind = 'int' | 'num' | 'bool' | 'arr' | 'numU';
type VarKind = 'int' | 'num' | 'bool' | 'arr';
type Var = { name: string; kind: VarKind; param: boolean; node: ts.Node };
type Slot = { v: Var; mutable: boolean; init: boolean };
type Scope = Slot[];
/** A pure expression: its shallow value as a Lean term of type `Option α` in the state `s`, and
the proof of its `SimPure` judgment. */
type PE = { kind: Kind; model: string; proof: string };
/** A statement: its shallow model, the proof of its `Sim` judgment, and the scopes after it
completes normally. */
type SE = { model: string; proof: string; after: Scope[] };

const q = (s: string) => `«${s}»`;
const str = JSON.stringify;
const indent = (s: string, n = 2) => s.split('\n').map(l => l ? ' '.repeat(n) + l : l).join('\n');
const leanType: Record<VarKind, string> = { int: 'Int', num: 'JS.Number', bool: 'Bool', arr: 'Array JS.Number' };
const sval: Record<VarKind, string> = { int: '.int', num: '.num', bool: '.bool', arr: '.arr' };
const zero: Record<VarKind, string> = { int: '0', num: 'JS.Number.posZero', bool: 'false', arr: '#[]' };
const numberLit = (v: number) => `(⟨0x${numberBits(v)}⟩ : JS.Number)`;

/** Generates the shallow models and link proofs of a module. */
export function generate(file: string): string {
  const tr = translateModule(file);
  const { source } = tr;
  const fail: (node: ts.Node, message: string) => never = tr.fail;
  const position = (n: ts.Node) => {
    const p = source.getLineAndCharacterOfPosition(n.getStart(source));
    return `${tr.file}:${p.line + 1}:${p.character + 1}`;
  };
  const at = (n: ts.Node, code: string) => `ts_source ${str(position(n))} in\n${code}`;
  const out: string[] = [];
  const stem = tr.file.replace(/^.*\//, '').replace(/\.ts$/, '');
  out.push(`import_js ${str(tr.file)}`);
  let index = 0;
  for (const s of source.statements) {
    if (!ts.isFunctionDeclaration(s) || !s.name || !s.body) fail(s, 'verification requires named function declarations');
    out.push(fn(s, index++));
  }
  return `import JS.Shallow.Verify\n\nverify_commands\nsection\n\nset_option linter.unusedVariables false\n\nopen JS JS.Logic JS.Shallow\n\n${out.join('\n\n')}\nend\nend_verify\n`;

  function fn(f: ts.FunctionDeclaration, position: number): string {
    const name = f.name!.text;
    const vars = new Map<string, Var>();
    const declare = (n: ts.Identifier, kind: VarKind, param: boolean) => {
      const prior = vars.get(n.text);
      if (prior && (prior.param || param || prior.kind !== kind)) fail(n, `the variable ${n.text} is declared twice with different kinds`);
      if (n.text === 'arguments') fail(n, 'the name arguments is reserved');
      if (!prior) vars.set(n.text, { name: n.text, kind, param, node: n });
    };
    const typeKind = (t: ts.TypeNode | undefined, node: ts.Node): VarKind | undefined => {
      if (!t) return undefined;
      if (t.kind === ts.SyntaxKind.NumberKeyword) return 'num';
      if (t.kind === ts.SyntaxKind.BooleanKeyword) return 'bool';
      if (ts.isArrayTypeNode(t) && t.elementType.kind === ts.SyntaxKind.NumberKeyword) return 'arr';
      return fail(node, 'verification supports number, boolean and number[] variables');
    };
    /** The kind of a TypeScript type the checker infers. */
    const checkedKind = (ty: ts.Type, node: ts.Node): VarKind => {
      if (ty.flags & ts.TypeFlags.NumberLike) return 'num';
      if (ty.flags & ts.TypeFlags.BooleanLike) return 'bool';
      if (tr.checker.isArrayType(ty)) {
        const [el] = tr.checker.getTypeArguments(ty as ts.TypeReference);
        if (el && el.flags & ts.TypeFlags.NumberLike) return 'arr';
      }
      return fail(node, `verification supports number, boolean and number[] values, not ${tr.checker.typeToString(ty)}`);
    };
    for (const p of f.parameters) {
      if (!ts.isIdentifier(p.name) || !p.type || p.initializer || p.questionToken || p.dotDotDotToken) fail(p, 'verification requires identifier parameters with explicit types');
      declare(p.name, typeKind(p.type, p)!, true);
    }
    // Locals, and the kinds of numeric variables: an integer when it is used as an integer (an
    // index, an operand of a shift, or a definition of such a variable) or when all its
    // definitions are integers. Definitions of an integer that are not integers are converted.
    const defs = new Map<string, ts.Expression[]>();
    const intDemand = new Set<string>();
    const walk = (n: ts.Node) => {
      if (ts.isVariableDeclarationList(n)) {
        if (!(n.flags & (ts.NodeFlags.Let | ts.NodeFlags.Const))) fail(n, 'verification requires let or const declarations');
        for (const d of n.declarations) {
          if (!ts.isIdentifier(d.name) || !d.initializer) fail(d, 'verification requires initialized identifier declarations');
          const k = typeKind(d.type, d) ?? checkedKind(tr.checker.getTypeAtLocation(d.name), d);
          declare(d.name, k, false);
          defs.set(d.name.text, [...(defs.get(d.name.text) ?? []), d.initializer]);
        }
      }
      if (ts.isBinaryExpression(n) && ts.isIdentifier(n.left) && isAssign(n.operatorToken.kind)) {
        defs.set(n.left.text, [...(defs.get(n.left.text) ?? []), n.right]);
      }
      if (ts.isElementAccessExpression(n)) demandInt(n.argumentExpression);
      if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.GreaterThanGreaterThanToken) demandInt(n.left);
      ts.forEachChild(n, walk);
    };
    const demandInt = (e: ts.Expression): void => {
      e = strip(e);
      if (ts.isIdentifier(e)) intDemand.add(e.text);
      else if (ts.isBinaryExpression(e) && ['+', '-', '*'].includes(e.operatorToken.getText(source))) { demandInt(e.left); demandInt(e.right); }
      else if (ts.isPrefixUnaryExpression(e) || ts.isPostfixUnaryExpression(e)) { if (ts.isIdentifier(e.operand)) intDemand.add(e.operand.text); }
    };
    walk(f.body!);
    for (let size = -1; size !== intDemand.size;) {
      size = intDemand.size;
      for (const n of [...intDemand]) for (const d of defs.get(n) ?? []) demandInt(d);
    }
    for (const v of vars.values()) if (v.kind === 'num' && (!v.param || intDemand.has(v.name))) v.kind = 'int';
    for (let changed = true; changed;) {
      changed = false;
      for (const v of vars.values()) {
        if (v.kind !== 'int' || v.param || intDemand.has(v.name)) continue;
        if ((defs.get(v.name) ?? []).some(d => !intExpr(d))) { v.kind = 'num'; changed = true; }
      }
    }
    function intExpr(e: ts.Expression): boolean {
      e = strip(e);
      if (ts.isNumericLiteral(e)) return Number.isInteger(Number(e.text));
      if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(e.operand)) return Number.isInteger(Number(e.operand.text));
      if (ts.isIdentifier(e)) return vars.get(e.text)?.kind === 'int';
      if (ts.isPropertyAccessExpression(e) && e.name.text === 'length') return true;
      if (ts.isBinaryExpression(e)) {
        const op = e.operatorToken.getText(source);
        if (['+', '-', '*'].includes(op)) return intExpr(e.left) && intExpr(e.right);
        if (op === '>>') return true;
      }
      return false;
    }
    const all = [...vars.values()];
    const V = (n: string) => vars.get(n);
    const varLit = (v: Var) => `.${q(v.name)}`;
    const slotLit = (sl: Slot) => `⟨${varLit(sl.v)}, ${sl.mutable}, ${sl.init}⟩`;
    const scopeLit = (sc: Scope) => `[${sc.map(slotLit).join(', ')}]`;
    const scsLit = (scs: Scope[]) => `([${scs.map(scopeLit).join(', ')}] : List (Scope Var))`;
    const SCS = (scs: Scope[]) => `(σ := State) (scs := ${scsLit(scs)})`;
    const find = (scs: Scope[], n: ts.Identifier): Slot => {
      for (const sc of scs) for (const sl of sc) if (sl.v.name === n.text) {
        if (!sl.init) fail(n, `${n.text} is read before its initialization`);
        return sl;
      }
      return fail(n, `unknown variable ${n.text}`);
    };
    let fresh = 0;
    let usesMath = false;
    const nm = () => `x${fresh++}`;
    const getter = (v: Var) => `(fun (s : State) => s.${q(v.name)})`;
    const hget = '(fun _ => rfl)';

    // Pure expressions.
    function pure(e: ts.Expression, scs: Scope[]): PE {
      e = strip(e);
      const S = SCS(scs);
      if (ts.isNumericLiteral(e) || (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(e.operand))) {
        const v = ts.isNumericLiteral(e) ? Number(e.text) : -Number((e.operand as ts.NumericLiteral).text);
        if (ts.isPrefixUnaryExpression(e)) {
          if (!Number.isInteger(v) || v === 0) fail(e, 'negative literals are nonzero integers');
          return { kind: 'int', model: `some (${v} : Int)`, proof: `(pure_int_neg ${S} (${v}) (n := ${numberLit(-v)}) (by decide) (by decide))` };
        }
        if (Number.isInteger(v) && Math.abs(v) <= 2 ** 53) return { kind: 'int', model: `some (${v} : Int)`, proof: `(pure_int ${S} ${v} (n := ${numberLit(v)}) (by decide) (by decide))` };
        return { kind: 'num', model: `some ${numberLit(v)}`, proof: `(pure_num ${S} ${numberLit(v)})` };
      }
      if (e.kind === ts.SyntaxKind.TrueKeyword || e.kind === ts.SyntaxKind.FalseKeyword) {
        const b = e.kind === ts.SyntaxKind.TrueKeyword;
        return { kind: 'bool', model: `some ${b}`, proof: `(pure_bool ${S} ${b})` };
      }
      if (ts.isIdentifier(e)) {
        const sl = find(scs, e);
        if (sl.v.kind === 'arr') fail(e, 'an array is used as a value');
        return { kind: sl.v.kind, model: `some s.${q(sl.v.name)}`, proof: `(pure_var ${S} (sl := ${slotLit(sl)}) (by decide) rfl ${getter(sl.v)} ${hget})` };
      }
      if (ts.isPropertyAccessExpression(e) && e.name.text === 'length' && ts.isIdentifier(e.expression)) {
        const sl = find(scs, e.expression);
        if (sl.v.kind !== 'arr') fail(e, 'length of a non-array');
        return { kind: 'int', model: `some (len s.${q(sl.v.name)})`, proof: `(pure_length ${S} (sl := ${slotLit(sl)}) (by decide) rfl ${getter(sl.v)} ${hget})` };
      }
      if (ts.isElementAccessExpression(e) && ts.isIdentifier(e.expression)) {
        const sl = find(scs, e.expression);
        if (sl.v.kind !== 'arr') fail(e, 'indexing a non-array');
        const k = asInt(pure(e.argumentExpression, scs), e.argumentExpression);
        const x = nm();
        return { kind: 'numU', model: `(${k.model}).bind fun ${x} => read s.${q(sl.v.name)} ${x}`, proof: `(pure_index ${S} (sl := ${slotLit(sl)}) (by decide) rfl ${getter(sl.v)} ${hget} ${k.proof})` };
      }
      if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && ts.isIdentifier(e.expression.expression) &&
          e.expression.expression.text === 'Math') {
        const m = e.expression.name.text;
        usesMath = true;
        const g1: Record<string, [string, string]> = { floor: ['JS.Number.floor', 'mathP_floor'], round: ['JS.Number.round', 'mathP_round'], sqrt: ['JS.Number.sqrt', 'mathP_sqrt'] };
        if (m in g1 && e.arguments.length === 1) {
          const a = asNum(pure(e.arguments[0], scs), e.arguments[0]);
          const [g, h] = g1[m];
          const x = nm();
          return { kind: 'num', model: `(${a.model}).bind fun ${x} => some (${g} ${x})`, proof: `(pure_math1 hM (by decide) ${str(m)} (by decide) ${g} ${h} ${a.proof})` };
        }
        if (m === 'max' && e.arguments.length === 2) {
          const a = asNum(pure(e.arguments[0], scs), e.arguments[0]), b = asNum(pure(e.arguments[1], scs), e.arguments[1]);
          const x = nm(), y = nm();
          return { kind: 'num', model: `(${a.model}).bind fun ${x} => (${b.model}).bind fun ${y} => some (maxP ${x} ${y})`, proof: `(pure_math2 hM (by decide) "max" (by decide) maxP mathP_max ${a.proof} ${b.proof})` };
        }
        fail(e, `unsupported Math.${m}`);
      }
      if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) {
        const a = pure(e.operand, scs);
        if (a.kind !== 'bool') fail(e, 'negation of a non-Boolean');
        return { kind: 'bool', model: `(${a.model}).map (!·)`, proof: `(pure_not ${a.proof})` };
      }
      if (ts.isBinaryExpression(e)) {
        const op = e.operatorToken.getText(source);
        if (op === '&&' || op === '||') {
          const a = pure(e.left, scs), b = pure(e.right, scs);
          if (a.kind !== 'bool' || b.kind !== 'bool') fail(e, `${op} of non-Booleans`);
          const x = nm();
          return op === '&&'
            ? { kind: 'bool', model: `(${a.model}).bind fun ${x} => if ${x} then ${b.model} else some false`, proof: `(pure_and ${a.proof} ${b.proof})` }
            : { kind: 'bool', model: `(${a.model}).bind fun ${x} => if ${x} then some true else ${b.model}`, proof: `(pure_or ${a.proof} ${b.proof})` };
        }
        if (op === '>>') {
          if (!ts.isNumericLiteral(e.right) || e.right.text !== '1') fail(e, 'only shifts by 1 are supported');
          const a = asInt(pure(e.left, scs), e.left);
          return { kind: 'int', model: `(${a.model}).bind isar1`, proof: `(pure_isar1 ${a.proof} (n := ${numberLit(1)}) (by decide))` };
        }
        const a = pure(e.left, scs), b = pure(e.right, scs);
        const x = nm(), y = nm();
        const both = (r: string) => `(${a.model}).bind fun ${x} => (${b.model}).bind fun ${y} => ${r}`;
        if (['+', '-', '*'].includes(op) && a.kind === 'int' && b.kind === 'int') {
          const f = { '+': 'iadd', '-': 'isub', '*': 'imul' }[op]!;
          return { kind: 'int', model: both(`${f} ${x} ${y}`), proof: `(pure_${f} ${a.proof} ${b.proof})` };
        }
        if (['+', '-', '*', '/'].includes(op)) {
          numeric(a, e.left); numeric(b, e.right);
          const g = { '+': 'Number.add', '-': 'Number.sub', '*': 'Number.mul', '/': 'Number.div' }[op]!;
          const h = { '+': 'binaryQ_add', '-': 'binaryQ_sub', '*': 'binaryQ_mul', '/': 'binaryQ_div' }[op]!;
          const tag = { '+': 'add', '-': 'sub', '*': 'mul', '/': 'div' }[op]!;
          return { kind: 'num', model: both(`some (${g} (Numeric.toNum ${x}) (Numeric.toNum ${y}))`), proof: `(pure_narith ${a.proof} ${b.proof} .${tag} ${g} ${h} (by simp))` };
        }
        const cmp: Record<string, [string, string, string, string]> = {
          '<': ['lt', 'decide (X < Y)', 'binaryQ_lt_int', 'lt'], '>': ['gt', 'decide (Y < X)', 'binaryQ_gt_int', 'gt'],
          '<=': ['le', 'decide (X ≤ Y)', 'binaryQ_le_int', 'le'], '>=': ['ge', 'decide (Y ≤ X)', 'binaryQ_ge_int', 'ge'],
          '===': ['strictEq', 'decide (X = Y)', 'binaryQ_eq_int', ''], '!==': ['strictNe', 'decide (X ≠ Y)', 'binaryQ_ne_int', ''],
          '==': ['looseEq', 'decide (X = Y)', 'binaryQ_looseEq_int', ''], '!=': ['looseNe', 'decide (X ≠ Y)', 'binaryQ_looseNe_int', ''],
        };
        if (op in cmp) {
          const [tag, r, h, nop] = cmp[op];
          if (a.kind === 'int' && b.kind === 'int') {
            const rr = r.replace('X', 'a').replace('Y', 'b');
            return { kind: 'bool', model: both(`some (${r.replace('X', x).replace('Y', y)})`), proof: `(pure_icmp ${a.proof} ${b.proof} .${tag} (fun a b => ${rr}) ${h} (by simp))` };
          }
          if (nop) {
            numeric(a, e.left); numeric(b, e.right);
            const lhs = a.kind === 'int' ? toNum(a) : a, rhs = b.kind === 'int' ? toNum(b) : b;
            return { kind: 'bool', model: `(${lhs.model}).bind fun ${x} => (${rhs.model}).bind fun ${y} => some (${nop} (Numeric.toNum ${x}) (Numeric.toNum ${y}))`, proof: `(pure_ncmp ${lhs.proof} ${rhs.proof} .${tag} ${nop} binaryQ_${nop} (by simp))` };
          }
          const neg = op === '!==';
          if (op === '===' || op === '!==') {
            const lhs = a.kind === 'int' ? toNum(a) : a, rhs = b.kind === 'int' ? toNum(b) : b;
            if (lhs.kind === 'num' && rhs.kind === 'num') return { kind: 'bool', model: `(${lhs.model}).bind fun ${x} => (${rhs.model}).bind fun ${y} => some (eq ${x} ${y} != ${neg})`, proof: `(pure_neq ${lhs.proof} ${rhs.proof} ${neg})` };
            if (lhs.kind === 'numU' && rhs.kind === 'num') return { kind: 'bool', model: `(${lhs.model}).bind fun ${x} => (${rhs.model}).bind fun ${y} => some (eqU ${x} ${y} != ${neg})`, proof: `(pure_ueq ${lhs.proof} ${rhs.proof} ${neg})` };
          }
          fail(e, `unsupported operand kinds ${a.kind} and ${b.kind} of ${op}`);
        }
      }
      return fail(e, `unsupported expression ${ts.SyntaxKind[e.kind]}`);
    }
    function asInt(p: PE, n: ts.Node): PE {
      if (p.kind === 'num') return { kind: 'int', model: `(${p.model}).bind toIntP`, proof: `(pure_ofNum ${p.proof})` };
      if (p.kind !== 'int') fail(n, 'expected an integer');
      return p;
    }
    /** A value as a Number, for arithmetic and `Math`. */
    function asNum(p: PE, n: ts.Node): PE {
      if (p.kind === 'int') return toNum(p);
      if (p.kind === 'numU') return { kind: 'num', model: `(${p.model}).bind id`, proof: `(pure_defined ${p.proof})` };
      if (p.kind !== 'num') fail(n, 'expected a number');
      return p;
    }
    function numeric(p: PE, n: ts.Node) {
      if (p.kind === 'bool' || p.kind === 'arr') fail(n, 'expected a number');
    }
    function toNum(p: PE): PE {
      return { kind: 'num', model: `(${p.model}).map JS.Number.ofInt`, proof: `(pure_toNum ${p.proof})` };
    }
    /** A value of `number | null`. */
    function nullable(e: ts.Expression, scs: Scope[]): PE {
      e = strip(e);
      if (e.kind === ts.SyntaxKind.NullKeyword) return { kind: 'int', model: 'some none', proof: `(pure_null ${SCS(scs)})` };
      if (ts.isConditionalExpression(e)) {
        const c = pure(e.condition, scs);
        if (c.kind !== 'bool') fail(e.condition, 'a condition must be a Boolean');
        const a = nullable(e.whenTrue, scs), b = nullable(e.whenFalse, scs);
        const x = nm();
        return { kind: 'int', model: `(${c.model}).bind fun ${x} => if ${x} then ${a.model} else ${b.model}`, proof: `(pure_cond ${c.proof} ${a.proof} ${b.proof})` };
      }
      const v = stored(e, scs, result.kind as VarKind);
      if (result.kind !== 'int') fail(e, 'a nullable result is an integer or null');
      return { kind: 'int', model: `(${v.model}).map some`, proof: `(pure_some ${v.proof})` };
    }
    /** An expression stored in a variable of kind `k`. */
    function stored(e: ts.Expression, scs: Scope[], k: VarKind): PE {
      const p = pure(e, scs);
      if (p.kind === k) return p;
      if (k === 'num' && p.kind === 'numU') return { kind: 'num', model: `(${p.model}).bind id`, proof: `(pure_defined ${p.proof})` };
      if (k === 'num' && p.kind === 'int') return toNum(p);
      if (k === 'int' && p.kind === 'num') return { kind: 'int', model: `(${p.model}).bind toIntP`, proof: `(pure_ofNum ${p.proof})` };
      if (k === 'int' && p.kind === 'numU') return { kind: 'int', model: `((${p.model}).bind id).bind toIntP`, proof: `(pure_ofNum (pure_defined ${p.proof}))` };
      return fail(e, `a ${p.kind} value is stored in a ${k} variable`);
    }

    // Statements.
    const setter = (v: Var) => `set_${v.name}`;
    const hother = (v: Var) => `set_${v.name}_other`;
    const upd = (v: Var, x: string) => `{ s with ${q(v.name)} := ${x} }`;
    const noFn = '(by intro fn h; cases h) (by intro n c h; cases h)';

    function measure(n: ts.Node, cond: ts.Expression | undefined, scs: Scope[]): string {
      const tag = ts.getJSDocTags(n).find(t => t.tagName.text === 'decreases');
      const text = tag && typeof tag.comment === 'string' ? tag.comment : undefined;
      const intModel = (e: ts.Expression): string => {
        e = strip(e);
        if (ts.isNumericLiteral(e)) return `(${e.text} : Int)`;
        if (ts.isIdentifier(e)) { const v = V(e.text); if (v?.kind !== 'int') fail(e, 'a measure is an integer expression'); return `s.${q(e.text)}`; }
        if (ts.isPropertyAccessExpression(e) && e.name.text === 'length' && ts.isIdentifier(e.expression)) return `len s.${q(e.expression.text)}`;
        if (ts.isBinaryExpression(e) && ['+', '-', '*'].includes(e.operatorToken.getText(source))) return `(${intModel(e.left)} ${e.operatorToken.getText(source)} ${intModel(e.right)})`;
        return fail(e, 'unsupported measure expression');
      };
      if (text) {
        const m = ts.createSourceFile('m.ts', text, ts.ScriptTarget.ESNext, true);
        const st = m.statements[0];
        if (!st || !ts.isExpressionStatement(st)) fail(n, 'the @decreases tag needs an expression');
        return `(fun (s : State) => (${intModelIn(st.expression, m)}).toNat)`;
      }
      const conj = (e: ts.Expression): ts.Expression[] => {
        e = strip(e);
        return ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken ? [...conj(e.left), ...conj(e.right)] : [e];
      };
      for (const c of cond ? conj(cond) : []) {
        if (!ts.isBinaryExpression(c)) continue;
        const op = c.operatorToken.getText(source);
        const ok = (x: ts.Expression) => { try { intModel(x); return true; } catch { return false; } };
        if (!ok(c.left) || !ok(c.right)) continue;
        if (op === '<') return `(fun (s : State) => (${intModel(c.right)} - ${intModel(c.left)}).toNat)`;
        if (op === '<=') return `(fun (s : State) => (${intModel(c.right)} - ${intModel(c.left)} + 1).toNat)`;
        if (op === '>') return `(fun (s : State) => (${intModel(c.left)} - ${intModel(c.right)}).toNat)`;
        if (op === '>=') return `(fun (s : State) => (${intModel(c.left)} - ${intModel(c.right)} + 1).toNat)`;
      }
      return fail(n, 'cannot find a measure for this loop; add a @decreases tag');
      function intModelIn(e: ts.Expression, sf: ts.SourceFile): string {
        if (ts.isParenthesizedExpression(e)) return intModelIn(e.expression, sf);
        if (ts.isNumericLiteral(e)) return `(${e.text} : Int)`;
        if (ts.isIdentifier(e)) { const v = V(e.text); if (v?.kind !== 'int') fail(n, `the measure's ${e.text} is not an integer variable`); return `s.${q(e.text)}`; }
        if (ts.isPropertyAccessExpression(e) && e.name.text === 'length' && ts.isIdentifier(e.expression)) return `len s.${q(e.expression.text)}`;
        if (ts.isBinaryExpression(e) && ['+', '-', '*'].includes(e.operatorToken.getText(sf))) return `(${intModelIn(e.left, sf)} ${e.operatorToken.getText(sf)} ${intModelIn(e.right, sf)})`;
        return fail(n, 'unsupported @decreases expression');
      }
    }

    /** The effect of an expression statement. */
    function effect(e: ts.Expression, scs: Scope[]): { model: string; proof: string } {
      e = strip(e);
      const S = SCS(scs);
      if ((ts.isPostfixUnaryExpression(e) || ts.isPrefixUnaryExpression(e)) && ts.isIdentifier(e.operand) &&
          (e.operator === ts.SyntaxKind.PlusPlusToken || e.operator === ts.SyntaxKind.MinusMinusToken)) {
        const sl = find(scs, e.operand);
        if (sl.v.kind !== 'int') fail(e, 'update of a non-integer');
        if (!sl.mutable) fail(e, 'update of a constant');
        const inc = e.operator === ts.SyntaxKind.PlusPlusToken;
        const pre = ts.isPrefixUnaryExpression(e);
        const x = nm();
        return {
          model: `SM.step fun (s : State) => (${inc ? 'iadd' : 'isub'} s.${q(sl.v.name)} 1).map fun ${x} => ${upd(sl.v, x)}`,
          proof: `(eff_update ${S} (sl := ${slotLit(sl)}) (by decide) rfl rfl ${inc} ${pre} ${getter(sl.v)} ${hget} ${setter(sl.v)} (fun _ _ => rfl) ${hother(sl.v)})`,
        };
      }
      if (ts.isBinaryExpression(e) && isAssign(e.operatorToken.kind)) {
        const op = e.operatorToken.getText(source);
        if (ts.isIdentifier(e.left)) {
          const sl = find(scs, e.left);
          if (sl.v.kind === 'arr') fail(e, 'assignment to an array variable');
          if (!sl.mutable) fail(e, 'assignment to a constant');
          const x = nm();
          if (op === '=') {
            const v = stored(e.right, scs, sl.v.kind);
            return {
              model: `SM.step fun (s : State) => (${v.model}).map fun ${x} => ${upd(sl.v, x)}`,
              proof: `(eff_assign ${S} (sl := ${slotLit(sl)}) (by decide) rfl rfl ${v.proof} ${setter(sl.v)} (fun _ _ => rfl) ${hother(sl.v)} ${noFn})`,
            };
          }
          const bop = op.slice(0, -1);
          const virtual = ts.factory.createBinaryExpression(e.left, ts.factory.createToken(binaryToken(bop, e)), e.right);
          ts.setTextRange(virtual, e);
          (virtual as any).parent = e;
          const v = pureVirtual(e.left, bop, e.right, scs, sl.v.kind);
          return {
            model: `SM.step fun (s : State) => (${v.model}).map fun ${x} => ${upd(sl.v, x)}`,
            proof: `(eff_compound ${S} (sl := ${slotLit(sl)}) (by decide) rfl rfl ${v.proof} ${setter(sl.v)} (fun _ _ => rfl) ${hother(sl.v)})`,
          };
        }
        if (ts.isArrayLiteralExpression(e.left) && ts.isArrayLiteralExpression(e.right) && op === '=' &&
            e.left.elements.length === 2 && e.right.elements.length === 2) {
          const [t1, t2] = e.left.elements.map(strip);
          if (!ts.isElementAccessExpression(t1) || !ts.isElementAccessExpression(t2) || !ts.isIdentifier(t1.expression) ||
              !ts.isIdentifier(t2.expression) || t1.expression.text !== t2.expression.text) fail(e, 'destructuring assignment to two elements of one array');
          const sl = find(scs, t1.expression);
          if (sl.v.kind !== 'arr') fail(e, 'indexing a non-array');
          for (const k of [t1.argumentExpression, t2.argumentExpression]) if (!envOnlyTs(k)) fail(k, 'a swapped key reads only variables');
          const k1 = asInt(pure(t1.argumentExpression, scs), t1), k2 = asInt(pure(t2.argumentExpression, scs), t2);
          const v1 = stored(e.right.elements[0], scs, 'num'), v2 = stored(e.right.elements[1], scs, 'num');
          const [a, b, c, d, a1, a2] = [nm(), nm(), nm(), nm(), nm(), nm()];
          return {
            model: `SM.step fun (s : State) => (${v1.model}).bind fun ${a} => (${v2.model}).bind fun ${b} => (${k1.model}).bind fun ${c} => (${k2.model}).bind fun ${d} => (upd s.${q(sl.v.name)} ${c} ${a}).bind fun ${a1} => (upd ${a1} ${d} ${b}).map fun ${a2} => ${upd(sl.v, a2)}`,
            proof: `(eff_swap ${S} (sl := ${slotLit(sl)}) (by decide) rfl ${getter(sl.v)} ${hget} ${k1.proof} ${k2.proof} ${v1.proof} ${v2.proof} (by decide) (by decide) ${setter(sl.v)} (fun _ _ => rfl) ${hother(sl.v)})`,
          };
        }
        if (ts.isElementAccessExpression(e.left) && ts.isIdentifier(e.left.expression) && op === '=') {
          const sl = find(scs, e.left.expression);
          if (sl.v.kind !== 'arr') fail(e, 'indexing a non-array');
          const k = asInt(pure(e.left.argumentExpression, scs), e.left.argumentExpression);
          const v = stored(e.right, scs, 'num');
          const x = nm(), y = nm(), z = nm();
          return {
            model: `SM.step fun (s : State) => (${k.model}).bind fun ${x} => (${v.model}).bind fun ${y} => (upd s.${q(sl.v.name)} ${x} ${y}).map fun ${z} => ${upd(sl.v, z)}`,
            proof: `(eff_index_assign ${S} (sl := ${slotLit(sl)}) (by decide) rfl ${getter(sl.v)} ${hget} ${k.proof} ${v.proof} ${setter(sl.v)} (fun _ _ => rfl) ${hother(sl.v)})`,
          };
        }
      }
      return fail(e, `unsupported expression statement ${ts.SyntaxKind[e.kind]}`);
    }
    /** `x op e` for a compound assignment `x op= e`. */
    function pureVirtual(x: ts.Identifier, op: string, r: ts.Expression, scs: Scope[], k: VarKind): PE {
      const sl = find(scs, x);
      const a: PE = { kind: sl.v.kind, model: `some s.${q(sl.v.name)}`, proof: `(pure_var ${SCS(scs)} (sl := ${slotLit(sl)}) (by decide) rfl ${getter(sl.v)} ${hget})` };
      const b = pure(r, scs);
      const y = nm(), z = nm();
      if (['+', '-', '*'].includes(op) && a.kind === 'int' && b.kind === 'int') {
        const f = { '+': 'iadd', '-': 'isub', '*': 'imul' }[op]!;
        return { kind: 'int', model: `(${a.model}).bind fun ${y} => (${b.model}).bind fun ${z} => ${f} ${y} ${z}`, proof: `(pure_${f} ${a.proof} ${b.proof})` };
      }
      if (op === '>>' && a.kind === 'int' && ts.isNumericLiteral(r) && r.text === '1') {
        return { kind: 'int', model: `(${a.model}).bind isar1`, proof: `(pure_isar1 ${a.proof} (n := ${numberLit(1)}) (by decide))` };
      }
      if (['+', '-', '*', '/'].includes(op) && k === 'num') {
        const g = { '+': 'Number.add', '-': 'Number.sub', '*': 'Number.mul', '/': 'Number.div' }[op]!;
        const h = { '+': 'binaryQ_add', '-': 'binaryQ_sub', '*': 'binaryQ_mul', '/': 'binaryQ_div' }[op]!;
        const tag = { '+': 'add', '-': 'sub', '*': 'mul', '/': 'div' }[op]!;
        return { kind: 'num', model: `(${a.model}).bind fun ${y} => (${b.model}).bind fun ${z} => some (${g} (Numeric.toNum ${y}) (Numeric.toNum ${z}))`, proof: `(pure_narith ${a.proof} ${b.proof} .${tag} ${g} ${h} (by simp))` };
      }
      return fail(r, `unsupported compound assignment ${op}=`);
    }

    /** Lexical declarations of a statement list, as a scope of uninitialized slots. */
    function lexical(sts: readonly ts.Statement[]): Scope {
      const sc: Scope = [];
      for (const st of sts) {
        if (ts.isVariableStatement(st)) {
          const mutable = !!(st.declarationList.flags & ts.NodeFlags.Let);
          for (const d of st.declarationList.declarations) sc.push({ v: V((d.name as ts.Identifier).text)!, mutable, init: false });
        }
        if (ts.isFunctionDeclaration(st) || ts.isClassDeclaration(st)) fail(st, 'nested declarations are not supported');
      }
      return sc;
    }
    const initHead = (scs: Scope[], v: Var): Scope[] => [scs[0].map(sl => sl.v === v ? { ...sl, init: true } : sl), ...scs.slice(1)];
    /** `A` as a predicate on the scopes of abrupt completions: the innermost scope may differ. */
    const headA = (scs: Scope[]) => `(fun (x : List (Scope Var)) => ∃ sc', x = sc' :: ${scsLit(scs.slice(1))})`;

    /** The abrupt-completion predicate of a statement list and its proof from a statement's. */
    type ListA = { lit: (scs: Scope[]) => string; mono: string };
    const blockA: ListA = { lit: headA, mono: '(fun x h => ⟨_, h⟩)' };
    function stmts(sts: readonly ts.Statement[], scs: Scope[], A: ListA = blockA): SE {
      if (sts.length === 0) return { model: 'SM.skip', proof: `(sims_nil (σ := State) (Δ := Δ) (scs := ${scsLit(scs)}) _)`, after: scs };
      const [first, ...rest] = sts;
      const h = stmt(first, scs, A);
      const t = stmts(rest, h.after, A);
      return { model: `SM.seq\n${indent(`(${h.model})\n(${t.model})`)}`, proof: `(sims_cons (scs₁ := ${scsLit(h.after)})\n${indent(`${h.proof}\n${t.proof}`)})`, after: t.after };
    }
    /** A statement; in a list, `listA` is the list's abrupt-completion predicate. */
    function stmt(st: ts.Statement, scs: Scope[], listA?: ListA): SE {
      const S = SCS(scs);
      const mono = (p: string) => listA ? `(Sim.mono ${p} ${listA.mono})` : p;
      const A = listA ? listA.lit(scs) : `(· = ${scsLit(scs)})`;
      if (ts.isVariableStatement(st)) {
        const decls = st.declarationList.declarations;
        if (decls.length !== 1) fail(st, 'one declaration per statement is supported');
        const d = decls[0];
        const v = V((d.name as ts.Identifier).text)!;
        if (v.kind === 'arr') fail(d, 'array declarations are not supported yet');
        const sl = scs[0].find(sl => sl.v === v);
        if (!sl) fail(d, 'a declaration outside its scope');
        const e = stored(d.initializer!, scs, v.kind);
        const x = nm();
        const kind = st.declarationList.flags & ts.NodeFlags.Let ? '.let' : '.const';
        return {
          model: `SM.step fun (s : State) => (${e.model}).map fun ${x} => ${upd(v, x)}`,
          proof: `(sim_decl ${S.replace(`(scs := ${scsLit(scs)})`, `(scs := ${scsLit(scs.slice(1))})`)} (ρ := R) (kind := ${kind}) (by decide) (sc := ${scopeLit(scs[0])}) (sl := ${slotLit(sl!)}) (by decide) rfl\n  ${e.proof}\n  ${setter(v)} (fun _ _ => rfl) ${hother(v)} ${noFn} ${A})`,
          after: initHead(scs, v),
        };
      }
      if (ts.isExpressionStatement(st)) {
        const eff = effect(st.expression, scs);
        return { model: eff.model, proof: `(sim_expr (ρ := R) ${eff.proof} ${A})`, after: scs };
      }
      if (ts.isEmptyStatement(st)) return { model: 'SM.skip', proof: `(sim_empty (σ := State) (ρ := R) (Δ := Δ) (scs := ${scsLit(scs)}) ${A})`, after: scs };
      if (ts.isBlock(st)) {
        const sc = lexical(st.statements);
        const inner = [sc, ...scs];
        const b = stmts(st.statements, inner);
        if (b.after.length !== inner.length) fail(st, 'internal: scope mismatch');
        return {
          model: b.model,
          proof: mono(`(sim_block (σ := State) (ρ := R) (Δ := Δ) (scs := ${scsLit(scs)}) ${scopeLit(sc)} (by rfl) (by rfl) (by decide) (by decide) (scN := ${scopeLit(b.after[0])})\n${indent(b.proof)})`),
          after: scs,
        };
      }
      if (ts.isIfStatement(st)) {
        const c = pure(st.expression, scs);
        if (c.kind !== 'bool') fail(st.expression, 'a condition must be a Boolean');
        const t = stmt(st.thenStatement, scs);
        if (st.elseStatement) {
          const e = stmt(st.elseStatement, scs);
          return { model: `SM.ite (SM.lift fun (s : State) => ${c.model})\n${indent(`(${t.model})\n(${e.model})`)}`, proof: mono(`(sim_if ${c.proof}\n${indent(`${t.proof}\n${e.proof}`)})`), after: scs };
        }
        return { model: `SM.ite (SM.lift fun (s : State) => ${c.model})\n${indent(`(${t.model})\nSM.skip`)}`, proof: mono(`(sim_if_then ${c.proof}\n${indent(t.proof)})`), after: scs };
      }
      if (ts.isReturnStatement(st)) {
        if (!st.expression) fail(st, 'return without a value is not supported yet');
        const e = strip(st.expression);
        if (ts.isIdentifier(e) && V(e.text)?.kind === 'arr') {
          const sl = find(scs, e);
          if (result.kind !== 'arr') fail(st, 'the returned array does not match the result type');
          return { model: `SM.ret fun _ => some ${varLit(sl.v)}`, proof: mono(`(sim_return_arr ${S} (sl := ${slotLit(sl)}) (by decide) rfl (fun s => ⟨_, rfl⟩))`), after: scs };
        }
        if (result.nullable) {
          const v = nullable(e, scs);
          return { model: `SM.ret fun (s : State) => ${v.model}`, proof: mono(`(sim_return ${v.proof} id (by intro L a; cases a <;> rfl))`), after: scs };
        }
        const k = result.kind as VarKind;
        if (k === 'arr') fail(st, 'returning an array that is not a variable');
        const v = stored(e, scs, k);
        return { model: `SM.ret fun (s : State) => (${v.model}).map id`, proof: mono(`(sim_return ${v.proof} id (fun _ _ => rfl))`), after: scs };
      }
      if (ts.isBreakStatement(st) || ts.isContinueStatement(st)) {
        if (st.label) fail(st, 'labels are not supported yet');
        const brk = ts.isBreakStatement(st);
        return { model: brk ? 'SM.brk none' : 'SM.cont none', proof: mono(`(${brk ? 'sim_break' : 'sim_continue'} ${S} (ρ := R) (Δ := Δ) none)`), after: scs };
      }
      if (ts.isWhileStatement(st)) {
        const c = pure(st.expression, scs);
        if (c.kind !== 'bool') fail(st.expression, 'a condition must be a Boolean');
        const b = stmt(st.statement, scs);
        const mu = measure(st, st.expression, scs);
        return {
          model: `SM.whileLoop [] ${mu} (SM.lift fun (s : State) => ${c.model})\n${indent(`(${b.model})`)}`,
          proof: mono(`(sim_while ${c.proof}\n${indent(b.proof)}\n  ${mu})`),
          after: scs,
        };
      }
      if (ts.isForStatement(st)) {
        if (!st.condition || !st.incrementor) fail(st, 'for loops need a condition and an update');
        if (!st.initializer) {
          const c = pure(st.condition, scs);
          const u = effect(st.incrementor, scs);
          const b = stmt(st.statement, scs);
          const mu = measure(st, st.condition, scs);
          return {
            model: `SM.forLoop [] ${mu} (SM.lift fun (s : State) => ${c.model})\n${indent(`(${u.model})\n(${b.model})`)}`,
            proof: mono(`(sim_for ${c.proof}\n${indent(`${u.proof}\n${b.proof}`)}\n  ${mu})`),
            after: scs,
          };
        }
        const init = st.initializer;
        if (!ts.isVariableDeclarationList(init) || !(init.flags & ts.NodeFlags.Let) || init.declarations.length !== 1) fail(init, 'for loops declare one let variable');
        const d = init.declarations[0];
        const v = V((d.name as ts.Identifier).text)!;
        if (v.kind === 'arr') fail(d, 'an array loop variable');
        const j: Slot = { v, mutable: true, init: false };
        const jI: Slot = { v, mutable: true, init: true };
        const e = stored(d.initializer!, [[j], ...scs], v.kind);
        const inner = [[jI], ...scs];
        const c = pure(st.condition, inner);
        const u = effect(st.incrementor, inner);
        const b = stmt(st.statement, inner);
        const mu = measure(st, st.condition, inner);
        const x = nm();
        return {
          model: `SM.seq (SM.step fun (s : State) => (${e.model}).map fun ${x} => ${upd(v, x)})\n${indent(`(SM.forLoop [] ${mu} (SM.lift fun (s : State) => ${c.model})\n${indent(`(${u.model})\n(${b.model})`)})`)}`,
          proof: mono(`(sim_for_let (ρ := R) (scs := ${scsLit(scs)}) (j := ${slotLit(j)}) rfl rfl (by decide) (α := ${leanType[v.kind]})\n  ${e.proof}\n  ${setter(v)} (fun _ _ => rfl) ${hother(v)} ${noFn}\n  ${c.proof}\n  ${u.proof}\n${indent(b.proof)}\n  ${mu})`),
          after: scs,
        };
      }
      return fail(st, `unsupported statement ${ts.SyntaxKind[st.kind]}`);
    }

    // The result type.
    const resultType = f.type;
    const result: { kind: VarKind; nullable: boolean } = (() => {
      if (!resultType) {
        const ty = tr.checker.getSignatureFromDeclaration(f)!.getReturnType();
        if (ty.isUnion()) {
          const parts = ty.types.filter(u => !(u.flags & ts.TypeFlags.Null));
          if (parts.length !== 1 || parts.length === ty.types.length) fail(f, 'unions other than T | null are not supported');
          return { kind: checkedKind(parts[0], f), nullable: true };
        }
        return { kind: checkedKind(ty, f), nullable: false };
      }
      if (ts.isUnionTypeNode(resultType)) {
        const parts = resultType.types.filter(t => !(ts.isLiteralTypeNode(t) && t.literal.kind === ts.SyntaxKind.NullKeyword));
        if (parts.length !== 1 || parts.length === resultType.types.length) fail(resultType, 'unions other than T | null are not supported');
        return { kind: typeKind(parts[0], resultType)!, nullable: true };
      }
      return { kind: typeKind(resultType, f)!, nullable: false };
    })();
    // A numeric result is an integer when every returned value is one.
    if (result.kind === 'num') {
      const returns: ts.Expression[] = [];
      const leaves = (e: ts.Expression) => {
        e = strip(e);
        if (ts.isConditionalExpression(e)) { leaves(e.whenTrue); leaves(e.whenFalse); }
        else if (e.kind !== ts.SyntaxKind.NullKeyword) returns.push(e);
      };
      const collect = (n: ts.Node) => { if (ts.isReturnStatement(n) && n.expression) leaves(n.expression); ts.forEachChild(n, collect); };
      collect(f.body!);
      if (returns.length && returns.every(intExpr)) result.kind = 'int';
    }
    function resultScalar() { return leanType[result.kind]; }
    function returnedParam(): Var {
      const names = new Set<string>();
      const collect = (n: ts.Node) => { if (ts.isReturnStatement(n) && n.expression) { const e = strip(n.expression); if (ts.isIdentifier(e)) names.add(e.text); else fail(n, 'an array result is an array parameter'); } ts.forEachChild(n, collect); };
      collect(f.body!);
      const [n] = [...names];
      const v = n ? V(n) : undefined;
      if (names.size !== 1 || !v?.param) fail(f, 'an array result is one array parameter, returned by every return');
      return v!;
    }
    const R = result.kind === 'arr' ? 'Var' : result.nullable ? `(Option ${resultScalar()})` : resultScalar();

    // The function scope and the model.
    const params: Scope = f.parameters.map(p => ({ v: V((p.name as ts.Identifier).text)!, mutable: true, init: true }));
    const lex = lexical(f.body!.statements);
    const fnScope = [...params, ...lex];
    const fnA: ListA = { lit: () => `(FnA (ν := Var) ${scopeLit(params)})`, mono: '(fun x h => ⟨_, h, by decide⟩)' };
    const body = stmts(f.body!.statements, [fnScope], fnA);
    const fields = all.map(v => `  ${q(v.name)} : ${leanType[v.kind]}`).join('\n');
    const lines: string[] = [];
    lines.push(`namespace ${q(name)}`);
    lines.push(`\ninductive Var where\n${all.map(v => `  | ${q(v.name)}`).join('\n')}\n  deriving DecidableEq`);
    lines.push(`\ninstance : VarNames Var := ⟨fun\n${all.map(v => `  | .${q(v.name)} => ${str(v.name)}`).join('\n')}⟩`);
    lines.push(`\nstructure State where\n${fields}`);
    lines.push(`\ninstance : Vars State Var := ⟨fun s v => match v with\n${all.map(v => `  | .${q(v.name)} => ${sval[v.kind]} s.${q(v.name)}`).join('\n')}⟩`);
    for (const v of all) {
      lines.push(`\ndef set_${v.name} (s : State) (a : ${leanType[v.kind]}) : State := { s with ${q(v.name)} := a }`);
      lines.push(`theorem set_${v.name}_other (s : State) (a : ${leanType[v.kind]}) (y : Var) (hy : y ≠ .${q(v.name)}) :\n    Vars.val (set_${v.name} s a) y = Vars.val s y := by\n  cases y <;> first | rfl | exact absurd rfl hy`);
    }
    lines.push(`\nabbrev R := ${R}`);
    lines.push(`\n/-- The shallow model of the body of \`${name}\`. -/\ndef body : SM State R Unit :=\n${indent(body.model)}`);
    lines.push(`\ndef «fn» : JS.Function := match ${q(stem)}.module.body[${position}]? with\n  | some (JS.Stmt.funDecl _ f) => f\n  | _ => default`);
    lines.push(`\ndef stmts : List Stmt := match «fn» with | .mk _ _ _ b _ => b`);
    lines.push(`\ntheorem fn_eq : «fn» = .mk (some ${str(name)}) [${params.map(sl => `.ident ${str(sl.v.name)}`).join(', ')}] none stmts .normal := rfl`);
    const mathHyp = usesMath ? ' {mo : Loc} (hM : MathEnv Δ.s₀ Δ.menv Δ.realm mo)' : '';
    lines.push(`\nset_option maxHeartbeats 4000000 in\nset_option maxRecDepth 100000 in\ntheorem body_sim (Δ : Fn Var)${mathHyp} :\n    Sims (σ := State) Δ ${scsLit([fnScope])} stmts body ${scsLit(body.after)}\n      (FnA (ν := Var) ${scopeLit(params)}) :=\n${indent(body.proof)}`);
    lines.push(`\nend ${q(name)}`);
    // The model as a function of the arguments, and its link.
    const arrParams = params.filter(sl => sl.v.kind === 'arr');
    const resLean = result.kind === 'arr' ? 'Array JS.Number' : R;
    const outType = [resLean, ...arrParams.map(() => 'Array JS.Number')].join(' × ');
    const init = `⟨${all.map(v => v.param ? q(v.name) : zero[v.kind]).join(', ')}⟩`;
    const effects = arrParams.map(sl => `s.${q(sl.v.name)}`);
    const returnedArr = result.kind === 'arr' ? returnedParam() : undefined;
    const retTuple = (r: string) => `(${[r, ...effects].join(', ')})`;
    const okBranch = result.kind === 'arr' ? '' : '';
    const onRet = result.kind === 'arr'
      ? `(fun r s => if r = .${q(returnedArr!.name)} then some ${retTuple(`s.${q(returnedArr!.name)}`)} else none)`
      : `(fun r s => some ${retTuple('r')})`;
    lines.push(`\n/-- \`${name}\`: the returned value${arrParams.length ? ` and the final contents of ${arrParams.map(sl => `\`${sl.v.name}\``).join(', ')}` : ''}; \`none\` where the model is stuck. -/\ndef ${q(name)} ${params.map(sl => `(${q(sl.v.name)} : ${leanType[sl.v.kind]})`).join(' ')} : Option (${outType}) :=\n  runModel ${q(name)}.body ${init}\n    ${onRet}\n    (fun _ => none)`);
    // Hypotheses of the link theorem.
    const hyps: string[] = [];
    const args: string[] = [];
    for (const sl of params) {
      const x = q(sl.v.name);
      if (sl.v.kind === 'arr') {
        hyps.push(`{${x} : Array JS.Number} {${q(sl.v.name + 'L')} : Loc} (${q('h' + sl.v.name)} : DenseNumbers s ${q(sl.v.name + 'L')} ${x}) (${q('h' + sl.v.name + '_own')} : realm.objs.size ≤ ${q(sl.v.name + 'L')})`);
        args.push(`.object ${q(sl.v.name + 'L')}`);
      } else if (sl.v.kind === 'int') {
        hyps.push(`{${x} : Int} (${q('h' + sl.v.name)} : ${x}.natAbs ≤ 2^53)`);
        args.push(`.number (.ofInt ${x})`);
      } else {
        hyps.push(`{${x} : ${leanType[sl.v.kind]}}`);
        args.push(sl.v.kind === 'bool' ? `.bool ${x}` : `.number ${x}`);
      }
    }
    for (let a = 0; a < arrParams.length; a++) for (let b = a + 1; b < arrParams.length; b++)
      hyps.push(`(${q('h' + arrParams[a].v.name + '_' + arrParams[b].v.name)} : ${q(arrParams[a].v.name + 'L')} ≠ ${q(arrParams[b].v.name + 'L')})`);
    const intParams = params.filter(sl => sl.v.kind === 'int');
    const distinct: string[] = [];
    for (let a = 0; a < arrParams.length; a++) for (let b = a + 1; b < arrParams.length; b++) distinct.push(q('h' + arrParams[a].v.name + '_' + arrParams[b].v.name));
    const owned = `[${arrParams.map((sl, i) => `(${q(sl.v.name + 'L')}, r.${'2.'.repeat(i)}${i === arrParams.length - 1 ? '2' : '1'})`.replace(/\.$/, '')).join(', ')}]`;
    const component = (i: number) => i === 0 ? (arrParams.length ? 'r.1' : 'r') : `r${'.2'.repeat(i)}${i === arrParams.length ? '' : '.1'}`;
    const ownedList = `[${arrParams.map((sl, i) => `(${q(sl.v.name + 'L')}, ${component(i + 1)})`).join(', ')}]`;
    const retPred = result.kind === 'arr' ? `(fun v _ => v = .object ${q(returnedArr!.name + 'L')})`
      : `(fun v _ => v = RetEnc.renc (ν := ${q(name)}.Var) (fun _ => 0) ${component(0)})`;
    const Lfun = `(fun (v : ${q(name)}.Var) => match v with ${arrParams.map(sl => `| .${q(sl.v.name)} => ${q(sl.v.name + 'L')} `).join('')}| _ => 0)`;
    const pins = `([${arrParams.map(sl => `(.${q(sl.v.name)}, ${q(sl.v.name + 'L')})`).join(', ')}] : List (${q(name)}.Var × Loc))`;
    lines.push(`\nset_option maxRecDepth 100000 in\ntheorem ${q(name + '_link')} {s realm : State} {menv : EnvLoc} {fL : Loc}
    (hw : World s) (hrw : World realm) (hrx : Extends realm s) (hf : ClosureAt s fL ${q(name)}.fn menv)${usesMath ? '\n    {mo : Loc} (hmath : MathEnv s menv realm mo)' : ''}
    ${hyps.join('\n    ')}
    {r : ${outType}} (hm : ${q(name)} ${params.map(sl => q(sl.v.name)).join(' ')} = some r) :
    Total (callFunction · (.object fL) .undefined [${args.join(', ')}])
      (CallPost s realm ${ownedList} ${retPred}) s := by
  obtain ⟨o, cl, ho, hk, hcode, hcenv, hkind⟩ := hf
  rcases runModel_some hm with ⟨x, s', hb, hout⟩ | ⟨s', hb, hout⟩
  case inr => cases hout
  ${result.kind === 'arr' ? `by_cases hx : x = .${q(returnedArr!.name)}
  case neg => simp [hx] at hout
  subst hx
  simp only [↓reduceIte] at hout
  ` : ''}cases hout
  refine link_call (σ := ${q(name)}.State) (ρ := ${q(name)}.R) (s₀ := (${init} : ${q(name)}.State)) (L := ${Lfun}) (owned := (${pins}).map Prod.snd) (pins := ${pins})
    hw hrw hrx ho hk (${scopeLit(params)} : Scope ${q(name)}.Var) (${scopeLit(lex)} : Scope ${q(name)}.Var)
      ⟨hkind, ⟨_, _, by rw [hcode, ${q(name)}.fn_eq]; rfl⟩, by rfl, by rfl, by decide, by decide⟩
      (by decide) (by rfl) (by decide) (by decide) (by simp)
      (by intro sl hsl k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
          rcases hsl with ${params.map(() => 'rfl').join(' | ')} <;> cases hk${intParams.length ? ` <;> first ${intParams.map(sl => `| exact ${q('h' + sl.v.name)}`).join(' ')}` : ''})
      (by intro sl hsl a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
          rcases hsl with ${params.map(() => 'rfl').join(' | ')} <;> cases ha${arrParams.length ? ` <;> first ${arrParams.map(sl => `| exact ⟨${q('h' + sl.v.name)}, ${q('h' + sl.v.name + '_own')}, by simp⟩`).join(' ')}` : ''})
      (by intro x hx y hy a b ha hb hne; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
          rcases hx with ${params.map(() => 'rfl').join(' | ')} <;> rcases hy with ${params.map(() => 'rfl').join(' | ')} <;>
            first | exact absurd rfl hne | (cases ha; done) | (cases hb; done)${distinct.map(h => ` | exact ${h} | exact Ne.symm ${h}`).join('')})
      (${q(name)}.body_sim _${usesMath ? ' (hcenv ▸ hmath)' : ''}) (by rw [hb]; simp) ?_
  rw [hb]
  intro L sc st' hpre hr
  exact callPost_exit (params := (${scopeLit(params)} : Scope ${q(name)}.Var)) hr hpre
    (by intro p hp; simp at hp; ${arrParams.length ? `rcases hp with ${arrParams.map(() => 'rfl').join(' | ')} <;> first ${arrParams.map(sl => `| exact ⟨${slotLit(sl)}, by simp, rfl, rfl, _, rfl⟩`).join(' ')}` : 'cases hp'})
    ${result.kind === 'arr' ? `(by simp [RetEnc.renc, hr.pins (.${q(returnedArr!.name)}, ${q(returnedArr!.name + 'L')}) (by simp [fnCtx])])` : 'rfl'}`);
    return at(f, lines.join('\n'));
  }

  function isArrayInit(e: ts.Expression) { return ts.isArrayLiteralExpression(e) || ts.isNewExpression(e); }
  function isBool(e: ts.Expression) {
    e = strip(e);
    if (e.kind === ts.SyntaxKind.TrueKeyword || e.kind === ts.SyntaxKind.FalseKeyword) return true;
    return ts.isBinaryExpression(e) && ['<', '>', '<=', '>=', '===', '!==', '==', '!=', '&&', '||'].includes(e.operatorToken.getText(source));
  }
  function isAssign(k: ts.SyntaxKind) { return k >= ts.SyntaxKind.FirstAssignment && k <= ts.SyntaxKind.LastAssignment; }
  function binaryToken(op: string, n: ts.Node): ts.BinaryOperator {
    const m: Record<string, ts.BinaryOperator> = { '+': ts.SyntaxKind.PlusToken, '-': ts.SyntaxKind.MinusToken, '*': ts.SyntaxKind.AsteriskToken, '/': ts.SyntaxKind.SlashToken, '>>': ts.SyntaxKind.GreaterThanGreaterThanToken };
    return m[op] ?? fail(n, `unsupported compound assignment ${op}=`);
  }
}

/** Whether an expression reads only variables (`envOnly` in Lean). */
function envOnlyTs(e: ts.Expression): boolean {
  e = strip(e);
  if (ts.isIdentifier(e) || ts.isNumericLiteral(e) || e.kind === ts.SyntaxKind.TrueKeyword || e.kind === ts.SyntaxKind.FalseKeyword) return true;
  if (ts.isBinaryExpression(e)) return envOnlyTs(e.left) && envOnlyTs(e.right);
  if (ts.isPrefixUnaryExpression(e)) return envOnlyTs(e.operand);
  return false;
}

function strip(e: ts.Expression): ts.Expression {
  while (ts.isParenthesizedExpression(e) || ts.isAsExpression(e) || ts.isNonNullExpression(e) || ts.isSatisfiesExpression(e)) e = e.expression;
  return e;
}

if (import.meta.url === pathToFileURL(resolve(process.argv[1] ?? '')).href) {
  try {
    process.stdout.write(generate(process.argv[2]));
  } catch (e) {
    process.stderr.write(`${(e as Error).message}\n`);
    process.exit(1);
  }
}
