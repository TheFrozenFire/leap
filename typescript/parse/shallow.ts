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

type Result = { kind: VarKind | 'unit'; nullable: boolean };
/** A function: its signature, as its callers see it, and the emission of its model and link. */
type FnInfo = {
  name: string; params: Var[];
  /** Which parameters are arrays the function writes; their final contents are part of the
  model's result. */
  writes: boolean[];
  result: Result; recursive: boolean;
  /** The Lean type of the model's result. */
  outType: string;
  emit: () => string;
};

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
  const decls: ts.FunctionDeclaration[] = [];
  for (const s of source.statements) {
    if (!ts.isFunctionDeclaration(s) || !s.name || !s.body) fail(s, 'verification requires named function declarations');
    decls.push(s);
  }
  const fnNames = new Set(decls.map(d => d.name!.text));
  // Callees first; a function may call itself.
  const calls = new Map(decls.map(d => [d.name!.text, callees(d)]));
  const order: ts.FunctionDeclaration[] = [];
  const state = new Map<string, 'visiting' | 'done'>();
  const visit = (d: ts.FunctionDeclaration) => {
    const n = d.name!.text;
    if (state.get(n) === 'done') return;
    if (state.get(n) === 'visiting') fail(d, 'mutual recursion is not supported');
    state.set(n, 'visiting');
    for (const c of calls.get(n)!) if (c !== n) visit(decls.find(e => e.name!.text === c)!);
    state.set(n, 'done');
    order.push(d);
  };
  decls.forEach(visit);
  let moduleMath = false;
  const findMath = (n: ts.Node) => {
    if (ts.isPropertyAccessExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === 'Math') moduleMath = true;
    ts.forEachChild(n, findMath);
  };
  findMath(source);
  const fnLoc = (n: string) => q(n + '_fn');
  const env = q(stem + '_Env');
  const locNames = [...order.map(d => fnLoc(d.name!.text)), ...(moduleMath ? ['mo'] : [])];
  const locs = locNames.map(l => `(${l} : Loc)`).join(' ');
  const locsImplicit = locNames.map(l => `{${l} : Loc}`).join(' ');
  const locArgs = locNames.join(' ');
  const infos = new Map<string, FnInfo>();
  // The declarations of every function come first; the module environment refers to them.
  for (const d of decls) {
    const n = d.name!.text;
    const ps = d.parameters.map(p => p.name.getText(source));
    out.push(`namespace ${q(n)}\n\ndef «fn» : JS.Function := match ${q(stem)}.module.body[${decls.indexOf(d)}]? with\n  | some (JS.Stmt.funDecl _ f) => f\n  | _ => default\n\ndef stmts : List Stmt := match «fn» with | .mk _ _ _ b _ => b\n\ntheorem fn_eq : «fn» = .mk (some ${str(n)}) [${ps.map(x => `.ident ${str(x)}`).join(', ')}] none stmts .normal := rfl\n\nend ${q(n)}`);
  }
  const envFields = order.flatMap(d => {
    const n = d.name!.text;
    return [`  ${q(n + '_binding')} : lookupVar s menv ${str(n)} = some (.object ${fnLoc(n)})`, `  ${q(n + '_closure')} : ClosureAt s ${fnLoc(n)} ${q(n)}.fn menv`];
  });
  if (moduleMath) envFields.push('  math : MathEnv s menv realm mo');
  out.push(`/-- The module's functions and the realm values they read, from the closures' environment \`menv\`. -/\nstructure ${env} (s : State) (menv : EnvLoc) (realm : State) ${locs} : Prop where\n${envFields.join('\n')}`);
  out.push(`theorem ${env}.of_rep {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {L : ν → Loc} {Es : List EnvLoc} {scs : List (Scope ν)} {s : σ} {st : State} ${locsImplicit}
    (h : ${env} Δ.s₀ Δ.menv Δ.realm ${locArgs}) (hr : RepL Δ L Es scs s st)
    (hown : ∀ l' ∈ Δ.owned, ∀ o, Δ.s₀.obj? l' = some o → ∀ c, o.kind ≠ .closure c) :
    ${env} st Δ.menv Δ.realm ${locArgs} :=
  ⟨${[...order.flatMap(d => [`(hr.lookup_menv _).trans h.${q(d.name!.text + '_binding')}`, `hr.closureAt h.${q(d.name!.text + '_closure')} hown`]), ...(moduleMath ? ['hr.mathEnv h.math'] : [])].join(',\n    ')}⟩`);
  for (const d of order) out.push(fn(d).emit());
  return `import JS.Shallow.Verify\n\nverify_commands\nsection\n\nset_option linter.unusedVariables false\n\nopen JS JS.Logic JS.Shallow\n\n${out.join('\n\n')}\nend\nend_verify\n`;

  /** The module functions a declaration calls. */
  function callees(d: ts.FunctionDeclaration): Set<string> {
    const r = new Set<string>();
    const walk = (n: ts.Node) => {
      if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && decls.some(e => e.name!.text === (n.expression as ts.Identifier).text)) r.add(n.expression.text);
      ts.forEachChild(n, walk);
    };
    walk(d.body!);
    return r;
  }

  function fn(f: ts.FunctionDeclaration): FnInfo {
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
    const selfArgs: [number, ts.Expression][] = [];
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
      if ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && ts.isIdentifier(n.operand) &&
          (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)) intDemand.add(n.operand.text);
      if (ts.isCallExpression(n) && isModuleCall(n)) {
        const g = (n.expression as ts.Identifier).text;
        if (g === name) selfArgs.push(...n.arguments.map((a, i) => [i, a] as [number, ts.Expression]));
        else n.arguments.forEach((a, i) => { if (infos.get(g)!.params[i]?.kind === 'int') demandInt(a); });
      }
      ts.forEachChild(n, walk);
    };
    const demandInt = (e: ts.Expression): void => {
      e = strip(e);
      if (ts.isIdentifier(e)) intDemand.add(e.text);
      else if (ts.isBinaryExpression(e) && ['+', '-', '*'].includes(e.operatorToken.getText(source))) { demandInt(e.left); demandInt(e.right); }
      else if (ts.isPrefixUnaryExpression(e) || ts.isPostfixUnaryExpression(e)) { if (ts.isIdentifier(e.operand)) intDemand.add(e.operand.text); }
    };
    walk(f.body!);
    // The variables of `@decreases` measures are integers.
    const tagged = (n: ts.Node) => {
      const tag = ts.getJSDocTags(n).find(t => t.tagName.text === 'decreases');
      if (tag && typeof tag.comment === 'string') {
        const ids = (m: ts.Node) => { if (ts.isIdentifier(m) && !(ts.isPropertyAccessExpression(m.parent) && m.parent.name === m)) intDemand.add(m.text); ts.forEachChild(m, ids); };
        ids(ts.createSourceFile('m.ts', tag.comment, ts.ScriptTarget.ESNext, true));
      }
      ts.forEachChild(n, tagged);
    };
    tagged(f);
    for (let size = -1; size !== intDemand.size;) {
      size = intDemand.size;
      for (const n of [...intDemand]) for (const d of defs.get(n) ?? []) demandInt(d);
      for (const [i, a] of selfArgs) if (intDemand.has(f.parameters[i]?.name.getText(source))) demandInt(a);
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
      if (isModuleCall(e)) { const g = (e.expression as ts.Identifier).text; return g === name || infos.get(g)!.result.kind === 'int'; }
      if (ts.isConditionalExpression(e)) return intExpr(e.whenTrue) && intExpr(e.whenFalse);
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
        const g1: Record<string, [string, string]> = { floor: ['JS.Number.floor', 'mathP_floor'], round: ['JS.Number.round', 'mathP_round'], sqrt: ['JS.Number.sqrt', 'mathP_sqrt'] };
        if (m in g1 && e.arguments.length === 1) {
          const a = asNum(pure(e.arguments[0], scs), e.arguments[0]);
          const [g, h] = g1[m];
          const x = nm();
          return { kind: 'num', model: `(${a.model}).bind fun ${x} => some (${g} ${x})`, proof: `(pure_math1 henv.math (by decide) ${str(m)} (by decide) ${g} ${h} ${a.proof})` };
        }
        if (m === 'max' && e.arguments.length === 2) {
          const a = asNum(pure(e.arguments[0], scs), e.arguments[0]), b = asNum(pure(e.arguments[1], scs), e.arguments[1]);
          const x = nm(), y = nm();
          return { kind: 'num', model: `(${a.model}).bind fun ${x} => (${b.model}).bind fun ${y} => some (maxP ${x} ${y})`, proof: `(pure_math2 henv.math (by decide) "max" (by decide) maxP mathP_max ${a.proof} ${b.proof})` };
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
          if (op === '==' || op === '!=') {
            const rhs = b.kind === 'int' ? toNum(b) : b;
            if (a.kind === 'numU' && rhs.kind === 'num') return { kind: 'bool', model: `(${a.model}).bind fun ${x} => (${rhs.model}).bind fun ${y} => some (eqU ${x} ${y} != ${op === '!='})`, proof: `(pure_looseU ${a.proof} ${rhs.proof} ${op === '!='})` };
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

    /** A call of a module function, in `s`: the shallow value and state after it, and the proof
    of the premise of `simE_call` (or of `sim_call_stmt`, which keeps only the state). */
    function call(e: ts.CallExpression, scs: Scope[], stmt: boolean): { model: string; proof: string; info: FnInfo } {
      const g = (e.expression as ts.Identifier).text;
      const gi = infos.get(g)!;
      if (V(g)) fail(e, `the variable ${g} shadows the function`);
      if (e.arguments.length !== gi.params.length) fail(e, `${g} takes ${gi.params.length} arguments`);
      const binds: string[] = [], callArgs: string[] = [], evs: string[] = [], steps: string[] = [], specHyps: string[] = [];
      const arrs: { sl: Slot; written: boolean }[] = [];
      e.arguments.forEach((a, i) => {
        const p = gi.params[i];
        if (p.kind === 'arr') {
          const x = strip(a);
          if (!ts.isIdentifier(x)) fail(a, 'an array argument is a variable');
          const sl = find(scs, x);
          if (sl.v.kind !== 'arr') fail(a, 'expected an array');
          if (arrs.some(o => o.sl.v === sl.v)) fail(a, `the array ${x.text} is passed twice`);
          arrs.push({ sl, written: gi.writes[i] });
          callArgs.push(`s.${q(sl.v.name)}`);
          const h = `ha${arrs.length}`;
          steps.push(`have ${h} := hr.arrays ${varLit(sl.v)} ⟨${slotLit(sl)}, by decide, rfl, rfl⟩ _ rfl`);
          evs.push(`(evalP_arrVar hr (sl := ${slotLit(sl)}) (by decide) rfl rfl)`);
          specHyps.push(`${h}.1`, `${h}.2.1`);
        } else {
          const v = stored(a, scs, p.kind);
          const x = nm();
          binds.push(`(${v.model}).bind fun ${x} =>`);
          callArgs.push(x);
          steps.push(`obtain ⟨${x}, h${x}, hm⟩ := Option.bind_eq_some_iff.1 hm`, `have e${x} := ${v.proof} L E es s st ${x} hr h${x}`);
          evs.push(`e${x}.1`);
          if (p.kind === 'int') specHyps.push(`e${x}.2`);
        }
      });
      for (let a = 0; a < arrs.length; a++) for (let b = a + 1; b < arrs.length; b++)
        specHyps.push(`(hr.distinct ${varLit(arrs[a].sl.v)} ${varLit(arrs[b].sl.v)} ⟨${slotLit(arrs[a].sl)}, by decide, rfl, rfl⟩ ⟨${slotLit(arrs[b].sl)}, by decide, rfl, rfl⟩ _ _ rfl rfl (by decide))`);
      const effs = arrs.filter(a => a.written).map(a => a.sl);
      const comp = (i: number) => i === 0 ? (effs.length ? 'r.1' : 'r') : `r${'.2'.repeat(i)}${i === effs.length ? '' : '.1'}`;
      const s1 = effs.length ? `{ s with ${effs.map((sl, i) => `${q(sl.v.name)} := ${comp(i + 1)}`).join(', ')} }` : 's';
      const callee = g === name ? 'rec' : q(g);
      const model = `${binds.join(' ')} (${callee} ${callArgs.join(' ')}).map fun r => ${stmt ? s1 : `(${comp(0)}, ${s1})`}`.trim();
      const effList = `[${effs.map((sl, i) => `(${varLit(sl.v)}, ${comp(i + 1)})`).join(', ')}]`;
      const memList = '(by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with ' + effs.map(() => 'rfl').join(' | ');
      const hlive = effs.length ? `${memList} <;> first ${effs.map(sl => `| exact ⟨⟨${slotLit(sl)}, by decide, rfl, rfl⟩, _, rfl⟩`).join(' ')})` : '(by simp)';
      const hwr = effs.length ? `${memList} <;> simp [hwr])` : '(by simp)';
      const hval = effs.length ? `${memList} <;> rfl)` : '(by simp)';
      const spec = g === name ? `(hrec ${callArgs.map(() => '_').join(' ')} _ hcall)` : `(${q(g + '_link')} hcall)`;
      const hq = stmt ? '(fun _ _ _ h => h)' : gi.result.kind === 'unit' ? '(fun _ _ h h\' => ⟨h, trivial, h\'⟩)'
        : gi.result.nullable ? '(fun _ _ h h\' => ⟨h.1.trans (RetEnc.renc_optInt _ _), RetEnc.rok_optInt h.2, h\'⟩)' : '(fun _ _ h h\' => ⟨h.1, h.2, h\'⟩)';
      const proof = `(fun L E es s st ${stmt ? '' : 'a '}s' hr hm => by
  try dsimp only at hm
  ${steps.join('\n  ')}
  obtain ⟨r, hcall, hm⟩ := Option.map_eq_some_iff.1 hm
  cases hm
  have hc := ${env}.of_rep henv hr hown
  refine ⟨_, _, (hr.lookup_outer (x := ${str(g)}) (by decide) (by decide)).trans henv.${q(g + '_binding')},
    ${evs.reduceRight((acc, ev) => `evalPArgs_cons ${ev} (${acc})`, 'evalPArgs_nil')}, hc.${q(g + '_closure')}.callable, ?_⟩
  exact RepL.ofCall hr ${effList} ${hlive} ${hwr} ${hval}
    (by intro y hy; cases y <;> first | rfl | exact (hy (by simp)).elim) ${hq}
    (${spec} st ${arrs.map(a => `(L ${varLit(a.sl.v)})`).join(' ')} hr.world hr.realmWorld hr.realm hc ${specHyps.join(' ')}))`;
      return { model, proof, info: gi };
    }
    /** An expression that may call module functions, of kind `k`: its shallow value and state, and
    the proof of its `SimE` judgment. */
    function effE(e: ts.Expression, scs: Scope[], k: VarKind | 'unit', nullableResult: boolean): { model: string; proof: string } {
      e = strip(e);
      if (isModuleCall(e)) {
        const c = call(e, scs, false);
        if (c.info.result.kind !== k || c.info.result.nullable !== nullableResult) fail(e, `the result of ${c.info.name} does not have the expected type`);
        return { model: c.model, proof: `(simE_call (σ := State) (Δ := Δ) (scs := ${scsLit(scs)}) (g := ${str(c.info.name)}) ${c.proof})` };
      }
      if (ts.isConditionalExpression(e)) {
        const c = pure(e.condition, scs);
        if (c.kind !== 'bool') fail(e.condition, 'a condition must be a Boolean');
        const a = effE(e.whenTrue, scs, k, nullableResult), b = effE(e.whenFalse, scs, k, nullableResult);
        const x = nm();
        return { model: `(${c.model}).bind fun ${x} => if ${x} then ${a.model} else ${b.model}`, proof: `(simE_cond ${c.proof} ${a.proof} ${b.proof})` };
      }
      if (k === 'unit' || k === 'arr') fail(e, 'unsupported expression');
      const v = nullableResult ? nullable(e, scs) : stored(e, scs, k);
      return { model: `(${v.model}).map fun a => (a, s)`, proof: `(simE_pure ${v.proof})` };
    }
    function isModuleCall(e: ts.Expression): e is ts.CallExpression {
      return ts.isCallExpression(e) && ts.isIdentifier(e.expression) && fnNames.has(e.expression.text);
    }
    function hasModuleCall(n: ts.Node): boolean {
      let r = false;
      const w = (m: ts.Node) => { if (ts.isCallExpression(m) && isModuleCall(m)) r = true; ts.forEachChild(m, w); };
      w(n);
      return r;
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
            proof: `(eff_swap ${S} (sl := ${slotLit(sl)}) (by decide) rfl (by rw [hwr]; decide) ${getter(sl.v)} ${hget} ${k1.proof} ${k2.proof} ${v1.proof} ${v2.proof} (by decide) (by decide) ${setter(sl.v)} (fun _ _ => rfl) ${hother(sl.v)})`,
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
            proof: `(eff_index_assign ${S} (sl := ${slotLit(sl)}) (by decide) rfl (by rw [hwr]; decide) ${getter(sl.v)} ${hget} ${k.proof} ${v.proof} ${setter(sl.v)} (fun _ _ => rfl) ${hother(sl.v)})`,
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
    type ListA = { lit: (scs: Scope[]) => string; mono: (scs: Scope[]) => string };
    const blockA: ListA = { lit: headA, mono: scs => `(fun x (h : x = ${scsLit(scs)}) => ⟨_, h⟩)` };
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
      const mono = (p: string) => listA ? `(Sim.mono ${p} ${listA.mono(scs)})` : p;
      const A = listA ? listA.lit(scs) : `(· = ${scsLit(scs)})`;
      if (ts.isVariableStatement(st)) {
        const decls = st.declarationList.declarations;
        if (decls.length > 1) {
          const kind = st.declarationList.flags & ts.NodeFlags.Let ? '.let' : '.const';
          let cur = scs;
          const parts: { model: string; proof: string; v: Var }[] = [];
          for (const d of decls) {
            const v = V((d.name as ts.Identifier).text)!;
            if (v.kind === 'arr') fail(d, 'array declarations are not supported yet');
            if (hasModuleCall(d.initializer!)) fail(d, 'a call in a declaration list');
            const sl = cur[0].find(sl => sl.v === v)!;
            const e = stored(d.initializer!, cur, v.kind);
            parts.push({ model: e.model, proof: `(simDecls_cons (σ := State) (scs := ${scsLit(scs.slice(1))}) (kind := ${kind}) (by decide) (sc := ${scopeLit(cur[0])}) (sl := ${slotLit(sl)}) (by decide) rfl\n  ${e.proof}\n  ${setter(v)} (fun _ _ => rfl) ${hother(v)} ${noFn}`, v });
            cur = initHead(cur, v);
          }
          const model = parts.reduceRight((acc, p) => { const x = nm(); return `(${p.model}).bind fun ${x} => let s := ${setter(p.v)} s ${x}; ${acc}`; }, 'some s');
          const proof = parts.reduceRight((acc, p) => `${p.proof}\n  ${acc})`, `(simDecls_nil (σ := State) (Δ := Δ) (scs := ${scsLit(scs.slice(1))}) (kind := ${kind}) (sc := ${scopeLit(cur[0])}))`);
          return { model: `SM.step fun (s : State) => ${model}`, proof: `(sim_decls (ρ := R) ${proof}\n  ${A})`, after: cur };
        }
        const d = decls[0];
        const v = V((d.name as ts.Identifier).text)!;
        if (v.kind === 'arr') fail(d, 'array declarations are not supported yet');
        const sl = scs[0].find(sl => sl.v === v);
        if (!sl) fail(d, 'a declaration outside its scope');
        const kind = st.declarationList.flags & ts.NodeFlags.Let ? '.let' : '.const';
        const declS = S.replace(`(scs := ${scsLit(scs)})`, `(scs := ${scsLit(scs.slice(1))})`);
        if (hasModuleCall(d.initializer!)) {
          const c = effE(d.initializer!, scs, v.kind, false);
          return {
            model: `SM.step fun (s : State) => (${c.model}).map fun p => ${setter(v)} p.2 p.1`,
            proof: `(simE_decl ${declS} (ρ := R) (kind := ${kind}) (by decide) (sc := ${scopeLit(scs[0])}) (sl := ${slotLit(sl!)}) (by decide) rfl\n  ${c.proof}\n  ${setter(v)} (fun _ _ => rfl) ${hother(v)} ${noFn} ${A})`,
            after: initHead(scs, v),
          };
        }
        const e = stored(d.initializer!, scs, v.kind);
        const x = nm();
        return {
          model: `SM.step fun (s : State) => (${e.model}).map fun ${x} => ${upd(v, x)}`,
          proof: `(sim_decl ${declS} (ρ := R) (kind := ${kind}) (by decide) (sc := ${scopeLit(scs[0])}) (sl := ${slotLit(sl!)}) (by decide) rfl\n  ${e.proof}\n  ${setter(v)} (fun _ _ => rfl) ${hother(v)} ${noFn} ${A})`,
          after: initHead(scs, v),
        };
      }
      if (ts.isExpressionStatement(st)) {
        const ex = strip(st.expression);
        if (isModuleCall(ex)) {
          const c = call(ex, scs, true);
          return { model: `SM.step fun (s : State) => ${c.model}`, proof: `(sim_call_stmt (σ := State) (ρ := R) (Δ := Δ) (scs := ${scsLit(scs)}) (g := ${str(c.info.name)})\n${indent(c.proof)}\n  ${A})`, after: scs };
        }
        if (ts.isBinaryExpression(ex) && ex.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isIdentifier(ex.left) && hasModuleCall(ex.right)) {
          const sl = find(scs, ex.left);
          if (sl.v.kind === 'arr') fail(ex, 'assignment to an array variable');
          if (!sl.mutable) fail(ex, 'assignment to a constant');
          const c = effE(ex.right, scs, sl.v.kind, false);
          return {
            model: `SM.step fun (s : State) => (${c.model}).map fun p => ${setter(sl.v)} p.2 p.1`,
            proof: `(effE_assign ${S} (ρ := R) (sl := ${slotLit(sl)}) (by decide) rfl rfl ${c.proof} ${setter(sl.v)} (fun _ _ => rfl) ${hother(sl.v)} ${noFn} ${A})`,
            after: scs,
          };
        }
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
        if (result.kind === 'unit') {
          if (st.expression) fail(st, 'a function returning void returns no value');
          return { model: 'SM.ret fun _ => some ()', proof: mono(`(sim_return_unit (σ := State) (Δ := Δ) (scs := ${scsLit(scs)}))`), after: scs };
        }
        if (!st.expression) fail(st, 'a return without a value from a function with a result');
        const e = strip(st.expression);
        if (hasModuleCall(e)) {
          if (result.kind === 'arr') fail(e, 'an array result is an array parameter');
          const c = effE(e, scs, result.kind, result.nullable);
          const ok = result.nullable ? '(by intro a h; cases a <;> exact h)' : '(fun _ h => h)';
          return { model: `SM.retWith fun (s : State) => ${c.model}`, proof: mono(`(simE_return ${c.proof} ${result.nullable ? '(by intro L a; cases a <;> rfl)' : '(fun _ _ => rfl)'} ${ok})`), after: scs };
        }
        if (ts.isIdentifier(e) && V(e.text)?.kind === 'arr') {
          const sl = find(scs, e);
          if (result.kind !== 'arr') fail(st, 'the returned array does not match the result type');
          return { model: `SM.ret fun _ => some ${varLit(sl.v)}`, proof: mono(`(sim_return_arr ${S} (sl := ${slotLit(sl)}) (by decide) rfl (fun s => ⟨_, rfl⟩))`), after: scs };
        }
        if (result.nullable) {
          const v = nullable(e, scs);
          return { model: `SM.ret fun (s : State) => (${v.model}).map id`, proof: mono(`(sim_return ${v.proof} id (by intro L a; cases a <;> rfl) (by intro a h; cases a <;> exact h))`), after: scs };
        }
        const k = result.kind as VarKind;
        if (k === 'arr') fail(st, 'returning an array that is not a variable');
        const v = stored(e, scs, k);
        return { model: `SM.ret fun (s : State) => (${v.model}).map id`, proof: mono(`(sim_return ${v.proof} id (fun _ _ => rfl) (fun _ h => h))`), after: scs };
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
    const result: Result = (() => {
      if (resultType?.kind === ts.SyntaxKind.VoidKeyword) return { kind: 'unit', nullable: false };
      if (!resultType) {
        const ty = tr.checker.getSignatureFromDeclaration(f)!.getReturnType();
        if (ty.flags & ts.TypeFlags.Void) return { kind: 'unit', nullable: false };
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
    function returnedParam(): Var {
      const names = new Set<string>();
      const collect = (n: ts.Node) => { if (ts.isReturnStatement(n) && n.expression) { const e = strip(n.expression); if (ts.isIdentifier(e)) names.add(e.text); else fail(n, 'an array result is an array parameter'); } ts.forEachChild(n, collect); };
      collect(f.body!);
      const [n] = [...names];
      const v = n ? V(n) : undefined;
      if (names.size !== 1 || !v?.param) fail(f, 'an array result is one array parameter, returned by every return');
      return v!;
    }
    const scalar = result.kind === 'arr' || result.kind === 'unit' ? undefined : leanType[result.kind];
    const R = result.kind === 'arr' ? 'Var' : result.kind === 'unit' ? 'Unit' : result.nullable ? `(Option ${scalar})` : scalar!;
    const resLean = result.kind === 'arr' ? 'Array JS.Number' : R;

    // The arrays the function writes: its own writes, and the arrays it passes where a callee
    // writes, including itself.
    const written = new Set<string>();
    const selfCalls: [number, string][] = [];
    const scanW = (n: ts.Node) => {
      if (ts.isBinaryExpression(n) && isAssign(n.operatorToken.kind)) {
        const l = strip(n.left);
        const targets = ts.isArrayLiteralExpression(l) ? l.elements.map(x => strip(x as ts.Expression)) : [l];
        for (const x of targets) if (ts.isElementAccessExpression(x) && ts.isIdentifier(x.expression)) written.add(x.expression.text);
      }
      if (ts.isCallExpression(n) && isModuleCall(n)) {
        const g = (n.expression as ts.Identifier).text;
        n.arguments.forEach((a, i) => {
          const x = strip(a);
          if (!ts.isIdentifier(x)) return;
          if (g === name) selfCalls.push([i, x.text]);
          else if (infos.get(g)!.writes[i]) written.add(x.text);
        });
      }
      ts.forEachChild(n, scanW);
    };
    scanW(f.body!);
    for (let changed = true; changed;) {
      changed = false;
      for (const [i, x] of selfCalls) {
        const p = f.parameters[i];
        if (p && written.has(p.name.getText(source)) && !written.has(x)) { written.add(x); changed = true; }
      }
    }
    const params: Scope = f.parameters.map(p => ({ v: V((p.name as ts.Identifier).text)!, mutable: true, init: true }));
    const paramVars = params.map(sl => sl.v);
    const writes = paramVars.map(v => v.kind === 'arr' && written.has(v.name));
    const writable = all.filter(v => v.kind === 'arr' && written.has(v.name));
    const arrParams = params.filter(sl => sl.v.kind === 'arr');
    const effParams = params.filter((_, i) => writes[i]);
    const outType = [resLean, ...effParams.map(() => 'Array JS.Number')].join(' × ');
    const recursive = calls.get(name)!.has(name);
    let emitted = '';
    const info: FnInfo = { name, params: paramVars, writes, result, recursive, outType, emit: () => emitted };
    infos.set(name, info);
    // The measure of a recursive function, from its `@decreases` tag over its parameters.
    const measureOf = (): string => {
      const tag = ts.getJSDocTags(f).find(t => t.tagName.text === 'decreases');
      const text = tag && typeof tag.comment === 'string' ? tag.comment : fail(f, 'a recursive function needs a @decreases tag');
      const m = ts.createSourceFile('m.ts', text, ts.ScriptTarget.ESNext, true);
      const st = m.statements[0];
      if (!st || !ts.isExpressionStatement(st)) fail(f, 'the @decreases tag needs an expression');
      const render = (e: ts.Expression): string => {
        if (ts.isParenthesizedExpression(e)) return render(e.expression);
        if (ts.isNumericLiteral(e)) return `(${e.text} : Int)`;
        if (ts.isIdentifier(e)) { const v = V(e.text); if (!v?.param || v.kind !== 'int') fail(f, `the measure's ${e.text} is not an integer parameter`); return q(e.text); }
        if (ts.isPropertyAccessExpression(e) && e.name.text === 'length' && ts.isIdentifier(e.expression) && V(e.expression.text)?.param) return `len ${q(e.expression.text)}`;
        if (ts.isBinaryExpression(e) && ['+', '-', '*'].includes(e.operatorToken.getText(m))) return `(${render(e.left)} ${e.operatorToken.getText(m)} ${render(e.right)})`;
        return fail(f, 'unsupported @decreases expression');
      };
      return `(${render(st.expression)}).toNat`;
    };
    const measureBody = recursive ? measureOf() : '';

    // The function scope and the model.
    const lex = lexical(f.body!.statements);
    const fnScope = [...params, ...lex];
    const fnA: ListA = { lit: () => `(FnA (ν := Var) ${scopeLit(params)})`, mono: scs => `(fun x (h : x = ${scsLit(scs)}) => ⟨_, h, by decide⟩)` };
    const body = stmts(f.body!.statements, [fnScope], fnA);
    const fields = all.map(v => `  ${q(v.name)} : ${leanType[v.kind]}`).join('\n');
    const lines: string[] = [];
    const pBinders = params.map(sl => `(${q(sl.v.name)} : ${leanType[sl.v.kind]})`).join(' ');
    const pNames = params.map(sl => q(sl.v.name)).join(' ');
    const pPrimed = params.map(sl => q(sl.v.name + "'")).join(' ');
    const recType = `${params.map(sl => leanType[sl.v.kind]).join(' → ')} → Option (${outType})`;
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
    // What a call does when the model gives `r`.
    const component = (i: number) => i === 0 ? (effParams.length ? 'r.1' : 'r') : `r${'.2'.repeat(i)}${i === effParams.length ? '' : '.1'}`;
    const ownedList = `[${effParams.map((sl, i) => `(${q(sl.v.name + 'L')}, ${component(i + 1)})`).join(', ')}]`;
    const returnedArr = result.kind === 'arr' ? returnedParam() : undefined;
    const retPred = result.kind === 'arr' ? `(fun v _ => v = .object ${q(returnedArr!.name + 'L')})`
      : result.kind === 'unit' ? '(fun v _ => v = .undefined)'
      : `(fun v _ => v = RetEnc.renc (ν := Var) (fun _ => 0) ${component(0)} ∧ RetEnc.rok (ν := Var) ${component(0)})`;
    const specHyps: string[] = [], specHypNames: string[] = [], args: string[] = [];
    for (const sl of params) {
      const x = q(sl.v.name);
      if (sl.v.kind === 'arr') {
        specHyps.push(`DenseNumbers s ${q(sl.v.name + 'L')} ${x}`, `realm.objs.size ≤ ${q(sl.v.name + 'L')}`);
        specHypNames.push(q('h' + sl.v.name), q('h' + sl.v.name + '_own'));
        args.push(`.object ${q(sl.v.name + 'L')}`);
      } else if (sl.v.kind === 'int') {
        specHyps.push(`${x}.natAbs ≤ 2^53`);
        specHypNames.push(q('h' + sl.v.name));
        args.push(`.number (.ofInt ${x})`);
      } else args.push(sl.v.kind === 'bool' ? `.bool ${x}` : `.number ${x}`);
    }
    const distinct: string[] = [];
    for (let a = 0; a < arrParams.length; a++) for (let b = a + 1; b < arrParams.length; b++) {
      specHyps.push(`${q(arrParams[a].v.name + 'L')} ≠ ${q(arrParams[b].v.name + 'L')}`);
      distinct.push(q('h' + arrParams[a].v.name + '_' + arrParams[b].v.name));
    }
    specHypNames.push(...distinct);
    lines.push(`\n/-- A call of \`${name}\`, from a world with the module's environment, does what the model's
outcome \`r\` says: it returns the encoding of the result${effParams.length ? ` and leaves the final contents of ${effParams.map(sl => `\`${sl.v.name}\``).join(', ')}` : ''}. -/
def Spec (realm : JS.State) (menv : EnvLoc) ${locs} ${pBinders} (r : ${outType}) : Prop :=
  ∀ (s : JS.State) ${arrParams.map(sl => `(${q(sl.v.name + 'L')} : Loc)`).join(' ')}, World s → World realm → Extends realm s → ${env} s menv realm ${locArgs} →
    ${[...specHyps, ''].join(' → ')}Total (callFunction · (.object ${fnLoc(name)}) .undefined [${args.join(', ')}])
      (CallPost s realm ${ownedList} ${retPred}) s`);
    if (recursive) lines.push(`\ndef measure ${pBinders} : Nat := ${measureBody}`);
    lines.push(`\n/-- The shallow model of the body of \`${name}\`${recursive ? ', with `rec` for its recursive calls' : ''}. -/\ndef body${recursive ? ` (rec : ${recType})` : ''} : SM State R Unit :=\n${indent(body.model)}`);
    const recHyp = recursive ? `\n    {rec : ${recType}} (hrec : ∀ ${pBinders} (r : ${outType}), rec ${pNames} = some r → Spec Δ.realm Δ.menv ${locArgs} ${pNames} r)` : '';
    lines.push(`\nset_option maxHeartbeats 4000000 in\nset_option maxRecDepth 100000 in\ntheorem body_sim (Δ : Fn Var) ${locsImplicit} (henv : ${env} Δ.s₀ Δ.menv Δ.realm ${locArgs})
    (hown : ∀ l' ∈ Δ.owned, ∀ o, Δ.s₀.obj? l' = some o → ∀ c, o.kind ≠ .closure c)
    (hwr : Δ.writable = [${writable.map(varLit).join(', ')}])${recHyp} :
    Sims (σ := State) Δ ${scsLit([fnScope])} stmts ${recursive ? '(body rec)' : 'body'} ${scsLit(body.after)}
      (FnA (ν := Var) ${scopeLit(params)}) :=\n${indent(body.proof)}`);
    lines.push(`\nend ${q(name)}`);
    // The model as a function of the arguments, and its link.
    const init = `⟨${all.map(v => v.param ? q(v.name) : zero[v.kind]).join(', ')}⟩`;
    const effects = effParams.map(sl => `s.${q(sl.v.name)}`);
    const retTuple = (r: string) => `(${[r, ...effects].join(', ')})`;
    const onRet = result.kind === 'arr'
      ? `(fun r s => if r = .${q(returnedArr!.name)} then some ${retTuple(`s.${q(returnedArr!.name)}`)} else none)`
      : `(fun r s => some ${retTuple('r')})`;
    const onOk = result.kind === 'unit' ? `(fun s => some ${retTuple('()')})` : '(fun _ => none)';
    const recArg = `(fun ${pPrimed} => if _h : ${q(name)}.measure ${pPrimed} < ${q(name)}.measure ${pNames} then ${q(name)} ${pPrimed} else none)`;
    lines.push(`\n/-- \`${name}\`: the returned value${effParams.length ? ` and the final contents of ${effParams.map(sl => `\`${sl.v.name}\``).join(', ')}` : ''}; \`none\` where the model is stuck. -/\ndef ${q(name)} ${pBinders} : Option (${outType}) :=\n  runModel (${q(name)}.body${recursive ? ` ${recArg}` : ''}) ${init}\n    ${onRet}\n    ${onOk}${recursive ? `\ntermination_by ${q(name)}.measure ${pNames}\ndecreasing_by all_goals simp_wf; assumption` : ''}`);
    // The link: the hypotheses of `link_call` from those of `Spec`.
    const intParams = params.filter(sl => sl.v.kind === 'int');
    const Lfun = `(fun (v : ${q(name)}.Var) => match v with ${arrParams.map(sl => `| .${q(sl.v.name)} => ${q(sl.v.name + 'L')} `).join('')}${arrParams.length < all.length ? '| _ => 0' : ''})`;
    const pins = `([${arrParams.map(sl => `(.${q(sl.v.name)}, ${q(sl.v.name + 'L')})`).join(', ')}] : List (${q(name)}.Var × Loc))`;
    const wpins = `([${effParams.map(sl => `(.${q(sl.v.name)}, ${q(sl.v.name + 'L')})`).join(', ')}] : List (${q(name)}.Var × Loc))`;
    const hownProof = effParams.length
      ? `(by intro l' hl o' ho' c'; simp only [fnCtx, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with ${effParams.map(() => 'rfl').join(' | ')} <;> first ${effParams.map(sl => `| exact DenseNumbers.not_closure ${q('h' + sl.v.name)} ho' c'`).join(' ')})`
      : `(by intro l' hl; simp [fnCtx] at hl)`;
    const rec = recursive ? ` (rec := ${recArg})\n        (fun ${pPrimed} r' h => if hlt' : ${q(name)}.measure ${pPrimed} < ${q(name)}.measure ${pNames} then ih ${pPrimed} r' (by omega) (by simpa [hlt'] using h) else by simp [hlt'] at h)` : '';
    const hpins = effParams.length
      ? `(by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with ${effParams.map(() => 'rfl').join(' | ')} <;> first ${effParams.map(sl => `| exact ⟨${slotLit(sl)}, by simp, rfl, rfl, _, rfl⟩`).join(' ')})`
      : '(by simp)';
    const retProof = result.kind === 'arr' ? `(by simp [RetEnc.renc, hr.pins (.${q(returnedArr!.name)}, ${q(returnedArr!.name + 'L')}) (by simp [fnCtx])])`
      : result.kind === 'unit' ? 'rfl' : '⟨rfl, hok⟩';
    const exit = `callPost_exit (params := (${scopeLit(params)} : Scope ${q(name)}.Var)) (wpins := ${wpins})`;
    const proof = `intro s ${arrParams.map(sl => q(sl.v.name + 'L')).join(' ')} hw hrw hrx henv ${specHypNames.join(' ')}
obtain ⟨o, cl, ho, hk, hcode, hcenv, hkind⟩ := henv.${q(name + '_closure')}
subst hcenv
refine link_run (σ := ${q(name)}.State) (ρ := ${q(name)}.R) (s₀ := (${init} : ${q(name)}.State)) (L := ${Lfun})
    (owned := (${wpins}).map Prod.snd) (pins := ${pins}) (writable := [${writable.map(v => `.${q(v.name)}`).join(', ')}])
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
    (${q(name)}.body_sim _ henv ${hownProof} rfl${rec}) hm ?_ ?_
· intro x s' hout L sc st' hpre hr hok
  ${result.kind === 'arr' ? `by_cases hx : x = .${q(returnedArr!.name)}
  case neg => simp [hx] at hout
  subst hx
  simp only [↓reduceIte] at hout
  ` : ''}cases hout
  exact ${exit} hr hpre (by simp) ${hpins} ${retProof}
· intro s' hout${result.kind === 'unit' ? ` L st' hr
  cases hout
  exact ${exit} hr (by decide) (by simp) ${hpins} rfl` : `
  cases hout`}`;
    const specArgs = `${q(name)}.Spec realm menv ${locArgs} ${pNames} r`;
    if (recursive) {
      lines.push(`\nset_option maxRecDepth 100000 in\ntheorem ${q(name + '_link_lt')} {realm : State} {menv : EnvLoc} ${locsImplicit} (n : Nat) :
    ∀ ${pBinders} (r : ${outType}), ${q(name)}.measure ${pNames} < n → ${q(name)} ${pNames} = some r → ${specArgs} := by
  induction n with
  | zero => intro ${pNames} r h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro ${pNames} r hlt hm
    rw [${q(name)}] at hm
${indent(proof, 4)}`);
      lines.push(`\ntheorem ${q(name + '_link')} {realm : State} {menv : EnvLoc} ${locsImplicit} ${pBinders.replace(/\(/g, '{').replace(/\)/g, '}')} {r : ${outType}}
    (hm : ${q(name)} ${pNames} = some r) : ${specArgs} :=
  ${q(name + '_link_lt')} _ ${pNames} r (Nat.lt_succ_self _) hm`);
    } else {
      lines.push(`\nset_option maxRecDepth 100000 in\ntheorem ${q(name + '_link')} {realm : State} {menv : EnvLoc} ${locsImplicit} ${pBinders.replace(/\(/g, '{').replace(/\)/g, '}')} {r : ${outType}}
    (hm : ${q(name)} ${pNames} = some r) : ${specArgs} := by
${indent(proof, 2)}`);
    }
    emitted = at(f, lines.join('\n'));
    return info;
  }

  function isAssign(k: ts.SyntaxKind) { return k >= ts.SyntaxKind.FirstAssignment && k <= ts.SyntaxKind.LastAssignment; }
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
