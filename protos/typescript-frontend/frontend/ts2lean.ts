// Translates a TypeScript module of the supported subset into Lean declarations.
// Usage: node ts2lean.ts FILE.ts NAMESPACE
// Prints Lean commands on stdout; on input outside the subset or a TypeScript
// type error, prints `file:line:col: message` on stderr and exits 1.
import ts from "typescript";

type LType =
  | { tag: "number" }
  | { tag: "nat" } // array lengths and indices: exact non-negative integers
  | { tag: "boolean" }
  | { tag: "array"; elem: LType };

interface LExpr {
  code: string;
  type: LType;
  // For booleans that are decidable propositions in Lean, the proposition, so that `if`
  // can name it as a hypothesis in the form proofs use.
  prop?: string;
}

interface FnSig {
  lean: string;
  params: LType[];
  result: LType;
}

class Unsupported extends Error {}

const [file, namespace] = process.argv.slice(2);
if (!file || !namespace) {
  console.error("usage: node ts2lean.ts FILE.ts NAMESPACE");
  process.exit(2);
}

const program = ts.createProgram([file], { strict: true, noEmit: true, target: ts.ScriptTarget.ES2022 });
const source = program.getSourceFile(file)!;

function where(node: ts.Node): string {
  const { line, character } = source.getLineAndCharacterOfPosition(node.getStart(source));
  return `${file}:${line + 1}:${character + 1}`;
}

function fail(node: ts.Node, message: string): never {
  throw new Unsupported(`${where(node)}: ${message}`);
}

const quote = (name: string) => `«${name}»`;
const leanName = (name: string) => `${quote(namespace)}.${quote(name)}`;

function leanType(t: LType): string {
  switch (t.tag) {
    case "number": return "TsFrontend.JSNumber";
    case "nat": return "Nat";
    case "boolean": return "Bool";
    case "array": return `(Array ${leanType(t.elem)})`;
  }
}

function sameType(a: LType, b: LType): boolean {
  if (a.tag === "array" && b.tag === "array") return sameType(a.elem, b.elem);
  return a.tag === b.tag;
}

function show(t: LType): string {
  return t.tag === "array" ? `${show(t.elem)}[]` : t.tag;
}

function typeOf(node: ts.TypeNode): LType {
  if (node.kind === ts.SyntaxKind.NumberKeyword) return { tag: "number" };
  if (node.kind === ts.SyntaxKind.BooleanKeyword) return { tag: "boolean" };
  if (ts.isArrayTypeNode(node)) return { tag: "array", elem: typeOf(node.elementType) };
  return fail(node, `type '${node.getText(source)}' is not supported`);
}

// The exact value of a finite double, as a Lean rational.
function exactRational(value: number): string {
  const bits = new DataView(new ArrayBuffer(8));
  bits.setFloat64(0, Math.abs(value));
  const raw = bits.getBigUint64(0);
  const exponent = Number((raw >> 52n) & 0x7ffn);
  const fraction = raw & ((1n << 52n) - 1n);
  let mantissa = exponent === 0 ? fraction : fraction | (1n << 52n);
  let power = (exponent === 0 ? 1 : exponent) - 1075;
  if (value < 0) mantissa = -mantissa;
  if (power >= 0) return `(${mantissa * (1n << BigInt(power))} : Rat)`;
  return `(mkRat (${mantissa}) ${1n << BigInt(-power)})`;
}

// Converts an expression to the expected type where the subset allows it.
function coerce(e: LExpr, expected: LType, node: ts.Node): string {
  if (sameType(e.type, expected)) return e.code;
  if (e.type.tag === "nat" && expected.tag === "number") return `(TsFrontend.JSNumber.ofNat ${e.code})`;
  return fail(node, `expected ${show(expected)}, found ${show(e.type)}`);
}

interface Scope {
  vars: Map<string, LType>;
  fns: Map<string, FnSig>;
  self: { name: string; sig: FnSig; recursive: boolean };
  hyps: number;
}

function bind(scope: Scope, name: string, type: LType): Scope {
  return { ...scope, vars: new Map(scope.vars).set(name, type) };
}

function freshHyp(scope: Scope): string {
  scope.hyps += 1;
  return `h_${scope.hyps}`;
}

function expr(node: ts.Expression, scope: Scope, expected?: LType): LExpr {
  if (ts.isParenthesizedExpression(node)) return expr(node.expression, scope, expected);
  if (ts.isNumericLiteral(node)) {
    const value = Number(node.text);
    if (Number.isInteger(value) && expected?.tag !== "number") return { code: `${value}`, type: { tag: "nat" } };
    return { code: `(TsFrontend.JSNumber.finite ${exactRational(value)})`, type: { tag: "number" } };
  }
  if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(node.operand)) {
    return { code: `(TsFrontend.JSNumber.finite ${exactRational(-Number(node.operand.text))})`, type: { tag: "number" } };
  }
  if (node.kind === ts.SyntaxKind.TrueKeyword) return { code: "true", type: { tag: "boolean" } };
  if (node.kind === ts.SyntaxKind.FalseKeyword) return { code: "false", type: { tag: "boolean" } };
  if (ts.isIdentifier(node)) {
    const type = scope.vars.get(node.text);
    if (type) return { code: quote(node.text), type };
    if (node.text === "NaN") return { code: "TsFrontend.JSNumber.nan", type: { tag: "number" } };
    if (node.text === "Infinity") return { code: "TsFrontend.JSNumber.posInf", type: { tag: "number" } };
    return fail(node, `'${node.text}' is not supported here`);
  }
  if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.ExclamationToken) {
    const operand = expr(node.operand, scope);
    if (operand.type.tag !== "boolean") fail(node.operand, `expected a boolean, found ${show(operand.type)}`);
    return { code: `(! ${operand.code})`, type: { tag: "boolean" }, prop: `¬${condition(operand)}` };
  }
  if (ts.isBinaryExpression(node)) return binary(node, scope);
  if (ts.isConditionalExpression(node)) {
    const cond = condition(expr(node.condition, scope));
    const h = freshHyp(scope);
    const yes = expr(node.whenTrue, scope, expected);
    const no = expr(node.whenFalse, scope, expected ?? yes.type);
    const type = expected ?? yes.type;
    return {
      code: `(if ${h} : ${cond} then ${coerce(yes, type, node.whenTrue)} else ${coerce(no, type, node.whenFalse)})`,
      type,
    };
  }
  if (ts.isCallExpression(node)) return call(node, scope);
  if (ts.isArrayLiteralExpression(node)) return arrayLiteral(node, scope, expected);
  if (ts.isPropertyAccessExpression(node) && node.name.text === "length") {
    const target = expr(node.expression, scope);
    if (target.type.tag !== "array") fail(node, "'.length' is supported on arrays only");
    return { code: `${target.code}.size`, type: { tag: "nat" } };
  }
  if (ts.isElementAccessExpression(node)) {
    const target = expr(node.expression, scope);
    if (target.type.tag !== "array") fail(node, "indexing is supported on arrays only");
    const index = expr(node.argumentExpression, scope, { tag: "nat" });
    if (index.type.tag !== "nat") fail(node.argumentExpression, "array indices must be lengths or integer literals");
    return { code: `${target.code}[${index.code}]'(by ts_bound ${JSON.stringify(where(node))})`, type: target.type.elem };
  }
  return fail(node, `expression '${node.getText(source)}' is not supported`);
}

// The proposition a boolean expression asserts, for `if h : … then … else …`.
function condition(e: LExpr): string {
  if (e.type.tag !== "boolean") throw new Error("condition of a non-boolean");
  return e.prop ? `(${e.prop})` : `${e.code} = true`;
}

function boolExpr(node: ts.Expression, scope: Scope): string {
  const e = expr(node, scope);
  if (e.type.tag !== "boolean") fail(node, `expected a boolean, found ${show(e.type)}`);
  return e.code;
}

function binary(node: ts.BinaryExpression, scope: Scope): LExpr {
  const op = node.operatorToken.kind;
  const bool = (code: string): LExpr => ({ code, type: { tag: "boolean" } });
  if (op === ts.SyntaxKind.AmpersandAmpersandToken) return bool(`(${boolExpr(node.left, scope)} && ${boolExpr(node.right, scope)})`);
  if (op === ts.SyntaxKind.BarBarToken) return bool(`(${boolExpr(node.left, scope)} || ${boolExpr(node.right, scope)})`);
  const comparisons: Partial<Record<ts.SyntaxKind, [string, boolean]>> = {
    [ts.SyntaxKind.LessThanEqualsToken]: ["le", false],
    [ts.SyntaxKind.LessThanToken]: ["lt", false],
    [ts.SyntaxKind.GreaterThanEqualsToken]: ["le", true],
    [ts.SyntaxKind.GreaterThanToken]: ["lt", true],
    [ts.SyntaxKind.EqualsEqualsEqualsToken]: ["strictEq", false],
  };
  const negated = op === ts.SyntaxKind.ExclamationEqualsEqualsToken;
  const comparison = negated ? (["strictEq", false] as [string, boolean]) : comparisons[op];
  if (!comparison) return fail(node.operatorToken, `operator '${node.operatorToken.getText(source)}' is not supported`);
  const [name, swap] = comparison;
  let left = expr(node.left, scope);
  let right = expr(node.right, scope, left.type);
  if (left.type.tag === "nat" && right.type.tag !== "nat") left = expr(node.left, scope, right.type);
  if (swap) [left, right] = [right, left];
  let code: string;
  let prop: string | undefined;
  if (left.type.tag === "nat" && right.type.tag === "nat") {
    const natOps: Record<string, string> = { le: "≤", lt: "<", strictEq: "=" };
    prop = `${left.code} ${natOps[name]} ${right.code}`;
    code = `(decide (${prop}))`;
  } else if (left.type.tag === "boolean" && right.type.tag === "boolean" && name === "strictEq") {
    code = `(${left.code} == ${right.code})`;
  } else {
    const number: LType = { tag: "number" };
    code = `(TsFrontend.JSNumber.${name} ${coerce(left, number, node.left)} ${coerce(right, number, node.right)})`;
  }
  if (negated) return { code: `(! ${code})`, type: { tag: "boolean" }, prop: prop && `¬(${prop})` };
  return { code, type: { tag: "boolean" }, prop };
}

function call(node: ts.CallExpression, scope: Scope): LExpr {
  if (!ts.isIdentifier(node.expression)) return fail(node.expression, "only calls to functions of this module are supported");
  const name = node.expression.text;
  if (name === scope.self.name) scope.self.recursive = true;
  const sig = name === scope.self.name ? scope.self.sig : scope.fns.get(name);
  if (!sig) return fail(node.expression, `'${name}' is not a function declared earlier in this module`);
  if (node.arguments.length !== sig.params.length) fail(node, `'${name}' takes ${sig.params.length} arguments`);
  const args = node.arguments.map((arg, i) => coerce(expr(arg, scope, sig.params[i]), sig.params[i], arg));
  return { code: `(${sig.lean} ${args.join(" ")})`, type: sig.result };
}

function arrayLiteral(node: ts.ArrayLiteralExpression, scope: Scope, expected?: LType): LExpr {
  const parts: string[] = [];
  let type = expected;
  for (const element of node.elements) {
    if (ts.isSpreadElement(element)) {
      const spread = expr(element.expression, scope, type);
      if (spread.type.tag !== "array") fail(element, "only arrays can be spread");
      type ??= spread.type;
      parts.push(coerce(spread, type, element));
    } else {
      const elem = type?.tag === "array" ? type.elem : undefined;
      const e = expr(element, scope, elem);
      type ??= { tag: "array", elem: e.type };
      if (type.tag !== "array") fail(element, "expected an array");
      parts.push(`#[${coerce(e, type.elem, element)}]`);
    }
  }
  if (!type) return fail(node, "the element type of this array is unknown");
  if (parts.length === 0) return { code: `(#[] : ${leanType(type)})`, type };
  return { code: `(${parts.join(" ++ ")} : ${leanType(type)})`, type };
}

function alwaysReturns(stmt: ts.Statement): boolean {
  if (ts.isReturnStatement(stmt)) return true;
  if (ts.isBlock(stmt)) return stmt.statements.some(alwaysReturns);
  if (ts.isIfStatement(stmt)) return !!stmt.elseStatement && alwaysReturns(stmt.thenStatement) && alwaysReturns(stmt.elseStatement);
  return false;
}

const statementsOf = (stmt: ts.Statement): readonly ts.Statement[] => (ts.isBlock(stmt) ? stmt.statements : [stmt]);

// Translates a statement list that ends by returning into one Lean term.
function block(stmts: readonly ts.Statement[], scope: Scope, at: ts.Node): string {
  const [stmt, ...rest] = stmts;
  if (!stmt) return fail(at, "the function may finish without returning a value");
  const result = scope.self.sig.result;
  if (ts.isReturnStatement(stmt)) {
    if (rest.length > 0) fail(rest[0], "unreachable code");
    if (!stmt.expression) fail(stmt, "a value must be returned");
    return coerce(expr(stmt.expression, scope, result), result, stmt.expression);
  }
  if (ts.isVariableStatement(stmt)) {
    if (!(stmt.declarationList.flags & ts.NodeFlags.Const)) fail(stmt, "only 'const' declarations are supported");
    let code = "";
    let inner = scope;
    for (const decl of stmt.declarationList.declarations) {
      if (!decl.initializer) fail(decl, "a 'const' declaration needs an initializer");
      const declared = decl.type ? typeOf(decl.type) : undefined;
      const value = expr(decl.initializer, inner, declared);
      if (ts.isIdentifier(decl.name)) {
        const type = declared ?? value.type;
        code += `let ${quote(decl.name.text)} := ${coerce(value, type, decl.initializer)}\n  `;
        inner = bind(inner, decl.name.text, type);
      } else if (ts.isArrayBindingPattern(decl.name)) {
        if (value.type.tag !== "array") fail(decl.initializer, "only arrays can be destructured");
        const arrayType = value.type;
        let array = value.code;
        if (!ts.isIdentifier(decl.initializer)) {
          array = quote(`array_${inner.hyps}`);
          code += `let ${array} := ${value.code}\n  `;
        }
        decl.name.elements.forEach((element, index) => {
          if (ts.isOmittedExpression(element)) return;
          if (!ts.isIdentifier(element.name) || element.initializer) fail(element, "only plain names can be destructured");
          if (element.dotDotDotToken) {
            code += `let ${quote(element.name.text)} := ${array}.extract ${index} ${array}.size\n  `;
            inner = bind(inner, element.name.text, arrayType);
          } else {
            code += `let ${quote(element.name.text)} := ${array}[${index}]'(by ts_bound ${JSON.stringify(where(element))})\n  `;
            inner = bind(inner, element.name.text, arrayType.elem);
          }
        });
      } else {
        fail(decl.name, "this binding pattern is not supported");
      }
    }
    return code + block(rest, inner, at);
  }
  if (ts.isIfStatement(stmt)) {
    const cond = condition(expr(stmt.expression, scope));
    const h = freshHyp(scope);
    const elseStmts = [...(stmt.elseStatement ? statementsOf(stmt.elseStatement) : []), ...rest];
    if (!alwaysReturns(stmt.thenStatement)) fail(stmt.thenStatement, "an 'if' branch must return");
    if (stmt.elseStatement && !alwaysReturns(stmt.elseStatement) && rest.length === 0) fail(stmt.elseStatement, "an 'else' branch must return");
    const yes = block(statementsOf(stmt.thenStatement), scope, stmt.thenStatement);
    const no = block(elseStmts, scope, stmt);
    return `if ${h} : ${cond} then\n  ${yes}\n  else\n  ${no}`;
  }
  return fail(stmt, `statement '${stmt.getText(source).split("\n")[0]}' is not supported`);
}

function translate(): string {
  const diagnostics = ts.getPreEmitDiagnostics(program).filter((d) => d.file === source);
  if (diagnostics.length > 0) {
    const d = diagnostics[0];
    const { line, character } = source.getLineAndCharacterOfPosition(d.start ?? 0);
    throw new Unsupported(`${file}:${line + 1}:${character + 1}: TypeScript: ${ts.flattenDiagnosticMessageText(d.messageText, "\n")}`);
  }
  const fns = new Map<string, FnSig>();
  const out: string[] = [];
  for (const stmt of source.statements) {
    if (!ts.isFunctionDeclaration(stmt) || !stmt.name || !stmt.body) fail(stmt, "only function declarations are supported at the top level");
    if (stmt.typeParameters) fail(stmt.typeParameters[0], "generic functions are not supported yet");
    const params = stmt.parameters.map((p) => {
      if (!ts.isIdentifier(p.name) || !p.type || p.initializer || p.dotDotDotToken) fail(p, "parameters need a name and a type");
      return { name: p.name.text, type: typeOf(p.type) };
    });
    if (!stmt.type) fail(stmt.name, "functions need a return type");
    const sig: FnSig = { lean: leanName(stmt.name.text), params: params.map((p) => p.type), result: typeOf(stmt.type) };
    const self = { name: stmt.name.text, sig, recursive: false };
    let scope: Scope = { vars: new Map(), fns, self, hyps: 0 };
    for (const p of params) scope = bind(scope, p.name, p.type);
    const binders = params.map((p) => `(${quote(p.name)} : ${leanType(p.type)})`).join(" ");
    const body = block(stmt.body.statements, scope, stmt.body);
    // Recursion must terminate: the measure is the total size of the array arguments.
    const arrays = params.filter((p) => p.type.tag === "array").map((p) => `${quote(p.name)}.size`);
    const termination = self.recursive && arrays.length > 0 ? `termination_by ${arrays.join(" + ")}\ndecreasing_by all_goals ts_decreasing\n` : "";
    out.push(`def ${sig.lean} ${binders} : ${leanType(sig.result)} :=\n  ${body}\n${termination}`);
    fns.set(stmt.name.text, sig);
  }
  return out.join("\n");
}

try {
  process.stdout.write(translate());
} catch (e) {
  if (!(e instanceof Unsupported)) throw e;
  console.error(e.message);
  process.exit(1);
}
