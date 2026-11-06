import ts from 'typescript';
import { numberBits } from './serialize.mjs';
import { spawnSync } from 'node:child_process';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';
import { translateTyped } from './typed.ts';

type Node = { tag: string; args: unknown[] };
const n = (tag: string, ...args: unknown[]): Node => ({ tag, args });
const units = (s: string): number[] => Array.from({ length: s.length }, (_, i) => s.charCodeAt(i));
const binary = new Map<string, string>(Object.entries({
  '+': 'add', '-': 'sub', '*': 'mul', '/': 'div', '%': 'rem', '**': 'exp',
  '<': 'lt', '>': 'gt', '<=': 'le', '>=': 'ge', '===': 'strictEq', '!==': 'strictNe',
  '==': 'looseEq', '!=': 'looseNe', '&': 'bitAnd', '|': 'bitOr', '^': 'bitXor',
  '<<': 'shl', '>>': 'sar', '>>>': 'shr', 'instanceof': 'instanceof', 'in': 'in',
}));

type Module = { body: Node[]; exports: string[][] };

/** A translated module with what typed mode needs: the TypeScript node each syntax node comes
from, and the program. */
type Translation = { module: Module; origins: Map<Node, ts.Node>; checker: ts.TypeChecker; program: ts.Program; source: ts.SourceFile; file: string; fail: (node: ts.Node, message: string) => never };

export function translate(file: string): Module {
  return translateModule(file).module;
}

export function translateModule(file: string): Translation {
  file = resolve(file);
  const origins = new Map<Node, ts.Node>();
  const at = <T extends Node>(origin: ts.Node, node: T): T => { origins.set(node, origin); return node; };
  if (!/\.(ts|js)$/.test(file) || /\.d\.ts$/.test(file)) throw new Error(`${file}:1:1: expected a .ts or .js module`);
  const options: ts.CompilerOptions = { strict: true, noEmit: true, types: [], target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext, moduleDetection: ts.ModuleDetectionKind.Force };
  const program = ts.createProgram([file], { ...options, allowJs: file.endsWith('.js'), checkJs: false, noLib: file.endsWith('.js'), noResolve: file.endsWith('.js') });
  const source = program.getSourceFile(file)!;
  if (!source) throw new Error(`${file}:1:1: cannot read module`);
  const checker = program.getTypeChecker();
  function fail(node: ts.Node, message: string): never {
    const p = source.getLineAndCharacterOfPosition(node.getStart(source));
    throw new Error(`${file}:${p.line + 1}:${p.character + 1}: ${message}`);
  }

  const diagnostics = file.endsWith('.ts') ? ts.getPreEmitDiagnostics(program) : program.getSyntacticDiagnostics(source);
  if (diagnostics.length) {
    throw new Error(diagnostics.map(d => {
      const p = d.file?.getLineAndCharacterOfPosition(d.start ?? 0);
      return `${d.file?.fileName ?? file}:${(p?.line ?? 0) + 1}:${(p?.character ?? 0) + 1}: ${ts.flattenDiagnosticMessageText(d.messageText, '\n')}`;
    }).join('\n'));
  }
  if (file.endsWith('.js')) {
    const check = spawnSync(process.execPath, ['--check', '--input-type=module'], { input: source.text, encoding: 'utf8' });
    if (check.error) throw check.error;
    if (check.status !== 0) {
      const location = /^\[stdin\]:(\d+)\n[^\n]*\n([ \t]*)\^/m.exec(check.stderr);
      const message = /SyntaxError: ([^\n]*)/.exec(check.stderr)?.[1] ?? 'invalid JavaScript module';
      throw new Error(`${file}:${location?.[1] ?? 1}:${(location?.[2].length ?? 0) + 1}: ${message}`);
    }
  }
  function modifiers(node: ts.Node) {
    if (ts.canHaveModifiers(node)) for (const m of ts.getModifiers(node) ?? []) {
      if (m.kind !== ts.SyntaxKind.ExportKeyword) fail(m, `unsupported modifier ${m.getText(source)}`);
    }
    if (ts.canHaveDecorators(node) && ts.getDecorators(node)?.length) fail(node, 'decorators are unsupported');
  }
  function id(node: ts.Identifier): string {
    if (node.text === 'arguments' || node.text === 'eval') fail(node, `${node.text} is unsupported`);
    return node.text;
  }
  function key(node: ts.PropertyName): Node {
    if (ts.isComputedPropertyName(node)) return n('computed', expr(node.expression));
    if (ts.isIdentifier(node) || ts.isStringLiteral(node)) return n('lit', units(node.text));
    if (ts.isNumericLiteral(node)) return n('lit', units(String(Number(node.text))));
    return fail(node, 'unsupported property name');
  }
  function pattern(node: ts.Node): Node {
    return at(node, patternNode(node));
  }
  function patternNode(node: ts.Node): Node {
    if (ts.isIdentifier(node)) return n('ident', id(node));
    if (ts.isArrayBindingPattern(node) || ts.isArrayLiteralExpression(node)) {
      const elems: (Node | null)[] = []; let rest: Node | null = null;
      for (const e of node.elements) {
        if (ts.isOmittedExpression(e)) elems.push(null);
        else if (ts.isBindingElement(e)) {
          let p = pattern(e.name);
          if (e.initializer) p = n('default', p, expr(e.initializer));
          if (e.dotDotDotToken) rest = p; else elems.push(p);
        } else if (ts.isSpreadElement(e)) rest = pattern(e.expression);
        else elems.push(pattern(e));
      }
      return n('array', elems, rest);
    }
    if (ts.isObjectBindingPattern(node) || ts.isObjectLiteralExpression(node)) {
      const props: unknown[] = []; let rest: string | null = null;
      for (const e of ts.isObjectBindingPattern(node) ? node.elements : node.properties) {
        if (ts.isBindingElement(e)) {
          if (e.dotDotDotToken) {
            if (!ts.isIdentifier(e.name)) fail(e, 'object rest requires an identifier');
            rest = id(e.name); continue;
          }
          const k = e.propertyName ?? (ts.isIdentifier(e.name) ? e.name : fail(e, 'missing property name'));
          let p = pattern(e.name);
          if (e.initializer) p = n('default', p, expr(e.initializer));
          props.push([key(k), p]);
        } else if (ts.isShorthandPropertyAssignment(e)) {
          const p = at(e.name, n('ident', id(e.name)));
          props.push([key(e.name), e.objectAssignmentInitializer ? n('default', p, expr(e.objectAssignmentInitializer)) : p]);
        } else if (ts.isPropertyAssignment(e)) props.push([key(e.name), pattern(e.initializer)]);
        else if (ts.isSpreadAssignment(e) && ts.isIdentifier(e.expression)) rest = id(e.expression);
        else fail(e, 'unsupported binding property');
      }
      return n('object', props, rest);
    }
    if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken)
      return n('default', pattern(node.left), expr(node.right));
    return fail(node, 'unsupported binding pattern');
  }
  function func(node: ts.FunctionDeclaration | ts.FunctionExpression | ts.ArrowFunction | ts.MethodDeclaration): Node {
    return at(node, funcNode(node));
  }
  function funcNode(node: ts.FunctionDeclaration | ts.FunctionExpression | ts.ArrowFunction | ts.MethodDeclaration): Node {
    modifiers(node);
    if ('asteriskToken' in node && node.asteriskToken) fail(node, 'generators are unsupported');
    if (!node.body) fail(node, 'a function must have a body');
    const params: Node[] = []; let rest: Node | null = null;
    for (const p of node.parameters) {
      modifiers(p);
      if (ts.isIdentifier(p.name) && p.name.text === 'this') continue;
      let pat = pattern(p.name);
      if (p.initializer) pat = n('default', pat, expr(p.initializer));
      if (p.dotDotDotToken) rest = pat; else params.push(pat);
    }
    const name = node.name && ts.isIdentifier(node.name) && !ts.isMethodDeclaration(node) ? id(node.name) : null;
    const kind = ts.isArrowFunction(node) ? 'arrow' : ts.isMethodDeclaration(node) ? 'method' : 'normal';
    return n('mk', name, params, rest, ts.isBlock(node.body) ? statements(node.body.statements) : [n('return', expr(node.body))], n(kind));
  }
  function elem(node: ts.Expression): Node {
    if (ts.isOmittedExpression(node)) return n('hole');
    return ts.isSpreadElement(node) ? n('spread', expr(node.expression)) : n('expr', expr(node));
  }
  function target(node: ts.Expression): Node {
    if (ts.isParenthesizedExpression(node) || ts.isAsExpression(node) || ts.isTypeAssertionExpression(node) || ts.isNonNullExpression(node) || ts.isSatisfiesExpression(node)) return target(node.expression);
    if (ts.isIdentifier(node)) return n('ident', id(node));
    if (!ts.isIdentifier(node) && !ts.isPropertyAccessExpression(node) && !ts.isElementAccessExpression(node)) fail(node, 'destructuring assignment is outside Expr.assign; use a binding declaration');
    return expr(node);
  }
  function expr(node: ts.Expression): Node {
    return at(node, exprNode(node));
  }
  function exprNode(node: ts.Expression): Node {
    if (ts.isParenthesizedExpression(node) || ts.isAsExpression(node) || ts.isTypeAssertionExpression(node) || ts.isNonNullExpression(node) || ts.isSatisfiesExpression(node)) return expr(node.expression);
    if ('questionDotToken' in node && node.questionDotToken) fail(node, 'optional chaining is unsupported');
    if (ts.isNumericLiteral(node)) return n('num', numberBits(Number(node.text)));
    if (ts.isStringLiteral(node)) return n('str', units(node.text));
    if (ts.isNoSubstitutionTemplateLiteral(node)) return n('template', [units(node.text)], []);
    if (ts.isTemplateExpression(node)) return n('template', [units(node.head.text), ...node.templateSpans.map(s => units(s.literal.text))], node.templateSpans.map(s => expr(s.expression)));
    if (ts.isIdentifier(node)) {
      if (node.text === 'undefined' && !checker.getSymbolAtLocation(node)?.declarations?.length) return n('undefined');
      return n('ident', id(node));
    }
    if (node.kind === ts.SyntaxKind.TrueKeyword || node.kind === ts.SyntaxKind.FalseKeyword) return n('bool', node.kind === ts.SyntaxKind.TrueKeyword);
    if (node.kind === ts.SyntaxKind.NullKeyword) return n('null');
    if (node.kind === ts.SyntaxKind.ThisKeyword) return n('this');
    if (ts.isVoidExpression(node)) return n('unary', n('void'), expr(node.expression));
    if (ts.isTypeOfExpression(node)) return n('unary', n('typeof'), expr(node.expression));
    if (ts.isArrayLiteralExpression(node)) return n('array', node.elements.map(elem));
    if (ts.isObjectLiteralExpression(node)) return n('object', node.properties.map(p => {
      if (ts.isSpreadAssignment(p)) return n('spread', expr(p.expression));
      if (ts.isPropertyAssignment(p)) return n('init', key(p.name), expr(p.initializer));
      if (ts.isShorthandPropertyAssignment(p) && !p.objectAssignmentInitializer) return n('init', key(p.name), n('ident', id(p.name)));
      if (ts.isMethodDeclaration(p)) return n('method', n('method'), key(p.name), func(p));
      return fail(p, 'unsupported object property (accessors are unsupported)');
    }));
    if (ts.isArrowFunction(node) || ts.isFunctionExpression(node)) return n('function', func(node));
    if (ts.isPrefixUnaryExpression(node)) {
      const op = ts.tokenToString(node.operator)!;
      if (op === '++' || op === '--') return n('update', op === '++', true, target(node.operand));
      return n('unary', n(({ '-': 'neg', '+': 'plus', '!': 'not', '~': 'bitNot' } as Record<string,string>)[op] ?? fail(node, 'unsupported unary operator')), expr(node.operand));
    }
    if (ts.isPostfixUnaryExpression(node)) return n('update', node.operator === ts.SyntaxKind.PlusPlusToken, false, target(node.operand));
    if (ts.isBinaryExpression(node)) {
      const op = node.operatorToken.getText(source);
      if (op === ',') return n('seq', expr(node.left), expr(node.right));
      if (op === '=') return n('assign', null, target(node.left), expr(node.right));
      if (!binary.has(op) && op.endsWith('=') && binary.has(op.slice(0, -1))) return n('assign', n(binary.get(op.slice(0, -1))!), target(node.left), expr(node.right));
      if (binary.has(op)) return n('binary', n(binary.get(op)!), expr(node.left), expr(node.right));
      const logical = ({ '&&': 'and', '||': 'or', '??': 'nullish' } as Record<string,string>)[op];
      if (logical) return n('logical', n(logical), expr(node.left), expr(node.right));
      return fail(node, `unsupported operator ${op}`);
    }
    if (ts.isConditionalExpression(node)) return n('cond', expr(node.condition), expr(node.whenTrue), expr(node.whenFalse));
    if (ts.isPropertyAccessExpression(node)) {
      if (!ts.isIdentifier(node.name)) fail(node, 'private names are unsupported');
      return n('member', expr(node.expression), node.name.text);
    }
    if (ts.isElementAccessExpression(node)) return n('index', expr(node.expression), expr(node.argumentExpression));
    if (ts.isCallExpression(node)) return n('call', expr(node.expression), node.arguments.map(elem));
    if (ts.isNewExpression(node)) return n('new', expr(node.expression), (node.arguments ?? []).map(elem));
    return fail(node, `unsupported expression ${ts.SyntaxKind[node.kind]}`);
  }
  function decl(node: ts.VariableDeclarationList): unknown[] {
    if (node.flags & (ts.NodeFlags.Using)) fail(node, 'using declarations are unsupported');
    const kind = node.flags & ts.NodeFlags.Const ? 'const' : node.flags & ts.NodeFlags.Let ? 'let' : 'var';
    return [n(kind), node.declarations.map(d => [pattern(d.name), d.initializer ? expr(d.initializer) : null])];
  }
  function statements(nodes: ts.NodeArray<ts.Statement>): Node[] {
    return nodes.flatMap(s => ts.isInterfaceDeclaration(s) || ts.isTypeAliasDeclaration(s) ? (modifiers(s), []) : ts.isExportDeclaration(s) ? [] : [stmt(s)]);
  }
  function stmt(s: ts.Statement): Node {
    return at(s, stmtNode(s));
  }
  function stmtNode(s: ts.Statement): Node {
    modifiers(s);
    if (ts.isVariableStatement(s)) return n('decl', ...decl(s.declarationList));
    if (ts.isFunctionDeclaration(s)) {
      if (!s.name) fail(s, 'function declarations require a name');
      return n('funDecl', id(s.name), func(s));
    }
    if (ts.isExpressionStatement(s)) return n('expr', expr(s.expression));
    if (ts.isBlock(s)) return n('block', statements(s.statements));
    if (ts.isEmptyStatement(s)) return n('empty');
    if (ts.isIfStatement(s)) return n('if', expr(s.expression), stmt(s.thenStatement), s.elseStatement ? stmt(s.elseStatement) : null);
    if (ts.isWhileStatement(s)) return n('while', expr(s.expression), stmt(s.statement));
    if (ts.isDoStatement(s)) return n('doWhile', stmt(s.statement), expr(s.expression));
    if (ts.isForStatement(s)) return n('for', s.initializer ? ts.isVariableDeclarationList(s.initializer) ? n('decl', ...decl(s.initializer)) : n('expr', expr(s.initializer)) : null, s.condition ? expr(s.condition) : null, s.incrementor ? expr(s.incrementor) : null, stmt(s.statement));
    if (ts.isForOfStatement(s)) {
      if (s.awaitModifier) fail(s, 'for await is unsupported');
      if (ts.isVariableDeclarationList(s.initializer)) {
        const [kind] = decl(s.initializer);
        if (s.initializer.declarations.length !== 1) fail(s, 'for-of requires one binding');
        return n('forOf', kind, pattern(s.initializer.declarations[0].name), expr(s.expression), stmt(s.statement));
      }
      return n('forOf', null, pattern(s.initializer), expr(s.expression), stmt(s.statement));
    }
    if (ts.isReturnStatement(s)) return n('return', s.expression ? expr(s.expression) : null);
    if (ts.isBreakStatement(s)) return n('break', s.label?.text ?? null);
    if (ts.isContinueStatement(s)) return n('continue', s.label?.text ?? null);
    if (ts.isThrowStatement(s)) return n('throw', expr(s.expression));
    if (ts.isTryStatement(s)) return n('try', statements(s.tryBlock.statements), s.catchClause ? [s.catchClause.variableDeclaration ? pattern(s.catchClause.variableDeclaration.name) : null, statements(s.catchClause.block.statements)] : null, s.finallyBlock ? statements(s.finallyBlock.statements) : null);
    if (ts.isLabeledStatement(s)) return n('labeled', s.label.text, stmt(s.statement));
    if (ts.isSwitchStatement(s)) return n('switch', expr(s.expression), s.caseBlock.clauses.map(c => [ts.isCaseClause(c) ? expr(c.expression) : null, statements(c.statements)]));
    return fail(s, `unsupported statement ${ts.SyntaxKind[s.kind]}`);
  }
  const exports: string[][] = [];
  for (const s of source.statements) {
    if (ts.isExportDeclaration(s)) {
      if (s.moduleSpecifier || s.isTypeOnly || !s.exportClause || !ts.isNamedExports(s.exportClause)) fail(s, 'only local named value exports are supported');
      for (const e of s.exportClause.elements) {
        if (e.isTypeOnly) fail(e, 'type-only exports are unsupported');
        exports.push([e.name.text, (e.propertyName ?? e.name).text]);
      }
    } else if (ts.canHaveModifiers(s) && ts.getModifiers(s)?.some(m => m.kind === ts.SyntaxKind.ExportKeyword)) {
      if (ts.isFunctionDeclaration(s) && s.name) exports.push([s.name.text, s.name.text]);
      else if (ts.isVariableStatement(s)) {
        const names = (p: ts.BindingName): string[] => ts.isIdentifier(p) ? [id(p)] : p.elements.flatMap(e => ts.isOmittedExpression(e) ? [] : names(e.name));
        for (const d of s.declarationList.declarations) for (const name of names(d.name)) exports.push([name, name]);
      } else if (!ts.isInterfaceDeclaration(s) && !ts.isTypeAliasDeclaration(s)) fail(s, 'unsupported export');
    }
  }
  return { module: { body: statements(source.statements), exports }, origins, checker, program, source, file, fail };
}

if (process.argv[1] && import.meta.url === pathToFileURL(resolve(process.argv[1])).href) {
  try {
    const args = process.argv.slice(2);
    if (args.length === 2 && args[0] === '--typed') console.log(JSON.stringify(translateTyped(args[1])));
    else if (args.length === 1) console.log(JSON.stringify(translate(args[0])));
    else throw new Error('usage: node ts2ast.ts [--typed] FILE.ts|FILE.js');
  } catch (e) {
    console.error(e instanceof Error ? e.message : String(e)); process.exitCode = 1;
  }
}
