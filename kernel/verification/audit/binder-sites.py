#!/usr/bin/env python3
"""List a gated round's unused variables, discarded bindings and direct-rule premises, each site by its declaration.

Usage: binder-sites.py DIR. Reads the HEAD line of DIR/status and DIR/default.log and DIR/extra.log, and writes
DIR/unused-variables.txt, DIR/discarded-bindings.txt and DIR/premises.txt.

Sources are read at commit HEAD from the package directories of PACKAGES; a file is named by its path relative to its
package, as Lake prints it, and must lie in exactly one of them.

unused-variables: a site is one `Variable name `x` is not explicitly referenced.` warning of Lean's unused-variables
linter in the logs, identified by file, line, column and variable; a site both logs report counts once. The token at
its position must be the variable. Its row is `file <TAB> declaration <TAB> variable <TAB> kind:part`, where kind is
the enclosing command's keyword and part is `signature` for a position before the command's `:=`, `where` or first `|`
alternative (a `let` or `have` in the statement keeps its own `:=`) and `body` after it. In an `#audit_export` or
`#audit_conditional` statement, part is `outer` for a binder name of the statement's leading `∀`, up to its top-level
`,`, and `nested` for any other position.

discarded-bindings: a site is a `have _ := x`, `have _ : T := x`, `let _ := x` or `let _ : T := x` binding whose
right-hand side is the single name `x`, which keeps a hypothesis referenced without using it, in any Lean file of the
packages. Its row is `file <TAB> declaration <TAB> x <TAB> form`.

premises: a site is each name of a binder group `(x y : F ...)` (or `{`, `⦃`, `[`) in any Lean file of the packages
whose type is an application headed by a family F of premise-families.txt (named by its last component): F followed by
names, numerals, literals, projections and bracketed terms. Its row is `file <TAB> declaration <TAB> x <TAB> F:part`.

The declaration is the full name of a theorem, lemma, def, abbrev, instance, structure, class, inductive, opaque or
axiom, qualified by the enclosing namespaces, `#audit_export NAME`, `#audit_conditional NAME` or
`check_definition_pinned NAME` for those commands, with a NAME without a dot qualified by the enclosing namespaces, or
`variable` for a `variable` command. Each list is the line `HEAD <sha>` followed by its rows, sorted, one
row per site: a declaration with the same name at two sites has two equal rows. A site in any other command, in an
anonymous instance or example, or at a position that does not hold its variable fails: the problems are printed to
stderr, no list is written and the exit status is 1.

A site's key (file, declaration, name) does not tell an outer binder from a nested one of the same name in the same
declaration, except in the two audit commands, whose part records it; elsewhere the advisory scan of elaborated proofs
(unused-premises.lean) keys sites by binder position and covers that case.
"""
import bisect
import posixpath
import re
import subprocess
import sys
from pathlib import Path

AUDIT = Path(__file__).resolve().parent
# The refinement project and its path dependency.
PACKAGES = ("kernel/verification/refinement", "kernel/verification/metalean")
SITE = re.compile(r"warning: (\S+\.lean):([0-9]+):([0-9]+): Variable name `([^`]+)` is not explicitly referenced\.")
FAMILIES = {l for l in (AUDIT / "premise-families.txt").read_text().splitlines() if l and not l.startswith("#")}
BINDER_OPEN = {"(", "{", "⦃", "["}
DECLARATIONS = {"theorem", "lemma", "def", "abbrev", "instance", "structure", "class", "inductive", "opaque", "axiom",
                "example"}
NAMED_COMMANDS = {"#audit_export", "#audit_conditional", "check_definition_pinned"}
# The commands that state a contract whose outer binder names are checked against the theorem.
AUDIT_COMMANDS = {"#audit_export", "#audit_conditional"}
MODIFIERS = {"private", "protected", "noncomputable", "partial", "unsafe", "nonrec", "public", "meta", "scoped",
             "local"}
# Column-0 words that continue the command before them.
CONTINUATIONS = {"where", "with", "termination_by", "decreasing_by", "in", "then", "else", "do", "by", "fun", "at",
                 "using", "generalizing", "from", "extends"}
OPEN = {"(", "[", "{", "⟨", "⦃", "‹", "@[", "#[", "%["}
CLOSE = {")", "]", "}", "⟩", "⦄", "›"}
BINDING = {"let", "have", "letI", "haveI"}
# Words after `:=` that begin a term rather than name one.
TERM_KEYWORDS = {"by", "fun", "match", "if", "show", "do", "let", "have", "calc", "sorry", "nomatch", "nofun", "open",
                 "set_option"}
ATOM = r"(?:«[^»]*»|(?![λΠΣ])[^\W\d][\w'!?₀-ₜᵢ-ᵪ]*)"
# Block comments nest; LEXEME matches them up to four levels deep and an unmatched `/-` fails.
COMMENT_TEXT = r"(?:[^/-]|/(?!-)|-(?!/))"
COMMENT = rf"/-(?:{COMMENT_TEXT}|/-(?:{COMMENT_TEXT}|/-(?:{COMMENT_TEXT}|/-{COMMENT_TEXT}*-/)*-/)*-/)*-/"
# A necessary condition for a discarded binding: `have` or `let`, then `_` or a comment; the lexer handles the comments.
DISCARD = re.compile(r"(?:have|let)\s*(?:_|--|/-)")
LEXEME = re.compile(rf"""\s+|--[^\n]*|(?P<comment>{COMMENT})|(?P<unmatched>/-)
    |(?P<string>r(?P<hashes>\#*)".*?"(?P=hashes)|"(?:\\.|[^"\\])*")|(?P<char>'(?:\\[^']*|[^\\])')
    |(?P<word>\#?{ATOM}(?:\.{ATOM})*)|(?P<symbol>:=|=>|@\[|\#\[|%\[|.)""", re.VERBOSE | re.DOTALL)


class Token:
    __slots__ = ("line", "col", "text", "depth", "word", "first")

    def __init__(self, line, col, text, depth, word, first):
        self.line, self.col, self.text, self.depth, self.word, self.first = line, col, text, depth, word, first


def lex(text):
    """The code tokens of Lean source, without comments; each with its bracket depth and whether it starts its line."""
    starts = [0] + [m.end() for m in re.finditer("\n", text)]
    out, depth, last_line = [], 0, 0
    for match in LEXEME.finditer(text):
        kind = match.lastgroup
        if kind is None or kind == "comment":
            continue
        begin = match.start()
        line = bisect.bisect_right(starts, begin)
        if kind == "unmatched":
            raise ValueError(f"line {line}: a block comment that does not close within four levels")
        token = match.group()
        if token in CLOSE:
            depth -= 1
        out.append(Token(line, begin - starts[line - 1], token, depth, kind == "word", last_line != line))
        last_line = line
        if token in OPEN:
            depth += 1
    return out


def head(tokens, k, end):
    """The keyword and name a command starting at token k states; its name is None when it has none."""
    while k < end:
        t = tokens[k].text
        if t == "@[":
            depth = tokens[k].depth
            k += 1
            while k < end and not (tokens[k].text == "]" and tokens[k].depth == depth):
                k += 1
            k += 1
        elif t in MODIFIERS:
            k += 1
        elif t in ("open", "set_option", "omit", "include") and any(
                tokens[j].text == "in" and tokens[j].depth == tokens[k].depth for j in range(k, end)):
            k = next(j for j in range(k, end) if tokens[j].text == "in" and tokens[j].depth == tokens[k].depth) + 1
        else:
            break
    if k >= end:
        return None, None, k
    keyword = tokens[k].text
    k += 1
    if keyword == "class" and k < end and tokens[k].text == "inductive":
        k += 1
    if keyword == "instance" and k < end and tokens[k].text == "(":
        depth = tokens[k].depth
        k += 1
        while k < end and not (tokens[k].text == ")" and tokens[k].depth == depth):
            k += 1
        k += 1
    name = None
    named = (DECLARATIONS - {"example"}) | NAMED_COMMANDS | {"namespace", "section", "end"}
    if keyword in named and k < end and tokens[k].word and tokens[k].line == tokens[k - 1].line:
        name = tokens[k].text
        k += 1
    return keyword, name, k


def part(tokens, k, site):
    """Whether token `site` lies before or after the header of the declaration whose name ends at token k."""
    bindings = matches = 0
    for j in range(k, site):
        t = tokens[j]
        if t.depth != 0:
            continue
        if t.text in BINDING:
            bindings += 1
        elif t.text == "match" or (t.text == "fun" and j + 1 < len(tokens) and tokens[j + 1].text == "|"):
            matches += 1
        elif t.text == "with" and matches:
            matches -= 1
        elif t.text == ":=" and bindings:
            bindings -= 1
        elif t.text in (":=", "where") or (t.text == "|" and t.first and not matches):
            return "body"
    return "signature"


def outer_binders(tokens, k):
    """The token indices of the binder names of the leading `∀` of the statement whose name ends at token k."""
    if k >= len(tokens) or tokens[k].text != ":":
        return set()
    depth, j = tokens[k].depth, k + 1
    if j >= len(tokens) or tokens[j].text not in ("∀", "forall"):
        return set()
    names, j = set(), j + 1
    while j < len(tokens) and tokens[j].depth >= depth and not (tokens[j].text == "," and tokens[j].depth == depth):
        t = tokens[j]
        if t.text in BINDER_OPEN and t.depth == depth:
            j += 1
            while j < len(tokens) and tokens[j].word and tokens[j].depth == depth + 1:
                names.add(j)
                j += 1
            while j < len(tokens) and not (tokens[j].text in CLOSE and tokens[j].depth == depth):
                j += 1
        elif t.word and t.depth == depth:
            names.add(j)
        j += 1
    return names


def commands(path, tokens):
    """Each top-level command as (first token, keyword, declaration or None, end of its name), and scope problems."""
    starts = [k for k, t in enumerate(tokens) if t.col == 0 and t.depth == 0 and (t.word or t.text == "@[")
              and t.text not in CONTINUATIONS
              and not (t.text == "deriving" and not (k + 1 < len(tokens) and tokens[k + 1].text == "instance"))]
    found, scopes, problems = [], [], []
    for index, k in enumerate(starts):
        end = starts[index + 1] if index + 1 < len(starts) else len(tokens)
        keyword, name, after = head(tokens, k, end)
        qualified = None
        # `namespace A.B` and `section A.B` open a scope per component, and `end A.B` closes them.
        if keyword in ("namespace", "section"):
            scopes += [(keyword, part) for part in (name.split(".") if name else [None])]
        elif keyword == "mutual":
            scopes.append((keyword, None))
        elif keyword == "end":
            for part in reversed(name.split(".") if name else [None]):
                if not scopes or scopes[-1][1] != part:
                    problems.append(f"{path}:{tokens[k].line}: `end {name or ''}` closes no open scope")
                    break
                scopes.pop()
        elif keyword in NAMED_COMMANDS and name:
            namespace = ".".join(n for kind, n in scopes if kind == "namespace")
            qualified = f"{keyword} {namespace}.{name}" if namespace and "." not in name else f"{keyword} {name}"
        elif keyword == "variable":
            qualified = keyword
        elif keyword in DECLARATIONS and name:
            namespace = ".".join(n for kind, n in scopes if kind == "namespace")
            qualified = name[len("_root_."):] if name.startswith("_root_.") else \
                f"{namespace}.{name}" if namespace else name
        found.append((k, keyword, qualified, after))
    return found, problems


def enclosing(path, tokens, found, k):
    """The command containing token k as (keyword, declaration, end of its name), or the problem why there is none."""
    before = [c for c in found if c[0] <= k]
    if before and before[-1][2] is not None:
        return before[-1][1:]
    what = f"a `{before[-1][1]}` command" if before else "the file header"
    return f"{path}:{tokens[k].line}:{tokens[k].col}: `{tokens[k].text}` lies in {what}, not a named declaration"


class Source:
    """A file's tokens and top-level commands."""

    def __init__(self, path, text):
        self.path, self.tokens = path, lex(text)
        self.found, self.problems = commands(path, self.tokens)

    def enclosing(self, k):
        return enclosing(self.path, self.tokens, self.found, k)


def unused(source, sites):
    """The rows of a file's unused-variable sites, and the problems."""
    path, tokens = source.path, source.tokens
    index = {(t.line, t.col): k for k, t in enumerate(tokens)}
    rows, problems = [], []
    for line, col, variable in sites:
        k = index.get((line, col))
        if k is None or tokens[k].text.strip("«»") != variable:
            problems.append(f"{path}:{line}:{col}: the source at HEAD does not hold `{variable}` there")
            continue
        command = source.enclosing(k)
        if isinstance(command, str):
            problems.append(command)
            continue
        keyword, qualified, after = command
        where = ("outer" if k in outer_binders(tokens, after) else "nested") if keyword in AUDIT_COMMANDS else \
            part(tokens, after, k)
        rows.append(f"{path}\t{qualified}\t{variable}\t{keyword}:{where}")
    return rows, problems


def discarded(source):
    """The rows of a file's discarded bindings, and the problems."""
    path, tokens = source.path, source.tokens
    rows, problems = [], []
    for k, t in enumerate(tokens[:-3]):
        if t.text not in ("have", "let") or tokens[k + 1].text != "_":
            continue
        j = k + 2
        if tokens[j].text == ":":
            while j < len(tokens) and tokens[j].depth >= t.depth and not (
                    tokens[j].text == ":=" and tokens[j].depth == t.depth):
                j += 1
        if j + 1 >= len(tokens) or tokens[j].text != ":=":
            continue
        value = tokens[j + 1]
        following = tokens[j + 2] if j + 2 < len(tokens) else None
        if not value.word or value.text in TERM_KEYWORDS or not (
                following is None or following.line > value.line or following.text in (";", "in")
                or following.depth < value.depth):
            continue
        command = source.enclosing(k)
        if isinstance(command, str):
            problems.append(command)
            continue
        form = f"{t.text} _ : T :=" if tokens[k + 2].text == ":" else f"{t.text} _ :="
        rows.append(f"{path}\t{command[1]}\t{value.text}\t{form}")
    return rows, problems


def argument(token):
    """Whether a token at a binder type's own depth continues an application: a name, numeral, literal, projection
    dot or bracket."""
    return token.word or token.text in OPEN or token.text in CLOSE or token.text in (".", "@") or \
        token.text.isdigit() or token.text[0] in "\"'"


def premises(source):
    """The rows of a file's direct-rule premises, and the problems."""
    path, tokens = source.path, source.tokens
    rows, problems = [], []
    for k, t in enumerate(tokens[:-1]):
        family = tokens[k + 1].text.rsplit(".", 1)[-1]
        if t.text != ":" or family not in FAMILIES:
            continue
        j = k
        while j > 0 and tokens[j - 1].word and tokens[j - 1].depth == t.depth:
            j -= 1
        if j == k or tokens[j - 1].text not in BINDER_OPEN or tokens[j - 1].depth != t.depth - 1:
            continue
        # The type is the family applied to arguments, up to the binder's closing bracket.
        i = k + 2
        while i < len(tokens) and tokens[i].depth >= t.depth and (tokens[i].depth > t.depth or argument(tokens[i])):
            i += 1
        if i == len(tokens) or tokens[i].depth != t.depth - 1 or tokens[i].text not in CLOSE:
            continue
        command = source.enclosing(j)
        if isinstance(command, str):
            problems.append(command)
            continue
        keyword, qualified, after = command
        rows += [f"{path}\t{qualified}\t{tokens[n].text}\t{family}:{part(tokens, after, n)}" for n in range(j, k)]
    return rows, problems


def git(*args, data=None):
    return subprocess.run(["git", "-C", str(AUDIT), *args], input=data, capture_output=True, check=True).stdout


def blobs(commit, paths):
    """The text of each path at commit (paths relative to the repository root), read by one Git process."""
    out = git("cat-file", "--batch", data="".join(f"{commit}:{p}\n" for p in paths).encode())
    texts, pos = [], 0
    for p in paths:
        header_end = out.index(b"\n", pos)
        size = int(out[pos:header_end].split()[2])
        texts.append(out[header_end + 1:header_end + 1 + size].decode())
        pos = header_end + 2 + size
    return texts


def main(directory):
    status = [l for l in (directory / "status").read_text().splitlines() if l.startswith("HEAD ")]
    if len(status) != 1:
        sys.exit(f"{directory}/status has no single HEAD line")
    commit = git("rev-parse", "--verify", status[0][len("HEAD "):] + "^{commit}").decode().strip()
    lists = {name: [] for name in ("unused-variables", "discarded-bindings", "premises")}
    problems = []
    for name in lists:
        (directory / f"{name}.txt").unlink(missing_ok=True)
    sites = {}
    for log in ("default.log", "extra.log"):
        for line in (directory / log).read_text().splitlines():
            if "is not explicitly referenced" not in line:
                continue
            match = SITE.fullmatch(line)
            if not match:
                problems.append(f"{log}: unrecognised warning line: {line}")
                continue
            path, row, col, variable = match.groups()
            sites.setdefault(path, set()).add((int(row), int(col), variable))
    files = [f for f in git("ls-tree", "-r", "-z", "--full-tree", "--name-only", commit, "--",
                            *(p + "/" for p in PACKAGES)).decode().split("\0") if f.endswith(".lean")]
    texts = dict(zip(files, blobs(commit, files)))
    by_path = {}
    for file in files:
        package = next(p for p in PACKAGES if file.startswith(p + "/"))
        by_path.setdefault(posixpath.relpath(file, package), []).append(file)
    for path in sorted(sites):
        if len(by_path.get(path, [])) != 1:
            problems.append(f"{path}: in {len(by_path.get(path, []))} package directories at {commit}, not one")
    for path, (file,) in ((p, f) for p, f in sorted(by_path.items()) if len(f) == 1):
        text = texts[file]
        # Only a file these tests accept can hold a discarded binding or a premise.
        scans = [(name, scan) for name, scan, candidate in (
            ("discarded-bindings", discarded, DISCARD.search(text)),
            ("premises", premises, any(f in text for f in FAMILIES))) if candidate]
        if path not in sites and not scans:
            continue
        source = Source(path, text)
        problems += source.problems
        if path in sites:
            scans.append(("unused-variables", lambda s: unused(s, sorted(sites[path]))))
        for name, scan in scans:
            rows, failed = scan(source)
            lists[name] += rows
            problems += failed
    if problems:
        sys.exit("\n".join(problems))
    for name, rows in lists.items():
        (directory / f"{name}.txt").write_text(f"HEAD {commit}\n" + "".join(r + "\n" for r in sorted(rows)))


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    main(Path(sys.argv[1]))
