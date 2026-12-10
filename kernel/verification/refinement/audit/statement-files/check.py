"""Checks that the statement files an outside reader starts from hold only the top-level theorems and the definitions
needed to state them.

    check.py ROOT

ROOT is `kernel/verification/refinement`. For each file in `FILES`, the check fails if the file imports a module
outside its allowed list, declares a `theorem`, `lemma`, `example` or `axiom` outside its allowed list, or contains
`sorry` or `native_decide`. Proofs of the listed theorems live in the imported modules; a listed theorem's body is a
single term naming its proof.
"""
import re
import sys

FILES = {
    'src/LeapRefinement/Statement/KernelAPI.lean': {
        'imports': ['Kernel', 'LeapRefinement.Decode'],
        'theorems': [],
    },
    'src/LeapRefinement/Statement/Reading.lean': {
        'imports': ['LeapRefinement.Statement.KernelAPI', 'LeapRefinement.Statement.Realizes'],
        'theorems': [],
    },
    'src/LeapRefinement/Statement/Soundness.lean': {
        'imports': ['LeapRefinement.Statement.Reading', 'LeapRefinement.Statement.AnswerHolds', 'Model.Host'],
        'theorems': [],
    },
    'src/LeapRefinement/Statement/Runs.lean': {
        'imports': ['LeapRefinement.Statement.KernelAPI', 'LeapRefinement.Host.Concurrent'],
        'theorems': [],
    },
    'layered/Layered/Theorem.lean': {
        'imports': ['Layered.Stateful.KernelSound'],
        'theorems': ['kernel_sound'],
    },
}

DECL = re.compile(r'(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(theorem|lemma|example|axiom)\b\s*([^\s:(\[{]*)')
IMPORT = re.compile(r'(?m)^(?:public )?(?:meta )?import\s+(\S+)')
COMMENT = re.compile(r'/-.*?-/|--[^\n]*', re.S)


def check(root):
    bad = []
    for path, allowed in FILES.items():
        text = COMMENT.sub('', open(f'{root}/{path}').read())
        for imp in IMPORT.findall(text):
            if imp not in allowed['imports']:
                bad.append(f'{path}: imports {imp}')
        for kind, name in DECL.findall(text):
            if kind != 'theorem' or name not in allowed['theorems']:
                bad.append(f'{path}: {kind} {name}')
        for word in ('sorry', 'native_decide'):
            if re.search(r'\b' + word + r'\b', text):
                bad.append(f'{path}: contains {word}')
    return bad


if __name__ == '__main__':
    problems = check(sys.argv[1])
    print('\n'.join(problems) if problems else f'ok: {len(FILES)} statement files')
    sys.exit(1 if problems else 0)
