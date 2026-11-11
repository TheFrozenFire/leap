#!/usr/bin/env python3
"""Evidence aggregation guards; run with `python3 -m unittest discover -s bench/file-build`."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest


class EvidenceBoard(unittest.TestCase):
    def board(self, records):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d) / 'project'
            out.mkdir()
            (out / 'status.jsonl').write_text(''.join(json.dumps(r) + '\n' for r in records))
            return subprocess.check_output(['python3', str(Path(__file__).with_name('board.py')), d], text=True)

    def built(self, **fields):
        return dict(module='M', status='built', equivalent=True, renamed=0, onStandIns=False,
                    instructions=dict.fromkeys(('load', 'parse', 'elaborate', 'check', 'write'), 1), **fields)

    def test_legacy_equivalence_is_retained_but_compatibility_is_unchecked(self):
        text = self.board([self.built()])
        self.assertIn('| built and equal to stock exactly | 1 |', text)
        self.assertIn('| chain unchecked | 1 |', text)
        self.assertIn('| kernel and compatibility chain: passed | 0 |', text)
        self.assertIn('| kernel and compatibility chain: unchecked | 1 |', text)
        self.assertIn('| public interface: unchecked | 1 |', text)

    def test_kernel_chain_does_not_imply_compatibility_or_equivalence(self):
        s = self.built(kernelOwnImports=True, kernelCheck=dict(status='vacuous', constants=0),
                       compatibilityChain='unchecked', compatibility=dict(checks=dict(publicInterface=dict(status='passed'))))
        s['equivalent'] = False
        text = self.board([s])
        self.assertIn('| chain checked | 1 |', text)
        self.assertIn('| empty local constant set (vacuous local check) | 1 |', text)
        self.assertIn('| public interface: passed | 1 |', text)
        self.assertIn('| extension coverage: unchecked | 1 |', text)
        self.assertIn('| kernel and compatibility chain: passed | 0 |', text)
        self.assertNotIn('| built and equal to stock exactly | 1 |', text)

    def test_unchecked_kernel_and_standins_cannot_pass_milestone(self):
        s = self.built(kernelOwnImports=False, compatibilityChain='passed')
        standin = self.built(kernelOwnImports=True, compatibilityChain='passed')
        standin['onStandIns'] = True
        text = self.board([s, standin])
        self.assertIn('| kernel and compatibility chain: passed | 0 |', text)
        self.assertIn('| kernel and compatibility chain: unchecked | 1 |', text)
        self.assertIn('| measured on stand-ins (not ours) | 1 |', text)
        self.assertIn('| built and equal to stock exactly | 1 |', text)

    def test_missing_component_evidence_cannot_pass_milestone(self):
        s = self.built(kernelOwnImports=True, compatibilityChain='passed', compatibility=dict(status='passed'))
        text = self.board([s])
        self.assertIn('| kernel and compatibility chain: passed | 0 |', text)
        self.assertIn('| kernel and compatibility chain: unchecked | 1 |', text)

    def test_proof_provenance_is_required_even_when_compatibility_checks_pass(self):
        keys = ('publicInterface', 'declarationContent', 'elaborationRecords', 'parserEntries', 'importAccess', 'extensionCoverage')
        c = dict(status='passed', checks={k: dict(status='passed') for k in keys})
        s = self.built(kernelOwnImports=True, compatibilityChain='passed', compatibility=c)
        text = self.board([s])
        self.assertIn('| kernel and compatibility chain: passed | 0 |', text)
        s['proofChecks'] = dict(status='passed', theorems=2, originalAxioms=1)
        text = self.board([s])
        self.assertIn('| original theorem proofs checked | 2 |', text)
        self.assertIn('| original axiom declarations (assumptions) | 1 |', text)
        self.assertIn('| kernel and compatibility chain: passed | 1 |', text)


if __name__ == '__main__':
    unittest.main()
