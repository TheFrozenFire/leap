"""verdict.py's judgement of the checkpoints test binary (checkpoints()) and checkpoints.sh's result.json."""
import json
import subprocess
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = __import__('importlib.util').util.spec_from_file_location('verdict', HERE / 'verdict.py')
verdict = __import__('importlib.util').util.module_from_spec(spec)
spec.loader.exec_module(verdict)


def judge(result):
    with tempfile.TemporaryDirectory() as d:
        if result is not None:
            Path(d, 'checkpoints').mkdir()
            Path(d, 'checkpoints/result.json').write_text(json.dumps(result))
        failures = []
        verdict.checkpoints(Path(d), failures)
        return failures


class CheckpointsTest(unittest.TestCase):
    def test_all_passing(self):
        self.assertEqual(judge({'completed': True, 'exit': 0, 'passed': 425, 'failed': 0, 'failedTests': []}), [])

    def test_each_failing_test_fails(self):
        failures = judge({'completed': True, 'exit': 101, 'passed': 3, 'failed': 2, 'failedTests': ['a_test', 'b_test']})
        self.assertEqual([i for _, i, _ in failures], ['a_test', 'b_test'])

    def test_failures_without_names_fail(self):
        failures = judge({'completed': True, 'exit': 101, 'passed': 16, 'failed': 409, 'detail': 'exit 101'})
        self.assertEqual(len(failures), 1)
        self.assertIn('409 tests failed', failures[0][2])

    def test_no_result_and_incomplete_fail(self):
        self.assertIn('no result', judge(None)[0][2])
        self.assertIn('did not run', judge({'completed': False, 'exit': 139, 'passed': 0, 'failed': 0,
                                            'detail': 'checkpoints binary did not run to completion (exit 139)'})[0][2])

    def test_checkpoints_sh_records_the_failing_tests(self):
        script = (HERE / 'checkpoints.sh').read_text()
        parser = next(b.split('\nPY\n', 1)[0] for b in script.split("<<'PY'\n")[1:] if 'test result' in b)
        log = ('running 3 tests\ntest a_test ... FAILED\ntest b_test ... ok\ntest c_test ... FAILED\n\nfailures:\n\n'
               '---- a_test stdout ----\npanicked\n\nfailures:\n    a_test\n    c_test\n\n'
               'test result: FAILED. 1 passed; 2 failed; 0 ignored; 0 measured; 0 filtered out\n')
        with tempfile.NamedTemporaryFile('w', suffix='.log') as f:
            f.write(log)
            f.flush()
            out = subprocess.run(['python3', '-c', parser, f.name, '101'], capture_output=True, text=True)
        r = json.loads(out.stdout)
        self.assertEqual(r['failedTests'], ['a_test', 'c_test'])
        self.assertTrue(r['completed'])


if __name__ == '__main__':
    unittest.main()
