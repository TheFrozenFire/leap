import io
import unittest
from pathlib import Path

from diff import (
    DiagnosticAccumulator,
    check_initialize_result,
    check_progress_invariants,
    compare_diag_lists,
    find_first_rpcref,
    lsp_encode,
    lsp_read_message,
    normalize_diagnostics,
    normalize_locations,
    normalize_rpcrefs,
)


class LspHarnessTests(unittest.TestCase):
    def test_framing_roundtrip_unicode(self) -> None:
        msg = {"jsonrpc": "2.0", "id": 1, "method": "test", "params": {"text": "∀ α → ℕ 😀"}}
        raw = lsp_encode(msg)
        decoded = lsp_read_message(io.BytesIO(raw))
        self.assertEqual(decoded, msg)

    def test_incremental_diagnostic_accumulation(self) -> None:
        acc = DiagnosticAccumulator()
        uri = "file:///tmp/A.lean"
        d1 = {"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 3}}, "severity": 1, "message": "e1"}
        d2 = {"range": {"start": {"line": 2, "character": 0}, "end": {"line": 2, "character": 3}}, "severity": 2, "message": "w1"}
        d3 = {"range": {"start": {"line": 1, "character": 0}, "end": {"line": 1, "character": 1}}, "severity": 1, "message": "e2"}
        acc.apply({"uri": uri, "version": 1, "isIncremental": False, "diagnostics": [d1]})
        acc.apply({"uri": uri, "version": 1, "isIncremental": True, "diagnostics": [d2]})
        self.assertEqual(acc.get(uri), [d1, d2])
        acc.apply({"uri": uri, "version": 2, "isIncremental": False, "diagnostics": [d3]})
        self.assertEqual(acc.get(uri), [d3])

    def test_normalization_and_comparison(self) -> None:
        ws = Path("/tmp/ws")
        s = [{"range": {"start": {"line": 1, "character": 0}, "end": {"line": 1, "character": 4}}, "severity": 1, "message": "err ?m.123 in /tmp/ws/A.lean"}]
        l = [{"range": {"start": {"line": 1, "character": 0}, "end": {"line": 1, "character": 4}}, "severity": 1, "message": "err ?m.999 in /tmp/ws/A.lean"}]
        self.assertEqual(compare_diag_lists(normalize_diagnostics(s, ws), normalize_diagnostics(l, ws), "ctx"), [])

    def test_progress_and_initialize_checks(self) -> None:
        uri = "file:///tmp/A.lean"
        events = [
            {"textDocument": {"uri": uri, "version": 1}, "processing": [{"range": {"start": {"line": 0, "character": 0}, "end": {"line": 3, "character": 0}}, "kind": 1}]},
            {"textDocument": {"uri": uri, "version": 1}, "processing": []},
        ]
        check_progress_invariants(events, uri, 1, "test")
        check_initialize_result(
            {"serverInfo": {"name": "Lean 4 Server", "version": "0.3.0"}, "capabilities": {"textDocumentSync": {"openClose": True, "change": 2}, "colorProvider": {}}},
            "test",
        )

    def test_rpcref_and_location_normalization(self) -> None:
        a = {"goals": [{"id": {"__rpcref": "101"}, "ctx": {"__rpcref": "202"}, "same": {"__rpcref": "101"}}]}
        b = {"goals": [{"id": {"__rpcref": "999"}, "ctx": {"__rpcref": "888"}, "same": {"__rpcref": "999"}}]}
        self.assertEqual(normalize_rpcrefs(a), normalize_rpcrefs(b))
        self.assertEqual(find_first_rpcref(a), {"__rpcref": "101"})
        ws = Path("/tmp/ws")
        links = [{"targetUri": "file:///opt/lean/src/lean/Init/Prelude.lean"}]
        self.assertEqual(normalize_locations(links, ws), [{"targetUri": "<LEAN_SRC>/Init/Prelude.lean"}])


if __name__ == "__main__":
    unittest.main()
