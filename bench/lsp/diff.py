#!/usr/bin/env python3
"""Differential LSP test harness comparing stock Lean's server against leap's.

Spawns stock (`lean --server` or `lake serve -- <dir>`) and leap on the same
workspace/files, replays scripted JSON-RPC 2.0 sessions (with vscode-lean4's
exact capabilities and initializationOptions), compares responses, diagnostics,
and fileProgress notifications, and reports edit-to-diagnostics latency.
"""

from __future__ import annotations

import argparse
import json
import os
import queue
import re
import subprocess
import sys
import tempfile
import threading
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any


VSCODE_INIT_OPTIONS = {"hasWidgets": True}
VSCODE_CLIENT_CAPABILITIES = {
    "textDocument": {
        "publishDiagnostics": {"relatedInformation": True},
        "hover": {"contentFormat": ["markdown", "plaintext"]},
        "definition": {"linkSupport": True},
    },
    "workspace": {
        "didChangeWatchedFiles": {"dynamicRegistration": True},
    },
    "lean": {
        "incrementalDiagnosticSupport": True,
        "silentDiagnosticSupport": True,
        "rpcWireFormat": "v1",
    },
}

UNIQ_RE = re.compile(r"\b(_uniq|m)\.\d+(\.\d+)*\b")
LEAN_VERSION_RE = re.compile(r"version ([^,\s]+)")


def path_to_uri(path: Path) -> str:
    return path.resolve().as_uri()


def utf16_len(s: str) -> int:
    return len(s.encode("utf-16-le")) // 2


def lsp_encode(msg: dict[str, Any]) -> bytes:
    body = json.dumps(msg, separators=(",", ":")).encode("utf-8")
    header = f"Content-Length: {len(body)}\r\n\r\n".encode("ascii")
    return header + body


def lsp_read_message(stream) -> dict[str, Any] | None:
    content_length = None
    while True:
        line = stream.readline()
        if not line:
            return None
        if line in (b"\r\n", b"\n"):
            break
        decoded = line.decode("ascii", errors="replace").strip()
        if decoded.lower().startswith("content-length:"):
            content_length = int(decoded.split(":", 1)[1].strip())
    if content_length is None:
        raise RuntimeError("LSP frame missing Content-Length header")
    body = stream.read(content_length)
    if len(body) != content_length:
        return None
    return json.loads(body.decode("utf-8"))


class DiagnosticAccumulator:
    """Replicates vscode-lean4's LeanClientDiagnosticCollection accumulation."""

    def __init__(self) -> None:
        self.by_uri: dict[str, list[dict[str, Any]]] = {}
        self.version_by_uri: dict[str, int | None] = {}
        self.raw_events: list[dict[str, Any]] = []

    def apply(self, params: dict[str, Any]) -> None:
        self.raw_events.append(params)
        uri = params["uri"]
        version = params.get("version")
        diags = list(params.get("diagnostics", []))
        is_inc = bool(params.get("isIncremental", False))
        prev = self.by_uri.get(uri)
        if prev is not None and is_inc and self.version_by_uri.get(uri) == version:
            prev.extend(diags)
        else:
            self.by_uri[uri] = diags
            self.version_by_uri[uri] = version

    def get(self, uri: str) -> list[dict[str, Any]]:
        return list(self.by_uri.get(uri, []))


@dataclass
class LspClient:
    cmd: list[str]
    cwd: Path
    env: dict[str, str] | None = None
    label: str = "server"
    timeout: float = 120.0
    proc: subprocess.Popen | None = field(default=None, init=False)
    _next_id: int = field(default=0, init=False)
    _lock: threading.Lock = field(default_factory=threading.Lock, init=False)
    _pending: dict[Any, queue.Queue] = field(default_factory=dict, init=False)
    _reader: threading.Thread | None = field(default=None, init=False)
    _stderr_thread: threading.Thread | None = field(default=None, init=False)
    stderr_lines: list[str] = field(default_factory=list, init=False)
    diagnostics: DiagnosticAccumulator = field(default_factory=DiagnosticAccumulator, init=False)
    progress_events: list[dict[str, Any]] = field(default_factory=list, init=False)
    server_requests: list[dict[str, Any]] = field(default_factory=list, init=False)
    other_notifications: list[dict[str, Any]] = field(default_factory=list, init=False)
    _eof: bool = field(default=False, init=False)

    def start(self) -> None:
        full_env = os.environ.copy()
        if self.env:
            full_env.update(self.env)
        self.proc = subprocess.Popen(
            self.cmd,
            cwd=str(self.cwd),
            env=full_env,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        self._reader = threading.Thread(target=self._read_loop, daemon=True)
        self._reader.start()
        self._stderr_thread = threading.Thread(target=self._stderr_loop, daemon=True)
        self._stderr_thread.start()

    def _stderr_loop(self) -> None:
        assert self.proc and self.proc.stderr
        for raw in self.proc.stderr:
            self.stderr_lines.append(raw.decode("utf-8", errors="replace").rstrip("\n"))

    def _send_raw(self, msg: dict[str, Any]) -> None:
        assert self.proc and self.proc.stdin
        data = lsp_encode(msg)
        with self._lock:
            self.proc.stdin.write(data)
            self.proc.stdin.flush()

    def _read_loop(self) -> None:
        assert self.proc and self.proc.stdout
        try:
            while True:
                msg = lsp_read_message(self.proc.stdout)
                if msg is None:
                    break
                if "id" in msg and "method" in msg:
                    # Server -> client request (e.g. client/registerCapability)
                    self.server_requests.append(msg)
                    self._send_raw({"jsonrpc": "2.0", "id": msg["id"], "result": None})
                elif "id" in msg:
                    with self._lock:
                        q = self._pending.pop(msg["id"], None)
                    if q is not None:
                        q.put(msg)
                elif "method" in msg:
                    method = msg["method"]
                    params = msg.get("params")
                    if method == "textDocument/publishDiagnostics" and isinstance(params, dict):
                        with self._lock:
                            self.diagnostics.apply(params)
                    elif method == "$/lean/fileProgress" and isinstance(params, dict):
                        with self._lock:
                            self.progress_events.append(params)
                    else:
                        with self._lock:
                            self.other_notifications.append(msg)
        finally:
            self._eof = True
            with self._lock:
                for q in self._pending.values():
                    q.put({"__eof__": True})
                self._pending.clear()

    def request(self, method: str, params: Any = None, timeout: float | None = None) -> dict[str, Any]:
        with self._lock:
            req_id = self._next_id
            self._next_id += 1
            q: queue.Queue = queue.Queue()
            self._pending[req_id] = q
        msg: dict[str, Any] = {"jsonrpc": "2.0", "id": req_id, "method": method}
        if params is not None:
            msg["params"] = params
        self._send_raw(msg)
        try:
            resp = q.get(timeout=timeout or self.timeout)
        except queue.Empty as exc:
            stderr_tail = "\n".join(self.stderr_lines[-20:])
            raise TimeoutError(
                f"[{self.label}] timeout waiting for {method} (id={req_id})\nstderr:\n{stderr_tail}"
            ) from exc
        if resp.get("__eof__"):
            stderr_tail = "\n".join(self.stderr_lines[-20:])
            raise RuntimeError(
                f"[{self.label}] server closed stdout while waiting for {method}\nstderr:\n{stderr_tail}"
            )
        return resp

    def notify(self, method: str, params: Any = None) -> None:
        msg: dict[str, Any] = {"jsonrpc": "2.0", "method": method}
        if params is not None:
            msg["params"] = params
        self._send_raw(msg)

    def initialize(self, root_uri: str | None = None) -> dict[str, Any]:
        params = {
            "processId": os.getpid(),
            "rootUri": root_uri or path_to_uri(self.cwd),
            "capabilities": VSCODE_CLIENT_CAPABILITIES,
            "initializationOptions": VSCODE_INIT_OPTIONS,
        }
        resp = self.request("initialize", params)
        if "error" in resp:
            raise RuntimeError(f"[{self.label}] initialize failed: {resp['error']}")
        self.notify("initialized", {})
        return resp["result"]

    def did_open(self, uri: str, text: str, version: int = 1, dependency_build_mode: str = "never") -> None:
        self.notify(
            "textDocument/didOpen",
            {
                "textDocument": {
                    "uri": uri,
                    "languageId": "lean4",
                    "version": version,
                    "text": text,
                },
                "dependencyBuildMode": dependency_build_mode,
            },
        )

    def did_change(self, uri: str, version: int, changes: list[dict[str, Any]]) -> None:
        self.notify(
            "textDocument/didChange",
            {
                "textDocument": {"uri": uri, "version": version},
                "contentChanges": changes,
            },
        )

    def did_save(self, uri: str, text: str | None = None) -> None:
        params: dict[str, Any] = {"textDocument": {"uri": uri}}
        if text is not None:
            params["text"] = text
        self.notify("textDocument/didSave", params)

    def did_close(self, uri: str) -> None:
        self.notify("textDocument/didClose", {"textDocument": {"uri": uri}})

    def wait_for_diagnostics(self, uri: str, version: int, timeout: float | None = None) -> float:
        t0 = time.perf_counter()
        resp = self.request("textDocument/waitForDiagnostics", {"uri": uri, "version": version}, timeout=timeout)
        elapsed = time.perf_counter() - t0
        if "error" in resp:
            stderr_tail = "\n".join(self.stderr_lines[-40:])
            raise RuntimeError(
                f"[{self.label}] waitForDiagnostics failed: {resp['error']}\nstderr:\n{stderr_tail}"
            )
        return elapsed

    def shutdown_and_exit(self, check_post_shutdown: bool = False) -> int:
        resp = self.request("shutdown", None)
        if "error" in resp:
            raise RuntimeError(f"[{self.label}] shutdown failed: {resp['error']}")
        if check_post_shutdown:
            after = self.request("textDocument/documentColor", {"textDocument": {"uri": "file:///nonexistent.lean"}})
            err = after.get("error")
            if not err or err.get("code") != -32600:
                raise AssertionError(f"[{self.label}] expected -32600 after shutdown, got {after}")
        self.notify("exit", None)
        assert self.proc
        try:
            return self.proc.wait(timeout=15)
        except subprocess.TimeoutExpired:
            self.proc.kill()
            self.proc.wait()
            raise RuntimeError(f"[{self.label}] did not exit after exit notification")

    def close(self) -> None:
        if self.proc and self.proc.poll() is None:
            self.proc.kill()
            self.proc.wait()


def normalize_message(text: str, workspace_root: Path | None = None) -> str:
    s = text.strip()
    s = UNIQ_RE.sub(r"\1._", s)
    if workspace_root is not None:
        s = s.replace(str(workspace_root.resolve()), "<WS>")
    return s


def normalize_diagnostic(d: dict[str, Any], workspace_root: Path | None = None) -> dict[str, Any]:
    out: dict[str, Any] = {
        "range": d.get("range"),
        "severity": d.get("severity"),
        "message": normalize_message(d.get("message", ""), workspace_root),
    }
    if "fullRange" in d and d["fullRange"] is not None:
        out["fullRange"] = d["fullRange"]
    if d.get("isSilent"):
        out["isSilent"] = True
    if d.get("leanTags"):
        out["leanTags"] = sorted(d["leanTags"])
    return out


def normalize_diagnostics(diags: list[dict[str, Any]], workspace_root: Path | None = None) -> list[dict[str, Any]]:
    norm = [normalize_diagnostic(d, workspace_root) for d in diags]
    norm.sort(
        key=lambda d: (
            d["range"]["start"]["line"],
            d["range"]["start"]["character"],
            d["range"]["end"]["line"],
            d["range"]["end"]["character"],
            d.get("severity") or 0,
            d["message"],
        )
    )
    return norm


def check_progress_invariants(events: list[dict[str, Any]], uri: str, version: int, label: str) -> None:
    matching = [
        e for e in events
        if e.get("textDocument", {}).get("uri") == uri
        and e.get("textDocument", {}).get("version") == version
    ]
    if not matching:
        raise AssertionError(f"[{label}] no $/lean/fileProgress notifications for {uri} v{version}")
    for e in matching:
        for item in e.get("processing", []):
            r = item["range"]
            if (r["start"]["line"], r["start"]["character"]) > (r["end"]["line"], r["end"]["character"]):
                raise AssertionError(f"[{label}] inverted progress range: {item}")
            kind = item.get("kind", 1)
            if kind not in (1, 2):
                raise AssertionError(f"[{label}] invalid progress kind: {item}")
    if matching[-1].get("processing") != []:
        raise AssertionError(
            f"[{label}] final $/lean/fileProgress for v{version} is not empty: {matching[-1]}"
        )


def check_initialize_result(init: dict[str, Any], label: str) -> None:
    server_info = init.get("serverInfo") or {}
    version = server_info.get("version", "")
    parts = version.split(".")
    if len(parts) < 3 or not all(p.isdigit() for p in parts[:3]):
        raise AssertionError(f"[{label}] serverInfo.version is not semver: {server_info}")
    if (int(parts[0]), int(parts[1]), int(parts[2])) < (0, 2, 0):
        raise AssertionError(f"[{label}] serverInfo.version < 0.2.0: {version}")
    caps = init.get("capabilities") or {}
    sync = caps.get("textDocumentSync")
    if isinstance(sync, dict):
        if not sync.get("openClose") or sync.get("change") != 2:
            raise AssertionError(f"[{label}] unexpected textDocumentSync: {sync}")
    elif sync != 2:
        raise AssertionError(f"[{label}] expected incremental textDocumentSync (2), got {sync}")
    if "colorProvider" not in caps:
        raise AssertionError(f"[{label}] missing colorProvider in capabilities")


def check_toolchain_versions(toolchain_dir: Path) -> None:
    for bin_name, regex in [("lean", LEAN_VERSION_RE), ("lake", re.compile(r"Lake version"))]:
        exe = toolchain_dir / "bin" / bin_name
        res = subprocess.run([str(exe), "--version"], capture_output=True, text=True, timeout=15)
        if res.returncode != 0:
            raise AssertionError(f"{exe} --version failed ({res.returncode}): {res.stderr}")
        if not regex.search(res.stdout):
            raise AssertionError(f"{exe} --version output did not match {regex.pattern}: {res.stdout!r}")


def run_lifecycle_session(client: LspClient, file_path: Path) -> dict[str, Any]:
    uri = path_to_uri(file_path)
    init = client.initialize()
    check_initialize_result(init, client.label)
    client.did_open(uri, "", version=1)
    t1 = client.wait_for_diagnostics(uri, 1)
    check_progress_invariants(client.progress_events, uri, 1, client.label)
    color = client.request("textDocument/documentColor", {"textDocument": {"uri": uri}})
    if color.get("result") != []:
        raise AssertionError(f"[{client.label}] documentColor expected [], got {color}")
    # Unknown method should return -32601 MethodNotFound
    unknown = client.request("$/leap/nonexistentMethod", {"textDocument": {"uri": uri}})
    if not unknown.get("error") or unknown["error"].get("code") != -32601:
        raise AssertionError(f"[{client.label}] expected -32601 for unknown method, got {unknown}")
    # Incremental change adding a comment line
    client.did_change(
        uri,
        2,
        [{"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 0}}, "text": "-- hello\n"}],
    )
    t2 = client.wait_for_diagnostics(uri, 2)
    check_progress_invariants(client.progress_events, uri, 2, client.label)
    client.did_save(uri, "-- hello\n")
    client.did_close(uri)
    code = client.shutdown_and_exit(check_post_shutdown=True)
    if code != 0:
        raise AssertionError(f"[{client.label}] server exited with code {code}")
    return {
        "init_version": (init.get("serverInfo") or {}).get("version"),
        "v1_diags": normalize_diagnostics(client.diagnostics.get(uri)),
        "v1_ms": round(t1 * 1000, 1),
        "v2_ms": round(t2 * 1000, 1),
    }


def run_diagnostics_session(client: LspClient, file_path: Path) -> dict[str, Any]:
    uri = path_to_uri(file_path)
    client.initialize()
    src_v1 = (
        "-- Unicode: α β → ∀ ℕ\n"
        "def ok (α : Type) (x : α) : α := x\n"
        "def bad : Nat := \"oops\"\n"
        "theorem warn_sorry : 1 = 1 := by sorry\n"
        "theorem unsolved : 1 = 1 := by\n"
        "theorem solved : 1 = 1 := by rfl\n"
        "#check ok\n"
    )
    client.did_open(uri, src_v1, version=1)
    t1 = client.wait_for_diagnostics(uri, 1)
    check_progress_invariants(client.progress_events, uri, 1, client.label)
    v1_diags = normalize_diagnostics(client.diagnostics.get(uri), file_path.parent)

    # Incremental edit: fix `bad` on line 2 (`"oops"` -> `42`), leaving earlier & later lines intact.
    client.did_change(
        uri,
        2,
        [
            {
                "range": {"start": {"line": 2, "character": 17}, "end": {"line": 2, "character": 23}},
                "text": "42",
            }
        ],
    )
    t2 = client.wait_for_diagnostics(uri, 2)
    check_progress_invariants(client.progress_events, uri, 2, client.label)
    v2_diags = normalize_diagnostics(client.diagnostics.get(uri), file_path.parent)

    # Incremental edit: introduce a parse error at end of file (must reuse all earlier commands).
    client.did_change(
        uri,
        3,
        [
            {
                "range": {"start": {"line": 7, "character": 0}, "end": {"line": 7, "character": 0}},
                "text": "def broken :=\n",
            }
        ],
    )
    t3 = client.wait_for_diagnostics(uri, 3)
    check_progress_invariants(client.progress_events, uri, 3, client.label)
    v3_diags = normalize_diagnostics(client.diagnostics.get(uri), file_path.parent)

    # Header edit: add `import Std` at line 0 (triggers worker restart with new imports).
    client.did_change(
        uri,
        4,
        [
            {
                "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 0}},
                "text": "import Std\n",
            }
        ],
    )
    t4 = client.wait_for_diagnostics(uri, 4)
    check_progress_invariants(client.progress_events, uri, 4, client.label)
    v4_diags = normalize_diagnostics(client.diagnostics.get(uri), file_path.parent)

    client.did_close(uri)
    code = client.shutdown_and_exit()
    if code != 0:
        raise AssertionError(f"[{client.label}] server exited with code {code}")
    return {
        "v1_diags": v1_diags,
        "v2_diags": v2_diags,
        "v3_diags": v3_diags,
        "v4_diags": v4_diags,
        "timings_ms": {
            "v1": round(t1 * 1000, 1),
            "v2": round(t2 * 1000, 1),
            "v3": round(t3 * 1000, 1),
            "v4": round(t4 * 1000, 1),
        },
    }


def run_workspace_edit_session(client: LspClient, file_path: Path) -> dict[str, Any]:
    uri = path_to_uri(file_path)
    text = file_path.read_text(encoding="utf-8")
    if not text.endswith("\n"):
        text += "\n"
    lines = text.splitlines(keepends=True)
    end_line = len(lines)
    client.initialize()
    client.did_open(uri, text, version=1)
    t_open = client.wait_for_diagnostics(uri, 1)
    check_progress_invariants(client.progress_events, uri, 1, client.label)
    open_diags = normalize_diagnostics(client.diagnostics.get(uri), file_path.parent)

    # Append a failing definition at the bottom of the file to measure incremental edit latency.
    snippet = "\nprivate def __leap_lsp_probe : Nat := \"err\"\n"
    client.did_change(
        uri,
        2,
        [{"range": {"start": {"line": end_line, "character": 0}, "end": {"line": end_line, "character": 0}}, "text": snippet}],
    )
    t_err = client.wait_for_diagnostics(uri, 2)
    check_progress_invariants(client.progress_events, uri, 2, client.label)
    err_diags = normalize_diagnostics(client.diagnostics.get(uri), file_path.parent)

    # Fix the appended definition.
    fix_line = end_line + 1
    client.did_change(
        uri,
        3,
        [
            {
                "range": {"start": {"line": fix_line, "character": 38}, "end": {"line": fix_line, "character": 43}},
                "text": "0",
            }
        ],
    )
    t_fix = client.wait_for_diagnostics(uri, 3)
    check_progress_invariants(client.progress_events, uri, 3, client.label)
    fix_diags = normalize_diagnostics(client.diagnostics.get(uri), file_path.parent)

    client.did_close(uri)
    code = client.shutdown_and_exit()
    if code != 0:
        raise AssertionError(f"[{client.label}] server exited with code {code}")
    return {
        "open_diags": open_diags,
        "err_diags": err_diags,
        "fix_diags": fix_diags,
        "timings_ms": {
            "open": round(t_open * 1000, 1),
            "edit_err": round(t_err * 1000, 1),
            "edit_fix": round(t_fix * 1000, 1),
        },
    }


def compare_diag_lists(stock: list[dict[str, Any]], leap: list[dict[str, Any]], context: str) -> list[str]:
    diffs: list[str] = []
    if len(stock) != len(leap):
        diffs.append(f"{context}: diagnostic count differs (stock={len(stock)}, leap={len(leap)})")
        diffs.append(f"  stock: {json.dumps(stock, indent=2)}")
        diffs.append(f"  leap:  {json.dumps(leap, indent=2)}")
        return diffs
    for i, (s, l) in enumerate(zip(stock, leap)):
        if s != l:
            diffs.append(f"{context}[{i}] differs:\n  stock: {json.dumps(s)}\n  leap:  {json.dumps(l)}")
    return diffs


def parse_cmd(raw: str) -> list[str]:
    return raw.split()


def main() -> int:
    ap = argparse.ArgumentParser(description="Differential LSP harness: stock Lean vs leap")
    ap.add_argument("--stock", required=True, help="Stock server command, e.g. 'lean --server' or 'lake serve --'")
    ap.add_argument("--leap", required=True, help="Leap server command, e.g. '/path/to/leap-elab serve'")
    ap.add_argument("--suite", choices=["lifecycle", "diagnostics", "workspace"], default="lifecycle")
    ap.add_argument("--cwd", type=Path, help="Workspace directory (required for --suite workspace)")
    ap.add_argument("--file", type=Path, help="Target .lean file (required for --suite workspace)")
    ap.add_argument("--toolchain-dir", type=Path, help="If set, also verify bin/lean and bin/lake --version")
    ap.add_argument("--timeout", type=float, default=120.0)
    args = ap.parse_args()

    if args.toolchain_dir is not None:
        check_toolchain_versions(args.toolchain_dir)
        print(f"toolchain --version checks passed: {args.toolchain_dir}")

    stock_cmd = parse_cmd(args.stock)
    leap_cmd = parse_cmd(args.leap)

    if args.suite == "workspace":
        if not args.cwd or not args.file:
            ap.error("--suite workspace requires --cwd and --file")
        cwd = args.cwd.resolve()
        file_path = args.file.resolve()
        results: dict[str, dict[str, Any]] = {}
        for label, cmd in [("stock", stock_cmd), ("leap", leap_cmd)]:
            client = LspClient(cmd=cmd, cwd=cwd, label=label, timeout=args.timeout)
            try:
                client.start()
                results[label] = run_workspace_edit_session(client, file_path)
            finally:
                client.close()
                if os.environ.get("LEAP_LSP_STATS"):
                    for line in client.stderr_lines:
                        if "leap-lsp-stats:" in line:
                            print(line, file=sys.stderr)
        diffs: list[str] = []
        for key in ("open_diags", "err_diags", "fix_diags"):
            diffs.extend(compare_diag_lists(results["stock"][key], results["leap"][key], key))
        print(json.dumps({"stock_ms": results["stock"]["timings_ms"], "leap_ms": results["leap"]["timings_ms"]}, indent=2))
        if diffs:
            print("\n".join(diffs), file=sys.stderr)
            return 1
        print(f"PASS workspace ({file_path.name})")
        return 0

    with tempfile.TemporaryDirectory(prefix="leap-lsp-diff-") as tmp:
        cwd = Path(tmp)
        file_path = cwd / "Test.lean"
        file_path.write_text("", encoding="utf-8")
        runner = run_lifecycle_session if args.suite == "lifecycle" else run_diagnostics_session
        results = {}
        for label, cmd in [("stock", stock_cmd), ("leap", leap_cmd)]:
            client = LspClient(cmd=cmd, cwd=cwd, label=label, timeout=args.timeout)
            try:
                client.start()
                results[label] = runner(client, file_path)
            finally:
                client.close()
                if os.environ.get("LEAP_LSP_STATS"):
                    for line in client.stderr_lines:
                        if "leap-lsp-stats:" in line:
                            print(line, file=sys.stderr)

        diffs = []
        if args.suite == "lifecycle":
            diffs.extend(compare_diag_lists(results["stock"]["v1_diags"], results["leap"]["v1_diags"], "v1_diags"))
        else:
            for key in ("v1_diags", "v2_diags", "v3_diags", "v4_diags"):
                diffs.extend(compare_diag_lists(results["stock"][key], results["leap"][key], key))
        print(json.dumps(results, indent=2))
        if diffs:
            print("\n".join(diffs), file=sys.stderr)
            return 1
        print(f"PASS {args.suite}")
        return 0


if __name__ == "__main__":
    sys.exit(main())
