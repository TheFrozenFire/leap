"""lsp.py FILE: open FILE in the language server (`lake serve` through leap, LEAP the binary) and print the messages of
the diagnostics it publishes for it, one per line, once the file is processed or its worker ended."""
import json, os, subprocess, sys, time

leap, path = os.environ['LEAP'], os.path.abspath(sys.argv[1])
uri = 'file://' + path
# argv[0] `lake`: leap serves as Lake's `lake serve`, as an editor starts it.
server = subprocess.Popen(['lake', 'serve'], executable=leap, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          cwd=os.path.dirname(path), start_new_session=True)


def send(msg):
    body = json.dumps(msg).encode()
    server.stdin.write(b'Content-Length: %d\r\n\r\n' % len(body) + body)
    server.stdin.flush()


def receive():
    length = None
    while True:
        line = server.stdout.readline()
        if not line:
            return None
        line = line.strip()
        if not line:
            break
        if line.lower().startswith(b'content-length:'):
            length = int(line.split(b':')[1])
    return json.loads(server.stdout.read(length))


send({'jsonrpc': '2.0', 'id': 0, 'method': 'initialize', 'params': {'processId': os.getpid(), 'rootUri': 'file://' + os.path.dirname(path), 'capabilities': {}}})
send({'jsonrpc': '2.0', 'method': 'initialized', 'params': {}})
send({'jsonrpc': '2.0', 'method': 'textDocument/didOpen', 'params': {'textDocument': {'uri': uri, 'languageId': 'lean4', 'version': 1, 'text': open(path).read()}}})
deadline, diagnostics = time.time() + 600, []
while time.time() < deadline:
    msg = receive()
    if msg is None:
        break
    params = msg.get('params') or {}
    if msg.get('method') == 'textDocument/publishDiagnostics' and params.get('uri') == uri:
        diagnostics = [d['message'] for d in params['diagnostics']]
    if msg.get('method') == '$/lean/fileProgress' and params['textDocument']['uri'] == uri:
        processing = params['processing']
        # Done: nothing left to process, or a fatal error (kind 2) over the file, whose diagnostics come before it.
        if not processing or any(p.get('kind') == 2 for p in processing):
            break
for d in diagnostics:
    print(d.replace('\n', ' '))
send({'jsonrpc': '2.0', 'id': 1, 'method': 'shutdown', 'params': None})
send({'jsonrpc': '2.0', 'method': 'exit', 'params': None})
try:
    server.wait(timeout=30)
except subprocess.TimeoutExpired:
    os.killpg(server.pid, 9)
