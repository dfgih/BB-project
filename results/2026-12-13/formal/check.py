"""Audit the physical tables and compile the requested Lean dependencies in a fresh directory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
VERSION = '4.11.0'


def require(test, message):
    if not test:
        raise SystemExit(message)


def read_sources():
    sources = {}
    for line in (ROOT / 'sources.sha256').read_text('ascii').splitlines():
        match = re.fullmatch(r'([a-f0-9]{64})  src/(\w+)\.lean', line)
        require(match, 'Malformed source manifest')
        digest, name = match.groups()
        buf = (ROOT / 'src' / (name + '.lean')).read_bytes()
        require(name not in sources, 'Duplicate module ' + name)
        require(hashlib.sha256(buf).hexdigest() == digest, 'Source hash mismatch in ' + name)
        sources[name] = buf.decode('utf-8')
    require(set(sources) == {p.stem for p in (ROOT / 'src').glob('*.lean')}, 'Source inventory mismatch')
    return sources


def table(source, row):
    """Read the numerical equations, including the explicit default for missing slots."""
    rows = row['table'].split('_')
    n, m = len(rows), len(rows[0]) // 3
    key = row['definition']
    prefix = re.findall(r'^def ' + re.escape(key) + r' : TM\s*$', source, re.M)
    require(len(prefix) == 1, 'Expected a single TM definition')
    equations = source.split(prefix[0], 1)[1].strip().splitlines()
    data = {}
    for line in equations:
        t = ''.join(line.split())
        if t == '|_,_=>none':
            break
        a = re.fullmatch(r'\|(\d+),(\d+)=>some⟨(\d+),(?:Dir)?\.([LR]),(none|some\d+)⟩', t)
        require(a, 'Unexpected equation in ' + row['physical'] + ': ' + line)
        q, x, w, d, state = a.groups()
        q, x = int(q), int(x)
        require((q, x) not in data and q < n and x < m and int(w) < m, 'Out of range or duplicate slot')
        if state == 'none':
            target = 'Z'
        else:
            dest = int(state[4:])
            require(dest < n, 'Out-of-range state')
            target = chr(65 + dest)
        data[q, x] = w + d + target
    else:
        raise SystemExit('Missing default equation')
    text = '_'.join(''.join(data.get((i, j), '---') for j in range(m)) for i in range(n))
    require(text == row['table'], 'Physical table mismatch for ' + row['id'])
    sha = hashlib.sha256(text.encode('ascii')).hexdigest()
    require(sha == row['sha256'], 'Machine digest mismatch for ' + row['id'])
    print('TABLE', row['id'], row['scope'], sha, flush=True)


def compile_all(lean, base, modules, sources, goals):
    env = os.environ.copy()
    with tempfile.TemporaryDirectory(prefix='bb-', dir=base) as storage:
        env['LEAN_PATH'] = str(Path(storage).resolve())
        for name in modules:
            src = name + '.lean'
            (Path(storage) / src).write_bytes(sources[name].encode('utf-8'))
            print('BUILD', name, flush=True)
            p = subprocess.run([lean, '-j1', '-o', name + '.olean', src],
                               cwd=storage, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, encoding='utf-8', errors='replace')
            if p.stdout:
                print(p.stdout.rstrip(), flush=True)
            require(p.returncode == 0, 'Lean failed for ' + name)
            for goal in goals.get(name, []):
                pat = r"^'" + re.escape(goal) + r"' depends on axioms: \[(.*)\]$"
                match = re.search(pat, p.stdout, re.M)
                require(match, 'No axiom report for ' + goal)
                used = set(match.group(1).split(', '))
                require(used <= {'propext', 'Quot.sound', 'Classical.choice'}, 'Unexpected axiom for ' + goal)
    print('OK', len(modules), 'modules,', sum(map(len, goals.values())), 'theorems')


def main():
    rows = json.loads((ROOT / 'machines.json').read_text('utf-8'))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', default='lean', help='Lean 4.11.0 executable')
    parser.add_argument('--only', action='append', choices=[r['id'] for r in rows], help='select one ID, repeatable')
    parser.add_argument('--temp-base', help='existing writable parent directory for fresh builds')
    parser.add_argument('--tables-only', action='store_true', help='check files and machine equations without compiling')
    args = parser.parse_args()
    sources = read_sources()
    modules, goals = {}, {}

    def visit(name):
        if name not in modules:
            for dep in re.findall(r'^import (\w+)$', sources[name], re.M):
                visit(dep)
            modules[name] = True

    for row in rows:
        if args.only and row['id'] not in args.only:
            continue
        table(sources[row['physical']], row)
        visit(row['entry'])
        goals.setdefault(row['entry'], []).extend(row['theorems'])
    if not args.only:
        require(set(modules) == set(sources), 'Unused modules')
    if args.tables_only:
        print('Table checks only. No Lean compilation.')
        return
    path = shutil.which(args.lean)
    require(path, 'Lean executable unavailable')
    lean = str(Path(path).absolute())
    version = subprocess.check_output([lean, '--version'], encoding='utf-8').strip()
    require(re.search(r'\bversion ' + re.escape(VERSION) + r'\b', version), 'Expected Lean ' + VERSION)
    print(version, flush=True)
    compile_all(lean, args.temp_base, modules, sources, goals)


if __name__ == '__main__':
    main()

