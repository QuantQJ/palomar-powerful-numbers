#!/usr/bin/env python3
"""Checks the port.
Usage: port_check.py <checkout of QuantQJ/weil-gaussian-lean at 4c72ebdd> <this repository> <.lake/packages>
1. runs verification/port.py (rules and individual edits of PORTING.md) on the source checkout into a
   temporary directory; this recomputes the import closure of FleetPowerfulNumbers;
2. checks that this repository contains exactly those modules besides its four own modules;
3. compares each ported file of this repository with the freshly ported one, byte for byte;
4. checks that every .lean file has a `module` header line and at most 10,000 lines;
5. searches the .lean files, comments removed, for sorry / axiom / native_decide / admit."""
import os, re, subprocess, sys, tempfile


def strip_comments(t):
    """Removes block comments (nested, as in Lean) and line comments."""
    out = []; i = 0; depth = 0; n = len(t)
    while i < n:
        two = t[i:i + 2]
        if two == '/-':
            depth += 1; i += 2
        elif two == '-/' and depth > 0:
            depth -= 1; i += 2
        elif depth > 0:
            i += 1
        elif two == '--':
            while i < n and t[i] != '\n':
                i += 1
        else:
            out.append(t[i]); i += 1
    return ''.join(out)


src, dst, pkgs = sys.argv[1], sys.argv[2], sys.argv[3]
here_dir = os.path.dirname(os.path.abspath(__file__))
tmp = tempfile.mkdtemp()
lst = os.path.join(tmp, 'closure.txt')
out = os.path.join(tmp, 'out')
os.makedirs(out)
r = subprocess.run([sys.executable, os.path.join(here_dir, 'port.py'), src, out, lst, pkgs, 'public'],
                   capture_output=True, text=True)
print(r.stdout.strip())
assert r.returncode == 0, r.stderr
closure = open(lst).read().split()
lines = sum(open(os.path.join(src, m.replace('.', '/') + '.lean'), encoding='utf-8').read().count('\n') for m in closure)
print('closure of FleetPowerfulNumbers in source:', len(closure), 'modules,', lines, 'lines')
own = {'Challenge', 'Solution', 'Statements', 'Verify'}
allf = []
for root, dirs, files in os.walk(dst):
    dirs[:] = [d for d in dirs if d not in ('.lake', '.git', 'verification')]
    allf += [os.path.join(root, f) for f in files if f.endswith('.lean')]
here = {os.path.relpath(p, dst)[:-5].replace(os.sep, '.') for p in allf}
print('.lean modules here (outside verification/):', len(here), '| not in closure and not own:',
      sorted(here - set(closure) - own), '| closure modules missing here:', sorted(set(closure) - here))
bad = [m for m in closure
       if open(os.path.join(dst, m.replace('.', '/') + '.lean'), 'rb').read()
       != open(os.path.join(out, m.replace('.', '/') + '.lean'), 'rb').read()]
print('files that differ from a fresh run of the port on the source:', bad)
allf += [os.path.join(dst, 'verification', f) for f in os.listdir(os.path.join(dst, 'verification')) if f.endswith('.lean')]
nomod = []; big = []; hits = []; mx = 0
for p in sorted(allf):
    t = open(p, encoding='utf-8').read(); n = len(t.splitlines()); mx = max(mx, n)
    if n > 10000: big.append(p)
    code = strip_comments(t)
    if not code.lstrip().startswith('module'): nomod.append(os.path.relpath(p, dst))
    for kw in ('sorry', 'axiom', 'native_decide', 'admit'):
        if re.search(r'\b' + kw + r'\b', code): hits.append((os.path.relpath(p, dst), kw))
print('.lean files:', len(allf), '| without module header:', nomod, '| over 10,000 lines:', big, '| longest:', mx, 'lines')
print('keyword hits outside comments:', hits)
