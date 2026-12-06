#!/usr/bin/env python3
"""Mechanical port of the import closure of FleetPowerfulNumbers to Lean's module system.

Usage: port.py <source checkout> <destination repository> <closure list output> <.lake/packages> <public|all>

The closure is computed by following `import` lines from `FleetPowerfulNumbers`; modules whose
first component is Mathlib, Batteries or Lean are external. Each file keeps its path.

Two variants (argument 5). The repository was produced with `public`; `all` was tried and is
not used (PORTING.md).

Variant `public`:
  1. a line `module` and a blank line are inserted before the first `import` line (after the
     leading comment, which stays first);
  2. every `import X` of the leading import block becomes `public import X`;
  3. a blank line and the line `@[expose] public section` are inserted after the last import;
  4. (files that import individual package modules, not the root `Mathlib`) `public import`
     lines are added for the package modules that the file's imports reach only through a
     non-public import, computed from the import graph of the pinned packages (argument 4: the
     `.lake/packages` directory), after the comment line `-- added by the module-system port`;
  5. (files that contain a `private` declaration) the two lines
     `set_option backward.privateInPublic true` and `set_option backward.privateInPublic.warn false`
     are inserted after `@[expose] public section`;
  6. a line starting `private instance :` (an unnamed private instance) becomes
     `instance portInst_<module name with _>_<k> :`. In a file that is not a module such an
     instance is used by instance search in every file that imports it; a module does not
     export a private instance. The generated name is unique to the file;
  7. the individual edits of edits.py (`import all` lines, text replacements);
  8. in the leading comment, the author's name (given there with a middle initial) is written
     in full, `James Campbell Ross Stuart Kerr`.

Variant `all`:
  1. `module`, a blank line and `import all PortPrelude` before the first import;
  2. every `import X` becomes `import all X`;
  and a generated `PortPrelude` that is `import all` of every package module reached.

A file that already has a `module` header is copied unchanged. Nothing else is touched.
"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from edits import IMPORT_ALL, REPLACE

src, dst, lst, pkgs, variant = sys.argv[1:6]
assert variant in ('public', 'all')
EXTERNAL = ('Mathlib', 'Batteries', 'Lean', 'Std', 'Aesop', 'Qq', 'Init')
IMPORT = re.compile(r'^import\s+(\S+)\s*$')
SHORT_NAME = 'James C' + '. Kerr'


def header_split(lines):
    """Return (index of first import line, index of last import line).
    Everything before the first import must be blank lines or ordinary comments."""
    i = 0
    depth = 0
    first = None
    last = None
    n = len(lines)
    while i < n:
        l = lines[i]
        if depth > 0:
            depth += l.count('/-') - l.count('-/')
            i += 1
            continue
        s = l.strip()
        if s == '' or s.startswith('--'):
            i += 1
            continue
        if s.startswith('/-'):
            if first is None:
                assert not s.startswith('/-!') and not s.startswith('/--'), ('doc before import', l)
            else:
                break  # a comment after the import block ends the block
            depth = l.count('/-') - l.count('-/')
            i += 1
            continue
        if IMPORT.match(l):
            if first is None:
                first = i
            last = i
            i += 1
            continue
        break
    return first, last



# ---- import graph of the pinned packages (rule 4) ----
HDR = re.compile(r'^(public\s+)?(meta\s+)?import\s+(all\s+)?(\S+)\s*$')
PKG = {}  # module -> (is_module, [(name, is_public)])
for pkg in sorted(os.listdir(pkgs)):
    base = os.path.join(pkgs, pkg)
    for root, dirs, files in os.walk(base):
        dirs[:] = [d for d in dirs if not d.startswith('.') and d not in ('test', 'tests', 'MathlibTest', 'docs', 'scripts', 'Archive', 'Counterexamples', 'widget', 'build')]
        for f in files:
            if not f.endswith('.lean'):
                continue
            p = os.path.join(root, f)
            name = os.path.relpath(p, base)[:-5].replace(os.sep, '.')
            imps = []
            is_mod = False
            depth = 0
            for l in open(p, encoding='utf-8', errors='replace'):
                if depth > 0:
                    depth += l.count('/-') - l.count('-/')
                    continue
                t = l.split('--')[0].strip()
                if t == '':
                    continue
                if t.startswith('/-'):
                    depth = l.count('/-') - l.count('-/')
                    continue
                if t == 'module':
                    is_mod = True
                    continue
                if t == 'prelude':
                    continue
                mm = HDR.match(t)
                if not mm:
                    break
                imps.append((mm.group(4), bool(mm.group(1))))
            if name not in PKG:
                PKG[name] = (is_mod, imps)


def closure(starts, public_only):
    seen_ = set()
    st = [x for x in starts if x in PKG]
    while st:
        x = st.pop()
        if x in seen_:
            continue
        seen_.add(x)
        is_mod, imps = PKG[x]
        for n, pub in imps:
            if n in PKG and n not in seen_ and (pub or not public_only or not is_mod):
                st.append(n)
    return seen_


_pub_cache = {}


def pub_closure(x):
    if x not in _pub_cache:
        _pub_cache[x] = closure([x], True)
    return _pub_cache[x]


def hidden_imports(direct):
    full = closure(direct, False)
    pub = closure(direct, True)
    hidden = full - pub
    order = sorted(hidden, key=lambda h: (-len(pub_closure(h) & hidden), h))
    covered = set()
    add = []
    for h in order:
        if h in covered:
            continue
        add.append(h)
        covered |= pub_closure(h)
    return sorted(add)


seen = {}
stack = ['FleetPowerfulNumbers']
while stack:
    m = stack.pop()
    if m in seen:
        continue
    p = os.path.join(src, m.replace('.', '/') + '.lean')
    text = open(p, encoding='utf-8').read()
    seen[m] = text
    for l in text.split('\n'):
        mm = re.match(r'^(?:public\s+)?import\s+(\S+)\s*$', l)
        if mm and mm.group(1).split('.')[0] not in EXTERNAL:
            stack.append(mm.group(1))

already = []
ext_direct = set()
n_extra = {}
with_private = []
n_inst = {}
n_name = []
for m, text in sorted(seen.items()):
    out_path = os.path.join(dst, m.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(out_path) or '.', exist_ok=True)
    lines = text.split('\n')
    if any(l.strip() == 'module' for l in lines[:40]):
        already.append(m)
        open(out_path, 'w', encoding='utf-8').write(text)
        continue
    first, last = header_split(lines)
    assert first is not None, m
    for j in range(first):
        if SHORT_NAME in lines[j]:
            lines[j] = lines[j].replace(SHORT_NAME, 'James Campbell Ross Stuart Kerr')
            n_name.append(m)
    assert not any(IMPORT.match(l) for l in lines[last + 1:]), ('late import', m)
    if variant == 'public':
        block = ['public ' + l if IMPORT.match(l) else l for l in lines[first:last + 1]]
        direct = [IMPORT.match(l).group(1) for l in lines[first:last + 1] if IMPORT.match(l)]
        ext = [d for d in direct if d.split('.')[0] in EXTERNAL]
        extra = []
        if ext and 'Mathlib' not in ext:
            add = [h for h in hidden_imports(ext) if h not in direct]
            if add:
                extra = ['-- added by the module-system port'] + ['public import ' + h for h in add]
                n_extra[m] = len(add)
        opts = []
        if re.search(r'^\s*(?:@\[[^\]]*\]\s*)?private\b', text, flags=re.M):
            opts = ['set_option backward.privateInPublic true',
                    'set_option backward.privateInPublic.warn false']
            with_private.append(m)
        ia = []
        if m in IMPORT_ALL:
            ia = ['-- added by the module-system port (individual edit, see PORTING.md)'] + [
                'import all ' + x for x in IMPORT_ALL[m]]
        body = lines[last + 1:]
        k = 0
        for j, l in enumerate(body):
            if l.startswith('private instance :'):
                k += 1
                body[j] = 'instance portInst_%s_%d :' % (m.replace('.', '_'), k) + l[len('private instance :'):]
        if k:
            n_inst[m] = k
        body = '\n'.join(body)
        for old_, new_, _why in REPLACE.get(m, []):
            assert body.count(old_) == 1, ('replace', m, old_[:40], body.count(old_))
            body = body.replace(old_, new_)
        note = []
        if m in IMPORT_ALL or m in REPLACE:
            what = []
            if m in IMPORT_ALL:
                what.append('`import all` of ' + ', '.join(IMPORT_ALL[m]))
            if m in REPLACE:
                what.append('%d proof step(s) rewritten' % len(REPLACE[m]))
            note = ['-- Changed for the port to the module system (palomar-powerful-numbers): '
                    + '; '.join(what) + '. No statement changed. See PORTING.md.']
        out = (lines[:first] + note + ['module', ''] + block + extra + ia
               + ['', '@[expose] public section'] + opts + [body])
    else:
        block = [re.sub(r'^import\s+', 'import all ', l) if IMPORT.match(l) else l for l in lines[first:last + 1]]
        for l in lines[first:last + 1]:
            mm = IMPORT.match(l)
            if mm and mm.group(1).split('.')[0] in EXTERNAL:
                ext_direct.add(mm.group(1))
        out = lines[:first] + ['module', '', 'import all PortPrelude'] + block + lines[last + 1:]
    open(out_path, 'w', encoding='utf-8').write('\n'.join(out))

open(lst, 'w').write('\n'.join(sorted(seen)) + '\n')
print(len(seen), 'modules ported;', 'already in the module system (copied unchanged):', already)

if variant == 'public':
    print('files with added imports (rule 4):', len(n_extra), '| lines added:', sum(n_extra.values()))
    print('files with the two options (rule 5):', len(with_private))
    print('private instances made public and named (rule 6):', sum(n_inst.values()), 'in', len(n_inst), 'files')
    print('author name written in full (rule 8):', len(n_name), 'files')
    print('individual edits: import all in', len(IMPORT_ALL), 'files; replacements in', len(REPLACE), 'files')
else:

    # ---- PortPrelude ----
    mods = sorted(closure(sorted(ext_direct | {'Mathlib'}), False))
    CH = 4000
    parts = [mods[i:i + CH] for i in range(0, len(mods), CH)]
    os.makedirs(os.path.join(dst, 'PortPrelude'), exist_ok=True)
    HEAD = ('/-\nGenerated by verification/port.py (see PORTING.md). `import all` of the modules of the pinned\n'
            'packages that the ported files reach, so that the ported files see them as files that are not\n'
            'modules do.\n-/\nmodule\n\n')
    for k, part in enumerate(parts, 1):
        open(os.path.join(dst, 'PortPrelude', 'Part%d.lean' % k), 'w').write(
            HEAD + ''.join('import all %s\n' % m for m in part))
    open(os.path.join(dst, 'PortPrelude.lean'), 'w').write(
        HEAD + ''.join('import all PortPrelude.Part%d\n' % k for k in range(1, len(parts) + 1)))
    print('PortPrelude:', len(mods), 'package modules in', len(parts), 'parts; direct package imports of the ported files:', len(ext_direct))
    skipped = sorted(d for d in ext_direct if d not in PKG)
    print('direct imports outside the packages directory (Lean core), not in PortPrelude:', skipped)
