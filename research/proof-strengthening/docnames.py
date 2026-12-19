import sys, pathlib, subprocess
from markdown_it import MarkdownIt
root = pathlib.Path(sys.argv[1]); names_file = sys.argv[2]
names = [l.split('\t') for l in open(names_file).read().splitlines()]
full = {n for n, k, m in names}
ok = set("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_.'₀₁₂₃₄₅₆₇₈₉")
def suffix_hits(s):
    return [n for n in full if n == s or n.endswith('.' + s)]
md = MarkdownIt()
files = subprocess.run(['git','ls-files','*.md'], cwd=root, capture_output=True, text=True).stdout.split()
missing = {}
found = 0
def walk(tokens):
    for t in tokens:
        yield t
        if t.children: yield from walk(t.children)
for f in files:
    text = (root / f).read_text()
    for t in walk(md.parse(text)):
        if t.type == 'code_inline':
            s = t.content.strip()
            if not s or any(ch not in ok for ch in s): continue
            if not any(ch == '_' for ch in s) and '.' not in s: continue  # skip plain words
            if s.endswith(('.lean','.py','.md','.txt','.json','.csv','.sh','.toml','.yml')) or '/' in s: continue
            if s[0].isdigit(): continue
            if suffix_hits(s): found += 1
            else: missing.setdefault(s, set()).add(f)
print('resolved', found)
for s, fs in sorted(missing.items()):
    print(f'MISSING {s}  <- {", ".join(sorted(fs))}')
