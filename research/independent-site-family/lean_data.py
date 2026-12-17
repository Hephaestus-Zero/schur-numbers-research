"""Rebuild the compact, kernel-checked witness data for ClassicalSchur.Family545."""
from pathlib import Path
from itertools import product

here = Path(__file__).resolve().parent
rows = [line.split() for line in (here/'families.txt').read_text().splitlines()]
special = [i for i, col in enumerate(zip(*rows),1) if len(set(col))>1]
owner = {}
for j,row in enumerate(rows):
    for v in product(*(row[i-1] for i in special)):
        owner.setdefault(v,j)
cases = sorted(owner)
assert len(rows)==8 and len(special)==7 and len(cases)==60
def packed(xs):
    return hex(sum(x << (3*j) for j,x in enumerate(xs)))
def vec(xs):
    return '!['+',\n    '.join(xs)+']'
def mask(row,skip=()):
    return [hex(sum(1<<i for i,cell in enumerate(row,1) if str(c) in cell and i not in skip))
            for c in range(1,7)]
print('private def position : Fin 7 → ℕ := !['+', '.join(map(str,special))+']')
print('private def index (i : ℕ) : Option (Fin 7) :=')
for j,i in enumerate(special):
    print(f'  if i = {i} then some {j} else')
print('  none\n')
print('private def columns : Fin 7 → ℕ :=\n  '+vec(packed(int(v[i])-1 for v in cases) for i in range(7)))
print('\nprivate def owners : ℕ := '+packed(owner[v] for v in cases))
print('\nprivate def sharedBits : Fin 6 → ℕ :=\n  '+vec(mask(rows[0],special)))
print('\nprivate def allowed : Fin 8 → Fin 6 → ℕ := fun j =>')
for j,row in enumerate(rows):
    print((f'  if j = {j} then ' if j<7 else '  ')+vec(mask(row))+(' else' if j<7 else ''))
