"""Generate explicit links between witness batches and arithmetic batches."""
from pathlib import Path

audit = Path('/Users/adam/projects/math-projects/schur-numbers/docs/audits/s6-early-witness-2026-12-17')
indices = {}
for line in Path('research/retained78/witnesses.dat').read_text().splitlines():
    f = line.split()
    if len(f) == 5 and f[0].isdigit():
        k, m, *_ = map(int, f)
        indices[k, m] = len(indices)
assert len(indices) == 570
rows = [tuple(map(int, line.split())) for line in (audit/'large-retained78.txt').read_text().splitlines()]
assert len(rows) == 1404
out = '''import ClassicalSchur.Retained78Arithmetic
import ClassicalSchur.Retained78Witnesses

/-! Links each supplied arithmetic record to the corresponding checked reserve
witnesses. Coverage and the mathematical colouring bridge remain separate. -/
namespace ClassicalSchur.Retained78Links
abbrev A := ClassicalSchur.Retained78Arithmetic
abbrev W := ClassicalSchur.Retained78Witnesses
'''
# Namespaces cannot be abbreviated as types; use `open` and fully qualified
# identifiers for the generated batch references.
out = out.replace('abbrev A := ClassicalSchur.Retained78Arithmetic\nabbrev W := ClassicalSchur.Retained78Witnesses\n', '')
out += '''
instance : Inhabited ClassicalSchur.Retained78Arithmetic.Entry := ⟨⟨0,0,0,0,0,0,0,0⟩⟩
instance : Inhabited ClassicalSchur.Retained78Witnesses.Entry := ⟨⟨0,0,0,0⟩⟩

structure Link where
  c : Nat
  e : Nat
  arithmetic : ClassicalSchur.Retained78Arithmetic.Entry
  wc : ClassicalSchur.Retained78Witnesses.Entry
  we : ClassicalSchur.Retained78Witnesses.Entry
  w1 : ClassicalSchur.Retained78Witnesses.Entry
  w2 : ClassicalSchur.Retained78Witnesses.Entry
  w3 : ClassicalSchur.Retained78Witnesses.Entry

def matchBudget (w : ClassicalSchur.Retained78Witnesses.Entry) (kind mask budget : Nat) : Bool :=
  w.kind = kind && w.mask = mask && 29 - w.reserve / 2 = budget

def good (x : Link) : Bool :=
  matchBudget x.wc 0 x.c x.arithmetic.bc && matchBudget x.we 1 x.e x.arithmetic.be &&
  matchBudget x.w1 2 x.arithmetic.d1 x.arithmetic.b1 &&
  matchBudget x.w2 2 x.arithmetic.d2 x.arithmetic.b2 &&
  matchBudget x.w3 2 x.arithmetic.d3 x.arithmetic.b3

/-- A lower bound on an available reserve gives an upper bound for the clean
budget under the four-colour Ramsey inequality. -/
theorem reserve_budget (j t : Nat) (h : 2*j+t ≤ 59) :
    j ≤ 29 - t/2 := by omega

set_option maxRecDepth 100000
set_option maxHeartbeats 0

'''
def wref(kind, mask):
    n = indices[kind, mask]
    return f'(ClassicalSchur.Retained78Witnesses.batch{n//10}.getD {n%10} default)'

for start in range(0, len(rows), 39):
    i = start // 39
    items = []
    for n, (c, e, d1, d2, d3) in enumerate(rows[start:start+39]):
        a = f'(ClassicalSchur.Retained78Arithmetic.batch{i}.getD {n} default)'
        refs = [wref(0,c), wref(1,e), wref(2,d1), wref(2,d2), wref(2,d3)]
        items.append('⟨' + ', '.join([str(c), str(e), a, *refs]) + '⟩')
    out += f'def batch{i} : List Link := [\n  ' + ',\n  '.join(items) + '\n]\n'
    out += f'theorem batch{i}_checked : batch{i}.all good = true := by decide\n\n'
out += 'end ClassicalSchur.Retained78Links\n'
Path('lean/ClassicalSchur/Retained78Links.lean').write_text(out)
