"""Generate finite retained-grid arithmetic checks from the supplied data.

The generated checks use the witness sizes as inputs. They do not prove the
witnesses valid and do not establish that the retained rows are exhaustive.
"""
from pathlib import Path

audit = Path('/Users/adam/projects/math-projects/schur-numbers/docs/audits/s6-early-witness-2026-12-17')
table = {}
for line in Path('research/retained78/witnesses.dat').read_text().splitlines():
    f = line.split()
    if len(f) == 5 and f[0].isdigit():
        k, m, t, _, _ = map(int, f)
        table[k, m] = 29 - t // 2
rows = []
for line in (audit / 'large-retained78.txt').read_text().splitlines():
    c, e, d1, d2, d3 = map(int, line.split())
    rows.append((d1, d2, d3, table[0,c], table[1,e],
                 table[2,d1], table[2,d2], table[2,d3]))
assert len(rows) == 1404
out = '''import Mathlib

/-! Arithmetic check on explicit retained 78-cycle grids. The inputs are
budget bounds obtained from proposed reserve witnesses. Witness validity,
the colour-to-budget bridge, and coverage of all partitions are separate. -/
namespace ClassicalSchur.Retained78Arithmetic

structure Entry where
  d1 : Nat
  d2 : Nat
  d3 : Nat
  bc : Nat
  be : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat

def score (e : Entry) : Nat :=
  7*e.bc + 2*(e.bc/2) + 2*(13*e.be/7) + 13*(e.b1+e.b2+e.b3)

def good (e : Entry) : Bool :=
  0 < e.d1 && 0 < e.d2 && 0 < e.d3 &&
  22 ≤ e.b1 && e.b1 ≤ 27 && 22 ≤ e.b2 && e.b2 ≤ 27 &&
  22 ≤ e.b3 && e.b3 ≤ 27 &&
  ((if Nat.land e.d1 183251937962 = 0 then 0 else 1) +
   (if Nat.land e.d2 183251937962 = 0 then 0 else 1) +
   (if Nat.land e.d3 183251937962 = 0 then 0 else 1) : Nat) ≥ 2 &&
  1248 ≤ score e && score e < 1253 + (if e.be = 27 then 2 else 0)

theorem good_score (e : Entry) (h : good e = true) :
    1248 ≤ score e ∧ score e < 1248 + 5 + (if e.be = 27 then 2 else 0) := by
  simp [good] at h
  omega

set_option maxRecDepth 100000
set_option maxHeartbeats 0

'''
for start in range(0, len(rows), 39):
    i = start // 39
    data = ',\n  '.join('⟨' + ', '.join(map(str, r)) + '⟩' for r in rows[start:start+39])
    out += f'def batch{i} : List Entry := [\n  {data}\n]\n'
    out += f'theorem batch{i}_checked : batch{i}.all good = true := by decide\n\n'
out += 'end ClassicalSchur.Retained78Arithmetic\n'
Path('lean/ClassicalSchur/Retained78Arithmetic.lean').write_text(out)
