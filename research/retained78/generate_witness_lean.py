"""Generate executable Lean checks for the explicit 78-cycle witnesses."""
from pathlib import Path

entries = []
for line in Path('research/retained78/witnesses.dat').read_text().splitlines():
    f = line.split()
    if len(f) == 5 and f[0].isdigit():
        k, m, t, lo, hi = map(int, f)
        entries.append((k, m, t, lo | hi << 64))
assert len(entries) == 570
core = sum(1 << (i-1) for i in (8, 10, 11, 12, 16, 33, 34, 37))
out = '''import Mathlib

/-! Finite checks on the provided reserve witnesses. These do not establish
coverage of all partitions or the bridge from colourings to reserves. -/
namespace ClassicalSchur.Retained78Witnesses

structure Entry where
  kind : Nat
  mask : Nat
  reserve : Nat
  witness : Nat

def core : Nat := CORE
def gap (n : Nat) : Nat := min n (78-n)
def testDistance (mask d : Nat) : Bool := mask.testBit (gap d - 1)
def positions (w : Nat) : List Nat := (List.range 78).filter w.testBit
def allowed (e : Entry) (x : Nat) : Bool :=
  x > 0 && (testDistance (Nat.lor e.mask (if e.kind = 0 then core else 0)) x ||
    (e.kind = 1 && x = 26))
def distances (e : Entry) : Nat :=
  Nat.lor e.mask (if e.kind = 0 then core else if e.kind = 1 then 2^25 else 0)
def triangle (x y z : Nat) : Bool :=
  let d1 := gap (y-x)
  let d2 := gap (z-x)
  let d3 := gap (z-y)
  (d1 = 26 && d2 = 26 && d3 = 26) ||
    (testDistance (Nat.lor core (2^35)) (y-x) &&
     testDistance (Nat.lor core (2^35)) (z-x) &&
     testDistance (Nat.lor core (2^35)) (z-y))
def good (e : Entry) : Bool := Id.run do
  let xs := positions e.witness
  if e.kind > 2 || e.witness ≥ 2^78 || xs.length < e.reserve then return false
  if !xs.all (allowed e) then return false
  if !xs.all (fun x => xs.all (fun y => x ≥ y || !testDistance (distances e) (y-x))) then return false
  if !xs.all (fun x => xs.all (fun y => xs.all (fun z =>
      x ≥ y || y ≥ z || !triangle x y z))) then return false
  return true

set_option maxRecDepth 100000
set_option maxHeartbeats 0

'''.replace('CORE', str(core))
for start in range(0, len(entries), 10):
    i = start // 10
    data = ',\n  '.join('⟨' + ', '.join(map(str, r)) + '⟩' for r in entries[start:start+10])
    out += f'def batch{i} : List Entry := [\n  {data}\n]\n'
    out += f'theorem batch{i}_checked : batch{i}.all good = true := by decide\n\n'
out += 'end ClassicalSchur.Retained78Witnesses\n'
Path('lean/ClassicalSchur/Retained78Witnesses.lean').write_text(out)
