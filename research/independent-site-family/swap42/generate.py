"""Generate the Lean certificate from the retained, externally audited rows."""
from pathlib import Path
from itertools import combinations
from hashlib import sha256

root = Path(__file__).resolve().parents[3]
source = root.parent / 'schur-numbers/docs/audits/s6-early-witness-2026-12-17/remaining-overlap12.dat'
target = root / 'lean/ClassicalSchur/Swap42Certificate.lean'
rows = []
assert sha256(source.read_bytes()).hexdigest() == 'be746e0313d89e9833af8b41ddd68f3d8fcbb3c2968c816b08e4ba42b5b47729'
for line in source.read_text().splitlines():
    *nums, status = line.split()
    assert status in ('fit', 'unknown')
    row = tuple(map(int, nums))
    assert len(row) == 6 and row[0] in (905, 3109, 3237)
    rows.append(row)
assert len(rows) == len(set(rows)) == 85

marks = []
for signature, p, swaps in ((905,8060929023,[(4,18),(5,33)]), (3109,906340348623,[(1,15)])):
    base = {i for i in range(42) if p >> i & 1}
    assert len(base) == 18
    for bits in range(1 << len(swaps)):
        points = set(base)
        for i, (x,y) in enumerate(swaps):
            assert x in base and y not in base and (x-y) % 14 == 0
            if bits >> i & 1:
                points.remove(x); points.add(y)
        marks.append((signature, sorted(points)))

def ls(xs): return '[' + ', '.join(map(str,xs)) + ']'
text = '''import Mathlib

/-! Finite witness checks for the retained 42-cycle assignments. The data
are not a proof that the retained list covers every admissible assignment. -/
namespace ClassicalSchur.Swap42Certificate

def distance (x y : ℕ) : ℕ := min (y - x) (42 - (y - x))
def monochrome (m x y z : ℕ) : Prop :=
  Nat.testBit m (distance x y) = true ∧ Nat.testBit m (distance y z) = true ∧
  Nat.testBit m (distance x z) = true
instance (m x y z : ℕ) : Decidable (monochrome m x y z) := by
  unfold monochrome
  infer_instance
def clean (points colours : List ℕ) : Prop :=
  ∀ x ∈ points, ∀ y ∈ points, ∀ z ∈ points, x < y → y < z →
    ∀ m ∈ colours, ¬ monochrome m x y z
instance (p c : List ℕ) : Decidable (clean p c) := by
  unfold clean
  infer_instance

/-- A three-distance pattern is a bitset of the distances in a triangle. -/
def pattern (x y z : ℕ) : ℕ :=
  2 ^ distance x y ||| 2 ^ distance y z ||| 2 ^ distance x z
def patternClean (patterns colours : List ℕ) : Bool :=
  patterns.all fun t => colours.all fun m => m &&& t != t
def covers (points patterns : List ℕ) : Bool :=
  points.all fun x => points.all fun y => points.all fun z =>
    if x < y ∧ y < z then patterns.contains (pattern x y z) else true

set_option maxRecDepth 100000 in
theorem patternClean_sound (points patterns colours : List ℕ)
    (hc : covers points patterns = true) (hp : patternClean patterns colours = true) :
    clean points colours := by
  simp only [covers, List.all_eq_true] at hc
  simp only [patternClean, List.all_eq_true] at hp
  intro x hx y hy z hz hxy hyz m hm hmono
  have ht := hc x hx y hy z hz
  have horder : x < y ∧ y < z := ⟨hxy, hyz⟩
  simp only [if_pos horder, List.contains_iff_mem] at ht
  have hnot := hp (pattern x y z) ht m hm
  simp only [bne_iff_ne] at hnot
  apply hnot
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_land, pattern, Nat.testBit_lor]
  rcases hmono with ⟨h1,h2,h3⟩
  by_cases hix : i = distance x y <;>
  by_cases hiy : i = distance y z <;>
  by_cases hiz : i = distance x z <;>
  simp_all [Nat.testBit_two_pow]
  aesop

'''
for i, (_, points) in enumerate(marks):
    text += f'def mark{i} : List ℕ := {ls(points)}\n'
    patterns = set()
    for x,y,z in combinations(points, 3):
        ds = [min(y-x,42-(y-x)), min(z-y,42-(z-y)), min(z-x,42-(z-x))]
        patterns.add(sum(1 << d for d in set(ds)))
    text += f'def patterns{i} : List ℕ := {ls(sorted(patterns))}\n'
text += '\ndef assignments : List (ℕ × List ℕ) := [\n'
text += ',\n'.join(f'  ({row[0]}, {ls(row[1:])})' for row in rows)
text += '\n]\n\n'
text += '''def allChecks (r : ℕ × List ℕ) : Bool :=
  if r.1 = 905 then patternClean patterns0 r.2 && patternClean patterns1 r.2 &&
    patternClean patterns2 r.2 && patternClean patterns3 r.2
  else patternClean patterns4 r.2 && patternClean patterns5 r.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem retained_checks : assignments.all allChecks = true := by decide

theorem retained_count : assignments.length = 85 := by decide
theorem witness_count : (assignments.map (fun r => if r.1 = 905 then 4 else 2)).sum = 196 := by decide
theorem retained_signatures : assignments.all (fun r => r.1 == 905 || r.1 == 3109 || r.1 == 3237) = true := by decide

def validAssignment (r : ℕ × List ℕ) : Bool :=
  (List.range 21).all fun i => (r.2.filter fun m => Nat.testBit m (i + 1)).length == 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem retained_assignments_valid : assignments.all validAssignment = true := by decide

theorem mark_sizes : [mark0.length, mark1.length, mark2.length, mark3.length,
    mark4.length, mark5.length] = [18,18,18,18,18,18] := by decide
theorem original_mark_masks :
    mark0.toFinset = (Finset.range 42).filter (fun i => Nat.testBit 8060929023 i) ∧
    mark4.toFinset = (Finset.range 42).filter (fun i => Nat.testBit 906340348623 i) := by decide
theorem swaps : mark1.toFinset = insert 18 (mark0.toFinset.erase 4) ∧
    mark2.toFinset = insert 33 (mark0.toFinset.erase 5) ∧
    mark3.toFinset = insert 33 ((insert 18 (mark0.toFinset.erase 4)).erase 5) ∧
    mark5.toFinset = insert 15 (mark4.toFinset.erase 1) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mark0_coverage : covers mark0 patterns0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mark1_coverage : covers mark1 patterns1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mark2_coverage : covers mark2 patterns2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mark3_coverage : covers mark3 patterns3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mark4_coverage : covers mark4 patterns4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mark5_coverage : covers mark5 patterns5 = true := by decide

theorem retained_clean (r : ℕ × List ℕ) (hr : r ∈ assignments) :
    if r.1 = 905 then clean mark0 r.2 ∧ clean mark1 r.2 ∧
      clean mark2 r.2 ∧ clean mark3 r.2
    else clean mark4 r.2 ∧ clean mark5 r.2 := by
  have h := List.all_eq_true.mp retained_checks r hr
  simp only [allChecks] at h
  split_ifs at h ⊢ with hs
  · simp only [Bool.and_eq_true] at h
    exact ⟨patternClean_sound _ _ _ mark0_coverage h.1.1.1,
      patternClean_sound _ _ _ mark1_coverage h.1.1.2,
      patternClean_sound _ _ _ mark2_coverage h.1.2,
      patternClean_sound _ _ _ mark3_coverage h.2⟩
  · simp only [Bool.and_eq_true] at h
    exact ⟨patternClean_sound _ _ _ mark4_coverage h.1,
      patternClean_sound _ _ _ mark5_coverage h.2⟩

end ClassicalSchur.Swap42Certificate
'''
target.write_text(text)
print(f'{target}: {len(rows)} assignments, {len(marks)} mark variants')
