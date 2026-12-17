"""Standalone deterministic verification. No catalogue or database needed."""
from pathlib import Path
from math import gcd, prod
from collections import Counter

lists = [set()] + [set(s) for s in Path(__file__).with_name("box.txt").read_text().split()]
assert len(lists) == 546
colours = "123456"
assert all(s and s <= set(colours) for s in lists[1:])
first = [next(i for i, s in enumerate(lists) if c in s) for c in colours]
assert first == sorted(first) and all(len(lists[i]) == 1 for i in first)
tested = 0
for i in range(1, 273):
    for j in range(i, 546-i):
        assert not lists[i] & lists[j] & lists[i+j], (i, j)
        tested += 1
print("sums", tested, "first", first, "sizes", Counter(map(len,lists[1:])))
print("canonical choices", prod(map(len,lists[1:])))
for name, indices in [
    ("all", range(1,274)), ("central", range(216,274)),
    ("13,39", [i for i in range(1,274) if gcd(i,546) in (13,39)]),
    ("39,42", [i for i in range(1,274) if gcd(i,546) in (39,42)]),
]:
    print(name, [sum(lists[i] == lists[546-i] == {c} for i in indices) for c in colours])
