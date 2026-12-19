"""Regenerate the checked data for the number of proper unit images.

The default checks the tracked certificate byte for byte. Use --output-dir
DIR to write a fresh copy. Only the standard library is required.
"""

from argparse import ArgumentParser
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
IMAGES = run_path(str(HERE / "unit_images.py"))
MODULES = IMAGES["MODULES"]
SITES = IMAGES["SITES"]
UNITS = IMAGES["UNITS"]
FREE = IMAGES["FREE"]
require = IMAGES["require"]
NAME = "UnitGapCert545.lean"

# Each 12-image specimen starts from a public two-word feasibility witness.
# The entries give the source row, witness unit, and transport unit.
SEEDS = {
    1: (4, 85, 85),
    11: (11, 19, 1),
    12: (12, 319, 1),
    2: (3, 241, 499),
    8: (5, 43, 37),
}

# Each list is indexed by the desired number of good residues. Position
# and new colour are in the original one-based sites and zero-based labels.
EDITS = {
    1: [
        ((10, 1),),
        ((399, 0), (466, 0)),
        ((285, 0), (422, 4)),
        ((277, 3), (466, 0)),
        ((445, 2),),
        ((428, 5),),
        ((320, 0),),
        ((285, 0),),
        ((178, 1), (383, 1)),
        ((277, 3),),
    ],
    8: [
        ((10, 1),),
        ((478, 5), (542, 2)),
        ((274, 1), (415, 0)),
        ((274, 1), (369, 5)),
        ((274, 1), (375, 2)),
        ((369, 5),),
        ((375, 2),),
        ((274, 1),),
        ((523, 1),),
        ((448, 5),),
        ((338, 0), (516, 2)),
    ],
}


def specimen(cores, j):
    origin, seed, transport = SEEDS[j]
    core = cores[origin - 1]
    image = bytearray(core[i * seed % 546] for i in range(546))
    tree, _ = IMAGES["solve"](cores, image)
    for destination in IMAGES["destinations"](tree):
        source = IMAGES["witness"](cores, core, seed, destination, True)
        if source is not None:
            break
    else:
        raise ValueError(f"no seed for pattern {j}")
    target = cores[j - 1]
    word = bytearray(source[i * transport % 546] for i in range(546))
    names = bytes(word[target.index(d)] for d in range(6))
    require(len(set(names)) == 6, "transport does not give six distinct names")
    result = bytes([FREE] + [names.index(word[i]) for i in SITES])
    require(all(target[i] in (FREE, result[i]) for i in SITES), "pin mismatch")
    return result


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def modular_sums(mask):
    """All unordered pairs of enabled summands with an enabled result."""
    for a in bits(mask):
        sums = ((mask << a) | (mask >> (546 - a))) & mask
        for c in bits(sums):
            b = (c - a) % 546
            if a <= b:
                yield a, b


def domain(core, d, pairs, k):
    def weight(a, b):
        return sum(a * v % 546 + b * v % 546 < 546 for _, v in pairs)

    pins = sum(1 << i for i in SITES if core[i] == d)
    allowed = pins
    hints = []
    for i in SITES:
        if core[i] != FREE:
            continue
        for a, b in modular_sums(pins | (1 << i)):
            if weight(a, b) >= k:
                hints.append((a, b))
                break
        else:
            allowed |= 1 << i
    for a, b in modular_sums(allowed):
        require(not 0 < weight(a, b) < k, "unresolved modular sum")
    return allowed, hints


def clash(word, u):
    """A positive ordinary sum in this image, or the zero sentinel."""
    masks = [0] * 6
    for i in SITES:
        masks[word[u * i % 546]] |= 1 << i
    for m in masks:
        for a in bits(m):
            sums = (m << a) & m
            if sums:
                return a, next(bits(sums)) - a
    return 0, 0


def packed(word):
    return hex(sum(word[i] << (3 * i) for i in SITES))


def pair_list(pairs, indent):
    rows = [", ".join(f"({a}, {b})" for a, b in pairs[i:i+7])
            for i in range(0, len(pairs), 7)]
    return "[" + (",\n" + " " * indent).join(rows) + "]"


def row(cores, j):
    word = specimen(cores, j)
    pairs = [(u, pow(u, -1, 546)) for u in UNITS if clash(word, u) == (0, 0)]
    require(len(pairs) == 12 and pairs[0] == (1, 1), f"wrong pool at {j}")
    k = 3 if j in (1, 11, 12) else 2
    ds = [domain(cores[j - 1], d, pairs, k) for d in range(6)]
    require(sum(mask.bit_count() for mask, _ in ds) == 638, "unexpected number of candidates")
    masks = ",\n   ".join(f"({mask:#x},\n    {pair_list(hints, 5)})" for mask, hints in ds)
    core = f"cores[{j-1}]!"
    result = f"""private def pairs{j} : List (Nat × Nat) :=
  {pair_list(pairs, 3)}

private def seed{j} : Nat :=
  {packed(word)}

private theorem pool{j} : Pool {core} pairs{j} :=
  checkPool_sound (p := seed{j}) (by decide +kernel) (by decide +kernel)
    (by unfold checkPool; decide +kernel)

private def domains{j} : List Domain :=
  [{masks}]

theorem gap{j} : Gap {core} {k} :=
  gap_of_domains (ds := domains{j}) pool{j} (by decide +kernel)"""
    return result, word, pairs


def trials(cores, j, word, pairs):
    """Record an ordinary clash for each improper image and test the count."""
    results = []
    for n, edits in enumerate(EDITS[j]):
        v = bytearray(word)
        require(len(edits) <= 2, "too many edits")
        require(len({i for i, _ in edits}) == len(edits), "duplicate edit site")
        for i, d in edits:
            require(i in SITES and d in range(6), "invalid edit")
            require(cores[j - 1][i] == FREE and v[i] != d, "invalid free-site edit")
            v[i] = d
        xs = [clash(v, u) for u, _ in pairs]
        require(xs.count((0, 0)) == n and (n == 0 or xs[0] == (0, 0)), "wrong count")
        results.append(f"({pair_list(edits, 5)},\n    {pair_list(xs, 5)})")
    rows = ",\n   ".join(results)
    return f"""private def trials{j} : List Trial :=
  [{rows}]

theorem nearby{j} : Nearby cores[{j-1}]! {len(results)-1} :=
  checkNearby_sound (p := seed{j}) (rs := trials{j}) pool{j} (by decide +kernel)"""


def certificate():
    cores = [bytes([FREE]) + core for _, core, _ in IMAGES["patterns"]()]
    require(len(cores) == 23 and len(UNITS) == 144, "unexpected patterns or units")
    parts = ["""-- Generated by research/edit-bound-545/unit_spectrum.py
import ClassicalSchur.UnitGapCheck545

namespace ClassicalSchur.Locked545.ImageCheck"""]
    for j in SEEDS:
        data, word, pairs = row(cores, j)
        parts.append(data)
        if j in EDITS:
            parts.append(trials(cores, j, word, pairs))
    parts.append("end ClassicalSchur.Locked545.ImageCheck\n")
    return "\n\n".join(parts).encode()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path)
    args = parser.parse_args()
    data = certificate()
    if args.output_dir:
        (args.output_dir / NAME).write_bytes(data)
    else:
        require(data == (MODULES / NAME).read_bytes(), f"stale certificate {NAME}")
    print(f"{NAME} — {len(SEEDS)} patterns, {len(data)} bytes")


if __name__ == "__main__":
    main()
