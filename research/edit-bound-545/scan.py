"""Emit the distinct locked cores, or audit both public word lists with --public."""
import argparse
import hashlib
from collections import Counter
from functools import lru_cache
from itertools import compress
from pathlib import Path

HERE = Path(__file__).resolve().parent
PRODUCTS = HERE.parent / "independent-site-family/packing3072/products.txt"
COLOURS = b"012345"


@lru_cache(None)
def forbidden(mask):
    """Sums, positive differences and halves of even elements (ignore bit 0)."""
    bans = 0
    remaining = mask
    while remaining:
        i = (remaining & -remaining).bit_length() - 1
        bans |= (mask << i) | (mask >> i)
        if i % 2 == 0:
            bans |= 1 << (i // 2)
        remaining &= remaining - 1
    return bans


def peel(pins):
    """Keep a pin only if every other colour is forbidden by the current pins."""
    while True:
        bans = tuple(forbidden(x) for x in pins)
        assert all(not (x & b) for x, b in zip(pins, bans))
        keep = list(pins)
        for c in range(6):
            for d in range(6):
                if c != d:
                    keep[c] &= bans[d]
        if tuple(keep) == pins:
            assert all(pins)
            return sorted(pins, key=lambda x: x & -x)
        pins = tuple(keep)


def patterns():
    rows = PRODUCTS.read_text().split()
    assert len(rows) == 3072
    for row in rows:
        domains = bytes.fromhex(row)
        assert len(domains) == 545
        pins = [0] * 6
        for i, domain in enumerate(domains, 1):
            assert 1 <= domain <= 63
            if domain.bit_count() == 1:
                pins[domain.bit_length() - 1] |= 1 << i
        core = peel(tuple(pins))
        word = bytearray(b"." * 545)
        for c, mask in zip(COLOURS, core):
            for i in range(545):
                if mask >> (i + 1) & 1:
                    word[i] = c
        yield bytes(word)


def check_covers(cores):
    covers = [list(map(int, line.split())) for line in
              (HERE / "covers.out").read_text().splitlines() if "pairs" not in line]
    assert len(covers) == 5
    for labels in covers:
        assert len(set(labels)) == len(labels) == 9
        assert all(1 <= i <= 272 for i in labels)
        for p in cores:
            assert set(COLOURS) <= {p[i-1] for i in labels if p[i-1] == p[545-i]}


def matcher(cores):
    anchors = [[p.index(c) for c in COLOURS] for p in cores]
    masks = [bytes(c != ord(".") for c in p) for p in cores]
    cache = {}

    def match(w):
        # A prefix only suggests an alignment. Compare every pinned position.
        key = w[:131]
        if key in cache:
            j, expected = cache[key]
            if bytes(compress(w, masks[j])) == expected:
                return j + 1
        for j, p in enumerate(cores):
            names = bytes(w[i] for i in anchors[j])
            if len(set(names)) != 6:
                continue
            expected = p.replace(b".", b"").translate(bytes.maketrans(COLOURS, names))
            if bytes(compress(w, masks[j])) == expected:
                cache[key] = j, expected
                return j + 1
        return 0

    return match


def check_word(w):
    assert len(w) == 545 and bytes(dict.fromkeys(w)) == b"123456"
    masks = [0] * 6
    for i, c in enumerate(w, 1):
        masks[c - 49] |= 1 << i
    for mask in masks:
        remaining = mask
        while remaining:
            i = (remaining & -remaining).bit_length() - 1
            assert not mask & (mask << i)
            remaining &= remaining - 1


def scan(cores):
    match = matcher(cores)
    seen = set()
    counts = Counter()
    for filename in ("all-545-words.txt", "all-545-words-2.txt"):
        before = len(seen)
        for w in (HERE.parent / filename).read_bytes().splitlines():
            if w and not w.startswith(b"#"):
                check_word(w)
                assert w not in seen
                seen.add(w)
                counts[match(w)] += 1
        print(filename, len(seen) - before)
    print("public", len(seen), hashlib.sha256(b"".join(sorted(seen))).hexdigest())
    print("by core", sorted(counts.items()))
    print("unmatched", counts[0])
    assert counts[0] == 0


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--public", action="store_true", help="audit both public word lists")
    args = parser.parse_args()
    cores = list(dict.fromkeys(patterns()))
    assert len(cores) == 23
    if args.public:
        check_covers(cores)
        scan(cores)
    else:
        for p in cores:
            print(p.decode())


if __name__ == "__main__":
    main()
