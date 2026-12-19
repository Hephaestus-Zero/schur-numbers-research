"""Generate the kernel-checked proof trees for proper images modulo 546.

Run with --output-dir DIR to write both candidate modules. By default
check the tracked certificates byte for byte. The search uses no SAT solver.
"""

from argparse import ArgumentParser
from math import gcd
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
SOURCE = run_path(str(HERE / "three_source.py"))
patterns = SOURCE["patterns"]
require = SOURCE["require"]
MODULES = HERE.parents[1] / "lean/ClassicalSchur"
UNITS = [u for u in range(1, 546) if gcd(u, 546) == 1]
COLOURS = range(6)
SITES = range(1, 546)
FREE = 6


def forbidden(mask):
    """Sums, positive differences and exact halves of sites of one colour."""
    remaining = mask
    blocked = 0
    while remaining:
        bit = remaining & -remaining
        remaining -= bit
        i = bit.bit_length() - 1
        blocked |= (mask << i) | (mask >> i)
        if i % 2 == 0:
            blocked |= 1 << (i // 2)
    return blocked


def clash(word, i, colour):
    """Exhibit the ordinary sum that rules out assigning this colour to i."""
    def leaf(a, b):
        return ("clash", a, b, colour), {a, b, a + b}

    if 2 * i <= 545 and word[2 * i] == colour:
        return leaf(i, i)
    if i % 2 == 0 and word[i // 2] == colour:
        return leaf(i // 2, i // 2)
    for a in range(1, max(i // 2 + 1, 546 - i)):
        if word[a] == colour:
            if 2 * a <= i and word[i - a] == colour:
                return leaf(a, i - a)
            if i + a <= 545 and word[i + a] == colour:
                return leaf(i, a)
    raise ValueError(f"missing clash at {i} in colour {colour}")


def target(cores, word):
    """Use the first pin of each hue to guess the destination permutation."""
    for j, core in enumerate(cores):
        rho = [word[core.index(c)] for c in COLOURS]
        if sorted(rho) != list(COLOURS):
            continue
        if all(c == FREE or word[i] == rho[c] for i, c in enumerate(core)):
            packed = sum(d << (3 * c) for c, d in enumerate(rho))
            return ("target", j, packed), {i for i in SITES if core[i] != FREE}
    return None


def branch(i, children, explain):
    """Keep only splits used by their children. Fill banned colours by clashes."""
    for tree, reads in children.values():
        if i not in reads:
            return tree, reads
    reads = set()
    trees = []
    for c in COLOURS:
        child, sites = children[c] if c in children else explain(i, c)
        trees.append(child)
        reads.update(sites)
    reads.discard(i)
    return ("branch", i, *trees), reads


def constraints(word, unit):
    """Ordinary-sum obstructions at each site, in the coordinates of word.

    For the membership proof word is the image. With a unit supplied, word
    is the source and a clash in either orientation can rule out a colour.
    """
    masks = [sum(1 << i for i in SITES if word[i] == c) for c in COLOURS]
    blocked = [forbidden(mask) for mask in masks]
    if unit is None:
        return masks, blocked, lambda i, c: clash(word, i, c)

    inverse = pow(unit, -1, 546)
    image = bytearray(word[unit * i % 546] for i in range(546))
    combined = []
    for c in COLOURS:
        bans = forbidden(sum(1 << i for i in SITES if image[i] == c))
        mapped = sum(1 << (unit * i % 546) for i in SITES if (bans >> i) & 1)
        combined.append(blocked[c] | mapped)

    def explain(i, c):
        if (blocked[c] >> i) & 1:
            leaf, reads = clash(word, i, c)
            return ("sourceClash", *leaf[1:]), reads
        leaf, reads = clash(image, inverse * i % 546, c)
        return ("imageClash", *leaf[1:]), {unit * j % 546 for j in reads}

    return masks, combined, explain


def solve(cores, word, can_guess=True, unit=None):
    """One free split per path suffices after propagating singleton choices."""
    masks, blocked, explain = constraints(word, unit)
    for c in COLOURS:
        bad = masks[c] & blocked[c]
        if bad:
            return explain((bad & -bad).bit_length() - 1, c)
    if unit is None and (result := target(cores, word)):
        return result
    choices = {}
    forced = {}
    for i in SITES:
        if word[i] != FREE:
            continue
        allowed = [c for c in COLOURS if not (blocked[c] >> i) & 1]
        if not allowed:
            return branch(i, {}, explain)
        if len(allowed) == 1:
            forced[i] = allowed[0]
        else:
            choices[i] = allowed
    if forced:
        filled = word.copy()
        for i, c in forced.items():
            filled[i] = c
        child = solve(cores, filled, can_guess, unit)
        if child is None:
            return None
        for i, c in reversed(forced.items()):
            if i in child[1]:
                child = branch(i, {c: child}, explain)
        return child
    if can_guess:
        for i in sorted(choices, key=lambda j: len(choices[j])):
            children = {}
            for c in choices[i]:
                filled = word.copy()
                filled[i] = c
                child = solve(cores, filled, False, unit)
                if child is None:
                    break
                children[c] = child
            else:
                return branch(i, children, explain)
    return None


def render(tree):
    if tree[0] == "branch":
        subtrees = " ".join(f"({render(t)})" for t in tree[2:])
        return f".branch {tree[1]} {subtrees}"
    return "." + " ".join(map(str, tree))


def destinations(tree):
    if tree[0] == "target":
        yield tree[1:]
    if tree[0] == "branch":
        for child in tree[2:]:
            yield from destinations(child)


def witness(cores, k, u, destination, both):
    """Align the target pins, then choose a site of smallest remaining domain."""
    j, rho = destination
    source = bytearray(k)
    for i, c in enumerate(cores[j]):
        if c != FREE:
            d = (rho >> (3 * c)) & 7
            pos = u * i % 546
            require(source[pos] in (FREE, d), "incompatible destination")
            source[pos] = d
    inverse = pow(u, -1, 546)
    sites = [(i, i * inverse % 546) if both else (i * inverse % 546,)
             for i in range(546)]
    masks = [[0] * 6 for _ in sites[0]]
    for i, c in enumerate(source):
        if c != FREE:
            for row, pos in zip(masks, sites[i]):
                row[c] |= 1 << pos
    blocked = [[forbidden(s) for s in row] for row in masks]
    if any(m & b for row, bans in zip(masks, blocked) for m, b in zip(row, bans)):
        return None

    def search(free):
        if not free:
            return bytes(source)
        best = 7
        for i in free:
            allowed = [c for c in COLOURS
                       if all(not (b[c] >> x) & 1 for b, x in zip(blocked, sites[i]))]
            if not allowed:
                return None
            if len(allowed) < best:
                best, site, choices = len(allowed), i, allowed
                if best == 1:
                    break
        for c in choices[:1] if both else choices:
            source[site] = c
            for row, bans, pos in zip(masks, blocked, sites[site]):
                row[c] |= 1 << pos
                bans[c] = forbidden(row[c])
            result = search([j for j in free if j != site])
            if result is not None:
                return result
            for row, bans, pos in zip(masks, blocked, sites[site]):
                row[c] ^= 1 << pos
                bans[c] = forbidden(row[c])
        source[site] = FREE
        return None

    return search([i for i in SITES if source[i] == FREE])


def verdict(cores, core, u, tree):
    targets = list(destinations(tree))
    if not targets:
        return ".absent"
    for both in (True, False):
        for dest in targets:
            word = witness(cores, core, u, dest, both)
            if word is None:
                continue
            p = sum(word[i] << (3 * i) for i in SITES)
            if both:
                return f".pair 0x{p:x}"
            # A failed greedy search proves nothing. Require a separate
            # six-way tree ruling out simultaneous properness.
            refutation = solve(cores, bytearray(core), unit=u)
            require(refutation is not None, f"missing two-word refutation at {u}")
            proof, reads = refutation
            require(all(core[i] < FREE for i in reads), "unknown source pin")
            return f".image 0x{p:x} ({render(proof)})"
    raise ValueError(f"missing positive witness at {u}")


def emit_row(name, kind, entries):
    lines = [f"private def {name} : List {kind} :="]
    for u, entry in zip(UNITS, entries, strict=True):
        left = "  [" if u == UNITS[0] else "   "
        right = "]" if u == UNITS[-1] else ","
        lines.append(f"{left}/- {u:3} -/ {entry}{right}")
    return "\n".join(lines)


def aggregate(name, predicate, prefix):
    rows = [f"{prefix}{i}" for i in range(1, 24)] + ["by simp"]
    terms = ",\n    ".join(", ".join(rows[i:i+4]) for i in range(0, 24, 4))
    return f"""theorem {name} : ∀ K ∈ cores, {predicate} K := by
  simp only [cores, List.forall_mem_cons]
  exact ⟨{terms}⟩

end ClassicalSchur.Locked545.ImageCheck
"""


def certificates():
    # Padding lets us use positive sites directly. No unit maps one of them to 0.
    cores = [bytes([FREE]) + core for _, core, _ in patterns()]
    require(len(cores) == 23 and len(UNITS) == 144, "unexpected domain")
    membership = ["""-- Generated by research/edit-bound-545/unit_images.py
import ClassicalSchur.UnitImageCheck545

/- Each row is in increasing unit order. The comments record the unit.
The checker recomputes this order and checks each tree against its source. -/
namespace ClassicalSchur.Locked545.ImageCheck"""]
    counts = ["""-- Generated by research/edit-bound-545/unit_images.py
import ClassicalSchur.UnitImageCert545
import ClassicalSchur.UnitFeasibleCheck545

/- Each verdict uses the membership tree at the same index in the checked row. -/
namespace ClassicalSchur.Locked545.ImageCheck"""]
    for j, core in enumerate(cores, 1):
        trees, verdicts = [], []
        for u in UNITS:
            word = bytearray(core[u * i % 546] for i in range(546))
            result = solve(cores, word)
            require(result is not None, f"unresolved pattern {j}, unit {u}")
            tree, reads = result
            require(all(word[i] < FREE for i in reads), "unproved source pin")
            trees.append(render(tree))
            verdicts.append(verdict(cores, core, u, tree))
        k = f"((cores[{j-1}]?).getD [])"
        membership.append(emit_row(f"row{j}", "Tree", trees))
        membership.append(f"""def checked{j} : {{ts : List Tree // checkRow {k} ts = true}} :=
  ⟨row{j}, by decide +kernel⟩""")
        counts.append(emit_row(f"verdicts{j}", "Verdict", verdicts))
        counts.append(f"""private theorem counted{j} : Counted {k} :=
  ⟨checked{j}.1, verdicts{j}, checked{j}.2, by decide +kernel,
    by decide +kernel, by decide +kernel⟩""")
    membership.append("""private theorem toHasRow {K : List Nat} (r : {ts : List Tree // checkRow K ts = true}) :
    HasRow K := ⟨r.1, r.2⟩""")
    membership.append(aggregate("allRows", "HasRow", "toHasRow checked"))
    counts.append("""/-- Reuse the fourth row's explicit witnesses and refutations. -/
def fourthVerdict (u : Nat) : Option Verdict :=
  List.lookup u (units.zip verdicts4)""")
    counts.append(aggregate("allCounts", "Counted", "counted"))
    return {
        "UnitImageCert545.lean": "\n\n".join(membership).encode(),
        "UnitFeasibleCert545.lean": "\n\n".join(counts).encode(),
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path)
    args = parser.parse_args()
    for name, data in certificates().items():
        if args.output_dir:
            (args.output_dir / name).write_bytes(data)
        else:
            tracked = MODULES / name
            require(data == tracked.read_bytes(), f"stale certificate {tracked}")
        print(f"{name} — 23 patterns × {len(UNITS)} units, {len(data)} bytes")


if __name__ == "__main__":
    main()
