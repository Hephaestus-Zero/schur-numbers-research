"""Positive models for the slice, centre and population clauses, in isolation."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "profiles"))
from eight import Formula, FAMILIES, cases, require, sign


class Local(Formula):
    def __init__(self):
        super().__init__()
        self.inputs = {}

    def at_most(self, xs, bound):
        self.inputs[len(self.ids)] = tuple(xs)
        super().at_most(xs, bound)

    def counts(self, xs, group):
        self.inputs[group] = tuple(xs)
        return super().counts(xs, group)


def model(plan, index, pair):
    _, r, c, d, rows, centers = plan
    f = Local()
    f.slices(r, c, d, centers)
    f.populations(rows)
    marked = [set() for _ in range(4)]
    for j in range(1, 7):
        cell = sorted(sign(x) for x in range(j, 182, 13))
        a, b = pair[0][j-1], pair[1][j-1]
        require(a+b <= 14, "overflow")
        marked[0].update(cell[:a])
        marked[1].update(cell[a:a+b])
    for i, mask in enumerate(centers[index], 2):
        marked[i] = {13*j for j in range(1, 8) if mask & (1 << j)}
    diffs = []
    for s in marked:
        pts = s | {-x for x in s}
        diffs.append({sign(x-y) for x in pts for y in pts if x != y})

    # Give the auxiliary variables their mathematical meanings directly.
    values = {}

    def yes(lit):
        return values[abs(lit)] == (lit > 0)

    for key, v in f.ids.items():
        kind, *args = key
        if kind == "g":
            i, j = args
            values[v] = j in marked[i]
        elif kind == "d":
            i, j = args
            values[v] = j in diffs[i]
        elif kind == "center":
            values[v] = args[0] == index
        elif kind == "pick":
            i, p = args
            values[v] = p == pair[i]
        elif kind in ("count", "sum"):
            group, j, k = args
            values[v] = sum(yes(x) for x in f.inputs[group][:j+1]) > k
        else:
            raise ValueError(kind)
    require(all(any(yes(x) for x in cl) for cl in f.clauses), "local model rejected")


def main():
    count = 0
    plans = list(cases())
    require(len(plans) == 29 and sum(len(p[-2]) for p in plans) == 8313,
            "different partition")
    for plan in plans:
        for i in range(len(plan[-1])):
            model(plan, i, plan[-2][i % len(plan[-2])])
            count += 1
    for a, b, centers, cap in FAMILIES:
        require(all(not (c & d) and ((c | d) & 127).bit_count() <= cap
                    for c, d in centers), "invalid centre")
        require(a | b == 127, "uncovered difference")
    print(f"{count} positive models passed for the local clauses in all 29 cases.")


if __name__ == "__main__":
    main()
