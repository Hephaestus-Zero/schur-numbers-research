"""Check the seed words and reconstruct the recorded examples."""
import csv
from pathlib import Path

HERE = Path(__file__).resolve().parent


def canonical(word):
    names = {}
    return "".join(names.setdefault(c, str(len(names) + 1)) for c in word)


def check_word(word):
    if len(word) != 545 or set(word) != set("123456") or canonical(word) != word:
        raise ValueError("word must be a canonical six-color 545-word")
    masks = {c: 0 for c in "123456"}
    for i, c in enumerate(word, 1):
        masks[c] |= 1 << i
    if any(masks[c] & (masks[c] << i) for i, c in enumerate(word, 1) if i <= 272):
        raise ValueError("monochromatic sum")


with (HERE / "seeds.tsv").open(newline="") as f:
    seeds = {int(r["source_line"]): r["canonical_word"] for r in csv.DictReader(f, delimiter="\t")}
if len(seeds) != 778 or set(seeds) != set(range(6, 784)):
    raise ValueError("wrong seed list")
for seed in seeds.values():
    check_word(seed)

with (HERE / "examples.tsv").open(newline="") as f:
    examples = list(csv.DictReader(f, delimiter="\t"))
if len(examples) != 8:
    raise ValueError("wrong number of examples")
for row in examples:
    v = list(seeds[int(row["source_line"])])
    edits = row["edits"].split(",")
    if len(edits) != int(row["radius"]) or int(row["radius"]) not in (1, 2):
        raise ValueError("wrong edit radius")
    touched = set()
    for edit in edits:
        pos, color = edit.split(":")
        pos = int(pos)
        if not 1 <= pos <= 545 or color not in "123456" or pos in touched or v[pos - 1] == color:
            raise ValueError("invalid edit")
        touched.add(pos)
        v[pos - 1] = color
    word = row["canonical_word"]
    if canonical(v) != word:
        raise ValueError("example does not reconstruct")
    check_word(word)
print(f"Verified {len(seeds)} seeds and {len(examples)} reconstructed examples.")
