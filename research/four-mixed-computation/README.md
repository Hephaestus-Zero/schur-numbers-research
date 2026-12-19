# At least five mixed pairs without assuming the five-colour bound

**Computational result for review.** In a proper six-colouring of 1 through 546, at least five pairs {d,546−d} with 1 ≤ d ≤ 272 must have different colours. Equal summands are allowed. This calculation does not assume an upper bound on S(5). The upper bound S(6) ≤ 545 remains open.

[Read the argument](docs/reports/unconditional.md) or [reproduce the computation](search/README.md). A [separate Lean theorem](lean/ClassicalSchur/ThreeSplitFour.lean) proves the bound of four directly. For exactly four mixed pairs, the calculation combines verified word and graph lemmas with external C++ and Python searches. There is no formal end-to-end proof of the bound of five here.

## What the search checks

Two of the three mixed labels away from 182 must select the same colour. Call it red. Group the cases by how many of those labels are red and whether 182 is red.

* When some mark is nonred, 254,350 of 254,351 graph inputs are excluded directly. [A forced change of endpoint](docs/reports/seven.md) excludes the last case in the original word.
* With all marks red, 906,884 red cores remain. None permits eleven vertices using red and one other colour. Only four cores pass the necessary test for two different partners to reach ten. [A three-step walk](docs/reports/lazy.md) completes the exclusion.

The core lists were also generated directly from the word. A second ten-set search starts from a four-clique. GCC and Clang produced the same eleven output files. Both runs use the same general cyclic graph solver.

## Reproduce

Run the following from this directory with Python 3.10 or later, a C++20 compiler and Lean 4.37.0. Run the scripts separately to check just one component.

```sh
set -eu
python3 tests/test_search.py
for part in four coupled off_centre alternatives heavy endpoints locality lazy
do
    ./scripts/check_"$part".sh --replay
done
python3 search/check.py --jobs 2
```

The Lean scripts check the axiom lists and replay the indicated modules with leanchecker and leanchecker-paranoid. They export selected theorems for Nanoda. The [search instructions](search/README.md) include the independent enumeration commands and describe the saved data.

## Proof guide

| Step | Reference |
| --- | --- |
| At least four mixed labels | [Directed links](docs/reports/four.md) |
| Four selected colours cannot all differ | [Shared colour constraints](docs/reports/targets.md) |
| A repeated colour away from 182 | [Greedy endpoints](docs/reports/off-centre.md) |
| Restrict a colour with exactly two noncentral marks and no central mark | [Ten offsets](docs/reports/alternatives.md) |
| Restrict a colour with at least three marks | [Odd cycle](docs/reports/heavy.md) |
| Tighten the three-colour bounds | [Cosets](docs/reports/locality.md) |
| Connect the four cases to the computation | [Reduction and results](docs/reports/unconditional.md) |

## Sources and licensing

Seven Lean files by Adam McKenna are included unchanged from [the upstream project](https://github.com/mysticflounder/schur-numbers-research/tree/a3abd5ab5819bc6da4421332e791270375c9168b/research/five-split-strengthening). These are `TwoColourCore`, `ColourPresence`, `MixedPairCore`, `ObstructionClosure546`, `GreedyEndpoint546`, `ThreeSplitCore` and `ThreeSplitCoverage`. The general cyclic solver is adapted from [Onur Eşer’s previous calculation](https://github.com/Hephaestus-Zero/schur-numbers-research/tree/164eb8b51208766d977239b4d5362db397e995bb/research/schur-546/five). The main change there is [locality.hpp](search/cyclic/locality.hpp). See the notices in the files, [LICENSE](LICENSE) and [LICENSE-APACHE](LICENSE-APACHE).
