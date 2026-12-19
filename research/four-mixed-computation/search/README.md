# Reproduce the four-pair computation

Read [the mathematical reduction](../docs/reports/unconditional.md) first. The calculation tests whether a proper six-colouring through 546 can have exactly four mixed pairs. It does not use a bound on the fifth Schur number. The computer search is external to Lean.

## Full run

Use a C++20 compiler with a standard library, Python 3.10 or later and a Unix shell. Start at the package root. Choose a fresh output directory.

```sh
python3 tests/test_search.py
work=$(mktemp -d)
python3 search/check.py --keep "$work/results" --jobs 2
```

The number of workers can be 1 through 4. Each worker handles a separate mode. In one two-worker Clang run all four modes took about 81 minutes of wall time. The saved files used about 52 MiB. For a temporary run omit `--keep`. To choose a compiler, set `CXX` to its executable name.

[check.py](check.py) compiles the executables, regenerates all the inputs and checks their outputs. It checks every row against a fresh expansion, tests the order-seven switch and checks the four exceptional covers. Only the final comparison reads [expected.json](expected.json). To recheck saved logs without rerunning the computation, use `python3 search/check.py --inspect "$work/results"`. An inspection alone does not establish any graph bound.

## Alternative enumerations

With the output directory above, run the following additional checks.

```sh
set -eu
python3 tests/check_pair_cores.py "$work/results"
c++ -O3 -std=c++17 tests/check_triple_cores.cpp -o "$work/triple"
for mode in 30 31
do
    "$work/triple" "$mode" > "$work/raw$mode"
    cmp "$work/raw$mode" "$work/results/cores$mode"
done
c++ -O3 -std=c++17 tests/check_tens.cpp -o "$work/ten"
"$work/ten" < "$work/results/cores31" > "$work/four"
cmp "$work/four" "$work/results/four.txt"
```

The first two checks place the missing endpoints directly in the word before normalising the final cores. The last one starts from a red four-clique and searches for ten and eleven vertices. It independently checks the number of cores admitting ten, the absence of eleven and the four exceptional records. These checks do not independently implement the general [cyclic solver](cyclic/cyclic.cpp).

## Formats and checks

* `coresNN` has one sorted red core per line. The first integer is its length in unsigned steps.
* `casesNN` starts each row with a zero-based core number and a within-core placement number. Then come five lists of signed residues, each preceded by its length.
* `solveNN` contains both row numbers, the stage, recursive calls, closure count, largest recorded upper bound and status. A zero stage is an unresolved graph. The only accepted exception is handled at the word level.
* `four.txt` lists each exceptional red core number and its unsigned steps, followed by two nonempty disjoint lists of compulsory blue steps separated by vertical bars.

Stage 1 tests the initial bounds. Stage 2 adds a three-colour refinement for large cores. Stage 3 uses refined pair bounds. Stages 4 and 5 use the stronger neighbourhood tests, with stage 5 also branching on simultaneous pair witnesses. No unresolved case is counted as a direct exclusion.

The [unit tests](../tests/test_search.py) include malformed inputs, omitted or misidentified switch cases, overlapping colours, missing cover steps and a new blue triangle. The original general solver and its proofs are documented in [the earlier cyclic calculation](https://github.com/Hephaestus-Zero/schur-numbers-research/blob/164eb8b51208766d977239b4d5362db397e995bb/research/schur-546/docs/cyclic.md). This package adds [a local coset bound](cyclic/locality.hpp) and calls it on three-colour palettes.
