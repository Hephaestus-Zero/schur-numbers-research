# Matched labels at 546

A site is matched if it has the same colour as its complement to 546. A label $d$ from 1 through 90 is good when two of $d,d+182,d+364$ are matched in the same colour. All other labels are deficient.

**If neither 182 nor 364 has the colour of 546, the computation forces at least 22 deficient labels.** This applies to any proper six-colouring through 546 and any number of split pairs. Equal summands count. A deficient label can have no split pairs. The upper bound $S(6)\le545$ remains open.

## Where to start

* [The calculation for 22](docs/reports/threshold.md) checks 1,872,426,446 pairs and leaves no unresolved triple. The Lean proof has two explicit finite premises. Two independent searches agree on all 1,226,832 raw catalogue rows. The balanced search is external to Lean.
* [The original calculation for 20](docs/reports/residues.md) introduces the lift argument, the window bound and the weighted deletion tests.
* [Two missing translates](docs/reports/tight.md) give the product bound 720 and characterize its equality shift. This proof is entirely in Lean.
* [Three shifts at 68 signs](docs/reports/border.md) rule out a second class of size 19 or less at the next threshold.

## Intersections of two different good colours

* [The shift by 91](docs/reports/involution.md) has **at most ten points** when at most eight noncentral labels are deficient. Lean reduces the word to six opposite pairs. A finite search outside Lean excludes all normalized lifts. Other shifts remain open.
* [Parallel edges](docs/reports/neighbours.md) and [two-edge paths](docs/reports/paths.md) force **26 deficient pairs among any twelve points** in an intersection. The Lean proof also gives four starts of one deficient direction under the eight-label assumption.
* [A separate graph calculation](docs/reports/edges.md) raises the edge bound to **30 of 66** using two checked DRAT proofs. The bound is sharp for the graph conditions alone.
* [Summing over all shifts](docs/reports/energy.md) forces at least 23 starts in one colour in a single noncentral deficient direction at the eight-label threshold. This holds without assuming a large intersection.
* [Three colours sharing a difference](docs/reports/triple.md) satisfy a cubic upper bound proved in Lean. It applies to every proper word and also gives a separate test for each fixed shift.

## The other case for the final colour

* [A colour missing on even steps](docs/reports/even.md) forces at least 17 even deficiencies. The Lean proof uses no five-colour Schur bound.
* [Two disjoint pairs of colours](docs/reports/packing.md) have intersection product at most 180. An intersection of size 15 forces the complementary one to have size at most 11. Both statements hold directly in Lean.
* [A short computation at eight deficiencies](docs/reports/profiles.md) limits how many points of an intersection can lie in one coset of order 13 or 14. The 14-point case gets stronger when 364 has the final colour. The general eleven-point question is open.
* [The order-14 calculation](docs/reports/eight.md) excludes two slices of size eight in distinct colours for either choice of the last colour among 182 and 364. The last 452 progression words reduce to 29 DRAT proofs.

## Replay

Use Lean 4.37.0, Python 3.10 or later and a C++20 compiler with unsigned 128-bit integers. The Python scripts use the standard library. Each note gives details of its assumptions and controls.

```sh
for part in residues tight threshold even packing border neighbours paths involution energy triple
do
  ./scripts/check_"$part".sh --replay || exit 1
done
python3 tests/test_residues.py
python3 tests/test_threshold.py
python3 tests/check_profiles.py
python3 tests/check_involution.py
python3 tests/check_border.py --independent
python3 profiles/involution.py --jobs 6
python3 threshold/check.py --signs 69 --independent --jobs 6
```

The independent graph, energy and order-14 checks require Kissat and drat-trim on PATH. The shift-by-91 verifier uses the Lean bound of 26 and needs no SAT solver.

```sh
python3 profiles/energy.py
python3 tests/check_eight.py
python3 profiles/eight.py --jobs 4
```

The Lean scripts also run without `--replay` if the additional proof checkers are unavailable. The 69-sign command rebuilds the catalogues and can take several hours. Add `--keep PATH` to keep the outputs in a new directory. Use `python3 residues/check.py --independent` for the 71-sign calculation.

For the previous 70-sign threshold use `python3 threshold/check.py --signs 70 --independent --jobs 2`. The 68-sign threshold remains open.
