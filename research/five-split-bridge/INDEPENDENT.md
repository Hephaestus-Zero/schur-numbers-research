# Independent check of the exact type sets

**EMPIRICALLY VERIFIED.** For all 1,019 placements in [join.csv](join.csv), the [independent checker](audit_exact.py) regenerates the candidate exact type sets and recovers precisely the record IDs in the corresponding row of Eşer’s map. It also regenerates all 840 partitions of the 577 type sets in the full-group evidence, including those outside this panel.

## Replay

Download the [source archive at 164eb8b](https://github.com/Hephaestus-Zero/schur-numbers-research/archive/164eb8b51208766d977239b4d5362db397e995bb.tar.gz) and run from the repository root, using the path where you saved it. The command below uses the local review path. Python 3.10 or newer suffices. The checker uses only the standard library. It reads the CSV files directly from the pinned archive and imports no code from the archive or from [join.py](join.py).

```sh
uv run --no-project --offline --no-cache python -B research/five-split-bridge/audit_exact.py \
  scratch/pr1_certificate_review/164eb8b.tar.gz
```

The default run checks the public placement list and record references. To check the origin of the keys and their endpoint-partition multiplicities, add the private input described in the [join instructions](README.md).

```sh
uv run --no-project --offline --no-cache python -B research/five-split-bridge/audit_exact.py \
  scratch/pr1_certificate_review/164eb8b.tar.gz \
  --snapshot scratch/five-split-bridge/after-focus.cl
```

The checker rejects optimized Python runs with assertions disabled. It pins the archive and join digests, verifies the five evidence files against the archive manifest and checks the snapshot digest when supplied.

## From placements to records

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160 and the [projection argument](https://github.com/Hephaestus-Zero/schur-numbers-research/blob/164eb8b51208766d977239b4d5362db397e995bb/research/schur-546/docs/proof.md).** A proper word must supply a graph for every selection avoiding the colour of 546. To exclude a placement, one such selection suffices if every possible exact set of monochromatic triangle types for that selection is excluded. Here all five splits carry the terminal colour at one endpoint, forcing the other endpoint in each pair. The checker compares the full ID list for that unique selection.

1. Form triangle types from zero and two distinct signed split neighbours. Both signs of a single label can occur. For every split in a type use its selected site. For each matched label use both sites. Retain types whose sites form an ordinary sum-free set.
2. For each of the 360 multipliers of additive order greater than 161, take zero and every pair among the first 161 nonzero multiples. Record which triangle types hit its list. Force the equilateral type and the sole hit of any list with only one candidate. Test every subset of the remaining candidates, including types unnecessary for hitting the lists.
3. Require a hit on every list. Merge site sets that intersect and require each resulting component to be sum-free. Reject any subset omitting a type whose sites all lie in one component.
4. Choose the evidence table from the support. For a crossing with one off-row split, recover the sign of the shift from the third edge label. Apply the same unit to all unsigned row labels and signed shifts. Group the resulting projected graph problems by table and canonical record, then compare IDs for each placement.
5. For each full-group type set, merge intersecting label triples and try every partition of the resulting components into at most five colours up to renaming. Recompute all monochromatic types on the assigned differences. Compare all partitions giving exactly the required set to the archived partitions.

**EMPIRICALLY VERIFIED.** The first count below sums possible exact sets over placements before grouping by row units. The second count keeps one reference to each record within a placement. Distinct placements can use a common record.

| Evidence file | Placements | Exact sets before grouping | Placement–record pairs |
| --- | ---: | ---: | ---: |
| `five.csv` | 599 | 8,353 | 8,227 |
| `mixed.csv` | 400 | 17,488 | 15,586 |
| `residual.csv` | 20 | 387 | 302 |
| Total | 1,019 | 26,228 | 24,115 |

## Negative controls and scope

**EMPIRICALLY VERIFIED.** The checker tests these errors against the pinned data.

- Reversing all five terminal endpoints yields zero map matches. Sorting the selected sites numerically changes the required order for all 1,019 placements.
- Dropping the terminal sites leaves 149 supports with more than one retained placement.
- Keeping just one record per placement would lose cases on 1,009 placements. Dropping table names collapses 5,571 distinct record IDs to 5,103 integers.
- The map references none of the 28 open aligned cases. Every record ID used anywhere in its 43,255 rows has only excluded outcomes, including every listed partition of each referenced full-group type set.

**EMPIRICALLY VERIFIED.** The optional snapshot run recovers all 2,727 endpoint partitions and their multiplicities. It parses 15,106 clauses and checks 22,314 literal occurrences individually against the endpoint colours. This tests individual compatibility only. Neither clause derivation nor joint satisfiability is used to reduce the set of graph records.

The audit starts from the published 1,019 placements. The private reduction chooses an earliest realized representative. The audit does not establish that all actual words lie on the representative list. It also does not rerun the graph exclusions, certify the private reduction, or check cases with six or more splits.
