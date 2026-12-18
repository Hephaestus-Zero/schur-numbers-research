# Five-split representatives in Eşer’s exclusion map

**EMPIRICALLY VERIFIED.** The private bounded-grid replay retained 2,727 endpoint partitions on 1,019 distinct support and terminal-placement keys from 866 supports. All 1,019 keys occur in Eşer’s pinned exclusion map and all carry status `maximal` in the companion bridge table. There are no unmatched keys or keys marked `conflict` or `extendible` in this panel. [Placement-level join](join.csv)

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160 and the projection and graph-search arguments.** Eşer’s exclusions rule out a proper six-colouring through 546 realizing any of the 1,019 keys. Each split has exactly one site of the colour of 546, so the only permitted selection consists of the five opposite sites. For a proper word realizing the key, that selection would produce one of the exact projected type sets listed for that row. The join checks that every listed record is excluded. For a full-group type set it checks the status of every listed partition. [Pinned map documentation](https://github.com/Hephaestus-Zero/schur-numbers-research/blob/164eb8b51208766d977239b4d5362db397e995bb/research/schur-546/docs/bridge.md)

| Exclusion table | Endpoint partitions | Terminal placements | Placement-to-record links | Distinct record IDs | Distinct evidence rows |
| --- | ---: | ---: | ---: | ---: | ---: |
| `five.csv` | 1,384 | 599 | 8,227 | 4,942 | 4,942 |
| `mixed.csv` | 1,318 | 400 | 15,586 | 356 | 356 |
| `residual.csv` | 25 | 20 | 302 | 273 | 294 |
| Total | 2,727 | 1,019 | 24,115 | 5,571 | 5,592 |

For this join, a key consists of the five increasing split labels and the increasing list of terminal sites including 546. A position below 546 enters the key at the corresponding endpoint precisely when its stored hue is `5`. The placement counts by gcd of the split labels are 420 at gcd 1, 419 at gcd 7 and 180 at gcd 13. The matching was done by exact keys without changing representatives or using count agreement as a matching criterion.

The endpoint-partition multiplicities and the choice of earliest representative belong to the private reduction. This check projects the supplied snapshot to placement keys. Its certificate references rely on the separate replay of Eşer’s exact-type coverage and graph exclusions. The `conflict` status is an explicit row in the bridge table for a placement rejected by simultaneous consistency. An absent key lies outside the separate-test map and would require an upstream coverage check. The check here addresses the 1,019 retained five-split representatives.

## Replay

The private source is `five/after-focus.cl` from the private audit `s6-early-witness-2026-12-17` on Trixie. The snapshot SHA-256 is `3c3ab06bfa9263b051d9537d9cf4495ad0a1e598e12975a691d33cc165468248`, recorded in that audit’s `dfs.out`. The replay script reads the private snapshot as an argument, so it can stay in ignored scratch storage. The public source is the GitHub archive of fork commit `164eb8b51208766d977239b4d5362db397e995bb`, SHA-256 `35429e1ffb9a0480798889e7ee83c9df28c9d8e26174582ab531cdb487bd755f`. `join.py` also pins the five evidence member hashes. [Pinned source archive](https://github.com/Hephaestus-Zero/schur-numbers-research/archive/164eb8b51208766d977239b4d5362db397e995bb.tar.gz)

```sh
mkdir -p scratch/five-split-bridge
UV_CACHE_DIR="$PWD/scratch/five-split-bridge/uv-cache" uv run --no-project --offline python \
  research/five-split-bridge/join.py \
  scratch/five-split-bridge/after-focus.cl \
  scratch/pr1_certificate_review/164eb8b.tar.gz \
  scratch/five-split-bridge/join.csv
cmp scratch/five-split-bridge/join.csv research/five-split-bridge/join.csv
```

The CSV records the endpoint-partition count, selected sites, bridge status and table-qualified exclusion references for each placement. Its SHA-256 is `6ca8bde4edbc3392e25036432c4149ca7c47424c381d6d848a7e73b5883f16d0`. The script prints the counts and checksum. Reproducing membership in the private panel requires the pinned snapshot. The archived evidence alone suffices to check the published keys and their exclusion references.
