# At least 30 deficient edges on twelve points

Take twelve distinct residues modulo 182 whose nonzero pair differences avoid two fixed colours on every lifted step of a proper six-colouring through 546. This includes any twelve points of $A\cap(B-s)$ for [good classes](residues.md) of different colours. **At least 30 of their 66 unordered pairs have deficient difference.** The result has no restriction on the number of split pairs or deficient labels.

The [elementary proof in Lean](paths.md) reaches 26. The improvement to 30 uses a small graph computation with independently checked DRAT proofs. Its reduction and CNF generator are outside Lean.

## Three necessary graph conditions

Colour each pair red or blue if its difference is good. These stand for the two available good colours. Leave a pair blank if its difference is deficient. This includes difference 91 whenever 91 is deficient.

1. Each vertex has at most four neighbours of each colour. [The one-vertex proof](neighbours.md) uses the three-colour difference bound.
2. No triangle has three edges of a single colour. The good class of that colour would contain a difference of its own members.
3. No pair of distinct vertices has both a common red neighbour and a common blue neighbour. The difference of the pair would then avoid four colours, impossible by the [lift argument](residues.md).

The last rule also means that two specified endpoints can have at most one path of length two that starts red and ends blue. Otherwise the two middle points have both kinds of common neighbour.

## Two small cases suffice

At most 29 blanks would leave at least 37 coloured edges. The maximum coloured degree is then 7 or 8. Choose a vertex of maximum degree as 0. Exchange colours if necessary. The root has four red neighbours, followed by either three or four blue neighbours. The remaining vertices have blank edges to the root.

Use one of three states for each pair. Give each pair one extra Boolean variable. On a coloured pair it equals its colour. A common neighbour in one colour forces the variable to the opposite colour. On a blank pair with no common neighbour either value works. Thus the variable expresses the last two rules exactly. The generator adds the redundant two-edge path clauses for speed. A forward count on the 66 blank indicators forbids a thirtieth blank. A valid assignment extends to the counter by recording its true prefix counts.

Within each root block, the rows of the adjacency matrix can be put in lexicographic order when comparing rows $i<j$ with columns $i,j$ skipped. To see this, choose the least row-major matrix in the orbit of block permutations. If rows i and j violate the requested order, exchange vertices i and j. For a first mismatch at column $t<i$, symmetry makes the earliest change occur at row t, column i. Otherwise it occurs in row i at that first mismatching column. In both cases the new matrix is smaller. This argument justifies imposing all the pair comparisons at once.

## Replay and boundary controls

Use Python 3.10 or later and put `kissat` or `cadical` and `drat-trim` on PATH.

```sh
python3 profiles/edges.py
python3 profiles/edges.py --solver cadical
```

Both solvers proved both cases unsatisfiable. The checker accepted all four proofs. The two cases use 1,922 variables each, with 24,580 clauses at maximum degree 7 and 22,601 at degree 8. Use `--keep NEW_DIRECTORY` to retain both input files, solver logs, proofs and checker logs.

[The program](../../profiles/edges.py) includes one example with exactly 30 blanks in each degree case. It checks the three graph rules directly, then extends the examples to models of every clause with the limit changed to 30. This proves sharpness for the graph problem. The examples supply no residue coordinates or Schur colouring.

## Use with repeated differences

For $n\ge12$, summing over all twelve-point subsets gives at least
$\lceil 5\binom{n}{2}/11\rceil$ deficient pairs. For fourteen points this is 42.

Let $r(d)=|X\cap(X-d)|$. For $1\le d\le90$ this is exactly the number of unordered edges of sign $d$. Difference 91 contributes $r(91)/2$ unordered edges. With at most eight deficient labels in 1 through 90, the eight largest available entries plus the possible contribution of 91 must reach the bound. Only include 91 if it can be deficient. Every twelve-element subset must pass its own test as well.
