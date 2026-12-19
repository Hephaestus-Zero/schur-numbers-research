# Math Skeptic audit of the two sevenPair supports

**Target** [SevenIsolatedColumns.lean](../lean/ClassicalSchur/SevenIsolatedColumns.lean)
at `0f961d0`

**Date** 2026-12-18 Pacific

**Verdict** CERTIFIED

**Claims audited** 10 confirmed. No label changes. Three possible
strengthenings are separated from the certified statements below.

## Summary

**PROVEN in Lean, conditional on S(5) ≤ 160.** No proper six-colouring
through 546 has its split labels contained in either {14,182,196,231}
or {56,105,182,238}. This excludes the whole `sevenPair` row without
an external Ramsey hypothesis. The proof uses the internally proved
R₄(3) ≤ 66. It does not rely on the proposed R₄(3) ≤ 60 input.

**PROVEN in Lean, conditional on S(5) ≤ 160 and the six remaining row
exclusions.** These inputs imply S(6) = 545. The proof of this implication
accepts the row exclusions directly. The unconditional equality remains
open.

## Claim ledger

The locations below refer to lines of the audited revision. Each statement
includes the hypotheses in the named Lean declaration. The stated labels
are implicit in the theorem declarations.

| ID | Lines | Claim and premises | Stated | Supported | Verdict |
|---|---|---|---|---|---|
| 1 | 25–68 | Each residue modulo 182 in the cycle gives three sites. Three distinct sites in one column exhaust it. | Lean theorem | PROVEN in Lean | OK |
| 2 | 70–85 | If 182 is nonterminal, edges within a column have its colour. | Lean theorem | PROVEN in Lean | OK |
| 3 | 87–94 | Each specified pattern selects 336 sites at translation zero. | Lean theorem | PROVEN in Lean | OK |
| 4 | 96–106 | The complete columns of any vertex set are pairwise disjoint. | Lean theorem | PROVEN in Lean | OK |
| 5 | 108–172 | Properness, nonterminal 182, the triangle classification and the mark exclusion give the isolated-triple graph. | Lean theorem | PROVEN in Lean | OK |
| 6 | 174–187 | Under those hypotheses the marked set has size at most 331. | Lean theorem | PROVEN in Lean | OK |
| 7 | 189–222 | The first support and all its subsets are impossible for a proper target under `NoFive`. | Lean theorem | PROVEN in Lean | OK |
| 8 | 224–243 | The second support and all its subsets are impossible under the same hypotheses. | Lean theorem | PROVEN in Lean | OK |
| 9 | 253–270 | `no_sevenPair_of_noFive` excludes the whole listed row under `NoFive`. | Lean theorem | PROVEN in Lean | OK |
| 10 | 272–285 | The six exclusions and the five-colour bound give nonexistence through 546 and the numerical equality. | Lean theorems | PROVEN in Lean | OK |

## Findings

### The graph bound needs no external Ramsey estimate

**Negative pass, lines 15–17.** “The only bound hypothesis is `NoFive`.”
The graph uses exactly the palette obtained by removing the terminal
label. It has size five, whether or not every remaining label occurs.
The [definition of the graph](../lean/ClassicalSchur/IsolatedTriples.lean)
requires the distinguished triples to be disjoint and uniformly coloured
and every monochromatic triangle to be a distinguished triple. For a
triangle of the exceptional colour within a common residue modulo 7,
the three original mark indices are distinct. Equal quotients and equal
residues would have identified two vertices. The three edge identities
then contradict the mark exclusion at translation zero. In the other
case the vertices form a full column by claim 1 and its edges have
colour c(182) by claim 2.

**PROVEN in Lean.** [`Graph.five_331`](../lean/ClassicalSchur/IsolatedTriples.lean#L439)
invokes [`triangleRamsey_ramseyBound 4`](../lean/ClassicalSchur/Ramsey.lean#L54).
The recurrence gives 66. The more restrictive `five_325` with its explicit
60 hypothesis is never needed here. The title's “without a Ramsey bound”
means without an external Ramsey hypothesis. Verdict **OK**.

### Both supports supply the required hypotheses

**Negative pass, lines 203 and 224.** “The support (14,182,196,231) does
not occur, using only `NoFive`.” “The support (56,105,182,238) does not
occur, using only `NoFive`.” Each proof starts with a proper colouring and
a subset condition on its split labels. The low endpoints follow from
[`listed_low_endpoints18`](../lean/ClassicalSchur/Reflection546Force.lean).
The two orientations use different exceptional colours, c(315) and c(441).
Both proofs supply their own [triangle classification](../lean/ClassicalSchur/SevenTriangleVertices.lean)
and [mark exclusion](../lean/ClassicalSchur/SevenMarksAnyOrientation.lean).
Each of the two lists in [SevenColumnMarks](../lean/ClassicalSchur/SevenColumnMarks.lean)
has 16 distinct entries in [0,25]. Repetition three times yields 48 marks
and seven sites per mark give 336. Lean checks both counts separately.
The midpoint cannot be mixed with itself. Neither proof requires equality
of the split set with the displayed support. Verdict **OK**.

### The six remaining rows are still assumptions

**Positive pass, lines 272–285.** “The equality once the six rows are
excluded, with no Ramsey hypothesis.” The new proof supplies the
`sevenPair` argument to the [seven-row implication](../lean/ClassicalSchur/SixClosure.lean#L174).
This removes a premise even when the low endpoints are not given
separately. The proofs of the remaining exclusions in the
[blueprint](../lean/ClassicalSchur/BlueprintS6.lean#L71) still take
Ramsey inputs. This audit finds no proof of those exclusions or of
S(5) ≤ 160. Verdict **OK**.

## Lean dependency check

**PROVEN in Lean.** A separate elaboration of the audited source printed
the transitive axioms of `marks_card_le`, `no_sevenPair_of_noFive`,
`no_proper546_of_rows_noFive` and `schurNumber_six_of_rows_noFive`.
The only axioms were `propext`, `Classical.choice` and `Quot.sound`.
The [project audit](../lean/comparator/six/Audit.lean) also checked the
three closure declarations and the independent Comparator wrapper.
None of their proofs depends on a placeholder. Supplying actual proofs
for the open inputs is outside this certification.

## Strengthening candidates

The positive pass found no understated theorem or unsupported hedge.
Three narrower questions arise from the proof.

* At lines 116–118 the mark exclusion is quantified over all shifts.
  The contradiction at lines 153–161 uses only shift zero.
* The 331 bound at lines 174–187 applies to the graph. For this periodic
  construction, proving that the size is a multiple of 21 would lower
  the largest possible marked set to 315.
* At lines 110–121 the designated colour is c(182). Check whether the
  selected edge colour at distance 26 can replace it in the graph lemma,
  avoiding the additional nonterminal condition there.

These are possible refinements of intermediate lemmas. The certified
support exclusions already use just the five-colour bound.
