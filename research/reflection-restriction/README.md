# Reflection restriction for a hypothetical 546-colouring

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160 and R₅(3) ≤ 307.**
Every proper six-colouring through 546 has a split reflection pair outside
the multiples of 39: some x not divisible by 39 satisfies w(x) ≠ w(546−x).
The Ramsey assumption can be weakened to R₅(3) ≤ 312. This conclusion
does not imply a split outside the multiples of 13.

The argument reduces the reflected case to finite tests on the fourteen
multiples of 39. The [independent checker](triad-audit.cpp) enumerates
10,384,556 canonical grids; its [output](triad-audit.out) records the
results. Build it with `c++ -O3 -std=c++17 triad-audit.cpp -o triad-audit`
and compare its output to `triad-audit.out`. Keep assertions enabled.
The C++ run is computational evidence; it is not a Lean certificate.

**PROVEN.** The [Lean theorem](../../lean/ClassicalSchur/TriadRestriction.lean)
formalizes a general part of the argument: if three positive differences less
than M sum to M or 2M and their reflection pairs have a common colour, then
at least two of the three occurrences are split. Occurrences are counted
with multiplicity, so they need not be distinct pairs. The theorem assumes
a proper colouring through M−1 and does not use the Schur or Ramsey bounds.
It does not establish the existence of a suitable triangle, the finite grid
results, or the conditional 546-colouring conclusion above.

**EMPIRICALLY VERIFIED, conditional on the same bounds.** Without assuming
reflection symmetry, choose a colour other than w(546) from the endpoints of each off-grid
reflection pair. For a hypothetical extension, there is a monochromatic
modular triangle with at least one off-grid difference and at least two
split occurrences, including at least one off-grid split occurrence. This
holds for every such choice of endpoint colours. The existence of that
triangle uses the grid tests and external bounds and is not established by
the Lean lemma alone.
