# Two exceptional unsigned differences

**PROVEN (pen-and-paper).** In a translation-invariant five-colouring of
the edges of K₅₄₆ on ℤ/546, no set of at most two unsigned differences from
1,…,272 meets every monochromatic triangle in at least two edge
occurrences. This uses no external numerical input.

The proof uses the degree recursion and the equality test in
[Eşer's cyclic calculation, §§2 and 5](https://github.com/Hephaestus-Zero/schur-numbers-research/blob/164eb8b51208766d977239b4d5362db397e995bb/research/schur-546/docs/cyclic.md).

Enlarge the set to size two, calling it {182,d}. The compulsory triangle
0,182,364 forces 182 into the original set. Call the colour of 182 A. For
each colour i, let tᵢ be twice its number of exceptional labels and mᵢ an
upper bound for its monochromatic clique size. In an S-colour clique the
degree in colour i is at most tᵢ+B(S∖{i}), where B bounds clique sizes on a
palette. Indeed, discard the neighbours along the exceptional differences
±e of colour i. No edge of colour i remains among the other i-neighbours,
by the two-occurrences condition. Take B({i}) = mᵢ and, for |S| ≥ 2,

    B(S) = 1 + Σᵢ∈S (tᵢ + B(S∖{i})).

For palettes of sizes 1 through 5 the constants at mᵢ = 2, tᵢ = 0 are
2, 5, 16, 65, 326. Each mᵢ−2 has coefficients 1, 1, 2, 6, 24 and each
tᵢ has coefficients 0, 1, 3, 10, 41. Thus
B(all) = 326 + 24Σ(mᵢ−2) + 41Σtᵢ. Since Σtᵢ = 4, it suffices that
Σ(mᵢ−2) ≤ 2, yielding B(all) ≤ 538.

In a monochromatic clique only a matching can have nonexceptional labels. A
colour without exceptions has mᵢ=2. A colour with one exceptional label has
mᵢ=3, since a 4-clique would need both neighbours at that difference at
every vertex, hence be a union of cosets of its cyclic subgroup. The order
would divide 4, impossible for any label 1,…,272 in ℤ/546. So only the case
of both exceptions in A and an A-clique of at least five needs attention.

Take five such vertices. They have at least eight exceptional edges. At
most four edges have label 182, since its graph is a union of triples. At
most four have label d, since otherwise the five vertices are a union of
cosets of a subgroup of order dividing five, impossible. Hence the
182-edges give one triple and one pair. Each vertex of that pair needs two
d-neighbours, both in the triple. Therefore 2d is a nonzero multiple of 182
modulo 546 and d=91. These five vertices are connected by steps in
H=⟨91⟩ of order six, so they lie in one coset. Five vertices
there realize every nonzero difference in H by pigeonhole, forcing all
H-edges to be A.

For the greedy word projection the proof can stop here. By the [endpoint
lemma](README.md#the-endpoint-lemma), the A-labels 91, 182 and 273 would
force the midpoint to be split. The remaining argument applies to arbitrary
cyclic graphs under the stated hypothesis.

A-cliques of size at least three are inside one H-coset, because triangles
have two exceptional edges. Write C, D, E for distinct colours other than A
and AC for a clique bound on the palette {A,C}, and similarly for larger
palettes. The degree recursion
with m_A=6 and m_C=2 gives 1+(2+4)+6=13 for an AC-clique. Equality would
force all four exceptional neighbours at each vertex, so the size would be
divisible by six. Thus AC≤12. Palettes of one through four colours excluding A
have bounds 2,5,16,65 by the same recursion. ACD has bound 1+(5+4)+2·12=34.
Equality would force all four exceptional neighbours at each vertex, a
union of H-cosets whose size is divisible by six. Thus ACD≤33, and
ACDE≤1+(16+4)+3·33=120, with equality again forcing a union of H-cosets.
Degrees in the whole graph satisfy d_A≤65+4=69 and d_C≤120 for each other
colour. Only the colour of 273 has odd degree. If at most one degree outside A
reaches 120, their total together with A is at most 68+120+3·118+1=543.
Otherwise two non-A neighbourhoods at zero occupy 40 whole H-cosets. Every
other exterior coset contains at most one A-neighbour of zero, or an
A-triangle would cross cosets. Thus d_A≤5+90−40=55, so the degree sum is at
most 535. Both bounds contradict 545.
