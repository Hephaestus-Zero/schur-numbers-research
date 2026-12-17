# A Schur 6-colouring of [1, 538]

A paper and a Lean 4 check of this statement: the integers 1 to 538 have a colouring with 6 colours and no monochromatic x + y = z, with x = y allowed. So S(6) ≥ 538, where S(k) is the largest n such that [1, n] has such a colouring with k colours.

```lean
theorem schur_six_538 :
    ∃ c : Nat → Fin 6, ∀ x y : Nat, 1 ≤ x → 1 ≤ y → x + y ≤ 538 →
      ¬ (c x = c y ∧ c y = c (x + y))
```

To cite this work, use the DOI [10.5281/zenodo.23937655](https://doi.org/10.5281/zenodo.23937655) or `CITATION.cff`.

## Files

| File | Content |
|---|---|
| `paper/schur-six-538.pdf` | The paper. Its source is `paper/schur-six-538.md`; pandoc makes `paper/schur-six-538.tex` from it, and pdfLaTeX makes the PDF from the `.tex` file. |
| `lean/SchurSix538.lean` | The theorem and its proof. Imports Lean core only. |
| `lean/Challenge.lean` | The statement alone, with `sorry`, for the comparator. |
| `lean/comparator.json` | The comparator configuration. |
| `lean/formalization.yaml` | The metadata of the formalization. |
| `schur6-538.word` | The colouring: letter i is the colour of the integer i. 538 letters and one final newline. |
| `schur6-538-b.word` | A second colouring in the same format. The Lean theorem does not use this word. |
| `check_recursive_bounds.py` | Builds the partitions behind S(8) ≥ 5382, S(11) ≥ 204588 and S(13) ≥ 2045882 from the word, with the published templates, and checks them directly. |

## Check it

```sh
cd lean
lake build
```

The toolchain is in `lean/lean-toolchain` (Lean v4.35.0-rc3). The build prints the axioms of four theorems, among them `schur_six_538`. For `schur_six_538` they are `propext` and `Quot.sound`. The proof file has no `sorry` and no `native_decide`.

The numeral `word538` in the Lean file has the same digits as `schur6-538.word`. The workflow `.github/workflows/lean.yml` compares them.

To check the partitions of the bounds for S(8), S(11) and S(13), run `python3 check_recursive_bounds.py` in the repository root. It needs no packages.

## One-step extensions

The `ClassicalSchur` library includes `ClassicalSchur.OneStepExtension`.
For a proper colouring through `n`, its declaration
`exists_extension_iff_pairs` states both directions between the existence of
an extension through `n + 1` that preserves the positive prefix and the
existence of a colour absent from every monochromatic complementary pair for
`n + 1`. The pair range includes the midpoint when the endpoint is even.
`no_extension_iff_all_colours_blocked` states both directions for failure of
such an extension. The module also supplies specializations at 545 and 546.
These declarations are separate from the core-only `SchurWitness538` theorem;
they do not assert that its witness extends or that a global maximum has been
reached.

From the repository root, install the pinned Lean toolchain using
[elan](https://github.com/leanprover/elan), then run:

```sh
cd lean
lake exe cache get
lake build
```

The added library uses mathlib at commit
`c55e6e786f49471c72fbddbec5415808896aec1e`, the same pin as the source
project, with Lean `v4.35.0-rc3`. The manifest records the full dependency
closure. `lake build SchurSix538` remains available to build the original
core-only theorem separately.

## License

The files in `lean/ClassicalSchur/` come from Adam McKenna's `schur-numbers`
project and are available under the [Apache License 2.0](LICENSE-APACHE).
The original repository's material remains under [CC BY 4.0](LICENSE).
