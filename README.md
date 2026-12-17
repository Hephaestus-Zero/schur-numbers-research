# Schur Numbers Research

This repository contains research materials and Lean formalizations concerning classical Schur colorings. A Schur coloring assigns colors to positive integers without a monochromatic solution to x + y = z, including solutions with x = y.

## One-step extensions

The `ClassicalSchur.OneStepExtension` Lean module provides criteria for extending a proper coloring through `n` to `n + 1` while preserving the existing colors. It describes both directions of the test using complementary pairs, including the midpoint when the new endpoint is even. It also includes specializations for six-color extensions from 545 to 546.

The criteria apply to an individual coloring; they do not by themselves establish a global bound on Schur numbers.

## Repository contents

- `lean/ClassicalSchur/` contains the extension theorems and their supporting definitions and proofs.
- `research/` contains research data, including a collection of 545-coloring words.
- `docs/references/` contains the counting research note and links to Alana Goyal's [studying swarms](https://basecase.vc/notes/studying-swarms) article and its accompanying data.

## Build the Lean development

Install [elan](https://github.com/leanprover/elan), then run from the repository root:

```sh
cd lean
lake exe cache get
lake build
```

The project uses Lean `v4.35.0-rc3` and Mathlib pinned at commit `c55e6e786f49471c72fbddbec5415808896aec1e`. The manifest records the full dependency versions. The GitHub Actions workflow builds the development and checks the axioms used by the one-step extension theorems.

## License

The files in `lean/ClassicalSchur/` come from Adam McKenna's `schur-numbers` project and are available under the [Apache License 2.0](LICENSE-APACHE). The original repository material is available under [CC BY 4.0](LICENSE). References retain their own applicable terms.
