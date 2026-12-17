# Schur Numbers Research

<img src="assets/schurjan.jpg" alt="Meme captioned Schur, Jan" width="250">

This repository contains research materials and Lean formalizations concerning classical Schur colorings. A Schur coloring assigns colors to positive integers without a monochromatic solution to x + y = z, including solutions with x = y.

## One-step extensions

The `ClassicalSchur.OneStepExtension` Lean module provides criteria for extending a proper coloring through `n` to `n + 1` while preserving the existing colors. It describes both directions of the test using complementary pairs, including the midpoint when the new endpoint is even. It also includes specializations for six-color extensions from 545 to 546.

The criteria apply to an individual coloring; they do not by themselves establish a global bound on Schur numbers.

The extension formalization was prompted by Onur Eşer's discussion of extendible Schur colorings and the [counting research note he shared](docs/references/counting-schur-colourings.pdf), especially its prefix conflict-graph construction (page 2). The Lean results give a general one-step criterion; they do not formalize the note's numerical or fixed-prefix claims.

## Repository contents

- `lean/ClassicalSchur/` contains the extension theorems and their supporting definitions and proofs.
- `research/` contains [545-coloring words](research/all-545-words.txt), [additional words](research/all-545-words-2.txt), the [independent-site family](research/independent-site-family/), [neighborhood examples](research/neighborhood-545/), and a [note on a universal obstruction](research/universal-obstruction/).
- `docs/references/` contains the counting research note and links to Alana Goyal's [studying swarms](https://basecase.vc/notes/studying-swarms) article and its accompanying data.

## Build the Lean development

Install [elan](https://github.com/leanprover/elan), then run from the repository root:

```sh
cd lean
lake exe cache get
lake build
```

The project uses Lean `v4.37.0` and Mathlib pinned at commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. The manifest records the full dependency versions. The GitHub Actions workflow builds the development and checks the axioms used by the one-step extension theorems.

## License

The files in `lean/ClassicalSchur/` come from Adam McKenna's `schur-numbers` project and are available under the [Apache License 2.0](LICENSE-APACHE). The original repository material is available under [CC BY 4.0](LICENSE). References retain their own applicable terms.
