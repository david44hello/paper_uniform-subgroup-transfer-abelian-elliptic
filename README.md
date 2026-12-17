# Uniform Subgroup Transfer for Periods of Abelian Varieties and Elliptic Curves

**Author:** Dave Goel  
**Version:** v2 (December 17, 2026; first version December 13, 2026)  
**Zenodo DOI (latest version):** [10.5281/zenodo.25147187](https://doi.org/10.5281/zenodo.25147187)  
**Hexagon Math:** [hexagonmath.org/2612.01622](https://hexagonmath.org/2612.01622)

## Overview

This repository accompanies the preprint:

> **Uniform Subgroup Transfer for Periods of Abelian Varieties and Elliptic Curves**  
> Dave Goel

We establish a uniform moving-sheet subgroup-inclusion transfer theorem for split one-motives, valid simultaneously over any fixed polarized abelian variety defined over the algebraic numbers and over the varying Legendre elliptic family. Building on the December 2026 period-monodromy and Mumford–Tate preprints of OpenAI, we overcome three obstructions that separate higher-dimensional abelian and varying-modulus problems from the fixed-group exponential case: we present relative first cohomology of points on higher-dimensional abelian schemes via smooth-divisor blowups, control universal-vector-extension path corrections on moving fine sheets through signed binary doubling in a fixed finite atlas, and prove a degree-one affine-linear Levi shear yielding uniform bounded-degree local ideal generation, uniform order-of-contact bounds, and tempered simultaneous active frames across varying arithmetic monodromy groups. This produces a connected complex algebraic subgroup germ inside the period discrepancy locus at the generic point together with a source tangent vector along which the distinguished coordinate varies and whose logarithmic differential lies in the subgroup Lie algebra. The algebraic and combinatorial core of the proofs is verified in Lean.

## Lean 4 formalization

The folder [`lean/`](lean/) contains a Lean 4 formalization of the algebraic and combinatorial core of the paper's proofs (zero custom axioms; checked with `lake comparator` using `nanoda 0.4.32`). It consists of 23 compared statements covering Sections 3–5 and the abstract core of Theorem 1.1: 19 are proved without external inputs, and the other 4 (the fiberwise Mumford–Tate inclusion of Section 4.2, Propositions 4.5 and 5.4, and the abstract transfer core of Theorem 1.1) are deduced in Lean from explicitly stated hypotheses. Establishing those hypotheses for the concrete abelian and Legendre families remains outside the formalization. See [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the exact scope and how to verify.

## Contents

- `paper/uniform_subgroup_transfer_abelian_elliptic_v2.pdf` — the preprint, version v2 (26 pages, 3 figures, 1 table).
- `paper/uniform_subgroup_transfer_abelian_elliptic_v2.tex` — standalone single-file LaTeX source of the PDF above (with all 3 TikZ figures inlined).
- `lean/` — Lean 4 formalization (Apache License 2.0).
- Earlier version v1.02: commit [`f2f81a47`](https://github.com/david44hello/paper_uniform-subgroup-transfer-abelian-elliptic/tree/f2f81a47d0263b3d22d7981c53a65506943fadb9).

## License

The paper (`paper/`) is copyright Dave Goel, all rights reserved. The Lean formalization (`lean/`) is licensed under the Apache License 2.0; see `LICENSE` and `NOTICE`.
