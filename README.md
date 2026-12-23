# Uniform Subgroup Transfer for Periods of Abelian Varieties and Elliptic Curves

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/ZEAVS.TBOGL  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25454589  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25147187  
**Hexagon:** https://hexagonmath.org/2612.01622  

## Overview

This repository accompanies the preprint:

> **Uniform Subgroup Transfer for Periods of Abelian Varieties and Elliptic Curves**  
> Dave Goel

We establish a uniform moving-sheet subgroup-inclusion transfer theorem for split one-motives, valid simultaneously over any fixed polarized abelian variety defined over the algebraic numbers and over the varying Legendre elliptic family. Building on the December 2026 period-monodromy and Mumford–Tate preprints of OpenAI, we overcome three obstructions that separate higher-dimensional abelian and varying-modulus problems from the fixed-group exponential case: we present relative first cohomology of points on higher-dimensional abelian schemes via smooth-divisor blowups, control universal-vector-extension path corrections on moving fine sheets through signed binary doubling in a fixed finite atlas, and prove a degree-one affine-linear Levi shear yielding uniform bounded-degree local ideal generation, uniform order-of-contact bounds, and tempered simultaneous active frames across varying arithmetic monodromy groups. This produces a connected complex algebraic subgroup germ inside the period discrepancy locus at the generic point together with a source tangent vector along which the distinguished coordinate varies and whose logarithmic differential lies in the subgroup Lie algebra.

## Contents

- `paper/uniform_subgroup_transfer_abelian_elliptic_v3.pdf` — the preprint, version `v3` (26 pages, 3 figures, 1 table).
- `paper/uniform_subgroup_transfer_abelian_elliptic_v3.tex` — standalone single-file LaTeX source of the PDF above (with all 3 TikZ figures inlined).
- `lean/` — Lean 4 formalization companion (pinned at tag [`v2`](https://github.com/david44hello/paper_uniform-subgroup-transfer-abelian-elliptic/tree/v2/lean), Apache License 2.0).
- Earlier releases: tags [`v1`](https://github.com/david44hello/paper_uniform-subgroup-transfer-abelian-elliptic/tree/v1) and [`v2`](https://github.com/david44hello/paper_uniform-subgroup-transfer-abelian-elliptic/tree/v2).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_uniform-subgroup-transfer-abelian-elliptic/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 18 of 23 checked statements are proved unconditionally (abstract algebraic, combinatorial, topological, and numerical core steps of Section 3.1, Lemma 3.1, Proposition 3.3 parts 1, 3, and 4, Remark 1.2, Lemmas 4.1, 4.2, and 4.4, Section 4.2 Legendre transvections, Lemmas 5.1–5.3 including Lemma 5.1 part 2 from an abstract base Hilbert bound, Proposition 5.4 Step 3, and Theorem 1.1 mean jet-order contradiction), and 5 (the path-identity core of Lemma 4.3, the fiberwise Mumford–Tate inclusion of Section 4.2, Propositions 4.5 and 5.4, and the abstract transfer core of Theorem 1.1) are proved from the Hodge- and toric-orthogonality premises of Lemma 4.3 for the first statement, OpenAI's identity-component equality (OpenAI, 2026, Mumford-Tate) and 2-adic inclusion hypotheses for Section 4.2, and, for the other three, OpenAI's gap, exponent, and limsup bounds (OpenAI, 2026, Period Monodromy) plus the fine-sheet test-package, spreading, and constructibility hypotheses, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorem 1.1, Propositions 3.3, 4.5, and 5.4, and Lemmas 3.1, 4.2–4.4, and 5.1–5.3 as full geometric statements for concrete abelian and Legendre families, including blowup comparison, integral-lattice preservation, 2-adic connectedness and descent, low-height test and rational-height constructions, local ideal generation, algebraic jet filtrations and Griffiths transversality, geometric Hilbert–Samuel and contact bounds, sheet constancy, and constructibility are not formalized as stated.

## License

The paper (`paper/`) is copyright Dave Goel, all rights reserved. The Lean formalization (`lean/`) is licensed under the Apache License 2.0; see `LICENSE` and `NOTICE`.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 09:31:47 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981302** (`2026-12-23 10:39:51 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
