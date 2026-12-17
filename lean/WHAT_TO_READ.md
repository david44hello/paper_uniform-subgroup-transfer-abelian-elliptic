# What to Read — Uniform Subgroup Transfer (`UniformSubgroupTransfer`)

A short guide to inspecting and verifying this Lean 4 (`v4.35.0`) formalization.

## 1. Start Here (Trust Surface)
1. **`UniformSubgroupTransfer/Defs/Core.lean`** — Every mathematical definition and input record used across all 23 public theorems:
   - Split ambient group `AmbGroupElem` (`M_amb = G ⋉ (V ⊕ F^r)`), independent block group `IndepBlockElem` (`G_tilde`), affine space `AmbientPoint` (`M`), polynomial space `AdPoly` (`F[M]_{≤ d}`), vanishing subspace `vanishingSpace`, quotient `QuotientPoly`, and `hilbertQ`.
   - Field-point subgroup `SurjSubgroup`, degree-1 affine-linear shear `psiShear` and its `MvPolynomial` pullback `psiShearPoly`.
   - Legendre transvections `legendreU0`/`legendreU1`, polynomial size `polySize`, signed binary step count `signedBinarySteps`, Zariski constructibility `IsConstructible`, and `IsZariskiGeneric`.
   - Provenance-separated input structures: `UpstreamOpenAI0a7d702_Exponents`, `HilbertSamuelBase`, `SheetGapData`, `SheetInclusionGapPackage`.
2. **`UniformSubgroupTransfer/Paper/Statements.lean`** — All **23 public theorems** (19 unconditional `PROVED` + 4 `PROVED GIVEN`), matching the frozen challenge file `comparator/Challenge.lean` with zero statement drift.
3. **`CLAIM_MAP.tsv`** & **`AUDIT_NOTES.md`** — Exact mapping from paper sections/results/TeX line ranges to Lean declarations, with transparent provenance and partial-scope boundaries.

## 2. Proof Modules (`UniformSubgroupTransfer/Proofs/`)
- **`AmbientGroup.lean`** — §3.1 group laws & injective embedding `M_amb ↪ G_tilde`, discrepancy block formula `Φ = c⁻¹ σ`, Prop. 3.3(1) left-translation & evaluation, Lemma 3.1 compact-to-Hausdorff quotient homeomorphism & `{0, 1}` weight/Hodge bounds, Prop. 3.3(3)–(4) `[0, 2d]`/`[0, d]` bounds & `{0, 1}` monomial `e₀` integrality, and Remark 1.2 / Setting II concrete witness for all `m, r` (including `m = r = 0`).
- **`UVEAndMonodromy.lean`** — Lemma 4.1 quotient compatibility (`b'_ab = φ_B b_ab`), §4.2 Legendre transvection powers `U₀^ν, U₁^ν` & `sl₂(F)` Lie-bracket span, §4.2 field-point closure criterion & fiberwise `MT_s ⊆ H_k`, Lemma 4.2 central dilation cocycle recovery & annihilator characterization, and Lemma 4.3 exact UVE path identity (`LP = 0`, `κ_L(P) = L^♮ s(P)`, toric `l log y = θ (l r_tor)`).
- **`BinaryDoubling.lean`** — Lemma 4.4 signed binary step bound, `polySize` submultiplicativity/sum bounds, exponential-to-polynomial composition bound `s_t ≤ (2 + N)^C`, and Prop. 4.5 exact sheet identities + pointwise `[OAI-Mon26, Lem. 4.1]` gap kill (denominator upper bound only) + full `SheetInclusionGapPackage` deduction of `Φ(S_k) ⊆ H_k` and `Φ_p(S_k, p) ⊆ H_k`.
- **`LeviShear.lean`** — Lemma 5.1(1) weight splitting `U_H = U_ab ⊕ U_tor`, `G`-invariance, explicit commutator `(h₀ h)(h h₀)⁻¹`, exact cocycle `↔` characterization, uniqueness mod `U_H`; Lemma 5.1(2) degree-1 `MvPolynomial` shear isomorphism `Q_{d,F}(G ⋉ U_H) ≃ₗ Q_{d,F}(H)` + unconditional uniform Hilbert--Samuel summation bound `≥ c₀ d^{d_G + u_H}`; Lemma 5.1(3) ring-automorphism ideal-generation pullback.
- **`UniformContact.lean`** — Lemma 5.2(1) uniform binomial telescope & `C₁ j^{h-1}` bound + quotient dimension bound; Lemma 5.2(2) first-order `psiShear` derivative Lie criterion + unconditional `IsConstructible` + `IrreducibleSpace` + `IsZariskiGeneric` transfer `x ∈ C`.
- **`TransferEngine.lean`** — Lemma 5.3 chain quotient isomorphism `B₁/B₀ ≃ₗ Q_d`, kernel codimension bound, and quotient-commuting `ρQ` intertwining; Prop. 5.4 Step 3 exponent budget, finite-tuple promotion from `limsup` to uniform sheet bound (presupposing sheet constancy), and Prop. 5.4 assembly; Theorem 1.1 unconditional mean jet-order contradiction (pre-`k` choice of `L₀, d, n₀`) and explicitly conditional abstract moving-sheet transfer core.

## 3. Reproducible Verification
From `lean/`:
```bash
./scripts/check.sh
```
This checks the SHA-256 lock (`FROZEN_STATEMENTS_SHA256SUMS`), scans for banned tokens / custom axioms / bare `import Mathlib`, builds `UniformSubgroupTransfer` with zero warnings, and runs `lake env lean PrintAxioms.lean` confirming that all 23 public theorems depend only on a subset of `[propext, Classical.choice, Quot.sound]`.
