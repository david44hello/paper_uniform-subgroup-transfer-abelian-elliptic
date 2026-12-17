# Audit Notes — Uniform Subgroup Transfer for Periods of Abelian Varieties and Elliptic Curves

## 1. Edition & Scope Summary
- **Paper:** *Uniform Subgroup Transfer for Periods of Abelian Varieties and Elliptic Curves* (25 pp.; public `v1.02`, Zenodo `doi:10.5281/zenodo.25147188`, Hexagon `2612.01622`, GitHub `david44hello/paper_uniform-subgroup-transfer-abelian-elliptic` commit `f2f81a47d0263b3d22d7981c53a65506943fadb9`).
- **Frozen source hashes:** PDF MD5 `42cb8f9601e818a1b60dfee570a7deec`; TeX MD5 `4e777faa824f35cdeebda2f25561daf3`.
- **Lean toolchain:** `leanprover/lean4:v4.35.0` with Mathlib `v4.35.0` (`module` mode, `autoImplicit = false`, `relaxedAutoImplicit = false`).
- **Verification scope (partial formalization + explicitly conditional abstract transfer core):** All **23/23** mapped public declarations in `UniformSubgroupTransfer/Paper/Statements.lean` are proved with `0` errors, `0` warnings, `0` `sorry`, and no custom axioms; every declaration depends only on a subset of Lean's three standard axioms `[propext, Classical.choice, Quot.sound]` (for instance `lemma_5_1_part3_local_ideal_pullback` uses only `[propext, Quot.sound]` without `Classical.choice`).
  - **19/23 declarations are `PROVED` unconditionally** in pure Mathlib.
  - **4/23 declarations are `PROVED GIVEN`** explicit provenance-tagged hypotheses (`section_4_2_connected_closure_and_fiber_mt`, `prop_4_5_fine_sheet_inclusion`, `prop_5_4_uniform_mean_jet_order_bound`, `thm_1_1_uniform_subgroup_transfer`).

## 2. Three-Way Provenance Separation
No custom axioms appear anywhere in the codebase. External and bridge inputs enter exclusively as explicit theorem/structure hypotheses, separated into three categories:

### Category A — Pinned Upstream Preprints (OpenAI commit `0a7d702`, Dec. 2026)
1. **`[OAI-Mon26, Lemma 4.1]` (pointwise fine-sheet gap):** Enters `SheetGapData` / `prop_4_5_fine_sheet_inclusion` strictly as the pointwise disjunction `∀ w : S, num w = 0 ∨ Real.exp (-k_pow) ≤ ‖num w‖`, together with a denominator **upper bound** `‖D w‖ ≤ M_D` only (never a denominator lower bound and never blanket vanishing).
2. **`[OAI-Mon26, Prop. 7.1]` (selected-packet `limsup` mean-order ceiling):** Enters `prop_5_4_uniform_mean_jet_order_bound` and `thm_1_1_uniform_subgroup_transfer` strictly as `Filter.limsup` at selected packet points `b_k ∈ S_k` with `a* = 2d`; presupposing sheet constancy (`hh_const`), Lean proves unconditionally the finite-tuple promotion from `limsup` on packet points to the uniform sheet bound `∀ᶠ k, ∀ p ∈ S_k, h(F'_p)/q_k ≤ ((3 - η₀)/η₀) d` (`prop_5_4_step3_exponent_budget_and_constancy_promotion`).
3. **`[OAI-Mon26, Prop. 2.1, Lem. 4.2, Thm. 5.2]` (numerical exponent inequalities):** Recorded numerically in `UpstreamOpenAI0a7d702_Exponents` (`γ, α₀, α, β₋, β₊, η₀`).
4. **`[OAI-MT26, Cor. 6.1]` (identity-component Mumford--Tate identification):** Enters `section_4_2_connected_closure_and_fiber_mt` strictly as the identity-component equality `MT_s = G₂_s^∘` (never assuming connectedness of `G₂_s` at special points).

### Category B — Classical Refereed Literature (External Algebraic / Complex / Hodge Geometry)
- Deligne `[Del71, Thm. 2.3.5]` (strictness of the Hodge filtration), `[Del74, §10.1.3]` (Betti/mixed-Hodge 1-motive realization), `[Del74, (10.1.5)–(10.1.6)]` (Kummer comparison), and `[Del82, Main Thm. 2.11 & Prop. 2.9]` (absolute Hodge cycles on abelian varieties).
- Zywina `[Zyw22, Prop. 3.2(i)]` (Serre connectedness field for `H₁(A)`).
- Clemens `[Cle03, Ch. 2]` (Legendre `Γ(2)` monodromy transvections `U₀, U₁`; only positive powers `U₀^ν, U₁^ν` enter `section_4_2_legendre_gamma2_sl2_span`).
- Mazur--Messing `[MM74]` and Fonseca--Matthes `[FM24]` (universal vector extension and Gauss--Manin connection).
- Classical algebraic geometry: smoothness/triangulability/Artin base change of blowups (Lemma 3.1), Hilbert basis theorem & Hilbert--Samuel lower bound for `Gbar^{M_0}` (`HilbertSamuelBase`), Noetherian Taylor ideal stabilization & Chevalley projection (`IsConstructible`), and Nakayama's lemma (Prop. 5.4 Step 3).

### Category C — Paper-Specific Unformalized Geometric Bridges (Honest Partial-Scope Record)
Where the paper constructs concrete geometric objects on abelian/elliptic schemes over `W/E₀` beyond current Mathlib scheme/Hodge infrastructure, those geometric realizations remain explicit hypotheses while the paper's algebraic, combinatorial, analytic, and quantifier-ordered transfer deductions are proved in Lean:
- `SurjSubgroup` models field-point subgroups `H(F) ⊆ M_amb(F)` surjecting onto `G(F)` with an `F`-vector-space unipotent kernel (without separately encoding scheme-theoretic algebraicity or Zariski connectedness).
- `lemma_3_1_blowup_quotient_homeo_and_weights` proves the compact-to-Hausdorff quotient homeomorphism (`∃ e : X ≃ₜ Y, ⇑e = f`) and the `{0, 1}` exact-sequence weight/Hodge bounds; scheme blowup smoothness and Betti/de Rham/Artin comparison are external.
- `prop_3_3_part3_4_weights_hodge_and_e0_integrality` proves the `[0, 2d]`/`[0, d]` additive bounds and `{0, 1}` monomial evaluation integrality; Prop. 3.3(2) (`[OAI-Mon26, §8.1]` compatible presentation) is external.
- `section_4_2_connected_closure_and_fiber_mt` proves the field-point subgroup extension criterion (`H₀ = H` from kernel inclusion + surjection onto `G`) and fiberwise `MT_s ⊆ H_k`; Zariski-closure connectedness of the `2`-adic Galois image is external.
- `lemma_5_1_part2_shear_and_hilbert_bound` proves the degree-1 `MvPolynomial` shear isomorphism `Q_{d,F}(G ⋉ U_H) ≃ₗ Q_{d,F}(H)` unconditionally AND proves the uniform convolution lower bound `≥ c₀ d^{d_G + u_H}` from abstract `HilbertSamuelBase`; geometric identification of `dimBase ℓ` with `dim Q[Gbar^{M_0}]_{≤ ℓ}` and the tensor-product filtration decomposition of `Q_{d,F}(G ⋉ U_H)` remain external.
- `thm_1_1_uniform_subgroup_transfer` is the **conditional abstract transfer core** of Theorem 1.1: it enforces the paper's exact quantifier order (fixing `(L₀, d, n₀)` with `d ≥ max 1 d₀_ideal` BEFORE choosing the spreading), separates the ground-field Zariski topology on `W` from the explicit analytic topology `τ_k` on each sheet `S_k`, proves Part (1) universally via `prop_4_5_fine_sheet_inclusion` from `SheetInclusionGapPackage` (never assuming `Φ(S_k) ⊆ H_k`), splits `f`-submersion on `sheetTangent` from differentiation of normalized sheet inclusion, derives `(H_k, 1) ⊆ Y_p` by the mean-jet-order contradiction, and transfers to `x ∈ C` via `IsConstructible C` + `IrreducibleSpace W` + `IsZariskiGeneric x`. The geometric realization connecting `SheetInclusionGapPackage`, Hilbert/contact bounds, sheet constancy, `IsConstructible C`, and germ containment `(H, 1) ⊆ Y_p` to the concrete abelian/elliptic schemes on `W` remains external.

## 3. Concrete Non-Vacuity Witness & Boundary Case
- `witness_nonvacuity_settings_and_empty_path` constructs an explicit concrete `GL₂(ℚ)` witness `AmbientSpec ℚ 2 (2 * m) r` (`G = GL₂(ℚ)`, `μ = det`, `a_V = a^{⊕ m}`, `z₀ = 2 I₂`) and `SurjSubgroup` for every `m, r : ℕ`, explicitly including the empty-path boundary case `m = 0, r = 0` (Remark 1.2) where `U_ab = ⊥` and `U_tor = ⊥`.
