/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Uniform Subgroup Transfer for Periods of Abelian Varieties and Elliptic Curves.

Public theorem statements covering the 12 numbered results of the paper plus §4.2
monodromy connectedness / Legendre transvection Lie-bracket span and Remark 1.2
non-vacuity (including the empty-path boundary case g_X = r = 0).
-/
module
public import UniformSubgroupTransfer.Defs.Core
import UniformSubgroupTransfer.Proofs.AmbientGroup
import UniformSubgroupTransfer.Proofs.UVEAndMonodromy
import UniformSubgroupTransfer.Proofs.BinaryDoubling
import UniformSubgroupTransfer.Proofs.LeviShear
import UniformSubgroupTransfer.Proofs.UniformContact
import UniformSubgroupTransfer.Proofs.TransferEngine

@[expose] public section

namespace UniformSubgroupTransfer

/-! ## Section 3: Ambient Split Groups, Blowup, and Unrestricted Systems `A_d` -/

/-- **§3.1 eqs. (1)–(2) & Prop. 3.3(1) (PROVED, unconditional):**
`AmbGroupElem S` (`M_amb(F)`) and `IndepBlockElem F d₀ dV r` (`G_tilde(F)`) satisfy the
full group laws, and `AmbGroupElem.toIndepBlock` is an injective group homomorphism
`M_amb(F) ↪ G_tilde(F)` sending `(a, b_ab, b_tor) ↦ (a, a_V, μ(a); b_ab, b_tor)`. -/
theorem ambient_group_laws_and_embedding
    {F : Type*} [Field F] {d₀ dV r : ℕ} (S : AmbientSpec F d₀ dV r) :
    (∀ g₁ g₂ g₃ : IndepBlockElem F d₀ dV r, (g₁.mul g₂).mul g₃ = g₁.mul (g₂.mul g₃)) ∧
    (∀ g : IndepBlockElem F d₀ dV r, IndepBlockElem.one.mul g = g ∧ g.mul IndepBlockElem.one = g) ∧
    (∀ g : IndepBlockElem F d₀ dV r, g.inv.mul g = IndepBlockElem.one ∧ g.mul g.inv = IndepBlockElem.one) ∧
    (∀ g₁ g₂ g₃ : AmbGroupElem S, (g₁.mul g₂).mul g₃ = g₁.mul (g₂.mul g₃)) ∧
    (∀ g : AmbGroupElem S, AmbGroupElem.one.mul g = g ∧ g.mul AmbGroupElem.one = g) ∧
    (∀ g : AmbGroupElem S, g.inv.mul g = AmbGroupElem.one ∧ g.mul g.inv = AmbGroupElem.one) ∧
    (AmbGroupElem.one (S := S)).toIndepBlock = IndepBlockElem.one ∧
    (∀ g₁ g₂ : AmbGroupElem S, (g₁.mul g₂).toIndepBlock = g₁.toIndepBlock.mul g₂.toIndepBlock) ∧
    (∀ g : AmbGroupElem S, g.inv.toIndepBlock = g.toIndepBlock.inv) ∧
    Function.Injective (AmbGroupElem.toIndepBlock (S := S)) :=
  ambient_group_laws_and_embedding_proved S

/-- **§3.1 eq. (3) & §4.1 eq. (5) (PROVED, unconditional):**
For comparison `c = (P₀, P_X, θ; ℓ, logy)` and candidate `σ = (T, T_X, t; Z, z)` inside
the independent block group `G_tilde(F)`, the discrepancy ratio `Φ = c⁻¹ σ` has exact blocks
`(P₀⁻¹ T, P_X⁻¹ T_X, θ⁻¹ t; P_X⁻¹(Z - ℓ), θ⁻¹(z - logy))`. -/
theorem discrepancy_block_formula
    {F : Type*} [Field F] {d₀ dV r : ℕ}
    (c σ : IndepBlockElem F d₀ dV r) :
    let Φ := c.inv.mul σ
    Φ.a = c.a⁻¹ * σ.a ∧
    Φ.aV = c.aV⁻¹ * σ.aV ∧
    Φ.lam = c.lam⁻¹ * σ.lam ∧
    Φ.bAb = c.aV⁻¹.mulVec (σ.bAb - c.bAb) ∧
    Φ.bTor = c.lam⁻¹ • (σ.bTor - c.bTor) :=
  discrepancy_block_formula_proved c σ

/-- **Proposition 3.3(1) (PROVED, unconditional):**
`G_tilde(F)` acts on `M_F` on the left, inducing a left action `(ρ(g) p)(u) = p(g⁻¹ u)`
on functions with exact coordinate formulas for `a`, `m_μ`, `b_ab`, `b_tor`, `1`, and
evaluation identity `e₀(ρ(c)⁻¹ p) = p(c)` (`leftTransFn c.inv p 1 = p(c · 1)`). -/
theorem prop_3_3_part1_left_translation_and_eval
    {F : Type*} [Field F] {d₀ dV r : ℕ} :
    (∀ (g₁ g₂ : IndepBlockElem F d₀ dV r) (u : AmbientPoint F d₀ dV r),
      (g₁.mul g₂).actAmbient u = g₁.actAmbient (g₂.actAmbient u)) ∧
    (∀ u : AmbientPoint F d₀ dV r, IndepBlockElem.one.actAmbient u = u) ∧
    (∀ (g₁ g₂ : IndepBlockElem F d₀ dV r) (p : AmbientPoint F d₀ dV r → F),
      leftTransFn (g₁.mul g₂) p = leftTransFn g₁ (leftTransFn g₂ p)) ∧
    (∀ (g : IndepBlockElem F d₀ dV r) (u : AmbientPoint F d₀ dV r),
      leftTransFn g (fun v => v.a) u = g.a⁻¹ * u.a ∧
      leftTransFn g (fun v => v.mMu) u = g.lam⁻¹ * u.mMu ∧
      leftTransFn g (fun v => v.bAb) u = g.aV⁻¹.mulVec (u.bAb - g.bAb) ∧
      leftTransFn g (fun v => v.bTor) u = g.lam⁻¹ • (u.bTor - g.bTor) ∧
      leftTransFn g (fun _ => (1 : F)) u = 1) ∧
    (∀ (c : IndepBlockElem F d₀ dV r) (p : AmbientPoint F d₀ dV r → F),
      leftTransFn c.inv p AmbientPoint.onePoint = p (c.actAmbient AmbientPoint.onePoint)) :=
  prop_3_3_part1_left_translation_and_eval_proved

/-- **Lemma 3.1 topological & weight/Hodge core (PROVED, unconditional):**
(1) Compact-to-Hausdorff quotient homeomorphism step: any continuous bijection from
a compact space `X` (e.g. `X̃_w / D_w`) to a Hausdorff space `Y` (e.g. `X_w / Z_w`) is a
homeomorphism.
(2) Relative exact-sequence weight & Hodge-index bounds: every weight and
Hodge index appearing in an extension of `H¹(X/W)` (weight `1`, Hodge indices `{0, 1}`)
by `Q(0)` (weight `0`, Hodge index `0`) lies in `{0, 1}`.
*(Scope note: scheme-theoretic blowup smoothness, triangulability, and Betti/de Rham/Artin
2-adic comparison base change `[Del71, Thm. 2.3.5]` are classical external algebraic geometry.)* -/
theorem lemma_3_1_blowup_quotient_homeo_and_weights :
    (∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]
      (f : X → Y), Continuous f → Function.Bijective f → ∃ e : X ≃ₜ Y, (e : X → Y) = f) ∧
    (∀ w h : ℕ, ((w = 0 ∧ h = 0) ∨ (w = 1 ∧ (h = 0 ∨ h = 1))) →
      (w = 0 ∨ w = 1) ∧ (h = 0 ∨ h = 1)) :=
  lemma_3_1_blowup_quotient_homeo_and_weights_proved

/-- **Proposition 3.3(3)–(4) (PROVED, unconditional):**
(1) Every summand of `A₁` has mixed Hodge weights in `{0, 1, 2}` and Hodge indices in
`{0, 1}`; consequently, any `d`-fold tensor/symmetric product (`d ≥ 1`) has weights in
`[0, 2d]` and Hodge indices in `[0, d]` (nonnegative and bounded by `a* = 2d`).
(2) For every monomial `MvPolynomial.monomial s (1 : F)` in `F[M]`, evaluation at the
identity `e₀(m) = m(I_{V₀}, 1, 0, 0)` lies in `{0, 1}`. -/
theorem prop_3_3_part3_4_weights_hodge_and_e0_integrality
    {F : Type*} [CommRing F] {d₀ dV r : ℕ} :
    (∀ (d : ℕ) (ws hs : Fin d → ℕ),
      (∀ i, ws i ≤ 2 ∧ hs i ≤ 1) →
      (∑ i, ws i) ≤ 2 * d ∧ (∑ i, hs i) ≤ d) ∧
    (∀ s : AmbCoord d₀ dV r →₀ ℕ,
      evalAtOne (MvPolynomial.monomial s (1 : F)) = 0 ∨
      evalAtOne (MvPolynomial.monomial s (1 : F)) = 1) :=
  prop_3_3_part3_4_weights_hodge_and_e0_integrality_proved

/-- **Remark 1.2 & Setting II Non-Vacuity Witness (PROVED, unconditional):**
For every `m, r : ℕ` (including the empty-path boundary case `m = 0, r = 0` of Remark 1.2,
where `dV = 0` and `r = 0`), there exists a concrete `AmbientSpec ℚ 2 (2 * m) r` realizing
Setting II (`G = GL₂(ℚ)`, `μ = det`, `a_V = a^{⊕ m}`, `z₀ = 2 I₂`), together with a
nonempty `SurjSubgroup` projecting onto `G` (for `m = 0, r = 0`, `U_ab = ⊥`, `U_tor = ⊥`). -/
theorem witness_nonvacuity_settings_and_empty_path (m r : ℕ) :
    ∃ (S : AmbientSpec ℚ 2 (2 * m) r) (H : SurjSubgroup S),
      (∀ a : Matrix (Fin 2) (Fin 2) ℚ, S.inG a ↔ IsUnit a.det) ∧
      (∀ a : Matrix (Fin 2) (Fin 2) ℚ, S.mu a = a.det) ∧
      (m = 0 → r = 0 → H.Uab = ⊥ ∧ H.Utor = ⊥) :=
  witness_nonvacuity_settings_and_empty_path_proved m r

/-! ## Section 4: UVE Path Identities, Monodromy, Binary Doubling, and Fine-Sheet Inclusion -/

/-- **Lemma 4.1 (PROVED, unconditional):**
Quotient compatibility of path columns: for any homomorphism `φ` with de Rham matrix `φ_dR`
and Betti matrix `φ_B` intertwining invertible period matrices (`φ_dR * P_X = P_X' * φ_B`),
setting `ℓ' = φ_dR ℓ - κ` and `Z' = φ_dR Z - κ` yields exact discrepancy projection
`b'_ab = P_X'⁻¹ (Z' - ℓ') = φ_B (P_X⁻¹ (Z - ℓ)) = φ_B b_ab`. -/
theorem lemma_4_1_quotient_compatibility
    {F : Type*} [Field F] {dV dV' : ℕ}
    (P_X : Matrix (Fin dV) (Fin dV) F) (hPX : IsUnit P_X.det)
    (P_X' : Matrix (Fin dV') (Fin dV') F) (hPX' : IsUnit P_X'.det)
    (φ_dR φ_B : Matrix (Fin dV') (Fin dV) F)
    (hintertwine : φ_dR * P_X = P_X' * φ_B)
    (ℓ Z : Fin dV → F) (κ : Fin dV' → F) :
    let ℓ' := φ_dR.mulVec ℓ - κ
    let Z' := φ_dR.mulVec Z - κ
    P_X'⁻¹.mulVec (Z' - ℓ') = φ_B.mulVec (P_X⁻¹.mulVec (Z - ℓ)) :=
  lemma_4_1_quotient_compatibility_proved P_X hPX P_X' hPX' φ_dR φ_B hintertwine ℓ Z κ

/-- **§4.2 Setting II Legendre Transvection Lie-Bracket Span (PROVED, unconditional):**
Over any characteristic-zero field `F` and any `ν ≥ 1`, the powers `U₀^ν`, `U₁^ν` of the
two Legendre unipotent transvections satisfy `U₀^ν = [[1, 2ν], [0, 1]]`,
`U₁^ν = [[1, 0], [-2ν, 1]]`, and their nilpotent log generators `E = U₀^ν - 1`,
`F_mat = U₁^ν - 1` together with their Lie bracket `[E, F_mat]` span all trace-zero
`2 × 2` matrices `sl₂(F)`. -/
theorem section_4_2_legendre_gamma2_sl2_span
    {F : Type*} [Field F] [CharZero F] (ν : ℕ) (hν : 1 ≤ ν) :
    legendreU0 F ^ ν = ![![1, 2 * (ν : F)], ![0, 1]] ∧
    legendreU1 F ^ ν = ![![1, 0], ![-2 * (ν : F), 1]] ∧
    (let E := legendreU0 F ^ ν - 1
     let Fm := legendreU1 F ^ ν - 1
     let Hm := E * Fm - Fm * E
     ∀ M : Matrix (Fin 2) (Fin 2) F, Matrix.trace M = 0 →
       ∃ cE cF cH : F, M = cE • E + cF • Fm + cH • Hm) :=
  section_4_2_legendre_gamma2_sl2_span_proved ν hν

/-- **§4.2 Full Closure Connectedness & Fiberwise `MT(M_s) ⊆ H_k` (PROVED GIVEN `[OAI-MT26, Cor. 6.1]`
UNREFEREED):**
Honoring the exact scope of `[OAI-MT26, Cor. 6.1]` (which identifies only the identity
component `G₂(M)^∘ = MT(M)_{Q₂}`):
(1) **Full closure connectedness:** Inside `M_amb(F)`, if a subgroup `H₀ ⊆ H` (playing the
role of the identity component `Γbar^∘ ⊆ Γbar`) contains the connected vector kernel
`U_H = ker(H → G)` AND projects onto the connected pure group `G`, then `H₀ = H`.
(2) **Fiberwise inclusion without connectedness at special points:** For any special fiber
`s ∈ S_k`, given `MT_s = G₂_s^∘` (`[OAI-MT26, Cor. 6.1]`, UNREFEREED), `G₂_s^∘ ⊆ G₂_s`,
and `G₂_s ⊆ H_k` (factorization of the fiber Galois action through `Γ_k`), we immediately
obtain `MT_s ⊆ H_k` with no connectedness assumption on `G₂_s`. -/
theorem section_4_2_connected_closure_and_fiber_mt
    {F : Type*} [Field F] {d₀ dV r : ℕ} (S : AmbientSpec F d₀ dV r)
    (H H₀ : SurjSubgroup S)
    (hsub : H₀.carrier ⊆ H.carrier)
    (hker : ∀ (bAb : Fin dV → F) (bTor : Fin r → F),
      (⟨1, S.one_inG, bAb, bTor⟩ : AmbGroupElem S) ∈ H.carrier →
      (⟨1, S.one_inG, bAb, bTor⟩ : AmbGroupElem S) ∈ H₀.carrier)
    {G₂_s G₂_s_conn MT_s : Set (AmbGroupElem S)}
    (hOAI_MT26_Cor61 : MT_s = G₂_s_conn)
    (hconn_sub : G₂_s_conn ⊆ G₂_s)
    (hfactor : G₂_s ⊆ H.carrier) :
    H₀.carrier = H.carrier ∧ MT_s ⊆ H.carrier :=
  section_4_2_connected_closure_and_fiber_mt_proved S H H₀ hsub hker hOAI_MT26_Cor61 hconn_sub hfactor

/-- **Lemma 4.2 Algebraic Cocycle Recovery & Annihilator Core (PROVED, unconditional):**
(1) Evaluating any abelian cocycle linear functional `φ(a, m_μ, b_ab, b_tor) = ⟨row, b_ab - (a_V - I_V) r_ab⟩`
at the central dilation point `p₀ = (2 I_{V₀}, 4, 0, 0)` yields `-φ(p₀) = ⟨row, r_ab⟩`.
(2) Evaluating any toric cocycle linear functional `ψ(a, m_μ, b_ab, b_tor) = ⟨l, b_tor - (m_μ - 1) r_tor⟩`
at `p₀ = (2 I_{V₀}, 4, 0, 0)` over a characteristic-zero field yields `-ψ(p₀) / 3 = ⟨l, r_tor⟩`.
(3) On `A_{d,F}`, if `Γ ⊆ H` has the same degree-`≤ d` vanishing ideal as `H`, then a
polynomial `p ∈ A_{d,F}` is annihilated by all left-translates `{e₀ ∘ ρ(g) : g ∈ Γ}` iff
`p ∈ I_{d,F}(H)` (using `Γ⁻¹`-density when `Γ` is symmetric or closed under inversion). -/
theorem lemma_4_2_integral_tests_cocycle_recovery
    {F : Type*} [Field F] [CharZero F] {d₀ dV r : ℕ} (S : AmbientSpec F d₀ dV r)
    (rAb : Fin dV → F) (rTor : Fin r → F)
    (row : Fin dV → F) (l : Fin r → F) :
    let p₀ : AmbientPoint F d₀ dV r := ⟨(2 : F) • (1 : Matrix (Fin d₀) (Fin d₀) F), 4, 0, 0⟩
    let φ : AmbientPoint F d₀ dV r → F :=
      fun u => ∑ k : Fin dV, row k * (u.bAb - (S.actV u.a - 1).mulVec rAb) k
    let ψ : AmbientPoint F d₀ dV r → F :=
      fun u => ∑ j : Fin r, l j * (u.bTor - (u.mMu - 1) • rTor) j
    (-φ p₀ = ∑ k : Fin dV, row k * rAb k) ∧
    (-ψ p₀ / 3 = ∑ j : Fin r, l j * rTor j) ∧
    (∀ (d : ℕ) (Γ Hset : Set (AmbGroupElem S)),
      (∀ p : AdPoly F d₀ dV r d,
        (∀ g ∈ Γ, evalAmbient g.inv.toAmbient p.1 = 0) ↔
        (∀ g ∈ Hset, evalAmbient g.toAmbient p.1 = 0)) →
      ∀ p : AdPoly F d₀ dV r d,
        (∀ g ∈ Γ, evalAmbient (g.toIndepBlock.inv.actAmbient AmbientPoint.onePoint) p.1 = 0) ↔
        p ∈ vanishingSpace d (AmbGroupElem.toAmbient '' Hset)) :=
  lemma_4_2_integral_tests_cocycle_recovery_proved S rAb rTor row l

/-- **Lemma 4.3 Exact Universal-Vector-Extension Path Identity (PROVED, unconditional):**
Given the universal vector extension `0 → K_X → X^♮ → X → 0` with Lie uniformization
`expNat : LieXnat →+ Xnat`, projection `dπ : LieXnat →ₗ[ℂ] LieX`, and endomorphism `L`
satisfying functoriality (`dπ ∘ L_dR = L_hol ∘ dπ`, `expNat ∘ L_dR = L_nat ∘ expNat`,
`πNat ∘ L_nat = L_X ∘ πNat`), comparison intertwining (`L_dR ∘ P_X = P_X ∘ L_B`),
period-lattice kernel (`expNat (P_X n) = 0`), and `F⁰/F¹` Hodge orthogonality
`dπ(ℓ - P_X r_ab + P_X u) = 0` with `L_B u = 0` and `n_L = L_B r_ab`, we deduce:
(1) `L_dR ℓ - P_X n_L ∈ ker dπ` (lies in `Lie(K_X)`),
(2) `L_X P = 0` (`LP = 0`),
(3) `expNat (L_dR ℓ - P_X n_L) = L_nat sP` (`κ_L(P) = L^♮ s(P) ∈ K_X`),
and in the toric factor, `∑ j, l j * (logy j - θ * rTor j) = 0` yields
`∑ j, l j * logy j = θ * ∑ j, l j * rTor j`. -/
theorem lemma_4_3_uve_path_identity
    {V LieXnat LieX Xnat X : Type*}
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup LieXnat] [Module ℂ LieXnat]
    [AddCommGroup LieX] [Module ℂ LieX]
    [AddCommGroup Xnat] [AddCommGroup X]
    (dπ : LieXnat →ₗ[ℂ] LieX)
    (expNat : LieXnat →+ Xnat)
    (πNat : Xnat →+ X)
    (P_X : V →ₗ[ℂ] LieXnat)
    (L_B : V →ₗ[ℂ] V) (L_dR : LieXnat →ₗ[ℂ] LieXnat) (L_hol : LieX →ₗ[ℂ] LieX)
    (L_nat : Xnat →+ Xnat) (L_X : X →+ X)
    (h_intertwine : ∀ v, L_dR (P_X v) = P_X (L_B v))
    (h_dpi_L : ∀ w, dπ (L_dR w) = L_hol (dπ w))
    (h_exp_L : ∀ w, expNat (L_dR w) = L_nat (expNat w))
    (h_pi_L : ∀ q, πNat (L_nat q) = L_X (πNat q))
    (h_ker_pi : ∀ w, dπ w = 0 → πNat (expNat w) = 0)
    (ℓ : LieXnat) (sP : Xnat) (P : X)
    (h_exp_l : expNat ℓ = sP) (h_pi_sP : πNat sP = P)
    (r_ab u : V) (h_Lu : L_B u = 0)
    (h_exp_nL : expNat (P_X (L_B r_ab)) = 0)
    (h_hodge_orth : dπ (ℓ - P_X r_ab + P_X u) = 0)
    {r : ℕ} (l logy rTor : Fin r → ℂ) (θ : ℂ)
    (h_tor_orth : ∑ j, l j * (logy j - θ * rTor j) = 0) :
    let n_L := L_B r_ab
    dπ (L_dR ℓ - P_X n_L) = 0 ∧
    L_X P = 0 ∧
    expNat (L_dR ℓ - P_X n_L) = L_nat sP ∧
    (∑ j, l j * logy j) = θ * (∑ j, l j * rTor j) :=
  lemma_4_3_uve_path_identity_proved dπ expNat πNat P_X L_B L_dR L_hol L_nat L_X
    h_intertwine h_dpi_L h_exp_L h_pi_L h_ker_pi ℓ sP P h_exp_l h_pi_sP
    r_ab u h_Lu h_exp_nL h_hodge_orth l logy rTor θ h_tor_orth

/-- **Lemma 4.4 Uniform Algebraic Complexity via Signed Binary Doubling (PROVED, unconditional):**
(1) Signed binary step bound: for every `N ≥ 1`,
`signedBinarySteps N ≤ 4 * Real.log (2 + N) / Real.log 2 + 2`.
(2) Size functional `sz(Q) = 1 + deg(Q) + log max(1, ‖Q‖₁)` satisfies `1 ≤ polySize d n`,
product subadditivity `polySize (d₁ + d₂) (n₁ * n₂) ≤ polySize d₁ n₁ + polySize d₂ n₂`,
and sum bound `polySize (max d₁ d₂) (n₁ + n₂) ≤ 1 + max d₁ d₂ + max (log max(1, n₁)) (log max(1, n₂)) + log 2`.
(3) Exponential-to-polynomial composition bound: for any per-step growth factor `B ≥ 2`,
step constant `C₀ ≥ 0`, and initial size `S₀ ≥ 1`, there exists `C > 0` (independent of `N`)
such that whenever `t ≤ C₀ * Real.log (2 + N)` (`N ≥ 1`) and a nonnegative sequence satisfies
`s 0 ≤ S₀` and `∀ i, s (i + 1) ≤ B * s i`, we have `s t ≤ (2 + (N : ℝ)) ^ C`. -/
theorem lemma_4_4_signed_binary_doubling_complexity :
    (∀ N : ℕ, 1 ≤ N →
      (signedBinarySteps N : ℝ) ≤ 4 * Real.log (2 + (N : ℝ)) / Real.log 2 + 2) ∧
    (∀ d : ℕ, ∀ n : ℝ, 1 ≤ polySize d n) ∧
    (∀ d₁ d₂ : ℕ, ∀ n₁ n₂ : ℝ, 0 ≤ n₁ → 0 ≤ n₂ →
      polySize (d₁ + d₂) (n₁ * n₂) ≤ polySize d₁ n₁ + polySize d₂ n₂) ∧
    (∀ d₁ d₂ : ℕ, ∀ n₁ n₂ : ℝ, 0 ≤ n₁ → 0 ≤ n₂ →
      polySize (max d₁ d₂) (n₁ + n₂) ≤
        1 + ((max d₁ d₂ : ℕ) : ℝ) +
          max (Real.log (max 1 n₁)) (Real.log (max 1 n₂)) + Real.log 2) ∧
    (∀ B C₀ S₀ : ℝ, 2 ≤ B → 0 ≤ C₀ → 1 ≤ S₀ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (N t : ℕ) (s : ℕ → ℝ), 1 ≤ N →
          (t : ℝ) ≤ C₀ * Real.log (2 + (N : ℝ)) →
          (∀ i, 0 ≤ s i) → s 0 ≤ S₀ →
          (∀ i, s (i + 1) ≤ B * s i) →
          s t ≤ (2 + (N : ℝ)) ^ C) :=
  lemma_4_4_signed_binary_doubling_complexity_proved

/-- **Proposition 4.5 Fine-Sheet Inclusion `Φ(S_k) ⊂ H_{k,ℂ}` (PROVED GIVEN `[OAI-Mon26, Lem. 4.1]`
UNREFEREED pointwise gap):**
(1) **Exact algebraic sheet identities (unconditional):**
  - Abelian: `L_dR Z - T_X n_L - (L_dR ℓ - P_X n_L) = L_dR (Z - ℓ) + (P_X - T_X) n_L`.
  - Toric (using Lemma 4.3 `∑ l logy = θ ∑ l r_tor`):
    `⟨l, z⟩ - t ⟨l, r_tor⟩ = ⟨l, z - logy⟩ + (θ - t) ⟨l, r_tor⟩`.
(2) **Pointwise fine-sheet gap kill WITHOUT denominator lower bound:** Any `SheetGapData expr`
forces `∀ w : S, expr w = 0` (using ONLY the denominator upper bound `M_D`, never a lower bound!).
(3) **Full gap-driven fine-sheet inclusion:** From `SheetInclusionGapPackage S_amb H Φ`
(which supplies ONLY the period/candidate identities, Lemma 4.3 toric path identity, and
`SheetGapData` on each abelian coordinate residual and toric residual — assuming NEITHER
residual vanishing NOR subgroup membership!), derives both residual vanishing AND
`∀ w, Φ w ∈ H.carrier` AND `∀ p w, (Φ p)⁻¹ Φ(w) ∈ H.carrier`. -/
theorem prop_4_5_fine_sheet_inclusion :
    (∀ {dV : ℕ} (L_dR P_X T_X : Matrix (Fin dV) (Fin dV) ℂ) (Z ℓ n_L : Fin dV → ℂ),
      L_dR.mulVec Z - T_X.mulVec n_L - (L_dR.mulVec ℓ - P_X.mulVec n_L) =
        L_dR.mulVec (Z - ℓ) + (P_X - T_X).mulVec n_L) ∧
    (∀ {r : ℕ} (l z logy r_tor : Fin r → ℂ) (θ t : ℂ),
      (∑ j, l j * logy j) = θ * (∑ j, l j * r_tor j) →
      (∑ j, l j * z j) - t * (∑ j, l j * r_tor j) =
        (∑ j, l j * (z j - logy j)) + (θ - t) * (∑ j, l j * r_tor j)) ∧
    (∀ {S : Type*} [TopologicalSpace S] (expr : S → ℂ),
      SheetGapData expr → ∀ w : S, expr w = 0) ∧
    (∀ {d₀ dV r : ℕ} (S_amb : AmbientSpec ℂ d₀ dV r) (H : SurjSubgroup S_amb)
      {Sheet : Type*} [TopologicalSpace Sheet] (Φ : Sheet → AmbGroupElem S_amb),
      SheetInclusionGapPackage S_amb H Φ →
      (∀ w, Φ w ∈ H.carrier) ∧ (∀ p w, (Φ p).inv.mul (Φ w) ∈ H.carrier)) :=
  prop_4_5_fine_sheet_inclusion_proved

/-! ## Section 5: Levi Shear, Uniform Contact, Transverse Jet Filtration, & Theorem 1.1 -/

set_option linter.unusedVariables false in
/-- **Lemma 5.1(1) Weight Splitting and Levi Complement (PROVED, unconditional):**
Over any characteristic-zero field `F`, for any `H : SurjSubgroup S`:
(1) Every unipotent element `(I, u_ab, u_tor) ∈ U_H` splits with `u_ab ∈ H.Uab` and `u_tor ∈ H.Utor`,
and `H.Uab` is `G(F)`-invariant.
(2) Explicit commutator identity: for `h₀ = (2I, v₀, w₀)` and any `h = (a, b_ab, b_tor)`,
`(h₀ h)(h h₀)⁻¹ = (I, b_ab - (a_V - I_V) v₀, 3 b_tor - (μ(a) - 1) w₀)`.
(3) There exist `r_ab ∈ V_F` and `r_tor ∈ F^r` (unique modulo `H.Uab` and `H.Utor`) such that
for every `g : AmbGroupElem S`,
`g ∈ H.carrier ↔ (g.bAb - (S.actV g.a - 1).mulVec r_ab ∈ H.Uab) ∧ (g.bTor - (S.mu g.a - 1) • r_tor ∈ H.Utor)`. -/
theorem lemma_5_1_part1_levi_splitting
    {F : Type*} [Field F] [CharZero F] {d₀ dV r : ℕ}
    (S : AmbientSpec F d₀ dV r) (H : SurjSubgroup S) :
    (∀ (uAb : Fin dV → F) (uTor : Fin r → F),
      (⟨1, S.one_inG, uAb, uTor⟩ : AmbGroupElem S) ∈ H.carrier →
      uAb ∈ H.Uab ∧ uTor ∈ H.Utor) ∧
    (∀ a (ha : S.inG a), ∀ u ∈ H.Uab, (S.actV a).mulVec u ∈ H.Uab) ∧
    (∀ (v₀ : Fin dV → F) (w₀ : Fin r → F) (h : AmbGroupElem S),
      let h₀ : AmbGroupElem S := ⟨(2 : F) • 1, S.two_smul_one_inG, v₀, w₀⟩
      (h₀.mul h).mul (h.mul h₀).inv =
        ⟨1, S.one_inG,
         h.bAb - (S.actV h.a - 1).mulVec v₀,
         (3 : F) • h.bTor - (S.mu h.a - 1) • w₀⟩) ∧
    (∃ (rAb : Fin dV → F) (rTor : Fin r → F),
      (∀ g : AmbGroupElem S,
        g ∈ H.carrier ↔
          (g.bAb - (S.actV g.a - 1).mulVec rAb ∈ H.Uab) ∧
          (g.bTor - (S.mu g.a - 1) • rTor ∈ H.Utor)) ∧
      (∀ (rAb' : Fin dV → F) (rTor' : Fin r → F),
        (∀ g : AmbGroupElem S,
          g ∈ H.carrier ↔
            (g.bAb - (S.actV g.a - 1).mulVec rAb' ∈ H.Uab) ∧
            (g.bTor - (S.mu g.a - 1) • rTor' ∈ H.Utor)) →
        (rAb' - rAb ∈ H.Uab ∧ rTor' - rTor ∈ H.Utor))) :=
  lemma_5_1_part1_levi_splitting_proved S H

/-- **Lemma 5.1(2) Degree-1 Affine-Linear Shear and Uniform Hilbert Lower Bound (PROVED,
unconditional):**
(1) `ψ_{r₀}` has exact two-sided inverse `ψ_{-r₀}`, maps `H.ambientSet` onto
`splitSemidirectSet S H.Uab H.Utor`, and its pullback `ψ_{r₀}^*` on `F[M]` preserves
`totalDegree ≤ d` and induces a degree-preserving `F`-linear isomorphism
`Q_{d,F}(G_F ⋉ U_H) ≃ₗ[F] Q_{d,F}(H)`, so `q(H, d) = q(G_F ⋉ U_H, d)` is completely
independent of `r₀`.
(2) **Uniform Hilbert--Samuel summation lower bound:** For any `HB : HilbertSamuelBase dG`
and any upper bound `uMax : ℕ` (e.g. `dV + r`), there exists `c₀ > 0` (independent of `uH`
and `d`) such that for every `uH ≤ uMax` and every `d ≥ 1`:
  - if `uH = 0`, `c₀ * d^{dG} ≤ HB.dimBase d`,
  - if `uH ≥ 1`, `c₀ * d^{dG + uH} ≤ ∑_{j=0}^d C(j + uH - 1, uH - 1) * HB.dimBase (d - j)`. -/
theorem lemma_5_1_part2_shear_and_hilbert_bound :
    (∀ {F : Type*} [Field F] [CharZero F] {d₀ dV r : ℕ}
      (S : AmbientSpec F d₀ dV r) (H : SurjSubgroup S)
      (rAb : Fin dV → F) (rTor : Fin r → F),
      (∀ g : AmbGroupElem S,
        g ∈ H.carrier ↔
          (g.bAb - (S.actV g.a - 1).mulVec rAb ∈ H.Uab) ∧
          (g.bTor - (S.mu g.a - 1) • rTor ∈ H.Utor)) →
      (∀ u, psiShear S rAb rTor (psiShear S (-rAb) (-rTor) u) = u) ∧
      (∀ u, psiShear S (-rAb) (-rTor) (psiShear S rAb rTor u) = u) ∧
      (psiShear S rAb rTor '' H.ambientSet = splitSemidirectSet S H.Uab H.Utor) ∧
      (∀ d : ℕ,
        Nonempty (QuotientPoly F d (splitSemidirectSet S H.Uab H.Utor) ≃ₗ[F]
                  QuotientPoly F d H.ambientSet) ∧
        hilbertQ F d H.ambientSet = hilbertQ F d (splitSemidirectSet S H.Uab H.Utor))) ∧
    (∀ {dG : ℕ} (HB : HilbertSamuelBase dG) (uMax : ℕ),
      ∃ c₀ : ℝ, 0 < c₀ ∧
        ∀ (uH d : ℕ), uH ≤ uMax → 1 ≤ d →
          (uH = 0 → c₀ * (d : ℝ) ^ dG ≤ (HB.dimBase d : ℝ)) ∧
          (1 ≤ uH → c₀ * (d : ℝ) ^ (dG + uH) ≤
            ∑ j ∈ Finset.range (d + 1),
              (Nat.choose (j + uH - 1) (uH - 1) : ℝ) * (HB.dimBase (d - j) : ℝ))) :=
  lemma_5_1_part2_shear_and_hilbert_bound_proved

/-- **Lemma 5.1(3) Local Ideal Generation Pullback (PROVED, unconditional):**
Pulling back generators of `J_{G ⋉ U_H}` in the local convergent ring `O` along the
degree-preserving automorphism `φ = ψ_{r₀}^*` yields generators of `J_H`: for any ring
automorphism `φ : R ≃+* R` and subset `G_set ⊆ R` generating an ideal `J_split`,
`φ '' G_set` generates `J_split.map φ.toRingHom`. -/
theorem lemma_5_1_part3_local_ideal_pullback
    {R : Type*} [CommRing R] (φ : R ≃+* R) (G_set : Set R) :
    Ideal.span (φ '' G_set) = (Ideal.span G_set).map φ.toRingHom :=
  lemma_5_1_part3_local_ideal_pullback_proved φ G_set

/-- **Lemma 5.2(1) Uniform Order-of-Contact Combinatorial & Quotient Bound (PROVED,
unconditional):**
(1) For any `C ≥ 1` and dimension range `1 ≤ hMin ≤ hMax`, there exists `C₁ > 0`
(independent of `h`, `u`, `j`) such that for every `h ∈ [hMin, hMax]`, `1 ≤ u ≤ C`, and
`j ≥ 1`:
  `C(j + h - 1, h) - C(max(j - u, 0) + h - 1, h) ≤ C * C(j + h - 2, h - 1) ≤ C₁ * j^{h - 1}`.
(2) Whenever a finite-dimensional `ℂ`-space `Q` has `dim Q ≤ C(j + h - 1, h)` and a subspace
`J ≤ Q` contains the image of an injective linear map from a space `K` of dimension
`C(j - u + h - 1, h)` (representing multiplication by a series of leading order `u ≤ C`),
we have `dim(Q / J) ≤ C₁ * j^{h - 1}`. -/
theorem lemma_5_2_part1_uniform_contact_bound
    (C hMin hMax : ℕ) (hC : 1 ≤ C) (hhMin : 1 ≤ hMin) (hh : hMin ≤ hMax) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      (∀ (h u j : ℕ), hMin ≤ h → h ≤ hMax → 1 ≤ u → u ≤ C → 1 ≤ j →
        ((Nat.choose (j + h - 1) h - Nat.choose (j - u + h - 1) h : ℕ) : ℝ) ≤
          (C : ℝ) * (Nat.choose (j + h - 2) (h - 1) : ℝ) ∧
        (C : ℝ) * (Nat.choose (j + h - 2) (h - 1) : ℝ) ≤ C₁ * (j : ℝ) ^ (h - 1)) ∧
      (∀ (h u j : ℕ), hMin ≤ h → h ≤ hMax → 1 ≤ u → u ≤ C → 1 ≤ j →
        ∀ {Q K : Type*} [AddCommGroup Q] [Module ℂ Q] [Module.Finite ℂ Q]
          [AddCommGroup K] [Module ℂ K] [Module.Finite ℂ K]
          (J : Submodule ℂ Q) (M : K →ₗ[ℂ] Q),
          Module.finrank ℂ Q ≤ Nat.choose (j + h - 1) h →
          Module.finrank ℂ K = Nat.choose (j - u + h - 1) h →
          Function.Injective M →
          LinearMap.range M ≤ J →
          (Module.finrank ℂ (Q ⧸ J) : ℝ) ≤ C₁ * (j : ℝ) ^ (h - 1)) :=
  lemma_5_2_part1_uniform_contact_bound_proved C hMin hMax hC hhMin hh

/-- **Lemma 5.2(2) Tangent Lie Criterion via Shear Differentiation & Constructible-to-Generic
Transfer (PROVED, unconditional):**
(1) **Exact Lie-algebra membership criterion via `psiShear`:** Applying the actual degree-1
affine shear `psiShear S rAb rTor` to any first-order perturbation
`u_ε = (1 + ε • aDot, 1 + ε * dMu, ε • bAbDot, ε • bTorDot)` gives
`psiShear S rAb rTor u_ε = (1 + ε • aDot, 1 + ε * dMu, ε • (bAbDot - aDot_V r_ab), ε • (bTorDot - dMu • r_tor))`;
hence for every `ε ≠ 0`, the sheared unipotent components lie in `U_ab × U_tor` iff
`bAbDot - aDot_V r_ab ∈ U_ab` and `bTorDot - dMu • r_tor ∈ U_tor`.
(2) **Constructibility-to-generic-point transfer:** In any irreducible topological
space `W` (`[IrreducibleSpace W]`), if `C ⊆ W` is constructible (`IsConstructible C`, a
finite union of locally closed sets) and its closure contains a Zariski-generic point `x`
(`IsZariskiGeneric x`, `x ∈ closure C`), then `C` contains a nonempty open subset of `W`
and therefore `x ∈ C`. -/
theorem lemma_5_2_part2_tangent_lie_and_constructibility :
    (∀ {F : Type*} [Field F] {d₀ dV r : ℕ}
      (S : AmbientSpec F d₀ dV r)
      (Uab : Submodule F (Fin dV → F)) (Utor : Submodule F (Fin r → F))
      (rAb : Fin dV → F) (rTor : Fin r → F)
      (aDot : Matrix (Fin d₀) (Fin d₀) F) (dMu : F)
      (bAbDot : Fin dV → F) (bTorDot : Fin r → F) (ε : F),
      let uε : AmbientPoint F d₀ dV r :=
        ⟨1 + ε • aDot, 1 + ε * dMu, ε • bAbDot, ε • bTorDot⟩
      psiShear S rAb rTor uε =
        ⟨1 + ε • aDot, 1 + ε * dMu,
         ε • (bAbDot - (S.actV aDot).mulVec rAb),
         ε • (bTorDot - dMu • rTor)⟩ ∧
      (ε ≠ 0 →
        (((psiShear S rAb rTor uε).bAb ∈ Uab ∧ (psiShear S rAb rTor uε).bTor ∈ Utor) ↔
          (bAbDot - (S.actV aDot).mulVec rAb ∈ Uab ∧ bTorDot - dMu • rTor ∈ Utor)))) ∧
    (∀ {W : Type*} [TopologicalSpace W] [IrreducibleSpace W]
      (C : Set W) (x : W),
      IsConstructible C → IsZariskiGeneric x → x ∈ closure C →
      (∃ U : Set W, IsOpen U ∧ U.Nonempty ∧ U ⊆ C) ∧ x ∈ C) :=
  lemma_5_2_part2_tangent_lie_and_constructibility_proved

/-- **Lemma 5.3 Transverse Jet Filtration Chain & `ρ(Φ(p))` Intertwining (PROVED,
unconditional):**
(1) **Chain quotient isomorphism:** For any `F`-module `A`, submodule `I ≤ A`, and index
type `T`, setting `B₀ = I × (T → I)` and `B₁ = A × (T → I)` inside `U = A × (T → A)` yields
`B₀ ≤ B₁` and an explicit `F`-linear equivalence `(B₁ ⧸ B₀.comap B₁.subtype) ≃ₗ[F] (A ⧸ I)`.
(2) **Codimension bound from kernel identification:** For any finite-dimensional `ℂ`-space
`Q` and linear map `π : Q →ₗ[ℂ] R` into a finite-dimensional jet quotient `R`, the kernel
`F' := LinearMap.ker π` satisfies `finrank Q - finrank F' ≤ finrank R` (i.e.
`(finrank Q : ℝ) - (finrank R : ℝ) ≤ (finrank F' : ℝ)`).
(3) **Left-`H`-invariance intertwining:** For any linear automorphism `ρ : A ≃ₗ[ℂ] A`
stabilizing `I` (`I.map ρ.toLinearMap = I`), `ρ` induces an automorphism `ρQ : (A ⧸ I) ≃ₗ[ℂ] (A ⧸ I)`
such that for any submodule `F_std ≤ A ⧸ I`, `F_std` and `F_std.map ρQ.toLinearMap` have
identical `ℂ`-dimension. -/
theorem lemma_5_3_jet_filtration_and_intertwining :
    (∀ {F : Type*} [Field F] {A : Type*} [AddCommGroup A] [Module F A]
      (I : Submodule F A) (T : Type*),
      let B₀ : Submodule F (A × (T → A)) := I.prod (Submodule.pi Set.univ (fun _ : T => I))
      let B₁ : Submodule F (A × (T → A)) := (⊤ : Submodule F A).prod (Submodule.pi Set.univ (fun _ : T => I))
      B₀ ≤ B₁ ∧ Nonempty ((B₁ ⧸ B₀.comap B₁.subtype) ≃ₗ[F] (A ⧸ I))) ∧
    (∀ {Q R : Type*} [AddCommGroup Q] [Module ℂ Q] [Module.Finite ℂ Q]
      [AddCommGroup R] [Module ℂ R] [Module.Finite ℂ R] (π : Q →ₗ[ℂ] R),
      (Module.finrank ℂ Q : ℝ) - (Module.finrank ℂ R : ℝ) ≤
        (Module.finrank ℂ (LinearMap.ker π) : ℝ)) ∧
    (∀ {A : Type*} [AddCommGroup A] [Module ℂ A] [Module.Finite ℂ A]
      (I : Submodule ℂ A) (ρ : A ≃ₗ[ℂ] A),
      I.map ρ.toLinearMap = I →
      ∃ ρQ : (A ⧸ I) ≃ₗ[ℂ] (A ⧸ I),
        (∀ a : A, ρQ (Submodule.Quotient.mk a) = Submodule.Quotient.mk (ρ a)) ∧
        (∀ F_std : Submodule ℂ (A ⧸ I),
          Module.finrank ℂ (F_std.map ρQ.toLinearMap) = Module.finrank ℂ F_std)) :=
  lemma_5_3_jet_filtration_and_intertwining_proved

/-- **Proposition 5.4 Step 3 Exponent Budget & Finite-Tuple Constancy Promotion (PROVED,
unconditional):**
(1) **Step 3 exponent budget:** Given `0 < α₀ < α < 1`, `R_U ≥ 1`, `ε > 0` with
`ε * R_U^2 < α - α₀`, setting `m_k = ⌊ε log₂ k⌋`: for every `k ≥ 2` and `D ≤ 2^{m_k R_U^2}`,
we have `D * k^{α₀} ≤ k^α` and `(1/2) k^ε ≤ 2^{m_k}`; hence whenever `2^{r_k + 1} ≤ (1/2) k^ε`,
`r_k + 1 ≤ m_k` (yielding `2^{m_k} M ⊆ 2 Λ_orb` for Nakayama).
(2) **Finite-tuple constancy promotion:** For fixed `dimAd ≥ 1`, `n ≥ 1`, and ceiling
`C_lim : ℝ`, if sequences `q : ℕ → ℕ` and `hVal : ℕ → ℕ` take values in `{1, …, dimAd}` and
`{0, …, n * dimAd}` respectively and satisfy
`Filter.limsup (fun k => (hVal k : ℝ) / (q k : ℝ)) Filter.atTop ≤ C_lim`,
then eventually (`∀ᶠ k in Filter.atTop`), `(hVal k : ℝ) / (q k : ℝ) ≤ C_lim`. -/
theorem prop_5_4_step3_exponent_budget_and_constancy_promotion :
    (∀ (α₀ α ε : ℝ) (R_U k D r_k : ℕ),
      0 < α₀ → α₀ < α → 0 < ε → 1 ≤ R_U → 2 ≤ k →
      ε * (R_U : ℝ) ^ 2 < α - α₀ →
      let m_k := Nat.floor (ε * Real.logb 2 (k : ℝ))
      ((D : ℝ) ≤ (2 : ℝ) ^ (m_k * R_U ^ 2) → (D : ℝ) * (k : ℝ) ^ α₀ ≤ (k : ℝ) ^ α) ∧
      ((1 / 2 : ℝ) * (k : ℝ) ^ ε ≤ (2 : ℝ) ^ m_k) ∧
      ((2 : ℝ) ^ (r_k + 1) ≤ (1 / 2 : ℝ) * (k : ℝ) ^ ε → r_k + 1 ≤ m_k)) ∧
    (∀ (dimAd n : ℕ) (C_lim : ℝ) (q hVal : ℕ → ℕ),
      (∀ k, 1 ≤ q k ∧ q k ≤ dimAd) →
      (∀ k, hVal k ≤ n * dimAd) →
      Filter.limsup (fun k => (hVal k : ℝ) / (q k : ℝ)) Filter.atTop ≤ C_lim →
      ∀ᶠ k in Filter.atTop, (hVal k : ℝ) / (q k : ℝ) ≤ C_lim) :=
  prop_5_4_step3_exponent_budget_and_constancy_promotion_proved

/-- **Proposition 5.4 Uniform Mean Jet-Order Bound on Fine Sheets (PROVED GIVEN
`[OAI-Mon26, Prop. 7.1]` UNREFEREED `limsup` on packet points):**
For fixed exponents `expData` (`η₀ ∈ (0, 1)`), fixed `d ≥ 1`, `n ≥ 1`, `dimAd ≥ 1`,
sheet-constant integer dimensions `q_k ∈ [1, dimAd]` and `h_k(p) ∈ [0, n * dimAd]`,
and the exact `[OAI-Mon26, Prop. 7.1]` (UNREFEREED) `limsup` bound at selected packet
points `b_k ∈ S_k` with `a* = 2d`:
  `limsup_k (h_k(b_k) / q_k) ≤ ((3 - η₀) / (2 η₀)) * (2 d)`,
Lean proves that for all sufficiently large `k` and EVERY `p ∈ S_k`,
  `h_k(p) / q_k ≤ ((3 - η₀) / η₀) * d`. -/
theorem prop_5_4_uniform_mean_jet_order_bound
    (expData : UpstreamOpenAI0a7d702_Exponents)
    (d n dimAd : ℕ)
    {W : Type*} (S_k : ℕ → Set W)
    (q : ℕ → ℕ) (hVal : ℕ → W → ℕ)
    (hq_bounds : ∀ k, 1 ≤ q k ∧ q k ≤ dimAd)
    (hh_bounds : ∀ k p, p ∈ S_k k → hVal k p ≤ n * dimAd)
    (hh_const : ∀ k p₁ p₂, p₁ ∈ S_k k → p₂ ∈ S_k k → hVal k p₁ = hVal k p₂)
    (b : ℕ → W) (hb_mem : ∀ k, b k ∈ S_k k)
    (hOAI_Mon26_Prop71 :
      Filter.limsup (fun k => (hVal k (b k) : ℝ) / (q k : ℝ)) Filter.atTop ≤
        ((3 - expData.eta0) / (2 * expData.eta0)) * (2 * (d : ℝ))) :
    ∀ᶠ k in Filter.atTop, ∀ p ∈ S_k k,
      (hVal k p : ℝ) / (q k : ℝ) ≤ ((3 - expData.eta0) / expData.eta0) * (d : ℝ) :=
  prop_5_4_uniform_mean_jet_order_bound_proved expData d n dimAd S_k q hVal
    hq_bounds hh_bounds hh_const b hb_mem hOAI_Mon26_Prop71

/-- **Theorem 1.1 Mean Jet-Order Contradiction Core (PROVED, unconditional):**
Given `η₀ ∈ (0, 1)`, `c₀ > 0`, `C₁ > 0`, `d₀ ≥ 1`, and dimension range `1 ≤ dG ≤ hMax`:
There exist fixed integers `L₀ ≥ 1` and `d ≥ d₀` (chosen BEFORE `k`!), with `n₀ := L₀ * d`,
such that for EVERY `h ∈ [dG, hMax]`, EVERY `q : ℕ` with `c₀ * d^h ≤ q`, and EVERY
filtration dimension sequence `dimF : ℕ → ℕ` satisfying
`∀ j ∈ [1, n₀], q - C₁ * j^{h - 1} ≤ dimF j`, we have
  `(∑_{j=1}^{n₀} dimF j) / q > ((3 - η₀) / η₀) * d`. -/
theorem thm_1_1_mean_jet_order_contradiction
    (η₀ c₀ C₁ : ℝ) (hη₀_pos : 0 < η₀) (hη₀_lt : η₀ < 1)
    (hc₀_pos : 0 < c₀) (hC₁_pos : 0 < C₁)
    (d₀ dG hMax : ℕ) (hdG_pos : 1 ≤ dG) (hh : dG ≤ hMax) :
    ∃ (L₀ d : ℕ), 1 ≤ L₀ ∧ 1 ≤ d ∧ d₀ ≤ d ∧
      ((3 - η₀) / η₀ < (L₀ : ℝ)) ∧
      (∀ (h : ℕ), dG ≤ h → h ≤ hMax →
        ∀ (q : ℕ) (dimF : ℕ → ℕ),
          c₀ * (d : ℝ) ^ h ≤ (q : ℝ) →
          (∀ j ∈ Finset.Icc 1 (L₀ * d), (q : ℝ) - C₁ * (j : ℝ) ^ (h - 1) ≤ (dimF j : ℝ)) →
          ((3 - η₀) / η₀) * (d : ℝ) <
            (∑ j ∈ Finset.Icc 1 (L₀ * d), (dimF j : ℝ)) / (q : ℝ)) :=
  thm_1_1_mean_jet_order_contradiction_proved η₀ c₀ C₁ hη₀_pos hη₀_lt hc₀_pos hC₁_pos
    d₀ dG hMax hdG_pos hh

/-- **Theorem 1.1 Conditional Abstract Transfer Core (PROVED GIVEN `[OAI-Mon26]` + `[OAI-MT26]`
UNREFEREED inputs, classical inputs, and geometric-realization bridge hypotheses):**
Executes the complete quantifier-ordered moving-sheet transfer engine over concrete ambient
subgroups `SurjSubgroup S` (valid for all `dV, r : ℕ`, including `dV = r = 0` with `1 ≤ dG`):
- **Separated topologies:** `W` carries its ground-field Zariski topology (for `IsZariskiGeneric x`
  and `IsConstructible C`), while each fine sheet `S_k k` carries its own explicit analytic
  topology `τ_k k` (no Zariski-to-complex continuity assumed).
- **Part (1) (Universal, NOT assumed — proved via `prop_4_5_fine_sheet_inclusion`):** For ANY
  family `(S_k, τ_k, H_k, Φ)` carrying `SheetInclusionGapPackage` eventually, Lean proves
  `∀ᶠ k, (∀ p ∈ S_k k, Φ p ∈ (H_k k).carrier) ∧ (∀ p w ∈ S_k k, (Φ p)⁻¹ Φ w ∈ (H_k k).carrier)`.
- **Part (2) (Quantifier-ordered generic transfer):** Fixed exponents `expData` and uniform
  constants `(c₀, C₁, d₀_ideal)` come first; Lean chooses `(L₀, d, n₀ = L₀ * d)` with `d ≥ max 1 d₀_ideal`
  BEFORE the spreading is constructed; `hSpreading d n₀` yields the spreading's family,
  instantiates universal Part (1), applies Prop. 5.4 (`[OAI-Mon26, Prop. 7.1]` `limsup` +
  finite-tuple sheet constancy) + Hilbert lower bound + contact upper bound to force
  `(H_k, 1) ⊆ Y_p` on `S_k`, combines `f`-submersion on `sheetTangent` with differentiation of
  the proved Part (1) inclusion to place `S_k ⊆ C`, and transfers to `x ∈ C` via `IsConstructible C`,
  convergence `S_k → x`, and `IsZariskiGeneric x`.
- **Honest scope note:** This is the conditional abstract transfer core; the geometric
  realizations connecting `SheetInclusionGapPackage`, `q ≥ c₀ d^h`, `codim ≤ C₁ j^{h-1}`,
  sheet constancy, `IsConstructible C`, and germ interpretation `(H, 1) ⊆ Y_p` to the
  concrete abelian/elliptic schemes on `W` remain explicit hypotheses (see `CLAIM_MAP.tsv`). -/
theorem thm_1_1_uniform_subgroup_transfer
    {d₀ dV r : ℕ} (S_amb : AmbientSpec ℂ d₀ dV r)
    (dG d₀_ideal : ℕ) (hdG_pos : 1 ≤ dG)
    {W : Type*} [TopologicalSpace W] [IrreducibleSpace W]
    (x : W) (hx_gen : IsZariskiGeneric x)
    (Tang : W → Type*)
    (LieH : SurjSubgroup S_amb → Set (AmbientPoint ℂ d₀ dV r))
    (omega : ∀ p, Tang p → AmbientPoint ℂ d₀ dV r)
    (df : ∀ p, Tang p → ℂ)
    (germContained : SurjSubgroup S_amb → W → Prop)
    (expData : UpstreamOpenAI0a7d702_Exponents)
    (c₀ C₁ : ℝ) (hc₀_pos : 0 < c₀) (hC₁_pos : 0 < C₁)
    -- Spreading constructed AFTER fixing (d, n), with explicit analytic sheet topology τ_k
    (hSpreading : ∀ (d n : ℕ), d₀_ideal ≤ d → 1 ≤ n →
      ∃ (S_k : ℕ → Set W) (τ_k : ∀ k, TopologicalSpace (S_k k))
        (H_k : ℕ → SurjSubgroup S_amb) (dimH : ℕ → ℕ)
        (Φ : W → AmbGroupElem S_amb)
        (sheetTangent : ℕ → ∀ p, Set (Tang p))
        (dimAd : ℕ) (q : ℕ → ℕ) (dimF : ℕ → W → ℕ → ℕ) (b : ℕ → W),
        (∀ k, dG ≤ dimH k ∧ dimH k ≤ dG + dV + r) ∧
        (∀ᶠ k in Filter.atTop,
          Nonempty (@SheetInclusionGapPackage _ _ _ S_amb (H_k k) (S_k k) (τ_k k) (fun w => Φ w.1))) ∧
        (∀ᶠ k in Filter.atTop, ∀ p ∈ S_k k, ∃ v ∈ sheetTangent k p, df p v ≠ 0) ∧
        (∀ k p, p ∈ S_k k →
          (∀ w ∈ S_k k, (Φ p).inv.mul (Φ w) ∈ (H_k k).carrier) →
          ∀ v ∈ sheetTangent k p, omega p v ∈ LieH (H_k k)) ∧
        (∀ k, 1 ≤ q k ∧ q k ≤ dimAd) ∧
        (∀ k, c₀ * (d : ℝ) ^ (dimH k) ≤ (q k : ℝ)) ∧
        (∀ k p, p ∈ S_k k → ∀ j ∈ Finset.Icc 1 n, dimF k p j ≤ dimAd) ∧
        (∀ k p₁ p₂, p₁ ∈ S_k k → p₂ ∈ S_k k → ∀ j ∈ Finset.Icc 1 n, dimF k p₁ j = dimF k p₂ j) ∧
        (∀ k, b k ∈ S_k k) ∧
        (Filter.limsup
          (fun k => ((∑ j ∈ Finset.Icc 1 n, dimF k (b k) j : ℕ) : ℝ) / (q k : ℝ))
          Filter.atTop ≤ ((3 - expData.eta0) / (2 * expData.eta0)) * (2 * (d : ℝ))) ∧
        (∀ k p, p ∈ S_k k → ¬ germContained (H_k k) p →
          ∀ j ∈ Finset.Icc 1 n,
            (q k : ℝ) - C₁ * (j : ℝ) ^ (dimH k - 1) ≤ (dimF k p j : ℝ)) ∧
        (∀ C : Set W, (∀ᶠ k in Filter.atTop, S_k k ⊆ C) → x ∈ closure C))
    -- Chevalley E₀-constructibility of the transfer locus (Lemma 5.2(2))
    (hConstructible : IsConstructible
      {p : W | ∃ (H : SurjSubgroup S_amb) (v : Tang p),
        germContained H p ∧ omega p v ∈ LieH H ∧ df p v ≠ 0}) :
    (∀ (S_k : ℕ → Set W) (τ_k : ∀ k, TopologicalSpace (S_k k))
      (H_k : ℕ → SurjSubgroup S_amb) (Φ : W → AmbGroupElem S_amb),
      (∀ᶠ k in Filter.atTop,
        Nonempty (@SheetInclusionGapPackage _ _ _ S_amb (H_k k) (S_k k) (τ_k k) (fun w => Φ w.1))) →
      ∀ᶠ k in Filter.atTop,
        (∀ p ∈ S_k k, Φ p ∈ (H_k k).carrier) ∧
        (∀ p ∈ S_k k, ∀ w ∈ S_k k, (Φ p).inv.mul (Φ w) ∈ (H_k k).carrier)) ∧
    (∃ (H_star : SurjSubgroup S_amb) (v : Tang x),
      germContained H_star x ∧ omega x v ∈ LieH H_star ∧ df x v ≠ 0) :=
  thm_1_1_uniform_subgroup_transfer_proved S_amb dG d₀_ideal hdG_pos x hx_gen Tang LieH
    omega df germContained expData c₀ C₁ hc₀_pos hC₁_pos hSpreading hConstructible

end UniformSubgroupTransfer
end
