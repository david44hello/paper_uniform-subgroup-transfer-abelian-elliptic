/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Uniform Subgroup Transfer for Periods of Abelian Varieties and Elliptic Curves.

Section 4 proofs: quotient compatibility of path columns (Lemma 4.1), Setting II
Legendre transvection Lie-bracket span and full closure connectedness / fiberwise
Mumford--Tate inclusion (§4.2), algebraic cocycle recovery and annihilator core
(Lemma 4.2), and the exact universal-vector-extension path identity (Lemma 4.3).
-/
module
public import UniformSubgroupTransfer.Defs.Core
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace UniformSubgroupTransfer

/-! ## Helper lemmas for `AmbientSpec` and `AmbGroupElem` -/

private lemma actV_mul_inv {F : Type*} [Field F] {d₀ dV r : ℕ}
    (S : AmbientSpec F d₀ dV r) {a : Matrix (Fin d₀) (Fin d₀) F} (ha : S.inG a) :
    S.actV a * S.actV a⁻¹ = 1 := by
  rw [← S.actV_mul ha (S.inv_inG ha),
    Matrix.mul_nonsing_inv a (S.isUnit_det_of_inG ha), S.actV_one]

private lemma actV_inv_mul {F : Type*} [Field F] {d₀ dV r : ℕ}
    (S : AmbientSpec F d₀ dV r) {a : Matrix (Fin d₀) (Fin d₀) F} (ha : S.inG a) :
    S.actV a⁻¹ * S.actV a = 1 := by
  rw [← S.actV_mul (S.inv_inG ha) ha,
    Matrix.nonsing_inv_mul a (S.isUnit_det_of_inG ha), S.actV_one]

private lemma actV_inv_eq {F : Type*} [Field F] {d₀ dV r : ℕ}
    (S : AmbientSpec F d₀ dV r) {a : Matrix (Fin d₀) (Fin d₀) F} (ha : S.inG a) :
    (S.actV a)⁻¹ = S.actV a⁻¹ :=
  Matrix.inv_eq_right_inv (actV_mul_inv S ha)

private lemma mu_inv_eq {F : Type*} [Field F] {d₀ dV r : ℕ}
    (S : AmbientSpec F d₀ dV r) {a : Matrix (Fin d₀) (Fin d₀) F} (ha : S.inG a) :
    S.mu a⁻¹ = (S.mu a)⁻¹ := by
  have h : S.mu a * S.mu a⁻¹ = 1 := by
    rw [← S.mu_mul ha (S.inv_inG ha),
      Matrix.mul_nonsing_inv a (S.isUnit_det_of_inG ha), S.mu_one]
  exact eq_inv_of_mul_eq_one_right h

private lemma toIndepBlock_inv_act_onePoint {F : Type*} [Field F] {d₀ dV r : ℕ}
    {S : AmbientSpec F d₀ dV r} (g : AmbGroupElem S) :
    g.toIndepBlock.inv.actAmbient AmbientPoint.onePoint = g.inv.toAmbient := by
  ext
  · simp [IndepBlockElem.actAmbient, IndepBlockElem.inv, AmbGroupElem.toIndepBlock,
      AmbGroupElem.inv, AmbGroupElem.toAmbient, AmbientPoint.onePoint]
  · simp [IndepBlockElem.actAmbient, IndepBlockElem.inv, AmbGroupElem.toIndepBlock,
      AmbGroupElem.inv, AmbGroupElem.toAmbient, AmbientPoint.onePoint, mu_inv_eq S g.ha]
  · simp [IndepBlockElem.actAmbient, IndepBlockElem.inv, AmbGroupElem.toIndepBlock,
      AmbGroupElem.inv, AmbGroupElem.toAmbient, AmbientPoint.onePoint, actV_inv_eq S g.ha]
  · simp [IndepBlockElem.actAmbient, IndepBlockElem.inv, AmbGroupElem.toIndepBlock,
      AmbGroupElem.inv, AmbGroupElem.toAmbient, AmbientPoint.onePoint]

/-! ## Lemma 4.1: Quotient Compatibility of Path Columns -/

theorem lemma_4_1_quotient_compatibility_proved
    {F : Type*} [Field F] {dV dV' : ℕ}
    (P_X : Matrix (Fin dV) (Fin dV) F) (hPX : IsUnit P_X.det)
    (P_X' : Matrix (Fin dV') (Fin dV') F) (hPX' : IsUnit P_X'.det)
    (φ_dR φ_B : Matrix (Fin dV') (Fin dV) F)
    (hintertwine : φ_dR * P_X = P_X' * φ_B)
    (ℓ Z : Fin dV → F) (κ : Fin dV' → F) :
    let ℓ' := φ_dR.mulVec ℓ - κ
    let Z' := φ_dR.mulVec Z - κ
    P_X'⁻¹.mulVec (Z' - ℓ') = φ_B.mulVec (P_X⁻¹.mulVec (Z - ℓ)) := by
  dsimp only
  have hsub : (φ_dR.mulVec Z - κ) - (φ_dR.mulVec ℓ - κ) = φ_dR.mulVec (Z - ℓ) := by
    rw [sub_sub_sub_cancel_right, Matrix.mulVec_sub]
  rw [hsub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hmat : P_X'⁻¹ * φ_dR = φ_B * P_X⁻¹ := by
    calc
      P_X'⁻¹ * φ_dR = P_X'⁻¹ * (φ_dR * (P_X * P_X⁻¹)) := by
        rw [Matrix.mul_nonsing_inv P_X hPX, Matrix.mul_one]
      _ = P_X'⁻¹ * ((φ_dR * P_X) * P_X⁻¹) := by
        rw [Matrix.mul_assoc]
      _ = P_X'⁻¹ * ((P_X' * φ_B) * P_X⁻¹) := by
        rw [hintertwine]
      _ = (P_X'⁻¹ * P_X') * (φ_B * P_X⁻¹) := by
        simp only [Matrix.mul_assoc]
      _ = φ_B * P_X⁻¹ := by
        rw [Matrix.nonsing_inv_mul P_X' hPX', Matrix.one_mul]
  rw [hmat]

/-! ## §4.2: Setting II Legendre `Γ(2)` Transvection Lie-Bracket Span -/

private lemma legendreU0_pow {F : Type*} [Ring F] (ν : ℕ) :
    legendreU0 F ^ ν = ![![1, 2 * (ν : F)], ![0, 1]] := by
  induction ν with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    change (∑ k : Fin 2, (![![(1 : F), 2 * (n : F)], ![0, 1]]) i k * legendreU0 F k j) = _
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [legendreU0, Nat.cast_add, mul_add, add_comm]

private lemma legendreU1_pow {F : Type*} [Ring F] (ν : ℕ) :
    legendreU1 F ^ ν = ![![1, 0], ![-2 * (ν : F), 1]] := by
  induction ν with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    change (∑ k : Fin 2, (![![(1 : F), 0], ![-2 * (n : F), 1]]) i k * legendreU1 F k j) = _
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [legendreU1, Nat.cast_add, mul_add, add_comm]

theorem section_4_2_legendre_gamma2_sl2_span_proved
    {F : Type*} [Field F] [CharZero F] (ν : ℕ) (hν : 1 ≤ ν) :
    legendreU0 F ^ ν = ![![1, 2 * (ν : F)], ![0, 1]] ∧
    legendreU1 F ^ ν = ![![1, 0], ![-2 * (ν : F), 1]] ∧
    (let E := legendreU0 F ^ ν - 1
     let Fm := legendreU1 F ^ ν - 1
     let Hm := E * Fm - Fm * E
     ∀ M : Matrix (Fin 2) (Fin 2) F, Matrix.trace M = 0 →
       ∃ cE cF cH : F, M = cE • E + cF • Fm + cH • Hm) := by
  refine ⟨legendreU0_pow ν, legendreU1_pow ν, ?_⟩
  dsimp only
  have hE : (legendreU0 F ^ ν - 1 : Matrix (Fin 2) (Fin 2) F) =
      !![0, 2 * (ν : F); 0, 0] := by
    ext i j
    change (legendreU0 F ^ ν) i j - (1 : Matrix (Fin 2) (Fin 2) F) i j = _
    rw [legendreU0_pow]
    fin_cases i <;> fin_cases j <;> simp
  have hFm : (legendreU1 F ^ ν - 1 : Matrix (Fin 2) (Fin 2) F) =
      !![0, 0; -2 * (ν : F), 0] := by
    ext i j
    change (legendreU1 F ^ ν) i j - (1 : Matrix (Fin 2) (Fin 2) F) i j = _
    rw [legendreU1_pow]
    fin_cases i <;> fin_cases j <;> simp
  have hHm :
      ((legendreU0 F ^ ν - 1) * (legendreU1 F ^ ν - 1) -
          (legendreU1 F ^ ν - 1) * (legendreU0 F ^ ν - 1) : Matrix (Fin 2) (Fin 2) F) =
        !![-4 * (ν : F) ^ 2, 0; 0, 4 * (ν : F) ^ 2] := by
    rw [hE, hFm]
    ext i j
    change (∑ k : Fin 2, (!![(0 : F), 2 * (ν : F); 0, 0]) i k *
              (!![(0 : F), 0; -2 * (ν : F), 0]) k j) -
           (∑ k : Fin 2, (!![(0 : F), 0; -2 * (ν : F), 0]) i k *
              (!![(0 : F), 2 * (ν : F); 0, 0]) k j) = _
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  intro M htr
  have hν_ne : (ν : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (2 : F) ≠ 0 := by norm_num
  have h4 : (4 : F) ≠ 0 := by norm_num
  have htr' : M 0 0 + M 1 1 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
  have h11 : M 1 1 = -M 0 0 := eq_neg_of_add_eq_zero_right htr'
  refine ⟨M 0 1 / (2 * (ν : F)), M 1 0 / (-2 * (ν : F)), M 0 0 / (-4 * (ν : F) ^ 2), ?_⟩
  rw [hHm, hE, hFm]
  ext i j
  fin_cases i <;> fin_cases j
  · simp; field_simp [hν_ne, h2, h4]
  · simp; field_simp [hν_ne, h2, h4]
  · simp; field_simp [hν_ne, h2, h4]
  · simp [h11]; field_simp [hν_ne, h2, h4]

/-! ## §4.2: Full Closure Connectedness & Fiberwise `MT(M_s) ⊆ H_k` -/

theorem section_4_2_connected_closure_and_fiber_mt_proved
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
    H₀.carrier = H.carrier ∧ MT_s ⊆ H.carrier := by
  constructor
  · apply Set.Subset.antisymm hsub
    intro g hg
    obtain ⟨bAb₀, bTor₀, hg₀⟩ := H₀.surjG g.a g.ha
    let g₀ : AmbGroupElem S := ⟨g.a, g.ha, bAb₀, bTor₀⟩
    have hg₀H : g₀ ∈ H.carrier := hsub hg₀
    have hkH : g₀.inv.mul g ∈ H.carrier := H.mul_mem (H.inv_mem hg₀H) hg
    have hka : (g₀.inv.mul g).a = 1 :=
      Matrix.nonsing_inv_mul g.a (S.isUnit_det_of_inG g.ha)
    have hk_eq : g₀.inv.mul g =
        ⟨1, S.one_inG, (g₀.inv.mul g).bAb, (g₀.inv.mul g).bTor⟩ := by
      ext <;> simp [hka]
    have hkH₀ : g₀.inv.mul g ∈ H₀.carrier := by
      rw [hk_eq] at hkH ⊢
      exact hker _ _ hkH
    have hprodH₀ : g₀.mul (g₀.inv.mul g) ∈ H₀.carrier := H₀.mul_mem hg₀ hkH₀
    have hprod_eq : g₀.mul (g₀.inv.mul g) = g := by
      apply AmbGroupElem.ext
      · change g.a * (g.a⁻¹ * g.a) = g.a
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv g.a (S.isUnit_det_of_inG g.ha),
          Matrix.one_mul]
      · change bAb₀ + (S.actV g.a).mulVec
            (-((S.actV g.a⁻¹).mulVec bAb₀) + (S.actV g.a⁻¹).mulVec g.bAb) = g.bAb
        rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          actV_mul_inv S g.ha, Matrix.one_mulVec, Matrix.one_mulVec]
        abel
      · change bTor₀ + S.mu g.a • (-((S.mu g.a)⁻¹ • bTor₀) + S.mu g.a⁻¹ • g.bTor) = g.bTor
        rw [smul_add, smul_neg, smul_smul, smul_smul, mu_inv_eq S g.ha,
          mul_inv_cancel₀ (S.mu_ne_zero g.ha), one_smul, one_smul]
        abel
    rwa [hprod_eq] at hprodH₀
  · rw [hOAI_MT26_Cor61]
    exact hconn_sub.trans hfactor

/-! ## Lemma 4.2: Algebraic Cocycle Recovery & Annihilator Core -/

theorem lemma_4_2_integral_tests_cocycle_recovery_proved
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
        p ∈ vanishingSpace d (AmbGroupElem.toAmbient '' Hset)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hact : S.actV ((2 : F) • (1 : Matrix (Fin d₀) (Fin d₀) F)) - 1 = 1 := by
      rw [map_smul, S.actV_one, two_smul, add_sub_cancel_right]
    simp only [hact, Matrix.one_mulVec, zero_sub, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib, neg_neg]
  · have h3 : (3 : F) ≠ 0 := by norm_num
    have h41 : (4 : F) - 1 = 3 := by norm_num
    simp only [h41, zero_sub, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_neg,
      Finset.sum_neg_distrib, neg_neg]
    have hsum : (∑ j : Fin r, l j * (3 * rTor j)) = 3 * ∑ j : Fin r, l j * rTor j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsum, mul_div_cancel_left₀ _ h3]
  · intro d Γ Hset hEq p
    have hLHS :
        (∀ g ∈ Γ, evalAmbient (g.toIndepBlock.inv.actAmbient AmbientPoint.onePoint) p.1 = 0) ↔
        (∀ g ∈ Γ, evalAmbient g.inv.toAmbient p.1 = 0) := by
      constructor <;> intro h g hg
      · rw [← toIndepBlock_inv_act_onePoint g]; exact h g hg
      · rw [toIndepBlock_inv_act_onePoint g]; exact h g hg
    have hRHS :
        (∀ g ∈ Hset, evalAmbient g.toAmbient p.1 = 0) ↔
        p ∈ vanishingSpace d (AmbGroupElem.toAmbient '' Hset) := by
      change (∀ g ∈ Hset, evalAmbient g.toAmbient p.1 = 0) ↔
        ∀ u ∈ AmbGroupElem.toAmbient '' Hset, evalAmbient u p.1 = 0
      constructor
      · rintro h u ⟨g, hg, rfl⟩
        exact h g hg
      · intro h g hg
        exact h g.toAmbient ⟨g, hg, rfl⟩
    exact hLHS.trans ((hEq p).trans hRHS)

/-! ## Lemma 4.3: Exact Universal-Vector-Extension Path Identity -/

theorem lemma_4_3_uve_path_identity_proved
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
    (∑ j, l j * logy j) = θ * (∑ j, l j * rTor j) := by
  dsimp only
  have h1 : dπ (L_dR ℓ - P_X (L_B r_ab)) = 0 := by
    have hL : L_dR (ℓ - P_X r_ab + P_X u) = L_dR ℓ - P_X (L_B r_ab) := by
      rw [map_add, map_sub, h_intertwine, h_intertwine, h_Lu, map_zero, add_zero]
    rw [← hL, h_dpi_L, h_hodge_orth, map_zero]
  have h3 : expNat (L_dR ℓ - P_X (L_B r_ab)) = L_nat sP := by
    rw [map_sub, h_exp_L, h_exp_l, h_exp_nL, sub_zero]
  have h2 : L_X P = 0 := by
    rw [← h_pi_sP, ← h_pi_L, ← h3]
    exact h_ker_pi _ h1
  have h4 : (∑ j, l j * logy j) = θ * (∑ j, l j * rTor j) := by
    have hexp :
        (∑ j, l j * (logy j - θ * rTor j)) =
          (∑ j, l j * logy j) - θ * (∑ j, l j * rTor j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hexp] at h_tor_orth
    exact sub_eq_zero.mp h_tor_orth
  exact ⟨h1, h2, h3, h4⟩

end UniformSubgroupTransfer
end
