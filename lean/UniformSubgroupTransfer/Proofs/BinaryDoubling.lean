/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Uniform Subgroup Transfer for Periods of Abelian Varieties and Elliptic Curves.

Section 4.3 proofs: uniform algebraic complexity via signed binary doubling
(Lemma 4.4) and gap-driven fine-sheet inclusion Φ(S_k) ⊂ H_{k,ℂ} without any
denominator lower bound (Proposition 4.5).
-/
module
public import UniformSubgroupTransfer.Defs.Core
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace UniformSubgroupTransfer

/-! ## Lemma 4.4: Uniform Algebraic Complexity via Signed Binary Doubling -/

theorem lemma_4_4_signed_binary_doubling_complexity_proved :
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
          s t ≤ (2 + (N : ℝ)) ^ C) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: signed binary step count bound
    intro N hN
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpow_nat : 2 ^ Nat.log 2 (N + 1) ≤ N + 1 := Nat.pow_log_le_self 2 (by omega)
    have hpow_real : ((2 : ℝ) ^ Nat.log 2 (N + 1)) ≤ 2 + (N : ℝ) := by
      have h1 : ((2 ^ Nat.log 2 (N + 1) : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hpow_nat
      push_cast at h1
      linarith
    have hlog_le : (Nat.log 2 (N + 1) : ℝ) * Real.log 2 ≤ Real.log (2 + (N : ℝ)) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 (N + 1) := by positivity
      have hl := Real.log_le_log hpos hpow_real
      rwa [Real.log_pow] at hl
    have hdiv : (Nat.log 2 (N + 1) : ℝ) ≤ Real.log (2 + (N : ℝ)) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr hlog_le
    have hdiv_nonneg : 0 ≤ Real.log (2 + (N : ℝ)) / Real.log 2 := by
      apply div_nonneg
      · exact Real.log_nonneg (by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN])
      · exact le_of_lt hlog2_pos
    unfold signedBinarySteps
    push_cast
    rw [mul_div_assoc]
    linarith
  · -- Part 2a: 1 ≤ polySize d n
    intro d n
    unfold polySize
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hlog : 0 ≤ Real.log (max 1 n) := Real.log_nonneg (le_max_left 1 n)
    linarith
  · -- Part 2b: product subadditivity
    intro d₁ d₂ n₁ n₂ hn₁ hn₂
    unfold polySize
    have h1 : 0 < max (1 : ℝ) n₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 n₁)
    have h2 : 0 < max (1 : ℝ) n₂ := lt_of_lt_of_le zero_lt_one (le_max_left 1 n₂)
    have hmax_le : max 1 (n₁ * n₂) ≤ max 1 n₁ * max 1 n₂ := by
      apply max_le
      · have a1 : (1 : ℝ) ≤ max 1 n₁ := le_max_left 1 n₁
        have a2 : (1 : ℝ) ≤ max 1 n₂ := le_max_left 1 n₂
        nlinarith
      · exact mul_le_mul (le_max_right 1 n₁) (le_max_right 1 n₂) hn₂ (le_of_lt h1)
    have hlog_le : Real.log (max 1 (n₁ * n₂)) ≤ Real.log (max 1 n₁) + Real.log (max 1 n₂) := by
      rw [← Real.log_mul (ne_of_gt h1) (ne_of_gt h2)]
      exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) hmax_le
    push_cast
    linarith
  · -- Part 2c: sum size bound
    intro d₁ d₂ n₁ n₂ _ _
    unfold polySize
    have h1 : 0 < max (1 : ℝ) n₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 n₁)
    have h2 : 0 < max (1 : ℝ) n₂ := lt_of_lt_of_le zero_lt_one (le_max_left 1 n₂)
    have hm_pos : 0 < max (max (1 : ℝ) n₁) (max 1 n₂) := lt_of_lt_of_le h1 (le_max_left _ _)
    have hmax_le : max 1 (n₁ + n₂) ≤ 2 * max (max 1 n₁) (max 1 n₂) := by
      apply max_le
      · have hge1 : (1 : ℝ) ≤ max (max 1 n₁) (max 1 n₂) :=
          le_trans (le_max_left 1 n₁) (le_max_left _ _)
        linarith
      · have ha : n₁ ≤ max (max 1 n₁) (max 1 n₂) :=
          le_trans (le_max_right 1 n₁) (le_max_left _ _)
        have hb : n₂ ≤ max (max 1 n₁) (max 1 n₂) :=
          le_trans (le_max_right 1 n₂) (le_max_right _ _)
        linarith
    have hlog_max :
        Real.log (max (max (1 : ℝ) n₁) (max 1 n₂)) =
          max (Real.log (max 1 n₁)) (Real.log (max 1 n₂)) := by
      rcases le_total (max (1 : ℝ) n₁) (max 1 n₂) with hle | hle
      · rw [max_eq_right hle, max_eq_right (Real.log_le_log h1 hle)]
      · rw [max_eq_left hle, max_eq_left (Real.log_le_log h2 hle)]
    have hlog_le :
        Real.log (max 1 (n₁ + n₂)) ≤
          max (Real.log (max 1 n₁)) (Real.log (max 1 n₂)) + Real.log 2 := by
      have hl := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) hmax_le
      rw [Real.log_mul (by norm_num) (ne_of_gt hm_pos), hlog_max] at hl
      linarith
    linarith
  · -- Part 3: exponential-to-polynomial composition bound
    intro B C₀ S₀ hB hC₀ hS₀
    have hB_pos : 0 < B := by linarith
    have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith)
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlogS₀_nonneg : 0 ≤ Real.log S₀ := Real.log_nonneg hS₀
    refine ⟨C₀ * Real.log B + Real.log S₀ / Real.log 3 + 1, ?_, ?_⟩
    · have h1 : 0 ≤ C₀ * Real.log B := mul_nonneg hC₀ (le_of_lt hlogB_pos)
      have h2 : 0 ≤ Real.log S₀ / Real.log 3 := div_nonneg hlogS₀_nonneg (le_of_lt hlog3_pos)
      linarith
    · intro N t s hN ht _ hs0 hstep
      have hst : s t ≤ B ^ t * S₀ := by
        clear ht
        induction t with
        | zero => simpa using hs0
        | succ k ih =>
          calc
            s (k + 1) ≤ B * s k := hstep k
            _ ≤ B * (B ^ k * S₀) := mul_le_mul_of_nonneg_left ih (le_of_lt hB_pos)
            _ = B ^ (k + 1) * S₀ := by rw [pow_succ']; ring
      have hN3 : (3 : ℝ) ≤ 2 + (N : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      have h2N_pos : 0 < 2 + (N : ℝ) := by linarith
      have hlog3_le : Real.log 3 ≤ Real.log (2 + (N : ℝ)) :=
        Real.log_le_log (by norm_num) hN3
      have hlog2N_pos : 0 < Real.log (2 + (N : ℝ)) := lt_of_lt_of_le hlog3_pos hlog3_le
      have hexp_eq : B ^ t * S₀ = Real.exp ((t : ℝ) * Real.log B + Real.log S₀) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hB_pos, Real.exp_log (by linarith)]
      have hrpow_eq :
          (2 + (N : ℝ)) ^ (C₀ * Real.log B + Real.log S₀ / Real.log 3 + 1) =
            Real.exp ((C₀ * Real.log B + Real.log S₀ / Real.log 3 + 1) * Real.log (2 + (N : ℝ))) := by
        rw [Real.rpow_def_of_pos h2N_pos, mul_comm]
      have hexp_bound :
          (t : ℝ) * Real.log B + Real.log S₀ ≤
            (C₀ * Real.log B + Real.log S₀ / Real.log 3 + 1) * Real.log (2 + (N : ℝ)) := by
        have h1 : (t : ℝ) * Real.log B ≤ (C₀ * Real.log B) * Real.log (2 + (N : ℝ)) := by
          have := mul_le_mul_of_nonneg_right ht (le_of_lt hlogB_pos)
          linarith
        have h2 : Real.log S₀ ≤ (Real.log S₀ / Real.log 3) * Real.log (2 + (N : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hlog3_le (div_nonneg hlogS₀_nonneg (le_of_lt hlog3_pos))
          rwa [div_mul_cancel₀ _ (ne_of_gt hlog3_pos)] at this
        linarith
      calc
        s t ≤ B ^ t * S₀ := hst
        _ = Real.exp ((t : ℝ) * Real.log B + Real.log S₀) := hexp_eq
        _ ≤ Real.exp ((C₀ * Real.log B + Real.log S₀ / Real.log 3 + 1) * Real.log (2 + (N : ℝ))) :=
          Real.exp_le_exp.mpr hexp_bound
        _ = (2 + (N : ℝ)) ^ (C₀ * Real.log B + Real.log S₀ / Real.log 3 + 1) := hrpow_eq.symm

/-! ## Proposition 4.5: Gap-Driven Fine-Sheet Inclusion `Φ(S_k) ⊂ H_{k,ℂ}` -/

private lemma sheetGapData_eq_zero {S : Type*} [TopologicalSpace S]
    (expr : S → ℂ) (g : SheetGapData expr) : ∀ w : S, expr w = 0 := by
  have hU_zero : Set.EqOn expr (fun _ => (0 : ℂ)) g.U := by
    intro x hx
    obtain ⟨hnum_eq, hD_ne⟩ := g.hU_eq x hx
    have hnorm_lt : ‖g.num x‖ < Real.exp (-g.k_pow) := by
      rw [hnum_eq, norm_mul]
      calc
        ‖g.D x‖ * ‖expr x‖ ≤ g.M_D * g.ε_dec :=
          mul_le_mul (g.hD_upper x) (g.hexpr_decay x) (norm_nonneg _) g.hMD
        _ < Real.exp (-g.k_pow) := g.hbeat
    have hnum_zero : g.num x = 0 := by
      rcases g.hOAI_Mon26_Lem41 x with h0 | hge
      · exact h0
      · exfalso; linarith
    rw [hnum_eq] at hnum_zero
    exact (mul_eq_zero.mp hnum_zero).resolve_left hD_ne
  have heq : expr = fun _ => (0 : ℂ) :=
    Continuous.ext_on g.hU_dense g.hexpr_cont continuous_const hU_zero
  intro w
  exact congrFun heq w

private lemma abelian_sheet_id {dV : ℕ}
    (L_dR P_X T_X : Matrix (Fin dV) (Fin dV) ℂ) (Z ℓ n_L : Fin dV → ℂ) :
    L_dR.mulVec Z - T_X.mulVec n_L - (L_dR.mulVec ℓ - P_X.mulVec n_L) =
      L_dR.mulVec (Z - ℓ) + (P_X - T_X).mulVec n_L := by
  rw [Matrix.mulVec_sub, Matrix.sub_mulVec]
  abel

private lemma toric_sheet_id {r : ℕ}
    (l z logy r_tor : Fin r → ℂ) (θ t : ℂ)
    (h_tor_id : (∑ j, l j * logy j) = θ * (∑ j, l j * r_tor j)) :
    (∑ j, l j * z j) - t * (∑ j, l j * r_tor j) =
      (∑ j, l j * (z j - logy j)) + (θ - t) * (∑ j, l j * r_tor j) := by
  have hexp :
      (∑ j, l j * (z j - logy j)) = (∑ j, l j * z j) - (∑ j, l j * logy j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hexp, h_tor_id]
  ring

theorem prop_4_5_fine_sheet_inclusion_proved :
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
      (∀ w, Φ w ∈ H.carrier) ∧ (∀ p w, (Φ p).inv.mul (Φ w) ∈ H.carrier)) := by
  refine ⟨@abelian_sheet_id, @toric_sheet_id, @sheetGapData_eq_zero, ?_⟩
  intro d₀ dV r S_amb H Sheet _ Φ pkg
  have hmem : ∀ w : Sheet, Φ w ∈ H.carrier := by
    intro w
    rw [pkg.hH_cocycle (Φ w)]
    constructor
    · -- Abelian cocycle membership
      apply pkg.hkerA
      intro i
      have hvan_vec :
          (pkg.L_dR i).mulVec (pkg.Z w - pkg.ℓ w) +
            (pkg.P_X w - pkg.T_X w).mulVec ((pkg.L_B i).mulVec pkg.rAb) = 0 := by
        rw [← abelian_sheet_id]
        ext c
        exact sheetGapData_eq_zero _ (pkg.gapAb i c) w
      have hPX_inv_L : (pkg.P_X w)⁻¹ * pkg.L_dR i = pkg.L_B i * (pkg.P_X w)⁻¹ := by
        calc
          (pkg.P_X w)⁻¹ * pkg.L_dR i
              = (pkg.P_X w)⁻¹ * (pkg.L_dR i * (pkg.P_X w * (pkg.P_X w)⁻¹)) := by
                rw [Matrix.mul_nonsing_inv (pkg.P_X w) (pkg.hPX_unit w), Matrix.mul_one]
          _ = (pkg.P_X w)⁻¹ * ((pkg.L_dR i * pkg.P_X w) * (pkg.P_X w)⁻¹) := by
                rw [Matrix.mul_assoc]
          _ = (pkg.P_X w)⁻¹ * ((pkg.P_X w * pkg.L_B i) * (pkg.P_X w)⁻¹) := by
                rw [pkg.h_inter w i]
          _ = ((pkg.P_X w)⁻¹ * pkg.P_X w) * (pkg.L_B i * (pkg.P_X w)⁻¹) := by
                simp only [Matrix.mul_assoc]
          _ = pkg.L_B i * (pkg.P_X w)⁻¹ := by
                rw [Matrix.nonsing_inv_mul (pkg.P_X w) (pkg.hPX_unit w), Matrix.one_mul]
      have hPX_inv_PT : (pkg.P_X w)⁻¹ * (pkg.P_X w - pkg.T_X w) = 1 - S_amb.actV (Φ w).a := by
        rw [pkg.hTX w, Matrix.mul_sub,
          Matrix.nonsing_inv_mul (pkg.P_X w) (pkg.hPX_unit w),
          ← Matrix.mul_assoc, Matrix.nonsing_inv_mul (pkg.P_X w) (pkg.hPX_unit w),
          Matrix.one_mul]
      have hcomm_sub :
          (1 - S_amb.actV (Φ w).a) * pkg.L_B i =
            -(pkg.L_B i * (S_amb.actV (Φ w).a - 1)) := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, pkg.h_comm w i]
        abel
      have hmul0 := congrArg (pkg.P_X w)⁻¹.mulVec hvan_vec
      rw [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hPX_inv_L, hPX_inv_PT] at hmul0
      have hrew :
          (pkg.L_B i * (pkg.P_X w)⁻¹).mulVec (pkg.Z w - pkg.ℓ w) +
              (1 - S_amb.actV (Φ w).a).mulVec ((pkg.L_B i).mulVec pkg.rAb) =
            (pkg.L_B i).mulVec ((Φ w).bAb - (S_amb.actV (Φ w).a - 1).mulVec pkg.rAb) := by
        calc
          (pkg.L_B i * (pkg.P_X w)⁻¹).mulVec (pkg.Z w - pkg.ℓ w) +
              (1 - S_amb.actV (Φ w).a).mulVec ((pkg.L_B i).mulVec pkg.rAb)
              = (pkg.L_B i).mulVec ((pkg.P_X w)⁻¹.mulVec (pkg.Z w - pkg.ℓ w)) +
                  ((1 - S_amb.actV (Φ w).a) * pkg.L_B i).mulVec pkg.rAb := by
                congr 1
                · exact (Matrix.mulVec_mulVec _ _ _).symm
                · exact Matrix.mulVec_mulVec _ _ _
          _ = (pkg.L_B i).mulVec (Φ w).bAb +
                  (-(pkg.L_B i * (S_amb.actV (Φ w).a - 1))).mulVec pkg.rAb := by
                rw [← pkg.h_bAb w, hcomm_sub]
          _ = (pkg.L_B i).mulVec (Φ w).bAb -
                  (pkg.L_B i).mulVec ((S_amb.actV (Φ w).a - 1).mulVec pkg.rAb) := by
                rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← sub_eq_add_neg]
          _ = (pkg.L_B i).mulVec ((Φ w).bAb - (S_amb.actV (Φ w).a - 1).mulVec pkg.rAb) := by
                rw [← Matrix.mulVec_sub]
      rw [hrew] at hmul0
      exact hmul0
    · -- Toric cocycle membership
      apply pkg.hkerT
      intro j
      have hvan_tor :
          (∑ k, pkg.l_tor j k * (pkg.z w k - pkg.logy w k)) +
            (pkg.θ - pkg.t w) * (∑ k, pkg.l_tor j k * pkg.rTor k) = 0 := by
        rw [← toric_sheet_id _ _ _ _ _ _ (pkg.h_tor_id w j)]
        exact sheetGapData_eq_zero _ (pkg.gapTor j) w
      have hmul0 := congrArg (pkg.θ⁻¹ * ·) hvan_tor
      simp only [mul_zero] at hmul0
      have hrew :
          pkg.θ⁻¹ * ((∑ k, pkg.l_tor j k * (pkg.z w k - pkg.logy w k)) +
              (pkg.θ - pkg.t w) * (∑ k, pkg.l_tor j k * pkg.rTor k)) =
            ∑ k, pkg.l_tor j k *
              ((Φ w).bTor - (S_amb.mu (Φ w).a - 1) • pkg.rTor) k := by
        rw [mul_add, Finset.mul_sum, ← mul_assoc, mul_sub, inv_mul_cancel₀ pkg.hθ,
          ← pkg.h_mu w, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pkg.h_bTor w]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hrew] at hmul0
      exact hmul0
  exact ⟨hmem, fun p w => H.mul_mem (H.inv_mem (hmem p)) (hmem w)⟩

end UniformSubgroupTransfer
end
