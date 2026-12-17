/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Uniform Subgroup Transfer for Periods of Abelian Varieties and Elliptic Curves.

Section 5.2 proofs: uniform order-of-contact combinatorial and quotient dimension
bound (Lemma 5.2(1)), and tangent Lie-algebra criterion via shear differentiation
together with constructible-to-generic-point transfer (Lemma 5.2(2)).
-/
module
public import UniformSubgroupTransfer.Defs.Core
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Irreducible

@[expose] public section

namespace UniformSubgroupTransfer

/-! ## Lemma 5.2(1): Uniform Order-of-Contact Combinatorial & Quotient Bound -/

private lemma choose_telescope_bound (a h : ℕ) (hh : 1 ≤ h) :
    ∀ k : ℕ,
      Nat.choose (a + k + h - 1) h ≤
        Nat.choose (a + h - 1) h + k * Nat.choose (a + k + h - 2) (h - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : a + (k + 1) + (m + 1) - 1 = (a + k + m) + 1 := by omega
    have h2 : a + (k + 1) + (m + 1) - 2 = a + k + m := by omega
    have h3 : a + k + (m + 1) - 1 = a + k + m := by omega
    have h4 : a + k + (m + 1) - 2 = a + k + m - 1 := by omega
    have hpascal :
        Nat.choose (a + (k + 1) + (m + 1) - 1) (m + 1) =
          Nat.choose (a + k + m) m + Nat.choose (a + k + m) (m + 1) := by
      rw [h1, Nat.choose_succ_succ]
    have hmono : Nat.choose (a + k + (m + 1) - 2) m ≤ Nat.choose (a + k + m) m :=
      Nat.choose_le_choose m (by omega)
    rw [hpascal, h2, Nat.add_sub_cancel]
    rw [h3, Nat.add_sub_cancel] at ih
    calc
      Nat.choose (a + k + m) m + Nat.choose (a + k + m) (m + 1)
          ≤ Nat.choose (a + k + m) m +
              (Nat.choose (a + (m + 1) - 1) (m + 1) + k * Nat.choose (a + k + (m + 1) - 2) m) :=
            Nat.add_le_add_left ih _
      _ ≤ Nat.choose (a + k + m) m +
            (Nat.choose (a + (m + 1) - 1) (m + 1) + k * Nat.choose (a + k + m) m) :=
            Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left k hmono) _) _
      _ = Nat.choose (a + (m + 1) - 1) (m + 1) + (k + 1) * Nat.choose (a + k + m) m := by ring

private lemma nat_choose_le_pow (n k : ℕ) : Nat.choose n k ≤ n ^ k := by
  have hfac_pos : 0 < Nat.factorial k := Nat.factorial_pos k
  have hmul : Nat.factorial k * Nat.choose n k ≤ Nat.factorial k * n ^ k := by
    calc
      Nat.factorial k * Nat.choose n k = n.descFactorial k :=
        (Nat.descFactorial_eq_factorial_mul_choose n k).symm
      _ ≤ n ^ k := Nat.descFactorial_le_pow n k
      _ = 1 * n ^ k := (one_mul _).symm
      _ ≤ Nat.factorial k * n ^ k := Nat.mul_le_mul_right _ hfac_pos
  exact Nat.le_of_mul_le_mul_left hmul hfac_pos

theorem lemma_5_2_part1_uniform_contact_bound_proved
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
          (Module.finrank ℂ (Q ⧸ J) : ℝ) ≤ C₁ * (j : ℝ) ^ (h - 1)) := by
  have hhMax_pos : 1 ≤ hMax := le_trans hhMin hh
  let C₁ : ℝ := (C : ℝ) * (hMax : ℝ) ^ hMax
  have hC₁_pos : 0 < C₁ := by
    have hCr : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
    have hMr : (0 : ℝ) < (hMax : ℝ) := by exact_mod_cast (by omega : 0 < hMax)
    positivity
  have hcomb :
      ∀ (h u j : ℕ), hMin ≤ h → h ≤ hMax → 1 ≤ u → u ≤ C → 1 ≤ j →
        ((Nat.choose (j + h - 1) h - Nat.choose (j - u + h - 1) h : ℕ) : ℝ) ≤
          (C : ℝ) * (Nat.choose (j + h - 2) (h - 1) : ℝ) ∧
        (C : ℝ) * (Nat.choose (j + h - 2) (h - 1) : ℝ) ≤ C₁ * (j : ℝ) ^ (h - 1) := by
    intro h u j hh1 hh2 hu1 hu2 hj1
    have hh_pos : 1 ≤ h := le_trans hhMin hh1
    constructor
    · have hnat :
          Nat.choose (j + h - 1) h - Nat.choose (j - u + h - 1) h ≤
            C * Nat.choose (j + h - 2) (h - 1) := by
        have hstep := choose_telescope_bound (j - u) h hh_pos (j - (j - u))
        have hsum : (j - u) + (j - (j - u)) = j := by omega
        rw [hsum] at hstep
        have hkC : j - (j - u) ≤ C := by omega
        have hle1 : Nat.choose (j + h - 1) h - Nat.choose (j - u + h - 1) h ≤
            (j - (j - u)) * Nat.choose (j + h - 2) (h - 1) := by
          omega
        exact le_trans hle1 (Nat.mul_le_mul_right _ hkC)
      exact_mod_cast hnat
    · have hnat :
          C * Nat.choose (j + h - 2) (h - 1) ≤ C * hMax ^ hMax * j ^ (h - 1) := by
        have hlin : j + h - 2 ≤ hMax * j := by
          have hj_split : hMax * j = hMax * (j - 1) + hMax := by
            have : j = (j - 1) + 1 := by omega
            conv_lhs => rw [this, Nat.mul_add, Nat.mul_one]
          have hmul_ge : j - 1 ≤ hMax * (j - 1) := Nat.le_mul_of_pos_left (j - 1) hhMax_pos
          omega
        have hch : Nat.choose (j + h - 2) (h - 1) ≤ hMax ^ hMax * j ^ (h - 1) := by
          calc
            Nat.choose (j + h - 2) (h - 1)
                ≤ (j + h - 2) ^ (h - 1) := nat_choose_le_pow _ _
            _ ≤ (hMax * j) ^ (h - 1) := Nat.pow_le_pow_left hlin _
            _ = hMax ^ (h - 1) * j ^ (h - 1) := Nat.mul_pow _ _ _
            _ ≤ hMax ^ hMax * j ^ (h - 1) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hhMax_pos (by omega))
        calc
          C * Nat.choose (j + h - 2) (h - 1)
              ≤ C * (hMax ^ hMax * j ^ (h - 1)) := Nat.mul_le_mul_left C hch
          _ = C * hMax ^ hMax * j ^ (h - 1) := by ring
      have hreal : ((C * Nat.choose (j + h - 2) (h - 1) : ℕ) : ℝ) ≤
          ((C * hMax ^ hMax * j ^ (h - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hreal
      simpa [C₁] using hreal
  refine ⟨C₁, hC₁_pos, hcomb, ?_⟩
  intro h u j hh1 hh2 hu1 hu2 hj1 Q K _ _ _ _ _ _ J M hQ hK hMinj hrange
  have hsplit := Submodule.finrank_quotient_add_finrank J
  have hrange_le : Module.finrank ℂ (LinearMap.range M) ≤ Module.finrank ℂ J :=
    Submodule.finrank_mono hrange
  have hrange_eq : Module.finrank ℂ (LinearMap.range M) = Module.finrank ℂ K :=
    LinearMap.finrank_range_of_inj hMinj
  have hq_nat :
      Module.finrank ℂ (Q ⧸ J) ≤
        Nat.choose (j + h - 1) h - Nat.choose (j - u + h - 1) h := by
    omega
  have hq_real :
      (Module.finrank ℂ (Q ⧸ J) : ℝ) ≤
        ((Nat.choose (j + h - 1) h - Nat.choose (j - u + h - 1) h : ℕ) : ℝ) :=
    Nat.cast_le.mpr hq_nat
  obtain ⟨hb1, hb2⟩ := hcomb h u j hh1 hh2 hu1 hu2 hj1
  exact le_trans hq_real (le_trans hb1 hb2)

/-! ## Lemma 5.2(2): Tangent Lie Criterion via Shear Differentiation & Constructibility -/

theorem lemma_5_2_part2_tangent_lie_and_constructibility_proved :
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
      (∃ U : Set W, IsOpen U ∧ U.Nonempty ∧ U ⊆ C) ∧ x ∈ C) := by
  constructor
  · intro F _ d₀ dV r S Uab Utor rAb rTor aDot dMu bAbDot bTorDot ε
    dsimp only
    have hpsi :
        psiShear S rAb rTor ⟨1 + ε • aDot, 1 + ε * dMu, ε • bAbDot, ε • bTorDot⟩ =
          ⟨1 + ε • aDot, 1 + ε * dMu,
           ε • (bAbDot - (S.actV aDot).mulVec rAb),
           ε • (bTorDot - dMu • rTor)⟩ := by
      unfold psiShear
      congr 1
      · rw [map_add, S.actV_one, map_smul, add_sub_cancel_left, Matrix.smul_mulVec, smul_sub]
      · rw [add_sub_cancel_left, mul_smul, smul_sub]
    refine ⟨hpsi, fun hε => ?_⟩
    rw [hpsi]
    dsimp only
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · have := Uab.smul_mem ε⁻¹ h1; rwa [inv_smul_smul₀ hε] at this
      · have := Utor.smul_mem ε⁻¹ h2; rwa [inv_smul_smul₀ hε] at this
    · rintro ⟨h1, h2⟩
      exact ⟨Uab.smul_mem ε h1, Utor.smul_mem ε h2⟩
  · intro W _ _ C x hC hx_gen hx_cl
    rcases hC with ⟨n, U, Z, hUZ, rfl⟩
    rw [closure_iUnion_of_finite] at hx_cl
    rcases Set.mem_iUnion.mp hx_cl with ⟨i, hxi⟩
    have hcl_univ : closure (U i ∩ Z i) = Set.univ :=
      hx_gen (closure (U i ∩ Z i)) isClosed_closure hxi
    have hZ_univ : Z i = Set.univ := by
      apply Set.eq_univ_of_subset _ rfl
      rw [← hcl_univ]
      exact closure_minimal Set.inter_subset_right (hUZ i).2
    have hU_sub : U i ⊆ ⋃ j, U j ∩ Z j := by
      intro y hy
      exact Set.mem_iUnion.mpr ⟨i, hy, hZ_univ.symm ▸ Set.mem_univ y⟩
    have hU_nonempty : (U i).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have hempty : closure (U i ∩ Z i) = ∅ := by simp [hne]
      rw [hempty] at hxi
      exact hxi
    have hx_U : x ∈ U i := by
      by_contra hnot
      have hcompl_univ : (U i)ᶜ = Set.univ :=
        hx_gen (U i)ᶜ (hUZ i).1.isClosed_compl hnot
      rcases hU_nonempty with ⟨y, hy⟩
      have : y ∈ (U i)ᶜ := hcompl_univ.symm ▸ Set.mem_univ y
      exact this hy
    exact ⟨⟨U i, (hUZ i).1, hU_nonempty, hU_sub⟩, hU_sub hx_U⟩

end UniformSubgroupTransfer
end
