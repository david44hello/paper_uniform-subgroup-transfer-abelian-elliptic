/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Uniform Subgroup Transfer for Periods of Abelian Varieties and Elliptic Curves.

Section 5.3 & Theorem 1.1 proofs: transverse jet filtration chain & rho(Phi(p))
intertwining (Lemma 5.3), Step 3 exponent budget & finite-tuple constancy promotion
(Proposition 5.4), unconditional mean jet-order contradiction, and the conditional
abstract moving-sheet subgroup-transfer core (Theorem 1.1).
-/
module
public import UniformSubgroupTransfer.Defs.Core
public import UniformSubgroupTransfer.Proofs.BinaryDoubling
public import UniformSubgroupTransfer.Proofs.UniformContact
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace UniformSubgroupTransfer

/-! ### Lemma 5.3: Transverse Jet Filtration Chain & `ρ(Φ(p))` Intertwining -/

theorem lemma_5_3_jet_filtration_and_intertwining_proved :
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
          Module.finrank ℂ (F_std.map ρQ.toLinearMap) = Module.finrank ℂ F_std)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ A _ _ I T
    let B₀ : Submodule F (A × (T → A)) := I.prod (Submodule.pi Set.univ (fun _ : T => I))
    let B₁ : Submodule F (A × (T → A)) :=
      (⊤ : Submodule F A).prod (Submodule.pi Set.univ (fun _ : T => I))
    refine ⟨Submodule.prod_mono le_top le_rfl, ?_⟩
    let φ : B₁ →ₗ[F] (A ⧸ I) := I.mkQ.comp ((LinearMap.fst F A (T → A)).comp B₁.subtype)
    have hker : LinearMap.ker φ = B₀.comap B₁.subtype := by
      ext ⟨⟨a, f⟩, ha, hf⟩
      simp only [LinearMap.mem_ker, φ, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.fst_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_comap, B₀, Submodule.mem_prod]
      exact ⟨fun h => ⟨h, hf⟩, fun h => h.1⟩
    have hsurj : Function.Surjective φ := by
      intro q
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective I q
      refine ⟨⟨(a, 0), ⟨trivial, ?_⟩⟩, rfl⟩
      intro t _
      exact I.zero_mem
    exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)⟩
  · intro Q R _ _ _ _ _ _ π
    have hq : Module.finrank ℂ (Q ⧸ LinearMap.ker π) + Module.finrank ℂ (LinearMap.ker π) =
        Module.finrank ℂ Q := Submodule.finrank_quotient_add_finrank (LinearMap.ker π)
    have hrange : Module.finrank ℂ (Q ⧸ LinearMap.ker π) = Module.finrank ℂ (LinearMap.range π) :=
      LinearEquiv.finrank_eq π.quotKerEquivRange
    have hle : Module.finrank ℂ (LinearMap.range π) ≤ Module.finrank ℂ R :=
      Submodule.finrank_le (LinearMap.range π)
    have hnat : Module.finrank ℂ Q ≤ Module.finrank ℂ R + Module.finrank ℂ (LinearMap.ker π) := by
      omega
    have hreal : (Module.finrank ℂ Q : ℝ) ≤
        (Module.finrank ℂ R : ℝ) + (Module.finrank ℂ (LinearMap.ker π) : ℝ) := by
      exact_mod_cast hnat
    linarith
  · intro A _ _ _ I ρ hmap
    let ρQ : (A ⧸ I) ≃ₗ[ℂ] (A ⧸ I) := Submodule.Quotient.equiv I I ρ hmap
    refine ⟨ρQ, fun a => rfl, ?_⟩
    intro F_std
    exact LinearEquiv.finrank_eq (ρQ.submoduleMap F_std).symm

/-! ### Proposition 5.4: Step 3 Exponent Budget, Constancy Promotion, & Mean Jet-Order Bound -/

theorem prop_5_4_step3_exponent_budget_and_constancy_promotion_proved :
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
      ∀ᶠ k in Filter.atTop, (hVal k : ℝ) / (q k : ℝ) ≤ C_lim) := by
  constructor
  · intro α₀ α ε R_U k D r_k _ _ hε _ hk hbudg
    let m_k := Nat.floor (ε * Real.logb 2 (k : ℝ))
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_gt1 : (1 : ℝ) < (k : ℝ) := by linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hlogb_nonneg : 0 ≤ Real.logb 2 (k : ℝ) :=
      Real.logb_nonneg (by norm_num) hk_gt1.le
    have harg_nonneg : 0 ≤ ε * Real.logb 2 (k : ℝ) := mul_nonneg hε.le hlogb_nonneg
    have h2_logb : (2 : ℝ) ^ (Real.logb 2 (k : ℝ)) = (k : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) hk_pos
    have h2_rpow_eps : (2 : ℝ) ^ (ε * Real.logb 2 (k : ℝ)) = (k : ℝ) ^ ε := by
      rw [mul_comm, Real.rpow_mul (by norm_num), h2_logb]
    have hlb : (1 / 2 : ℝ) * (k : ℝ) ^ ε ≤ (2 : ℝ) ^ m_k := by
      have hlt : ε * Real.logb 2 (k : ℝ) < (m_k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hrpow : (k : ℝ) ^ ε ≤ (2 : ℝ) ^ ((m_k : ℝ) + 1) := by
        rw [← h2_rpow_eps]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlt.le
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one] at hrpow
      linarith
    refine ⟨?_, hlb, ?_⟩
    · intro hD
      have hm_le : (m_k : ℝ) ≤ ε * Real.logb 2 (k : ℝ) := Nat.floor_le harg_nonneg
      have hRU_nonneg : (0 : ℝ) ≤ (R_U : ℝ) ^ 2 := by positivity
      have hexp_le : ((m_k * R_U ^ 2 : ℕ) : ℝ) ≤ ε * (R_U : ℝ) ^ 2 * Real.logb 2 (k : ℝ) := by
        push_cast
        have hmul := mul_le_mul_of_nonneg_right hm_le hRU_nonneg
        linarith
      have hD_le_k : (D : ℝ) ≤ (k : ℝ) ^ (ε * (R_U : ℝ) ^ 2) := by
        calc
          (D : ℝ) ≤ (2 : ℝ) ^ (m_k * R_U ^ 2) := hD
          _ = (2 : ℝ) ^ (((m_k * R_U ^ 2 : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
          _ ≤ (2 : ℝ) ^ (ε * (R_U : ℝ) ^ 2 * Real.logb 2 (k : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
          _ = (2 : ℝ) ^ (Real.logb 2 (k : ℝ) * (ε * (R_U : ℝ) ^ 2)) := by ring_nf
          _ = ((2 : ℝ) ^ (Real.logb 2 (k : ℝ))) ^ (ε * (R_U : ℝ) ^ 2) :=
            Real.rpow_mul (by norm_num) _ _
          _ = (k : ℝ) ^ (ε * (R_U : ℝ) ^ 2) := by rw [h2_logb]
      calc
        (D : ℝ) * (k : ℝ) ^ α₀
            ≤ (k : ℝ) ^ (ε * (R_U : ℝ) ^ 2) * (k : ℝ) ^ α₀ :=
              mul_le_mul_of_nonneg_right hD_le_k (Real.rpow_nonneg hk_pos.le _)
        _ = (k : ℝ) ^ (ε * (R_U : ℝ) ^ 2 + α₀) := (Real.rpow_add hk_pos _ _).symm
        _ ≤ (k : ℝ) ^ α :=
          Real.rpow_le_rpow_of_exponent_le hk_gt1.le (by linarith)
    · intro hrk
      have hpow_real : ((2 : ℕ) : ℝ) ^ (r_k + 1) ≤ ((2 : ℕ) : ℝ) ^ m_k := by
        simpa using le_trans hrk hlb
      have hpow_nat : (2 : ℕ) ^ (r_k + 1) ≤ (2 : ℕ) ^ m_k := by exact_mod_cast hpow_real
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow_nat
  · intro dimAd n C_lim q hVal hq hh hlimsup
    let f : ℕ → ℝ := fun k => (hVal k : ℝ) / (q k : ℝ)
    let S : Finset ℝ :=
      ((Finset.Icc 0 (n * dimAd)) ×ˢ (Finset.Icc 1 dimAd)).image
        (fun p : ℕ × ℕ => (p.1 : ℝ) / (p.2 : ℝ))
    have hf_mem : ∀ k, f k ∈ S := by
      intro k
      refine Finset.mem_image.mpr ⟨(hVal k, q k), ?_, rfl⟩
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hh k⟩, Finset.mem_Icc.mpr (hq k)⟩
    let Sgt : Finset ℝ := S.filter (fun x => C_lim < x)
    by_cases hne : Sgt.Nonempty
    · let m : ℝ := Sgt.min' hne
      have hm_mem : m ∈ Sgt := Finset.min'_mem Sgt hne
      have hm_gt : C_lim < m := (Finset.mem_filter.mp hm_mem).2
      by_contra hnot
      rw [Filter.not_eventually] at hnot
      have hfreq : ∃ᶠ k in Filter.atTop, m ≤ f k := by
        refine hnot.mono fun k hk => ?_
        have hlt : C_lim < f k := lt_of_not_ge hk
        exact Finset.min'_le Sgt (f k) (Finset.mem_filter.mpr ⟨hf_mem k, hlt⟩)
      have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop f := by
        refine ⟨((n * dimAd : ℕ) : ℝ), Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k => ?_)⟩
        have hq1 : (1 : ℝ) ≤ (q k : ℝ) := by exact_mod_cast (hq k).1
        have hhle : (hVal k : ℝ) ≤ ((n * dimAd : ℕ) : ℝ) := by exact_mod_cast hh k
        exact div_le_of_le_mul₀ (by linarith) (by linarith) (by nlinarith)
      have hle_limsup : m ≤ Filter.limsup f Filter.atTop :=
        Filter.le_limsup_of_frequently_le hfreq hbdd
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine Filter.Eventually.of_forall fun k => ?_
      by_contra hgt
      have hlt : C_lim < f k := lt_of_not_ge hgt
      have hmem : f k ∈ Sgt := Finset.mem_filter.mpr ⟨hf_mem k, hlt⟩
      rw [hne] at hmem
      exact Finset.notMem_empty _ hmem

theorem prop_5_4_uniform_mean_jet_order_bound_proved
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
      (hVal k p : ℝ) / (q k : ℝ) ≤ ((3 - expData.eta0) / expData.eta0) * (d : ℝ) := by
  have heq_rhs : ((3 - expData.eta0) / (2 * expData.eta0)) * (2 * (d : ℝ)) =
      ((3 - expData.eta0) / expData.eta0) * (d : ℝ) := by
    have hη : expData.eta0 ≠ 0 := expData.heta0_pos.ne'
    field_simp [hη]
  rw [heq_rhs] at hOAI_Mon26_Prop71
  have hev := prop_5_4_step3_exponent_budget_and_constancy_promotion_proved.2
    dimAd n (((3 - expData.eta0) / expData.eta0) * (d : ℝ))
    q (fun k => hVal k (b k)) hq_bounds (fun k => hh_bounds k (b k) (hb_mem k)) hOAI_Mon26_Prop71
  refine hev.mono fun k hk p hp => ?_
  rw [hh_const k p (b k) hp (hb_mem k)]
  exact hk

/-! ### Theorem 1.1: Unconditional Mean Jet-Order Contradiction & Abstract Transfer Core -/

theorem thm_1_1_mean_jet_order_contradiction_proved
    (η₀ c₀ C₁ : ℝ) (hη₀_pos : 0 < η₀) (hη₀_lt : η₀ < 1)
    (hc₀_pos : 0 < c₀) (hC₁_pos : 0 < C₁)
    (d₀ dG hMax : ℕ) (hdG_pos : 1 ≤ dG) (_hh : dG ≤ hMax) :
    ∃ (L₀ d : ℕ), 1 ≤ L₀ ∧ 1 ≤ d ∧ d₀ ≤ d ∧
      ((3 - η₀) / η₀ < (L₀ : ℝ)) ∧
      (∀ (h : ℕ), dG ≤ h → h ≤ hMax →
        ∀ (q : ℕ) (dimF : ℕ → ℕ),
          c₀ * (d : ℝ) ^ h ≤ (q : ℝ) →
          (∀ j ∈ Finset.Icc 1 (L₀ * d), (q : ℝ) - C₁ * (j : ℝ) ^ (h - 1) ≤ (dimF j : ℝ)) →
          ((3 - η₀) / η₀) * (d : ℝ) <
            (∑ j ∈ Finset.Icc 1 (L₀ * d), (dimF j : ℝ)) / (q : ℝ)) := by
  let ratio : ℝ := (3 - η₀) / η₀
  have hratio_pos : 0 < ratio := div_pos (by linarith) hη₀_pos
  let L₀ : ℕ := Nat.floor ratio + 1
  have hL₀_ge1 : 1 ≤ L₀ := Nat.succ_le_succ (Nat.zero_le _)
  have hL₀_gt : ratio < (L₀ : ℝ) := by
    have h := Nat.lt_floor_add_one ratio
    simpa [L₀, Nat.cast_add, Nat.cast_one] using h
  let gap : ℝ := (L₀ : ℝ) - ratio
  have hgap_pos : 0 < gap := sub_pos.mpr hL₀_gt
  let thresh : ℝ := (C₁ / c₀) * (L₀ : ℝ) ^ hMax / gap
  let d : ℕ := max (max 1 d₀) (Nat.floor thresh + 1)
  have hd1 : 1 ≤ d := le_trans (le_max_left 1 d₀) (le_max_left _ _)
  have hd0 : d₀ ≤ d := le_trans (le_max_right 1 d₀) (le_max_left _ _)
  have hd_gt : thresh < (d : ℝ) := by
    have hlt : thresh < ((Nat.floor thresh + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one thresh
    have hle : ((Nat.floor thresh + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast le_max_right (max 1 d₀) (Nat.floor thresh + 1)
    exact lt_of_lt_of_le hlt hle
  refine ⟨L₀, d, hL₀_ge1, hd1, hd0, hL₀_gt, ?_⟩
  intro h hh_lo hh_hi q dimF hq_lb hdimF
  have hh_pos : 1 ≤ h := le_trans hdG_pos hh_lo
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hL₀_ge1_real : (1 : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast hL₀_ge1
  have hq_pos : (0 : ℝ) < (q : ℝ) :=
    lt_of_lt_of_le (mul_pos hc₀_pos (pow_pos hd_pos h)) hq_lb
  have hsum_pow :
      (∑ j ∈ Finset.Icc 1 (L₀ * d), (j : ℝ) ^ (h - 1)) ≤ ((L₀ * d : ℕ) : ℝ) ^ h := by
    have hle_each : ∀ j ∈ Finset.Icc 1 (L₀ * d),
        (j : ℝ) ^ (h - 1) ≤ ((L₀ * d : ℕ) : ℝ) ^ (h - 1) := by
      intro j hj
      have hj_le : (j : ℝ) ≤ ((L₀ * d : ℕ) : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp hj).2
      exact pow_le_pow_left₀ (Nat.cast_nonneg j) hj_le (h - 1)
    calc
      ∑ j ∈ Finset.Icc 1 (L₀ * d), (j : ℝ) ^ (h - 1)
          ≤ ∑ _j ∈ Finset.Icc 1 (L₀ * d), ((L₀ * d : ℕ) : ℝ) ^ (h - 1) :=
            Finset.sum_le_sum hle_each
      _ = ((Finset.Icc 1 (L₀ * d)).card : ℝ) * ((L₀ * d : ℕ) : ℝ) ^ (h - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((L₀ * d : ℕ) : ℝ) * ((L₀ * d : ℕ) : ℝ) ^ (h - 1) := by
            have hcard : (Finset.Icc 1 (L₀ * d)).card = L₀ * d := by
              rw [Nat.card_Icc]; omega
            rw [hcard]
      _ = ((L₀ * d : ℕ) : ℝ) ^ h := by
            rw [← pow_succ', Nat.sub_add_cancel hh_pos]
  have hsum_lb :
      ((L₀ * d : ℕ) : ℝ) * (q : ℝ) - C₁ * ((L₀ * d : ℕ) : ℝ) ^ h ≤
        ∑ j ∈ Finset.Icc 1 (L₀ * d), (dimF j : ℝ) := by
    have h1 := Finset.sum_le_sum (fun j hj => hdimF j hj)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h1
    have hcard : (Finset.Icc 1 (L₀ * d)).card = L₀ * d := by
      rw [Nat.card_Icc]; omega
    rw [hcard] at h1
    have h2 : C₁ * (∑ j ∈ Finset.Icc 1 (L₀ * d), (j : ℝ) ^ (h - 1)) ≤
        C₁ * ((L₀ * d : ℕ) : ℝ) ^ h :=
      mul_le_mul_of_nonneg_left hsum_pow hC₁_pos.le
    linarith
  have hdiv_lb :
      ((L₀ * d : ℕ) : ℝ) - C₁ * ((L₀ * d : ℕ) : ℝ) ^ h / (q : ℝ) ≤
        (∑ j ∈ Finset.Icc 1 (L₀ * d), (dimF j : ℝ)) / (q : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hsum_lb hq_pos.le
    rw [sub_div, mul_div_cancel_right₀ _ hq_pos.ne'] at hdiv
    exact hdiv
  have herr_ub :
      C₁ * ((L₀ * d : ℕ) : ℝ) ^ h / (q : ℝ) ≤ (C₁ / c₀) * (L₀ : ℝ) ^ h := by
    have hden_pos : 0 < c₀ * (d : ℝ) ^ h := mul_pos hc₀_pos (pow_pos hd_pos h)
    calc
      C₁ * ((L₀ * d : ℕ) : ℝ) ^ h / (q : ℝ)
          ≤ C₁ * ((L₀ * d : ℕ) : ℝ) ^ h / (c₀ * (d : ℝ) ^ h) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hq_lb
      _ = (C₁ / c₀) * (L₀ : ℝ) ^ h := by
            rw [Nat.cast_mul, mul_pow]
            have hdh : (d : ℝ) ^ h ≠ 0 := (pow_pos hd_pos h).ne'
            field_simp [hc₀_pos.ne', hdh]
  have hL_pow_le : (L₀ : ℝ) ^ h ≤ (L₀ : ℝ) ^ hMax :=
    pow_le_pow_right₀ hL₀_ge1_real hh_hi
  have hstrict : (C₁ / c₀) * (L₀ : ℝ) ^ h < gap * (d : ℝ) := by
    have hmul : (C₁ / c₀) * (L₀ : ℝ) ^ hMax < gap * (d : ℝ) := by
      have := (div_lt_iff₀ hgap_pos).mp hd_gt
      linarith
    have hle : (C₁ / c₀) * (L₀ : ℝ) ^ h ≤ (C₁ / c₀) * (L₀ : ℝ) ^ hMax :=
      mul_le_mul_of_nonneg_left hL_pow_le (div_nonneg hC₁_pos.le hc₀_pos.le)
    exact lt_of_le_of_lt hle hmul
  have hL_d_cast : ((L₀ * d : ℕ) : ℝ) = (L₀ : ℝ) * (d : ℝ) := Nat.cast_mul L₀ d
  have hfin : ratio * (d : ℝ) < ((L₀ * d : ℕ) : ℝ) - (C₁ / c₀) * (L₀ : ℝ) ^ h := by
    rw [hL_d_cast]
    dsimp only [gap] at hstrict
    linarith
  linarith

theorem thm_1_1_uniform_subgroup_transfer_proved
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
      germContained H_star x ∧ omega x v ∈ LieH H_star ∧ df x v ≠ 0) := by
  have hPart1 :
      ∀ (S_k : ℕ → Set W) (τ_k : ∀ k, TopologicalSpace (S_k k))
        (H_k : ℕ → SurjSubgroup S_amb) (Φ : W → AmbGroupElem S_amb),
        (∀ᶠ k in Filter.atTop,
          Nonempty (@SheetInclusionGapPackage _ _ _ S_amb (H_k k) (S_k k) (τ_k k) (fun w => Φ w.1))) →
        ∀ᶠ k in Filter.atTop,
          (∀ p ∈ S_k k, Φ p ∈ (H_k k).carrier) ∧
          (∀ p ∈ S_k k, ∀ w ∈ S_k k, (Φ p).inv.mul (Φ w) ∈ (H_k k).carrier) := by
    intro S_k τ_k H_k Φ hgap
    refine hgap.mono fun k hk => ?_
    rcases hk with ⟨pkg⟩
    let _ : TopologicalSpace (S_k k) := τ_k k
    have hincl :=
      prop_4_5_fine_sheet_inclusion_proved.{0, _}.2.2.2 S_amb (H_k k) (fun w : S_k k => Φ w.1) pkg
    exact ⟨fun p hp => hincl.1 ⟨p, hp⟩, fun p hp w hw => hincl.2 ⟨p, hp⟩ ⟨w, hw⟩⟩
  refine ⟨hPart1, ?_⟩
  obtain ⟨L₀, d, hL₀, hd1, hd0, _, hcontra⟩ :=
    thm_1_1_mean_jet_order_contradiction_proved
      expData.eta0 c₀ C₁ expData.heta0_pos expData.heta0_lt_one hc₀_pos hC₁_pos
      d₀_ideal dG (dG + dV + r) hdG_pos (by omega)
  let n₀ : ℕ := L₀ * d
  have hn₀ : 1 ≤ n₀ := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨S_k, τ_k, H_k, dimH, Φ, sheetTangent, dimAd, q, dimF, b,
      hdimH, hgap, hsubm, hdiff, hq_b, hq_lb, hdimF_b, hdimF_const,
      hb_mem, hlimsup, hcontact, hconv⟩ := hSpreading d n₀ hd0 hn₀
  have hPart1_k := hPart1 S_k τ_k H_k Φ hgap
  let hVal : ℕ → W → ℕ := fun k p => ∑ j ∈ Finset.Icc 1 n₀, dimF k p j
  have hh_bounds : ∀ k p, p ∈ S_k k → hVal k p ≤ n₀ * dimAd := by
    intro k p hp
    calc
      hVal k p = ∑ j ∈ Finset.Icc 1 n₀, dimF k p j := rfl
      _ ≤ ∑ _j ∈ Finset.Icc 1 n₀, dimAd := Finset.sum_le_sum (fun j hj => hdimF_b k p hp j hj)
      _ = (Finset.Icc 1 n₀).card * dimAd := by rw [Finset.sum_const, smul_eq_mul]
      _ = n₀ * dimAd := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hh_const : ∀ k p₁ p₂, p₁ ∈ S_k k → p₂ ∈ S_k k → hVal k p₁ = hVal k p₂ := by
    intro k p₁ p₂ hp₁ hp₂
    exact Finset.sum_congr rfl (fun j hj => hdimF_const k p₁ p₂ hp₁ hp₂ j hj)
  have hCeiling := prop_5_4_uniform_mean_jet_order_bound_proved
    expData d n₀ dimAd S_k q hVal hq_b hh_bounds hh_const b hb_mem hlimsup
  let C_locus : Set W :=
    {p : W | ∃ (H : SurjSubgroup S_amb) (v : Tang p),
      germContained H p ∧ omega p v ∈ LieH H ∧ df p v ≠ 0}
  have hSheets_sub : ∀ᶠ k in Filter.atTop, S_k k ⊆ C_locus := by
    refine (hPart1_k.and (hsubm.and hCeiling)).mono fun k hk p hp => ?_
    rcases hk with ⟨⟨_, hnorm⟩, hsubm_k, hceil_k⟩
    have hgerm : germContained (H_k k) p := by
      by_contra hnot_germ
      have hgt := hcontra (dimH k) (hdimH k).1 (hdimH k).2 (q k) (dimF k p)
        (hq_lb k) (hcontact k p hp hnot_germ)
      have hle := hceil_k p hp
      have hsum_cast : ((hVal k p : ℕ) : ℝ) = ∑ j ∈ Finset.Icc 1 n₀, (dimF k p j : ℝ) := by
        simp only [hVal, Nat.cast_sum]
      rw [hsum_cast] at hle
      linarith
    obtain ⟨v, hv_tang, hv_df⟩ := hsubm_k p hp
    have hv_lie : omega p v ∈ LieH (H_k k) := hdiff k p hp (hnorm p hp) v hv_tang
    exact ⟨H_k k, v, hgerm, hv_lie, hv_df⟩
  have hx_cl : x ∈ closure C_locus := hconv C_locus hSheets_sub
  exact (lemma_5_2_part2_tangent_lie_and_constructibility_proved.{0, _}.2 C_locus x
    hConstructible hx_gen hx_cl).2

end UniformSubgroupTransfer
end
