/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Uniform Subgroup Transfer for Periods of Abelian Varieties and Elliptic Curves.

Section 3 proofs: ambient split group M_amb, independent block group G_tilde,
left-translation action rho, blowup quotient homeomorphism & weights, A_d weights &
monomial e_0 integrality, and Setting II / empty-path (Remark 1.2) non-vacuity witness.
-/
module
public import UniformSubgroupTransfer.Defs.Core
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

namespace UniformSubgroupTransfer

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
    S.actV a⁻¹ = (S.actV a)⁻¹ := by
  have hunit : IsUnit (S.actV a).det := by
    have hdet : (S.actV a).det * (S.actV a⁻¹).det = 1 := by
      rw [← Matrix.det_mul, actV_mul_inv S ha, Matrix.det_one]
    exact IsUnit.of_mul_eq_one _ hdet
  calc
    S.actV a⁻¹ = S.actV a⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = S.actV a⁻¹ * (S.actV a * (S.actV a)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hunit]
    _ = (S.actV a⁻¹ * S.actV a) * (S.actV a)⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * (S.actV a)⁻¹ := by rw [actV_inv_mul S ha]
    _ = (S.actV a)⁻¹ := Matrix.one_mul _

private lemma mu_inv_eq {F : Type*} [Field F] {d₀ dV r : ℕ}
    (S : AmbientSpec F d₀ dV r) {a : Matrix (Fin d₀) (Fin d₀) F} (ha : S.inG a) :
    S.mu a⁻¹ = (S.mu a)⁻¹ := by
  have hmul : S.mu a⁻¹ * S.mu a = 1 := by
    rw [← S.mu_mul (S.inv_inG ha) ha,
      Matrix.nonsing_inv_mul a (S.isUnit_det_of_inG ha), S.mu_one]
  exact eq_inv_of_mul_eq_one_left hmul

theorem ambient_group_laws_and_embedding_proved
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
    Function.Injective (AmbGroupElem.toIndepBlock (S := S)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g₁ g₂ g₃
    ext <;> simp [IndepBlockElem.mul, mul_assoc, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, smul_add, smul_smul, add_assoc]
  · intro g
    constructor <;> ext <;> simp [IndepBlockElem.mul, IndepBlockElem.one]
  · intro g
    constructor
    · ext
      · simp [IndepBlockElem.mul, IndepBlockElem.inv, IndepBlockElem.one,
          Matrix.nonsing_inv_mul g.a g.ha]
      · simp [IndepBlockElem.mul, IndepBlockElem.inv, IndepBlockElem.one,
          Matrix.nonsing_inv_mul g.aV g.haV]
      · simp [IndepBlockElem.mul, IndepBlockElem.inv, IndepBlockElem.one,
          inv_mul_cancel₀ g.hlam]
      · simp [IndepBlockElem.mul, IndepBlockElem.inv, IndepBlockElem.one]
      · simp [IndepBlockElem.mul, IndepBlockElem.inv, IndepBlockElem.one]
    · ext
      · simp [IndepBlockElem.mul, IndepBlockElem.inv, IndepBlockElem.one,
          Matrix.mul_nonsing_inv g.a g.ha]
      · simp [IndepBlockElem.mul, IndepBlockElem.inv, IndepBlockElem.one,
          Matrix.mul_nonsing_inv g.aV g.haV]
      · simp [IndepBlockElem.mul, IndepBlockElem.inv, IndepBlockElem.one,
          mul_inv_cancel₀ g.hlam]
      · simp only [IndepBlockElem.mul, IndepBlockElem.inv, IndepBlockElem.one,
          Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv g.aV g.haV,
          Matrix.one_mulVec, add_neg_cancel]
      · simp only [IndepBlockElem.mul, IndepBlockElem.inv, IndepBlockElem.one,
          smul_neg, smul_smul, mul_inv_cancel₀ g.hlam, one_smul, add_neg_cancel]
  · intro g₁ g₂ g₃
    ext <;> simp [AmbGroupElem.mul, Matrix.mul_assoc, S.actV_mul g₁.ha g₂.ha,
      S.mu_mul g₁.ha g₂.ha, Matrix.mulVec_add, Matrix.mulVec_mulVec, smul_add, smul_smul, add_assoc]
  · intro g
    constructor <;> ext <;> simp [AmbGroupElem.mul, AmbGroupElem.one, S.actV_one, S.mu_one]
  · intro g
    constructor
    · ext
      · simp [AmbGroupElem.mul, AmbGroupElem.inv, AmbGroupElem.one,
          Matrix.nonsing_inv_mul g.a (S.isUnit_det_of_inG g.ha)]
      · simp [AmbGroupElem.mul, AmbGroupElem.inv, AmbGroupElem.one]
      · simp [AmbGroupElem.mul, AmbGroupElem.inv, AmbGroupElem.one, mu_inv_eq S g.ha]
    · ext
      · simp [AmbGroupElem.mul, AmbGroupElem.inv, AmbGroupElem.one,
          Matrix.mul_nonsing_inv g.a (S.isUnit_det_of_inG g.ha)]
      · simp only [AmbGroupElem.mul, AmbGroupElem.inv, AmbGroupElem.one,
          Matrix.mulVec_neg, Matrix.mulVec_mulVec, actV_mul_inv S g.ha,
          Matrix.one_mulVec, add_neg_cancel]
      · simp only [AmbGroupElem.mul, AmbGroupElem.inv, AmbGroupElem.one,
          smul_neg, smul_smul, mul_inv_cancel₀ (S.mu_ne_zero g.ha), one_smul, add_neg_cancel]
  · ext <;> simp [AmbGroupElem.toIndepBlock, AmbGroupElem.one, IndepBlockElem.one,
      S.actV_one, S.mu_one]
  · intro g₁ g₂
    ext <;> simp [AmbGroupElem.toIndepBlock, AmbGroupElem.mul, IndepBlockElem.mul,
      S.actV_mul g₁.ha g₂.ha, S.mu_mul g₁.ha g₂.ha]
  · intro g
    ext
    · rfl
    · simp [AmbGroupElem.toIndepBlock, AmbGroupElem.inv, IndepBlockElem.inv, actV_inv_eq S g.ha]
    · simp [AmbGroupElem.toIndepBlock, AmbGroupElem.inv, IndepBlockElem.inv, mu_inv_eq S g.ha]
    · simp [AmbGroupElem.toIndepBlock, AmbGroupElem.inv, IndepBlockElem.inv, actV_inv_eq S g.ha]
    · rfl
  · intro g₁ g₂ h
    ext i j
    · exact congrFun (congrFun (congrArg IndepBlockElem.a h) i) j
    · exact congrFun (congrArg IndepBlockElem.bAb h) i
    · exact congrFun (congrArg IndepBlockElem.bTor h) i

theorem discrepancy_block_formula_proved
    {F : Type*} [Field F] {d₀ dV r : ℕ}
    (c σ : IndepBlockElem F d₀ dV r) :
    let Φ := c.inv.mul σ
    Φ.a = c.a⁻¹ * σ.a ∧
    Φ.aV = c.aV⁻¹ * σ.aV ∧
    Φ.lam = c.lam⁻¹ * σ.lam ∧
    Φ.bAb = c.aV⁻¹.mulVec (σ.bAb - c.bAb) ∧
    Φ.bTor = c.lam⁻¹ • (σ.bTor - c.bTor) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · simp only [IndepBlockElem.mul, IndepBlockElem.inv, Matrix.mulVec_sub]
    abel
  · simp only [IndepBlockElem.mul, IndepBlockElem.inv, smul_sub]
    abel

theorem prop_3_3_part1_left_translation_and_eval_proved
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
      leftTransFn c.inv p AmbientPoint.onePoint = p (c.actAmbient AmbientPoint.onePoint)) := by
  have hact_mul : ∀ (g₁ g₂ : IndepBlockElem F d₀ dV r) (u : AmbientPoint F d₀ dV r),
      (g₁.mul g₂).actAmbient u = g₁.actAmbient (g₂.actAmbient u) := by
    intro g₁ g₂ u
    ext <;> simp [IndepBlockElem.mul, IndepBlockElem.actAmbient, mul_assoc,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, smul_add, smul_smul, add_assoc]
  have hact_one : ∀ u : AmbientPoint F d₀ dV r, IndepBlockElem.one.actAmbient u = u := by
    intro u
    ext <;> simp [IndepBlockElem.one, IndepBlockElem.actAmbient]
  have hinv_mul : ∀ (g₁ g₂ : IndepBlockElem F d₀ dV r),
      (g₁.mul g₂).inv = g₂.inv.mul g₁.inv := by
    intro g₁ g₂
    ext
    · simp only [IndepBlockElem.inv, IndepBlockElem.mul, Matrix.mul_inv_rev]
    · simp only [IndepBlockElem.inv, IndepBlockElem.mul, Matrix.mul_inv_rev]
    · simp only [IndepBlockElem.inv, IndepBlockElem.mul, mul_inv_rev]
    · simp only [IndepBlockElem.inv, IndepBlockElem.mul, Matrix.mul_inv_rev,
        Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul g₁.aV g₁.haV,
        Matrix.mul_one, Matrix.mulVec_neg, neg_add_rev, add_comm]
    · simp only [IndepBlockElem.inv, IndepBlockElem.mul, mul_inv_rev, smul_add, smul_smul,
        mul_assoc, inv_mul_cancel₀ g₁.hlam, mul_one, smul_neg, neg_add_rev, add_comm]
  have hinv_inv : ∀ (c : IndepBlockElem F d₀ dV r), c.inv.inv = c := by
    intro c
    ext
    · simp [IndepBlockElem.inv, Matrix.nonsing_inv_nonsing_inv c.a c.ha]
    · simp [IndepBlockElem.inv, Matrix.nonsing_inv_nonsing_inv c.aV c.haV]
    · simp [IndepBlockElem.inv]
    · simp [IndepBlockElem.inv, Matrix.nonsing_inv_nonsing_inv c.aV c.haV,
        Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv c.aV c.haV,
        Matrix.one_mulVec]
    · simp [IndepBlockElem.inv, smul_neg, smul_smul, mul_inv_cancel₀ c.hlam]
  refine ⟨hact_mul, hact_one, ?_, ?_, ?_⟩
  · intro g₁ g₂ p
    funext u
    simp only [leftTransFn, hinv_mul, hact_mul]
  · intro g u
    refine ⟨rfl, rfl, ?_, ?_, rfl⟩
    · simp only [leftTransFn, IndepBlockElem.inv, IndepBlockElem.actAmbient, Matrix.mulVec_sub]
      abel
    · simp only [leftTransFn, IndepBlockElem.inv, IndepBlockElem.actAmbient, smul_sub]
      abel
  · intro c p
    simp only [leftTransFn, hinv_inv]

theorem lemma_3_1_blowup_quotient_homeo_and_weights_proved :
    (∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]
      (f : X → Y), Continuous f → Function.Bijective f → ∃ e : X ≃ₜ Y, (e : X → Y) = f) ∧
    (∀ w h : ℕ, ((w = 0 ∧ h = 0) ∨ (w = 1 ∧ (h = 0 ∨ h = 1))) →
      (w = 0 ∨ w = 1) ∧ (h = 0 ∨ h = 1)) := by
  constructor
  · intro X Y _ _ _ _ f hcont hbij
    refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hcont, ?_⟩
    funext x
    rfl
  · intro w h hyp
    rcases hyp with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp

theorem prop_3_3_part3_4_weights_hodge_and_e0_integrality_proved
    {F : Type*} [CommRing F] {d₀ dV r : ℕ} :
    (∀ (d : ℕ) (ws hs : Fin d → ℕ),
      (∀ i, ws i ≤ 2 ∧ hs i ≤ 1) →
      (∑ i, ws i) ≤ 2 * d ∧ (∑ i, hs i) ≤ d) ∧
    (∀ s : AmbCoord d₀ dV r →₀ ℕ,
      evalAtOne (MvPolynomial.monomial s (1 : F)) = 0 ∨
      evalAtOne (MvPolynomial.monomial s (1 : F)) = 1) := by
  constructor
  · intro d ws hs hle
    constructor
    · calc
        ∑ i : Fin d, ws i ≤ ∑ _i : Fin d, 2 := Finset.sum_le_sum (fun i _ => (hle i).1)
        _ = 2 * d := by simp [mul_comm]
    · calc
        ∑ i : Fin d, hs i ≤ ∑ _i : Fin d, 1 := Finset.sum_le_sum (fun i _ => (hle i).2)
        _ = d := by simp
  · intro s
    change MvPolynomial.aeval (AmbientPoint.onePoint (F := F) (d₀ := d₀) (dV := dV) (r := r)).coordVal
        (MvPolynomial.monomial s (1 : F)) = 0 ∨
      MvPolynomial.aeval (AmbientPoint.onePoint (F := F) (d₀ := d₀) (dV := dV) (r := r)).coordVal
        (MvPolynomial.monomial s (1 : F)) = 1
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    have hcoord : ∀ c : AmbCoord d₀ dV r,
        (AmbientPoint.onePoint (F := F) (d₀ := d₀) (dV := dV) (r := r)).coordVal c = 0 ∨
        (AmbientPoint.onePoint (F := F) (d₀ := d₀) (dV := dV) (r := r)).coordVal c = 1 := by
      intro c
      rcases c with ⟨i, j⟩ | ⟨⟨⟩ | (k | l)⟩
      · simp only [AmbientPoint.coordVal, AmbientPoint.onePoint, Matrix.one_apply]
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
    have hpow : ∀ c : AmbCoord d₀ dV r,
        (AmbientPoint.onePoint (F := F) (d₀ := d₀) (dV := dV) (r := r)).coordVal c ^ s c = 0 ∨
        (AmbientPoint.onePoint (F := F) (d₀ := d₀) (dV := dV) (r := r)).coordVal c ^ s c = 1 := by
      intro c
      rcases hcoord c with h0 | h1
      · rw [h0]
        cases s c with
        | zero => exact Or.inr (pow_zero 0)
        | succ n => exact Or.inl (zero_pow (Nat.succ_ne_zero n))
      · rw [h1, one_pow]
        exact Or.inr rfl
    rw [Finsupp.prod]
    refine Finset.prod_induction _ (fun x : F => x = 0 ∨ x = 1)
      (fun a b ha hb => ?_) (Or.inr rfl) (fun c _ => hpow c)
    rcases ha with rfl | rfl
    · exact Or.inl (zero_mul b)
    · rcases hb with rfl | rfl
      · exact Or.inl (mul_zero 1)
      · exact Or.inr (mul_one 1)

private def blockDiag2Fun (m : ℕ) (a : Matrix (Fin 2) (Fin 2) ℚ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℚ :=
  Matrix.of fun i j =>
    if i.1 / 2 = j.1 / 2 then
      a ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
    else 0

private def blockDiag2 (m : ℕ) :
    Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin (2 * m)) (Fin (2 * m)) ℚ where
  toFun := blockDiag2Fun m
  map_add' a b := by
    ext i j
    simp only [blockDiag2Fun, Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    ext i j
    simp only [blockDiag2Fun, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

private lemma blockDiag2_apply (m : ℕ) (a : Matrix (Fin 2) (Fin 2) ℚ) (i j : Fin (2 * m)) :
    blockDiag2 m a i j =
      if i.1 / 2 = j.1 / 2 then
        a ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
      else 0 := rfl

private lemma blockDiag2_one (m : ℕ) : blockDiag2 m 1 = 1 := by
  ext i j
  rw [blockDiag2_apply]
  simp only [Matrix.one_apply]
  by_cases hq : i.1 / 2 = j.1 / 2
  · simp only [hq, ↓reduceIte]
    by_cases hr : i.1 % 2 = j.1 % 2
    · have hij : i = j := by
        apply Fin.ext
        omega
      simp [hij]
    · have hij : i ≠ j := by
        intro h
        exact hr (congrArg (fun x : Fin (2 * m) => x.1 % 2) h)
      have hfin : (⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) ≠
          ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩ := by
        intro h
        exact hr (congrArg Fin.val h)
      simp [hij, hfin]
  · have hij : i ≠ j := by
      intro h
      exact hq (congrArg (fun x : Fin (2 * m) => x.1 / 2) h)
    simp [hq, hij]

private lemma blockDiag2_mul (m : ℕ) (a b : Matrix (Fin 2) (Fin 2) ℚ) :
    blockDiag2 m (a * b) = blockDiag2 m a * blockDiag2 m b := by
  ext i j
  rw [Matrix.mul_apply, blockDiag2_apply]
  have hterm : ∀ k : Fin (2 * m),
      blockDiag2 m a i k * blockDiag2 m b k j =
      (if i.1 / 2 = k.1 / 2 then
        a ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨k.1 % 2, Nat.mod_lt _ (by decide)⟩ else 0) *
      (if k.1 / 2 = j.1 / 2 then
        b ⟨k.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩ else 0) :=
    fun _ => rfl
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  by_cases hq : i.1 / 2 = j.1 / 2
  · rw [ite_eq_left_iff.mpr (fun h => absurd hq h)]
    let k0 : Fin (2 * m) := ⟨2 * (i.1 / 2), by omega⟩
    let k1 : Fin (2 * m) := ⟨2 * (i.1 / 2) + 1, by omega⟩
    have hk_ne : k0 ≠ k1 := by
      intro h
      have hv := congrArg Fin.val h
      simp [k0, k1] at hv
    have hsum :
        (∑ k : Fin (2 * m),
          (if i.1 / 2 = k.1 / 2 then
            a ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨k.1 % 2, Nat.mod_lt _ (by decide)⟩ else 0) *
          (if k.1 / 2 = j.1 / 2 then
            b ⟨k.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩ else 0)) =
        ∑ k ∈ ({k0, k1} : Finset (Fin (2 * m))),
          (if i.1 / 2 = k.1 / 2 then
            a ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨k.1 % 2, Nat.mod_lt _ (by decide)⟩ else 0) *
          (if k.1 / 2 = j.1 / 2 then
            b ⟨k.1 % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩ else 0) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hne : i.1 / 2 ≠ k.1 / 2 := by
        intro heq
        have hmod : k.1 % 2 = 0 ∨ k.1 % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · apply hk.1
          apply Fin.ext
          simp only [k0]
          omega
        · apply hk.2
          apply Fin.ext
          simp only [k1]
          omega
      simp only [hne, ↓reduceIte, zero_mul]
    rw [hsum, Finset.sum_pair hk_ne, Matrix.mul_apply, Fin.sum_univ_two]
    have hk0_div : k0.1 / 2 = i.1 / 2 := by simp only [k0]; omega
    have hk1_div : k1.1 / 2 = i.1 / 2 := by simp only [k1]; omega
    have hk0_mod : (⟨k0.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := by
      apply Fin.ext; simp only [k0]; omega
    have hk1_mod : (⟨k1.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 := by
      apply Fin.ext; simp only [k1]; omega
    simp only [hk0_div, hk1_div, hq, ↓reduceIte, hk0_mod, hk1_mod]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hq)]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases h1 : i.1 / 2 = k.1 / 2
    · have h2 : k.1 / 2 ≠ j.1 / 2 := by omega
      simp only [h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

theorem witness_nonvacuity_settings_and_empty_path_proved (m r : ℕ) :
    ∃ (S : AmbientSpec ℚ 2 (2 * m) r) (H : SurjSubgroup S),
      (∀ a : Matrix (Fin 2) (Fin 2) ℚ, S.inG a ↔ IsUnit a.det) ∧
      (∀ a : Matrix (Fin 2) (Fin 2) ℚ, S.mu a = a.det) ∧
      (m = 0 → r = 0 → H.Uab = ⊥ ∧ H.Utor = ⊥) := by
  let S : AmbientSpec ℚ 2 (2 * m) r :=
    { inG := fun a => IsUnit a.det
      isUnit_det_of_inG := fun h => h
      one_inG := by simp
      mul_inG := fun h₁ h₂ => by rw [Matrix.det_mul]; exact h₁.mul h₂
      inv_inG := fun h => by rw [Matrix.det_nonsing_inv]; exact h.ringInverse
      two_smul_one_inG := by
        have hdet : ((2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)).det = 4 := by
          norm_num [Matrix.det_fin_two]
        rw [hdet]
        exact isUnit_iff_ne_zero.mpr (by norm_num)
      actV := blockDiag2 m
      actV_one := blockDiag2_one m
      actV_mul := fun _ _ => blockDiag2_mul m _ _
      mu := Matrix.det
      mu_one := Matrix.det_one
      mu_mul := fun _ _ => Matrix.det_mul _ _
      mu_ne_zero := fun h => h.ne_zero
      mu_two_smul_one := by norm_num [Matrix.det_fin_two] }
  let H : SurjSubgroup S :=
    { carrier := {g | g.bAb = 0 ∧ g.bTor = 0}
      one_mem := ⟨rfl, rfl⟩
      mul_mem := fun {g₁ g₂} h₁ h₂ => by
        simp only [Set.mem_ofPred_eq, AmbGroupElem.mul, h₁.1, h₂.1, h₁.2, h₂.2,
          Matrix.mulVec_zero, smul_zero, add_zero, and_self]
      inv_mem := fun {g} hg => by
        simp only [Set.mem_ofPred_eq, AmbGroupElem.inv, hg.1, hg.2,
          Matrix.mulVec_zero, smul_zero, neg_zero, and_self]
      surjG := fun a ha => ⟨0, 0, ⟨rfl, rfl⟩⟩
      unip_smul_mem := fun c bAb bTor h => by
        simp only [Set.mem_ofPred_eq] at h ⊢
        simp [h.1, h.2] }
  refine ⟨S, H, fun _ => Iff.rfl, fun _ => rfl, ?_⟩
  intro _ _
  constructor
  · ext u
    simp [SurjSubgroup.Uab, H]
  · ext w
    simp [SurjSubgroup.Utor, H]

end UniformSubgroupTransfer
end
