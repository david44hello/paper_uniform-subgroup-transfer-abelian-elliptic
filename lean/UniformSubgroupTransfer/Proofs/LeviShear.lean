/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Uniform Subgroup Transfer for Periods of Abelian Varieties and Elliptic Curves.

Section 5.1 proofs (Lemma 5.1): weight splitting and Levi complement via central
weight dilation z_0 = 2 I, degree-1 affine-linear shear psi_{r0} and degree-preserving
Q_{d,F} isomorphism, unconditional uniform Hilbert--Samuel summation lower bound,
and local ideal generation pullback.
-/
module
public import UniformSubgroupTransfer.Defs.Core
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.RingTheory.Ideal.Maps

@[expose] public section

namespace UniformSubgroupTransfer

/-! ### Part 1: Levi Splitting, Commutator Identity, and Cocycle Characterization -/

private lemma actV_mul_inv' {F : Type*} [Field F] {d₀ dV r : ℕ}
    (S : AmbientSpec F d₀ dV r) {a : Matrix (Fin d₀) (Fin d₀) F} (ha : S.inG a) :
    S.actV a * S.actV a⁻¹ = 1 := by
  rw [← S.actV_mul ha (S.inv_inG ha),
    Matrix.mul_nonsing_inv a (S.isUnit_det_of_inG ha), S.actV_one]

private lemma commutator_with_dilation {F : Type*} [Field F] {d₀ dV r : ℕ}
    (S : AmbientSpec F d₀ dV r) (v₀ : Fin dV → F) (w₀ : Fin r → F) (h : AmbGroupElem S) :
    let h₀ : AmbGroupElem S := ⟨(2 : F) • 1, S.two_smul_one_inG, v₀, w₀⟩
    (h₀.mul h).mul (h.mul h₀).inv =
      ⟨1, S.one_inG,
       h.bAb - (S.actV h.a - 1).mulVec v₀,
       (3 : F) • h.bTor - (S.mu h.a - 1) • w₀⟩ := by
  intro h₀
  have ha_eq : ((2 : F) • (1 : Matrix (Fin d₀) (Fin d₀) F)) * h.a =
      h.a * ((2 : F) • (1 : Matrix (Fin d₀) (Fin d₀) F)) := by
    simp
  have ha_inG : S.inG (h.a * ((2 : F) • 1)) := S.mul_inG h.ha S.two_smul_one_inG
  have hact_two : S.actV ((2 : F) • (1 : Matrix (Fin d₀) (Fin d₀) F)) =
      (2 : F) • (1 : Matrix (Fin dV) (Fin dV) F) := by
    rw [map_smul, S.actV_one]
  ext i j
  · have h1 := Matrix.mul_nonsing_inv (h.a * ((2 : F) • 1)) (S.isUnit_det_of_inG ha_inG)
    simp only [AmbGroupElem.mul, AmbGroupElem.inv, h₀, ha_eq]
    exact congrFun (congrFun h1 i) j
  · simp only [AmbGroupElem.mul, AmbGroupElem.inv, h₀]
    rw [ha_eq, Matrix.mulVec_neg, Matrix.mulVec_mulVec, actV_mul_inv' S ha_inG,
      Matrix.one_mulVec, hact_two, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [AmbGroupElem.mul, AmbGroupElem.inv, h₀]
    rw [ha_eq, smul_neg, smul_smul, mul_inv_cancel₀ (S.mu_ne_zero ha_inG), one_smul,
      S.mu_two_smul_one]
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem lemma_5_1_part1_levi_splitting_proved
    {F : Type*} [Field F] [CharZero F] {d₀ dV r : ℕ}
    (S : AmbientSpec F d₀ dV r) (H : SurjSubgroup S) :
    (∀ (uAb : Fin dV → F) (uTor : Fin r → F),
      (⟨1, S.one_inG, uAb, uTor⟩ : AmbGroupElem S) ∈ H.carrier →
      uAb ∈ H.Uab ∧ uTor ∈ H.Utor) ∧
    (∀ a (_ha : S.inG a), ∀ u ∈ H.Uab, (S.actV a).mulVec u ∈ H.Uab) ∧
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
        (rAb' - rAb ∈ H.Uab ∧ rTor' - rTor ∈ H.Utor))) := by
  have h2_ne : (2 : F) ≠ 0 := by norm_num
  have h3_ne : (3 : F) ≠ 0 := by norm_num
  obtain ⟨v₀, w₀, hh₀⟩ := H.surjG ((2 : F) • 1) S.two_smul_one_inG
  let h₀ : AmbGroupElem S := ⟨(2 : F) • 1, S.two_smul_one_inG, v₀, w₀⟩
  have hsplit : ∀ (uAb : Fin dV → F) (uTor : Fin r → F),
      (⟨1, S.one_inG, uAb, uTor⟩ : AmbGroupElem S) ∈ H.carrier →
      uAb ∈ H.Uab ∧ uTor ∈ H.Utor := by
    intro uAb uTor hu
    let u : AmbGroupElem S := ⟨1, S.one_inG, uAb, uTor⟩
    have hcomm_mem : (h₀.mul u).mul (u.mul h₀).inv ∈ H.carrier :=
      H.mul_mem (H.mul_mem hh₀ hu) (H.inv_mem (H.mul_mem hu hh₀))
    rw [commutator_with_dilation S v₀ w₀ u] at hcomm_mem
    simp only [u, S.actV_one, sub_self, Matrix.zero_mulVec, sub_zero, S.mu_one, zero_smul] at hcomm_mem
    have hdiff := H.mul_mem hcomm_mem (H.inv_mem hu)
    have hdiff_eq :
        ((⟨1, S.one_inG, uAb, (3 : F) • uTor⟩ : AmbGroupElem S).mul
          (⟨1, S.one_inG, uAb, uTor⟩ : AmbGroupElem S).inv) =
        ⟨1, S.one_inG, 0, (2 : F) • uTor⟩ := by
      ext i j
      · simp [AmbGroupElem.mul, AmbGroupElem.inv]
      · simp [AmbGroupElem.mul, AmbGroupElem.inv, S.actV_one]
      · simp only [AmbGroupElem.mul, AmbGroupElem.inv, S.mu_one, inv_one, one_smul,
          Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        ring
    rw [hdiff_eq] at hdiff
    have htor_mem : (⟨1, S.one_inG, 0, uTor⟩ : AmbGroupElem S) ∈ H.carrier := by
      have hs := H.unip_smul_mem (2 : F)⁻¹ 0 ((2 : F) • uTor) hdiff
      simpa [smul_smul, inv_mul_cancel₀ h2_ne] using hs
    have hab_mem : (⟨1, S.one_inG, uAb, 0⟩ : AmbGroupElem S) ∈ H.carrier := by
      have hd := H.mul_mem hu (H.inv_mem htor_mem)
      have hd_eq :
          ((⟨1, S.one_inG, uAb, uTor⟩ : AmbGroupElem S).mul
            (⟨1, S.one_inG, 0, uTor⟩ : AmbGroupElem S).inv) =
          ⟨1, S.one_inG, uAb, 0⟩ := by
        ext i j
        · simp [AmbGroupElem.mul, AmbGroupElem.inv]
        · simp [AmbGroupElem.mul, AmbGroupElem.inv, S.actV_one]
        · simp [AmbGroupElem.mul, AmbGroupElem.inv, S.mu_one]
      rw [hd_eq] at hd
      exact hd
    exact ⟨hab_mem, htor_mem⟩
  have hGinv : ∀ a (ha : S.inG a), ∀ u ∈ H.Uab, (S.actV a).mulVec u ∈ H.Uab := by
    intro a ha u hu
    obtain ⟨bAb, bTor, hg⟩ := H.surjG a ha
    let g : AmbGroupElem S := ⟨a, ha, bAb, bTor⟩
    let gu : AmbGroupElem S := ⟨1, S.one_inG, u, 0⟩
    have hconj : (g.mul gu).mul g.inv ∈ H.carrier :=
      H.mul_mem (H.mul_mem hg hu) (H.inv_mem hg)
    have hconj_eq : (g.mul gu).mul g.inv = ⟨1, S.one_inG, (S.actV a).mulVec u, 0⟩ := by
      ext i j
      · simp [AmbGroupElem.mul, AmbGroupElem.inv, g, gu,
          Matrix.mul_nonsing_inv a (S.isUnit_det_of_inG ha)]
      · simp only [AmbGroupElem.mul, AmbGroupElem.inv, g, gu, mul_one, Matrix.mulVec_neg,
          Matrix.mulVec_mulVec, actV_mul_inv' S ha, Matrix.one_mulVec, Pi.add_apply, Pi.neg_apply]
        ring
      · simp only [AmbGroupElem.mul, AmbGroupElem.inv, g, gu, mul_one, smul_zero, add_zero,
          smul_neg, smul_smul, mul_inv_cancel₀ (S.mu_ne_zero ha), one_smul, add_neg_cancel]
    rw [hconj_eq] at hconj
    exact hconj
  refine ⟨hsplit, hGinv, commutator_with_dilation S, ?_⟩
  let rAb : Fin dV → F := v₀
  let rTor : Fin r → F := (3 : F)⁻¹ • w₀
  have hchar : ∀ g : AmbGroupElem S,
      g ∈ H.carrier ↔
        (g.bAb - (S.actV g.a - 1).mulVec rAb ∈ H.Uab) ∧
        (g.bTor - (S.mu g.a - 1) • rTor ∈ H.Utor) := by
    intro g
    constructor
    · intro hg
      have hcm : (h₀.mul g).mul (g.mul h₀).inv ∈ H.carrier :=
        H.mul_mem (H.mul_mem hh₀ hg) (H.inv_mem (H.mul_mem hg hh₀))
      rw [commutator_with_dilation S v₀ w₀ g] at hcm
      obtain ⟨h1, h2⟩ := hsplit _ _ hcm
      refine ⟨h1, ?_⟩
      have h3eq : (3 : F)⁻¹ • ((3 : F) • g.bTor - (S.mu g.a - 1) • w₀) =
          g.bTor - (S.mu g.a - 1) • rTor := by
        ext j
        simp only [rTor, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        field_simp [h3_ne]
      rw [← h3eq]
      exact H.Utor.smul_mem (3 : F)⁻¹ h2
    · rintro ⟨h1, h2⟩
      obtain ⟨b'Ab, b'Tor, hg'⟩ := H.surjG g.a g.ha
      let g' : AmbGroupElem S := ⟨g.a, g.ha, b'Ab, b'Tor⟩
      have hcm' : (h₀.mul g').mul (g'.mul h₀).inv ∈ H.carrier :=
        H.mul_mem (H.mul_mem hh₀ hg') (H.inv_mem (H.mul_mem hg' hh₀))
      rw [commutator_with_dilation S v₀ w₀ g'] at hcm'
      obtain ⟨h1', h2'⟩ := hsplit _ _ hcm'
      have h2'_scaled : g'.bTor - (S.mu g.a - 1) • rTor ∈ H.Utor := by
        have h3eq : (3 : F)⁻¹ • ((3 : F) • g'.bTor - (S.mu g.a - 1) • w₀) =
            g'.bTor - (S.mu g.a - 1) • rTor := by
          ext j
          simp only [rTor, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          field_simp [h3_ne]
        rw [← h3eq]
        exact H.Utor.smul_mem (3 : F)⁻¹ h2'
      have hdAb : g.bAb - g'.bAb ∈ H.Uab := by
        have heq : g.bAb - g'.bAb =
            (g.bAb - (S.actV g.a - 1).mulVec rAb) - (g'.bAb - (S.actV g.a - 1).mulVec rAb) := by
          abel
        rw [heq]
        exact H.Uab.sub_mem h1 h1'
      have hdTor : g.bTor - g'.bTor ∈ H.Utor := by
        have heq : g.bTor - g'.bTor =
            (g.bTor - (S.mu g.a - 1) • rTor) - (g'.bTor - (S.mu g.a - 1) • rTor) := by
          abel
        rw [heq]
        exact H.Utor.sub_mem h2 h2'_scaled
      have hu_mem : (⟨1, S.one_inG, g.bAb - g'.bAb, g.bTor - g'.bTor⟩ : AmbGroupElem S) ∈ H.carrier := by
        have hm := H.mul_mem hdAb hdTor
        have hmeq :
            ((⟨1, S.one_inG, g.bAb - g'.bAb, 0⟩ : AmbGroupElem S).mul
              (⟨1, S.one_inG, 0, g.bTor - g'.bTor⟩ : AmbGroupElem S)) =
            ⟨1, S.one_inG, g.bAb - g'.bAb, g.bTor - g'.bTor⟩ := by
          ext <;> simp [AmbGroupElem.mul, S.actV_one, S.mu_one]
        rw [hmeq] at hm
        exact hm
      have hprod := H.mul_mem hu_mem hg'
      have hpeq :
          ((⟨1, S.one_inG, g.bAb - g'.bAb, g.bTor - g'.bTor⟩ : AmbGroupElem S).mul g') = g := by
        ext <;> simp [AmbGroupElem.mul, g', S.actV_one, S.mu_one]
      rw [hpeq] at hprod
      exact hprod
  refine ⟨rAb, rTor, hchar, ?_⟩
  intro rAb' rTor' hchar'
  have h0_1 := (hchar h₀).mp hh₀
  have h0_2 := (hchar' h₀).mp hh₀
  have hact_sub : S.actV h₀.a - 1 = 1 := by
    simp only [h₀, map_smul, S.actV_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs <;> ring
  have hmu_sub : S.mu h₀.a - 1 = 3 := by
    simp only [h₀, S.mu_two_smul_one]
    norm_num
  rw [hact_sub, Matrix.one_mulVec, hmu_sub] at h0_1 h0_2
  constructor
  · have heq : rAb' - rAb = (h₀.bAb - rAb) - (h₀.bAb - rAb') := by abel
    rw [heq]
    exact H.Uab.sub_mem h0_1.1 h0_2.1
  · have h3sub : (3 : F) • (rTor' - rTor) ∈ H.Utor := by
      have heq : (3 : F) • (rTor' - rTor) = (h₀.bTor - (3 : F) • rTor) - (h₀.bTor - (3 : F) • rTor') := by
        ext j; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      rw [heq]
      exact H.Utor.sub_mem h0_1.2 h0_2.2
    have hsc := H.Utor.smul_mem (3 : F)⁻¹ h3sub
    simpa [smul_smul, inv_mul_cancel₀ h3_ne] using hsc

/-! ### Part 2: Degree-1 Affine-Linear Shear and Uniform Hilbert--Samuel Lower Bound -/

private lemma psiShear_comp_neg {F : Type*} [Field F] {d₀ dV r : ℕ}
    (S : AmbientSpec F d₀ dV r) (rAb : Fin dV → F) (rTor : Fin r → F)
    (u : AmbientPoint F d₀ dV r) :
    psiShear S rAb rTor (psiShear S (-rAb) (-rTor) u) = u := by
  ext <;> simp [psiShear, Matrix.mulVec_neg, smul_neg]

private lemma evalAmbient_psiShearPoly {F : Type*} [Field F] {d₀ dV r : ℕ}
    (S : AmbientSpec F d₀ dV r) (rAb : Fin dV → F) (rTor : Fin r → F)
    (u : AmbientPoint F d₀ dV r) (p : MvPolynomial (AmbCoord d₀ dV r) F) :
    evalAmbient u (psiShearPoly S rAb rTor p) = evalAmbient (psiShear S rAb rTor u) p := by
  have hcomp : (evalAmbient u).comp (psiShearPoly S rAb rTor) =
      evalAmbient (psiShear S rAb rTor u) := by
    apply MvPolynomial.algHom_ext
    intro c
    simp only [AlgHom.comp_apply, psiShearPoly, evalAmbient, MvPolynomial.aeval_X]
    rcases c with ⟨i, j⟩ | ⟨⟨⟩ | (k | l)⟩
    · simp [psiShearCoord, AmbCoord.aIdx, AmbientPoint.coordVal, psiShear]
    · simp [psiShearCoord, AmbCoord.muIdx, AmbientPoint.coordVal, psiShear]
    · simp only [psiShearCoord, AmbCoord.aIdx, AmbCoord.bAbIdx, map_add, map_sub, map_sum,
        map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_self,
        RingHom.id_apply, AmbientPoint.coordVal, psiShear, Pi.sub_apply]
      have hdecomp : u.a = ∑ i' : Fin d₀, ∑ j' : Fin d₀, u.a i' j' • Matrix.single i' j' (1 : F) := by
        ext a b
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'; simp [hb']
          · intro h; exact absurd (Finset.mem_univ b) h
        · intro a' _ ha'
          apply Finset.sum_eq_zero
          intro b' _
          simp [ha']
        · intro h; exact absurd (Finset.mem_univ a) h
      have hact : ((S.actV u.a - 1).mulVec rAb) k =
          (∑ i' : Fin d₀, ∑ j' : Fin d₀,
            ((S.actV (Matrix.single i' j' (1 : F))).mulVec rAb) k * u.a i' j') - rAb k := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
        congr 1
        conv_lhs => rw [hdecomp]
        rw [map_sum]
        simp only [map_sum, map_smul, Matrix.sum_mulVec, Matrix.smul_mulVec,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hact]
      ring
    · simp only [psiShearCoord, AmbCoord.muIdx, AmbCoord.bTorIdx, map_sub, map_mul, map_one,
        MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
        AmbientPoint.coordVal, psiShear, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  exact AlgHom.congr_fun hcomp p

private lemma psiShearPoly_comp_neg {F : Type*} [Field F] {d₀ dV r : ℕ}
    (S : AmbientSpec F d₀ dV r) (rAb : Fin dV → F) (rTor : Fin r → F)
    (p : MvPolynomial (AmbCoord d₀ dV r) F) :
    psiShearPoly S (-rAb) (-rTor) (psiShearPoly S rAb rTor p) = p := by
  have hcomp : (psiShearPoly S (-rAb) (-rTor)).comp (psiShearPoly S rAb rTor) = AlgHom.id F _ := by
    apply MvPolynomial.algHom_ext
    intro c
    simp only [AlgHom.comp_apply, AlgHom.id_apply, psiShearPoly, MvPolynomial.aeval_X]
    rcases c with ⟨i, j⟩ | ⟨⟨⟩ | (k | l)⟩
    · simp [psiShearCoord, AmbCoord.aIdx]
    · simp [psiShearCoord, AmbCoord.muIdx]
    · simp only [psiShearCoord, AmbCoord.aIdx, AmbCoord.bAbIdx, map_add, map_sub, map_sum,
        map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        Matrix.mulVec_neg, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]
      ring
    · simp only [psiShearCoord, AmbCoord.muIdx, AmbCoord.bTorIdx, map_sub, map_mul, map_one,
        MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        Pi.neg_apply, map_neg]
      ring
  exact AlgHom.congr_fun hcomp p

private lemma totalDegree_psiShearCoord_le_one {F : Type*} [Field F] {d₀ dV r : ℕ}
    (S : AmbientSpec F d₀ dV r) (rAb : Fin dV → F) (rTor : Fin r → F)
    (c : AmbCoord d₀ dV r) :
    (psiShearCoord S rAb rTor c).totalDegree ≤ 1 := by
  rcases c with ⟨i, j⟩ | ⟨⟨⟩ | (k | l)⟩
  · exact le_of_eq (MvPolynomial.totalDegree_X _)
  · exact le_of_eq (MvPolynomial.totalDegree_X _)
  · simp only [psiShearCoord]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
    refine le_trans (MvPolynomial.totalDegree_sub _ _)
      (max_le (le_of_eq (MvPolynomial.totalDegree_X _)) ?_)
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i' _ => ?_)
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun j' _ => ?_)
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  · simp only [psiShearCoord]
    refine le_trans (MvPolynomial.totalDegree_sub _ _)
      (max_le (le_of_eq (MvPolynomial.totalDegree_X _)) ?_)
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact le_trans (MvPolynomial.totalDegree_sub _ _)
      (max_le (le_of_eq (MvPolynomial.totalDegree_X _)) (by simp))

private lemma totalDegree_psiShearPoly_le {F : Type*} [Field F] {d₀ dV r : ℕ}
    (S : AmbientSpec F d₀ dV r) (rAb : Fin dV → F) (rTor : Fin r → F)
    (p : MvPolynomial (AmbCoord d₀ dV r) F) :
    (psiShearPoly S rAb rTor p).totalDegree ≤ p.totalDegree := by
  rw [psiShearPoly]
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun m hm => ?_)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hprod : (m.prod fun c e => psiShearCoord S rAb rTor c ^ e).totalDegree ≤
      m.sum fun _ e => e := by
    rw [Finsupp.prod, Finsupp.sum]
    refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
    refine Finset.sum_le_sum fun c _ => ?_
    calc
      (psiShearCoord S rAb rTor c ^ m c).totalDegree
          ≤ m c * (psiShearCoord S rAb rTor c).totalDegree :=
        MvPolynomial.totalDegree_pow _ _
      _ ≤ m c * 1 := Nat.mul_le_mul_left _ (totalDegree_psiShearCoord_le_one S rAb rTor c)
      _ = m c := mul_one _
  exact le_trans hprod (MvPolynomial.le_totalDegree hm)

private lemma hockey_stick_choose (m k : ℕ) :
    ∑ j ∈ Finset.range (m + 1), Nat.choose (j + k) k = Nat.choose (m + k + 1) (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : m + 1 + k = m + k + 1 := by omega
    rw [h1, add_comm, ← Nat.choose_succ_succ]

private lemma pow_le_factorial_mul_choose (m k : ℕ) :
    (m + 1) ^ k ≤ k.factorial * Nat.choose (m + k) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsucc : Nat.choose (m + k + 1) (k + 1) * (k + 1) =
        Nat.choose (m + k + 1) k * (m + 1) := by
      have h := Nat.choose_succ_right_eq (m + k + 1) k
      have hsub : m + k + 1 - k = m + 1 := by omega
      rwa [hsub] at h
    have hmono : Nat.choose (m + k) k ≤ Nat.choose (m + k + 1) k :=
      Nat.choose_le_choose k (Nat.le_succ _)
    calc
      (m + 1) ^ (k + 1) = (m + 1) * (m + 1) ^ k := pow_succ' _ _
      _ ≤ (m + 1) * (k.factorial * Nat.choose (m + k) k) := Nat.mul_le_mul_left _ ih
      _ ≤ (m + 1) * (k.factorial * Nat.choose (m + k + 1) k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmono)
      _ = k.factorial * (Nat.choose (m + k + 1) k * (m + 1)) := by ring
      _ = k.factorial * (Nat.choose (m + k + 1) (k + 1) * (k + 1)) := by rw [← hsucc]
      _ = (k + 1).factorial * Nat.choose (m + (k + 1)) (k + 1) := by
        rw [Nat.factorial_succ, ← Nat.add_assoc]; ring

theorem lemma_5_1_part2_shear_and_hilbert_bound_proved :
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
              (Nat.choose (j + uH - 1) (uH - 1) : ℝ) * (HB.dimBase (d - j) : ℝ))) := by
  constructor
  · intro F _ _ d₀ dV r S H rAb rTor hchar
    have hinv1 : ∀ u, psiShear S rAb rTor (psiShear S (-rAb) (-rTor) u) = u :=
      psiShear_comp_neg S rAb rTor
    have hinv2 : ∀ u, psiShear S (-rAb) (-rTor) (psiShear S rAb rTor u) = u := by
      intro u
      simpa using psiShear_comp_neg S (-rAb) (-rTor) u
    have himg : psiShear S rAb rTor '' H.ambientSet = splitSemidirectSet S H.Uab H.Utor := by
      ext v
      constructor
      · rintro ⟨u, ⟨g, hg, rfl⟩, rfl⟩
        obtain ⟨h1, h2⟩ := (hchar g).mp hg
        exact ⟨g.ha, rfl, h1, h2⟩
      · rintro ⟨ha, hmu, h1, h2⟩
        let g : AmbGroupElem S :=
          ⟨v.a, ha, v.bAb + (S.actV v.a - 1).mulVec rAb, v.bTor + (S.mu v.a - 1) • rTor⟩
        have hg : g ∈ H.carrier := (hchar g).mpr ⟨by simpa [g] using h1, by simpa [g] using h2⟩
        refine ⟨g.toAmbient, ⟨g, hg, rfl⟩, ?_⟩
        ext <;> simp [psiShear, AmbGroupElem.toAmbient, g, hmu]
    refine ⟨hinv1, hinv2, himg, ?_⟩
    intro d
    let fwd : AdPoly F d₀ dV r d →ₗ[F] AdPoly F d₀ dV r d :=
      { toFun := fun p => ⟨psiShearPoly S rAb rTor p.1,
          le_trans (totalDegree_psiShearPoly_le S rAb rTor p.1) p.2⟩
        map_add' := fun p q => by ext; simp [map_add]
        map_smul' := fun c p => by ext; simp [map_smul] }
    let bwd : AdPoly F d₀ dV r d →ₗ[F] AdPoly F d₀ dV r d :=
      { toFun := fun p => ⟨psiShearPoly S (-rAb) (-rTor) p.1,
          le_trans (totalDegree_psiShearPoly_le S (-rAb) (-rTor) p.1) p.2⟩
        map_add' := fun p q => by ext; simp [map_add]
        map_smul' := fun c p => by ext; simp [map_smul] }
    let eAd : AdPoly F d₀ dV r d ≃ₗ[F] AdPoly F d₀ dV r d :=
      LinearEquiv.ofLinearMap fwd bwd
        (LinearMap.ext fun p => Subtype.ext (by
          have := psiShearPoly_comp_neg S (-rAb) (-rTor) p.1
          simpa [fwd, bwd] using this))
        (LinearMap.ext fun p => Subtype.ext (psiShearPoly_comp_neg S rAb rTor p.1))
    have hmap_van :
        (vanishingSpace d (splitSemidirectSet S H.Uab H.Utor)).map eAd.toLinearMap =
          vanishingSpace d H.ambientSet := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩ u hu
        change evalAmbient u (psiShearPoly S rAb rTor p.1) = 0
        rw [evalAmbient_psiShearPoly]
        apply hp
        rw [← himg]
        exact ⟨u, hu, rfl⟩
      · intro hq
        refine ⟨eAd.symm q, ?_, eAd.apply_symm_apply q⟩
        intro v hv
        rw [← himg] at hv
        rcases hv with ⟨u, hu, rfl⟩
        change evalAmbient (psiShear S rAb rTor u) (psiShearPoly S (-rAb) (-rTor) q.1) = 0
        rw [evalAmbient_psiShearPoly, hinv2]
        exact hq u hu
    let eQ : QuotientPoly F d (splitSemidirectSet S H.Uab H.Utor) ≃ₗ[F]
        QuotientPoly F d H.ambientSet :=
      Submodule.Quotient.equiv _ _ eAd hmap_van
    exact ⟨⟨eQ⟩, (LinearEquiv.finrank_eq eQ).symm⟩
  · intro dG HB uMax
    let c₀ : ℝ := HB.cG / ((2 : ℝ) ^ (dG + uMax) * (uMax.factorial : ℝ))
    have hfac_pos : (0 : ℝ) < (uMax.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos uMax
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (dG + uMax) := by positivity
    have hc₀_pos : 0 < c₀ := div_pos HB.hcG_pos (mul_pos hpow_pos hfac_pos)
    refine ⟨c₀, hc₀_pos, ?_⟩
    intro uH d huH hd
    have hd_pos : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    constructor
    · intro hu0
      have hden_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (dG + uMax) * (uMax.factorial : ℝ) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (dG + uMax) := one_le_pow₀ (by norm_num)
        have h2 : (1 : ℝ) ≤ (uMax.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos uMax
        nlinarith
      have hc₀_le : c₀ ≤ HB.cG := by
        exact div_le_self HB.hcG_pos.le hden_ge
      calc
        c₀ * (d : ℝ) ^ dG ≤ HB.cG * (d : ℝ) ^ dG :=
          mul_le_mul_of_nonneg_right hc₀_le (pow_nonneg hd_pos dG)
        _ ≤ HB.cG * ((d + 1 : ℕ) : ℝ) ^ dG := by
          apply mul_le_mul_of_nonneg_left _ HB.hcG_pos.le
          exact pow_le_pow_left₀ hd_pos (by exact_mod_cast Nat.le_succ d) dG
        _ ≤ (HB.dimBase d : ℝ) := HB.lower_bound d
    · intro huH_pos
      let m := d / 2
      have hm_le : m ≤ d := Nat.div_le_self d 2
      have hsub : Finset.range (m + 1) ⊆ Finset.range (d + 1) :=
        Finset.range_mono (Nat.succ_le_succ hm_le)
      have hterm_nonneg : ∀ j ∈ Finset.range (d + 1),
          (0 : ℝ) ≤ (Nat.choose (j + uH - 1) (uH - 1) : ℝ) * (HB.dimBase (d - j) : ℝ) := by
        intro j _
        positivity
      have hstep1 :
          ∑ j ∈ Finset.range (m + 1),
              (Nat.choose (j + uH - 1) (uH - 1) : ℝ) * (HB.dimBase (d - j) : ℝ) ≤
          ∑ j ∈ Finset.range (d + 1),
              (Nat.choose (j + uH - 1) (uH - 1) : ℝ) * (HB.dimBase (d - j) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hterm_nonneg j hj)
      have hstep2 :
          HB.cG * ((d : ℝ) / 2) ^ dG *
            (∑ j ∈ Finset.range (m + 1), (Nat.choose (j + uH - 1) (uH - 1) : ℝ)) ≤
          ∑ j ∈ Finset.range (m + 1),
            (Nat.choose (j + uH - 1) (uH - 1) : ℝ) * (HB.dimBase (d - j) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hdj : (d : ℝ) / 2 ≤ ((d - j + 1 : ℕ) : ℝ) := by
          have hnat : d ≤ 2 * (d - j + 1) := by omega
          have hreal : (d : ℝ) ≤ 2 * ((d - j + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
        have hpow : ((d : ℝ) / 2) ^ dG ≤ ((d - j + 1 : ℕ) : ℝ) ^ dG :=
          pow_le_pow_left₀ (by positivity) hdj dG
        have hbase : HB.cG * ((d : ℝ) / 2) ^ dG ≤ (HB.dimBase (d - j) : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left hpow HB.hcG_pos.le) (HB.lower_bound (d - j))
        calc
          HB.cG * ((d : ℝ) / 2) ^ dG * (Nat.choose (j + uH - 1) (uH - 1) : ℝ)
              = (Nat.choose (j + uH - 1) (uH - 1) : ℝ) * (HB.cG * ((d : ℝ) / 2) ^ dG) := mul_comm _ _
          _ ≤ (Nat.choose (j + uH - 1) (uH - 1) : ℝ) * (HB.dimBase (d - j) : ℝ) :=
            mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg _)
      have hhockey :
          (∑ j ∈ Finset.range (m + 1), (Nat.choose (j + uH - 1) (uH - 1) : ℝ)) =
            (Nat.choose (m + uH) uH : ℝ) := by
        have hnat : ∑ j ∈ Finset.range (m + 1), Nat.choose (j + (uH - 1)) (uH - 1) =
            Nat.choose (m + (uH - 1) + 1) ((uH - 1) + 1) := hockey_stick_choose m (uH - 1)
        have hu1 : (uH - 1) + 1 = uH := Nat.sub_add_cancel huH_pos
        have hm1 : m + (uH - 1) + 1 = m + uH := by omega
        rw [hu1, hm1] at hnat
        have hcast : (∑ j ∈ Finset.range (m + 1), (Nat.choose (j + uH - 1) (uH - 1) : ℝ)) =
            ((∑ j ∈ Finset.range (m + 1), Nat.choose (j + (uH - 1)) (uH - 1) : ℕ) : ℝ) := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsub_eq : j + uH - 1 = j + (uH - 1) := by omega
          rw [hsub_eq]
        rw [hcast, hnat]
      have hchoose_lb : ((d : ℝ) / 2) ^ uH / (uMax.factorial : ℝ) ≤ (Nat.choose (m + uH) uH : ℝ) := by
        have hm_half : (d : ℝ) / 2 ≤ ((m + 1 : ℕ) : ℝ) := by
          have hnat : d ≤ 2 * (m + 1) := by omega
          have hreal : (d : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
        have hpow_m : ((d : ℝ) / 2) ^ uH ≤ ((m + 1 : ℕ) : ℝ) ^ uH :=
          pow_le_pow_left₀ (by positivity) hm_half uH
        have hfact_nat : (m + 1) ^ uH ≤ uH.factorial * Nat.choose (m + uH) uH :=
          pow_le_factorial_mul_choose m uH
        have hfact_real : ((m + 1 : ℕ) : ℝ) ^ uH ≤ (uH.factorial : ℝ) * (Nat.choose (m + uH) uH : ℝ) := by
          exact_mod_cast hfact_nat
        have hfac_mono : (uH.factorial : ℝ) ≤ (uMax.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le huH
        have h1 : ((d : ℝ) / 2) ^ uH ≤ (uMax.factorial : ℝ) * (Nat.choose (m + uH) uH : ℝ) :=
          le_trans hpow_m (le_trans hfact_real
            (mul_le_mul_of_nonneg_right hfac_mono (Nat.cast_nonneg _)))
        exact (div_le_iff₀ hfac_pos).mpr (by linarith)
      have hpow_mono : (2 : ℝ) ^ (dG + uH) ≤ (2 : ℝ) ^ (dG + uMax) :=
        pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left huH dG)
      have hmain : c₀ * (d : ℝ) ^ (dG + uH) ≤
          HB.cG * ((d : ℝ) / 2) ^ dG * ((d : ℝ) / 2) ^ uH / (uMax.factorial : ℝ) := by
        have hrew : HB.cG * ((d : ℝ) / 2) ^ dG * ((d : ℝ) / 2) ^ uH / (uMax.factorial : ℝ) =
            (HB.cG / ((2 : ℝ) ^ (dG + uH) * (uMax.factorial : ℝ))) * (d : ℝ) ^ (dG + uH) := by
          rw [div_pow, div_pow, pow_add, pow_add]
          ring
        rw [hrew]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hd_pos _)
        exact div_le_div_of_nonneg_left HB.hcG_pos.le
          (mul_pos (by positivity) hfac_pos)
          (mul_le_mul_of_nonneg_right hpow_mono hfac_pos.le)
      calc
        c₀ * (d : ℝ) ^ (dG + uH)
            ≤ HB.cG * ((d : ℝ) / 2) ^ dG * (((d : ℝ) / 2) ^ uH / (uMax.factorial : ℝ)) := by
              simpa [mul_div_assoc] using hmain
        _ ≤ HB.cG * ((d : ℝ) / 2) ^ dG * (Nat.choose (m + uH) uH : ℝ) :=
          mul_le_mul_of_nonneg_left hchoose_lb
            (mul_nonneg HB.hcG_pos.le (pow_nonneg (div_nonneg hd_pos (by norm_num)) dG))
        _ = HB.cG * ((d : ℝ) / 2) ^ dG *
            (∑ j ∈ Finset.range (m + 1), (Nat.choose (j + uH - 1) (uH - 1) : ℝ)) := by
          rw [hhockey]
        _ ≤ ∑ j ∈ Finset.range (m + 1),
            (Nat.choose (j + uH - 1) (uH - 1) : ℝ) * (HB.dimBase (d - j) : ℝ) := hstep2
        _ ≤ ∑ j ∈ Finset.range (d + 1),
            (Nat.choose (j + uH - 1) (uH - 1) : ℝ) * (HB.dimBase (d - j) : ℝ) := hstep1

/-! ### Part 3: Local Ideal Generation Pullback -/

theorem lemma_5_1_part3_local_ideal_pullback_proved
    {R : Type*} [CommRing R] (φ : R ≃+* R) (G_set : Set R) :
    Ideal.span (φ '' G_set) = (Ideal.span G_set).map φ.toRingHom :=
  (Ideal.map_span φ.toRingHom G_set).symm

end UniformSubgroupTransfer
end
