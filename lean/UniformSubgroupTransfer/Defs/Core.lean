/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Uniform Subgroup Transfer for Periods of Abelian Varieties and Elliptic Curves.

Core definitions: ambient split group M_amb, independent block group G_tilde,
left-translation action on polynomial systems A_d = F[M]_{<= d}, degree-1
affine-linear Levi shear psi_{r0} (on points and on F[M]), Legendre transvections,
signed binary-doubling size function sz(Q), Zariski constructibility, and
explicit provenance-separated numerical / algebraic input structures.
-/
module
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

namespace UniformSubgroupTransfer

/-! ## 1. Ambient Split Group `M_amb` and Independent Block Group `G_tilde` (§3.1) -/

/-- Specification of the base reductive group `G ⊆ GL(V₀)`, the `G`-representation
`a ↦ a_V` on `V` (linear in `a ∈ End(V₀)`, multiplicative on `G`), and the
quadratic similitude `μ : End(V₀) → F` (with `μ(2 I) = 4`, capturing both
Setting I with `G = MT(A) ⊆ GSp(V₀, ψ)` and Setting II with `G = GL₂`, `μ = det`,
including the empty-path boundary case `dV = 0, r = 0` of Remark 1.2). -/
structure AmbientSpec (F : Type*) [Field F] (d₀ dV r : ℕ) where
  /-- Membership predicate for `G(F) ⊆ GL(d₀, F)`. -/
  inG : Matrix (Fin d₀) (Fin d₀) F → Prop
  /-- Invertibility of every element of `G(F)`. -/
  isUnit_det_of_inG : ∀ {a}, inG a → IsUnit a.det
  /-- Identity belongs to `G(F)`. -/
  one_inG : inG 1
  /-- Closure under matrix multiplication. -/
  mul_inG : ∀ {a a'}, inG a → inG a' → inG (a * a')
  /-- Closure under matrix inverse. -/
  inv_inG : ∀ {a}, inG a → inG a⁻¹
  /-- Central weight dilation `z₀ = 2 I_{V₀}` lies in `Z(G(F))` (§1.1, §4.2, §5.1). -/
  two_smul_one_inG : inG ((2 : F) • (1 : Matrix (Fin d₀) (Fin d₀) F))
  /-- Linear extension `a ↦ a_V : End(V₀) →ₗ[F] End(V)` (§3.1). -/
  actV : Matrix (Fin d₀) (Fin d₀) F →ₗ[F] Matrix (Fin dV) (Fin dV) F
  /-- `actV` sends `I_{V₀}` to `I_V`. -/
  actV_one : actV 1 = 1
  /-- `actV` is multiplicative on `G(F)`. -/
  actV_mul : ∀ {a a'}, inG a → inG a' → actV (a * a') = actV a * actV a'
  /-- Polarization similitude `μ : End(V₀) → F` (quadratic in `a`, e.g. `ψ(a u₀, a v₀)` or `det`). -/
  mu : Matrix (Fin d₀) (Fin d₀) F → F
  /-- `μ(I_{V₀}) = 1`. -/
  mu_one : mu 1 = 1
  /-- `μ` is multiplicative on `G(F)`. -/
  mu_mul : ∀ {a a'}, inG a → inG a' → mu (a * a') = mu a * mu a'
  /-- `μ(a) ≠ 0` on `G(F)`. -/
  mu_ne_zero : ∀ {a}, inG a → mu a ≠ 0
  /-- Weight-2 scaling on the central dilation: `μ(2 I_{V₀}) = 4` (§4.2, §5.1). -/
  mu_two_smul_one : mu ((2 : F) • (1 : Matrix (Fin d₀) (Fin d₀) F)) = 4

/-- Point of the ambient affine space `M = End(V₀) × A¹_μ × V × A^r` (§3.1 eq. (1)). -/
@[ext]
structure AmbientPoint (F : Type*) (d₀ dV r : ℕ) where
  a : Matrix (Fin d₀) (Fin d₀) F
  mMu : F
  bAb : Fin dV → F
  bTor : Fin r → F

/-- Identity point `1 = (I_{V₀}, 1, 0, 0) ∈ M` (§3.1). -/
def AmbientPoint.onePoint {F : Type*} [Ring F] {d₀ dV r : ℕ} : AmbientPoint F d₀ dV r :=
  ⟨1, 1, 0, 0⟩

/-- Element of the split ambient algebraic group `M_amb(F) = G(F) ⋉ (V ⊕ F^r)` (§3.1). -/
@[ext]
structure AmbGroupElem {F : Type*} [Field F] {d₀ dV r : ℕ}
    (S : AmbientSpec F d₀ dV r) where
  a : Matrix (Fin d₀) (Fin d₀) F
  ha : S.inG a
  bAb : Fin dV → F
  bTor : Fin r → F

/-- Embedding of `M_amb(F)` into the ambient affine space `M` via `m_μ = μ(a)` (§3.1 eq. (1)). -/
def AmbGroupElem.toAmbient {F : Type*} [Field F] {d₀ dV r : ℕ}
    {S : AmbientSpec F d₀ dV r} (g : AmbGroupElem S) : AmbientPoint F d₀ dV r :=
  ⟨g.a, S.mu g.a, g.bAb, g.bTor⟩

/-- Element of the independent block group
`G_tilde(F) = (GL(V₀) × GL(V) × G_m) ⋉ (V ⊕ G_a^r)` (§3.1 eq. (2)). -/
@[ext]
structure IndepBlockElem (F : Type*) [Field F] (d₀ dV r : ℕ) where
  a : Matrix (Fin d₀) (Fin d₀) F
  ha : IsUnit a.det
  aV : Matrix (Fin dV) (Fin dV) F
  haV : IsUnit aV.det
  lam : F
  hlam : lam ≠ 0
  bAb : Fin dV → F
  bTor : Fin r → F

/-- Left action of `G_tilde(F)` on the ambient affine space `M`:
`(a', a'_V, λ'; b'_ab, b'_tor) · (a, m_μ, b_ab, b_tor) =
 (a' a, λ' m_μ, b'_ab + a'_V b_ab, b'_tor + λ' b_tor)` (§3.3 Prop 3.3(1)). -/
def IndepBlockElem.actAmbient {F : Type*} [Field F] {d₀ dV r : ℕ}
    (g : IndepBlockElem F d₀ dV r) (u : AmbientPoint F d₀ dV r) :
    AmbientPoint F d₀ dV r :=
  ⟨g.a * u.a, g.lam * u.mMu, g.bAb + g.aV.mulVec u.bAb, g.bTor + g.lam • u.bTor⟩

/-- Multiplication in `G_tilde(F)`. -/
def IndepBlockElem.mul {F : Type*} [Field F] {d₀ dV r : ℕ}
    (g₁ g₂ : IndepBlockElem F d₀ dV r) : IndepBlockElem F d₀ dV r where
  a := g₁.a * g₂.a
  ha := by rw [Matrix.det_mul]; exact g₁.ha.mul g₂.ha
  aV := g₁.aV * g₂.aV
  haV := by rw [Matrix.det_mul]; exact g₁.haV.mul g₂.haV
  lam := g₁.lam * g₂.lam
  hlam := mul_ne_zero g₁.hlam g₂.hlam
  bAb := g₁.bAb + g₁.aV.mulVec g₂.bAb
  bTor := g₁.bTor + g₁.lam • g₂.bTor

/-- Identity in `G_tilde(F)`. -/
def IndepBlockElem.one {F : Type*} [Field F] {d₀ dV r : ℕ} :
    IndepBlockElem F d₀ dV r where
  a := 1
  ha := by simp
  aV := 1
  haV := by simp
  lam := 1
  hlam := one_ne_zero
  bAb := 0
  bTor := 0

/-- Inverse in `G_tilde(F)`. -/
noncomputable def IndepBlockElem.inv {F : Type*} [Field F] {d₀ dV r : ℕ}
    (g : IndepBlockElem F d₀ dV r) : IndepBlockElem F d₀ dV r where
  a := g.a⁻¹
  ha := by
    rw [Matrix.det_nonsing_inv]
    exact g.ha.ringInverse
  aV := g.aV⁻¹
  haV := by
    rw [Matrix.det_nonsing_inv]
    exact g.haV.ringInverse
  lam := g.lam⁻¹
  hlam := inv_ne_zero g.hlam
  bAb := -(g.aV⁻¹.mulVec g.bAb)
  bTor := -(g.lam⁻¹ • g.bTor)

/-- Multiplication in `M_amb(F)` (§3.1). -/
def AmbGroupElem.mul {F : Type*} [Field F] {d₀ dV r : ℕ}
    {S : AmbientSpec F d₀ dV r} (g₁ g₂ : AmbGroupElem S) : AmbGroupElem S where
  a := g₁.a * g₂.a
  ha := S.mul_inG g₁.ha g₂.ha
  bAb := g₁.bAb + (S.actV g₁.a).mulVec g₂.bAb
  bTor := g₁.bTor + (S.mu g₁.a) • g₂.bTor

/-- Identity in `M_amb(F)` (§3.1). -/
def AmbGroupElem.one {F : Type*} [Field F] {d₀ dV r : ℕ}
    {S : AmbientSpec F d₀ dV r} : AmbGroupElem S where
  a := 1
  ha := S.one_inG
  bAb := 0
  bTor := 0

/-- Inverse in `M_amb(F)` (§3.1). -/
noncomputable def AmbGroupElem.inv {F : Type*} [Field F] {d₀ dV r : ℕ}
    {S : AmbientSpec F d₀ dV r} (g : AmbGroupElem S) : AmbGroupElem S where
  a := g.a⁻¹
  ha := S.inv_inG g.ha
  bAb := -((S.actV g.a⁻¹).mulVec g.bAb)
  bTor := -((S.mu g.a)⁻¹ • g.bTor)

/-- Canonical embedding `M_amb(F) ↪ G_tilde(F)` sending
`(a, b_ab, b_tor) ↦ (a, a_V, μ(a); b_ab, b_tor)` (§3.1). -/
def AmbGroupElem.toIndepBlock {F : Type*} [Field F] {d₀ dV r : ℕ}
    {S : AmbientSpec F d₀ dV r} (g : AmbGroupElem S) : IndepBlockElem F d₀ dV r where
  a := g.a
  ha := S.isUnit_det_of_inG g.ha
  aV := S.actV g.a
  haV := by
    have hmul : S.actV g.a * S.actV g.a⁻¹ = 1 := by
      rw [← S.actV_mul g.ha (S.inv_inG g.ha),
        Matrix.mul_nonsing_inv g.a (S.isUnit_det_of_inG g.ha), S.actV_one]
    have hdet : (S.actV g.a).det * (S.actV g.a⁻¹).det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact IsUnit.of_mul_eq_one _ hdet
  lam := S.mu g.a
  hlam := S.mu_ne_zero g.ha
  bAb := g.bAb
  bTor := g.bTor

/-! ## 2. Polynomial Coordinate Ring `F[M]` and Unrestricted Systems `A_d` (§3.3, §5.1) -/

/-- Index type for the affine coordinates `(a_{ij}, m_μ, b_{ab,k}, b_{tor,l})` of `M`. -/
abbrev AmbCoord (d₀ dV r : ℕ) :=
  (Fin d₀ × Fin d₀) ⊕ Unit ⊕ Fin dV ⊕ Fin r

/-- Coordinate projection constructors for `AmbCoord`. -/
def AmbCoord.aIdx {d₀ dV r : ℕ} (i j : Fin d₀) : AmbCoord d₀ dV r := Sum.inl (i, j)
def AmbCoord.muIdx {d₀ dV r : ℕ} : AmbCoord d₀ dV r := Sum.inr (Sum.inl ())
def AmbCoord.bAbIdx {d₀ dV r : ℕ} (k : Fin dV) : AmbCoord d₀ dV r := Sum.inr (Sum.inr (Sum.inl k))
def AmbCoord.bTorIdx {d₀ dV r : ℕ} (l : Fin r) : AmbCoord d₀ dV r := Sum.inr (Sum.inr (Sum.inr l))

/-- Coordinate evaluation of an `AmbientPoint` on `AmbCoord`. -/
def AmbientPoint.coordVal {F : Type*} {d₀ dV r : ℕ}
    (u : AmbientPoint F d₀ dV r) : AmbCoord d₀ dV r → F
  | Sum.inl (i, j) => u.a i j
  | Sum.inr (Sum.inl ()) => u.mMu
  | Sum.inr (Sum.inr (Sum.inl k)) => u.bAb k
  | Sum.inr (Sum.inr (Sum.inr l)) => u.bTor l

/-- Evaluation of a polynomial `p ∈ F[M]` at a point `u ∈ M`. -/
noncomputable def evalAmbient {F : Type*} [CommSemiring F] {d₀ dV r : ℕ}
    (u : AmbientPoint F d₀ dV r) : MvPolynomial (AmbCoord d₀ dV r) F →ₐ[F] F :=
  MvPolynomial.aeval u.coordVal

/-- Evaluation functional `e₀ : F[M] → F`, `p ↦ p(I_{V₀}, 1, 0, 0)` (§3.3 Prop 3.3(4)). -/
noncomputable def evalAtOne {F : Type*} [CommRing F] {d₀ dV r : ℕ} :
    MvPolynomial (AmbCoord d₀ dV r) F →ₐ[F] F :=
  evalAmbient AmbientPoint.onePoint

/-- Unrestricted degree-`≤ d` polynomial space `A_{d,F} = F[M]_{≤ d}` (§3.3, §5.1). -/
noncomputable def AdPoly (F : Type*) [CommRing F] (d₀ dV r d : ℕ) :
    Submodule F (MvPolynomial (AmbCoord d₀ dV r) F) where
  carrier := {p | p.totalDegree ≤ d}
  add_mem' := fun ha hb => le_trans (MvPolynomial.totalDegree_add _ _) (max_le ha hb)
  zero_mem' := by simp
  smul_mem' := fun c _ hp => le_trans (MvPolynomial.totalDegree_smul_le c _) hp

/-- Left-translation action `(ρ(g) p)(u) = p(g⁻¹ · u)` on functions `M → α` (§3.3 Prop. 3.3(1)). -/
noncomputable def leftTransFn {F : Type*} [Field F] {d₀ dV r : ℕ} {α : Type*}
    (g : IndepBlockElem F d₀ dV r) (p : AmbientPoint F d₀ dV r → α) :
    AmbientPoint F d₀ dV r → α :=
  fun u => p (g.inv.actAmbient u)

/-- Degree-`≤ d` vanishing subspace `I_{d,F}(S) = {p ∈ A_{d,F} : ∀ u ∈ S, p(u) = 0}` (§5.1). -/
noncomputable def vanishingSpace {F : Type*} [CommRing F] {d₀ dV r : ℕ}
    (d : ℕ) (S : Set (AmbientPoint F d₀ dV r)) :
    Submodule F (AdPoly F d₀ dV r d) where
  carrier := {p | ∀ u ∈ S, evalAmbient u p.1 = 0}
  add_mem' := fun {p q} hp hq u hu => by
    change evalAmbient u (p.1 + q.1) = 0
    rw [map_add, hp u hu, hq u hu, add_zero]
  zero_mem' := fun _ _ => map_zero _
  smul_mem' := fun c p hp u hu => by
    change evalAmbient u (c • p.1) = 0
    rw [map_smul, hp u hu, smul_zero]

/-- Quotient space `Q_{d,F}(S) = A_{d,F} / I_{d,F}(S)` (§5.1). -/
abbrev QuotientPoly (F : Type*) [CommRing F] {d₀ dV r : ℕ}
    (d : ℕ) (S : Set (AmbientPoint F d₀ dV r)) :=
  AdPoly F d₀ dV r d ⧸ vanishingSpace d S

/-- Dimension `q(S, d) = dim_F Q_{d,F}(S)` (§5.1). -/
noncomputable def hilbertQ (F : Type*) [Field F] {d₀ dV r : ℕ}
    (d : ℕ) (S : Set (AmbientPoint F d₀ dV r)) : ℕ :=
  Module.finrank F (QuotientPoly F d S)

/-! ## 3. Connected Subgroups Projecting onto `G` and Degree-1 Levi Shear (§5.1) -/

/-- A subgroup of field points `H(F) ⊆ M_amb(F)` projecting onto `G(F)` whose unipotent
kernel `ker(H(F) → G(F))` is an `F`-vector subspace of `V ⊕ F^r`.
Scope note: this captures the field-point group structure with vector-space kernel and
surjectivity onto `G(F)` (automatic for connected Zariski-closed subgroups in char 0
that already project onto `G(F)`), without encoding scheme-theoretic algebraicity or
Zariski connectedness separately. -/
structure SurjSubgroup {F : Type*} [Field F] {d₀ dV r : ℕ}
    (S : AmbientSpec F d₀ dV r) where
  carrier : Set (AmbGroupElem S)
  one_mem : AmbGroupElem.one ∈ carrier
  mul_mem : ∀ {g₁ g₂}, g₁ ∈ carrier → g₂ ∈ carrier → g₁.mul g₂ ∈ carrier
  inv_mem : ∀ {g}, g ∈ carrier → g.inv ∈ carrier
  surjG : ∀ a (ha : S.inG a), ∃ bAb bTor, (⟨a, ha, bAb, bTor⟩ : AmbGroupElem S) ∈ carrier
  /-- In characteristic zero, the unipotent radical `U_H = ker(H → G)` is an `F`-subspace. -/
  unip_smul_mem : ∀ (c : F) (bAb : Fin dV → F) (bTor : Fin r → F),
    (⟨1, S.one_inG, bAb, bTor⟩ : AmbGroupElem S) ∈ carrier →
    (⟨1, S.one_inG, c • bAb, c • bTor⟩ : AmbGroupElem S) ∈ carrier

/-- Ambient image of `H` in `M_F`. -/
def SurjSubgroup.ambientSet {F : Type*} [Field F] {d₀ dV r : ℕ}
    {S : AmbientSpec F d₀ dV r} (H : SurjSubgroup S) : Set (AmbientPoint F d₀ dV r) :=
  AmbGroupElem.toAmbient '' H.carrier

/-- Abelian part `U_ab = {u ∈ V : (I, u, 0) ∈ H}` of the unipotent radical `U_H`. -/
def SurjSubgroup.Uab {F : Type*} [Field F] {d₀ dV r : ℕ}
    {S : AmbientSpec F d₀ dV r} (H : SurjSubgroup S) : Submodule F (Fin dV → F) where
  carrier := {u | (⟨1, S.one_inG, u, 0⟩ : AmbGroupElem S) ∈ H.carrier}
  add_mem' := fun {u₁ u₂} h₁ h₂ => by
    have hm := H.mul_mem h₁ h₂
    simp only [AmbGroupElem.mul, mul_one, S.actV_one, Matrix.one_mulVec,
      S.mu_one, one_smul, add_zero] at hm
    exact hm
  zero_mem' := H.one_mem
  smul_mem' := fun c u hu => by
    change (⟨1, S.one_inG, c • u, 0⟩ : AmbGroupElem S) ∈ H.carrier
    have hs := H.unip_smul_mem c u 0 hu
    simpa only [smul_zero] using hs

/-- Toric part `U_tor = {w ∈ F^r : (I, 0, w) ∈ H}` of the unipotent radical `U_H`. -/
def SurjSubgroup.Utor {F : Type*} [Field F] {d₀ dV r : ℕ}
    {S : AmbientSpec F d₀ dV r} (H : SurjSubgroup S) : Submodule F (Fin r → F) where
  carrier := {w | (⟨1, S.one_inG, 0, w⟩ : AmbGroupElem S) ∈ H.carrier}
  add_mem' := fun {w₁ w₂} h₁ h₂ => by
    have hm := H.mul_mem h₁ h₂
    simp only [AmbGroupElem.mul, mul_one, S.actV_one, Matrix.one_mulVec,
      S.mu_one, one_smul, add_zero] at hm
    exact hm
  zero_mem' := H.one_mem
  smul_mem' := fun c w hw => by
    change (⟨1, S.one_inG, 0, c • w⟩ : AmbGroupElem S) ∈ H.carrier
    have hs := H.unip_smul_mem c 0 w hw
    simpa only [smul_zero] using hs

/-- Split semidirect product `G_F ⋉ (U_ab ⊕ U_tor)` inside `M_F`. -/
def splitSemidirectSet {F : Type*} [Field F] {d₀ dV r : ℕ}
    (S : AmbientSpec F d₀ dV r)
    (Uab : Submodule F (Fin dV → F)) (Utor : Submodule F (Fin r → F)) :
    Set (AmbientPoint F d₀ dV r) :=
  {u | S.inG u.a ∧ u.mMu = S.mu u.a ∧ u.bAb ∈ Uab ∧ u.bTor ∈ Utor}

/-- Degree-1 affine-linear Levi shear `ψ_{r₀} : M_F → M_F` (§5.1 Lemma 5.1(2)):
`ψ_{r₀}(a, m_μ, b_ab, b_tor) = (a, m_μ, b_ab - (a_V - I_V) r_ab, b_tor - (m_μ - 1) r_tor)`. -/
def psiShear {F : Type*} [Field F] {d₀ dV r : ℕ}
    (S : AmbientSpec F d₀ dV r) (rAb : Fin dV → F) (rTor : Fin r → F)
    (u : AmbientPoint F d₀ dV r) : AmbientPoint F d₀ dV r :=
  ⟨u.a, u.mMu,
   u.bAb - (S.actV u.a - 1).mulVec rAb,
   u.bTor - (u.mMu - 1) • rTor⟩

/-- Coordinate images of the degree-1 affine-linear pullback `ψ_{r₀}^*` on `F[M]`.
Because `a ↦ a_V` is `F`-linear, `((a_V - I_V) r_ab)_k` is affine-linear in `a_{ij}`. -/
noncomputable def psiShearCoord {F : Type*} [Field F] {d₀ dV r : ℕ}
    (S : AmbientSpec F d₀ dV r) (rAb : Fin dV → F) (rTor : Fin r → F) :
    AmbCoord d₀ dV r → MvPolynomial (AmbCoord d₀ dV r) F
  | Sum.inl (i, j) => MvPolynomial.X (AmbCoord.aIdx i j)
  | Sum.inr (Sum.inl ()) => MvPolynomial.X AmbCoord.muIdx
  | Sum.inr (Sum.inr (Sum.inl k)) =>
      MvPolynomial.X (AmbCoord.bAbIdx k)
        - (∑ i : Fin d₀, ∑ j : Fin d₀,
            MvPolynomial.C (((S.actV (Matrix.single i j (1 : F))).mulVec rAb) k)
              * MvPolynomial.X (AmbCoord.aIdx i j))
        + MvPolynomial.C (rAb k)
  | Sum.inr (Sum.inr (Sum.inr l)) =>
      MvPolynomial.X (AmbCoord.bTorIdx l)
        - MvPolynomial.C (rTor l) * (MvPolynomial.X AmbCoord.muIdx - 1)

/-- Algebra endomorphism `ψ_{r₀}^* : F[M] →ₐ[F] F[M]` induced by `ψ_{r₀}` (§5.1 Lemma 5.1(2)). -/
noncomputable def psiShearPoly {F : Type*} [Field F] {d₀ dV r : ℕ}
    (S : AmbientSpec F d₀ dV r) (rAb : Fin dV → F) (rTor : Fin r → F) :
    MvPolynomial (AmbCoord d₀ dV r) F →ₐ[F] MvPolynomial (AmbCoord d₀ dV r) F :=
  MvPolynomial.aeval (psiShearCoord S rAb rTor)

/-! ## 4. Legendre `Γ(2)` Unipotent Generators, Binary Doubling, & Constructibility -/

/-- Legendre unipotent transvection `U₀ = [[1, 2], [0, 1]]` (§4.2, `[Cle03, Ch. 2]`). -/
def legendreU0 (F : Type*) [Ring F] : Matrix (Fin 2) (Fin 2) F :=
  !![1, 2; 0, 1]

/-- Legendre unipotent transvection `U₁ = [[1, 0], [-2, 1]]` (§4.2, `[Cle03, Ch. 2]`). -/
def legendreU1 (F : Type*) [Ring F] : Matrix (Fin 2) (Fin 2) F :=
  !![1, 0; -2, 1]

/-- Exact polynomial size functional `sz(Q) = 1 + deg(Q) + log max(1, norm₁)` (§4.3). -/
noncomputable def polySize (deg : ℕ) (maxL1Norm : ℝ) : ℝ :=
  1 + (deg : ℝ) + Real.log (max 1 maxL1Norm)

/-- Signed binary step count `2 * (Nat.log 2 (N + 1) + 1)` bounding the number of
doubling + addition/negation steps to compute `c · x` for `|c| ≤ N`. -/
def signedBinarySteps (N : ℕ) : ℕ :=
  2 * (Nat.log 2 (N + 1) + 1)

/-- Constructible subset of a topological space: a finite union of locally closed subsets
(intersections of an open set and a closed set), matching Chevalley's theorem (§5.2 Lemma 5.2(2)). -/
def IsConstructible {W : Type*} [TopologicalSpace W] (C : Set W) : Prop :=
  ∃ (n : ℕ) (U Z : Fin n → Set W),
    (∀ i, IsOpen (U i) ∧ IsClosed (Z i)) ∧ C = ⋃ i, U i ∩ Z i

/-- A point `x ∈ W` is Zariski-generic if every closed subset containing `x` is all of `W`
(equivalently `closure {x} = Set.univ`, §1.1 & §5.3). -/
def IsZariskiGeneric {W : Type*} [TopologicalSpace W] (x : W) : Prop :=
  ∀ Z : Set W, IsClosed Z → x ∈ Z → Z = Set.univ

/-! ## 5. Provenance-Separated Numerical & Algebraic Input Structures -/

/-- Numerical exponent parameters matching `[OAI-Mon26, Prop. 2.1, Lem. 4.1, Lem. 4.2, Thm. 5.2]`
(UNREFEREED, commit `0a7d702`, §2 items 1–4, §5.3 Prop. 5.4).
Scope note: specifies the numerical inequalities on `(γ, α₀, α, β₋, β₊, η₀)` only;
geometric sheet construction and flag comparisons are external upstream inputs. -/
structure UpstreamOpenAI0a7d702_Exponents where
  /-- Fine-sheet gap exponent `0 < γ < 1` (`[OAI-Mon26, Prop. 2.1, Lem. 4.1]`, UNREFEREED). -/
  gamma : ℝ
  hgamma_pos : 0 < gamma
  hgamma_lt_one : gamma < 1
  /-- Return exponent `0 < α₀ < 1` (`[OAI-Mon26, Lem. 4.2]`, UNREFEREED). -/
  alpha0 : ℝ
  halpha0_pos : 0 < alpha0
  halpha0_lt_one : alpha0 < 1
  /-- Chosen intermediate exponents `α₀ < α < 1`, `max{γ, 7/10, (1+α)/2} < β₋ < β₊ < 1`. -/
  alpha : ℝ
  betaMinus : ℝ
  betaPlus : ℝ
  halpha_gt : alpha0 < alpha
  halpha_lt : alpha < 1
  hbeta_gt_gamma : gamma < betaMinus
  hbeta_gt_7_10 : (7 : ℝ) / 10 < betaMinus
  hbeta_gt_half : (1 + alpha) / 2 < betaMinus
  hbeta_lt : betaMinus < betaPlus
  hbetaPlus_lt : betaPlus < 1
  /-- Rank-independent active-length lower bound `η₀ = η₀(β₊) ∈ (0, 1)`
  (`[OAI-Mon26, Thm. 5.2]`, UNREFEREED). -/
  eta0 : ℝ
  heta0_pos : 0 < eta0
  heta0_lt_one : eta0 < 1

/-- Abstract numerical Hilbert--Samuel lower bound for a base sequence `dimBase : ℕ → ℕ`
(modeling `dim_Q Q[Gbar^{M_0}]_{≤ ℓ}` for the fixed irreducible affine variety `Gbar^{M_0}`
of dimension `d_G`, §5.1 Lemma 5.1(2)).
Scope note: quantifies an arbitrary sequence with a `c_G (ℓ + 1)^{d_G}` lower bound; the
geometric identification of `dimBase ℓ` with `dim Q[Gbar^{M_0}]_{≤ ℓ}` is classical. -/
structure HilbertSamuelBase (dG : ℕ) where
  dimBase : ℕ → ℕ
  cG : ℝ
  hcG_pos : 0 < cG
  lower_bound : ∀ ℓ : ℕ, cG * ((ℓ + 1 : ℕ) : ℝ) ^ dG ≤ (dimBase ℓ : ℝ)

/-- Pointwise fine-sheet gap data for a single scalar residual `expr : S → ℂ` on a
topological sheet `S` (`[OAI-Mon26, Lemma 4.1]`, UNREFEREED, §4.3 Prop. 4.5).
Uses ONLY an upper bound `M_D` on the common denominator `D` (never a lower bound on `D`)
together with the exact pointwise disjunction `∀ w, num w = 0 ∨ exp(-k_pow) ≤ ‖num w‖`. -/
structure SheetGapData {S : Type*} [TopologicalSpace S] (expr : S → ℂ) where
  U : Set S
  hU_dense : Dense U
  num : S → ℂ
  D : S → ℂ
  hnum_cont : Continuous num
  hexpr_cont : Continuous expr
  hU_eq : ∀ w ∈ U, num w = D w * expr w ∧ D w ≠ 0
  M_D : ℝ
  ε_dec : ℝ
  k_pow : ℝ
  hMD : 0 ≤ M_D
  hε : 0 ≤ ε_dec
  hD_upper : ∀ w : S, ‖D w‖ ≤ M_D
  hexpr_decay : ∀ w : S, ‖expr w‖ ≤ ε_dec
  hbeat : M_D * ε_dec < Real.exp (-k_pow)
  hOAI_Mon26_Lem41 : ∀ w : S, num w = 0 ∨ Real.exp (-k_pow) ≤ ‖num w‖

/-- Complete fine-sheet test & gap data for a discrepancy map `Φ : Sheet → M_amb(ℂ)`
relative to a subgroup `H : SurjSubgroup S_amb` (§4.3 Prop. 4.5).
Does NOT assume residual vanishing or `Φ(Sheet) ⊆ H`; supplies only the period/candidate
identities, Lemma 4.3 toric path identity, and pointwise `[OAI-Mon26, Lemma 4.1]`
(UNREFEREED) `SheetGapData` on each abelian coordinate residual and each toric residual. -/
structure SheetInclusionGapPackage {d₀ dV r : ℕ} (S_amb : AmbientSpec ℂ d₀ dV r)
    (H : SurjSubgroup S_amb) {Sheet : Type*} [TopologicalSpace Sheet]
    (Φ : Sheet → AmbGroupElem S_amb) where
  rAb : Fin dV → ℂ
  rTor : Fin r → ℂ
  hH_cocycle : ∀ g : AmbGroupElem S_amb,
    g ∈ H.carrier ↔
      (g.bAb - (S_amb.actV g.a - 1).mulVec rAb ∈ H.Uab) ∧
      (g.bTor - (S_amb.mu g.a - 1) • rTor ∈ H.Utor)
  ιA : Type
  ιT : Type
  L_B : ιA → Matrix (Fin dV) (Fin dV) ℂ
  L_dR : ιA → Matrix (Fin dV) (Fin dV) ℂ
  l_tor : ιT → Fin r → ℂ
  hkerA : ∀ v : Fin dV → ℂ, (∀ i, (L_B i).mulVec v = 0) → v ∈ H.Uab
  hkerT : ∀ v : Fin r → ℂ, (∀ j, (∑ k, l_tor j k * v k) = 0) → v ∈ H.Utor
  P_X : Sheet → Matrix (Fin dV) (Fin dV) ℂ
  T_X : Sheet → Matrix (Fin dV) (Fin dV) ℂ
  Z : Sheet → Fin dV → ℂ
  ℓ : Sheet → Fin dV → ℂ
  z : Sheet → Fin r → ℂ
  logy : Sheet → Fin r → ℂ
  θ : ℂ
  hθ : θ ≠ 0
  t : Sheet → ℂ
  hPX_unit : ∀ w, IsUnit (P_X w).det
  hTX : ∀ w, T_X w = P_X w * S_amb.actV (Φ w).a
  h_bAb : ∀ w, (Φ w).bAb = (P_X w)⁻¹.mulVec (Z w - ℓ w)
  h_mu : ∀ w, S_amb.mu (Φ w).a = θ⁻¹ * t w
  h_bTor : ∀ w, (Φ w).bTor = θ⁻¹ • (z w - logy w)
  h_inter : ∀ w i, L_dR i * P_X w = P_X w * L_B i
  h_comm : ∀ w i, L_B i * S_amb.actV (Φ w).a = S_amb.actV (Φ w).a * L_B i
  h_tor_id : ∀ w j, (∑ k, l_tor j k * logy w k) = θ * (∑ k, l_tor j k * rTor k)
  gapAb : ∀ (i : ιA) (c : Fin dV),
    SheetGapData (fun w : Sheet =>
      ((L_dR i).mulVec (Z w) - (T_X w).mulVec ((L_B i).mulVec rAb) -
        ((L_dR i).mulVec (ℓ w) - (P_X w).mulVec ((L_B i).mulVec rAb))) c)
  gapTor : ∀ j : ιT,
    SheetGapData (fun w : Sheet =>
      (∑ k, l_tor j k * z w k) - t w * (∑ k, l_tor j k * rTor k))

end UniformSubgroupTransfer
end
