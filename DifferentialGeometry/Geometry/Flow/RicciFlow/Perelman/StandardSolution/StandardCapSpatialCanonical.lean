module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCap

@[expose] public section

noncomputable section

open Set
open scoped Manifold ContDiff InnerProductSpace

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Neck.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem _root_.DifferentialGeometry.Geometry.Neck.exists_tip_cap_spatialCanonicalWitness_with_margins
    {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11) (B K G Λ D : ℝ) (hΛ : 1 ≤ Λ)
    (hD : 0 < D) :
    ∃ C1 C2 : ℝ, 1 ≤ C2 ∧ ∀ g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel ThreeSpace,
      (∀ y, 1 ≤ metricScalarAt g y ∧ metricScalarAt g y ≤ B) →
      (∀ y, Real.sqrt (normSq0S g y 4 (metricRm04 g y)) ≤ K) →
      (∀ y (v : TangentSpace Topology.Manifold.ThreeSpaceModel y),
        |(show ℝ from mfderiv Topology.Manifold.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt g) y v)| ≤
          G * Real.sqrt (g.inner y v v)) →
      (∀ y v : ThreeSpace, Geometry.Neck.StandardCap.metric.inner y v v ≤ Λ * g.inner y v v) →
      (∀ y v : ThreeSpace, g.inner y v v ≤ Λ * Geometry.Neck.StandardCap.metric.inner y v v) →
      (∀ y : ThreeSpace, D ≤ ‖y‖ → ∀ v : ThreeSpace,
        ⟪y, v⟫_ℝ ^ 2 * (1 - 1 / 100) ≤ ‖y‖ ^ 2 * g.inner y v v) →
      (∀ y : ThreeSpace, D ≤ ‖y‖ → g.inner y y y ≤ (1 + 1 / 100) * ‖y‖ ^ 2) →
      (∀ y : ThreeSpace, D ≤ ‖y‖ → ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ nk : SpatialNeck g eps y,
        ∀ z : neckBuffer eps,
          nk.map z.val = (‖y‖ + c * z.val.2) • Geometry.Neck.StandardCap.pointedInitialRotation y z.val.1) →
      ∀ x : ThreeSpace, ‖x‖ ≤ D →
        ∃ W : SpatialCanonicalWitness g eps C1 C2 x,
          W.capTubeHasNeckChart eps ∧ W.HasMargins (1 / 20) ∧
            ∃ c d, W.alternative = SpatialCanonicalAlternative.cap c d := by
  exact DifferentialGeometry.Geometry.Comparison.exists_cap_canonical_witness_of_curvature_and_radial_bounds
    heps hsmall B K G Λ D hΛ hD

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Neck.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

theorem StandardSolution.exists_cap_spatialCanonicalWitness_with_margins
    {eps Θ : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11) (hΘ : Θ < 1) (Dcore : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : StandardSolution) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      t ∈ Icc 0 Θ → ‖x‖ ≤ Dcore →
        ∃ W : SpatialCanonicalWitness (S.val.metric t) eps C C x,
          W.capTubeHasNeckChart eps ∧ W.HasMargins (1 / 20) ∧
            ∃ c d, W.alternative = SpatialCanonicalAlternative.cap c d := by
  set Θp := max Θ 0 with hΘp
  have hΘp0 : 0 ≤ Θp := le_max_right _ _
  have hΘp1 : Θp < 1 := max_lt hΘ zero_lt_one
  have hlt : ENNReal.ofReal Θp < uniformStandardLifetime := by
    rw [uniformStandardLifetime_eq_one, ← _root_.ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hΘp1
  obtain ⟨hlife, K, hK, hcurv⟩ := uniformStandardLifetime_slab Θp hΘp0 hlt
  obtain ⟨Cd, hCd, hder⟩ := uniformStandardLifetime_curvature_derivative_bounds_closed Θp hΘp0
    hlt 1
  obtain ⟨Λ, hΛ, hcmp⟩ := uniformStandardLifetime_metricComparison Θp hΘp0 hlt
  obtain ⟨D, hD, hfar⟩ := StandardSolution.exists_far_radial_spatialNeck heps hsmall hΘp1
    (show (0 : ℝ) < 1 / 100 by norm_num)
  set D' := max D Dcore with hD'def
  have hDD' : D ≤ D' := le_max_left _ _
  have hD' : 0 < D' := hD.trans_le hDD'
  obtain ⟨C1, C2, hC2, htip⟩ :=
    exists_tip_cap_spatialCanonicalWitness_with_margins heps hsmall (9 * K) K (9 * Cd) Λ D' hΛ hD'
  refine ⟨max C1 C2, hC2.trans (le_max_right _ _), fun S x t ht hx => ?_⟩
  have htp : t ∈ Icc 0 Θp := ⟨ht.1, ht.2.trans (le_max_left _ _)⟩
  have hdom : t ∈ S.val.domain := S.mem_domain_of_mem_Icc hΘp1 htp
  have hRm : ∀ y, Real.sqrt (normSq0S (S.val.metric t) y 4 (metricRm04 (S.val.metric t) y)) ≤ K :=
    fun y => hcurv S t htp y
  have hR : ∀ y, 1 ≤ metricScalarAt (S.val.metric t) y ∧
      metricScalarAt (S.val.metric t) y ≤ 9 * K := by
    intro y
    refine ⟨S.val.one_le_scalar t hdom y, ?_⟩
    have hrm := hRm y
    rw [metricRm04_apply] at hrm
    have habs := scalar_abs_le_rm (S.val.metric t) y
    have hdim : (Module.finrank ℝ (TangentSpace (𝓡 3) y) : ℝ) = 3 := by
      rw [show Module.finrank ℝ (TangentSpace (𝓡 3) y) = 3 from finrank_euclideanSpace_fin]
      norm_num
    rw [hdim] at habs
    have hle : (3 : ℝ) ^ 2 *
        Real.sqrt (normSq0S (S.val.metric t) y 4 (metricRm04At (S.val.metric t) y)) ≤ 9 * K := by
      norm_num only [show (3 : ℝ) ^ 2 = 9 by norm_num]
      exact mul_le_mul_of_nonneg_left hrm (by norm_num)
    exact (le_abs_self _).trans (habs.trans hle)
  have hG : ∀ y (v : TangentSpace Topology.Manifold.ThreeSpaceModel y),
      |(show ℝ from mfderiv Topology.Manifold.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt (S.val.metric t)) y v)| ≤
        9 * Cd * Real.sqrt ((S.val.metric t).inner y v v) := by
    intro y v
    have h := Perelman.CanonicalNeighborhood.abs_scalarDifferential_le S.val.toSolutionOn t y v
    have hd := hder S 1 le_rfl t htp y
    have hdim : (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 = 9 := by
      rw [show Module.finrank ℝ ThreeSpace = 3 from finrank_euclideanSpace_fin]
      norm_num
    rw [hdim] at h
    refine h.trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)) (by norm_num)
  have hlow : ∀ y v : ThreeSpace,
      Geometry.Neck.StandardCap.metric.inner y v v ≤ Λ * (S.val.metric t).inner y v v := by
    intro y v
    have h := ((hcmp S t htp).2 y v).1
    have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
    rw [inv_mul_le_iff₀ hΛ0] at h
    exact h
  have hup : ∀ y v : ThreeSpace,
      (S.val.metric t).inner y v v ≤ Λ * Geometry.Neck.StandardCap.metric.inner y v v :=
    fun y v => ((hcmp S t htp).2 y v).2
  obtain ⟨W, hW, hM, c, d, hcd⟩ := htip (S.val.metric t) hR hRm hG hlow hup
    (fun y hy => (hfar S t htp y (hDD'.trans hy)).2.1)
    (fun y hy => (hfar S t htp y (hDD'.trans hy)).2.2)
    (fun y hy => (hfar S t htp y (hDD'.trans hy)).1) x (hx.trans (le_max_right _ _))
  have h1 : C1 ≤ max C1 C2 := le_max_left _ _
  have h2 : C2 ≤ max C1 C2 := le_max_right _ _
  refine ⟨W.enlargeConstants h1 h2, hW.enlarge_constants h1 h2, hM.enlarge_constants h1 h2, c, d,
    ?_⟩
  change W.alternative.monoConstant (zero_lt_one.trans_le W.one_le_comparison_constant) h2
    W.Q_pos.le = _
  rw [hcd]
  rfl

end DifferentialGeometry.RicciFlow
