module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorRicciShift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CurvatureNormFromScalarBound
public import DifferentialGeometry.Topology.Manifold.Background

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.RicciFlow.Surgery.Topology
  DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature.DimensionThree
  (sectionalBoundedBelowAt_iff_curvatureOperatorLowerBoundAt)
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

theorem rm_normSq_le_of_sec {M : Type*} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric ThreeModel M) (z : M) {κ Λ : ℝ} (hκ : 0 ≤ κ) (hΛ : 0 ≤ Λ)
    (hsec : SectionalBoundedBelowAt g z (-κ)) (hR : metricScalarAt g z ≤ Λ) :
    normSq0S g z 4 (metricRm04At g z) ≤ (2 * Real.sqrt 3 * (Λ / 2 + 2 * κ)) ^ 2 := by
  have hdim : Module.finrank ℝ (TangentSpace ThreeModel z) = 3 := finrank_euclideanSpace_fin
  have hlow := (sectionalBoundedBelowAt_iff_curvatureOperatorLowerBoundAt hdim).mp hsec
  have h := sqrt_normSq_le_of_lowerBound g z hdim hκ hΛ hlow hR
  by_cases h0 : 0 ≤ normSq0S g z 4 (metricRm04At g z)
  · rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  · have : 0 ≤ (2 * Real.sqrt 3 * (Λ / 2 + 2 * κ)) ^ 2 := sq_nonneg _
    linarith [not_le.mp h0]

end DifferentialGeometry.RicciFlow.LongTime
