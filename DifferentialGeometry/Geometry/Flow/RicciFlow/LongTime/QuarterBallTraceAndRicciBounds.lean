module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorRicciShift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HistoryDistanceBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.QuarterBallScalarBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DistanceVolumeTransfer

public section

set_option autoImplicit false

noncomputable section

open Set Manifold MeasureTheory DifferentialGeometry
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature.DimensionThree
  (metricRicciAt_le_of_sectionalBoundedBelowAt)
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem ricci_le_inv_time_of_claim {M : Type*} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (z : M)
    {r s C₀ B₀ : ℝ} (hs : 0 < s) (hsr : s ≤ r ^ 2) (hC₀ : 0 ≤ C₀)
    (hsec : SectionalBoundedBelowAt g z (-(r ^ 2)⁻¹))
    (hR : metricScalarAt g z ≤ C₀ * (r ^ 2)⁻¹ + B₀ * s⁻¹) (w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z) :
    ricciTensor g z w w ≤ (C₀ / 2 + B₀ / 2 + 1) / s * g.inner z w w := by
  have hRic := metricRicciAt_le_of_sectionalBoundedBelowAt finrank_euclideanSpace_fin hsec w
  rw [metricRicciAt_apply_eq_ricciTensor] at hRic
  have hgw : 0 ≤ g.inner z w w := metric_inner_self_nonneg g z w
  have hr2 : (r ^ 2)⁻¹ ≤ s⁻¹ := inv_anti₀ hs hsr
  have hC : C₀ * (r ^ 2)⁻¹ ≤ C₀ * s⁻¹ := mul_le_mul_of_nonneg_left hr2 hC₀
  have hcoef : metricScalarAt g z / 2 + (r ^ 2)⁻¹ ≤ (C₀ / 2 + B₀ / 2 + 1) / s := by
    have hexp : (C₀ / 2 + B₀ / 2 + 1) / s = C₀ * s⁻¹ / 2 + B₀ * s⁻¹ / 2 + s⁻¹ := by ring
    rw [hexp]
    linarith
  exact hRic.trans (mul_le_mul_of_nonneg_right hcoef hgw)

end DifferentialGeometry.RicciFlow.LongTime
