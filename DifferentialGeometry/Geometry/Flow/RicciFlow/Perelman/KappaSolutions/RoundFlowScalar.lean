module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RoundBackwardSpaceForm

public section

noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Set _root_.Bundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

section RoundBranch

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

variable (F : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) Neck.ancientTimeInterval)

theorem sphericalSpaceFormFlow_scalar_eq
    (hround : IsShrinkingSphericalSpaceFormFlow (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F)
    {t : ℝ} (ht : t ≤ 0) (y z : F.M) :
    F.S.scalar t y = F.S.scalar t z := by
  obtain ⟨T, hT, Dq, e, hmetric⟩ := hround
  obtain ⟨R, _, hR⟩ := DifferentialGeometry.Geometry.RoundSphereQuotient.exists_roundSphereQuotient_metricScalarAt_const Dq
  have hpos : 0 < 4 * (T - t) := by
    have : 0 < T - t := by linarith
    linarith
  have hm : F.S.metric t = scaleMetric (4 * (T - t)) hpos
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross Dq.gQuot e) := hmetric t ht
  have key : ∀ w : F.M, F.S.scalar t w = (4 * (T - t))⁻¹ * R := by
    intro w
    have h0 : F.S.scalar t w = metricScalarAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric t) w := rfl
    rw [h0, hm, metricScalarAt_scaleMetric, DifferentialGeometry.Geometry.Metric.Convergence.Naturality.metricScalar_cross, hR (e w)]
  rw [key y, key z]

end RoundBranch

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
