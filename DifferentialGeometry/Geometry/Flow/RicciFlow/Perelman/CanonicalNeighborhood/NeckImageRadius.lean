module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs
public import Mathlib.Topology.MetricSpace.Bounded
public import DifferentialGeometry.Geometry.Neck.SpatialImageRadius
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialNeckLocalTransport
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Metric.RadialCurvature

public section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

theorem exists_uniform_neck_image_radius {beta alpha : ℝ}
    (hbeta : 0 < beta) (hba : beta < alpha) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
        (D : Analysis.TimeInterval.RealTimeInterval) (S : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
        (x : M) (t : ℝ) (nk : StrongNeck S D beta x t),
        ∀ y ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹,
          riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
            (rescaledMetric S t (S.scalar t x) nk.Q_pos 0) x (nk.map y) ≤ ENNReal.ofReal R := by
  obtain ⟨R, hR, hbound⟩ := Geometry.Neck.exists_uniform_spatial_neck_image_radius hbeta hba
  refine ⟨R, hR, ?_⟩
  intro M _ _ _ D S x t nk y hy
  have hscale : S.scalar t x = metricScalarAt (S.metric t) x := rfl
  simpa only [rescaledMetric, parabolicTime_zero, StrongNeck.toSpatialNeck_map, hscale] using
    hbound M (S.metric t) x nk.toSpatialNeck y hy

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
