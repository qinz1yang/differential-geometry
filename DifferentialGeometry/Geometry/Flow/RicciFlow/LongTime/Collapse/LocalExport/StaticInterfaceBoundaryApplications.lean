import DifferentialGeometry.Geometry.Collapse.LocalExport.StaticInterfaceApplications
import DifferentialGeometry.Geometry.Collapse.LocalExport.StaticInterfaceBoundary
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutGeometry
import DifferentialGeometry.Geometry.Collapse.LocalExport.StaticInterfaceBoundaryApplications
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse
universe u

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem LateCutFamily.exists_late_hyperbolicOrGraph
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {K : ℕ} {slices : ℕ → RegularSlice F.observation}
    (L : LateCutFamily F K slices) (h : L.hasEventualDerivativeBounds)
    (static : ∀ A : ℝ → ℝ, (∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) →
      ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
        ∀ (V : CompactCarrier.{u}) [ConnectedSpace V.Carrier]
          (h : SmoothRiemannianMetric V.model V.Carrier),
          staticCollapseHypotheses V h K A w₀ → Nonempty (RawGraphPresentation V))
    (nonneg : ∀ (V : CompactCarrier.{u}) [ConnectedSpace V.Carrier]
      (h : SmoothRiemannianMetric V.model V.Carrier),
      V.model.boundary V.Carrier = ∅ →
      DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelow h 0 →
      Nonempty (RawGraphPresentation V)) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧ ∃ N : ℕ, ∀ j, N ≤ j →
      ∀ (C : ConnectedComponents (slices j).stage.Carrier)
        (i : Fin (L.decomposition j C).components.count),
        Nonempty (HyperbolicOrGraph (L.decomposition j C).carrier
          (L.decomposition j C).components i) := by
  obtain ⟨A, hA, htests⟩ := L.exists_late_tests_of_derivative_bounds h
  obtain ⟨w₀, hw₀, hwc, hstatic⟩ := static A hA
  obtain ⟨N, hN⟩ := htests w₀ hw₀ hwc
  refine ⟨w₀, hw₀, hwc, N, fun j hj C i => ?_⟩
  obtain ⟨pieces⟩ := hN j hj C
  exact (pieces i).nonempty_hyperbolicOrGraph hstatic nonneg

end DifferentialGeometry.RicciFlow.LongTime
