import DifferentialGeometry.Geometry.Collapse.LocalExport.StaticInterfaceBoundary
import DifferentialGeometry.Geometry.Collapse.ThresholdDisjunctive
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutGeometry
import DifferentialGeometry.Geometry.Collapse.LocalExport.StaticInterfaceDisj
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ThresholdDisjunctive
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.Geometry.Collapse

universe u

theorem LateCutFamily.exists_late_hyperbolicOrGraph_or_closedGeometric_disj
    {P : DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.{u}}
    {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {K : ℕ} {slices : ℕ → RegularSlice F.observation}
    (L : LateCutFamily F K slices) (h : L.hasEventualDerivativeBounds)
    (static : ∀ A : ℝ → ℝ, (∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) →
      ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
        ∀ (V : CompactCarrier.{u}) [ConnectedSpace V.Carrier]
          (h : SmoothRiemannianMetric V.model V.Carrier),
          staticCollapseHypotheses V h K A w₀ →
            Nonempty (RawGraphPresentation V) ∨
              (V.model.boundary V.Carrier = ∅ ∧
                ∃ G : DifferentialGeometry.Geometry.GeometricStructure V.model V.Carrier,
                  G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean)) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧ ∃ N : ℕ, ∀ j, N ≤ j →
      ∀ (C : ConnectedComponents (slices j).stage.Carrier)
        (i : Fin (L.decomposition j C).components.count),
        Nonempty (HyperbolicOrGraph (L.decomposition j C).carrier
          (L.decomposition j C).components i) ∨
        (((L.decomposition j C).component i).model.boundary
            ((L.decomposition j C).component i).Carrier = ∅ ∧
          ∃ G : DifferentialGeometry.Geometry.GeometricStructure ((L.decomposition j C).component i).model
              ((L.decomposition j C).component i).Carrier,
            G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) := by
  obtain ⟨A, hA, htests⟩ := L.exists_late_tests_of_derivative_bounds h
  obtain ⟨w₀, hw₀, hwc, hstatic⟩ := static A hA
  obtain ⟨N, hN⟩ := htests w₀ hw₀ hwc
  refine ⟨w₀, hw₀, hwc, N, fun j hj C i => ?_⟩
  obtain ⟨pieces⟩ := hN j hj C
  exact (pieces i).hyperbolicOrGraph_or_closedGeometric_disj hstatic

theorem LateCutFamily.exists_late_hyperbolicOrGraph_of_boundary_nonempty_disj
    {P : DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.{u}}
    {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {K : ℕ} {slices : ℕ → RegularSlice F.observation}
    (L : LateCutFamily F K slices) (h : L.hasEventualDerivativeBounds)
    (static : ∀ A : ℝ → ℝ, (∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) →
      ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
        ∀ (V : CompactCarrier.{u}) [ConnectedSpace V.Carrier]
          (h : SmoothRiemannianMetric V.model V.Carrier),
          staticCollapseHypotheses V h K A w₀ →
            Nonempty (RawGraphPresentation V) ∨
              (V.model.boundary V.Carrier = ∅ ∧
                ∃ G : DifferentialGeometry.Geometry.GeometricStructure V.model V.Carrier,
                  G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean)) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧ ∃ N : ℕ, ∀ j, N ≤ j →
      ∀ (C : ConnectedComponents (slices j).stage.Carrier)
        (i : Fin (L.decomposition j C).components.count),
        (((L.decomposition j C).component i).model.boundary
            ((L.decomposition j C).component i).Carrier).Nonempty →
        Nonempty (HyperbolicOrGraph (L.decomposition j C).carrier
          (L.decomposition j C).components i) := by
  obtain ⟨w₀, hw₀, hwc, N, hN⟩ := L.exists_late_hyperbolicOrGraph_or_closedGeometric_disj h static
  exact ⟨w₀, hw₀, hwc, N, fun j hj C i hbd =>
    (hN j hj C i).resolve_right fun hc => hbd.ne_empty hc.1⟩

end DifferentialGeometry.RicciFlow.LongTime
