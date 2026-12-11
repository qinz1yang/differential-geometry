module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem slice_canonical_above_neck {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (H : AnalyticSurgeryProfile F δ)
    (s : RegularSlice F.observation) (y : s.stage.Carrier)
    (hy : (H.parameters.neckRadius s.time ^ 2)⁻¹ < metricScalarAt s.metric y) :
    ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness s.metric H.epsilon H.C1 H.C2 y,
      W.capTubeHasNeckChart H.epsilon := by
  have key : ∀ (Y : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (hY : postStage F.observation s.time = Y)
      (m : Y.Metric), HEq (postMetric F.observation s.time) m → ∀ z : Y.Carrier,
      (H.parameters.neckRadius s.time ^ 2)⁻¹ < metricScalarAt m z →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness m H.epsilon H.C1 H.C2 z,
        W.capTubeHasNeckChart H.epsilon := by
    intro Y hY m hm z hz
    subst hY
    have := eq_of_heq hm
    subst this
    exact H.canonical s.time s.positive.le z hz
  exact key s.stage (postStage_regularSlice F.observation s) s.metric
    (postMetric_regularSlice F.observation s) y hy

theorem exists_spatialCanonicalWitness_of_intermediate_scalar {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (H : AnalyticSurgeryProfile F δ)
    (s : RegularSlice F.observation) (y : s.stage.Carrier) {Q : ℝ}
    (hmid : metricScalarAt s.metric y ≤ (H.parameters.neckRadius s.time ^ 2)⁻¹ →
      Q ≤ metricScalarAt s.metric y →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness s.metric H.epsilon H.C1 H.C2 y,
        W.capTubeHasNeckChart H.epsilon)
    (hQ : Q ≤ metricScalarAt s.metric y) :
    ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness s.metric H.epsilon H.C1 H.C2 y,
      W.capTubeHasNeckChart H.epsilon := by
  by_cases h : (H.parameters.neckRadius s.time ^ 2)⁻¹ < metricScalarAt s.metric y
  · exact slice_canonical_above_neck H s y h
  · exact hmid (not_lt.mp h) hQ

end DifferentialGeometry.RicciFlow.LongTime
