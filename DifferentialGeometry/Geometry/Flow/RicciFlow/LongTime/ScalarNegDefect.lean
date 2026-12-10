module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceDefectQuad
public import DifferentialGeometry.Geometry.Curvature.RicciBounds

public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem scalar_nonpos_of_quad_defect {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (g : P.Metric)
    (q : P.Carrier) {c η : ℝ} (hc : 0 < c) (hη : η ≤ 1)
    (hdef : ∀ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q,
      |2 * c * ricciTensor g q V V + g.inner q V V| ≤ η * g.inner q V V) :
    metricScalarAt g q ≤ 0 := by
  refine (DifferentialGeometry.Geometry.Curvature.scalar_le_neg_of_quad_defect g q hc hdef).trans ?_
  have : 0 ≤ 3 / (2 * c) * (1 - η) := mul_nonneg (by positivity) (by linarith)
  linarith

theorem scalar_nonpos_of_slice_defect {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {T : ObservationTower P g} (s : RegularSlice T) (q : s.stage.Carrier)
    (hD : NormalizedRicciDefect s q ≤ 1) : metricScalarAt s.metric q ≤ 0 :=
  scalar_nonpos_of_quad_defect s.metric q s.positive hD (slice_defect_quad s q)

end DifferentialGeometry.RicciFlow.LongTime
