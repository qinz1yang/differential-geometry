import DifferentialGeometry.Geometry.Collapse.GraphThresholdDisjEND0
import DifferentialGeometry.Geometry.Collapse.ThresholdDisjunctiveApplications
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateDecomposition
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.RouteWLateSequenceC11R
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.A12Enhanced

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

theorem geometrizes_of_metric_END0
    (M : ConnectedClosedOrientedManifold.{0} 3)
    (g : (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric) :
    Geometrizes M := by
  obtain ⟨δ, F, _, _, _, _, tests⟩ := LongTime.exists_surgery_with_late_sequence_tests_C11R
    exists_surgery_with_decaying_accuracy_enhanced
    (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g lateDerivativeOrder
    (le_refl lateDerivativeOrder)
  exact geometrizes_of_late_slice_supply M F
    (components_geometrize_of_late_sequence_tests_of_static_disj F lateDerivativeOrder
      (exists_graph_threshold_disj_END0 lateDerivativeOrder
        staticDerivativeOrder_le_lateDerivativeOrder) tests)

end DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.Topology.ThreeManifold

theorem geometrization_zero_END0 (M : ConnectedClosedOrientedManifold.{0} 3) : Geometrizes M := by
  obtain ⟨g⟩ := Geometry.nonempty_smoothRiemannianMetric_of_compact (𝓡 3) (M := M.Carrier)
  exact DifferentialGeometry.RicciFlow.LongTime.geometrizes_of_metric_END0 M g

theorem geometrization_conjecture_zero_END0 : GeometrizationConjecture.{0} :=
  geometrization_zero_END0

theorem smooth_geometrization_conjecture_zero_END0 : SmoothGeometrizationConjecture.{0} :=
  geometrizationConjecture_iff_smooth.mp geometrization_conjecture_zero_END0

end DifferentialGeometry.Topology.ThreeManifold
