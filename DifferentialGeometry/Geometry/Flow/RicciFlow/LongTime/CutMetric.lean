module

public import DifferentialGeometry.Geometry.Metric.Pullback.CutPiece
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutGeometry

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem exists_inducedCutMetrics_componentMetric {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (s : RegularSlice F.observation)
    (C : ConnectedComponents s.stage.Carrier)
    (D : TorusDecomposition (s.stage.toClosedOrientedManifold.component C)) :
    ∃ met : ∀ i : Fin D.components.count,
        SmoothRiemannianMetric (D.component i).model (D.component i).Carrier,
      ∀ i, isInducedCutMetric (s.componentMetric C) D i (met i) :=
  ⟨fun i => Geometry.Metric.Pullback.cutMetric (s.componentMetric C) D i,
    fun i => Geometry.Metric.Pullback.isInducedCutMetric_cutMetric (s.componentMetric C) D i⟩

theorem exists_inducedCutMetrics_forall_slices {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (slices : ℕ → RegularSlice F.observation) :
    ∀ j (C : ConnectedComponents (slices j).stage.Carrier)
      (D : TorusDecomposition ((slices j).stage.toClosedOrientedManifold.component C)),
      ∃ met : ∀ i : Fin D.components.count,
          SmoothRiemannianMetric (D.component i).model (D.component i).Carrier,
        ∀ i, isInducedCutMetric ((slices j).componentMetric C) D i (met i) :=
  fun j C D => exists_inducedCutMetrics_componentMetric (slices j) C D

end DifferentialGeometry.RicciFlow.LongTime
