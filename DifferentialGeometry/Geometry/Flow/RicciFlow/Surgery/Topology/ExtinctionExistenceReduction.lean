module

public import Mathlib.Tactic.Linarith
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.ExtinctionTimeBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreUniformRecords
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.InitialScalarBarrier
public import DifferentialGeometry.Geometry.Curvature.ScalarLowerBound

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_initialScalarBarrier_of_compact
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 M] [CompactSpace M] [T2Space M]
    [Nonempty M] (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) :
    ∃ c : ℝ, 0 < c ∧ Extinction.Families.InitialScalarBarrier g c := by
  obtain ⟨c, hc, hbar⟩ :=
    DifferentialGeometry.Geometry.Curvature.exists_pos_scalarBarrier_of_compact
      (fun x => DifferentialGeometry.Geometry.Curvature.metricScalarAt g x)
      (DifferentialGeometry.Geometry.Curvature.metricScalar_smooth g).continuous
  exact ⟨c, hc, hbar⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_poincare_controlled_extinction_of_retainedCoreTower_scalarLowerBound
    {M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3}
    [SimplyConnectedSpace M.Carrier]
    {g : SmoothRiemannianMetric (𝓡 3) M.Carrier}
    (T : RetainedCoreObservationTower
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hbfr : T.hasBoundaryFrameReversing) (hctrl : T.hasPoincareStandardDiscarded)
    (parameters : ℝ → CutoffParameters)
    (cutoff : ∀ (b : ℝ) (hb : 0 < b),
      ∀ i : Fin (T.toObservationTower.observe b hb.le).eventCount,
        GeometricCutoffRecord (T.toObservationTower.observe b hb.le) i (parameters b))
    {c : ℝ} (hc : 0 < c)
    (hscalar : ∀ (b : ℝ) (hb : 0 < b),
      Extinction.Families.HistoryScalarLowerBound (T.toObservationTower.observe b hb.le) c) :
    Nonempty (PoincareControlledExtinction M.toClosedOrientedManifold g) :=
  letI : ConnectedSpace
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Carrier :=
    M.connected
  letI : SimplyConnectedSpace
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Carrier :=
    inferInstanceAs (SimplyConnectedSpace M.Carrier)
  (T.toObservationTower.uniformRecordsAbove_of_scalarLowerBound parameters cutoff hc hscalar).elim
    fun _ h => exists_poincare_controlled_extinction_of_extinctObservationTower M g
      (hasExtinctObservationTower_of_retainedCoreTower_uniformRecordsAbove M g T hbfr hctrl h)

end DifferentialGeometry.RicciFlow.Surgery
