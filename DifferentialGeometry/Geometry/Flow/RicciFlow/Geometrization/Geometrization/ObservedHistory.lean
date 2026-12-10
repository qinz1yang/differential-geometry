module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ObservedHistory
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.OrientedReconstruction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization
universe u

namespace HistoryReconstruction
variable {H : RicciFlow.EventData.ObservedHistory.{u}}

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryReconstruction.stages (K : Surgery.Topology.HistoryReconstruction H)
    (final : ThreeManifold.ComponentsGeometrize (H.stage (Fin.last H.eventCount)).toClosedOrientedManifold)
    (j : Fin (H.eventCount + 1)) :
    ThreeManifold.ComponentsGeometrize (H.stage j).toClosedOrientedManifold := by
  induction j using Fin.reverseInduction with
  | last => exact final
  | cast i ih =>
    exact (K.reconstruction i).componentsGeometrize ih (K.discarded i) (K.cycles i)

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryReconstruction.initial {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (K : Surgery.Topology.HistoryReconstruction H) (A : InitialIdentification P g H)
    (final : ThreeManifold.ComponentsGeometrize (H.stage (Fin.last H.eventCount)).toClosedOrientedManifold) :
    ThreeManifold.ComponentsGeometrize P.toClosedOrientedManifold :=
  ThreeManifold.componentsGeometrize_of_orientedDiffeomorph (Surgery.Topology.HistoryReconstruction.initialOrientedDiffeomorph A)
    (K.stages final 0)

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryReconstruction.geometrizes (M : ConnectedClosedOrientedManifold.{u} 3)
    {g : (ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric}
    (K : Surgery.Topology.HistoryReconstruction H)
    (A : InitialIdentification
      (ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g H)
    (final : ThreeManifold.ComponentsGeometrize (H.stage (Fin.last H.eventCount)).toClosedOrientedManifold) :
    ThreeManifold.Geometrizes M := by
  apply (ThreeManifold.componentsGeometrize_iff M).mp
  simpa only [ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold_toClosedOrientedManifold]
    using K.initial A final

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryReconstruction.terminal (M : ConnectedClosedOrientedManifold.{u} 3)
    {g : (ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric}
    (K : Surgery.Topology.HistoryReconstruction H)
    (A : InitialIdentification
      (ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g H)
    (empty : IsEmpty (H.stage (Fin.last H.eventCount)).Carrier) : ThreeManifold.Geometrizes M := by
  let : IsEmpty (H.stage (Fin.last H.eventCount)).toClosedOrientedManifold.Carrier := empty
  exact K.geometrizes M A (ThreeManifold.componentsGeometrize_of_isEmpty _)

end HistoryReconstruction

theorem geometrizes_of_observation_supplies
    (M : ConnectedClosedOrientedManifold.{u} 3)
    {g : (ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric}
    (T : ObservationTower
      (ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (topology : Surgery.Topology.ObservedTopologySupply T) (late : Surgery.Topology.LateComponentSupply T) :
    ThreeManifold.Geometrizes M := by
  rcases DifferentialGeometry.RicciFlow.Surgery.marked_late_or_empty_prefixes T with
    ⟨a, ha, A, _, hempty, _⟩ | hlate
  · obtain ⟨K⟩ := topology a ha
    exact K.terminal M A (hempty a ha le_rfl)
  · obtain ⟨B, hB⟩ := late
    obtain ⟨t, ht, A, hBt, hregular, hslab, _, hnonempty⟩ := hlate B
    obtain ⟨K⟩ := topology t ht.le
    exact K.geometrizes M A (hB t ht hBt hregular hslab hnonempty)

theorem geometrizes_of_rawSurgery_supplies
    (M : ConnectedClosedOrientedManifold.{u} 3)
    {g : (ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery
      (ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (topology : Surgery.Topology.ObservedTopologySupply F.observation)
    (late : Surgery.Topology.LateComponentSupply F.observation) : ThreeManifold.Geometrizes M :=
  geometrizes_of_observation_supplies M F.observation topology late

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization
