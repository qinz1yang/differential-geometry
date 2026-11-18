module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Geometrization.ObservedHistory
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.OrientedReconstruction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.ThreeManifold
universe u

namespace HistoryReconstruction
variable {H : ObservedHistory.{u}}

theorem stages (K : HistoryReconstruction H)
    (final : ComponentsGeometrize (H.stage (Fin.last H.eventCount)).toClosedOrientedManifold)
    (j : Fin (H.eventCount + 1)) :
    ComponentsGeometrize (H.stage j).toClosedOrientedManifold := by
  induction j using Fin.reverseInduction with
  | last => exact final
  | cast i ih =>
    exact (K.reconstruction i).componentsGeometrize ih (K.discarded i) (K.cycles i)

theorem initial {P : OrientedThreeStage.{u}} {g : P.Metric}
    (K : HistoryReconstruction H) (A : InitialIdentification P g H)
    (final : ComponentsGeometrize (H.stage (Fin.last H.eventCount)).toClosedOrientedManifold) :
    ComponentsGeometrize P.toClosedOrientedManifold :=
  componentsGeometrize_of_orientedDiffeomorph (initialOrientedDiffeomorph A)
    (K.stages final 0)

theorem geometrizes (M : ConnectedClosedOrientedManifold.{u} 3)
    {g : (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric}
    (K : HistoryReconstruction H)
    (A : InitialIdentification
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g H)
    (final : ComponentsGeometrize (H.stage (Fin.last H.eventCount)).toClosedOrientedManifold) :
    Geometrizes M := by
  apply (componentsGeometrize_iff M).mp
  simpa only [OrientedThreeStage.ofClosedOrientedManifold_toClosedOrientedManifold]
    using K.initial A final

theorem terminal (M : ConnectedClosedOrientedManifold.{u} 3)
    {g : (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric}
    (K : HistoryReconstruction H)
    (A : InitialIdentification
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g H)
    (empty : IsEmpty (H.stage (Fin.last H.eventCount)).Carrier) : Geometrizes M := by
  let : IsEmpty (H.stage (Fin.last H.eventCount)).toClosedOrientedManifold.Carrier := empty
  exact K.geometrizes M A (componentsGeometrize_of_isEmpty _)

end HistoryReconstruction

theorem geometrizes_of_observation_supplies
    (M : ConnectedClosedOrientedManifold.{u} 3)
    {g : (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric}
    (T : ObservationTower
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (topology : ObservedTopologySupply T) (late : LateComponentSupply T) :
    Geometrizes M := by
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
    {g : (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery
      (OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (topology : ObservedTopologySupply F.observation)
    (late : LateComponentSupply F.observation) : Geometrizes M :=
  geometrizes_of_observation_supplies M F.observation topology late

end DifferentialGeometry.Topology.ThreeManifold
