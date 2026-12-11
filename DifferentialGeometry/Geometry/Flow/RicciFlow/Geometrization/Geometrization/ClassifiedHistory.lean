module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.SmoothReconstruction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.StandardCertificates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ObservedHistory
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization
universe u

private theorem componentsGeometrize_history (H : RicciFlow.EventData.ObservedHistory.{u})
    (completion : (i : Fin H.eventCount) → ThreeManifold.Surgery.SmoothCutCapCompletion (H.event i).transition)
    (discarded : ∀ i : Fin H.eventCount,
      ThreeManifold.ComponentsGeometrize (H.event i).discarded.toClosedOrientedManifold)
    (cycles : ∀ _i : Fin H.eventCount, ThreeManifold.Geometrizes (sphereTwoTimesCircleLift.ulift.{0, u}))
    (final : ThreeManifold.ComponentsGeometrize (H.stage (Fin.last H.eventCount)).toClosedOrientedManifold)
    (j : Fin (H.eventCount + 1)) :
    ThreeManifold.ComponentsGeometrize (H.stage j).toClosedOrientedManifold := by
  induction j using Fin.reverseInduction with
  | last => exact final
  | cast i ih =>
    exact componentsGeometrize_of_cutCap
      (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition
        (H.event i).transition (completion i)) ih (discarded i) (cycles i)

private theorem geometrizes_of_smooth_history (M : ConnectedClosedOrientedManifold.{u} 3)
    {g : (ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric}
    (H : RicciFlow.EventData.ObservedHistory.{u})
    (A : InitialIdentification
      (ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g H)
    (completion : (i : Fin H.eventCount) → ThreeManifold.Surgery.SmoothCutCapCompletion (H.event i).transition)
    (discarded : ∀ i : Fin H.eventCount,
      ThreeManifold.ComponentsGeometrize (H.event i).discarded.toClosedOrientedManifold)
    (cycles : ∀ _i : Fin H.eventCount, ThreeManifold.Geometrizes (sphereTwoTimesCircleLift.ulift.{0, u}))
    (final : ThreeManifold.ComponentsGeometrize (H.stage (Fin.last H.eventCount)).toClosedOrientedManifold) :
    ThreeManifold.Geometrizes M := by
  have h0 := componentsGeometrize_history H completion discarded cycles final 0
  have hM := ThreeManifold.componentsGeometrize_of_orientedDiffeomorph
    (Surgery.Topology.HistoryReconstruction.initialOrientedDiffeomorph A) h0
  apply (ThreeManifold.componentsGeometrize_iff M).mp
  simpa only [ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold_toClosedOrientedManifold] using hM

theorem geometrizes_of_raw_observation
    (M : ConnectedClosedOrientedManifold.{u} 3)
    {g : (ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric}
    (F : RawSurgery
      (ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (standard : ThreeManifold.StandardFactorEndpoints.{u}) (b : ℝ) (hb : 0 ≤ b)
    (final : ThreeManifold.ComponentsGeometrize
      ((F.observation.observe b hb).stage
        (Fin.last (F.observation.observe b hb).eventCount)).toClosedOrientedManifold) :
    ThreeManifold.Geometrizes M := by
  have hcompletion := F.tower.hasCutCapCompletion_toObservationTower
    (fun n i => (F.event_control n i).2.1) b hb
  have hdiscard := F.tower.poincareStandardDiscarded_toObservationTower
    (fun n i => (F.event_control n i).2.2) b hb
  exact geometrizes_of_smooth_history M (F.observation.observe b hb) (F.initial b hb)
    (fun i => (hcompletion i).some)
    (fun i C => geometrizes_of_poincareStandard standard _ (hdiscard i C))
    (fun _ => ThreeManifold.cycle_geometrizes_of_standard standard) final

theorem geometrizes_of_raw_terminal
    (M : ConnectedClosedOrientedManifold.{u} 3)
    {g : (ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric}
    (F : RawSurgery
      (ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (standard : ThreeManifold.StandardFactorEndpoints.{u}) (b : ℝ) (hb : 0 ≤ b)
    (empty : IsEmpty ((F.observation.observe b hb).stage
      (Fin.last (F.observation.observe b hb).eventCount)).Carrier) : ThreeManifold.Geometrizes M := by
  let : IsEmpty ((F.observation.observe b hb).stage
    (Fin.last (F.observation.observe b hb).eventCount)).toClosedOrientedManifold.Carrier := empty
  exact geometrizes_of_raw_observation M F standard b hb (ThreeManifold.componentsGeometrize_of_isEmpty _)

theorem geometrizes_of_raw_standard_late
    (M : ConnectedClosedOrientedManifold.{u} 3)
    {g : (ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric}
    (F : RawSurgery
      (ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (standard : ThreeManifold.StandardFactorEndpoints.{u}) (late : Surgery.Topology.LateComponentSupply F.observation) :
    ThreeManifold.Geometrizes M := by
  rcases DifferentialGeometry.RicciFlow.Surgery.marked_late_or_empty_prefixes F.observation with
    ⟨a, ha, _, _, hempty, _⟩ | hlate
  · exact geometrizes_of_raw_terminal M F standard a ha (hempty a ha le_rfl)
  · obtain ⟨B, hB⟩ := late
    obtain ⟨t, ht, _, hBt, hregular, hslab, _, hnonempty⟩ := hlate B
    exact geometrizes_of_raw_observation M F standard t ht.le
      (hB t ht hBt hregular hslab hnonempty)

theorem geometrizes_of_raw_components
    (M : ConnectedClosedOrientedManifold.{u} 3)
    {g : (ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric}
    (F : RawSurgery
      (ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (b : ℝ) (hb : 0 ≤ b)
    (final : ThreeManifold.ComponentsGeometrize
      ((F.observation.observe b hb).stage
        (Fin.last (F.observation.observe b hb).eventCount)).toClosedOrientedManifold) :
    ThreeManifold.Geometrizes M :=
  geometrizes_of_raw_observation M F standardFactorEndpoints b hb final

theorem geometrizes_of_raw_empty
    (M : ConnectedClosedOrientedManifold.{u} 3)
    {g : (ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric}
    (F : RawSurgery
      (ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (b : ℝ) (hb : 0 ≤ b)
    (empty : IsEmpty ((F.observation.observe b hb).stage
      (Fin.last (F.observation.observe b hb).eventCount)).Carrier) : ThreeManifold.Geometrizes M :=
  geometrizes_of_raw_terminal M F standardFactorEndpoints b hb empty

theorem geometrizes_of_raw_late
    (M : ConnectedClosedOrientedManifold.{u} 3)
    {g : (ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric}
    (F : RawSurgery
      (ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (late : Surgery.Topology.LateComponentSupply F.observation) : ThreeManifold.Geometrizes M :=
  geometrizes_of_raw_standard_late M F standardFactorEndpoints late

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization
