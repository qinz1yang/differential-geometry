module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitInterfaceProps
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.VolumeBridgeLateMain

public section

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem normalizedVolumeBounded_of_lateEventBound {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hBLate : ∃ T : ℝ, ∀ n (i : Fin (F.tower.history n).eventCount),
      T ≤ (F.tower.history n).toHistory.time i.succ →
      ∃ K : Set ((F.tower.history n).toHistory.event i).incoming.terminalRegularOpen, IsCompact K ∧
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((F.tower.history n).toHistory.stage i.succ).Carrier
            ((F.tower.history n).toHistory.event i).outputMetric univ ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            ((F.tower.history n).toHistory.event i).incoming.terminalRegularOpen
            ((F.tower.history n).toHistory.event i).terminal.metric K) :
    NormalizedVolumeBounded Hp :=
  normalized_volume_bounded_of_lateEventBound Hp hBLate

end DifferentialGeometry.RicciFlow.LongTime
