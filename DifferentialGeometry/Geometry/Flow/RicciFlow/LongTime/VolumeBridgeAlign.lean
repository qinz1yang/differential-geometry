import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitInterfaceProps
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.VolumeBridgeMain
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

private local instance sigmaCompactTRO_S10'' {Q : OrientedThreeStage.{u}} {a s : ℝ}
    (G : Q.IncomingSlab a s) : SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      G.terminalRegularOpen.isOpen)

theorem normalizedTotalVolume_eq_S13_S10 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {T : ObservationTower P g} (s : RegularSlice T) :
    normalizedTotalVolume s = normalizedTotalVolume_S13 s := rfl

theorem normalizedVolumeBounded_S13_of_eventBound {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hB : ∀ n (i : Fin (F.tower.history n).eventCount),
      ∃ K : Set ((F.tower.history n).toHistory.event i).incoming.terminalRegularOpen, IsCompact K ∧
        riemannianVolumeMeasure ThreeModel ((F.tower.history n).toHistory.stage i.succ).Carrier
            ((F.tower.history n).toHistory.event i).outputMetric univ ≤
          riemannianVolumeMeasure ThreeModel
            ((F.tower.history n).toHistory.event i).incoming.terminalRegularOpen
            ((F.tower.history n).toHistory.event i).terminal.metric K) :
    NormalizedVolumeBounded Hp :=
  normalized_volume_bounded_of_eventBound Hp hB

end DifferentialGeometry.RicciFlow.LongTime
