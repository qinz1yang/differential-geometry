import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventVolume
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.VolumeBridgeAlign
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

private local instance sigmaCompactTRO_UC {Q : OrientedThreeStage.{u}} {a s : ℝ}
    (G : Q.IncomingSlab a s) : SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      G.terminalRegularOpen.isOpen)

theorem normalizedVolumeBounded {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ) :
    NormalizedVolumeBounded Hp :=
  normalizedVolumeBounded_S13_of_eventBound Hp
    (fun n i => event_volume_le_compact (Hp.records n i))

end DifferentialGeometry.RicciFlow.LongTime
