module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.VolumeBridgeAlign
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventData

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem normalizedVolumeBounded {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ) :
    NormalizedVolumeBounded Hp :=
  normalizedVolumeBounded_of_eventBound Hp
    (fun n i => event_volume_le_compact (Hp.records n i))

end DifferentialGeometry.RicciFlow.LongTime
