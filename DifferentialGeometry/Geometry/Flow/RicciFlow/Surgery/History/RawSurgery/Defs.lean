module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.SurgeryEventControl

public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
universe u

structure RawSurgery (P : OrientedThreeStage.{u}) (g : P.Metric) where
  tower : RetainedCoreObservationTower P g
  event_control : ∀ n, DifferentialGeometry.RicciFlow.Surgery.HistoryEventControl (tower.history n)

namespace RawSurgery
variable {P : OrientedThreeStage.{u}} {g : P.Metric}

abbrev observation (F : RawSurgery P g) : ObservationTower P g :=
  F.tower.toObservationTower

def initial (F : RawSurgery P g) (b : ℝ) (hb : 0 ≤ b) :
    InitialIdentification P g (F.observation.observe b hb) :=
  F.observation.observeInitial b hb

end RawSurgery
end DifferentialGeometry.RicciFlow.Surgery
