module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.SurgeryEventControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CoherentSurgeryTower

public section

set_option autoImplicit false
noncomputable section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
universe u

structure RawSurgery (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) where
  tower : RetainedCoreObservationTower P g
  event_control : ∀ n, DifferentialGeometry.RicciFlow.Surgery.HistoryEventControl (tower.history n)

namespace RawSurgery
variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

abbrev observation (F : RawSurgery P g) : ObservationTower P g :=
  F.tower.toObservationTower

def initial (F : RawSurgery P g) (b : ℝ) (hb : 0 ≤ b) :
    InitialIdentification P g (F.observation.observe b hb) :=
  F.observation.observeInitial b hb

end RawSurgery
end DifferentialGeometry.RicciFlow.Surgery
end

namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
universe u

namespace RawSurgery
variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

def ofInitial (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) : RawSurgery P g where
  tower := DifferentialGeometry.RicciFlow.Surgery.retainedCoreTower P g
  event_control := DifferentialGeometry.RicciFlow.Surgery.retainedCoreTower_control P g

@[ext] theorem ext {F F' : RawSurgery P g} (h : F.tower = F'.tower) : F = F' := by
  cases F
  cases F'
  cases h
  rfl

theorem finite_events (F : RawSurgery P g) (a b : ℝ) :
    (F.observation.eventTimes ∩ Icc a b).Finite :=
  F.observation.eventTimes_finite_Icc a b

theorem event_geometry (F : RawSurgery P g) (n : ℕ)
    (i : Fin (F.tower.history n).eventCount) :
    DifferentialGeometry.RicciFlow.Surgery.MetricEventGeometry
      ((F.tower.history n).coreEvent i).toMetricCutCapEvent :=
  DifferentialGeometry.RicciFlow.Surgery.controlled_event_geometry _ (F.event_control n i)

theorem regular_prefix (F : RawSurgery P g) (B : ℝ) :
    ∃ (t : ℝ) (ht : 0 < t), B < t ∧ t ∉ F.observation.eventTimes ∧
      (F.observation.observe t ht.le).time
        (Fin.last (F.observation.observe t ht.le).eventCount) < t ∧
      Nonempty (InitialIdentification P g (F.observation.observe t ht.le)) :=
  DifferentialGeometry.RicciFlow.Surgery.late_prefix_with_initial F.observation B

end RawSurgery
end DifferentialGeometry.RicciFlow.Surgery
