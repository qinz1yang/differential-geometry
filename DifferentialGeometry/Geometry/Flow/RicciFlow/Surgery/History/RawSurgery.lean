module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CoherentSurgeryTower

public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
universe u

namespace RawSurgery
variable {P : OrientedThreeStage.{u}} {g : P.Metric}

def ofInitial (P : OrientedThreeStage.{u}) (g : P.Metric) : RawSurgery P g where
  tower := DifferentialGeometry.RicciFlow.Surgery.general_retained_core_tower P g
  event_control := DifferentialGeometry.RicciFlow.Surgery.general_retained_core_tower_control P g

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
