module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularSlice.Defs

@[expose] public section

noncomputable section

open Set
open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section Slice

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)

def sliceIndex (s : RegularSlice F.observation) : ℕ := Nat.ceil s.time

def sliceTime (s : RegularSlice F.observation) :
    Icc (0 : ℝ) (F.tower.history (sliceIndex F s)).toHistory.horizon :=
  ⟨s.time, s.positive.le, by
    change s.time ≤ (F.tower.history (sliceIndex F s)).horizon
    rw [F.tower.horizon_eq]; exact Nat.le_ceil _⟩

def sliceStage (s : RegularSlice F.observation) :
    Fin ((F.tower.history (sliceIndex F s)).eventCount + 1) :=
  (F.tower.history (sliceIndex F s)).toHistory.activeStage (sliceTime F s)

theorem slice_preceding (s : RegularSlice F.observation) :
    (F.tower.history (sliceIndex F s)).time (sliceStage F s) < s.time :=
  s.preceding

def sliceHistory (s : RegularSlice F.observation) : RetainedCoreHistory.{u} :=
  (F.tower.history (sliceIndex F s)).prefixAt (sliceStage F s)

def sliceSlab (s : RegularSlice F.observation) :
    ((sliceHistory F s).stage (Fin.last (sliceHistory F s).eventCount)).ClosedSlab
      ((sliceHistory F s).time (Fin.last (sliceHistory F s).eventCount)) s.time :=
  (F.tower.history (sliceIndex F s)).toHistory.closedPrefixAt (sliceTime F s)
    (slice_preceding F s)

end Slice

end DifferentialGeometry.RicciFlow.LongTime
