module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PrefixTrace

public import Mathlib.Order.Fin.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

def towerIdx (s : RegularSlice F.observation)
    (m : Fin ((sliceHistory F s).eventCount + 1)) :
    Fin ((sliceTowerHistory s).eventCount + 1) :=
  Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ (sliceStage F s).isLt)) m

def towerTrace (s : RegularSlice F.observation)
    {first : Fin ((sliceHistory F s).eventCount + 1)}
    {x : ((sliceHistory F s).toHistory.stage (Fin.last (sliceHistory F s).eventCount)).Carrier}
    (B : BackwardPointTrace (sliceHistory F s).toHistory first
      (Fin.last (sliceHistory F s).eventCount) (Fin.le_last _) x) :
    BackwardPointTrace (sliceTowerHistory s) (towerIdx s first)
      (towerIdx s (Fin.last (sliceHistory F s).eventCount))
      ((Fin.castLE_le_castLE_iff _).mpr (Fin.le_last _)) x :=
  (F.tower.history (sliceIndex F s)).backwardPointTraceOfPrefix (sliceStage F s) B

end DifferentialGeometry.RicciFlow.LongTime
