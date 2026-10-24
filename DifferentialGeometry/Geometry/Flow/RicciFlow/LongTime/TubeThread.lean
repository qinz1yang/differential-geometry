import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PrefixTrace
import DifferentialGeometry.Topology.ThreeManifold.EventData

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

theorem towerIdx_mono (s : RegularSlice F.observation)
    {m m' : Fin ((sliceHistory F s).eventCount + 1)} (h : m ≤ m') :
    towerIdx s m ≤ towerIdx s m' :=
  Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp h)

def towerTrace (s : RegularSlice F.observation)
    {first : Fin ((sliceHistory F s).eventCount + 1)}
    {x : ((sliceHistory F s).toHistory.stage (Fin.last (sliceHistory F s).eventCount)).Carrier}
    (B : BackwardPointTrace (sliceHistory F s).toHistory first
      (Fin.last (sliceHistory F s).eventCount) (Fin.le_last _) x) :
    BackwardPointTrace (sliceTowerHistory s) (towerIdx s first)
      (towerIdx s (Fin.last (sliceHistory F s).eventCount))
      (towerIdx_mono s (Fin.le_last _)) x :=
  (F.tower.history (sliceIndex F s)).backwardPointTraceOfPrefix (sliceStage F s) B

theorem towerTrace_point_prefixTrace (s : RegularSlice F.observation)
    {first : Fin ((sliceTowerHistory s).eventCount + 1)}
    {x : ((sliceTowerHistory s).stage (towerIdx s (Fin.last (sliceHistory F s).eventCount))).Carrier}
    {hle : first ≤ towerIdx s (Fin.last (sliceHistory F s).eventCount)}
    (Y : BackwardPointTrace (sliceTowerHistory s) first
      (towerIdx s (Fin.last (sliceHistory F s).eventCount)) hle x)
    (j : Fin (sliceHistory F s).eventCount)
    (hfj : first ≤ towerIdx s j.succ)
    (m : Fin ((sliceTowerHistory s).eventCount + 1))
    (h1 : towerIdx s j.succ ≤ m) (h2 : m ≤ towerIdx s (Fin.last (sliceHistory F s).eventCount)) :
    (towerTrace s (prefixTrace (F.tower.history (sliceIndex F s)) (sliceStage F s)
      Y j hfj)).point m h1 h2 = Y.point m (hfj.trans h1) h2 := rfl

end DifferentialGeometry.RicciFlow.LongTime
