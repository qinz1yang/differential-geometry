import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HShiftReduceV4_S137
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.PrefixTrace_S106
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.SeedRestrictionBounds_CX2

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

def towerIdx_S137 (s : RegularSlice F.observation)
    (m : Fin ((sliceHistoryR_O3 F s).eventCount + 1)) :
    Fin ((sliceTowerHistory_CX2 s).eventCount + 1) :=
  Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ (sliceStageR_O3 F s).isLt)) m

theorem towerIdx_mono_S137 (s : RegularSlice F.observation)
    {m m' : Fin ((sliceHistoryR_O3 F s).eventCount + 1)} (h : m ≤ m') :
    towerIdx_S137 s m ≤ towerIdx_S137 s m' :=
  Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp h)

def towerTrace_S137 (s : RegularSlice F.observation)
    {first : Fin ((sliceHistoryR_O3 F s).eventCount + 1)}
    {x : ((sliceHistoryR_O3 F s).toHistory.stage (Fin.last (sliceHistoryR_O3 F s).eventCount)).Carrier}
    (B : BackwardPointTrace (sliceHistoryR_O3 F s).toHistory first
      (Fin.last (sliceHistoryR_O3 F s).eventCount) (Fin.le_last _) x) :
    BackwardPointTrace (sliceTowerHistory_CX2 s) (towerIdx_S137 s first)
      (towerIdx_S137 s (Fin.last (sliceHistoryR_O3 F s).eventCount))
      (towerIdx_mono_S137 s (Fin.le_last _)) x :=
  (F.tower.history (sliceIndexR_O3 F s)).backwardPointTraceOfPrefix (sliceStageR_O3 F s) B

theorem towerTrace_point_prefixTrace_S137 (s : RegularSlice F.observation)
    {first : Fin ((sliceTowerHistory_CX2 s).eventCount + 1)}
    {x : ((sliceTowerHistory_CX2 s).stage (towerIdx_S137 s (Fin.last (sliceHistoryR_O3 F s).eventCount))).Carrier}
    {hle : first ≤ towerIdx_S137 s (Fin.last (sliceHistoryR_O3 F s).eventCount)}
    (Y : BackwardPointTrace (sliceTowerHistory_CX2 s) first
      (towerIdx_S137 s (Fin.last (sliceHistoryR_O3 F s).eventCount)) hle x)
    (j : Fin (sliceHistoryR_O3 F s).eventCount)
    (hfj : first ≤ towerIdx_S137 s j.succ)
    (m : Fin ((sliceTowerHistory_CX2 s).eventCount + 1))
    (h1 : towerIdx_S137 s j.succ ≤ m) (h2 : m ≤ towerIdx_S137 s (Fin.last (sliceHistoryR_O3 F s).eventCount)) :
    (towerTrace_S137 s (prefixTrace_S106 (F.tower.history (sliceIndexR_O3 F s)) (sliceStageR_O3 F s)
      Y j hfj)).point m h1 h2 = Y.point m (hfj.trans h1) h2 := rfl

end DifferentialGeometry.RicciFlow.LongTime
