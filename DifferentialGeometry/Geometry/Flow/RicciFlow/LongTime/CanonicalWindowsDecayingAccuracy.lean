import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OfSupplies
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalWindowsSupply
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.RicciFlow.Surgery.Topology Set

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_surgery_with_decaying_accuracy_of_diagonal_windows
    {P : OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (p : ℕ → CutoffParameters)
    (old : ∀ n (i : Fin (F.tower.history n).eventCount),
      GeometricCutoffRecord (F.tower.history n).toHistory i (p n))
    (hwin : ∀ n i b, ((old n i).static b).hasCanonicalWindow)
    (hstatic : ∀ n, (p n).fixed = (p 0).fixed ∧ (p n).modelRadius = (p 0).modelRadius ∧
      (p n).modelOrder = (p 0).modelOrder ∧ (p n).modelAccuracy = (p 0).modelAccuracy ∧
      (p n).recenterConstant = (p 0).recenterConstant)
    (hcompat : ∀ m k : ℕ, m ≤ k → ∀ t ∈ Icc (0 : ℝ) (m : ℝ),
      (p m).delta t = (p k).delta t ∧ (p m).neckRadius t = (p k).neckRadius t ∧
      (p m).protectedRadius t = (p k).protectedRadius t)
    (htime : ∀ n (i : Fin (F.tower.history n).eventCount),
      (F.tower.history n).toHistory.time i.succ ≤ (n : ℝ))
    (eps C1 C2 : ℝ) (κ : ℝ → ℝ) (α : ℝ → ℝ → ℝ)
    (hδ : AccuracyDecaySupply (CutoffParameters.diagonal p).delta)
    (hrad : RadiusAntitoneSupply (CutoffParameters.diagonal p))
    (hconst : CanonicalConstantsSupply eps C1 C2)
    (hcan : CanonicalSupply F (CutoffParameters.diagonal p).neckRadius eps C1 C2)
    (hnc : NoncollapseSupply F κ eps)
    (hacc : LargerBallAccuracySupply (CutoffParameters.diagonal p).delta α)
    (hLB : LargerBallScalarLargeSupply F (CutoffParameters.diagonal p).delta α)
    (hrcs : RecentCutoffSupply (diagonalRecords F p old hstatic hcompat htime)) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ :=
  exists_surgery_with_decaying_accuracy_of_data F (CutoffParameters.diagonal p)
    (diagonalRecords F p old hstatic hcompat htime) eps C1 C2 κ α hδ hrad
    (canonicalWindowsSupply_of_diagonal F p old hwin hstatic hcompat htime)
    hconst hcan hnc hacc hLB hrcs

end DifferentialGeometry.RicciFlow.LongTime
