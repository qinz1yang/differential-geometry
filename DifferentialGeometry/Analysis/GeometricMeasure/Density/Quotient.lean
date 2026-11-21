module

public import DifferentialGeometry.Analysis.GeometricMeasure.Density.Basic
public import DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure.Measure

@[expose] public section

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure

theorem densityQuotient_eq {N : ℕ} (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) (ρ : ℝ) :
    dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x ρ =
      μ (closedBall x ρ) /
        (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal ρ ^ n) := by
  rw [dimensionalDensityQuotient, univ_inter, ENNReal.rpow_natCast]
  rfl

end DifferentialGeometry.Analysis.GeometricMeasure
