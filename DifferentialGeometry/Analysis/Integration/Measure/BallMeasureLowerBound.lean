import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import DifferentialGeometry.Analysis.Integration.Measure.NormalizedHausdorffMeasure
import DifferentialGeometry.Geometry.Comparison.Volume.Model
import DifferentialGeometry.Analysis.Integration.Measure.HausdorffImage

set_option autoImplicit false

noncomputable section

open Set Metric MeasureTheory
open scoped NNReal ENNReal
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

namespace DifferentialGeometry.RicciFlow.LongTime

theorem volume_euclidean_ball_three (v : EuclideanSpace ℝ (Fin 3)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (ball v ρ) = ENNReal.ofReal (euclideanUnitBallVolume 3 * ρ ^ 3) := by
  rw [EuclideanSpace.volume_ball, Fintype.card_fin]
  have hω : 0 ≤ euclideanUnitBallVolume 3 := by
    unfold euclideanUnitBallVolume
    exact div_nonneg (by positivity) (Real.Gamma_nonneg_of_nonneg (by positivity))
  rw [ENNReal.ofReal_mul hω, ← ENNReal.ofReal_pow hρ, mul_comm]
  congr 2

theorem ball_le_normalizedHausdorffMeasure_three
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → EuclideanSpace ℝ (Fin 3)} {s : Set X} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) (hK : 0 < K)
    {v : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ} (hρ : 0 ≤ ρ) (himage : ball v ρ ⊆ f '' s) :
    ENNReal.ofReal (euclideanUnitBallVolume 3 * ρ ^ 3) / (K : ℝ≥0∞) ^ 3 ≤
      normalizedHausdorffMeasure 3 s := by
  exact DifferentialGeometry.Analysis.le_normalizedHausdorffMeasure_of_lipschitzOn_image
    (n := 3) (by norm_num) hf hK hρ himage

end DifferentialGeometry.RicciFlow.LongTime
