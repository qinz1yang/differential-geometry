module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import DifferentialGeometry.Analysis.Integration.Measure.NormalizedHausdorffMeasure
public import DifferentialGeometry.Geometry.Comparison.Volume.Model

public section

section

set_option autoImplicit false

noncomputable section

open Set Metric MeasureTheory
open scoped NNReal ENNReal
open DifferentialGeometry.Geometry.Comparison.Volume.Model

namespace DifferentialGeometry.Analysis

private theorem volume_ball_eq_ofReal_euclideanUnitBallVolume {n : ℕ} (hn : 1 ≤ n)
    (v : EuclideanSpace ℝ (Fin n)) {rho : ℝ} (hrho : 0 ≤ rho) :
    volume (Metric.ball v rho) =
      ENNReal.ofReal (euclideanUnitBallVolume n * rho ^ n) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [EuclideanSpace.volume_ball, Fintype.card_fin]
  change (ENNReal.ofReal rho) ^ n *
      ENNReal.ofReal (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) =
    ENNReal.ofReal (euclideanUnitBallVolume n * rho ^ n)
  have hω : 0 ≤ Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by
    simpa only [euclideanUnitBallVolume] using (euclideanUnitBallVolume_pos n).le
  unfold euclideanUnitBallVolume
  rw [ENNReal.ofReal_mul hω, ← ENNReal.ofReal_pow hrho, mul_comm]

theorem le_normalizedHausdorffMeasure_of_lipschitzOn_image
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} (hn : 1 ≤ n)
    {f : X → EuclideanSpace ℝ (Fin n)} {s : Set X} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) (hK : 0 < K)
    {v : EuclideanSpace ℝ (Fin n)} {rho : ℝ} (hrho : 0 ≤ rho)
    (himage : Metric.ball v rho ⊆ f '' s) :
    ENNReal.ofReal (euclideanUnitBallVolume n * rho ^ n) / (K : ℝ≥0∞) ^ n ≤
      normalizedHausdorffMeasure n s := by
  have h := (measure_mono (μ := normalizedHausdorffMeasure n) himage).trans
    (normalizedHausdorffMeasure_image_le hf n)
  rw [normalizedHausdorffMeasure_euclidean,
    volume_ball_eq_ofReal_euclideanUnitBallVolume hn v hrho] at h
  apply (ENNReal.div_le_iff_le_mul (Or.inl (pow_ne_zero _ (by exact_mod_cast hK.ne')))
    (Or.inl (ENNReal.pow_ne_top ENNReal.coe_ne_top))).mpr
  simpa only [mul_comm] using h

end DifferentialGeometry.Analysis

end
end

set_option autoImplicit false

noncomputable section

open Set Metric MeasureTheory
open scoped NNReal ENNReal
open DifferentialGeometry.Geometry.Comparison.Volume.Model

namespace DifferentialGeometry.Analysis.Integration.Measure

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

end DifferentialGeometry.Analysis.Integration.Measure
