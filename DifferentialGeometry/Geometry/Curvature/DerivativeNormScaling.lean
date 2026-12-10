module

public import DifferentialGeometry.Geometry.Curvature.Metric.CurvatureDerivativeNorm
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Analysis.Real.SqrtBounds

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry
open DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

theorem capScale_le_of_scalar {q ρ C₀ R : ℝ} (hlow : q / 4 ≤ R)
    (hZ0 : R ≤ C₀ / ρ ^ 2) : q ≤ 4 * C₀ / ρ ^ 2 := by
  have h : q / 4 ≤ C₀ / ρ ^ 2 := hlow.trans hZ0
  have : q ≤ 4 * (C₀ / ρ ^ 2) := by linarith
  simpa [mul_div_assoc] using this

theorem curvatureDerivativeNorm_le_of_capJets {M : Type*} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric ThreeModel M) (y : M) (k : ℕ) (q ρ C₀ Bk : ℝ)
    (hq : 0 < q) (hρ : 0 < ρ) (hC₀ : 0 < C₀) (hB : 0 ≤ Bk)
    (hjet : CurvatureOperator.Derivatives.curvDerivNormSq k g y ≤ q ^ (k + 2) * Bk)
    (hqρ : q ≤ 4 * C₀ / ρ ^ 2) :
    curvatureDerivativeNorm g k y ≤ Real.sqrt Bk * (2 * Real.sqrt C₀) ^ (k + 2) * (ρ ^ (k + 2))⁻¹ := by
  set K : ℝ := (2 * Real.sqrt C₀) ^ (k + 2) * (ρ ^ (k + 2))⁻¹ with hK
  have hK0 : 0 ≤ K := by positivity
  have hK2 : K ^ 2 = (4 * C₀ / ρ ^ 2) ^ (k + 2) := by
    have h4 : (2 * Real.sqrt C₀) ^ 2 = 4 * C₀ := by
      rw [mul_pow, Real.sq_sqrt hC₀.le]; ring
    have e1 : ((2 * Real.sqrt C₀) ^ (k + 2)) ^ 2 = (4 * C₀) ^ (k + 2) := by
      rw [← h4, ← pow_mul, ← pow_mul, Nat.mul_comm (k + 2) 2]
    have e2 : ((ρ ^ (k + 2))⁻¹) ^ 2 = ((ρ ^ 2) ^ (k + 2))⁻¹ := by
      rw [inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (k + 2) 2]
    rw [hK, mul_pow, e1, e2, div_pow, div_eq_mul_inv]
  have hqpow : q ^ (k + 2) ≤ (4 * C₀ / ρ ^ 2) ^ (k + 2) :=
    pow_le_pow_left₀ hq.le hqρ _
  have hX0 : 0 ≤ curvatureDerivativeNorm g k y := curvatureDerivativeNorm_nonneg g k y
  have hX2 : curvatureDerivativeNorm g k y ^ 2 ≤ Bk * K ^ 2 := by
    rw [curvatureDerivativeNorm_sq_eq_curvDerivNormSq, hK2]
    calc CurvatureOperator.Derivatives.curvDerivNormSq k g y ≤ q ^ (k + 2) * Bk := hjet
      _ ≤ (4 * C₀ / ρ ^ 2) ^ (k + 2) * Bk := mul_le_mul_of_nonneg_right hqpow hB
      _ = Bk * (4 * C₀ / ρ ^ 2) ^ (k + 2) := mul_comm _ _
  have hle := DifferentialGeometry.Analysis.Real.le_sqrt_mul_of_sq_le_mul_sq hX0 hB hK0 hX2
  have hrhs : Real.sqrt Bk * (2 * Real.sqrt C₀) ^ (k + 2) * (ρ ^ (k + 2))⁻¹ =
      Real.sqrt Bk * K := by
    rw [hK]; ring
  simpa only [hrhs] using hle

theorem hptRight_of_capJets {M : Type*} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric ThreeModel M) (y : M) (q ρ C₀ : ℝ) (Bj : ℕ → ℝ)
    (hq : 0 < q) (hρ : 0 < ρ) (hC₀ : 0 < C₀) (hB : ∀ k, 0 ≤ Bj k)
    (hjets : ∀ k : ℕ, CurvatureOperator.Derivatives.curvDerivNormSq k g y ≤ q ^ (k + 2) * Bj k)
    (hlow : q / 4 ≤ metricScalarAt g y) (hZ0 : metricScalarAt g y ≤ C₀ / ρ ^ 2) :
    ∀ k : ℕ, curvatureDerivativeNorm g k y ≤
      (Real.sqrt (Bj k) * (2 * Real.sqrt C₀) ^ (k + 2)) * (ρ ^ (k + 2))⁻¹ := fun k =>
  curvatureDerivativeNorm_le_of_capJets g y k q ρ C₀ (Bj k) hq hρ hC₀ (hB k) (hjets k)
    (capScale_le_of_scalar hlow hZ0)

end DifferentialGeometry.Geometry.Curvature
