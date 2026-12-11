module

public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence

public section

noncomputable section

open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

theorem metricDerivNorm_zero_le_of_equiv_pointwise
    (gk g₀ : SmoothRiemannianMetric I M) {C : ℝ} (hCge : 1 ≤ C) {y : M}
    (hbounds : ∀ v : TangentSpace I y,
      C⁻¹ * g₀.inner y v v ≤ gk.inner y v v ∧ gk.inner y v v ≤ C * g₀.inner y v v) :
    metricDerivNorm (I := I) 0 gk g₀ g₀ y ≤
      4 * (Module.finrank ℝ (TangentSpace I y) : ℝ) * (C - 1) := by
  classical
  set nE : ℕ := Module.finrank ℝ (TangentSpace I y) with hnE
  obtain ⟨basis, hON⟩ := TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g₀ y
  have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g₀ y basis
      (TensorInner.Tensor0S.Coordinates.identityInvMetric
        (Idx := Fin (Module.finrank ℝ (TangentSpace I y)))) := by
    have h := TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g₀ basis hON
    intro i j
    simpa [TensorInner.Tensor0S.Coordinates.identityInvMetric, TensorInner.Tensor0S.Coordinates.diagonalInvMetric] using h i j
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hCge
  have hq : ∀ v : TangentSpace I y,
      |gk.inner y v v - g₀.inner y v v| ≤ (C - 1) * g₀.inner y v v := by
    intro v
    have hgnn : 0 ≤ g₀.inner y v v := metric_inner_self_nonneg (I := I) g₀ y v
    obtain ⟨hlow, hhigh⟩ := hbounds v
    have hCC : C⁻¹ * C = 1 := inv_mul_cancel₀ (ne_of_gt hCpos)
    have hinvnn : 0 ≤ C⁻¹ * g₀.inner y v v :=
      mul_nonneg (le_of_lt (inv_pos.mpr hCpos)) hgnn
    rw [abs_le]
    constructor <;> nlinarith [hlow, hhigh, hgnn, hCC, hinvnn, hCge,
      mul_nonneg hgnn hgnn]
  have hcomp := metricDifference_comp_le (I := I) gk g₀ hCge y basis hON hq
  have hnsq : TensorInner.FiberMetric.normSq0S (I := I) g₀ y 2
        (metricDiffCovDerivAt (I := I) 0 gk g₀ g₀ y) ≤
      (nE : ℝ) ^ 2 * (4 * (C - 1)) ^ 2 := by
    rw [TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g₀ y 2 basis hinv _]
    have hterm : ∀ slots : Fin 2 → Fin nE,
        (TensorField.Coordinates.component0S (I := I) basis
          (metricDiffCovDerivAt (I := I) 0 gk g₀ g₀ y) slots) ^ 2
          ≤ (4 * (C - 1)) ^ 2 := by
      intro slots
      have heq : TensorField.Coordinates.component0S (I := I) basis
            (metricDiffCovDerivAt (I := I) 0 gk g₀ g₀ y) slots
          = gk.inner y (basis (slots 0)) (basis (slots 1))
            - g₀.inner y (basis (slots 0)) (basis (slots 1)) := by
        rw [TensorField.Coordinates.component0S_apply]
        rw [show (fun a => basis (slots a))
            = vec2 (I := I) (basis (slots 0)) (basis (slots 1)) from by
          funext a; fin_cases a <;> rfl]
        exact metricDiffCovDerivAt_zero_apply (I := I) gk g₀ g₀ y _ _
      rw [heq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcomp (slots 0) (slots 1)) 2
    calc ∑ slots : Fin 2 → Fin nE,
            (TensorField.Coordinates.component0S (I := I) basis
              (metricDiffCovDerivAt (I := I) 0 gk g₀ g₀ y) slots) ^ 2
        ≤ ∑ _slots : Fin 2 → Fin nE, (4 * (C - 1)) ^ 2 :=
          Finset.sum_le_sum (fun slots _ => hterm slots)
      _ = (nE : ℝ) ^ 2 * (4 * (C - 1)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  rw [metricDerivNorm]
  have hbnn : 0 ≤ 4 * (nE : ℝ) * (C - 1) := by positivity
  calc Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) g₀ y 2
          (metricDiffCovDerivAt (I := I) 0 gk g₀ g₀ y))
      ≤ Real.sqrt ((nE : ℝ) ^ 2 * (4 * (C - 1)) ^ 2) := Real.sqrt_le_sqrt hnsq
    _ = 4 * (nE : ℝ) * (C - 1) := by
        rw [show (nE : ℝ) ^ 2 * (4 * (C - 1)) ^ 2 = (4 * (nE : ℝ) * (C - 1)) ^ 2
          from by ring, Real.sqrt_sq hbnn]

end DifferentialGeometry.Geometry.Metric
