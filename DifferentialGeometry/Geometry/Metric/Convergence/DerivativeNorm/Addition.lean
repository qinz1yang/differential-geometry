module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Addition

public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm


open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

theorem tensor02CovDerivNormWith_add_le_of_metric_equiv (p : ℕ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ (C : ℝ), C₀ ≤ C →
      ∀ {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
        [T2Space M'] [IsManifold I ∞ M'] [SigmaCompactSpace M']
        [IsManifold I 1 M'] [IsManifold I 2 M']
        [IsManifold I ((∞ : WithTop ℕ∞) + 1) M']
        {u : Set M'} (_ : IsOpen u)
        (g₀ g₁ : SmoothRiemannianMetric I M')
        (δ₀ δ₁ : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H)
          (I := I) (M := M') (n := (∞ : WithTop ℕ∞)) 2)
        (eps0 eps1 : ℝ), 0 ≤ eps0 → eps0 ≤ 1 → 0 ≤ eps1 →
        (∀ x ∈ u, ∀ v : TangentSpace I x,
          (1 + eps0)⁻¹ * g₁.inner x v v ≤ g₀.inner x v v ∧
            g₀.inner x v v ≤ (1 + eps0) * g₁.inner x v v) →
        (∀ x ∈ u, ∀ j, 1 ≤ j → j ≤ p →
          Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) g₁ x (2 + j)
            (Convergence.CovariantDerivative.iterCov (I := I) g₁ 2
              (Connection.MetricCompatibility.Tensor.metricTensorField (I := I) g₀) j x)) ≤ eps0) →
        (∀ x ∈ u, ∀ r, 0 < r → r ≤ p →
          Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) g₀ x (2 + r)
            (Convergence.CovariantDerivative.iterCov (I := I) g₀ 2 δ₀ r x)) ≤ eps0) →
        (∀ x ∈ u, ∀ k, k ≤ p →
          Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) g₁ x (2 + k)
            (Convergence.CovariantDerivative.iterCov (I := I) g₁ 2 δ₁ k x)) ≤ eps1) →
        ∀ x ∈ u, ∀ r, 0 < r → r ≤ p →
          Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) g₀ x (2 + r)
            (Convergence.CovariantDerivative.iterCov (I := I) g₀ 2
              (δ₀ + δ₁ : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H)
                (I := I) (M := M') (n := (∞ : WithTop ℕ∞)) 2) r x)) ≤
            eps0 + eps1 * C := by
  obtain ⟨C₀, hC₀, hbound⟩ :=
    Convergence.CovariantDerivative.exists_uniform_iterated_covariant_derivative_add_norm_bound (E := E) (H := H) (I := I) p
  refine ⟨C₀, hC₀, ?_⟩
  intro C hC M' _ _ _ _ _ _ _ _ u hu g₀ g₁ δ₀ δ₁ eps0 eps1 heps0 heps01 heps1
    hequiv hgK hδ₀ hδ₁ x hx r hr0 hrp
  have h := hbound hu g₀ g₁ δ₀ δ₁ eps0 eps1 heps0 heps01 heps1 hequiv hgK hδ₀ hδ₁
    x hx r hr0 hrp
  have hmul : eps1 * C₀ ≤ eps1 * C := mul_le_mul_of_nonneg_left hC heps1
  linarith


end DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm
