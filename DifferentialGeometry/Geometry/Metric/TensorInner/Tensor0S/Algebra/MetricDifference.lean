module

public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.LowerTriNorm

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra

open _root_.Bundle DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [SigmaCompactSpace M] [T2Space M]

def metricDiffAt (g₁ g₂ : SmoothRiemannianMetric I M) (x : M) :
    TensorField.Tensor0SSpace 2 I x :=
  metricTensorField (I := I) g₁ x - metricTensorField (I := I) g₂ x

omit [SigmaCompactSpace M] [T2Space M] in
@[simp]
theorem metricDiffAt_apply (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    (v : Fin 2 -> TangentSpace I x) :
    metricDiffAt (I := I) g₁ g₂ x v =
      g₁.inner x (v 0) (v 1) - g₂.inner x (v 0) (v 1) := by
  have h : metricDiffAt (I := I) g₁ g₂ x v =
      metricTensorField (I := I) g₁ x v - metricTensorField (I := I) g₂ x v :=
    TensorField.Tensor0SSpace.sub_apply (I := I) 2 x
      (metricTensorField (I := I) g₁ x) (metricTensorField (I := I) g₂ x) v
  rw [h, metricTensorField_apply, metricTensorField_apply]

omit [SigmaCompactSpace M] [T2Space M] in
@[simp]
theorem metricDiffAt_self (g : SmoothRiemannianMetric I M) (x : M) :
    metricDiffAt (I := I) g g x = 0 :=
  sub_self _

def metricDiffSq (g₁ g₂ : SmoothRiemannianMetric I M) (x : M) : Real :=
  FiberMetric.normSq0S (I := I) g₁ x 2 (metricDiffAt (I := I) g₁ g₂ x)

omit [SigmaCompactSpace M] [T2Space M] in
theorem metricDiffSq_def (g₁ g₂ : SmoothRiemannianMetric I M) (x : M) :
    metricDiffSq (I := I) g₁ g₂ x =
      FiberMetric.normSq0S (I := I) g₁ x 2 (metricDiffAt (I := I) g₁ g₂ x) := rfl

section SwapBounds

omit [SigmaCompactSpace M] [T2Space M] in
theorem metricDiffSq_swap_le (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    {C : Real} (hC : 1 ≤ C)
    (hequiv : ∀ v : TangentSpace I x,
      C⁻¹ * g₁.inner x v v ≤ g₂.inner x v v ∧
        g₂.inner x v v ≤ C * g₁.inner x v v) :
    metricDiffSq (I := I) g₂ g₁ x ≤
      C ^ 2 * metricDiffSq (I := I) g₁ g₂ x := by
  have hswap :
      metricDiffAt (I := I) g₂ g₁ x = -metricDiffAt (I := I) g₁ g₂ x := by
    dsimp only [metricDiffAt]
    abel
  rw [metricDiffSq_def, metricDiffSq_def, hswap, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_neg]
  exact Coordinates.normSq0S_upper_le_of_equiv (I := I) g₁ g₂ x 2 hC hequiv _

omit [SigmaCompactSpace M] [T2Space M] in
theorem lowerTri_metricDiff_swap_sq_le (g₁ g₂ : SmoothRiemannianMetric I M)
    {x : M}
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x)
    {C : Real} (hC : 1 ≤ C)
    (hequiv : ∀ v : TangentSpace I x,
      C⁻¹ * g₁.inner x v v ≤ g₂.inner x v v ∧
        g₂.inner x v v ≤ C * g₁.inner x v v) :
    FiberMetric.normSq0S (I := I) g₁ x 4
        (TensorField.lowerTri (I := I) (metricDiffAt (I := I) g₁ g₂ x) A) ≤
      C ^ 6 * (Module.finrank Real E : Real) ^ 6 *
        (FiberMetric.normSq0S (I := I) g₂ x 4
            (TensorField.lowerTri (I := I) (metricTensorField (I := I) g₂ x) A) *
          metricDiffSq (I := I) g₁ g₂ x) := by
  have hsymm := Coordinates.metric_equiv_symm (I := I) g₁ g₂ x hC hequiv
  have hcmp := Coordinates.normSq0S_upper_le_of_equiv (I := I) g₂ g₁ x 4 hC hsymm
    (TensorField.lowerTri (I := I) (metricDiffAt (I := I) g₁ g₂ x) A)
  have hraw := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.normSq0S_lowerTri_le (I := I) g₂
    (metricDiffAt (I := I) g₁ g₂ x) A
  have hswap := metricDiffSq_swap_le (I := I) g₁ g₂ x hC hequiv
  have hsq :
      FiberMetric.normSq0S (I := I) g₂ x 2 (metricDiffAt (I := I) g₁ g₂ x) =
        metricDiffSq (I := I) g₂ g₁ x := by
    rw [metricDiffSq_def]
    have hneg : metricDiffAt (I := I) g₂ g₁ x =
        -metricDiffAt (I := I) g₁ g₂ x := by
      dsimp only [metricDiffAt]
      abel
    rw [hneg, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_neg]
  calc
    FiberMetric.normSq0S (I := I) g₁ x 4
        (TensorField.lowerTri (I := I) (metricDiffAt (I := I) g₁ g₂ x) A)
        ≤ C ^ 4 * FiberMetric.normSq0S (I := I) g₂ x 4
            (TensorField.lowerTri (I := I) (metricDiffAt (I := I) g₁ g₂ x) A) := hcmp
    _ ≤ C ^ 4 * ((Module.finrank Real E : Real) ^ 6 *
          (FiberMetric.normSq0S (I := I) g₂ x 2 (metricDiffAt (I := I) g₁ g₂ x) *
            FiberMetric.normSq0S (I := I) g₂ x 4
              (TensorField.lowerTri (I := I) (metricTensorField (I := I) g₂ x) A))) :=
      mul_le_mul_of_nonneg_left hraw (by positivity)
    _ = C ^ 4 * ((Module.finrank Real E : Real) ^ 6 *
          (FiberMetric.normSq0S (I := I) g₂ x 4
              (TensorField.lowerTri (I := I) (metricTensorField (I := I) g₂ x) A) *
            metricDiffSq (I := I) g₂ g₁ x)) := by
      rw [hsq]
      ring
    _ ≤ C ^ 4 * ((Module.finrank Real E : Real) ^ 6 *
          (FiberMetric.normSq0S (I := I) g₂ x 4
              (TensorField.lowerTri (I := I) (metricTensorField (I := I) g₂ x) A) *
            (C ^ 2 * metricDiffSq (I := I) g₁ g₂ x))) := by
      gcongr
      exact FiberMetric.normSq0S_nonneg (I := I) g₂ x 4 _
    _ = C ^ 6 * (Module.finrank Real E : Real) ^ 6 *
          (FiberMetric.normSq0S (I := I) g₂ x 4
              (TensorField.lowerTri (I := I) (metricTensorField (I := I) g₂ x) A) *
            metricDiffSq (I := I) g₁ g₂ x) := by ring

end SwapBounds

end DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra

end
