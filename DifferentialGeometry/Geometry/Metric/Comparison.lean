module

public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold _root_.Topology ContDiff BigOperators

namespace DifferentialGeometry.Geometry

open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem inner_le_sqrt_normSq_metricTensor_mul
    (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) :
    g₁.inner x v v ≤
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₂ x 2 (metricTensorField (I := I) g₁ x)) *
        g₂.inner x v v := by
  classical
  have hvv : (0 : Real) ≤ g₂.inner x v v := by
    rcases eq_or_ne v 0 with hv0 | hv0
    · rw [hv0]; simp
    · exact (g₂.pos x v hv0).le
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g₂ x
  have h := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.abs_apply_le_sqrt_normSq0S (I := I) g₂ x 2 basis hON
    (metricTensorField (I := I) g₁ x) (fun _ : Fin 2 => v)
  have hval : metricTensorField (I := I) g₁ x (fun _ : Fin 2 => v) = g₁.inner x v v :=
    metricTensorField_apply (I := I) g₁ x (fun _ : Fin 2 => v)
  have hprod : (∏ _d : Fin 2, Real.sqrt (g₂.inner x v v)) = g₂.inner x v v := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [sq]
    exact Real.mul_self_sqrt hvv
  rw [hval, hprod] at h
  exact (le_abs_self _).trans h

end DifferentialGeometry.Geometry
