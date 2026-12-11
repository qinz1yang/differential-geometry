module

public import DifferentialGeometry.Geometry.Metric.Tensor.TraceDerivativeBounds

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Connection

open _root_.Bundle DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open scoped Manifold ContDiff BigOperators

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [IsManifold I 2 M] [T2Space M]

theorem exists_iterCov_metricTrace
    (g : SmoothRiemannianMetric I M) {r : ℕ}
    (A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (r + 2)) (k : ℕ) :
    ∃ e : Fin (r + 2 + k) ≃ Fin ((r + k) + 2),
      iterCov (I := I) g r (metricTraceFirstTwoField (I := I) g A) k =
        metricTraceFirstTwoField (I := I) g
          (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) e
            (iterCov (I := I) g (r + 2) A k)) := by
  let _ : IsManifold I 2 M := inferInstance
  obtain ⟨e, he⟩ :=
    DifferentialGeometry.Geometry.Metric.Tensor.exists_iter_cov_metric_trace_first_two
      (I := I) (M := M) r k
  exact ⟨e, he g A⟩

theorem iterCov_metricTrace_normSq_le
    (g : SmoothRiemannianMetric I M) {r : ℕ}
    (A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (r + 2)) (k : ℕ) (x : M) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (r + k)
        (iterCov (I := I) g r (metricTraceFirstTwoField (I := I) g A) k x) ≤
      (Module.finrank ℝ E : ℝ) ^ ((r + k) + 2) *
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x (r + 2 + k) (iterCov (I := I) g (r + 2) A k x) := by
  classical
  obtain ⟨e, he⟩ := exists_iterCov_metricTrace (I := I) g A k
  rw [he]
  have htrace := trace_normSq_rank_le (I := I) g
    (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) e
      (iterCov (I := I) g (r + 2) A k) x)
  rw [Tensor0SField.domDomCongr_apply] at htrace
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) := by
    have h := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hON
    intro i j
    simpa only [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric] using h i j
  have hperm := DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.normSq0S_domDomCongr (I := I) g x basis hinv e
    (iterCov (I := I) g (r + 2) A k x)
  rw [metricTraceFirstTwoField_apply]
  exact htrace.trans_eq
    (congrArg (fun z => (Module.finrank ℝ E : ℝ) ^ ((r + k) + 2) * z) hperm)

end DifferentialGeometry.Geometry.Connection
