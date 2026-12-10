module

public import DifferentialGeometry.Analysis.Integration.Measure.PositiveWeight
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricDifference

@[expose] public section

namespace DifferentialGeometry

open MeasureTheory
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M]
variable [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem metric_eq_of_integral_density_eq_zero
    (g₁ g₂ : SmoothRiemannianMetric I M)
    (hcont : Continuous (fun x => metricDiffSq (I := I) g₁ g₂ x))
    (hint : Integrable (fun x => metricDiffSq (I := I) g₁ g₂ x)
      (riemannianVolumeMeasure (I := I) (M := M) g₁))
    (hzero : (∫ x, metricDiffSq (I := I) g₁ g₂ x
      ∂riemannianVolumeMeasure (I := I) (M := M) g₁) = 0) :
    g₁ = g₂ := by
  have hSq0 : ∀ x : M, 0 ≤ metricDiffSq (I := I) g₁ g₂ x := by
    intro x
    rw [metricDiffSq_def]
    exact normSq0S_nonneg (I := I) g₁ x 2 _
  have hpoint : ∀ x : M, metricDiffSq (I := I) g₁ g₂ x = 0 := by
    let : (riemannianVolumeMeasure (I := I) (M := M) g₁).IsOpenPosMeasure :=
      riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g₁
    apply DifferentialGeometry.Analysis.Integration.Measure.eq_zero_of_integral_mul_pos_weight_eq_zero
      (μ := riemannianVolumeMeasure (I := I) (M := M) g₁)
      (ρ := fun _ => (1 : ℝ)) (Sq := fun x => metricDiffSq (I := I) g₁ g₂ x)
      continuous_const (fun _ => zero_lt_one) hcont hSq0
    · simpa only [one_mul] using hint
    · simpa only [one_mul] using hzero
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hdiff : metricDiffAt (I := I) g₁ g₂ x = 0 := by
    apply (normSq0S_eq_zero_iff (I := I) g₁ x 2 (metricDiffAt (I := I) g₁ g₂ x)).mp
    simpa only [metricDiffSq_def] using hpoint x
  have hval := congrArg (fun A : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x =>
    A (fun i : Fin 2 => if i = 0 then v else w)) hdiff
  simp only [metricDiffAt_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.zero_apply] at hval
  norm_num at hval
  linarith

end DifferentialGeometry
