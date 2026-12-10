module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Energy.Inequality
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Measure.DensityRegularity
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity
public import DifferentialGeometry.Analysis.Integration.Measure.PositiveWeight
public import Mathlib.Algebra.Ring.IsFormallyReal

public section

noncomputable section

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra
  (metricDiffAt metricDiffAt_apply metricDiffSq metricDiffSq_def)

open MeasureTheory Set DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.Measure.Family
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem metric_eq_of_weighted_energy_zero
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) {t : ℝ} (η : M → ℝ)
    (hη : ∀ᵐ x ∂riemannianMeasureFamily (I := I) g₁ t, η x ≠ 0)
    (hden : Integrable (fun x => η x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ t x)
      (riemannianMeasureFamily (I := I) g₁ t))
    (hE : (∫ x, η x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ t x
      ∂riemannianMeasureFamily (I := I) g₁ t) = 0) :
    g₁ t = g₂ t := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hprod : (fun x => η x ^ 2 * forwardUniqueDensity (I := I) g₁ g₂ t x)
      =ᵐ[riemannianMeasureFamily (I := I) g₁ t] 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun x => mul_nonneg (sq_nonneg _) (density_nonneg (I := I) g₁ g₂ t x)) hden).mp hE
  have hz : (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x)
      =ᵐ[riemannianMeasureFamily (I := I) g₁ t] 0 := by
    filter_upwards [hprod, hη] with x hx hnx
    exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero 2 hnx)
  have hm : (fun x => metricDiffSq (I := I) (g₁ t) (g₂ t) x)
      =ᵐ[riemannianMeasureFamily (I := I) g₁ t] 0 := by
    filter_upwards [hz] with x hx
    have hmnn : (0 : ℝ) ≤ metricDiffSq (I := I) (g₁ t) (g₂ t) x := by
      rw [metricDiffSq_def]
      exact normSq0S_nonneg (g₁ t) x 2 _
    exact le_antisymm ((metricDiffSq_le_dens g₁ g₂ t x).trans_eq hx) hmnn
  have hcont : Continuous (fun x => metricDiffSq (I := I) (g₁ t) (g₂ t) x) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_cont (I := I) (M := M) (g₁ t) (DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (g₁ t) - DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (g₂ t))
  have hpoint : ∀ x : M, metricDiffSq (I := I) (g₁ t) (g₂ t) x = 0 := by
    let : (riemannianMeasureFamily (I := I) g₁ t).IsOpenPosMeasure := by
      rw [riemannianMeasureFamily_def]
      exact Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) (g₁ t)
    apply DifferentialGeometry.Analysis.Integration.Measure.eq_zero_of_integral_mul_pos_weight_eq_zero
      (μ := riemannianMeasureFamily (I := I) g₁ t)
      (ρ := fun _ => (1 : ℝ))
      (Sq := fun x => metricDiffSq (I := I) (g₁ t) (g₂ t) x)
      continuous_const (fun _ => zero_lt_one) hcont
      (fun x => by
        rw [metricDiffSq_def]
        exact normSq0S_nonneg (g₁ t) x 2 _)
      (by
        simpa only [one_mul] using
          (integrable_zero M ℝ (riemannianMeasureFamily (I := I) g₁ t)).congr hm.symm)
      (by
        simpa only [one_mul] using integral_eq_zero_of_ae hm)
  refine SmoothRiemannianMetric.ext_inner fun x X Y => ?_
  have hx : normSq0S (I := I) (g₁ t) x 2
      (metricDiffAt (I := I) (g₁ t) (g₂ t) x) = 0 := by
    rw [← metricDiffSq_def]
    exact hpoint x
  have h0 := (normSq0S_eq_zero_iff (g₁ t) x 2 _).mp hx
  have hval := congrArg (fun A : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x =>
    A (fun i : Fin 2 => if i = 0 then X else Y)) h0
  simp only [metricDiffAt_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.zero_apply] at hval
  norm_num at hval
  linarith [hval]

end DifferentialGeometry.RicciFlow
