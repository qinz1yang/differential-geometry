module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds

public section

noncomputable section

open Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric.Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem volumeMeasure_le_smul_of_uniformly_equivalent
    (gBase g : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hEq : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn
      (I := I) Set.univ gBase g Λ) :
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g ≤
        ENNReal.ofReal (Real.sqrt (Λ ^ Module.finrank ℝ E)) •
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) gBase ∧
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) gBase ≤
        ENNReal.ofReal (Real.sqrt (Λ ^ Module.finrank ℝ E)) •
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g := by
  have hΛ : 0 < Λ := lt_of_lt_of_le zero_lt_one hEq.1
  constructor
  · exact Analysis.Integration.Measure.Riemannian.volumeMeasure_le (I := I) (M := M) gBase g hΛ
      (fun x v => (hEq.2 x (mem_univ x) v).2)
  · have hcomp : ∀ x : M, ∀ v : TangentSpace I x,
        gBase.inner x v v ≤ Λ * g.inner x v v := by
      intro x v
      have h := (hEq.2 x (mem_univ x) v).1
      have h' := mul_le_mul_of_nonneg_left h hΛ.le
      rwa [← mul_assoc, mul_inv_cancel₀ hΛ.ne', one_mul] at h'
    exact Analysis.Integration.Measure.Riemannian.volumeMeasure_le (I := I) (M := M) g gBase hΛ hcomp

end DifferentialGeometry.Geometry.Metric.Volume
