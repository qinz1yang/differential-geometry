module

public import DifferentialGeometry.Geometry.Metric.ModelChange

public section

namespace DifferentialGeometry.SmoothRiemannianMetric

open scoped _root_.Manifold ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem transContinuousLinearEquiv_pullbackMetric
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric I N) (e : E ≃L[ℝ] F)
    (d : M ≃ₘ⟮I, I⟯ N)
    (dJ : M ≃ₘ⟮I.transContinuousLinearEquiv e, I.transContinuousLinearEquiv e⟯ N)
    (hd : (dJ : M → N) = (d : M → N)) :
    (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g d).transContinuousLinearEquiv e =
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g.transContinuousLinearEquiv e) dJ := by
  let aM := (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e).symm
  let aN := (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I N e).symm
  change DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g d) aM =
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g aN) dJ
  rw [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric g d,
    ← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g aN) dJ,
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans]
  congr 1
  ext x
  exact (congrFun hd x).symm

end

end DifferentialGeometry.SmoothRiemannianMetric
