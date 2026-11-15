module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Geometry.Measure.RiemannianBallVolume
public import DifferentialGeometry.Geometry.Metric.Distance.Ball

@[expose] public section

noncomputable section

open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem volume_riemannianBallOf_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric I M) (p : M) (r : ℝ) :
    Integral.Measure.riemannianVolumeMeasure I M (scaleMetric c hc g)
        (riemannianBallOf (scaleMetric c hc g) p (Real.sqrt c * r)) =
      ENNReal.ofReal (Real.sqrt c) ^ Module.finrank ℝ E *
        Integral.Measure.riemannianVolumeMeasure I M g (riemannianBallOf g p r) := by
  rw [riemannianBallOf_scaleMetric, Integral.Measure.volume_scale_apply]

theorem ballVolume_scaleMetric_finrank (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (p : M) (r : ℝ) :
    DifferentialGeometry.Geometry.Collapse.ballVolume (scaleMetric c hc g) p
        (Real.sqrt c * r) =
      ENNReal.ofReal (Real.sqrt c) ^ Module.finrank ℝ E *
        DifferentialGeometry.Geometry.Collapse.ballVolume g p r :=
  volume_riemannianBallOf_scaleMetric c hc g p r

end DifferentialGeometry.Geometry.Riemannian
