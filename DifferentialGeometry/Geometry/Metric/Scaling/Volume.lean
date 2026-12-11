module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Geometry.Measure.RiemannianBallVolume
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import Mathlib.Tactic.Ring

public section

noncomputable section

open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Metric.Scaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem volume_riemannianBallOf_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric I M) (p : M) (r : ℝ) :
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M (scaleMetric c hc g)
        (riemannianBallOf (scaleMetric c hc g) p (Real.sqrt c * r)) =
      ENNReal.ofReal (Real.sqrt c) ^ Module.finrank ℝ E *
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g (riemannianBallOf g p r) := by
  rw [riemannianBallOf_scaleMetric, Analysis.Integration.Measure.Riemannian.volume_scale_apply]

theorem ballVolume_scaleMetric_finrank (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (p : M) (r : ℝ) :
    DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric c hc g) p
        (Real.sqrt c * r) =
      ENNReal.ofReal (Real.sqrt c) ^ Module.finrank ℝ E *
        DifferentialGeometry.Geometry.Measure.ballVolume g p r :=
  volume_riemannianBallOf_scaleMetric c hc g p r

theorem ballVolume_scaleMetric_le_iff (hdim : Module.finrank ℝ E = 3) (c : ℝ) (hc : 0 < c)
    {g : SmoothRiemannianMetric I M} {p : M} {w t : ℝ} :
    DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric c hc g) p (Real.sqrt c * t) ≤
        ENNReal.ofReal (w * (Real.sqrt c * t) ^ 3) ↔
      DifferentialGeometry.Geometry.Measure.ballVolume g p t ≤ ENNReal.ofReal (w * t ^ 3) := by
  have hvol : ENNReal.ofReal (w * (Real.sqrt c * t) ^ 3) =
      ENNReal.ofReal (Real.sqrt c) ^ 3 * ENNReal.ofReal (w * t ^ 3) := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg c), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [ballVolume_scaleMetric_finrank, hdim, hvol]
  exact ENNReal.mul_le_mul_iff_right
    (pow_ne_zero 3 (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc)).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

theorem le_ballVolume_scaleMetric_iff (hdim : Module.finrank ℝ E = 3) (c : ℝ) (hc : 0 < c)
    {g : SmoothRiemannianMetric I M} {p : M} {w t : ℝ} :
    ENNReal.ofReal (w * (Real.sqrt c * t) ^ 3) ≤
        DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric c hc g) p (Real.sqrt c * t) ↔
      ENNReal.ofReal (w * t ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume g p t := by
  have hvol : ENNReal.ofReal (w * (Real.sqrt c * t) ^ 3) =
      ENNReal.ofReal (Real.sqrt c) ^ 3 * ENNReal.ofReal (w * t ^ 3) := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg c), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [ballVolume_scaleMetric_finrank, hdim, hvol]
  exact ENNReal.mul_le_mul_iff_right
    (pow_ne_zero 3 (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc)).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

end DifferentialGeometry.Geometry.Metric.Scaling
