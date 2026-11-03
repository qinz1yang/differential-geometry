module

public import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem metricPathELength_le_mul_of_inner_le (g h : SmoothRiemannianMetric I M)
    (γ : ℝ → M) {L : ℝ} (hL : 0 ≤ L)
    (hquad : ∀ z ∈ Ioo (0 : ℝ) 1, ∀ v : TangentSpace I (γ z),
      g.inner (γ z) v v ≤ L ^ 2 * h.inner (γ z) v v) :
    metricPathELength g γ 0 1 ≤ ENNReal.ofReal L * metricPathELength h γ 0 1 := by
  rw [metricPathELength_eq, metricPathELength_eq,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro z hz
  have hroot := Real.sqrt_le_sqrt (hquad z hz (mfderiv% γ z 1))
  rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL] at hroot
  simpa only [ENNReal.ofReal_mul hL] using ENNReal.ofReal_le_ofReal hroot

end DifferentialGeometry
