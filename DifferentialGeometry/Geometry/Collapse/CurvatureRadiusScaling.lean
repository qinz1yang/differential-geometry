module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem physical_curvatureRadius_eq_of_normalized
    (g : SmoothRiemannianMetric I M) (t : ℝ) (ht : 0 < t) (p : M) (r : ℝ)
    (hradius : curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr ht) g) p = ENNReal.ofReal r) :
    curvatureRadius g p = ENNReal.ofReal (Real.sqrt t * r) := by
  have hundo : scaleMetric t ht (scaleMetric t⁻¹ (inv_pos.mpr ht) g) = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [scaleMetric_inner, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  have h := curvatureRadius_scaleMetric (scaleMetric t⁻¹ (inv_pos.mpr ht) g) t ht p
  rw [hundo, hradius, ← ENNReal.ofReal_mul (Real.sqrt_nonneg t)] at h
  exact h

end DifferentialGeometry.Geometry.Collapse
