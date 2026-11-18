module

public import DifferentialGeometry.Geometry.Metric.Basic

@[expose] public section

set_option autoImplicit false

open scoped Manifold ContDiff

noncomputable section

namespace DifferentialGeometry.Geometry.Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

theorem hessianComparisonConstant_zero (g : SmoothRiemannianMetric I M)
    (rho : M → Real) (x : M) (Y : TangentSpace I x) :
    (2 / rho x + Real.sqrt (-(0 : Real))) * g.inner x Y Y =
      2 * g.inner x Y Y / rho x := by
  rw [neg_zero, Real.sqrt_zero]
  ring

end DifferentialGeometry.Geometry.Comparison

end
