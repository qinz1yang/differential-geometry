module

public import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
public import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
public import DifferentialGeometry.Geometry.Operator.Scaling

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem normGradSqFun_scaleMetric
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (f : M → Real) (x : M) :
    normGradSqFun (I := I) (scaleMetric (I := I) c hc g) f x =
      c⁻¹ * normGradSqFun (I := I) g f x := by
  rw [normGradSqFun_def, normGradSqFun_def]
  rw [show gradFun (I := I) (scaleMetric (I := I) c hc g) f x =
      c⁻¹ • gradFun (I := I) g f x by
    exact gradientFun_scale (I := I) c hc g f x]
  rw [scaleMetric_inner]
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp [ne_of_gt hc]

omit [FiniteDimensional Real E] in
private theorem metric_inner_smul_self
    (g : SmoothRiemannianMetric I M) (c : Real) {x : M} (v : TangentSpace I x) :
    g.inner x (c • v) (c • v) = c ^ 2 * g.inner x v v := by
  have h1 : ∀ w : TangentSpace I x, g.inner x (c • v) w = c * g.inner x v w := by
    intro w
    rw [(g.inner x).map_smul c v, smul_apply, smul_eq_mul]
  rw [h1 (c • v), g.symm x v (c • v), h1 v]
  ring

theorem inner_gradientFun_self_scaleMetric_const_smul
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M) (a : Real)
    {f : M → Real} {x : M}
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x) :
    (scaleMetric (I := I) c hc g).inner x
        (gradientFun (I := I) (scaleMetric (I := I) c hc g) (a • f) x)
        (gradientFun (I := I) (scaleMetric (I := I) c hc g) (a • f) x) =
      a ^ 2 / c *
        g.inner x (gradientFun (I := I) g f x) (gradientFun (I := I) g f x) := by
  have hcne : c ≠ 0 := ne_of_gt hc
  rw [gradientFun_scale (I := I) c hc g (a • f) x,
    gradientFun_const_smul (I := I) g a hf, smul_smul, scaleMetric_inner,
    metric_inner_smul_self (I := I) g (c⁻¹ * a) _]
  field_simp

end DifferentialGeometry.Geometry.Operator
