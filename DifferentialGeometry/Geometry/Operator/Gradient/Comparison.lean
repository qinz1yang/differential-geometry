module

public import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
public import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.SmoothRiemannianMetric (metric_inner_cauchy_schwarz_sq)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem gradientFun_sq_le_of_metric_le
    (g₀ g₁ : SmoothRiemannianMetric I M) {x : M} {c A : ℝ}
    (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hle : ∀ v : TangentSpace I x, g₀.inner x v v ≤ c * g₁.inner x v v)
    (f : M → ℝ)
    (hgrad : g₀.inner x (gradientFun (I := I) g₀ f x)
      (gradientFun (I := I) g₀ f x) ≤ A) :
    g₁.inner x (gradientFun (I := I) g₁ f x)
      (gradientFun (I := I) g₁ f x) ≤ c * A := by
  set X : TangentSpace I x := gradientFun (I := I) g₁ f x with hX
  set Y : TangentSpace I x := gradientFun (I := I) g₀ f x with hY
  have hz0 : 0 ≤ g₁.inner x X X :=
    metric_inner_self_nonneg (I := I) (M := M) g₁ x X
  have hbnn : 0 ≤ g₀.inner x X X :=
    metric_inner_self_nonneg (I := I) (M := M) g₀ x X
  have hkey : g₁.inner x X X = g₀.inner x Y X := by
    rw [hX, hY, inner_gradientFun (I := I) g₁ f x X,
      inner_gradientFun (I := I) g₀ f x X]
  have hcs : (g₀.inner x Y X) ^ 2 ≤ g₀.inner x Y Y * g₀.inner x X X :=
    metric_inner_cauchy_schwarz_sq (I := I) (M := M) g₀ x Y X
  have h1 : (g₁.inner x X X) ^ 2 ≤ (c * A) * g₁.inner x X X := by
    calc
      (g₁.inner x X X) ^ 2 = (g₀.inner x Y X) ^ 2 := by rw [hkey]
      _ ≤ g₀.inner x Y Y * g₀.inner x X X := hcs
      _ ≤ A * g₀.inner x X X := mul_le_mul_of_nonneg_right hgrad hbnn
      _ ≤ A * (c * g₁.inner x X X) :=
        mul_le_mul_of_nonneg_left (hle X) hA
      _ = (c * A) * g₁.inner x X X := by ring
  rcases eq_or_lt_of_le hz0 with hzero | hpos
  · rw [← hzero]
    exact mul_nonneg hc hA
  · have h2 : g₁.inner x X X * g₁.inner x X X ≤ (c * A) * g₁.inner x X X := by
      rw [← pow_two]
      exact h1
    exact le_of_mul_le_mul_right h2 hpos

end DifferentialGeometry.Geometry.Operator
