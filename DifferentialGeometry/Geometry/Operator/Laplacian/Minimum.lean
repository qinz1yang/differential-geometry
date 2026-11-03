module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Operator.Laplacian.MaximumPrinciple

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def LaplacianNonnegativeAtSpatialMin
    [hVectorBundle : VectorBundle Real E (TangentSpace I : M -> Type _)]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M) : Prop := by
  let _ := hVectorBundle
  exact forall {f : M -> Real} {x : M},
    IsLocalMin f x ->
      MDifferentiableAt I 𝓘(Real, Real) f x ->
        (∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(Real, Real) f y) ->
        MDiffAt (T% fun y : M => gradientFun (I := I) g f y) x ->
          0 <= laplacian (I := I) cov g f x

theorem divergence_eq_of_section_eq_zero
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M -> Type _) I]
    (cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _))
    {X : (x : M) -> TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hzero : X x = 0) :
    divergence (I := I) cov X x = divergence (I := I) cov' X x := by
  have hd :
      (CovariantDerivative.difference cov cov' x) (X x) =
        cov X x - cov' X x := by
    exact IsCovariantDerivativeOn.difference_apply
      (hcov := cov.isCovariantDerivativeOnUniv)
      (hcov' := cov'.isCovariantDerivativeOnUniv)
      (σ := X) (x := x) (hx := by trivial) hX
  have hcov_eq : cov X x = cov' X x := by
    have hsub : cov X x - cov' X x = 0 := by
      rw [← hd, hzero]
      simp
    exact sub_eq_zero.mp hsub
  simp [divergence, hcov_eq]

theorem laplacian_eq_laplacian_of_gradient_eq_zero
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M -> Type _) I]
    (cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M) {f : M -> Real} {x : M}
    (hgradSec : MDiffAt (T% fun y : M => gradientFun (I := I) g f y) x)
    (hgrad : gradientFun (I := I) g f x = 0) :
    laplacian (I := I) cov g f x = laplacian (I := I) cov' g f x := by
  exact divergence_eq_of_section_eq_zero (I := I) cov cov' hgradSec hgrad

theorem laplacian_nonneg_at_spatial_min_of_metricCompatible_of_isInteriorPoint
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    {f : M -> Real} {x : M}
    (hmin : IsLocalMin f x)
    (hx : I.IsInteriorPoint x)
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x)
    (hf_near : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hgrad : MDiffAt (T% fun y : M => gradientFun (I := I) g f y) x) :
  0 <= laplacian (I := I) cov g f x := by
  exact laplacian_nonneg_of_isLocalMin (I := I) cov g hmc hmin hx hf hf_near hgrad

theorem laplacian_nonneg_at_spatial_min_of_metricCompatible
    [I.Boundaryless]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    {f : M -> Real} {x : M}
    (hmin : IsLocalMin f x)
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x)
    (hf_near : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hgrad : MDiffAt (T% fun y : M => gradientFun (I := I) g f y) x) :
  0 <= laplacian (I := I) cov g f x :=
  laplacian_nonneg_at_spatial_min_of_metricCompatible_of_isInteriorPoint
    (I := I) cov g hmc hmin BoundarylessManifold.isInteriorPoint hf hf_near hgrad

theorem laplacianNonnegativeAtSpatialMin_of_metricCompatible
    [I.Boundaryless]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g) :
    LaplacianNonnegativeAtSpatialMin (I := I) cov g := by
  intro f x hmin hf hf_near hgrad
  exact laplacian_nonneg_at_spatial_min_of_metricCompatible
    (I := I) cov g hmc hmin hf hf_near hgrad

end

end DifferentialGeometry.Geometry.Operator
