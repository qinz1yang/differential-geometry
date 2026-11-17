module

public import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
public import DifferentialGeometry.Geometry.Operator.LaplacianLinearity
public import DifferentialGeometry.Geometry.Operator.Scaling

@[expose] public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [VectorBundle Real E (TangentSpace I : M -> Type _)]

theorem laplacian_scaleMetric_of_contMDiffOn
    (c : Real) (hc : 0 < c)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    {f : M → Real} {U : Set M} {x : M}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ContMDiffOn I 𝓘(Real, Real) ∞ f U) :
    laplacian (I := I) cov (scaleMetric (I := I) c hc g) f x =
      c⁻¹ * laplacian (I := I) cov g f x :=
  laplacian_scaleMetric (I := I) c hc cov g (gradientFun_mdiffOn (I := I) g hU hf hx)

theorem laplacian_scaleMetric_const_smul_of_contMDiffOn
    (c : Real) (hc : 0 < c)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M) (a : Real)
    {f : M → Real} {U : Set M} {x : M}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ContMDiffOn I 𝓘(Real, Real) ∞ f U) :
    laplacian (I := I) cov (scaleMetric (I := I) c hc g) (a • f) x =
      a / c * laplacian (I := I) cov g f x := by
  rw [laplacian_const_smul_of_contMDiffOn (I := I) cov
      (scaleMetric (I := I) c hc g) a hU hx hf,
    laplacian_scaleMetric_of_contMDiffOn (I := I) c hc cov g hU hx hf]
  ring

end DifferentialGeometry.Geometry.Operator
