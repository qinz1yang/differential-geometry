module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Dual.Basis
public import DifferentialGeometry.Geometry.Metric.Duality
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.Riemannian

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry
namespace Geometry.Metric.TensorInner.Cotangent.InverseMetric

noncomputable section

open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def dualToCotangentLinear {x : M} :
    Module.Dual Real (TangentSpace I x) →ₗ[Real] TensorField.Tensor0SSpace 1 I x where
  toFun := dualToCotangent (I := I)
  map_add' α β := by
    apply cotangentToDualLinear_injective (I := I) (x := x)
    ext X
    change (α + β) X = α X + β X
    rfl
  map_smul' c α := by
    apply cotangentToDualLinear_injective (I := I) (x := x)
    ext X
    change (c • α) X = c * α X
    rfl

noncomputable def basisInvMetric {Idx : Type*}
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (i j : Idx) : Real :=
  basis.coord j ((TensorInner.Fiber.tangentFlatEquiv (I := I) g x).symm (basis.coord i))


end

end Geometry.Metric.TensorInner.Cotangent.InverseMetric
end DifferentialGeometry

namespace DifferentialGeometry

noncomputable section

open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Metric (metricSharp metricSharp_def inner_metricSharp)
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def inverseMetricSharpFib (g : SmoothRiemannianMetric I M) (x : M) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ] TangentSpace I x :=
  LinearMap.toContinuousLinearMap
    { toFun := fun α => metricSharp (I := I) g x (cotangentToDualLinear (I := I) (x := x) α)
      map_add' := fun α β => by
        rw [map_add (cotangentToDualLinear (I := I) (x := x))]
        rw [metricSharp_def, metricSharp_def, metricSharp_def, map_add]
      map_smul' := fun c α => by
        rw [map_smul (cotangentToDualLinear (I := I) (x := x))]
        rw [metricSharp_def, metricSharp_def, map_smul]; rfl }


def cometricBilin (g : SmoothRiemannianMetric I M) (x : M)
    (α β : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x) : ℝ :=
  g.inner x (inverseMetricSharpFib (I := I) g x α) (inverseMetricSharpFib (I := I) g x β)


end

end DifferentialGeometry
