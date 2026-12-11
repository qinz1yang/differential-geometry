module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Topology.VectorBundle.Riemannian
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import DifferentialGeometry.Geometry.Bundle.TangentSpace

@[expose] public section

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap Bornology
open scoped Manifold Topology Bundle ContDiff BigOperators Matrix

namespace DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.InnerBridge



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {n : ℕ}

noncomputable def chartTrivializationLinearMap (α : M) (b : M) : E →L[ℝ] E :=
  ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b).comp
    (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm.toContinuousLinearMap

noncomputable def chartTrivializationLinearMapSymm (α : M) (b : M) : E →L[ℝ] E :=
  (tangentSpaceModelContinuousLinearEquiv (I := I) b).toContinuousLinearMap.comp
    ((trivializationAt E (TangentSpace I) α).symmL ℝ b)



end DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.InnerBridge

end
