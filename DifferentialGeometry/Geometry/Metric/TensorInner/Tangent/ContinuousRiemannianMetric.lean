module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Topology.VectorBundle.Riemannian
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import DifferentialGeometry.Geometry.Metric.Basic

@[expose] public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.TensorInner.Tangent



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def tangentContinuousRiemannianMetric
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) :
    Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _) :=
  g.toContinuousRiemannianMetric

omit [FiniteDimensional ℝ E] in
@[simp] theorem tangentContinuousRiemannianMetric_inner
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (b : M) :
    (tangentContinuousRiemannianMetric (I := I) (M := M) g).inner b = g.inner b :=
  rfl



end DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

end
