module

public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Flat
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingOpenTarget
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Complemented
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Basic.Real.Sign
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.GroupTheory.Perm.Subgroup
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap

public section

set_option autoImplicit false

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Geometry.Neck

theorem isSmoothEmbedding_opens_inclusion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {V U : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    IsSmoothEmbedding I I ∞ (TopologicalSpace.Opens.inclusion hVU) := by
  refine DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen I I U
    (TopologicalSpace.Opens.inclusion hVU) ?_
  exact IsSmoothEmbedding.of_opens (I := I) V

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Geometry.Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem metricDerivNormSupOn_restrictOpenOfSubset {U V : TopologicalSpace.Opens M}
    (hVU : V ≤ U) [SigmaCompactSpace U] [T2Space U] [T2Space V]
    (gk gInf gRef : SmoothRiemannianMetric I U) (K : Set V) (p : ℕ) :
    DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p (gk.restrictOpenOfSubset hVU)
        (gInf.restrictOpenOfSubset hVU) (gRef.restrictOpenOfSubset hVU) =
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (TopologicalSpace.Opens.inclusion hVU '' K) p gk gInf gRef := by
  unfold DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨a, ha, x, hxK, hr⟩
    exact ⟨a, ha, TopologicalSpace.Opens.inclusion hVU x, ⟨x, hxK, rfl⟩,
      (DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Flat.metricDerivNorm_flat hVU gk gInf gRef a x) ▸ hr⟩
  · rintro ⟨a, ha, y, ⟨x, hxK, rfl⟩, hr⟩
    exact ⟨a, ha, x, hxK,
      (DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Flat.metricDerivNorm_flat hVU gk gInf gRef a x).trans hr⟩

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Geometry.Neck

namespace GeometricCutoffScaleFrontier

end GeometricCutoffScaleFrontier

end DifferentialGeometry.Geometry.Neck
