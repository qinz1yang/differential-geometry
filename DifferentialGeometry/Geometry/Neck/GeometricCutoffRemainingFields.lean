import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Convergence.Defs
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Flat
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingOpenTarget
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Basic.Real.Sign
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Groupoid.Subgroupoid
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.GroupTheory.PushoutI
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap

set_option autoImplicit false

noncomputable section

open Set Bundle Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

theorem isSmoothEmbedding_opens_inclusion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {V U : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    IsSmoothEmbedding I I ∞ (TopologicalSpace.Opens.inclusion hVU) := by
  refine DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen I I U
    (TopologicalSpace.Opens.inclusion hVU) ?_
  exact IsSmoothEmbedding.of_opens (I := I) V

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem metricDerivNormSupOn_restrictOpenOfSubset {U V : TopologicalSpace.Opens M}
    (hVU : V ≤ U) [SigmaCompactSpace U] [T2Space U] [T2Space V]
    (gk gInf gRef : SmoothRiemannianMetric I U) (K : Set V) (p : ℕ) :
    metricDerivNormSupOn K p (gk.restrictOpenOfSubset hVU)
        (gInf.restrictOpenOfSubset hVU) (gRef.restrictOpenOfSubset hVU) =
      metricDerivNormSupOn (TopologicalSpace.Opens.inclusion hVU '' K) p gk gInf gRef := by
  unfold metricDerivNormSupOn
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨a, ha, x, hxK, hr⟩
    exact ⟨a, ha, TopologicalSpace.Opens.inclusion hVU x, ⟨x, hxK, rfl⟩,
      (metricDerivNorm_flat hVU gk gInf gRef a x) ▸ hr⟩
  · rintro ⟨a, ha, y, ⟨x, hxK, rfl⟩, hr⟩
    exact ⟨a, ha, x, hxK,
      (metricDerivNorm_flat hVU gk gInf gRef a x).trans hr⟩

end DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

namespace GeometricCutoffScaleFrontier

end GeometricCutoffScaleFrontier

end DifferentialGeometry.RicciFlow.Surgery.Topology
