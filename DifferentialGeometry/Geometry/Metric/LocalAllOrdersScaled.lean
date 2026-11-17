module

public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle
open scoped _root_.Manifold ContDiff BigOperators _root_.Bundle _root_.Topology

section MetricRescaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
theorem sectionalBoundedBelowAt_scaleMetric
    {g : SmoothRiemannianMetric I M} {Ksec : Real} {x : M}
    (hsec : Geometry.Riemannian.SectionalBoundedBelowAt (I := I) g x Ksec)
    (c : Real) (hc : 0 < c) :
    Geometry.Riemannian.SectionalBoundedBelowAt (I := I)
      (scaleMetric (I := I) c hc g) x (Ksec / c) := by
  intro v w
  have h := hsec v w
  have hcne : c ≠ 0 := ne_of_gt hc
  simp only [scaleMetric_inner, metricRmStandard_scale (I := I) c hc g x v w w v]
  have hLHS :
      Ksec / c * (c * g.inner x v v * (c * g.inner x w w) - (c * g.inner x v w) ^ 2) =
        c * (Ksec * (g.inner x v v * g.inner x w w - g.inner x v w ^ 2)) := by
    field_simp
  rw [hLHS]
  exact mul_le_mul_of_nonneg_left h hc.le

end MetricRescaling

section CurvatureScale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable [I.Boundaryless]
variable [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
variable [VectorBundle Real E (TangentSpace I : M -> Type _)]

end CurvatureScale

section Corollary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable [I.Boundaryless]
variable [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
variable [VectorBundle Real E (TangentSpace I : M -> Type _)]

end Corollary

end DifferentialGeometry.Geometry.Curvature

end
