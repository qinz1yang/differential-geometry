module

public import DifferentialGeometry.Topology.Morse.NormalForm.Local
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
public import DifferentialGeometry.Geometry.Metric.ModelChange
public import DifferentialGeometry.Topology.Manifold.ModelWithCorners
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

open DifferentialGeometry.RicciFlow

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

local notation "MM2" => DifferentialGeometry.Topology.Morse.MorseModel 2
local notation "E2" => EuclideanSpace ℝ (Fin 2)

abbrev surfaceModel : ModelWithCorners ℝ E2 MM2 :=
  𝓘(ℝ, MM2).transContinuousLinearEquiv ((EuclideanSpace.equiv (Fin 2) ℝ).symm)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace MM2 N] [IsManifold 𝓘(ℝ, MM2) ∞ N]
  [T2Space N]

variable (N) in
def toSurfaceModel : N ≃ₘ⟮𝓘(ℝ, MM2), surfaceModel⟯ N :=
  ContinuousLinearEquiv.toTransContinuousLinearEquiv 𝓘(ℝ, MM2) N ((EuclideanSpace.equiv (Fin 2) ℝ).symm)

theorem toSurfaceModel_metric (g : SmoothRiemannianMetric 𝓘(ℝ, MM2) N) :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g (toSurfaceModel N).symm =
      g.transContinuousLinearEquiv ((EuclideanSpace.equiv (Fin 2) ℝ).symm) :=
  rfl

theorem pullback_toSurfaceModel_metric (g : SmoothRiemannianMetric 𝓘(ℝ, MM2) N) :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g (toSurfaceModel N).symm)
      (toSurfaceModel N) = g :=
  SmoothRiemannianMetric.pullback_transContinuousLinearEquiv g ((EuclideanSpace.equiv (Fin 2) ℝ).symm)

theorem toSurfaceModel_scalar (g : SmoothRiemannianMetric 𝓘(ℝ, MM2) N) (x : N) :
    metricScalarAt (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g (toSurfaceModel N).symm) x =
      metricScalarAt g x :=
  DifferentialGeometry.Geometry.Metric.Convergence.Naturality.metricScalar_cross g (toSurfaceModel N).symm x

end DifferentialGeometry.Geometry
