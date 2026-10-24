import DifferentialGeometry.Topology.Morse.NormalForm.Local
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
import DifferentialGeometry.Geometry.Metric.ModelChange
import DifferentialGeometry.Topology.Manifold.ModelWithCorners
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.UniformSpace.Ascoli

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

local notation "MM2" => DifferentialGeometry.Topology.Morse.MorseModel 2
local notation "E2" => EuclideanSpace ℝ (Fin 2)

def surfaceModelEquiv : MM2 ≃L[ℝ] E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm

abbrev surfaceModel : ModelWithCorners ℝ E2 MM2 :=
  𝓘(ℝ, MM2).transContinuousLinearEquiv surfaceModelEquiv

variable {N : Type*} [TopologicalSpace N] [ChartedSpace MM2 N] [IsManifold 𝓘(ℝ, MM2) ∞ N]
  [T2Space N]

variable (N) in
def toSurfaceModel : N ≃ₘ⟮𝓘(ℝ, MM2), surfaceModel⟯ N :=
  ContinuousLinearEquiv.toTransContinuousLinearEquiv 𝓘(ℝ, MM2) N surfaceModelEquiv

theorem toSurfaceModel_metric (g : SmoothRiemannianMetric 𝓘(ℝ, MM2) N) :
    Diffeomorph.pullbackMetricCross g (toSurfaceModel N).symm =
      g.transContinuousLinearEquiv surfaceModelEquiv :=
  rfl

theorem pullback_toSurfaceModel_metric (g : SmoothRiemannianMetric 𝓘(ℝ, MM2) N) :
    Diffeomorph.pullbackMetricCross (Diffeomorph.pullbackMetricCross g (toSurfaceModel N).symm)
      (toSurfaceModel N) = g :=
  SmoothRiemannianMetric.pullback_transContinuousLinearEquiv g surfaceModelEquiv

theorem toSurfaceModel_scalar (g : SmoothRiemannianMetric 𝓘(ℝ, MM2) N) (x : N) :
    metricScalarAt (Diffeomorph.pullbackMetricCross g (toSurfaceModel N).symm) x =
      metricScalarAt g x :=
  DifferentialGeometry.CheegerGromovCompactness.metricScalar_cross g (toSurfaceModel N).symm x

end DifferentialGeometry.Geometry
