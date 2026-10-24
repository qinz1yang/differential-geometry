import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Connected.LocallyConnected
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.RankOneSupport
import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram
import DifferentialGeometry.Geometry.Curvature.Algebraic.CurvatureOperatorConeMetric
import DifferentialGeometry.Geometry.Metric.Restriction
import DifferentialGeometry.Geometry.Operator.Laplacian.TensorInner
import DifferentialGeometry.Analysis.Multilinear.Alternating.Defs
import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Basis
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.UniformSpace.Ascoli

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Bundle
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.Coordinates
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

noncomputable instance harnackTwoFormModelFiniteDimensional :
    FiniteDimensional Real (HamiltonHarnackTwoForm E) := by
  let _ : FiniteDimensional Real
      (ContinuousMultilinearMap Real (fun _ : Fin 2 ↦ E) Real) :=
    DifferentialGeometry.Tensor.Multilinear.continuousMultilinearMap_finiteDimensional 2
  exact FiniteDimensional.of_injective
    ContinuousAlternatingMap.toContinuousMultilinearMapLinear
    ContinuousAlternatingMap.toContinuousMultilinearMap_injective

variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

end DifferentialGeometry.RicciFlow
