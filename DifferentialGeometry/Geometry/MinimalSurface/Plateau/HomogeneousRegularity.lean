import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic
import DifferentialGeometry.Geometry.Metric.Basic

noncomputable section

open Bundle Manifold DifferentialGeometry Set
open scoped Bundle Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

abbrev plateauCoordinateSpace := EuclideanSpace ℝ (Fin 3)

def plateauOpenCube : Set plateauCoordinateSpace := {y | ∀ i, |y i| < 1}
def plateauClosedCube : Set plateauCoordinateSpace := {y | ∀ i, |y i| ≤ 1}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

def plateauChartCoefficient (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ψ : OpenPartialHomeomorph plateauCoordinateSpace M) (i j : Fin 3)
    (y : plateauCoordinateSpace) : ℝ :=
  g.inner (ψ y)
    (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ψ y (EuclideanSpace.single i (1 : ℝ)))
    (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ψ y (EuclideanSpace.single j (1 : ℝ)))

def HomogeneouslyRegularMetric (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∃ m A : ℝ, 0 < m ∧ m ≤ A ∧
    ∃ ψ : M → OpenPartialHomeomorph plateauCoordinateSpace M,
      (∀ p, plateauClosedCube ⊆ (ψ p).source ∧ ψ p 0 = p ∧
        ContMDiffOn 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) ∞ (ψ p) (ψ p).source ∧
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, plateauCoordinateSpace) ∞ (ψ p).symm (ψ p).target ∧
        ∀ y ∈ plateauOpenCube, ∀ ξ : plateauCoordinateSpace,
          m * ‖ξ‖ ^ 2 ≤ g.inner (ψ p y)
            (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) (ψ p) y ξ)
            (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) (ψ p) y ξ) ∧
          g.inner (ψ p y)
            (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) (ψ p) y ξ)
            (mfderiv 𝓘(ℝ, plateauCoordinateSpace) 𝓘(ℝ, E) (ψ p) y ξ) ≤ A * ‖ξ‖ ^ 2) ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p i j y, y ∈ plateauOpenCube →
        ‖iteratedFDeriv ℝ k (plateauChartCoefficient g (ψ p) i j) y‖ ≤ C

end DifferentialGeometry.Geometry
