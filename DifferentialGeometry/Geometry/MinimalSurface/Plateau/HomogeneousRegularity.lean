module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Metric.Basic

@[expose] public section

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
