module

public import Mathlib.Topology.Path
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import DifferentialGeometry.Topology.MetricSpace.PathApproximation

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

noncomputable section

open Filter
open scoped ENNReal _root_.Topology

section

variable {Y : Type*} [PseudoMetricSpace Y]

end

def IsApproxLengthSpace (Y : Type*) [PseudoMetricSpace Y] : Prop :=
  ∀ (v w : Y) (η : ℝ), 0 < η →
    ∃ γ : Path v w, eVariationOn γ.extend (Set.Icc (0 : ℝ) 1) < ENNReal.ofReal (dist v w + η)

theorem exists_partition_eventually_rectifiable_path_avoiding_ball
    {X : Type*} [PseudoMetricSpace X] (p : X) {Xj : ℕ → Type*} [∀ j, MetricSpace (Xj j)]
    (pj : ∀ j, Xj j) (hlen : ∀ j, IsApproxLengthSpace (Xj j)) (zeta : ℝ → X)
    (hzeta : ContinuousOn zeta (Set.Icc (0 : ℝ) 1)) {delta : ℝ} (hdelta : 0 < delta)
    (hclear : ∀ t ∈ Set.Icc (0 : ℝ) 1, delta ≤ dist p (zeta t))
    (hdata : ∀ (N : ℕ) (t : ℕ → ℝ), 0 < N → t 0 = 0 → t N = 1 → (∀ k, k < N → t k < t (k + 1)) →
      ∃ z : ∀ j, ℕ → Xj j,
        (∀ k, k ≤ N → Filter.Tendsto (fun j => dist (pj j) (z j k)) Filter.atTop
          (𝓝 (dist p (zeta (t k))))) ∧
        (∀ k, k < N → Filter.Tendsto (fun j => dist (z j k) (z j (k + 1))) Filter.atTop
          (𝓝 (dist (zeta (t k)) (zeta (t (k + 1))))))) :
    ∃ (N : ℕ) (t : ℕ → ℝ) (z : ∀ j, ℕ → Xj j),
      0 < N ∧ t 0 = 0 ∧ t N = 1 ∧ (∀ k, k < N → t k < t (k + 1)) ∧
        (∀ k, k ≤ N → Filter.Tendsto (fun j => dist (pj j) (z j k)) Filter.atTop
          (𝓝 (dist p (zeta (t k))))) ∧
        (∀ k, k < N → Filter.Tendsto (fun j => dist (z j k) (z j (k + 1))) Filter.atTop
          (𝓝 (dist (zeta (t k)) (zeta (t (k + 1)))))) ∧
        ∀ᶠ j in Filter.atTop, ∃ γ : Path (z j 0) (z j N),
          BoundedVariationOn γ.extend (Set.Icc (0 : ℝ) 1) ∧
            ∀ s, γ s ∉ Metric.ball (pj j) (delta / 2) := by
  exact DifferentialGeometry.Topology.exists_rectifiable_path_avoiding_ball_of_approximates
    p pj (fun j v w η hη => by
      simpa only [IsApproxLengthSpace] using hlen j v w η hη)
    zeta hzeta hdelta hclear hdata

end

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
