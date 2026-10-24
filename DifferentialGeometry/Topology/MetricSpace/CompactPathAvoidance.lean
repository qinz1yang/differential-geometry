import Mathlib.Topology.Path
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic
import DifferentialGeometry.Topology.MetricSpace.PathApproximation

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

noncomputable section

open Filter
open scoped ENNReal _root_.Topology

section

variable {Y : Type*} [PseudoMetricSpace Y]

theorem eVariationOn_extend_trans_le {a b c : Y} (γ₁ : Path a b) (γ₂ : Path b c) :
    eVariationOn (γ₁.trans γ₂).extend (Set.Icc (0 : ℝ) 1) ≤
      eVariationOn γ₁.extend (Set.Icc (0 : ℝ) 1) +
        eVariationOn γ₂.extend (Set.Icc (0 : ℝ) 1) :=
  DifferentialGeometry.Topology.eVariationOn_extend_trans_le γ₁ γ₂

theorem dist_start_lt_of_eVariationOn_lt {a b : Y} (γ : Path a b) {r : ℝ}
    (hr : eVariationOn γ.extend (Set.Icc (0 : ℝ) 1) < ENNReal.ofReal r) (s : unitInterval) :
    dist a (γ s) < r :=
  DifferentialGeometry.Topology.dist_start_lt_of_eVariationOn_lt γ hr s

theorem exists_path_of_chain {S : Set Y} (w : ℕ → Y) (hw : w 0 ∈ S) :
    ∀ n : ℕ,
      (∀ k, k < n → ∃ γ : Path (w k) (w (k + 1)),
          BoundedVariationOn γ.extend (Set.Icc (0 : ℝ) 1) ∧ ∀ s, γ s ∈ S) →
        ∃ γ : Path (w 0) (w n),
          BoundedVariationOn γ.extend (Set.Icc (0 : ℝ) 1) ∧ ∀ s, γ s ∈ S :=
  DifferentialGeometry.Topology.exists_path_of_chain w hw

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
