module

public import DifferentialGeometry.Analysis.Calculus.Inverse.MonotoneRoot
public import DifferentialGeometry.Analysis.Real.InterpolationBounds
public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.MinimizingDirections
public import DifferentialGeometry.Geometry.Metric.Splitting.Distance
public import DifferentialGeometry.Geometry.Metric.Splitting.LineVelocity
public import DifferentialGeometry.Geometry.Metric.Splitting.SplittingFrame
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function Metric Bundle WithLp
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Geometry.ExactSplitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]
  [CompleteSpace N] {r : ℕ∞} {W : Type*} [MetricSpace W]

theorem slimChart_constants {Δ σ β : ℝ} (hΔ : 1 ≤ Δ) (hσ₀ : 0 < σ) (hσ : σ ≤ 1 / 100)
    (hβ : β ≤ 1) :
    Real.sqrt ((19 * (10 ^ 6 * Δ) / 20) ^ 2 + (10 ^ 3 * Δ) ^ 2) < 96 / 100 * (10 ^ 6 * Δ) ∧
    Real.sqrt ((19 * (10 ^ 6 * Δ) / 20 + 2 * (10 ^ 6 * Δ)) ^ 2 + (10 ^ 3 * Δ) ^ 2) <
      3 * (10 ^ 6 * Δ) ∧
    Real.sqrt ((9 * (10 ^ 6 * Δ) / 10 + Δ / 100) ^ 2 + (10 ^ 3 * Δ) ^ 2) + β <
      91 / 100 * (10 ^ 6 * Δ) ∧
    2 * (Δ / 100) < 19 * (10 ^ 6 * Δ) / 20 - 9 * (10 ^ 6 * Δ) / 10 ∧
    9 * (10 ^ 6 * Δ) / 10 + 3 * (Δ / 100) < 19 * (10 ^ 6 * Δ) / 20 ∧
    4 * (10 ^ 6 * Δ) < 10 ^ 6 * Δ / σ := by
  have hΔ0 : 0 < Δ := by linarith
  have hΔsq : 0 < Δ ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, by linarith, by linarith, ?_⟩
  · rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  · rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  · have hpos : 0 < 91 / 100 * (10 ^ 6 * Δ) - β := by linarith
    have hlow : 909999 * Δ ≤ 91 / 100 * (10 ^ 6 * Δ) - β := by linarith
    have hsq : (909999 * Δ) ^ 2 ≤ (91 / 100 * (10 ^ 6 * Δ) - β) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlow 2
    have : Real.sqrt ((9 * (10 ^ 6 * Δ) / 10 + Δ / 100) ^ 2 + (10 ^ 3 * Δ) ^ 2) <
        91 / 100 * (10 ^ 6 * Δ) - β := by
      rw [Real.sqrt_lt' hpos]
      nlinarith
    linarith
  · rw [lt_div_iff₀ hσ₀]
    nlinarith

end DifferentialGeometry.Geometry.Collapse
