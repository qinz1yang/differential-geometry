module

public import DifferentialGeometry.Topology.Morse.NormalForm.Local
public import DifferentialGeometry.Geometry.Metric.Pullback.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry
open Filter Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

local notation "MM2" => DifferentialGeometry.Topology.Morse.MorseModel 2

variable {N : Type*} [TopologicalSpace N] [ChartedSpace MM2 N] [IsManifold 𝓘(ℝ, MM2) ∞ N]
  [T2Space N] [CompactSpace N]

omit [CompactSpace N] in
theorem pullbackMetric_eq_of_tendsto_smul {h₁ : SmoothRiemannianMetric 𝓘(ℝ, MM2) N}
    (g : ℕ → SmoothRiemannianMetric 𝓘(ℝ, MM2) N) (lam : ℕ → ℝ)
    (hconv : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, MM2) x),
      Tendsto (fun k => lam k * (g k).inner x v w) atTop (𝓝 (h₁.inner x v w)))
    (φ : N ≃ₘ⟮𝓘(ℝ, MM2), 𝓘(ℝ, MM2)⟯ N)
    (hφ : ∀ᶠ k in atTop, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g k) φ = g k) :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric h₁ φ = h₁ := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner]
  have hleft := hconv (φ x) (mfderiv 𝓘(ℝ, MM2) 𝓘(ℝ, MM2) φ x v)
    (mfderiv 𝓘(ℝ, MM2) 𝓘(ℝ, MM2) φ x w)
  have hseq : (fun k => lam k * (g k).inner (φ x) (mfderiv 𝓘(ℝ, MM2) 𝓘(ℝ, MM2) φ x v)
      (mfderiv 𝓘(ℝ, MM2) 𝓘(ℝ, MM2) φ x w)) =ᶠ[atTop] fun k => lam k * (g k).inner x v w := by
    filter_upwards [hφ] with k hk
    rw [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner, hk]
  exact tendsto_nhds_unique (hleft.congr' hseq) (hconv x v w)

end DifferentialGeometry.Geometry
