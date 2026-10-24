import DifferentialGeometry.Topology.Morse.NormalForm.Local
import DifferentialGeometry.Geometry.Metric.Pullback.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.UniformSpace.Ascoli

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
    (hφ : ∀ᶠ k in atTop, Diffeomorph.pullbackMetric (g k) φ = g k) :
    Diffeomorph.pullbackMetric h₁ φ = h₁ := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Diffeomorph.pullbackMetric_inner]
  have hleft := hconv (φ x) (mfderiv 𝓘(ℝ, MM2) 𝓘(ℝ, MM2) φ x v)
    (mfderiv 𝓘(ℝ, MM2) 𝓘(ℝ, MM2) φ x w)
  have hseq : (fun k => lam k * (g k).inner (φ x) (mfderiv 𝓘(ℝ, MM2) 𝓘(ℝ, MM2) φ x v)
      (mfderiv 𝓘(ℝ, MM2) 𝓘(ℝ, MM2) φ x w)) =ᶠ[atTop] fun k => lam k * (g k).inner x v w := by
    filter_upwards [hφ] with k hk
    rw [← Diffeomorph.pullbackMetric_inner, hk]
  exact tendsto_nhds_unique (hleft.congr' hseq) (hconv x v w)

end DifferentialGeometry.Geometry
