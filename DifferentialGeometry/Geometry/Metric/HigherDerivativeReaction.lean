import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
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
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.ODE.Basic
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.UniformSpace.Ascoli


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Bundle
open scoped _root_.Manifold ContDiff BigOperators Bundle _root_.Topology

section ScalarAbsorption

theorem sqrt_mul_pow_triple {t : Real} (ht : 0 ≤ t) {i j k e : ℕ}
    (hsum : i + j + k = 2 * e) (p q r : Real) :
    Real.sqrt (t ^ i * p) * Real.sqrt (t ^ j * q) * Real.sqrt (t ^ k * r) =
      t ^ e * (Real.sqrt p * Real.sqrt q * Real.sqrt r) := by
  have h1 : Real.sqrt (t ^ i) * Real.sqrt (t ^ j) = Real.sqrt (t ^ (i + j)) := by
    rw [← Real.sqrt_mul (pow_nonneg ht i), ← pow_add]
  have h2 : Real.sqrt (t ^ (i + j)) * Real.sqrt (t ^ k) = Real.sqrt (t ^ (i + j + k)) := by
    rw [← Real.sqrt_mul (pow_nonneg ht (i + j)), ← pow_add]
  have h3 : Real.sqrt (t ^ (i + j + k)) = t ^ e := by
    rw [hsum, two_mul, pow_add, Real.sqrt_mul_self (pow_nonneg ht e)]
  have hpow : Real.sqrt (t ^ i) * Real.sqrt (t ^ j) * Real.sqrt (t ^ k) = t ^ e := by
    rw [h1, h2, h3]
  rw [Real.sqrt_mul (pow_nonneg ht i), Real.sqrt_mul (pow_nonneg ht j),
    Real.sqrt_mul (pow_nonneg ht k), ← hpow]
  ring

end ScalarAbsorption

section Constants

end Constants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable [I.Boundaryless]
variable [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M]
variable [T2Space M] [BoundarylessManifold I M]
variable [VectorBundle Real E (TangentSpace I : M -> Type _)]

section ParabolicAlgebra

end ParabolicAlgebra

section WeightedQuantities

end WeightedQuantities

section ReactionSums

end ReactionSums

section WeightEvolution

end WeightEvolution

section GradientCrossTerm

end GradientCrossTerm

section BernsteinProduct

end BernsteinProduct

section Regularity

end Regularity

section CutoffConsequence

end CutoffConsequence

end DifferentialGeometry.RicciFlow
