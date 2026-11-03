module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Rademacher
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
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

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
