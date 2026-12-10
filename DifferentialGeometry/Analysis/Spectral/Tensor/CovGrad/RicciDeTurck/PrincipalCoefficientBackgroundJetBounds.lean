module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.KoszulSecondCovariantDerivative
public import DifferentialGeometry.Analysis.Calculus.Manifold.TensorFiberNormBounds
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.PreHilbert
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section


open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Calculus.Manifold

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck






variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem exists_cometricDoubleTraceCoefficient_self_fibre_jetL2_bound
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) :
    ∃ Λ Γ : ℝ, 0 ≤ Λ ∧ 0 ≤ Γ ∧
      (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
          ((SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₀).toSection x) ≤ Λ ^ 2) ∧
      (∑ i ∈ Finset.range (a + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
            (SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₀)‖ ^ 2) ≤ Γ ^ 2 := by
  obtain ⟨K, hK_nn, hK⟩ := exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M)
    g₀ 4 2 (SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₀)
  refine ⟨Real.sqrt K, Real.sqrt (∑ i ∈ Finset.range (a + 1),
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
        (SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₀)‖ ^ 2),
    Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_, ?_⟩
  · intro x
    rw [Real.sq_sqrt hK_nn]
    exact hK x
  · rw [Real.sq_sqrt (by positivity)]




end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck

end
